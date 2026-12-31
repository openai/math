module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BackAPI
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SheetCirculationService
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Transporting an analytic string

Here we implement the A16 string controller on provisional lanes.
Given wet release, first solve the released vector transport by
the back frame, pushing forward the angle vector. To adapt to changed
motion and seed, we iterate on a small correction by the usual
analytic-box principle, using released transport as principal part.

Costs only use coarse powers here, even for all the frame calculations.
In particular they do *not* rely on a pitch certificate.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Combinatorics.Fin
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

namespace SheetCirculation

open Motion Set
open scoped Matrix
variable [Scale]

def Fit (t : Track) (v : Arrow) (r : ℝ) : Prop :=
  ∀ j, TrackFit .wide t (v j) r

def arrow (t : FiberEquations.Thread PhysQ) : Arrow := ![t.wx, t.wa, t.wq]

section
variable [Challenge] [Spool] [AxisymmetricTransport]

/-- Frame through release. -/
abbrev FrameOf (b i) (x : Request) (h : Motion.Back) :=
  Back.Complete b i .wide (track b i) h (x.rel b i)

/-- String vector through changed motion: transported and seeded,
close in norm to the one through release. -/
structure Strand (b i) (x : Request) (v : Arrow) : Prop where
  fit : Fit (track b i) v (Real.exp 1e33)
  bracket : x.motion.bracket v = 0
  seed (j) : TrigonometricField.Silent (v j - arrow x.seed j)
  close : ∃ h, FrameOf b i x h ∧ ‖v - h.push angle‖ < 1

end

section

variable (l m : Motion) (v w : Arrow)

theorem bracket_add : l.bracket (v + w) = l.bracket v + l.bracket w := by
  rw [bracket_eq, bracket_eq, bracket_eq, Matrix.mulVec_add]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, D_add]
  exact (sub_add_sub_comm ..).symm

theorem along_sub (f g : PhysQ) : along v (f - g) = along v f - along v g := by
  simp only [along_sum, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem bracket_delta (i) :
    (l.bracket v - m.bracket v) i =
      along (l.vel - m.vel) (v i) - along v ((l.vel - m.vel) i) := by
  rw [← D_delta, Pi.sub_apply, bracket, bracket, Pi.sub_apply, along_sub]
  exact sub_sub_sub_comm ..

theorem pull_angle (h : Back) : h.pull angle = angle + (fun i => da (h.B i)) := by
  rw [Back.pull, Back.jac, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [angle]
  rfl

end

/-! ## Silence -/

def Muted (v : Arrow) : Prop := ∀ j, TrigonometricField.Silent (v j)

namespace Muted

variable {v w : Arrow}

theorem add (hv : Muted v) (hw : Muted w) : Muted (v + w) :=
  fun j => (hv j).add (hw j)

theorem sub (hv : Muted v) (hw : Muted w) : Muted (v - w) :=
  fun j => (hv j).sub (hw j)

theorem smul (hv : Muted v) (c : 𝓡) : Muted (c • v) :=
  fun j => (hv j).smul _

theorem matrix (hv : Muted v) (M : Matrix (Fin 3) (Fin 3) PhysQ) :
    Muted (M *ᵥ v) := by
  intro j
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_three]
  exact (((hv 0).mul_left _).add ((hv 1).mul_left _)).add ((hv 2).mul_left _)

theorem pull (hv : Muted v) (h : Back) : Muted (h.pull v) := hv.matrix _

theorem push (hv : Muted v) (h : Back) : Muted (h.push v) := hv.matrix _

theorem bracket (hv : Muted v) (l : Motion) : Muted (l.bracket v) := by
  rw [bracket_eq]
  refine sub (fun j => ?_) (hv.matrix _)
  have h := hv j
  exact (((h.pd _).add ((h.pd _).mul_left _)).add ((h.pd _).mul_left _)).add ((h.pd _).mul_left _)

end Muted

section

variable [AxisymmetricTransport] [BedEst] {b : Block} {i : Strip}

private theorem bed_da (j) : da ((AxisymmetricTransport.back b i).B j) = 0 := by
  cases j using cases_fin_three
  · have h : Packet.Sole (AxisymmetricTransport.shift b i) := (BedEst.base_shift ..).only
    refine (Packet.playQ_da (AxisymmetricTransport.shift b i)).symm.trans ?_
    rw [h.da_eq]
    exact map_zero _
  · exact map_zero _
  · exact map_zero _

variable [Challenge] [Spool] {x : Request} {h : Back}

theorem muted_pull (hh : FrameOf b i x h) : Muted (h.pull angle - angle) := by
  rw [pull_angle, add_sub_cancel_left]
  intro j
  have hm : TrigonometricField.Silent
    (da (h.B j - (AxisymmetricTransport.back b i).B j)) := (hh.sil_B j).pd _
  rwa [map_sub, bed_da, sub_zero] at hm

theorem muted_push (hh : FrameOf b i x h) : Muted (h.push angle - angle) := by
  have hm : Muted (angle - h.pull angle) :=
    neg_sub (h.pull angle) angle ▸ fun j => (muted_pull hh j).neg
  have hs := hm.push h
  rwa [Back.push, Matrix.mulVec_sub, ← Back.push, ← Back.push, hh.push_pull] at hs

end

theorem D_angle (l : Motion) (j) : l.D (angle j) = 0 :=
  cases_fin_three l.D_zero l.D_one l.D_zero j

theorem bracket_angle {h : Back} {l : Motion} (hh : h.Good l) :
    l.bracket (h.push angle) = 0 := by
  have z : (fun j => l.D (angle j)) = 0 := funext (D_angle l)
  rw [hh.bracket_push, z, Back.push, Matrix.mulVec_zero]

/-! ## Rigidity -/

section

variable {l : 𝓡 → Motion} {v : 𝓡 → Arrow} {h : 𝓡 → Back}

theorem disc_along (hv : Disc v) {f : 𝓡 → PhysQ} (hf : Disc f) :
    Disc (fun z => along (v z) (f z)) := by
  have term j := (hv.apply j).mul (hf.cmap (pde j))
  exact ((term 0).add (term 1)).add (term 2)

theorem disc_bracket (hl : Disc l) (hv : Disc v) :
    Disc (fun z => (l z).bracket (v z)) := by
  refine Disc.pi fun j => ?_
  exact (disc_D hl (hv.apply j)).sub (disc_along hv ((disc_vel hl).apply _))

private theorem disc_matrix {M : 𝓡 → Matrix (Fin 3) (Fin 3) PhysQ}
    (hm : ∀ i j, Disc (fun z => M z i j)) (hv : Disc v) :
    Disc (fun z => M z *ᵥ v z) := by
  refine Disc.pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Disc.sum (f := fun j z => M z i j * v z j) _ fun j _ =>
    (hm i j).mul (hv.apply j)

private theorem disc_jac (hh : Disc h) (i j) : Disc (fun z => (h z).jac i j) :=
  (Disc.const _).add ((hh.fst.apply i).cmap (pde j))

private theorem disc_inv (hh : Disc h) (i j) : Disc (fun z => (h z).inv i j) := by
  simp only [Back.inv, Matrix.smul_apply, smul_eq_mul, adjugate_entry]
  have f := disc_jac hh
  exact hh.snd.mul (((f _ _).mul (f _ _)).sub ((f _ _).mul (f _ _)))

theorem disc_pull (hh : Disc h) (hv : Disc v) : Disc (fun z => (h z).pull (v z)) :=
  disc_matrix (disc_jac hh) hv

theorem disc_push (hh : Disc h) (hv : Disc v) : Disc (fun z => (h z).push (v z)) :=
  disc_matrix (disc_inv hh) hv

end

/-! ## Fits -/

namespace Fit

variable {t : Track} {v u : Arrow} {r s : ℝ}

theorem mono (hv : Fit t v r) (h : r ≤ s) : Fit t v s :=
  fun j => (hv j).mono h

theorem add (hv : Fit t v r) (hu : Fit t u s) : Fit t (v + u) (max r s) :=
  fun j => (hv j).add (hu j)

theorem neg (hv : Fit t v r) : Fit t (-v) r :=
  fun j => (hv j).neg

theorem smul (hv : Fit t v r) (c : 𝓡) : Fit t (c • v) (‖c‖ * r) :=
  fun j => (hv j).smul _

theorem norm (hv : Fit t v r) : ‖v‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg (hv 0).nonneg).mpr fun j => (hv j).norm

theorem angle : Fit t angle 1 :=
  cases_fin_three (TrackFit.zero.mono zero_le_one) TrackFit.one (TrackFit.zero.mono zero_le_one)

abbrev rate := yBand.radius⁻¹

private theorem fit_pde {f} (hf : TrackFit .wide t f r) (j) :
    TrackFit .wide t (pde j f) (rate * r) := by
  have h : ‖physK‖ * r ≤ rate * r := mul_le_mul_of_nonneg_right (by tfast) hf.nonneg
  exact cases_fin_three (hf.dz.mono h) (hf.da.mono h) hf.dq j

theorem along (hv : Fit t v r) {f} (hf : TrackFit .wide t f s) :
    TrackFit .wide t (along v f) (r * (rate * s)) := by
  have term j := (hv j).mul (fit_pde hf j)
  exact ((term 0).add_same (term 1)).add_same (term 2)

theorem bracket {l : Motion} (hl : Fit t l.vel r) (hv : Fit t v s) :
    Fit t (l.bracket v) (max (max (‖physK‖ * s) (r * (rate * s))) (s * (rate * r))) := by
  intro j
  rw [Motion.bracket, D_eq]
  exact ((hv j).dt.add (hl.along (hv j))).sub (hv.along (hl j))

theorem bracket_change {l m : Motion} (hc : Fit t (l.vel - m.vel) r) (hv : Fit t v s) :
    Fit t (l.bracket v - m.bracket v) (max (r * (rate * s)) (s * (rate * r))) := by
  intro j
  rw [bracket_delta]
  exact (hc.along (hv j)).sub (hv.along (hc j))

private theorem matrix {M : Matrix (Fin 3) (Fin 3) PhysQ} (hv : Fit t v s)
    (hm : ∀ i j, TrackFit .wide t (M i j) r) : Fit t (M *ᵥ v) (r * s) := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have term j := (hm i j).mul (hv j)
  exact ((term 0).add_same (term 1)).add_same (term 2)

abbrev jacRate := Real.exp 2e31
abbrev invRate := Real.exp 1e32

variable [AxisymmetricTransport] [Challenge] [Spool] {b : Block} {i : Strip} {x : Request} {h : Back}

private theorem jac (hh : FrameOf b i x h) (j k) :
    TrackFit .wide (track b i) (h.jac j k) jacRate := by
  have id : TrackFit .wide (track b i) ((1 : Matrix _ _ PhysQ) j k) 1 := by
    rw [Matrix.one_apply]
    split
    · exact TrackFit.one
    · exact TrackFit.zero.mono zero_le_one
  exact (id.add (fit_pde (hh.fit_B j) k)).mono (by tfast)

private theorem inv (hh : FrameOf b i x h) (j k) :
    TrackFit .wide (track b i) (h.inv j k) invRate := by
  simp only [Back.inv, Matrix.smul_apply, smul_eq_mul, adjugate_entry]
  have f := jac hh
  exact (hh.fit_d.mul (((f _ _).mul (f _ _)).sub_same ((f _ _).mul (f _ _)))).mono (by tfast)

theorem pull (hv : Fit (track b i) v r) (hh : FrameOf b i x h) :
    Fit (track b i) (h.pull v) (jacRate * r) :=
  hv.matrix (jac hh)

theorem push (hv : Fit (track b i) v r) (hh : FrameOf b i x h) :
    Fit (track b i) (h.push v) (invRate * r) :=
  hv.matrix (inv hh)

end Fit

/-! ## The correction iteration

Use a candidate wire: released solution plus early change plus response
to some silent forcing under released bracket. As iteration variable
take this forcing, and as step subtract the residual (actual bracket
on candidate wire). This automatically cancels released bracket on
the response, leaving something small. -/

open scoped Pointwise

/-- Box of silent corrections. -/
def cell (t : Track) (r : ℝ) : Set Arrow := {v | Fit t v r ∧ Muted v}

section
variable {r s : ℝ}

private theorem isBox (t : Track) (hr : 0 ≤ r) : IsBox (cell t r) := by
  have hm : IsBox (Ticket .wide t r) :=
    (TrackFit.box _ _ hr).inter_closed
      ⟨TrigonometricField.Silent.zero, fun _ _ => TrigonometricField.Silent.add,
        fun _ _ _ h => TrigonometricField.Silent.smul h _⟩
      TrigonometricField.isClosed_silent
  rw [show cell t r = {v | ∀ j, v j ∈ Ticket .wide t r} from Set.ext fun _ =>
    forall_and.symm]
  exact IsBox.pi' fun _ => hm

private theorem cell_scale {t : Track} {c : 𝓡} (hc : c ≠ 0) (hr : ‖c⁻¹‖ * r ≤ s) :
    cell t r ⊆ c • cell t s :=
  fun v hv => ⟨_, ⟨(hv.1.smul _).mono hr, hv.2.smul _⟩, smul_inv_smul₀ hc v⟩

end

private abbrev fee := Real.exp (-1e35)
private abbrev pay := Real.exp (-1e34)
private abbrev shrink := Real.exp (-1e36)

variable [Challenge] [SceneRule] [Spool]

def seedDiff (x : Request) := arrow x.seed - angle

section

variable {b : Block} {i : Strip} {x : Request}

private theorem early_fit (hx : Good b i x) : Fit (track b i) (seedDiff x) near := by
  intro j
  cases j using cases_fin_three
  · change TrackFit _ _ (x.seed.wx - 0) _
    rw [sub_zero]
    exact hx.wx
  · exact hx.wa
  · change TrackFit _ _ (x.seed.wq - 0) _
    rw [sub_zero, hx.wq]
    exact TrackFit.zero.mono (by tfast)

theorem change_fit (hx : Good b i x) :
    Fit (track b i) (x.motion.vel - (x.rel b i).vel) near := by
  intro j
  cases j using cases_fin_three
  · exact hx.u
  · exact hx.v
  · change TrackFit _ _ (x.motion.w - (x.rel b i).w) _
    rw [hx.w, sub_self]
    exact TrackFit.zero.mono (by tfast)

end

variable [AxisymmetricTransport] [Vacuum] [Birth] [Spool.Law] [BedEst]

omit [BedEst] in
theorem wet_fit {b i x} (hx : Good b i x) :
    Fit (track b i) (x.rel b i).vel laneRadius := by
  have h := (Spool.Law.service b i).weld _ hx.box .wet
  exact cases_fin_three h.u.wide h.v.wide h.w_fit.wide

private def Accepts (b : Block) (i : Strip) (x : Request) (g v : Arrow) : Prop :=
  (g - x.motion.bracket v) ∈ cell (track b i) shrink ∧
  (x.motion.bracket v = 0 → Strand b i x v)

/-- With a released response `u` to a silent forcing `g`,
subtracting the residual automatically shrinks the cost of `g`. -/
private theorem trial {b i x h u g} (hx : Good b i x) (hh : FrameOf b i x h)
    (hu : u ∈ cell (track b i) pay) (eqn : (x.rel b i).bracket u = g) :
    Accepts b i x g (h.push angle + (seedDiff x + u)) := by
  let v := h.push angle + (seedDiff x + u)
  let l := x.rel b i
  have changeCost := (early_fit hx).add hu.1
  have fit := (Fit.angle.push hh).add changeCost
  have seed : Muted (v - arrow x.seed) := by
    unfold v seedDiff
    rw [sub_eq_neg_add (arrow x.seed), add_right_comm _ (arrow x.seed) u, ← add_assoc,
      add_sub_cancel_right, ← add_assoc, ← sub_eq_add_neg]
    exact (muted_push hh).add hu.2
  refine ⟨⟨?_, ?_⟩, fun he => ⟨fit.mono (by tfast), he, seed, h, hh,
    by rw [add_sub_cancel_left]; exact changeCost.norm.trans_lt (by tfast)⟩⟩
  · have cancel : l.bracket v = l.bracket (seedDiff x) + g := by
      unfold v
      rw [bracket_add, bracket_add, bracket_angle hh.toGood, zero_add, eqn]
    change Fit _ (g - x.motion.bracket v) _
    rw [← neg_sub, ← sub_add_sub_cancel _ (l.bracket v)]
    have bkg := (change_fit hx).bracket_change fit
    have small := (wet_fit hx).bracket (early_fit hx)
    rw [← show l.bracket v - g = _ from (sub_eq_iff_eq_add.mpr cancel)] at small
    exact (bkg.add small).neg.mono (by tfast)
  · have seam : Muted (x.motion.bracket (arrow x.seed)) :=
      cases_fin_three hx.seam.wx hx.seam.wa hx.seam.wq
    have mv := (seed.bracket x.motion).add seam
    rw [← bracket_add, sub_add_cancel] at mv
    exact (eqn ▸ hu.2.bracket _ : Muted g).sub mv

variable [WideOnly]

/-- Produce a wire responding analytically to forcing.
Lie transport on the released lane reduces to three already-solved
scalar problems via pullback to label components. -/
private theorem response (b i) :
    ∃ V : Request × Arrow → Arrow, RigOn V (box b i ×ˢ cell (track b i) fee) ∧
      ∀ x ∈ box b i, ∀ g ∈ cell (track b i) fee, Accepts b i x g (V (x, g)) := by
  have s := Spool.Law.service b i
  obtain ⟨F, f⟩ := s.exists_back .wet
  have hs := s.saddle .wet
  rw [World.wet_wide] at f hs
  obtain ⟨S, eqn⟩ := hs false
  obtain ⟨he, hr⟩ := eqn (Fit.jacRate * fee)

  let l (x : Request) := x.rel b i
  have hl : RigOn l (box b i) :=
    (s.rig.apply .wet).comp RigOn.id.fst.fst fun _ hx => Good.box hx
  have hm : MapsTo l (box b i) ((fun p => Spool.solve b i p .wet) '' Post.box b i) :=
    fun _ hx => ⟨_, Good.box hx, rfl⟩
  let H x := F (l x)
  have hh x (hx : x ∈ box b i) : FrameOf b i x (H x) := f.complete _ (hm hx)
  let y x g j := S (l x, (H x).pull g j)

  have ticket x (hx : x ∈ box b i) g (hg : g ∈ cell (track b i) fee) j :
      (H x).pull g j ∈ Ticket .wide (track b i) (Fit.jacRate * fee) :=
    ⟨hg.1.pull (hh x hx) j, hg.2.pull _ j⟩
  refine ⟨fun p => (H p.1).push angle + (seedDiff p.1 + (H p.1).push (y p.1 p.2)), ?_, ?_⟩
  · intro p hp mem
    have motion := hl hp.fst fun _ hz => (mem _ hz).1
    have frame := f.rig rfl motion fun _ hz => hm (mem _ hz).1
    have label : Disc (fun z => y (p z).1 (p z).2) := Disc.pi fun j =>
      hr rfl (motion.prodMk ((disc_pull frame hp.snd).apply j))
        fun _ hz => ⟨hm (mem _ hz).1, ticket _ (mem _ hz).1 _ (mem _ hz).2 j⟩
    have a := hp.fst.snd.snd
    have vec : Disc (fun z => arrow (p z).1.seed) := Disc.pi
      (cases_fin_three a.fst.fst a.fst.snd a.snd.fst)
    exact (disc_push frame (.const _)).add ((vec.sub (.const _)).add (disc_push frame label))
  · intro x hx g hg
    have solved j := he _ (hm hx) _ (ticket x hx g hg j)
    have fit : Fit (track b i) (y x g) _ := fun j => (solved j).2.1
    have mute : Muted (y x g) := fun j => (solved j).2.2
    have e : (fun j => (l x).D (y x g j)) = (H x).pull g :=
      funext fun j => (sub_zero _).symm.trans (solved j).1
    have h := hh x hx
    exact trial hx h ⟨(fit.push h).mono (by tfast), mute.push _⟩
      (by rw [h.bracket_push, e, h.push_pull])

/-- The analytic string. -/
theorem transport (b i) :
    ∃ v, RigOn v (box b i) ∧ ∀ x, Good b i x → Strand b i x (v x) := by
  obtain ⟨V, rig, h⟩ := response b i
  let s := cell (track b i) fee
  let c := cpowN (-1)
  let step (x : Request) g := g - x.motion.bracket (V (x, g))
  have hr : RigOn (Function.uncurry step) (box b i ×ˢ s) :=
    fun _ hp mem => hp.snd.sub (disc_bracket hp.fst.fst.snd (rig hp mem))
  have hs : IsBox s := isBox _ (by tfast)
  have hc : ‖c‖ < 1 := by tfast
  have sub : cell (track b i) shrink ⊆ c • s := cell_scale (by tfast) (by tfast)
  obtain ⟨g, gr, mem, ge⟩ := hs.solve step hr hc fun x hx g hg => sub (h x hx g hg).1
  exact ⟨_, rig.comp (.prodMk .id gr) (fun x hx => ⟨hx, mem hx⟩),
    fun x hx => (h x hx _ (mem hx)).2 (sub_eq_self.mp (ge x hx))⟩

end SheetCirculation
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
