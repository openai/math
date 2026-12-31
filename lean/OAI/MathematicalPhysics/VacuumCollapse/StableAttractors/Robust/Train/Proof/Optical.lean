module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.First
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import Mathlib.Analysis.Calculus.TangentCone.Pi

/-!
# Optical preliminaries

We need exact (not approximate!) eikonal transport coordinates,
for an auxiliary wave symbol with a small adjustment to make
the given phase exactly characteristic. Here we show this induces
a small perturbation of the flow, at the level of the vector field
in tube coordinates.

`Optics` here is the image-wide part of `Packet.Models`. Only the
adjustment cost at the end uses the eikonal residual on the actual domain.
This distinction matters: the primitive needs good coordinates even in
regions where the field has not been constructed.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance
open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

/-- Bookkeeping parameter. -/
structure Overhead (K : Scale) (H : ℋ ℝ) : Prop where
  one : Ev (1 ≤ H)
  dom : K.g.Dom H 1

theorem sizeMag (K : Scale) : K.Mag (-(1/20)) (size K.val) := by
  unfold size
  dominance

theorem sizeDom (K : Scale) : K.g.Dom (size K.val) 1 := by dominance only [sizeMag K]

variable {H : ℋ ℝ}
variable {x : ℋ (X 4)}

/-! ### Stability in the subpower regime -/

theorem adm_safe {b : ℋ (Ten ℝ)} (hb : K.g.Dom b 1) (h : Ev (Safe b H)) (hd : K.g.Dom H 1) :
    K.g.Adm (unpack b) := by
  have ht := h.mono fun h => h.temporal
  refine ⟨ht, ?_⟩
  have hi := (dom_norm_le (h.mono (·.inv))).trans hd
  have hn := (dom_abs_le (h.mono (·.normer))).trans hd
  have hi' : K.g.Dom (Mat.inv (unpack b)) 1 := by
    simp only [← invTen_unpack]
    exact hi.clm unpackCLM
  simp only [normalizer, invTen_unpack] at hn
  have hf := ht.mono fun h => h.inv_zero_neg
  unfold temporalSize Mat.lapse
  have hb' : K.g.Dom (unpack b) 1 := hb.clm unpackCLM
  refine (hb'.norm.add hi'.norm).add ?_
  simp only [← Real.sqrt_inv, inv_neg]
  dominance! only [hn, hf.mono fun h => neg_pos.mpr (inv_neg''.mpr h)]

private theorem lorentz_path {m : unitInterval → Mat 4} (hc : Continuous m)
    (ht : IsLorentz (m 0)) (hs : ∀ t, (m t).Symm) (hn : ∀ t, (m t).det ≠ 0) :
    IsLorentz (m 1) := by
  have ho : IsOpen {t | IsLorentz (m t)} :=
    isOpen_iff_mem_nhds.mpr fun t h =>
      ((hc.tendsto t).eventually (IsLorentz.eventually h)).mono fun _ h => h (hs _)
  have hcl : IsClosed {t | IsLorentz (m t)} := by
    refine isClosed_of_closure_subset fun t h => ?_
    have := mem_closure_iff_nhdsWithin_neBot.mp h
    exact isLorentz_of_tendsto ((hc.tendsto t).mono_left nhdsWithin_le_nhds) (hn _)
      self_mem_nhdsWithin
  have := IsClopen.eq_univ ⟨hcl, ho⟩ ⟨0, ht⟩
  exact this.ge (mem_univ 1)

private theorem neg_stable {a b : ℋ ℝ} (ha : Ev (a < 0)) (hla : K.g.Dom (1 : ℋ ℝ) a)
    (hd : K.g.Dom (b - a) (size K.val)) : Ev (b < 0) := by
  have h : Ev (|b-a| < |a|) := by dominance only [hla, hd, sizeMag K]
  evt [ha, h]
  rw [abs_of_neg ha] at h
  linarith only [h, le_abs_self (b-a)]

variable {A B : ℋ (Mat 4)}

/-- Quantitative nondegeneracy. Negative determinant is enough
for our screen estimates. -/
structure Strong (K : Scale) (A : ℋ (Mat 4)) : Prop where
  symm : Ev A.Symm
  bd : K.g.Dom A 1
  sign : Ev (A.det < 0)
  lo : K.Lo 0 A.det

private theorem Strong.of_adm (h : K.g.Adm B) : Strong K B :=
  ⟨h.temporal.mono (·.lorentz.symm), h.bd, h.temporal.mono (·.lorentz.det_neg),
    (Scale.Bd.zero_iff.mpr h.inv).det_lo (h.temporal.mono (·.lorentz.det))⟩

private theorem Strong.change (ha : Strong K A) (hd : K.g.Dom (B - A) (size K.val))
    (hs : Ev B.Symm) : Strong K B := by
  have b : K.g.Dom B 1 := by dominance only [hd, ha.bd, sizeMag K]
  have d := b.det_sub ha.bd hd
  simp only [one_pow, one_mul] at d
  have l : K.g.Dom (1 : ℋ ℝ) A.det := by dominance only [ha.lo]
  exact ⟨hs, b, neg_stable ha.sign l d, by dominance! only [ha.lo, d, sizeMag K]⟩

-- We use Lorentz stability only here, to apply the symbol estimates
-- at the slow metric. Interpolate by a short nonsingular path.

private theorem adm_change (ha : K.g.Adm B) (hd : K.g.Dom (A - B) (size K.val))
    (hs : Ev A.Symm) : K.g.Adm A := by
  let p : ℋ (unitInterval → Mat 4) := fun t => B + (t : ℝ) • (A - B)
  have hb := Strong.of_adm ha
  have hs' : Ev (∀ t, (p t).Symm) := by
    evt [hb.symm, hs] with hb hs
    exact fun t => hb.add ((hs.sub hb).smul _)
  have hn : Ev (∀ t, (p t).det ≠ 0) := by
    refine Ev.forall_dep.mpr fun t => (hb.change ?_ (hs'.mono (· t))).lo.ne_zero
    simp only [p, add_sub_cancel_left]
    apply smul_dom _ hd
    exact .of_le (by evt []; simpa [abs_of_nonneg t.2.1] using t.2.2)
  have ht : Ev (IsLorentz A) := by
    evt [hn, hs', ha.temporal] with hn hs ha
    have h1 := lorentz_path (m := p) (by unfold p; fun_prop) (by simpa [p] using ha.lorentz) hs hn
    simpa [p] using h1
  have ha' := Scale.Bd.zero_iff.mpr (hb.change hd hs).bd
  have hlo := (hb.change hd hs).lo
  have hi := Scale.Bd.zero_iff.mp (ha'.mat_inv₀ hlo)
  have ht0 := ha.temporal.mono fun h => h.inv_zero_neg
  have ht1 := hi.mat_inv_sub ha.inv hlo.ne_zero (ha.temporal.mono fun h => h.lorentz.det) hd
  simp only [one_mul, mul_one] at ht1
  have hd' : K.g.Dom (A.inv 0 0 - B.inv 0 0) (size K.val) :=
    (ht1.clm (.proj 0)).clm (.proj 0)
  have hf := neg_stable ht0 (adm_time ha) hd'
  refine ⟨?_, ?_⟩
  · evt [ht, hf]
    exact ⟨ht, (A.inv.bil_axis_axis 0 0).trans_lt hf⟩
  · unfold temporalSize Mat.lapse
    have hf' := hf.mono fun h => (neg_pos.mpr h)
    dominance! only [ha', hi, hd', adm_time ha, sizeMag K, hf']

/-! ### Symbol algebra -/

theorem grad_sym {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {d : ℋ ℝ} {f : ℋ (X 4 → F)}
    (h : K.g.Drift (n+1) f x 1 d) : K.g.Sym n (grad4 f) x 1 d :=
  .pi fun i => by simpa [grad4] using h.pd i le_rfl

def tailSq (u : X 4) : ℝ := ∑ i : Fin 3, u i.succ ^ 2

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {n : ℕ∞} {d : ℋ ℝ} {z : ℋ E}

variable {q q' : ℋ (E → WP)} {u u' : ℋ (E → X 4)} {f g : ℋ (E → Mat 4)}

theorem twin_mv (hf : K.g.Twin n f g z 1 d) (hu : K.g.Twin n u u' z 1 d) :
    K.g.Twin n (fun y => (f y).mv (u y)) (fun y => (g y).mv (u' y)) z 1 d :=
  .pi fun i => (hf.apply i).bilinear hu (dotCLM _)

theorem twin_ell (h : K.g.Twin n q q' z 1 d) :
    K.g.Twin n (fun y => (q y).ell) (fun y => (q' y).ell) z 1 d := by
  have hd := h.clm (.snd ℝ _ _)
  refine .pi fun i => .pi fun j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact .fixed _
  · exact (hd.apply _).neg
  · exact (hd.apply _).neg
  · exact (((h.clm (.fst ℝ _ _)).apply _).apply _).neg

private theorem twin_tail (hu : K.g.Twin n u u' z 1 d) :
    K.g.Twin n (fun y => tailSq (u y)) (fun y => tailSq (u' y)) z 1 d := by
  simp only [tailSq, sq]
  have h := hu.clm (X.tailL 3)
  exact h.bilinear h (dotCLM _)

end

/-! ### Coordinate rectangles -/

structure Rect (p : Tube) : Prop where
  width (i) : p.lo i < p.hi i
  param : COn 1 p.param p.box
  coord : COn 1 p.coord p.image
  time : ∀ z ∈ p.box, p.param z 0 = z 0
  left : LeftInvOn p.coord p.param p.box

namespace Rect
variable {p : Tube}

theorem of_maps {H} (h : p.Maps H) : Rect p :=
  ⟨h.width, fun z hz => (h.param z hz).smooth.lower (by decide),
    fun x hx => (h.coord x hx).smooth.lower (by decide), h.time, h.left⟩

theorem compact_box (p : Tube) : IsCompact p.box := isCompact_Icc

variable (h : Rect p) {z : X 4}
include h

theorem compact : IsCompact p.image := (compact_box _).image_of_continuousOn h.param.continuousOn

theorem unique : UniqueDiffOn ℝ p.box := by
  rw [Tube.box, ← pi_univ_Icc]
  exact .univ_pi fun i => uniqueDiffOn_Icc (h.width i)

theorem fd_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X 4 → E} (hz : z ∈ p.box) (he : EqOn f g p.box)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    fderiv ℝ f z = fderiv ℝ g z := by
  rw [← fderivWithin_eq_fderiv (h.unique z hz) hf, fderivWithin_congr he (he hz),
    fderivWithin_eq_fderiv (h.unique z hz) hg]

theorem dp (hz : z ∈ p.box) : DifferentiableAt ℝ p.param z :=
  (h.param z hz).diff1

theorem dc (hz : z ∈ p.box) : DifferentiableAt ℝ p.coord (p.param z) :=
  (h.coord _ (mem_image_of_mem _ hz)).diff1

theorem jac_left (hz : z ∈ p.box) :
    (jac p.coord (p.param z)).mm (jac p.param z) = Mat.one 4 := by
  have e := h.fd_eq hz h.left ((h.dc hz).comp z (h.dp hz)) differentiableAt_id
  rw [← jac_comp (h.dc hz) (h.dp hz), ← jac_id z]
  unfold jac
  unfold Function.comp; rw [e]; rfl

theorem jac_right (hz : z ∈ p.box) :
    (jac p.param z).mm (jac p.coord (p.param z)) = Mat.one 4 := by
  let a := jac p.param z
  let b := jac p.coord (p.param z)
  change a.toMatrix * b.toMatrix = 1
  exact mul_eq_one_comm.mp (h.jac_left hz)

theorem dp_time (hz : z ∈ p.box) (v : X 4) : (jac p.param z).mv v 0 = v 0 := by
  let L : X 4 →L[ℝ] ℝ := .proj 0
  have e : EqOn (L ∘ p.param) L p.box := fun _ => h.time _
  have := h.fd_eq hz e (L.differentiableAt.comp z (h.dp hz)) L.differentiableAt
  rw [fderiv_comp z L.differentiableAt (h.dp hz), L.fderiv, L.fderiv] at this
  rw [jac_mv]
  exact DFunLike.congr_fun this v

theorem dc_time (hz : z ∈ p.box) (v : X 4) : (jac p.coord (p.param z)).mv v 0 = v 0 := by
  rw [← h.dp_time hz ((jac p.coord (p.param z)).mv v), ← Mat.mm_mv, h.jac_right hz, Mat.one_mv]

theorem gradLab (hz : z ∈ p.box) (i) :
    grad4 (p.lab i) (p.param z) = jac p.coord (p.param z) i.succ := by
  funext j
  exact pd_apply j (h.dc hz) _

end Rect

theorem jac_sym {P : ℋ (X 4 → X 4)} {n : ℕ∞}
    (h : K.g.Drift (n+1) P x 1 1) : K.g.Sym n (jac P) x 1 1 :=
  .pi fun i => .pi fun j => ((grad_sym h).apply j).apply i

/-! ### Quantitative nondegeneracy and screen -/

private theorem det_screen {a} (ha : Screen a) :
    a.det = - (a 0 1)^2 * angularDet a := by
  rw [Mat.det, Matrix.det_succ_row _ 1, Finset.sum_eq_single (0 : Fin 4)]
  · rw [Matrix.det_fin_three]
    change (-1 : ℝ)^(1+0 : ℕ) * a 1 0 *
      (a 0 1 * a 2 2 * a 3 3 - a 0 1 * a 2 3 * a 3 2 -
        a 0 2 * a 2 1 * a 3 3 + a 0 2 * a 2 3 * a 3 1 +
        a 0 3 * a 2 1 * a 3 2 - a 0 3 * a 2 2 * a 3 1) = _
    rw [ha.1 2 1, ha.1 3 1, ha.1 3 2, ha.1 1 0, ha.2 2 (by decide), ha.2 3 (by decide)]
    unfold angularDet; ring
  · intro j _ hj
    have : a.toMatrix 1 j = 0 := ha.2 j hj
    rw [this, mul_zero, zero_mul]
  · simp

theorem Strong.screen (ha : Strong K A) (hs : Ev (Screen A)) :
    Ev (0 < angularDet A) ∧ K.Lo 0 (angularDet A) ∧ K.Lo 0 (A 0 1) := by
  have e := hs.mono fun h => det_screen h
  have b (i j : Fin 4) : K.g.Dom (A i j) 1 := (ha.bd.clm (.proj i)).clm (.proj j)
  have c : K.g.Dom (angularDet A) 1 := by
    unfold angularDet
    dominance! only [b 2 2, b 3 3, b 2 3]
  refine ⟨?_, ?_, ?_⟩
  · evt [e, ha.sign] with e h
    by_contra! hn
    exact (e.ge.trans_lt h).not_ge
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) hn)
  · dominance! only [ha.lo, e, b 0 1]
  · dominance! only [ha.lo, e, c]

theorem Strong.push {C : ℋ (Mat 4)} (ha : Strong K A) (hb : K.g.Dom B 1)
    (hc : K.g.Dom C 1) (he : Ev (B.mm C = Mat.one 4)) :
    Strong K (A.pull B.tp) := by
  have e : Ev (B.det * C.det = 1) := by evt [he]; rw [← Mat.det_mm, he, Mat.det_one]
  have l : K.Lo 0 B.det := by dominance! only [e, hc.det]
  refine ⟨ha.symm.mono (fun h => h.pull _), by simpa using ha.bd.pull hb.tp, ?_, ?_⟩
  · evt [l.ne_zero, ha.sign] with l h
    rw [Mat.det_pull, Mat.det_tp]
    exact mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero l)
  · simp only [Mat.det_pull, Mat.det_tp]
    dominance! only [ha.lo, l]

theorem ell_wp {b : Ten ℝ} (ht : Temporal (unpack b)) :
    (wp b).ell = normalizer b • Mat.inv (unpack b) := by
  rw [normalizer, invTen_unpack]
  exact ht.ell_wpOf

private theorem metric_strong {b : ℋ (Ten ℝ)} (hb : K.g.Adm (unpack b)) :
    Strong K (wp b).ell := by
  have eq := hb.temporal.mono fun h => h.ell_wpOf
  change Ev ((wp b).ell = _) at eq
  have lt := adm_time hb
  have t : K.g.Dom (Mat.inv (unpack b) 0 0) 1 := (hb.inv.clm (.proj 0)).clm (.proj 0)
  have nt := hb.temporal.mono fun h => h.inv_zero_neg.ne
  have s : K.g.Dom (Mat.inv (unpack b) 0 0)⁻¹ 1 := by dominance! only [lt]
  refine ⟨?_, (smul_dom s hb.inv).congr (eq.mono fun h => h.symm), ?_, ?_⟩
  · evt [eq, hb.temporal] with eq h
    rw [eq]; exact h.lorentz.symm.inv.smul _
  · evt [eq, hb.temporal, nt] with eq h nt
    rw [eq, Mat.det_smul, Mat.det_inv]
    exact mul_neg_of_pos_of_neg (Even.pow_pos (by decide) (inv_ne_zero nt))
      (inv_neg''.mpr h.lorentz.det_neg)
  · have e := eq.mono fun h => congrArg Mat.det h
    simp only [Mat.det_smul, Mat.det_inv] at e
    dominance! only [e, hb.bd.det, t, nt, hb.temporal.mono fun h => h.lorentz.det]

/-- Push column identity. -/
theorem push_col (a b : Mat 4) (i j) :
    a.pull b.tp i j = b.mv (a.mv (b j)) i := by
  simp [Mat.pull, Mat.mm, Mat.tp, Mat.mv]

theorem screen_of_mv {a b : Mat 4} (ha : a.Symm)
    (h : ∀ i : Fin 3, b.mv (a.mv (b 1)) i.succ = 0) :
    Screen (a.pull b.tp) := by
  refine ⟨ha.pull _, fun j hj => ?_⟩
  rw [ha.pull b.tp 1 j, push_col]
  cases j using Fin.cases
  · contradiction
  · exact h _

private def plane : Mat 4 := fun i j => if i = j ∧ i ≠ 0 then 1 else 0

private theorem adjusted_ell (q : WP) (u : X 4) :
    (adjusted q u).ell = q.ell - (q.ell.bil u u / tailSq u) • plane := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [adjusted, WP.ell, WP.c, WP.d, plane, tailSq, mul_ite, add_comm, sub_eq_add_neg]

private theorem adjusted_symm {q : WP} (h : q.ell.Symm) (u : X 4) :
    (adjusted q u).ell.Symm := by
  have hp : plane.Symm := by
    intro i j
    obtain rfl | h := eq_or_ne i j
    · rfl
    · simp [plane, h, Ne.symm h]
  rw [adjusted_ell]; exact h.sub (hp.smul _)

private theorem adjusted_null (q : WP) {u : X 4} (hu : tailSq u ≠ 0) :
    (adjusted q u).ell.bil u u = 0 := by
  have e : plane.bil u u = tailSq u := by
    simp [Mat.bil, Fin.sum_univ_succ, plane, tailSq, sq]
  rw [adjusted_ell, Mat.sub_bil, Mat.smul_bil, e, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]

private theorem adjusted_of_zero (q : WP) {u : X 4} (h : q.ell.bil u u = 0) :
    (adjusted q u).ell = q.ell := by rw [adjusted_ell, h, zero_div, zero_smul, sub_zero]

/-- Phase gradient, ray vector and speed. -/
def xi (p : Packet) := grad4 p.φ
def cone (p : Packet) (x) := (p.opt x).ell
def ray (p : Packet) (x) := (cone p x).mv (xi p x)
def speed (p : Packet) (x) := ray p x 0
def velocity (p : Packet) (x) := (speed p x)⁻¹ • ray p x

def xi₀ (p : Packet) := grad4 (p.lab 0)
def cone₀ (p : Packet) (b : TenF) (x) := (adjusted (wp (b x)) (xi₀ p x)).ell
def ray₀ (p : Packet) (b : TenF) (x) := (cone₀ p b x).mv (xi₀ p x)

/-- Spatial label velocity on image, with the reference zero
subtracted (so we needn't discuss through-boundary null jets). -/
def breeze (p : Packet) (b : TenF) (x) (i : Fin 3) :=
  (speed p x)⁻¹ *
    ((jac p.coord x).mv (ray p x) i.succ - (jac p.coord x).mv (ray₀ p b x) i.succ)

structure Optics (K : Scale) (H : ℋ ℝ) (p : ℋ Packet) (b : ℋ TenF) : Prop extends Overhead K H where
  ref : Ev (p.Optical H b)
  slow : Ev (∀ x ∈ p.image, Jets 5 (p.slow - b) x (size K.val))
  phase : Ev (∀ x ∈ p.image, Jets 5 (p.φ - p.lab 0) x (size K.val))

variable {p : ℋ Packet} {b : ℋ TenF}

namespace Optics
variable (h : Optics K H p b)
include h

theorem rect : Ev (Rect p.toTube) := h.ref.mono fun h => .of_maps h.toMaps

theorem dp {z : ℋ (X 4)} (hz : Ev (z ∈ p.box)) : K.g.Drift 5 p.param z 1 1 :=
  map_drift ((h.ref.and hz).mono fun h => h.1.param _ h.2) h.dom

variable (hx : Ev (x ∈ p.image))
include hx

theorem dc : K.g.Drift 5 p.coord x 1 1 :=
  map_drift ((h.ref.and hx).mono fun h => h.1.coord _ h.2) h.dom

theorem slow_twin : K.g.Twin 5 p.slow b x 1 (size K.val) := by
  have hb : K.g.Sym 5 b x 1 1 := jet_sym ((h.ref.and hx).mono fun h => h.1.ref _ h.2) h.dom
  have hd := jet_sym (K := K) ((h.slow.and hx).mono fun h => h.1 _ h.2) .refl
  refine ⟨(((hd.mono (sizeDom K)).add hb).congr ?_), hb, hd⟩
  simp

theorem phase_sym : K.g.Sym 5 (p.φ - p.lab 0) x 1 (size K.val) :=
  jet_sym ((h.phase.and hx).mono fun h => h.1 _ h.2) .refl

private theorem lab : K.g.Drift 5 (p.lab 0) x 1 1 := (h.dc hx).clm (.proj 1)

theorem drift : K.g.Drift 5 p.φ x 1 1 :=
  (((h.phase_sym hx).mono (sizeDom K)).drift.add (h.lab hx)).congr (by simp)

theorem xi_pair : K.g.Twin 4 (xi p) (xi₀ p) x 1 (size K.val) := by
  refine ⟨grad_sym (h.drift hx), grad_sym (h.lab hx), (grad_sym (h.phase_sym hx).drift).congr ?_⟩
  evt [(h.drift hx).uc 1 (by decide), (h.lab hx).uc 1 (by decide)] with hp hl
  filter_upwards [hp.ev_nat, hl.ev_nat] with y hp hl
  funext i
  exact (pd_sub i hp.diff1 hl.diff1).symm

theorem ref_adm : K.g.Adm (tensor b x) :=
  adm_safe (h.slow_twin hx).right.val ((h.ref.and hx).mono fun h => h.1.safe _ h.2) h.dom

theorem slow_adm : K.g.Adm (tensor p.slow x) :=
  adm_change (h.ref_adm hx) ((h.slow_twin hx).clm unpackCLM).diff
    (by evt []; exact unpack_symm _)

/-- Work back at the corresponding label. -/
private theorem lift : ∃ z : ℋ (X 4), Ev (z ∈ p.box) ∧ Ev (x = p.param z) := by
  refine ⟨p.coord x, Ev.and_iff.mp ?_⟩
  evt [h.rect, hx] with h hx
  obtain ⟨z, hz, e⟩ := hx
  rw [← e, h.left hz]
  exact ⟨hz, rfl⟩

private theorem ref_tail : K.g.Dom (1 : ℋ ℝ) (tailSq (xi₀ p x)) := by
  obtain ⟨z, hz, e⟩ := h.lift hx
  let v := axis (X 4) (1 : Fin 4)
  let w : ℋ (X 4) := (jac p.param z).mv v
  have b : K.g.Dom w 1 := by
    simpa using (jac_sym (n := 4) (h.dp hz)).val.mv (.const v)
  have bt : K.g.Dom (tailSq w) 1 := by
    unfold tailSq
    refine Gauge.Dom.sum _ fun i _ => ?_
    simpa using (b.clm (.proj i.succ)).pow 2
  have ee : Ev (1 ≤ tailSq (xi₀ p x) * tailSq w) := by
    evt [h.rect, hz, e] with h hz e
    rw [e, xi₀, h.gradLab hz]
    have h0 : w 0 = 0 := (h.dp_time hz v).trans (by simp [v])
    have h1 : (jac p.coord (p.param z)).mv w 1 = 1 := by
      unfold w; rw [← Mat.mm_mv, h.jac_left hz, Mat.one_mv]; simp [v]
    rw [Mat.mv, Fin.sum_univ_succ, h0, mul_zero, zero_add] at h1
    simpa [h1, tailSq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 => jac p.coord (p.param z) 1 i.succ) (fun i => w i.succ)
  dominance! only [ee, bt]

theorem tail : K.g.Dom (1 : ℋ ℝ) (tailSq (xi p x)) := by
  dominance! only [(twin_tail (h.xi_pair hx)).diff, h.ref_tail hx, sizeMag K]

theorem cone_pair : K.g.Twin 4 (cone p) (cone₀ p b) x 1 (size K.val) := by
  have hq := twin_ell (tw_wp (tw_lower (l := 4) (h.slow_twin hx) (by decide))
    (h.slow_adm hx) (h.ref_adm hx))
  have hu := h.xi_pair hx
  have ht := (twin_tail hu).inv (h.tail hx) (h.ref_tail hx)
  unfold cone Packet.opt cone₀
  simp only [adjusted_ell, Mat.bil_eq_dot, div_eq_mul_inv]
  exact hq.sub (((hu.bilinear (twin_mv hq hu) (dotCLM _)).mul ht).smul (.fixed plane))

theorem ray_pair : K.g.Twin 4 (ray p) (ray₀ p b) x 1 (size K.val) :=
  twin_mv (h.cone_pair hx) (h.xi_pair hx)

theorem null : Ev ((cone p x).bil (xi p x) (xi p x) = 0) :=
  ((h.tail hx).ne_of_ne (by simp)).mono fun h => adjusted_null _ h

private theorem ref_eq :
    Ev (cone₀ p b x = (wp (b x)).ell ∧
      ∀ i : Fin 3, (jac p.coord x).mv (ray₀ p b x) i.succ = 0) := by
  evt [h.ref, hx] with h hx
  have ht := (h.safe _ hx).temporal
  have e (i) : (wp (b x)).ell.bil (grad4 (p.lab i) x) (xi₀ p x) = 0 := by
    rw [ell_wp ht, Mat.smul_bil, ht.lorentz.symm.inv.bil]
    exact smul_eq_zero_of_right _ (h.null x hx i)
  have e₀ : cone₀ p b x = _ := adjusted_of_zero _ (e 0)
  refine ⟨e₀, fun i => ?_⟩
  rw [ray₀, e₀]
  have j : grad4 (p.lab i) x = jac p.coord x i.succ :=
    funext fun _ => pd_apply _ ((h.coord _ hx).smooth.diff (by decide)) _
  specialize e i
  rw [Mat.bil_eq_dot, j] at e
  exact e

theorem strong : Strong K (cone p x) := by
  refine (metric_strong (h.ref_adm hx)).change ((h.cone_pair hx).diff.congr ?_) ?_
  · exact (h.ref_eq hx).mono fun he => congrArg (_ - ·) he.1
  · exact (metric_strong (h.slow_adm hx)).symm.mono fun h => adjusted_symm h _

/-- Time really parametrizes the rays. Quantitative lower bound
from pushing the reference matrix to the reference box (reference ray
speed becomes the nonvanishing entry A(0,1)); then perturb. -/
theorem swift : K.Lo 0 (speed p x) := by
  obtain ⟨z, hz, e⟩ := h.lift hx
  have g := metric_strong (h.ref_adm hx)
  have hi : Ev ((jac p.coord x).mm (jac p.param z) = Mat.one 4) := by
    evt [h.rect, e, hz] with h e hz
    rw [e, h.jac_left hz]
  have s := g.push (jac_sym (n := 4) (h.dc hx)).val (jac_sym (n := 4) (h.dp hz)).val hi
  have hm : Ev ((wp (b x)).ell.mv (jac p.coord x 1) = ray₀ p b x) := by
    evt [h.ref_eq hx, h.rect, e, hz] with he h e hz
    rw [ray₀, he.1, xi₀, e, h.gradLab hz]; rfl
  have l := (s.screen (by
    evt [hm, g.symm, h.ref_eq hx] with hm hg he
    apply screen_of_mv hg; rw [hm]; exact he.2)).2.2
  have l' : K.Lo 0 (ray₀ p b x 0) := l.congr (by
    evt [hm, h.rect, e, hz] with hm h e hz
    rw [push_col, hm, e, h.dc_time hz])
  unfold speed
  dominance! only [((h.ray_pair hx).apply 0).diff, l', sizeMag K]

theorem speed_sym : K.g.Sym 4 (speed p) x 1 1 :=
  ((h.ray_pair hx).apply 0).left

theorem invspeed_sym : K.g.Sym 4 (fun y => (speed p y)⁻¹) x 1 1 := by
  have hs := h.swift hx
  simpa only [inv_one] using (h.speed_sym hx).inv (by dominance only [hs]) hs.ne_zero

theorem breeze_sym : K.g.Sym 4 (breeze p b) x 1 (size K.val) := by
  have hj := twin_mv (.same (jac_sym (h.dc hx))) (h.ray_pair hx)
  apply Gauge.Sym.pi
  intro i
  unfold breeze
  simpa only [one_mul] using (h.invspeed_sym hx).mul (hj.apply i.succ).sub_sym

omit hx in
theorem motion {z : ℋ (X 4)} (hz : Ev (z ∈ p.box)) :
    Ev ((jac p.param z).mv (X.cons 1 (breeze p b (p.param z))) =
      velocity p (p.param z)) := by
  have hx := hz.mono fun hz => mem_image_of_mem p.param hz
  evt [h.rect, hz, h.ref_eq hx, (h.swift hx).ne_zero] with h hz he hn
  suffices X.cons 1 (breeze p b (p.param z)) =
      (jac p.coord (p.param z)).mv (velocity p (p.param z)) by
    rw [this, ← Mat.mm_mv, h.jac_right hz, Mat.one_mv]
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [h.dc_time hz]
    exact (inv_mul_cancel₀ hn).symm
  | succ i =>
    rw [velocity, Mat.mv_smul]
    simp [breeze, he.2]

theorem adjustment_cost (he : Ev (|p.eik x| ≤ K.val⁻¹)) :
    K.g.Dom (cone p x - (wp (p.slow x)).ell) K.val⁻¹ := by
  have ht := h.slow_adm hx
  have r : K.g.Dom
      (normalizer (p.slow x) * p.eik x / tailSq (xi p x)) K.val⁻¹ := by
    have hn := (tw_norm (h.slow_twin hx) ht (h.ref_adm hx)).left.val
    dominance! only [hn, he, h.tail hx]
  have a := (r.smul (.const plane)).neg
  simp only [mul_one] at a
  refine a.congr ?_
  evt [ht.temporal] with ht
  rw [cone, Packet.opt, adjusted_ell, sub_right_comm, sub_self, zero_sub,
    ell_wp ht, Mat.smul_bil]
  rfl

end Optics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
