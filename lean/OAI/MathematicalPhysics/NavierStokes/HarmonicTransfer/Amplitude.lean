module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SheetCirculation.Record
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SheetCirculation.TransportingAnalyticString
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Fare
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Combinatorics.Fin
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace SheetCirculation

open Set Motion
open scoped Matrix

/-! ## Detuned pitch -/

private theorem cash_angle (j) : ‖angle j‖ ≤ 1 := by
  fin_cases j <;> simp [angle]

private theorem angle_defect : Defect 1 angle := by
  constructor
  · intro j; rw [one_mul]; exact cash_angle _
  · simp [angle]

section

variable {l : Motion} {h : Back}

/-- In a frame whose horizontal block is near identity
and speed-coordinate offset vanishes, pushforward is harmless on
horizontal vectors. -/
private theorem horizontal_defect (hh : h.Good l) (hq : h.B 2 = 0)
    (hz : ∀ j, ‖TrigonometricField.dz (h.B j)‖ < 1) (ha : ∀ j, ‖da (h.B j)‖ < 1) :
    Defect 1 (h.push angle) := by
  let v := h.push angle
  have e (j) : v j + along v (h.B j) = angle j := by
    have hp : h.pull v = angle := hh.pull_push angle
    rw [Back.pull, Back.jac, Matrix.add_mulVec, Matrix.one_mulVec] at hp
    rw [← hp, along_sum, Pi.add_apply]
    exact congrArg (v j + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hq' : v 2 = 0 := by
    have a := e 2
    simp only [hq, along, map_zero, mul_zero, add_zero] at a
    exact a
  have near (r : ℝ) (hr : 0 < r) (hv : ‖v‖ ≤ r) j : ‖v j - angle j‖ < r := by
    rw [← e, ← sub_sub, sub_self, zero_sub, norm_neg, along, hq', zero_mul, add_zero]
    have hle i := (norm_le_pi_norm v i).trans hv
    exact (um_add' (norm_mul_le_of_le (hle 0) le_rfl) (norm_mul_le_of_le (hle 1) le_rfl)).trans_lt
      (max_lt (mul_lt_of_lt_one_right hr (hz _)) (mul_lt_of_lt_one_right hr (ha _)))
  have small : ‖v‖ ≤ 1 := by
    by_contra! hb
    have pos := zero_lt_one.trans hb
    exact lt_irrefl _ ((pi_norm_lt_iff pos).mpr fun j =>
      um_pass_lt (near _ pos le_rfl _) ((cash_angle j).trans_lt hb))
  refine angle_defect.change fun j => ?_
  rw [one_mul, one_mul]
  exact near _ zero_lt_one small j

private theorem offset_unique (hc : l.Cruise) {f g a y : PhysQ}
    (hf : l.D f = y) (hf' : TrigonometricField.Silent (f - a))
    (hg : l.D g = y) (hg' : TrigonometricField.Silent (g - a)) : f = g := by
  have h := hf'.sub hg'
  rw [sub_sub_sub_cancel_right] at h
  exact sub_eq_zero.mp (hc.eq_zero (by rw [D_sub, hf, hg, sub_self])
    fun x hx ht => h x hx (ht.symm ▸ early_start))

variable [Challenge] [AxisymmetricTransport] [Vacuum] [Birth] {b : Block} {i : Strip} {p : Post}

private theorem detuned_defect (hp : p.Weld b i .wet l)
    (ht : track b i ≠ .compact) (hh : Back.Complete b i .wide (track b i) h l) :
    Defect 1 (h.push angle) := by
  obtain ⟨hw, _, z, a, hz, ha, hzz, hza, haz, haa, sz, sa⟩ := hp.detuned ht
  have c := hp.cruise
  have h₀ := offset_unique c (hh.offset 0) (hh.sil_B 0) hz sz
  have h₁ := offset_unique c (hh.offset 1) (hh.sil_B 1) ha
    (by change TrigonometricField.Silent (a - 0); rwa [sub_zero])
  have h₂ : h.B 2 = 0 := offset_unique c (hh.offset 2) (hh.sil_B 2)
    (by change _ = -l.w; rw [hw, neg_zero, D_zero])
    (by change TrigonometricField.Silent (0 - (0 : PhysQ)); rw [sub_zero]; exact .zero)
  apply horizontal_defect hh.toGood h₂
  · apply cases_fin_three
    · rwa [h₀]
    · rwa [h₁]
    · rw [h₂, map_zero, norm_zero]; exact zero_lt_one
  · apply cases_fin_three
    · rwa [h₀]
    · rwa [h₁]
    · rw [h₂, map_zero, norm_zero]; exact zero_lt_one

end

/-! ## Compact pitch -/

section
variable {l : Motion} {f : PhysQ} {a b : ℝ}

private theorem propagate (hc : l.Cruise)
    (h : ∀ x ∈ physQ.dom, Early (Frame.t x) → ‖f x‖ ≤ a)
    (hp : ∀ {p s t}, l.Route (uIcc s t) p → ‖f (p t) - f (p s)‖ ≤ b) :
    ‖f‖ ≤ max b a := by
  refine TrigonometricField.norm_le fun x hx => ?_
  obtain ⟨p, px, r⟩ := hc.route hx Time.start_mem
  rw [uIcc_comm] at r
  have hz := h _ (r.maps left_mem_uIcc) ((r.time _ left_mem_uIcc).symm ▸ early_start)
  exact px ▸ um_pass (le_max_of_le_left (hp r)) (le_max_of_le_right hz)

private theorem propagate_D (hc : l.Cruise)
    (h : ∀ x ∈ physQ.dom, Early (Frame.t x) → ‖f x‖ ≤ a)
    (hd : ‖l.D f‖ ≤ b) : ‖f‖ ≤ max (‖emissionTimescale‖ * b) a :=
  propagate hc h fun r =>
    (r.bound (fun _ _ => cash_eval hd _)).trans
      (mul_le_mul_of_nonneg_right r.length ((norm_nonneg _).trans hd))

end

private abbrev tax := Real.exp (-0.001)
private abbrev spare := Real.exp (-200)

/-- Ingredients for a stable comparison. `m` is the fixed motion. -/
private structure Stable (l m : Motion) (h : Back) : Prop where
  frame : h.Good l
  seam : Muted (h.pull angle - angle)
  early_d : ∀ x ∈ physQ.dom, Early (Frame.t x) → ‖h.d x - 1‖ ≤ spare
  jac (i j) : ‖h.jac i j‖ ≤ Real.exp 11
  cruise : l.Cruise
  forward : l.Forward
  div : ∀ x ∈ physQ.dom, ‖l.div x‖ ≤ tax / zSpan (Frame.z x)
  delta (j) : Wake.Bound .wide Wake.output ((l.vel - m.vel) j)

section

variable {l m : Motion} {h : Back} {v : Arrow}

private theorem dot {u : Arrow} {a b : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ a) (hv : ∀ j, ‖v j‖ ≤ b) : ‖u ⬝ᵥ v‖ ≤ a * b := by
  rw [dotProduct, Fin.sum_univ_three]
  have term j := norm_mul_le_of_le (hu j) (hv j)
  exact um_add (um_add (term _) (term _)) (term _)

private theorem norm_along {f : PhysQ} {a b : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ a) (hf : ∀ j, ‖pde j f‖ ≤ b) :
    ‖along v f‖ ≤ a * b := by
  rw [along_sum]
  exact dot hv hf

private theorem div_change :
    l.div - m.div = pde 0 ((l.vel - m.vel) 0) + pde 1 ((l.vel - m.vel) 1) +
      pde 2 ((l.vel - m.vel) 2) := by
  simp only [Pi.sub_apply, map_sub, ← add_sub_add_comm]
  rfl

private theorem bracket_scale (d : PhysQ) (j) :
    l.bracket (d • v) j = l.D d * v j + d * l.bracket v j := by
  rw [bracket_eq, Matrix.mulVec_smul, bracket_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D_mul, add_sub_assoc, mul_sub]

private theorem pull_scale (d : PhysQ) (j) : h.pull (d • v) j = d * h.pull v j := by
  rw [Back.pull, Matrix.mulVec_smul]
  rfl

namespace Stable

private theorem bracketed (s : Stable l m h) (hv : Curl m v) (j) :
    l.bracket (h.d • v) j =
      h.d * ((l.div - m.div) * v j + (l.bracket v - m.bracket v) j) := by
  rw [bracket_scale, s.frame.volume, Pi.sub_apply, hv.bracket, sub_neg_eq_add,
    sub_mul, ← add_assoc, add_right_comm _ (l.bracket v j), sub_add_cancel,
    mul_comm l.div h.d, mul_assoc, ← mul_add]

private theorem early_cost (s : Stable l m h) (hv : Curl m v) (j) :
    ∀ x ∈ physQ.dom, Early (Frame.t x) →
      ‖(h.pull (h.d • v) - angle) j x‖ ≤ spare := by
  have hm : Muted (h.pull v - angle) := by
    rw [← sub_add_sub_cancel _ (h.pull angle)]
    apply Muted.add _ s.seam
    rw [Back.pull, Back.pull, ← Matrix.mulVec_sub]
    exact Muted.matrix hv.seam _
  intro x hx he
  have e : h.pull v j x = angle j x := sub_eq_zero.mp (hm j x hx he)
  simp only [Pi.sub_apply, pull_scale, TrigonometricField.sub_apply,
    TrigonometricField.mul_apply, e, ← sub_one_mul]
  exact (norm_mul_le_of_le (s.early_d x hx he) (cash_eval (cash_angle j) _)).trans (mul_one _).le

private theorem volume (s : Stable l m h) : ‖h.d‖ ≤ 1 ∧ ‖h.d - 1‖ ≤ tax := by
  have e : ‖h.d - 1‖ ≤ max (tax * ‖h.d‖) spare := by
    refine propagate s.cruise (fun x hx he => s.early_d x hx he) fun r => ?_
    apply r.toll s.forward
    intro u hu
    rw [D_sub, D_one, sub_zero, s.frame.volume, TrigonometricField.mul_apply, mul_div_right_comm]
    exact norm_mul_le_of_le (s.div _ (r.maps hu)) (h.d.norm_apply_le _)
  have a : ‖h.d‖ ≤ 1 := by
    by_contra! bad
    exact lt_irrefl _ (um_pass_lt
      (e.trans_lt (max_lt (mul_lt_of_lt_one_left (zero_lt_one.trans bad) (by tfast))
        (lt_of_le_of_lt (by tfast) bad))) (norm_one.trans_lt bad))
  exact ⟨a, e.trans (max_le (mul_le_of_le_one_right (by tfast) a) (by tfast))⟩

private theorem inverse (s : Stable l m h) (i j) :
    ‖h.inv i j‖ ≤ Real.exp 22 := by
  simp only [Back.inv, Matrix.smul_apply, smul_eq_mul, adjugate_entry]
  have f := s.jac
  exact (um_mul_left s.volume.1 (um_sub
    (norm_mul_le_of_le (f _ _) (f _ _)) (norm_mul_le_of_le (f _ _) (f _ _)))).trans (by tfast)

private theorem cost (s : Stable l m h) (hv : Curl m v) (j) :
    ‖(h.pull (h.d • v) - angle) j‖ ≤ spare := by
  have d i := (s.delta i).norm
  have dd i k := (pde_bound (s.delta i) k).norm
  have vv i := (hv.bound i).norm
  have b i : ‖l.bracket (h.d • v) i‖ ≤ Real.exp (-250) := by
    rw [s.bracketed hv, bracket_delta, div_change]
    have div := um_add (um_add (dd 0 0) (dd 1 1)) (dd 2 2)
    have a := norm_along d (fun k => (pde_bound (hv.bound i) k).norm)
    exact (um_mul_left s.volume.1 (um_add' (norm_mul_le_of_le div (vv i))
      (um_sub' a (norm_along vv (dd i))))).trans (by tfast)
  have f : ‖l.D ((h.pull (h.d • v) - angle) j)‖ ≤ Real.exp 11 * Real.exp (-250) := by
    rw [Pi.sub_apply, D_sub, D_angle, sub_zero, ← s.frame.pull_bracket]
    exact dot (s.jac j) b
  exact (propagate_D s.cruise (s.early_cost hv j) f).trans (by tfast)

private theorem transfer (s : Stable l m h) (hv : Curl m v)
    {k} (hk : Defect k v) (hk' : ‖k‖ ≤ 1) :
    Defect k (h.push angle) := by
  refine hk.change fun j => ?_
  have e : ‖h.d * v j - h.push angle j‖ ≤ Real.exp 22 * spare := by
    have hq : h.push (h.pull (h.d • v) - angle) = h.d • v - h.push angle := by
      rw [Back.push, Matrix.mulVec_sub, ← Back.push, s.frame.push_pull]
      rfl
    change ‖(h.d • v - h.push angle) j‖ ≤ _
    rw [← hq]
    exact dot (s.inverse j) (s.cost hv)
  rw [← sub_add_sub_cancel _ (k * (h.d * v j)),
    ← mul_sub, mul_left_comm k h.d, ← sub_one_mul]
  rw [norm_sub_rev] at e
  exact (um_add' (um_mul_left hk' e) (um_mul_right s.volume.2 (hk.norm j))).trans_lt (by tfast)

end Stable
end

/-! ## Obtaining stability -/

variable {b : Block} {i : Strip} {l : Motion} {h : Back}

private theorem sil_eq {f g : PhysQ} (hs : TrigonometricField.Silent (f - g))
    {x} (hx : x ∈ physQ.dom) (he : Early (Frame.t x)) : f x = g x :=
  sub_eq_zero.mp (hs x hx he)

section
variable [AxisymmetricTransport] [BedEst]

private theorem d_init (hh : Back.Complete b i .wide (track b i) h l) :
    ∀ x ∈ physQ.dom, Early (Frame.t x) → ‖h.d x - 1‖ ≤ spare := by
  let j := 1 + Packet.dz (AxisymmetricTransport.shift b i)
  have hj : ‖j - 1‖ ≤ spare :=
    add_sub_cancel_left 1 (Packet.dz (AxisymmetricTransport.shift b i)) ▸
      (BedEst.norm_dz_shift ..).trans (by tfast)
  have hd : ‖Ring.inverse j - 1‖ ≤ spare :=
    (norm_inverse_sub_one_le (hj.trans_lt (by tfast))).trans hj
  intro x hx he
  rw [sil_eq hh.sil_d hx he]
  have a := cash_eval ((deckQ.norm_play_le _).trans hd) x
  rw [map_sub, deckQ.play_one] at a
  exact a

variable [Challenge] [Vacuum] [Birth] {p : Post}
  [Layout] [KPop] [DPop] [PadPop] [BedProfile] [WideOnly]

private theorem shift_init (hp : p.Weld b i .wet l) (hu : ‖l.u‖ ≤ 1)
    {x} (hx : x ∈ physQ.dom) (he : Early (Frame.t x)) :
    ‖Packet.playQ (AxisymmetricTransport.shift b i) x‖ ≤ ‖emissionTimescale‖ := by
  have u := cash_eval hu x
  rw [sil_eq hp.sil_u hx he, Packet.Sole.single (BedEst.base_u ..).only,
    Packet.playQ_single _ hx] at u
  let z := deckQ.base x
  have v : ‖AxisymmetricTransport.v0 b i 0 z‖ ≤ 1 := by
    have d := (Packet.norm_at_le _ 0 z).trans (BedEst.norm_u_sub b i)
    change ‖AxisymmetricTransport.u b i 0 z - AxisymmetricTransport.v0 b i 0 z‖ ≤ _ at d
    rw [norm_sub_rev] at d
    exact um_transfer u d (by tfast)
  have t : ‖((AxisymmetricTransport.origin - Frame.t z : 𝓡) : 𝓒)‖ ≤ ‖emissionTimescale‖ := by
    rw [norm_algebraMap', AxisymmetricTransport.origin, ite_eq_left WideOnly.eq, zero_sub, norm_neg]
    exact Time.norm_le hx.1.1.1.1.1
  have d := (Packet.norm_at_le _ 0 z).trans (BedEst.norm_del b i)
  rw [Packet.Sole.single (BedEst.base_shift ..).only,
    Packet.playQ_single _ hx, BedProfile.shift_apply _ _ (deckQ.dom hx)]
  exact um_add (um_mul_right t v) (d.trans (by tfast))

private theorem jac_cost (hp : p.Weld b i .wet l)
    (hh : Back.Complete b i .wide (track b i) h l) (ht : track b i = .compact)
    (hv : ∀ j, ‖l.vel j‖ ≤ 1) (j k) : ‖h.jac j k‖ ≤ Real.exp 11 := by
  have init x (hx : x ∈ physQ.dom) (he : Early (Frame.t x)) : ‖h.B j x‖ ≤ ‖emissionTimescale‖ := by
    rw [sil_eq (hh.sil_B _) hx he]
    have z : ‖(0 : PhysQ) x‖ ≤ ‖emissionTimescale‖ := by simp [Real.exp_nonneg]
    cases j using cases_fin_three
    · exact shift_init hp (hv 0) hx he
    · exact z
    · exact z
  have der : ‖l.D (h.B j)‖ ≤ 1 := by rw [hh.offset, norm_neg]; exact hv j
  have b := propagate_D (hp.cruise) init der
  have f := hh.fit_B j
  rw [ht] at f
  have g := (pde_bound (f.trainBound.train.bound_one b) k).norm
  have id : ‖(1 : Matrix _ _ PhysQ) j k‖ ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
  exact (um_add' id g).trans (by tfast)

end

variable [AxisymmetricTransport] [BedEst] [Challenge] [Vacuum] [Birth] [Layout]
  [KPop] [DPop] [PadPop] [BedProfile] [WideOnly]
  [Wake.TransportLaw] [Spool] {x : Request}

private theorem stable (hp : x.post.Weld b i .wet (x.rel b i)) (hh : FrameOf b i x h)
    (ht : track b i = .compact)
    {r : Wake.Reference} (hr : r.Good) (hc : Wake.Carried .wide r (x.rel b i)) :
    Stable (x.rel b i) r.motion h := by
  have d : ∀ j, Wake.Bound .wide Wake.output (((x.rel b i).vel - r.motion.vel) j) :=
    cases_fin_three ((hc.u hr).base WideOnly.eq) (hc.v hr) (hc.w hr)
  have nominal : ∀ j, ‖r.motion.vel j‖ ≤ 1 :=
    cases_fin_three (hr.motion_u .wide).norm (hr.motion_v .wide).norm (hr.motion_w .wide).norm
  have v j : ‖(x.rel b i).vel j‖ ≤ 1 :=
    um_transfer (nominal j) (d j).norm (by tfast)
  refine ⟨hh.toGood, muted_pull hh, d_init hh, jac_cost hp hh ht v, hp.cruise,
    forward_near hr.forward ((d 0).norm.trans_lt (by tfast)), ?_, d⟩
  intro y hy
  have c : Wake.Carried World.wet.width r (x.rel b i) := by rwa [World.wet_wide]
  exact (Wake.TransportLaw.divergence .wet hr c y hy).trans
    (div_le_div_of_nonneg_left (by tfast) (zSpan_pos _) (le_max_right ..))

variable [SceneRule] [Spool.Law] [Anchored]

/-- The released strings admit a common pitch. -/
theorem exists_pitch (b i) :
    ∃ k, Pitch (track b i) k ∧
      ∀ x, Good b i x → ∀ h, FrameOf b i x h → Defect k (h.push angle) := by
  have hp x (hx : Good b i x) := (Spool.Law.service b i).weld _ hx.box .wet
  by_cases ht : track b i = .compact
  · obtain ⟨r, hr, hc⟩ := Anchored.cert ht
    obtain ⟨v, k, hv, hk, hd⟩ := reference hr
    refine ⟨k, by rwa [ht], ?_⟩
    intro x hx h hh
    exact (stable (hp x hx) hh ht hr.toGood (hc _ hx.box)).transfer hv hd hk.fit.norm
  · exact ⟨1, ⟨TrackFit.one,
      fun x _ => by rw [TrigonometricField.one_apply, cre_one]; exact zero_lt_one⟩,
      fun x hx _ hh => detuned_defect (hp x hx) ht hh⟩

end SheetCirculation

/-! ## Charge weights and near-unit calculus

We can solve for the actual inverse length even if the defect is
small *only in pure sup norm*. A charge on a product entails a charge
on at least one factor, so we don't have to budget many copies of an
expensive charged norm in a geometric series.

Key lemma: `TrackFit.tame_mul`.
-/

section

namespace Packet

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}
  {f g : Packet b} {u : Wt} {x : X} {k : ℝ}

theorem WAt.tame_mul (hf : WAt f u x (.const k)) (hg : WAt g u x (.const k))
    (hf' : At f x (.const 1)) (hg' : At g x (.const 1)) :
    WAt (f * g) u x (.const k) := by
  intro l
  apply norm_mul_at_le
  rintro i j rfl
  by_cases hi : Label.charge i = 0
  · have he : u.eval (i + j) = u.eval j := by simp [Wt.eval, hi]
    have h := hg j
    rw [Cost.eval_const] at h
    rw [he, Cost.eval_const]
    exact um_mul_left (by simpa using hf' i) h
  · have he : u.eval i ≤ u.eval (i + j) := u.charged hi ▸ u.le_eval _
    have h := hf i
    rw [Cost.eval_const] at h ⊢
    exact um_mul_right (h.trans (mul_le_mul_of_nonneg_right he hf.nonneg.1))
      (by simpa using hg' j)

end Packet

open Packet

variable {w : Width} {f g : PhysQ} {k : ℝ}

theorem Packet.Pale.tame_mul {f g : Qpkt} (hf : Pale w f k) (hg : Pale w g k)
    (hf' : ‖f.playQ‖ ≤ 1) (hg' : ‖g.playQ‖ ≤ 1) : Pale w (f * g) k := by
  rw [playQ, deckQ.norm_play hf.macro.t] at hf'
  rw [playQ, deckQ.norm_play hg.macro.t] at hg'
  refine ⟨fun x hx _ => (hf.bound x hx trivial).tame_mul (hg.bound x hx trivial) ?_ ?_,
    hf.macro.mul hg.macro, by rw [star_mul', hf.real, hg.real]⟩
  · intro i; simpa using (norm_at_le f i x).trans hf'
  · intro i; simpa using (norm_at_le g i x).trans hg'

theorem TrainBound.tame_mul {u}
    (hf : TrainBound w f u k) (hg : TrainBound w g u k)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) : TrainBound w (f * g) u k := by
  obtain ⟨a, ha⟩ := hf.train.mirror
  obtain ⟨b, hb⟩ := hg.train.mirror
  have hm : Train.Mirror w (f * g) (a * b) :=
    ⟨ha.compact.mul hb.compact, fun x hx h => by
      rw [playQ, deckQ.play_mul, TrigonometricField.mul_apply,
        TrigonometricField.mul_apply, ha.eq x hx h, hb.eq x hx h]⟩
  refine TrainScale.of_mirror (hf.train.mul hg.train) hm ?_ ?_
  · exact fun x _ => (TrigonometricField.norm_apply_le ..).trans (um_mul_left hf' hg.norm)
  · intro x hx h
    exact (hf.over ha x hx h).tame_mul (hg.over hb x hx h)
      (((hf.train.bound_one hf').over ha x hx h).plain)
      (((hg.train.bound_one hg').over hb x hx h).plain)

variable {t : Track}

theorem TrackFit.tame_mul (hf : TrackFit w t f k) (hg : TrackFit w t g k)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) : TrackFit w t (f * g) k := by
  by_cases ht : t = .compact
  · subst t
    exact (hf.trainBound.tame_mul hg.trainBound hf' hg').fit
      (by rw [star_mul', hf.real, hg.real])
  · obtain ⟨a, ha, rfl⟩ := hf.pale ht
    obtain ⟨b, hb, rfl⟩ := hg.pale ht
    rw [playQ, ← deckQ.play_mul]
    exact (ha.tame_mul hb hf' hg').fit_detuned ht

/-- For near units the subring “sup norm ≤ 1, fit at `k`” can be
used for both iterations without increasing the charged cost. -/
theorem TrackFit.tame (hf : TrackFit w t f k) (h : ‖f - 1‖ < 1) (hk : 1 ≤ k) :
    TrackFit w t (Ring.inverse f) k ∧ TrackFit w t (Cub.sqrt f) k := by
  let bounded g := TrackFit w t g k ∧ ‖g‖ ≤ 1
  have c : IsClosed {g | bounded g} :=
    (TrackFit.closed w t k).inter (isClosed_le continuous_norm continuous_const)
  have sub {x y} (a : bounded x) (b : bounded y) : bounded (x - y) :=
    ⟨a.1.sub_same b.1, um_sub a.2 b.2⟩
  have mul {x y} (a : bounded x) (b : bounded y) : bounded (x * y) :=
    ⟨a.1.tame_mul b.1 a.2 b.2, um_mul_left a.2 b.2⟩
  have hf' : bounded f := ⟨hf, (um_eq_one h).le⟩
  have o : bounded 1 := ⟨TrackFit.one.mono hk, norm_one.le⟩
  have q : bounded Cub.half := by
    have a := TrackFit.const (w := w) (t := t) (2⁻¹)
    rw [IsScalarTower.algebraMap_apply 𝓡 𝓒, map_inv₀, map_ofNat, norm_inv,
      norm_ofNat_col, inv_one] at a
    exact ⟨a.mono hk, Cub.norm_half.le⟩
  have e : bounded (Cub.sqrt f - 1) := Cub.sqrt_induction h c (by simpa using sub o o)
    (fun _ a => mul q (sub (sub hf' o) (mul a a)))
  exact ⟨(inverse_induction h hf' c o (@sub) (@mul)).1, by simpa using e.1.add_same o.1⟩

end

/-! ## Normalization -/

namespace SheetCirculation

open FiberEquations (Thread)
open Motion (Arrow)

section

def tie (v : Arrow) (a : PhysQ) : Thread PhysQ := ((v 0, v 1), v 2, a)

variable {k : PhysQ} {v : Arrow} {Y : PhysQ}

/-- Pitch-rescaled squared length. -/
def test (k : PhysQ) (v : Arrow) (Y : PhysQ) :=
  (k * Motion.along v Y) ^ 2 * Ring.inverse (2 * Y) +
    (k * v 0) ^ 2 + 2 * Y * (k * v 1) ^ 2

private theorem test_eq (a : PhysQ) :
    test k v Y = k ^ 2 * ContinuationToEmission.square (tie v a) Y := by
  unfold test ContinuationToEmission.square
  rw [mul_pow, mul_pow k, mul_pow k, mul_add, mul_add,
    mul_assoc, mul_left_comm (2 * Y)]
  rfl

def amplitude (k : PhysQ) (v : Arrow) (Y : PhysQ) :=
  k * Cub.sqrt (Ring.inverse (test k v Y))

omit [Scale] in
private theorem add_err {R : Type} [CommRing R] (a b c d : R) :
    a + b + c * d - 1 = a + (b + d - 1 + d * (c - 1)) := by ring

private theorem pos_eval {f : PhysQ} (h : ‖f - 1‖ < 1) (x) : 0 < cre (f x) := by
  apply cre_unit_pos
  rw [← TrigonometricField.one_apply x, ← TrigonometricField.sub_apply]
  exact ((f - 1).norm_apply_le x).trans_lt h

private theorem unit_eval (l : Motion) (t : Thread PhysQ) {z}
    (h : (ContinuationToEmission.threadRes l t Y).k z = 0) :
      (ContinuationToEmission.square t Y) z * (t.k z) ^ 2 = 1 := by
  change (ContinuationToEmission.square t Y * t.k ^ 2 - 1 : PhysQ) z = 0 at h
  rwa [TrigonometricField.sub_apply, TrigonometricField.mul_apply,
    TrigonometricField.pow_apply, TrigonometricField.one_apply, sub_eq_zero] at h

private theorem square_congr {s t : Thread PhysQ} {z}
    (hx : s.wx z = t.wx z) (ha : s.wa z = t.wa z) (hq : s.wq z = t.wq z) :
    (ContinuationToEmission.square s Y) z = (ContinuationToEmission.square t Y) z := by
  simp only [ContinuationToEmission.square, ContinuationToEmission.along,
    TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.pow_apply, hx, ha, hq]

variable [Challenge] [SceneRule] [Spool] {b : Block} {i : Strip} {x : Request}

theorem Good.unit (hx : Good b i x) : ‖2 * x.Y - 1‖ < 1 :=
  hx.norm.trans_lt (by tfast)

/-- Higher order terms, including radial stretch, remain smaller. -/
theorem Defect.test (h : Defect k v) (hx : Good b i x) : ‖test k v x.Y - 1‖ < 1 := by
  have hb : ‖k * Motion.along v x.Y‖ < 1 := by
    rw [Motion.along, mul_add, mul_add, ← mul_assoc, ← mul_assoc k, ← mul_assoc k]
    exact um_add_lt
      (um_add_lt (times (h.norm _) hx.dz) (times (h.norm _) hx.da)) (times (h.norm _) hx.dq)
  unfold SheetCirculation.test
  rw [add_err]
  refine um_add_lt ?_ (um_add_lt h.small (times ?_ hx.unit))
  · rw [mul_comm, sq]
    exact times (norm_inverse_le hx.unit) (times hb.le hb)
  · exact (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) (h.norm 1))

private theorem inv_close (hx : Good b i x) (h : Defect k v) :
    ‖Ring.inverse (test k v x.Y) - 1‖ < 1 :=
  (norm_inverse_sub_one_le (h.test hx)).trans_lt (h.test hx)

section
variable [AxisymmetricTransport]

theorem normalized (hv : Strand b i x v) (hx : Good b i x) (h : Defect k v) :
    ContinuationToEmission.threadRes x.motion (tie v (amplitude k v x.Y)) x.Y = 0 := by
  refine Prod.ext (Prod.ext (congrFun hv.bracket 0) (congrFun hv.bracket 1))
    (Prod.ext (congrFun hv.bracket 2) ?_)
  let a := amplitude k v x.Y
  change ContinuationToEmission.square (tie v a) x.Y *
    (k * Cub.sqrt (Ring.inverse (test k v x.Y))) ^ 2 - 1 = 0
  rw [mul_pow, Cub.sq_sqrt (inv_close hx h), ← mul_assoc,
    mul_comm _ (k ^ 2), ← test_eq, Ring.mul_inverse_cancel _ (near_unit (h.test hx)), sub_self]

theorem amplitude_fit (hv : Strand b i x v) (hx : Good b i x) (hk : Pitch (track b i) k)
    (h : Defect k v) :
    TrackFit .wide (track b i) (amplitude k v x.Y) radius := by
  have y : TrackFit .wide (track b i) (2 * x.Y) (Real.exp 1e34) := by
    simpa using TrackFit.two.mul hx.Y
  have yi := (y.tame hx.unit (by tfast)).1
  have A := hk.fit.mul (hv.fit.along hx.Y)
  have B (j) := (hk.fit.mul (hv.fit j)).pow 2
  have F : TrackFit .wide (track b i) (test k v x.Y) radius :=
    ((((A.pow 2).mul yi).add (B 0)).add (y.mul (B 1))).mono (by tfast)
  have large : 1 ≤ radius := by tfast
  have inv := (F.tame (h.test hx) large).1
  exact (hk.fit.mul (inv.tame (inv_close hx h) large).2).mono (one_mul _).le

end

theorem amplitude_pos (hx : Good b i x) (hk : Pitch (track b i) k) (h : Defect k v)
    {z} (hz : z ∈ physQ.dom) : 0 < cre (amplitude k v x.Y z) := by
  have hz' : cim (k z) = 0 := star_eq_iff.mp (by rw [← TrigonometricField.star_apply, hk.fit.real])
  rw [amplitude, TrigonometricField.mul_apply, cre_mul, hz', zero_mul, sub_zero]
  have ha := inv_close hx h
  exact mul_pos (hk.pos z hz) (pos_eval ((Cub.norm_sqrt_sub_one ha).trans_lt ha) _)

/-- Reciprocal length agrees early by uniqueness (positive roots). -/
theorem tie_seam [AxisymmetricTransport] (hv : Strand b i x v) (hx : Good b i x)
    (hk : Pitch (track b i) k) (h : Defect k v) :
    Silent (tie v (amplitude k v x.Y) - x.seed) := by
  let t := tie v (amplitude k v x.Y)
  refine ⟨hv.seed 0, hv.seed 1, hv.seed 2, fun z hz he => ?_⟩
  have hc (j) : v j z = arrow x.seed j z :=
    sub_eq_zero.mp (hv.seed j z hz he)
  have hsq : (ContinuationToEmission.square t x.Y) z = (ContinuationToEmission.square x.seed x.Y) z :=
    square_congr (hc 0) (hc 1) (hc 2)
  have h₁ := unit_eval x.motion t (Y := x.Y) (z := z) (by rw [normalized hv hx h]; rfl)
  have h₂ := unit_eval x.motion x.seed (hx.seam.k z hz he)
  rw [hsq] at h₁
  exact sub_eq_zero.mpr (Cub.unit_inj h₁ h₂ (amplitude_pos hx hk h hz) (hx.pos z hz he))

/-- Analytic dependence by near-one calculus. -/
theorem rig_tie {v : Request → Arrow} (hv : RigOn v (box b i))
    (h : ∀ x ∈ box b i, Defect k (v x)) :
    RigOn (fun x => tie (v x) (amplitude k (v x) x.Y)) (box b i) := by
  intro p hp hm
  have hd := hv hp hm
  have ha : Disc (fun z => amplitude k (v (p z)) (p z).Y) := by
    refine (Disc.const _).mul (Cub.disc_sqrt (Disc.inverse ?_ ?_) ?_)
    · have y := hp.snd.fst
      have two := (Disc.const (2 : PhysQ)).mul y
      have yi := two.inverse fun z hz => Good.unit (hm z hz)
      have A := (Disc.const k).mul (disc_along hd y)
      have B (j) := ((Disc.const k).mul (hd.apply j)).pow 2
      exact (((A.pow 2).mul yi).add (B 0)).add (two.mul (B 1))
    · exact fun z hz => (h _ (hm z hz)).test (hm z hz)
    · exact fun z hz => inv_close (hm z hz) (h _ (hm z hz))
  exact ((hd.apply 0).prodMk (hd.apply 1)).prodMk ((hd.apply 2).prodMk ha)

end

/-! ## Assembly

In the far axial zone the speed coordinate doesn't change,
so the speed component of the advected string also stays zero. -/

variable {v : Arrow}
  [Challenge] [SceneRule] [Spool] [AxisymmetricTransport] [Vacuum] [Birth] [Spool.Law]
  {b : Block} {i : Strip} {x : Request}

open HarmonicTransfer.Frame (z)

theorem tie_solution {k} (hx : Good b i x) (hv : Strand b i x v)
    (hk : Pitch (track b i) k) (h : Defect k v) :
    Solution b i x (tie v (amplitude k v x.Y)) := by
  have weld := (Spool.Law.service b i).weld _ hx.box .wet
  have hs : TrigonometricField.Silent (v 2) := by
    have hs : TrigonometricField.Silent (v 2 - x.seed.wq) := hv.seed 2
    rwa [hx.wq, sub_zero] at hs
  have fits (j) : TrackFit .wide (track b i) (v j) radius := (hv.fit j).mono (by tfast)
  refine ⟨⟨fits 0, fits 1, fits 2, amplitude_fit hv hx hk h,
      fun _ => amplitude_pos hx hk h, ?_⟩, normalized hv hx h, tie_seam hv hx hk h⟩

  have vel := (change_fit hx).add (wet_fit hx)
  rw [sub_add_cancel] at vel
  have cruise : x.motion.Cruise := ⟨(vel 0).real, (vel 1).real, (vel 2).real,
    by rw [hx.w]; exact weld.collar⟩
  intro p hp far
  let S := {y : QSite | ‖z y - z p‖ < ‖z p‖}
  have op : IsOpen S := isOpen_lt (z.continuous.sub continuous_const).norm continuous_const
  have flat : TrigonometricField.ZeroOn S x.motion.w := hx.w ▸
    fun y hy near => weld.far y hy ((um_eq_of_near near).symm ▸ far)
  have deriv : TrigonometricField.ZeroOn S (x.motion.D (v 2)) := by
    have h : x.motion.D (v 2) = Motion.along v x.motion.w :=
      sub_eq_zero.mp (congrFun hv.bracket 2)
    rw [h]
    exact (((flat.pd op _).mul_left _).add ((flat.pd op _).mul_left _)).add
      ((flat.pd op _).mul_left _)
  apply cruise.zero_at hs hp
  intro y hy _ near
  apply deriv y hy
  have step : ‖emissionTimescale‖ * ‖x.motion.u‖ < scalePowerNorm 0.09 :=
    (mul_le_mul_of_nonneg_left (vel 0).norm (norm_nonneg _)).trans_lt (by tfast)
  exact near.trans_lt (step.trans_le far)

end SheetCirculation
end HarmonicTransfer

namespace HarmonicTransfer.SheetCirculation

open Analysis.AsymptoticField
open scoped FastPack

theorem serviceStep :
    WStep (Anchored WideOnly Wake.TransportLaw BedEst BedProfile Spool.Law)
      (Service : Law) := by
  filter_upwards
  intros
  choose k hk kp using exists_pitch
  choose v hv hs using transport
  have d b i x (hx : x ∈ box b i) : Defect (k b i) (v b i x) := by
    obtain ⟨h, hh, hc⟩ := (hs b i x hx).close
    refine (kp b i x hx h hh).change fun j => ?_
    rw [← mul_sub]
    exact times (hk b i).fit.norm ((norm_le_pi_norm _ j).trans_lt hc)
  let s : Service := ⟨fun b i x => tie (v b i x) (amplitude (k b i) (v b i x) x.Y)⟩
  exact ⟨s, fun b i => rig_tie (hv b i) (d b i),
    fun {b i x} hx => tie_solution hx (hs b i x hx) (hk b i) (d b i x hx)⟩

end HarmonicTransfer.SheetCirculation

end

end OAI.MathematicalPhysics.NavierStokes
