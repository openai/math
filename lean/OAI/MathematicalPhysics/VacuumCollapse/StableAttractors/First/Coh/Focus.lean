module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Image
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Angle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfVenue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Mass and frozen plane calculation (D6): closing the estimates

At a fixed output frequency we have:

* Small mean square of the stopped defect;
* Mass computed as an angular integral of the loop.

By plane quadrature these both hold to high precision for the empirical
lists used in the coherence computation. That is just the balance
condition from Lens. This finishes the lens construction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Stat Tay.Component
attribute [local instance] Run.curr

namespace Freeze.Angle
open scoped Dominance StableAttractors.Price
open First.Mass MeasureTheory

/-! ### Estimates on a fixed list -/

structure Frame (I : Type) where
  c : Cell
  W : ℝ
  x : X 4
  q : PlaneList I

namespace Frame

section
variable {I : Type} [Trial] (F : Frame I)

abbrev g := F.c.g F.x
abbrev k := wave (spectrum F.c) F.x F.q
abbrev p := pol (spectrum F.c) F.x F.q

def integral (f : Bool → Polar → X 3 → ℝ) : ℝ :=
  ∑ a, ∑ t, ∫ η, (spectrum F.c).d F.x η * f a t η

/-- Integrand for spectral defect mean-square (without density). -/
def square (ξ : X 3) (b : Bool) (i j : Index) (a : Bool) (t : Polar) (η : X 3) : ℝ :=
  error F.g (sign a (cone F.g η)) (polar F.g η t)
    (sign b (cone F.g ξ)) (unit j) i.1 i.2 ^ 2

/-- Matrix entry of the defect (unit input on second leg). -/
def residue (ξ : X 3) (b : Bool) (i j : Index) (v : I × Bool) : ℝ :=
  error F.g (F.k v) (F.p v) (sign b (cone F.g ξ)) (unit j) i.1 i.2

def contribution (ξ : X 3) (b : Bool) (i j : Index) (v : I × Bool) : ℝ :=
  coil F.g (F.k v) (F.p v) (sign b (cone F.g ξ)) (unit j) i.1 i.2

/-- Entry of the cubic mass discrepancy. -/
def bias [Fintype I] (ξ : X 3) (b : Bool) (i j : Index) : ℝ :=
  (∑ v, F.contribution ξ b i j v) - core F.c F.x ξ b i j

lemma mode (v : I × Bool) :
    F.k v = sign v.2 (cone F.g (F.q.xi v.1)) := by
  rw [k, wave, spectrum_k]
  rfl

lemma polarization (v : I × Bool) :
    F.p v = F.q.amp v.1 • polar F.g (F.q.xi v.1) (F.q.pol v.1) := by
  rw [p, pol, spectrum_pol, spectrum_k]
  rfl

end

variable [Run] {I : ℋ Type} [∀ [Cur], Fintype I]

structure Valid (F : ℋ (Frame I)) : Prop where
  setup : Setup F.c F.W
  ne : Ev (F.x ≠ 0)
  test : ∃ a U, PlaneList.Test N (spectrum F.c) F.x a U F.q
  size : Budget 0 F.p

namespace Valid

variable {F : ℋ (Frame I)} (h : Valid F)
include h

lemma banked : InBank F.g := h.setup.bg.climate.banked h.ne

/-- Quadrature for a signed pair test, real form. -/
lemma compare (f : ℋ (Bool → Polar → X 3 → ℝ)) (A : ℋ (I × Bool → ℝ))
    (hf : ∀ a t (η : ℋ (X 3)), N.Mag 0 η →
      S η (relax 1) (freq^θ) (f a t))
    (he : Ev (∀ i a, A (i, a) = F.q.amp i ^ 2 * f a (F.q.pol i) (F.q.xi i))) :
    N.Bd (-1) ((∑ v, A v) - F.integral f) := by
  simp only [Fintype.sum_prod_type_right]
  simp only [integral, ← Finset.sum_sub_distrib]
  apply Scale.Bd.sum
  intro a _
  obtain ⟨_, _, ht⟩ := h.test
  have hc := ht.quadrature (fun t η => f a t η) small θ (by price [constants]) (by
    intro t η hη
    have eq : (fun [Cur] => relax (1 : Fin 3 → ℝ)) =
        (fun [Cur] _ => N.val ^ small) := by
      funext _ i; simp [relax, N]
    rw [← eq]
    exact (hf a t η hη).clm Complex.ofRealCLM)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_sum, ← Complex.ofReal_sub] at hc
  have hb := hc (-1)
  refine Scale.Bd.of_norm (hb.norm.congr ?_)
  evt [he] with he
  simp only [Complex.norm_real, he]

section
variable {ξ : ℋ (X 3)} (hx : N.Mag 0 ξ) (b : Bool) (i j : Index)
include hx

lemma loop_balance : N.Bd (-1) (F.bias ξ b i j) := by
  refine h.compare (probe F.g ξ b i j) _ ?_ ?_
  · intro a t η he
    exact h.banked.stage.probe_sym (Gauge.Sym.const (by dominance only [hx])) hx
      (identity_sym (by dominance only [he])) he b i j a t
  · evt []
    intro v a
    rw [contribution, mode, polarization, coil_scale]
    rfl

lemma square_compare :
    N.Bd (-1) ((rss (F.residue ξ b i j))^2 - F.integral (F.square ξ b i j)) := by
  simp only [rss_sq, Real.norm_eq_abs, sq_abs]
  refine h.compare _ _ ?_ ?_
  · intro a t η he
    have hs := h.banked.stage (z := η) (w := 1)
    have hy := identity_sym (z := η) (by dominance only [he])
    have he := hs.crude
      (S.sign (hs.cone_sym hy he.2) a) (hs.polar_sym hy he t)
      (Gauge.Sym.const (h.banked.cone_bd hx b)) (Gauge.Sym.fixed (unit j))
    exact (((he.1.apply i.1).apply i.2).pow 2).mono
      (by dominance only [power_info, constants])
  · evt []
    intro v a
    rw [residue, mode, polarization, error_scale]
    simp [square, mul_pow]

lemma square_pointwise (a : Bool) (t : Polar) (η : ℋ (X 3)) :
    N.g.Dom ((spectrum F.c).d F.x η * F.square ξ b i j a t η)
      (‖weight ξ η‖ * freq ^ (-θ)) := by
  by_cases hd : Ev ((spectrum F.c).d F.x η ≠ 0)
  · have hy := (spectrum_regular h.setup.bg).d_hard _ h.ne η hd
    have hs := h.banked.stage (z := η) (w := 1)
    have herr := h.banked.error_sharp hx hy a b
      (hs.polar_sym (identity_sym (by dominance only [hy])) hy t).val
      (show N.g.Dom (unit j) 1 by dominance)
    let e : ℋ (Mat 4) := error F.g (sign a (cone F.g η)) (polar F.g η t)
      (sign b (cone F.g ξ)) (unit j)
    have he : Ev (‖e i.1 i.2‖ ≤ ‖e‖) := by
      evt []
      exact (norm_le_pi_norm (e i.1) _).trans (norm_le_pi_norm e _)
    have hc : N.g.Dom ((spectrum F.c).d F.x η) 1 :=
      ((spectrum_regular h.setup.bg).d_sym _ h.ne η).val
    unfold square
    dominance! only [hc, he, herr, tariff_dom hx hy]
  · dominance only [hd]

lemma square_integral : N.Bd (-θ) (F.integral (F.square ξ b i j)) := by
  unfold integral
  refine Scale.Bd.sum _ fun a _ => Scale.Bd.sum _ fun t _ => ?_
  let f : ℋ (X 3 → ℝ) := fun η => (spectrum F.c).d F.x η * F.square ξ b i j a t η
  change N.Bd _ (∫ η, f η)
  -- If integrability were missing the integral would already vanish,
  -- so no separate regularity argument is required.
  by_cases hi : Ev (Integrable f)
  · have hm : Ev (AEStronglyMeasurable f volume) := by
      evt [hi] with hi
      exact hi.aestronglyMeasurable
    have hs := (weight_mass (nz hx)).scale (freq ^ (-θ)) hm
      (h.square_pointwise hx b i j a t)
    dominance only [hs.dom, power_info]
  · have he : Ev ((∫ η, f η) = 0) := by
      evt [Ev.not_iff.mpr hi] with hi
      exact integral_undef hi
    dominance only [he]

lemma defect_balance :
    N.Bd (-θ/2) (rss (F.residue ξ b i j)) := by
  dominance only [h.square_integral hx b i j, h.square_compare hx b i j, constants]

end

end Valid
end Frame

/-! ### Restoring the second polarization

For defect, linearity restores the second leg. For the loop,
linearity restores the second leg while the subtracted integral
becomes the sensor applied to that leg (by active-list support).
-/

namespace Frame

section
variable [Trial] {I : Type} (F : Frame I) (hg : Temporal F.g) (i : Index)
include hg

lemma expand_defect (u v : I × Bool) :
    defect F.g (auxiliary F.c) F.x (F.k u) (F.p u) (F.k v) (F.p v) i.1 i.2 =
      ∑ j : Index, F.p v j.1 j.2 * F.residue (F.q.xi v.1) v.2 i j u := by
  rw [auxiliary_defect _ _ _ _ hg, F.mode v]
  exact expand_unit (error_linear ..) _ i

lemma expand_loop [Fintype I] (hw : 0 < F.W) (hc : Coverage F.c F.W) (hx : F.x ≠ 0)
    (ha : ∀ v, F.q.amp v ≠ 0 → (spectrum F.c).d F.x (F.q.xi v) ≠ 0) (v : I × Bool) :
    ((∑ u, loop F.g (auxiliary F.c) F.x (F.k u) (F.p u) (F.k v) (F.p v)) -
      apply (sensor F.c F.W) F.x (freq • F.k v) (F.p v)) i.1 i.2 =
      ∑ j : Index, F.p v j.1 j.2 * F.bias (F.q.xi v.1) v.2 i j := by
  have he (u : I × Bool) :
      loop F.g (auxiliary F.c) F.x (F.k u) (F.p u) (F.k v) (F.p v) i.1 i.2 =
      ∑ j : Index, F.p v j.1 j.2 * F.contribution (F.q.xi v.1) v.2 i j u := by
    rw [auxiliary_loop, F.mode v]
    exact expand_unit (coil_linear ..) _ i
  have hs :
      apply (sensor F.c F.W) F.x (freq • F.k v) (F.p v) i.1 i.2 =
      ∑ j : Index, F.p v j.1 j.2 * core F.c F.x (F.q.xi v.1) v.2 i j := by
    rw [apply, F.mode v]
    by_cases h : F.q.amp v.1 = 0
    · simp [polarization, h]
    · simp [g, sensor_core hw hc hx hg (ha _ h), mul_comm]
  simp only [Pi.sub_apply, Finset.sum_apply, he, hs,
    bias, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

end

variable [Run] {I : ℋ Type} [∀ [Cur], Fintype I]

omit [Run] in
lemma columns {I : Type} [Fintype I] (f : I × I → ℝ) :
    rss f = rss (fun v => rss (fun u => f (u, v))) :=
  (rss_prod f).trans (rss_comm (fun u v => f (u, v)))

namespace Valid
variable {F : ℋ (Frame I)} (h : Valid F)
include h

lemma column (v : ℋ (I × Bool)) (i j : Index) :
    N.Bd (-θ/2) (rss (F.residue (F.q.xi v.1) v.2 i j)) ∧
    N.Bd (-1) (F.bias (F.q.xi v.1) v.2 i j) := by
  obtain ⟨_, _, ht⟩ := h.test
  obtain ⟨b, hb⟩ := Ev.exists_const v.2
  have hx := ht.hard v.1
  constructor
  · exact (h.defect_balance hx b i j).congr (by evt [hb] with h; rw [h])
  · exact (h.loop_balance hx b i j).congr (by evt [hb] with h; rw [h])

variable [∀ [Cur], Nonempty I]

lemma defect_entry (i j : Index) :
    Budget (-2e-9) (fun z : (I × Bool) × (I × Bool) =>
      F.p z.2 j.1 j.2 * F.residue (F.q.xi z.2.1) z.2.2 i j z.1) := by
  unfold Budget
  simp only [columns] -- RSS of columns
  have hp := (h.size.entry j.1).entry j.2
  refine (hp.pointwise (b := -θ/2) ?_).up (by price [constants])
  intro v
  simp only [rss_mul]
  dominance! only [(h.column v i j).1, power_info, constants]

lemma loop_entry (i j : Index) :
    Budget (-1e-9) (fun v => F.p v j.1 j.2 * F.bias (F.q.xi v.1) v.2 i j) := by
  have hp := (h.size.entry j.1).entry j.2
  refine (hp.pointwise (b := -1) ?_).up (by price)
  intro v
  dominance only [(h.column v i j).2, power_info]

lemma defects :
    Budget (-2e-9) (fun z : (I × Bool) × (I × Bool) =>
      defect F.g (auxiliary F.c) F.x (F.k z.1) (F.p z.1) (F.k z.2) (F.p z.2)) := by
  refine Budget.pi fun a => Budget.pi fun b =>
    (Budget.sum Finset.univ (h.defect_entry (a, b))).congr ?_
  evt [h.banked.temporal] with hg
  funext z
  exact (F.expand_defect hg (a, b) z.1 z.2).symm

lemma loops :
    Budget (-1e-9) (fun v =>
      (∑ u, loop F.g (auxiliary F.c) F.x (F.k u) (F.p u) (F.k v) (F.p v)) -
      apply (sensor F.c F.W) F.x (freq • F.k v) (F.p v)) := by
  refine Budget.pi fun a => Budget.pi fun b =>
    (Budget.sum Finset.univ (h.loop_entry (a, b))).congr ?_
  obtain ⟨_, _, ht⟩ := h.test
  evt [h.banked.temporal, h.setup.pos, h.setup.coverage, h.ne, ht.active]
    with hg hw hc hx ha
  funext v
  exact (F.expand_loop hg (a, b) hw hc hx ha v).symm

end Valid
end Frame

lemma focus [Run] {c : ℋ Cell} {W : ℋ ℝ} (h : Setup c W) :
    Focused c (sensor c W) (auxiliary c) where
  tame := auxiliary_tame h.bg
  lower p r _ hz := auxiliary_lower h.bg hz p r
  echo := auxiliary_echo h.bg
  balance {I} _ _ {x} {q} {U} {a} hx ht := by
    intro _ _ hp
    let F : ℋ (Frame I) := ⟨c, W, x, q⟩
    have hv : Frame.Valid F := ⟨h, hx, ⟨a, U, ht⟩, hp⟩
    exact ⟨hv.defects, hv.loops⟩

end Freeze.Angle

open Freeze.Angle

/-- Buy a continuous mass family yielding off-shell coherence. -/
public lemma exists_lens [Run] {c : ℋ (X 4 → Cell)} (h : Ev (ContinuousOn c cube))
    (hc : ∀ u : ℋ (X 4), Ev (u ∈ cube) → Roll.Background (c u)) :
    ∃ m M, Mass.Family m M ∧ ∀ u : ℋ (X 4), Ev (u ∈ cube) → Lens (c u) (M u) := by
  obtain ⟨W, hs⟩ := exists_width hc
  obtain ⟨M, hm⟩ := sensor_family h hs
  exact ⟨_, M, hm, fun u hu =>
    (focus (hs u hu)).lens (hc u hu) (hm.good hu) (hm.rep hu)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh
