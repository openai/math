module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Book
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Cover
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Strike
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Balance
import OAI.NumberTheory.Langlands.BlochKato.Canopy.Limit

/-!
Global canopy. For still tilt the local cost fits in twice the pointwise defect.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory _root_.Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

variable {R : Radar F} {M : F.Model} {C : FlagChain F.Generic n}

namespace Still

lemma measured (L : Leaves R M) (hc : RegularFlag C) (p : B.good) (m : Mesh) :
    (stillBasin M p m).Measured R M C := by
  let S : Finset Nat.Primes := {p.val}
  have good : ∀ q ∈ S, q ∈ B.good := fun q h => (Finset.mem_singleton.mp h).symm ▸ p.property
  obtain ⟨lev,opt⟩ := L.still S good (fun _ => m)
  exact (coverage L.fair lev opt hc).measured ⟨p, Finset.mem_singleton_self _⟩

section Prime
variable (p : B.good)
local notation "b" => stillBasin M (p : Nat.Primes) m

set_option backward.isDefEq.respectTransparency.types false in
lemma pay (i : Fin n) (s : m.Index) (z) :
    e R M C p i s.val z = ((b).curve R M C i z).eval s.val / Real.sqrt (C.mass i) := by
  simp only [Basin.curve, Shadow.profile, Curve.eval_sub, Curve.eval_valueEquiv_symm]
  rfl

lemma fee (hc : RegularFlag C) (i : Fin n) (z) :
    ‖Curve.valueEquiv.symm (fun s : m.Index => e R M C p i s.val z)‖ ^ 2 =
      ‖(b).curve R M C i z‖ ^ 2 / C.mass i := by
  let u : Curve m := (b).curve R M C i z
  change _ = ‖u‖ ^ 2 / _
  have eq : Curve.valueEquiv.symm (fun s : m.Index => e R M C p i s.val z) =
      (Real.sqrt (C.mass i))⁻¹ • u := by
    apply Curve.valueEquiv.injective
    funext s
    rw [LinearEquiv.apply_symm_apply, Curve.valueEquiv_apply, Curve.eval_smul, inv_mul_eq_div]
    exact pay p i s z
  rw [eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (hc.2 i).le, inv_mul_eq_div]

lemma cap (L : Leaves R M) (hc : RegularFlag C) :
    ∀ᵐ z ∂waves B p,
      (b).strain R M C z + ‖(b).roof R M C z‖ ^ 2 ≤ 2 * R.defect M C p z := by
  filter_upwards [L.awards C hc p p.property, (measured L hc p m).displacement] with z hz d
  let v (s : m.Index) := (b).spread R M C s z
  have hv : ∀ s, 0 ≤ v s := fun s => (d s).nonneg
  apply le_sub_iff_add_le'.mp
  apply (Strike.lub hv).2
  rintro _ ⟨P,rfl⟩
  have bound := (hz.local_energy _ _ _ _ _ P.property (hz.still _ _ P.property)).2
  rw [add_zero] at bound
  exact le_sub_iff_add_le'.mpr bound

lemma ray (L : Leaves R M) (hc : RegularFlag C) (s : m.Index) :
    (∀ i, AEMeasurable (e R M C p i s.val) (waves B p)) ∧
    AEMeasurable (height R M C p s.val) (waves B p) := by
  have d := measured L hc p m
  refine ⟨fun i => ?_, (d.spread s).aemeasurable.sqrt⟩
  rw [funext (pay p i s)]
  exact ((Curve.continuous_eval continuous_id' continuous_const).comp_aestronglyMeasurable
    (d.memLp i).aestronglyMeasurable).aemeasurable.div_const _

end Prime
end Still

open Still

public theorem half_line [F.Sound] [RRAPI]
    (jet : R.JetLaws) (hm : M.Admissible) (L : Leaves R M) :
    Still.Global R M := by
  intro n C hc
  let snap (s : ℝ) (hs : 0 < s) : Mesh := ⟨{s}, by simpa using hs⟩
  let point (s : ℝ) (hs : 0 < s) : (snap s hs).Index := ⟨s, Finset.mem_singleton_self _⟩
  refine Canopy.result (D := fun p z => 2 * R.defect M C p z) ?_
  refine ⟨fun p => (jet.defect_integrable p.property hm hc.1).const_mul _, fun S => ?_,
    fun p i s hs => (ray p L hc (point s hs)).1 i, fun p s hs => (ray p L hc (point s hs)).2,
    fun _ _ _ => Eventually.of_forall fun _ => Real.sqrt_nonneg _, fun m p => ?_⟩
  · let inc : B.good ↪ Nat.Primes := ⟨Subtype.val, Subtype.val_injective⟩
    have good q (h : q ∈ S.map inc) : q ∈ B.good := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp h
      exact p.property
    have bound := jet.defect_cost hm hc.1 _ good
    rw [Finset.sum_map] at bound
    simp only [integral_const_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left bound (by norm_num)
  · filter_upwards [cap (m:=m) p L hc] with z hz
    simp only [Still.fee p hc]
    exact hz

end OAI.NumberTheory.Langlands.BlochKato.Transverse
