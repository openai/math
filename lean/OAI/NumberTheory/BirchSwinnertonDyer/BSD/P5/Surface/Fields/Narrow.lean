module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.First

/-!
# No everywhere-finitely-unramified characters when the narrow class number is one
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields

open CFT NumberField Filter WithZero P6.Star.Two

variable {K : Type} [Field K] [NumberField K] [Places K]

private structure Positive (x : Ide K) : Prop where
  fin (v : FPlace K) : x (.finite v) ∈ U (.finite v)
  inf (v : IPlace K) (hv : v.IsReal) : 0 ≤ v.equivReal hv (x (.infinite v))

-- Take a quotient by the identity components at infinity and units at finite places.
private lemma positive_locNorm (m : GChar K) (unr : ∀ v, m.unr v)
    (x : Ide K) (hx : Positive x) : x ∈ m.locNorm := by
  rintro (v | v)
  · exact m.U_le_N (unr v) (hx.fin v)
  · let t := m.atV (.infinite v)
    let z : v.Completionˣ := x (.infinite v)
    change z ∈ t.norms
    by_cases h : t.χ v.localConj = 1
    · rw [(t.arch_trivial v h).2]
      trivial
    have hv : v.IsReal := by
      by_contra nr
      exact h (by rw [v.localConj_eq_one_iff.mpr nr, map_one])
    have sq : IsSquare (z : v.Completion) := by
      rw [← (v.equivReal hv).symm_apply_apply (z : v.Completion)]
      exact (Real.isSquare_iff.mpr (hx.inf v hv)).map _
    obtain ⟨y, hy⟩ := sq
    have ny : y ≠ 0 := by
      intro e; apply z.ne_zero; rw [hy, e, zero_mul]
    have eq : z = (Units.mk0 y ny) ^ t.order := by
      rw [(t.arch_nontrivial v h).1, pow_two]
      exact Units.ext hy
    exact eq.symm ▸ t.pow_norm _

private lemma clear_infinite (h : AllSigns K) (x : Ide K)
    (hx : ∀ v, x (.finite v) ∈ U (.finite v)) :
    ∃ y, Positive y ∧ q y = q x := by
  let R := {v : IPlace K // v.IsReal}
  let j (v : R) := (v.1.equivReal v.2).toRingEquiv.toRingHom.comp (algebraMap K _)
  have mag (v : R) (z : K) : v.1.toInfinite z = ‖j v z‖ := by
    rw [← v.1.norm_eq]
    exact ((v.1.isometry_equivReal v.2).norm_map_of_map_zero (map_zero _) _).symm
  have hj : Function.Injective j := by
    intro v w e
    refine Subtype.ext (IPlace.equivInfinite.injective (InfinitePlace.ext _ _ fun z => ?_))
    change v.1.toInfinite z = w.1.toInfinite z
    rw [mag, mag, e]
  obtain ⟨u, hu⟩ := h.bits j hj (fun v =>
    if v.1.equivReal v.2 (x (.infinite v.1)) < 0 then 1 else 0)
  let a : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u.toMul
  refine ⟨x * CFT.principal K a, ⟨fun v => (U _).mul_mem (hx v) ?_, fun v hv => ?_⟩,
    by rw [map_mul, q_one]; exact mul_one (q x)⟩
  · rw [U_finite, ← LocalFld.val_eq_one]
    change LocalFld.val _ (algebraMap K _ a) = _
    rw [v.val_algebraMap]
    exact val_unit v u.toMul
  · specialize hu ⟨v, hv⟩
    rw [unitClass_apply, bit_apply] at hu
    change 0 ≤ v.equivReal hv ((x (.infinite v)).val * algebraMap K _ a)
    rw [map_mul]
    split_ifs at hu with hb hc hc
    · exact (mul_pos_of_neg_of_neg hc hb).le
    · exact (one_ne_zero hu).elim
    · exact (one_ne_zero hu.symm).elim
    · exact mul_nonneg (le_of_not_gt hc) (le_of_not_gt hb)

variable [IsPrincipalIdealRing (𝓞 K)]

-- Narrow class number one in the form we will use.
private lemma clear (h : AllSigns K) (z : Classes K) :
    ∃ y, Positive y ∧ q y = z := by
  obtain ⟨x, rfl⟩ := open_q.surjective z
  have tail : ∀ᶠ v in cofinite, x (.finite v) ∈ U (.finite v) :=
    Place.eventually_cofinite_iff.mp x.2
  obtain ⟨a, ha⟩ := prescribe_val
    (fun v : FPlace K => log (LocalFld.val v.Completion (x (.finite v)))) (by
      filter_upwards [tail] with v hv
      rw [(LocalFld.val_eq_one _).mpr ((U_finite v _).mp hv), log_one])
  have eq : q (x / CFT.principal K a) = q x := by
    rw [map_div, q_one]
    exact div_one (q x)
  rw [← eq]
  apply clear_infinite h
  intro v
  rw [U_finite, ← LocalFld.val_eq_one]
  rw [RestrictedProduct.div_apply, Units.val_div_eq_div_val]
  change LocalFld.val v.Completion ((x (.finite v)).val / algebraMap K _ a) = _
  have ne := (map_ne_zero (LocalFld.val v.Completion)).mpr (x (.finite v)).ne_zero
  rw [map_div₀, v.val_algebraMap]
  change _ / val v a = _
  rw [ha, exp_log ne, div_self ne]

/-- The finite-order character must be trivial if unramified at all finite places.
Indeed its cut-out extension would lie in the narrow class field.
Here we use the CFT first inequality. -/
lemma trivial_char (h : AllSigns K) (m : GChar K) (unr : ∀ v, m.unr v) (σ) :
    m.χ σ = 1 := by
  have top : m.classNorm = ⊤ := by
    refine top_unique (fun z _ => ?_)
    obtain ⟨y, hy, eq⟩ := clear h z
    exact ⟨y, positive_locNorm m unr y hy, eq⟩
  have lo := m.first
  rw [top, Subgroup.index_top] at lo
  have p : m.order = 1 := le_antisymm lo m.pos
  simpa [p] using m.pow_order σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields
