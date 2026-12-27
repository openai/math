module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level

open Common IntermediateField

variable (F : Level)

lemma fixing_eq_ker : F.toIntermediateField.fixingSubgroup = F.res.ker :=
  F.toIntermediateField.restrictNormalHom_ker.symm

lemma le_iff_ker {F L : Level} : F ≤ L ↔ L.res.ker ≤ F.res.ker := by
  rw [← fixing_eq_ker, ← fixing_eq_ker, ← IntermediateField.le_iff_le,
    InfiniteGalois.fixedField_fixingSubgroup]
  rfl

lemma exists_level_above (U : Subgroup GQ) [U.Normal]
    (hu : IsOpen (U : Set GQ)) (hle : U ≤ F.res.ker) :
    ∃ L : Level, L.res.ker = U := by
  let E := fixedField U
  have hf : E.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hu⟩
  obtain ⟨hfd,hg⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp (by
    rw [hf]; exact ⟨hu,inferInstance⟩)
  have he : F.toIntermediateField ≤ E := (IntermediateField.le_iff_le _ _).mpr
    (by rw [F.fixing_eq_ker]; exact hle)
  let : Algebra F E := (IntermediateField.inclusion he).toAlgebra
  refine ⟨⟨⟨E⟩, NumberField.isTotallyComplex_of_algebra F E⟩, ?_⟩
  rw [← fixing_eq_ker]
  exact hf


lemma isOpen_ker_res : IsOpen (F.res.ker : Set GQ) := by
  rw [← fixing_eq_ker]
  exact F.toIntermediateField.fixingSubgroup_isOpen

lemma index_ker_res : F.res.ker.index = Nat.card F.G := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr F.surjective_res, Subgroup.card_top]

variable (p : Nat.Primes) (n : ℕ)

lemma exists_cycloTower :
    ∃ L : Level, L.res.ker = F.res.ker ⊓ (cycMod ℚ (p.val ^ n)).ker :=
  F.exists_level_above _ (F.isOpen_ker_res.inter (cycMod_open_ker ℚ (p.val ^ n))) inf_le_left

/-- Level obtained by adjoining the p^n-th roots of unity. -/
def cycloTower : Level := (F.exists_cycloTower p n).choose

lemma ker_cycloTower :
    (F.cycloTower p n).res.ker = F.res.ker ⊓ (cycMod ℚ (p.val ^ n)).ker :=
  (F.exists_cycloTower p n).choose_spec

lemma res_cycloTower_eq_one (g : GQ) :
    (F.cycloTower p n).res g = 1 ↔
      F.res g = 1 ∧ cycMod ℚ (p.val ^ n) g = 1 := by
  rw [← MonoidHom.mem_ker, ker_cycloTower]; rfl

lemma le_cycloTower : F ≤ F.cycloTower p n := by
  rw [le_iff_ker, ker_cycloTower]; exact inf_le_left

lemma cycloTower_mono : Monotone (F.cycloTower p) := by
  intro i j hij
  rw [le_iff_ker, ker_cycloTower, ker_cycloTower]
  refine inf_le_inf le_rfl (fun g hg => Units.ext ?_)
  rw [cycMod_cast g (pow_dvd_pow p.val hij), MonoidHom.mem_ker.mp hg, Units.val_one, map_one, Units.val_one]

@[simp] lemma cycloTower_zero : F.cycloTower p 0 = F := by
  apply le_antisymm _ (F.le_cycloTower p 0)
  rw [le_iff_ker, ker_cycloTower]
  have : Subsingleton (ZMod (p.val ^ 0)) := by simp; infer_instance
  exact fun _ hg => ⟨hg, MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)⟩

lemma card_cycloTower :
    Nat.card (F.cycloTower p n).G ≤ Nat.card F.G * p.val ^ n := by
  rw [← index_ker_res, ← index_ker_res, ker_cycloTower]
  refine Subgroup.index_inf_le.trans (Nat.mul_le_mul_left _ ?_)
  rw [Subgroup.index_ker]
  suffices Nat.card (cycMod ℚ (p.val ^ n)).range ≤ Nat.card (ZMod (p.val ^ n)) by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using this
  exact Nat.card_le_card_of_injective _ (Units.val_injective.comp Subtype.val_injective)

lemma finrank_cycloTower :
    Module.finrank ℚ (F.cycloTower p n) ≤ Module.finrank ℚ F * p.val ^ n := by
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
  exact card_cycloTower ..

lemma mem_cycloTower {x : Qbar} (hx : x ^ (p.val ^ n) = 1) :
    x ∈ (F.cycloTower p n).toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (F.cycloTower p n).toIntermediateField,
    fixing_eq_ker, ker_cycloTower]
  intro g
  have hg := MonoidHom.mem_ker.mp g.2.2
  change g.val x = x
  have he := cycMod_spec g.val hx
  rw [hg, Units.val_one, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ hx, pow_one] at he
  exact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level
