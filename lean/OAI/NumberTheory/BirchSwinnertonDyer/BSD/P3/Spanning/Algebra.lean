module
import Mathlib.RingTheory.Flat.Localization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open Common Function

section
variable (p : Nat.Primes) (n : ℕ) (A : Type) [AddCommGroup A]


variable {A}

theorem card_range {B C : Type} [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : Exact f g) (hg : Surjective g) :
    Nat.card B = Nat.card C * Nat.card f.range := by
  rw [g.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
    h.addMonoidHom_ker_eq]

abbrev left (P : Submodule ℤ A) := (ModPow.map p n P.subtype.toAddMonoidHom).toAddMonoidHom
abbrev right (P : Submodule ℤ A) := (ModPow.map p n P.mkQ.toAddMonoidHom).toAddMonoidHom

@[simp] theorem left_mk (P : Submodule ℤ A) (x : P) :
    left p n P (ModPow.mk p n x) = ModPow.mk p n (x : A) := rfl

@[simp] theorem right_mk (P : Submodule ℤ A) (x : A) :
    right p n P (ModPow.mk p n x) = ModPow.mk p n (P.mkQ x) := rfl

theorem exact (P : Submodule ℤ A) : Exact (left p n P) (right p n P) := by
  intro x
  constructor
  · induction x with | _ x =>
    rw [right_mk, ModPow.mk_eq_zero]
    rintro ⟨y, hy⟩
    obtain ⟨z,rfl⟩ := P.mkQ_surjective y
    have hm : x - p.val ^ n • z ∈ P := (Submodule.Quotient.mk_eq_zero P).mp
      (show P.mkQ _ = 0 by rw [map_sub, map_nsmul, hy, sub_self])
    exact ⟨ModPow.mk p n ⟨_, hm⟩, by rw [left_mk]; simp [ModPow.nsmul_eq_zero]⟩
  · rintro ⟨y,rfl⟩
    induction y with | _ y =>
    rw [left_mk, right_mk, show P.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero P).mpr y.prop, map_zero]

theorem factor (P : Submodule ℤ A) :
    Nat.card (ModPow p n A) =
    Nat.card (ModPow p n (A ⧸ P)) * Nat.card (left p n P).range :=
  card_range _ _ (exact p n P) (ModPow.map_surjective p n _ P.mkQ_surjective)

theorem left_inj (P : Submodule ℤ A) [Module.IsTorsionFree ℤ (A ⧸ P)] :
    Injective (left p n P) := by
  rw [injective_iff_map_eq_zero]
  intro x
  induction x with | _ x =>
  rw [left_mk, ModPow.mk_eq_zero, ModPow.mk_eq_zero]
  rintro ⟨y, hy⟩
  have hm : P.mkQ y = 0 :=
    by
      apply smul_right_injective (R:=ℤ) _ (show ((p.val ^ n : ℕ) : ℤ) ≠ 0 by exact_mod_cast pow_ne_zero n p.prop.ne_zero)
      beta_reduce
      erw [smul_zero (M:=ℤ) (A:= A ⧸ P), natCast_zsmul, ← map_nsmul, hy]
      exact (Submodule.Quotient.mk_eq_zero P).mpr x.prop
  exact ⟨⟨y, (Submodule.Quotient.mk_eq_zero P).mp hm⟩, Subtype.ext hy⟩

variable (A)

theorem card_ker_pow [Finite A] :
    Nat.card (ModPow p n A) = Nat.card (ntors A (p.val ^ n)) := by
  let f : A →+ A := nsmulAddMonoidHom (p.val ^ n)
  have h : Exact f (ModPow.mk p n) := fun x => ModPow.mk_eq_zero ..
  change _ = Nat.card f.ker
  apply mul_right_cancel₀ (show Nat.card f.range ≠ 0 from Nat.card_pos.ne')
  rw [← card_range _ _ h (ModPow.mk_surjective p n), mul_comm,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  exact f.ker.card_eq_card_quotient_mul_card_addSubgroup

theorem card_free [Module.Free ℤ A] [Module.Finite ℤ A] :
    Nat.card (ModPow p n A) = (p.val ^ n) ^ Module.finrank ℤ A := by
  let f := ModPow.mk (A:=A) p n
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f
    (ModPow.mk_surjective p n)).toEquiv]
  have h : Exact (nsmulAddMonoidHom (p.val ^ n)) f := fun x => ModPow.mk_eq_zero ..
  rw [h.addMonoidHom_ker_eq]
  exact AddSubgroup.index_range_nsmul _ _

theorem finite_tors [Module.Finite ℤ A] : Finite (Submodule.torsion ℤ A) :=
  Module.finite_of_fg_torsion _ fun x => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp x.prop
    exact ⟨a, Subtype.ext ha⟩

variable (k : ℕ)

def ntors_equiv (hk : k ≠ 0) : ntors A k ≃ ntors (Submodule.torsion ℤ A) k where
  toFun x := ⟨⟨x, (Submodule.mem_torsion_iff _).mpr ⟨⟨k, mem_nonZeroDivisors_iff_ne_zero.mpr
    (by exact_mod_cast hk)⟩, show (k:ℤ) • (x:A) = 0 by rw [natCast_zsmul]; exact x.prop⟩⟩,
    ntors.mem_iff.mpr (Subtype.ext x.prop)⟩
  invFun x := ntors.map k (Submodule.torsion ℤ A).subtype.toAddMonoidHom x

variable [Module.Finite ℤ A]

theorem finite_ntors (hk : k ≠ 0) : Finite (ntors A k) := by
  have := finite_tors A
  exact Finite.of_equiv _ (ntors_equiv A k hk).symm

theorem finite_quotient (P : Submodule ℤ A) : Module.Finite ℤ (A ⧸ P) :=
  Module.Finite.of_surjective P.mkQ P.mkQ_surjective

theorem card_ModPow :
    Nat.card (ModPow p n A) = (p.val ^ n) ^ Module.finrank ℤ A * Nat.card (ntors A (p.val ^ n)) := by
  have := finite_tors A
  let P := Submodule.torsion ℤ A
  have := finite_quotient A P
  have : Module.IsTorsionFree ℤ (A ⧸ P) := Submodule.QuotientTorsion.instIsTorsionFree
  have hr : Module.finrank ℤ (A ⧸ P) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl P)
  rw [factor p n P, card_free,
    hr,
    ← Nat.card_congr (AddMonoidHom.ofInjective (left_inj p n P)).toEquiv,
    card_ker_pow,
    Nat.card_congr (ntors_equiv A _ (pow_ne_zero n p.prop.ne_zero))]

end

variable {m : ℕ} {A : Type} [AddCommGroup A]
open scoped TensorProduct

/-- Span as integer combinations. -/
def generated (x : Fin m → A) := Submodule.span ℤ (Set.range x)

/-- Rational span is everything. -/
def Spans (x : Fin m → A) : Prop :=
  Submodule.span ℚ (Set.range fun i => (1:ℚ) ⊗ₜ[ℤ] (x i)) = ⊤

theorem spans_iff [Module.Finite ℤ A] (x : Fin m → A) :
    Spans x ↔ Module.finrank ℤ (generated x) = Module.finrank ℤ A := by
  let P := generated x
  have : Module.Flat ℤ ℚ := IsLocalization.flat _ (nonZeroDivisors ℤ)
  have h : P.baseChange ℚ = Submodule.span ℚ (Set.range fun i => (1:ℚ) ⊗ₜ[ℤ] (x i)) := by
    dsimp only [P]
    rw [generated, Submodule.baseChange_span, ← Set.range_comp]
    rfl
  unfold Spans
  rw [← h, ← (TensorProduct.isBaseChange ℤ A ℚ).finrank_eq,
    ← (TensorProduct.isBaseChange ℤ P ℚ).finrank_eq,
    (Submodule.toBaseChange.toLinearEquiv ℚ P).finrank_eq]
  exact ⟨fun e => by rw [e, finrank_top], Submodule.eq_top_of_finrank_eq⟩

theorem quotient_add [Module.Finite ℤ A] (P : Submodule ℤ A) :
    Module.finrank ℤ (A ⧸ P) + Module.finrank ℤ P = Module.finrank ℤ A :=
  P.finrank_quotient_add_finrank

theorem spans_iff_quotient [Module.Finite ℤ A] (x : Fin m → A) :
    Spans x ↔ Module.finrank ℤ (A ⧸ generated x) = 0 := by
  rw [spans_iff, ← quotient_add (generated x)]
  omega

/-- There is a finite integer matrix of relations of rank ≥ m-d. -/
def Relations (x : Fin m → A) (d : ℕ) : Prop :=
  ∃ (k : ℕ) (rows : Fin k → Fin m → ℤ),
    (∀ j, ∑ i, rows j i • x i = 0) ∧
    m ≤ d + Module.finrank ℤ (generated rows)

theorem relations_iff (x : Fin m → A) (d : ℕ) :
    Relations x d ↔ Module.finrank ℤ (generated x) ≤ d := by
  let f := Fintype.linearCombination ℤ x
  have hr : Module.finrank ℤ (generated x) + Module.finrank ℤ f.ker = m := by
    rw [show generated x = f.range from (Fintype.range_linearCombination ..).symm]
    erw [← f.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]
    simp
  constructor
  · rintro ⟨k, r, he, h⟩
    have hle : generated r ≤ f.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact he i)
    have := Submodule.finrank_mono hle
    omega
  · intro h
    obtain ⟨k, r, he⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian f.ker)
    change generated r = _ at he
    exact ⟨k, r, fun i => show r i ∈ f.ker from he ▸ Submodule.subset_span ⟨_,rfl⟩, by rw [he]; omega⟩

theorem rank_one [Module.Finite ℤ A] (hr : Module.finrank ℤ A = 1)
    (x : A) (hx : ∀ a : ℤ, a ≠ 0 → a • x ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ¬ Spans (fun _ : Fin 1 => (0:A)) ∧ Spans (fun _ : Fin 1 => k • x) := by
  rw [spans_iff, spans_iff, hr]
  refine ⟨?_, ?_⟩
  · have : generated (fun _ : Fin 1 => (0:A)) = ⊥ :=
      le_bot_iff.mp (Submodule.span_le.mpr (by rintro _ ⟨_,rfl⟩; exact zero_mem _))
    rw [this]
    simp
  · let P := generated (fun _ : Fin 1 => k • x)
    change Module.finrank ℤ P = _
    suffices Module.finrank ℤ P ≠ 0 by have := quotient_add P; omega
    intro h
    have hm : k • x ∈ P := Submodule.subset_span ⟨0,rfl⟩
    obtain ⟨a, ha, e⟩ := Module.finrank_eq_zero_iff.mp h ⟨_,hm⟩
    exact hx (a * k) (mul_ne_zero ha (by exact_mod_cast hk)) (by
      rw [mul_smul, natCast_zsmul]
      exact congrArg Subtype.val e)

variable (p : Nat.Primes) (n : ℕ)

/-- Universal (classical) tuple of marks in MW / p^n. -/
def marks (x : Fin m → A) : (Fin m → ZMod (p.val ^ n)) →+ ModPow p n A :=
  (Fintype.linearCombination _ fun i => ModPow.mk p n (x i)).toAddMonoidHom

theorem marks_single (x : Fin m → A) (i : Fin m) (z : ZMod (p.val ^ n)) :
    marks p n x (Pi.single i z) = z • ModPow.mk p n (x i) := by
  simp [marks, Fintype.linearCombination_apply, Pi.single_apply]

theorem marks_cast (x : Fin m → A) (b : Fin m → ℤ) :
    marks p n x (fun i => b i) = ModPow.mk p n (Fintype.linearCombination ℤ x b) := by
  simp [marks, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]

theorem marks_range (x : Fin m → A) :
    (marks p n x).range = (left p n (generated x)).range := by
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    choose a ha using fun i => ZMod.intCast_surjective (b i)
    rw [← show (fun i => ((a i : ℤ) : ZMod (p.val ^ n))) = b from funext ha, marks_cast]
    have hm : Fintype.linearCombination ℤ x a ∈ generated x := by
      rw [generated, ← Fintype.range_linearCombination]
      exact ⟨a, rfl⟩
    exact ⟨ModPow.mk p n ⟨_,hm⟩, rfl⟩
  · rintro _ ⟨y,rfl⟩
    induction y with | _ y =>
    obtain ⟨a,ha⟩ : (y : A) ∈ (Fintype.linearCombination ℤ x).range := by
      rw [Fintype.range_linearCombination]
      exact y.prop
    rw [left_mk, ← ha, ← marks_cast]
    exact ⟨_,rfl⟩

theorem exists_marks_full [Module.Finite ℤ A] :
    ∃ (k : ℕ) (x : Fin k → A), (marks p n x).range = ⊤ := by
  obtain ⟨k,x,h⟩ := Module.Finite.exists_fin (R:=ℤ) (M:=A)
  refine ⟨k,x,?_⟩
  rw [marks_range, generated, h]
  refine top_le_iff.mp fun y _ => ?_
  induction y with | _ y => exact ⟨ModPow.mk p n ⟨y,trivial⟩, rfl⟩

variable (A)

/-- Dimension of the p-kernel. -/
def torsDimension : ℕ :=
  letI : Module (ZMod p.val) (ntors A p.val) := AddCommGroup.zmodModule ntors.smul
  Module.finrank (ZMod p.val) (ntors A p.val)

private theorem card_basis (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    [Finite V] : Nat.card V = Nat.card F ^ Module.finrank F V := by
  have : Module.Finite F V := Module.Finite.of_finite
  calc
    _ = Nat.card (Fin (Module.finrank F V) → F) := Nat.card_congr (Module.finBasis F V).equivFun.toEquiv
    _ = _ := by rw [Nat.card_fun, Nat.card_fin]

theorem card_one [Module.Finite ℤ A] :
    Nat.card (ModPow p 1 A) = p.val ^ (Module.finrank ℤ A + torsDimension A p) := by
  rw [card_ModPow, pow_one, pow_add]
  let : Module (ZMod p.val) (ntors A p.val) := AddCommGroup.zmodModule ntors.smul
  have := finite_ntors A p.val p.prop.ne_zero
  rw [card_basis (ZMod p.val) (ntors A p.val), Nat.card_zmod]
  rfl

theorem mono_ntors : Monotone fun n : ℕ => ntors A (p.val ^ n) :=
  monotone_nat_of_le_succ fun n _ hx => ntors.mem_iff.mpr (by
    rw [pow_succ', mul_smul, ntors.mem_iff.mp hx, smul_zero])

theorem card_ntors_le [Finite (ntors A (p.val ^ (n+1)))] :
    Nat.card (ntors A (p.val ^ n)) ≤ Nat.card (ntors A (p.val ^ (n+1))) :=
  Nat.card_le_card_of_injective _ (Set.inclusion_injective (mono_ntors A p (Nat.le_succ _)))

open Filter in
theorem stable_ntors [Module.Finite ℤ A] :
    ∀ᶠ n : ℕ in atTop, ntors A (p.val ^ (n+1)) = ntors A (p.val ^ n) := by
  let f : ℕ →o Submodule ℤ A :=
    ⟨fun n => (ntors A (p.val ^ n)).toIntSubmodule, fun _ _ h => mono_ntors A p h⟩
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  filter_upwards [eventually_ge_atTop N] with n hn
  exact congrArg Submodule.toAddSubgroup
    ((hN _ (hn.trans (Nat.le_succ _))).symm.trans (hN _ hn))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
