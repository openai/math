module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Formal certificate problem stripped to finite-group Kummer sequences and
an exact 'screen' (W, normalized length, K, identification).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open Common Function


open CategoryTheory CategoryTheory.Limits

variable (p : Nat.Primes) (A T : Type) [AddCommGroup A] [AddCommGroup T]

/-- Finite-level exact sequences of Selmer groups; T = Sha. -/
structure Sequences where
  sel : ℕ → ModuleCat ℤ
  finite : ∀ n, Finite (sel n)
  points : ∀ n, ModPow p n A →+ sel n
  inj : ∀ n, Injective (points n)
  obs : ∀ n, sel n →+ ntors T (p.val ^ n)
  surj : ∀ n, Surjective (obs n)
  ex : ∀ n, Exact (points n) (obs n)

attribute [instance] Sequences.finite

variable {p A T} (s : Sequences p A T)

structure Screen (C : Type*) [Category* C] [Abelian C] where
  W : ModuleCat.{0} ℤ ⥤ C
  [additive : W.Additive]
  [lex : PreservesFiniteLimits W]
  [rex : PreservesFiniteColimits W]
  len : C → ℝ
  norm : ∀ {X} (M : ModuleCat ℤ) [Finite M], (X ≅ W.obj M) → len X = Real.log (Nat.card M)
  K : ℕ → C
  iso : ∀ n, W.obj (s.sel n) ≅ K n

attribute [instance] Screen.additive Screen.lex Screen.rex


def arrow {M N : ModuleCat.{0} ℤ} (f : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom
    { f with
      map_smul' := fun n x => by
        have h := f.map_zsmul n x
        rw [← Int.cast_smul_eq_zsmul ℤ, ← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] at h
        exact h }

variable {m : ℕ} (n : ℕ)

abbrev Label (p : Nat.Primes) (n : ℕ) := ModuleCat.of ℤ (ZMod (p.val ^ n))
abbrev Labels (p : Nat.Primes) (n m : ℕ) := ModuleCat.of ℤ (Fin m → ZMod (p.val ^ n))

def single (i : Fin m) : Label p n ⟶ Labels p n m :=
  ModuleCat.ofHom (LinearMap.single ℤ (fun _ => ZMod (p.val ^ n)) i)

def proj (i : Fin m) : Labels p n m ⟶ Label p n :=
  ModuleCat.ofHom (LinearMap.proj i)

lemma total : ∑ i : Fin m, proj n i ≫ single n i = 𝟙 (Labels p n m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro x
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact Finset.univ_sum_single x

namespace Sequences

/-- Classical single-point label via the Kummer class. -/
def one (x : A) : Label p n ⟶ s.sel n :=
  arrow ((s.points n).comp (LinearMap.toSpanSingleton (ZMod (p.val ^ n)) _
    (ModPow.mk p n x)).toAddMonoidHom)

lemma one_one (x : A) :
    s.one n x (1 : ZMod (p.val ^ n)) = s.points n (ModPow.mk p n x) :=
  congrArg _ (one_smul _ _)

def tuple (x : Fin m → A) : Labels p n m ⟶ s.sel n :=
  arrow ((s.points n).comp (marks p n x))


lemma single_tuple (x : Fin m → A) (i : Fin m) :
    single n i ≫ s.tuple n x = s.one n (x i) := by
  ext z
  exact congrArg (s.points n) (marks_single p n x i z)

lemma one_eq (a b : A) (h : ModPow.mk p n a = ModPow.mk p n b) :
    s.one n a = s.one n b := by
  unfold one
  rw [h]

variable (x : Fin m → A)

abbrev R (p : Nat.Primes) (n : ℕ) (x : Fin m → A) :=
  ModuleCat.of ℤ (marks p n x).range

def e (p : Nat.Primes) (n : ℕ) (x : Fin m → A) : Labels p n m ⟶ R p n x :=
  arrow (marks p n x).rangeRestrict

instance : Epi (e p n x) :=
  ModuleCat.epi_iff_surjective _ |>.mpr (marks p n x).rangeRestrict_surjective

def i : R p n x ⟶ s.sel n :=
  arrow ((s.points n).comp (marks p n x).range.subtype)

instance : Mono (s.i n x) :=
  ModuleCat.mono_iff_injective _ |>.mpr ((s.inj n).comp Subtype.val_injective)

lemma e_i : e p n x ≫ s.i n x = s.tuple n x := rfl

include s in
lemma finite_R : Finite (R p n x) :=
  Finite.of_injective _ ((ModuleCat.mono_iff_injective (s.i n x)).mp inferInstance)

abbrev rangeQuot {R : Type} [Ring R] {M N : ModuleCat R} (f : M ⟶ N) :=
  ModuleCat.of R (N ⧸ f.hom.range)

abbrev Q := rangeQuot (s.i n x)

instance : Finite (s.Q n x) :=
  Finite.of_surjective _ (Submodule.Quotient.mk_surjective (s.i n x).hom.range)

lemma card_sel :
    Nat.card (s.sel n) = Nat.card (ModPow p n A) * Nat.card (ntors T (p.val ^ n)) := by
  rw [card_range _ _ (s.ex n) (s.surj n),
    ← Nat.card_congr (AddMonoidHom.ofInjective (s.inj n)).toEquiv, mul_comm]

include s in
lemma finite_t : Finite (ntors T (p.val ^ n)) := Finite.of_surjective _ (s.surj n)

lemma card_Q :
    Nat.card (s.Q n x) = Nat.card (ModPow p n (A ⧸ generated x)) * Nat.card (ntors T (p.val ^ n)) := by
  have := s.finite_R n x
  apply mul_right_cancel₀ (show Nat.card (R p n x) ≠ 0 from Nat.card_pos.ne')
  calc
    _ = Nat.card (s.sel n) := by
      rw [Nat.card_congr (LinearEquiv.ofInjective (s.i n x).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)).toEquiv]
      rw [mul_comm]
      exact (Submodule.card_eq_card_quotient_mul_card (s.i n x).hom.range).symm
    _ = _ := by
      rw [card_sel, factor _ _ (generated x), ← marks_range, mul_right_comm]

end Sequences

namespace Screen
open Sequences

variable {n} {s} {C : Type*} [Category* C] [Abelian C] (D : Screen s C)
-- override n binder after D
variable (k : ℕ)

/-- Kummer mark. -/
def mark (a : A) : D.W.obj (Label p k) ⟶ D.K k :=
  D.W.map (s.one k a) ≫ (D.iso k).hom

/-- Tuple of Kummer marks. -/
def tuple (x : Fin m → A) : D.W.obj (Labels p k m) ⟶ D.K k :=
  D.W.map (s.tuple k x) ≫ (D.iso k).hom

variable (x : Fin m → A)

/-- Subobject generated by marks. -/
abbrev J := image (D.tuple k x)

/-- Quotient by marks. At k=0 this will be a zero object. -/
abbrev B := cokernel (D.tuple k x)

/-- Normalized length of B divided by log p. -/
def b := D.len (D.B k x) / Real.log p.val

@[reassoc]
lemma single_tuple (i : Fin m) :
    D.W.map (single k i) ≫ D.tuple k x = D.mark k (x i) := by
  rw [tuple, ← Category.assoc, ← Functor.map_comp, Sequences.single_tuple]
  rfl


lemma tuple_zero_iff {Y : C} (f : D.K k ⟶ Y) :
    D.tuple k x ≫ f = 0 ↔ ∀ i, D.mark k (x i) ≫ f = 0 := by
  constructor
  · intro h i
    rw [← single_tuple_assoc, h, comp_zero]
  · intro h
    rw [← Category.id_comp (D.tuple k x ≫ f), ← D.W.map_id, ← total, D.W.map_sum,
      Preadditive.sum_comp]
    simp only [Functor.map_comp, Category.assoc, single_tuple_assoc, h, comp_zero, Finset.sum_const_zero]

lemma mark_eq (a b : A) (h : ModPow.mk p k a = ModPow.mk p k b) :
    D.mark k a = D.mark k b := by rw [mark, mark, s.one_eq k a b h]

lemma factor :
    D.W.map (e p k x) ≫ D.W.map (s.i k x) ≫ (D.iso k).hom = D.tuple k x := by
  rw [← Category.assoc, ← Functor.map_comp, e_i]
  rfl

attribute [local instance] strongEpi_of_epi in
def JIso : D.J k x ≅ D.W.obj (R p k x) :=
  (image.isoStrongEpiMono _ _ (D.factor k x)).symm

def BIso : D.B k x ≅ D.W.obj (s.Q k x) :=
  (cokernelIsoOfEq (D.factor k x).symm) ≪≫
  cokernelEpiComp _ _ ≪≫ cokernelCompIsIso _ _ ≪≫
  (PreservesCokernel.iso _ _).symm ≪≫
  D.W.mapIso (ModuleCat.cokernelIsoRangeQuotient (s.i k x))

/-- Normalized length is used only on objects known to be W of finite. -/
def Measured (X : C) : Prop :=
  ∃ M : ModuleCat ℤ, Finite M ∧ Nonempty (X ≅ D.W.obj M)

lemma measured_K : D.Measured (D.K k) :=
  ⟨_, s.finite k, ⟨(D.iso k).symm⟩⟩
lemma measured_J : D.Measured (D.J k x) :=
  ⟨_, s.finite_R k x, ⟨D.JIso k x⟩⟩
lemma measured_B : D.Measured (D.B k x) :=
  ⟨s.Q k x, inferInstance, ⟨D.BIso k x⟩⟩

lemma len_J :
    D.len (D.J k x) = Real.log (Nat.card (marks p k x).range) := by
  have := s.finite_R k x
  exact D.norm _ (D.JIso k x)

lemma len_B :
    D.len (D.B k x) =
      Real.log ((Nat.card (ModPow p k (A ⧸ generated x)) *
        Nat.card (ntors T (p.val ^ k)) : ℕ) : ℝ) := by
  rw [D.norm _ (D.BIso k x), s.card_Q]


private theorem q_zero : Subsingleton (s.Q 0 x) := by
  have : Subsingleton (ModPow p 0 (A ⧸ generated x)) :=
    ⟨fun a b => sub_eq_zero.mp (by simpa using ModPow.nsmul_eq_zero (a-b))⟩
  have : Subsingleton (ntors T (p.val ^ 0)) :=
    ⟨fun a b => sub_eq_zero.mp (by
      calc
        a-b = p.val ^ 0 • (a-b) := ((congrArg (· • (a-b)) (pow_zero _)).trans (one_smul ..)).symm
        _ = 0 := ntors.smul _)⟩
  have h : Nat.card (s.Q 0 x) = 1 := by
    rw [s.card_Q, Nat.card_unique, Nat.card_unique, mul_one]
  exact (Nat.card_eq_one_iff_unique.mp h).1

lemma B_zero : IsZero (D.B 0 x) :=
  (D.W.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr (q_zero x))).of_iso (D.BIso 0 x)

lemma b_zero : D.b 0 x = 0 := by
  have : Subsingleton (s.Q 0 x) := q_zero x
  rw [b, D.norm _ (D.BIso 0 x), Nat.card_unique, Nat.cast_one, Real.log_one, zero_div]

lemma logp_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

variable [Module.Finite ℤ A]

/-- A plateau is positive evidence of spanning. Does not require T finite. -/
theorem spans_of_plateau (h : D.b (k+1) x = D.b k x) : Spans x := by
  rw [spans_iff_quotient]
  by_contra hc
  apply (show D.b k x < D.b (k+1) x from ?_).ne h.symm
  let Q := A ⧸ generated x
  have := finite_quotient A (generated x)
  have := s.finite_t k
  have := s.finite_t (k+1)
  have := finite_ntors Q _ (pow_ne_zero k p.prop.ne_zero)
  have := finite_ntors Q _ (pow_ne_zero (k+1) p.prop.ne_zero)
  rw [b, b, D.len_B, D.len_B]
  apply (div_lt_div_iff_of_pos_right (logp_pos p)).mpr
  apply Real.log_lt_log
  · exact_mod_cast Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.cast_lt.mpr
  apply mul_lt_mul _ (card_ntors_le ..) Nat.card_pos (Nat.zero_le _)
  rw [card_ModPow, card_ModPow]
  apply mul_lt_mul _ (card_ntors_le ..) Nat.card_pos (Nat.zero_le _)
  exact pow_lt_pow_left₀ (pow_lt_pow_right₀ p.prop.one_lt (Nat.lt_succ_self k)) (Nat.zero_le _) hc

open Filter in
theorem plateau_of_spans [Finite T] (h : Spans x) :
    ∀ᶠ k : ℕ in atTop, D.b (k+1) x = D.b k x := by
  rw [spans_iff_quotient] at h
  have := finite_quotient A (generated x)
  have : Module.Finite ℤ T := Module.Finite.of_finite
  filter_upwards [stable_ntors (A ⧸ generated x) p, stable_ntors T p] with k h₁ h₂
  rw [b, b, D.len_B, D.len_B, card_ModPow, card_ModPow, h, h₁, h₂, pow_zero, pow_zero]

/-- Certificate of spanning. -/
theorem certificate [Finite T] :
    Spans x ↔ ∃ k, D.b (k+1) x = D.b k x :=
  ⟨fun h => (D.plateau_of_spans x h).exists,
    fun ⟨k,h⟩ => D.spans_of_plateau k x h⟩

/-- Certificate of nonspanning. Does not require T finite. -/
theorem negative :
    ¬ Spans x ↔ ∃ (d : ℕ) (_ : Relations x d) (m' : ℕ) (y : Fin m' → A),
      (d + (torsDimension A p : ℝ)) * Real.log p.val < D.len (D.J 1 y) := by
  simp_rw [relations_iff, D.len_J]
  rw [spans_iff]
  have hr := quotient_add (generated x)
  have he : Real.log (Nat.card (ModPow p 1 A)) =
      (Module.finrank ℤ A + (torsDimension A p : ℝ)) * Real.log p.val := by
    rw [card_one, Nat.cast_pow, Real.log_pow, Nat.cast_add]
  constructor
  · intro h
    obtain ⟨m',y,hy⟩ := exists_marks_full (A:=A) p 1
    refine ⟨_, le_rfl, m', y, ?_⟩
    rw [hy, AddSubgroup.card_top, he]
    apply mul_lt_mul_of_pos_right _ (logp_pos p)
    exact_mod_cast Nat.add_lt_add_right (show Module.finrank ℤ (generated x) <
      Module.finrank ℤ A from by omega) _
  · rintro ⟨d,hd,m',y,hy⟩ eq
    apply hy.not_ge
    apply le_trans (b:=Real.log (Nat.card (ModPow p 1 A)))
    · exact Real.log_le_log (by exact_mod_cast Nat.card_pos)
        (by exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective)
    · rw [he, ← eq]
      apply mul_le_mul_of_nonneg_right _ (logp_pos p).le
      exact_mod_cast Nat.add_le_add_right hd _


/-- One-point lists (0) and (p^N a), indistinguishable by their marks through level N. -/
theorem delay (hr : Module.finrank ℤ A = 1) (a : A)
    (ha : ∀ i : ℤ, i ≠ 0 → i • a ≠ 0) (N : ℕ) :
    ¬ Spans (fun _ : Fin 1 => (0:A)) ∧
    Spans (fun _ : Fin 1 => p.val ^ N • a) ∧
    ∀ n ≤ N,
      s.points n (ModPow.mk p n 0) = s.points n (ModPow.mk p n (p.val ^ N • a)) ∧
      D.mark n 0 = D.mark n (p.val ^ N • a) := by
  obtain ⟨h,h'⟩ := rank_one hr a ha _ (pow_ne_zero N p.prop.ne_zero)
  refine ⟨h, h', fun n hn => ?_⟩
  have hh : ModPow.mk p n 0 = ModPow.mk p n (p.val ^ N • a) := by
    rw [map_zero, map_nsmul, ModPow.nsmul_eq_zero_of_le _ hn]
  exact ⟨congrArg _ hh, D.mark_eq n _ _ hh⟩

end Screen

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
