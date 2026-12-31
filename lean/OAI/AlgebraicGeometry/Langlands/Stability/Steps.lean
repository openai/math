module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.Field.ZMod

/-! Peeling off elementary steps. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module
variable (p : ℕ)

def WildRoot (F : Type) [Field F] {L : Type} [Field L] [Algebra F L] (x : L) : Prop :=
  x ∉ (⊥ : IntermediateField F L) ∧
    (x ^ p ∈ (⊥ : IntermediateField F L) ∨ x ^ p - x ∈ (⊥ : IntermediateField F L))

/-- A nontrivial simple p-root or Artin-Schreier extension. -/
def Wild (F L : Type) [Field F] [Field L] [Algebra F L] : Prop :=
  ∃ x : L, F⟮x⟯ = ⊤ ∧ WildRoot p F x

variable {p} {F L M : Type} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

lemma wildRoot_map (f : L →ₐ[F] M) (x : L) :
    WildRoot p F (f x) ↔ WildRoot p F x := by
  have H (z : L) : f z ∈ (⊥ : IntermediateField F M) ↔ z ∈ (⊥ : IntermediateField F L) := by
    simp only [mem_bot, Set.mem_range, ← f.commutes]
    exact exists_congr fun _ ↦ f.injective.eq_iff
  rw [WildRoot, ← map_pow, ← map_sub, H, H, H]
  rfl

lemma not_surj (h : finrank F L ≠ 1) : ¬Function.Surjective (algebraMap F L) :=
  fun a ↦ h <| Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    ⟨(algebraMap F L).injective, a⟩

lemma WildRoot.step {x : L} (h : WildRoot p F x) :
    ∃ E : IntermediateField F L, finrank F E ≠ 1 ∧ Wild p F E := by
  refine ⟨F⟮x⟯, finrank_adjoin_simple_eq_one_iff.not.mpr h.1,
    ⟨x, mem_adjoin_simple_self F x⟩, ?_, (wildRoot_map F⟮x⟯.val _).mp h⟩
  apply lift_injective F⟮x⟯
  rw [lift_adjoin, Set.image_singleton, lift_top]

variable (p) [Fact p.Prime]

lemma sep_or_wild [FiniteDimensional F L] [CharP F p] (h : finrank F L ≠ 1) :
    ∃ E : IntermediateField F L, finrank F E ≠ 1 ∧ (Algebra.IsSeparable F E ∨ Wild p F E) := by
  by_cases hs : separableClosure F L ≠ ⊥
  · exact ⟨_, finrank_eq_one_iff.not.mpr hs, .inl inferInstance⟩
  suffices ∃ x : L, WildRoot p F x by
    obtain ⟨x, hx⟩ := this
    obtain ⟨E, he, he'⟩ := hx.step
    exact ⟨E, he, .inr he'⟩
  obtain ⟨x, hx⟩ := not_forall.mp (not_surj h)
  obtain ⟨n, hn⟩ := (isPurelyInseparable_iff_pow_mem F p).mp
    (separableClosure.eq_bot_iff.mp (not_ne_iff.mp hs)) x
  change x ^ _ ∈ (⊥ : IntermediateField F L) at hn
  induction n with
  | zero =>
    rw [pow_zero, pow_one] at hn
    exact (hx hn).elim
  | succ n ih =>
    by_cases ht : x ^ p ^ n ∈ (⊥ : IntermediateField F L)
    · exact ih ht
    rw [pow_succ, pow_mul] at hn
    exact ⟨_, ht, .inl hn⟩

/-- Every nontrivial orbit carries an equivariant affine ZMod p-coordinate.
Consider functions constant on fibers, normalized at 1. -/
private lemma coord {G X : Type} [Group G] [Finite G] [MulAction G X]
    (h : IsPGroup p G) (x : X) (u : G) (hu : u • x ≠ x) :
    ∃ f : G → ZMod p, (∀ g t, f (g * t) = f g + f t) ∧
      (∀ g, g • x = x → f g = 0) ∧ ∃ g, f g ≠ 0 := by
  classical
  let V : Submodule (ZMod p) (G → ZMod p) :=
    { carrier := {f | f 1 = 0 ∧ ∀ g t, g • x = t • x → f g = f t}
      zero_mem' := ⟨rfl, fun _ _ _ ↦ rfl⟩
      add_mem' := fun a b ↦ ⟨by simp [a.1, b.1], fun g t e ↦ by simp [a.2 _ _ e, b.2 _ _ e]⟩
      smul_mem' := fun k _ a ↦ ⟨by simp [a.1], fun g t e ↦ by simp [a.2 _ _ e]⟩ }
  have ne : Nontrivial V := by
    let f : V := ⟨fun g ↦ if g • x = x then 0 else 1, by simp,
      fun g t e ↦ by simp [e]⟩
    exact ⟨f, 0, fun he ↦ by simpa [f, hu] using congr($(he).1 u)⟩
  have hcard : p ∣ Nat.card V := by
    let := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    exact dvd_pow_self p finrank_pos.ne'
  let P (a : G) (f : V) : V := ⟨fun t ↦ f.1 (a⁻¹ * t) - f.1 a⁻¹, by simp,
    fun g t e ↦ sub_left_inj.mpr (f.2.2 _ _ (by rw [mul_smul, mul_smul, e]))⟩
  let : MulAction G V :=
    { smul := P
      one_smul := fun f ↦ Subtype.ext <| funext fun t ↦ by
        change (P 1 f).1 t = _
        simp [P, f.2.1]
      mul_smul := fun a b f ↦ Subtype.ext <| funext fun t ↦ by
        change (P _ f).1 t = (P a (P b f)).1 t
        simp [P, mul_assoc] }
  have h0 : (0 : V) ∈ MulAction.fixedPoints G V :=
    fun _ ↦ Subtype.ext <| funext fun _ ↦ sub_self _
  obtain ⟨f, hf, hn⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hcard h0
  refine ⟨f.1, fun g t ↦ ?_, fun g e ↦ (f.2.2 g 1 (by simpa)).trans f.2.1,
    not_forall.mp (fun h ↦ hn (Subtype.ext (funext h)).symm)⟩
  have he : P g⁻¹ f = f := hf g⁻¹
  simpa [P, sub_eq_iff_eq_add'] using congr($(he).1 t)

variable (M) [FiniteDimensional F M] [IsGalois F M]

private lemma wild_pgroup [CharP F p] [Algebra L M] [IsScalarTower F L M]
    (hp : IsPGroup p Gal(M/F)) (h : finrank F L ≠ 1) : ∃ x : L, WildRoot p F x := by
  obtain ⟨x, hx⟩ := not_forall.mp (not_surj h)
  let i := IsScalarTower.toAlgHom F L M
  have moved : ¬ ∀ g : Gal(M/F), g (i x) = i x := by
    rw [← IsGalois.mem_range_algebraMap_iff_fixed]
    rintro ⟨a, ha⟩
    exact hx ⟨a, i.injective ((i.commutes _).trans ha)⟩
  obtain ⟨g, hg⟩ := not_forall.mp moved
  obtain ⟨f, add, fix, σ, hσ⟩ := coord p hp (i x) g hg
  have := charP_of_injective_algebraMap (algebraMap F M).injective p
  let φ := ZMod.castHom (dvd_refl p) M
  have fixes (r : M →+* M) (a) : r (φ a) = φ a :=
    DFunLike.congr_fun (Subsingleton.elim (r.comp φ) φ) a
  obtain ⟨y, hy⟩ := Algebra.trace_surjective F M 1
  have tr : (∑ τ : Gal(M/F), τ y) = 1 := by rw [← trace_eq_sum_automorphisms, hy, map_one]
  let z := ∑ τ, φ (f τ) * τ y
  have eq (t : Gal(M/F)) : t z = z - φ (f t) := by
    calc
      _ = ∑ a : Gal(M/F), (φ (f (t * a)) - φ (f t)) * (t * a) y := by
        unfold z
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        have hf : t (φ (f a)) = _ := fixes t.toAlgHom.toRingHom (f a)
        rw [add, map_add, add_sub_cancel_left, map_mul, hf]
        rfl
      _ = ∑ a, (φ (f a) - φ (f t)) * a y :=
        Equiv.sum_comp (Equiv.mulLeft t) (fun a ↦ (φ (f a) - φ (f t)) * a y)
      _ = _ := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, tr, mul_one, z]
  have := IsGalois.tower_top_of_isGalois F L M
  have := FiniteDimensional.right F L M
  have hz : ∀ t : Gal(M/L), t z = z := by
    intro t
    change (t.restrictScalars F) z = _
    rw [eq, fix _ (t.commutes _), map_zero, sub_zero]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed z).mpr hz
  refine ⟨a, (wildRoot_map i a).mp ?_⟩
  change i a = _ at ha
  rw [ha]
  constructor
  · intro hm
    apply hσ
    have he := (IsGalois.mem_bot_iff_fixed z).mp hm σ
    simpa [eq] using he
  · right
    refine (IsGalois.mem_bot_iff_fixed _).mpr fun t ↦ ?_
    have hf : φ (f t) ^ p = _ := fixes (frobenius M p) (f t)
    rw [map_sub, map_pow, eq, sub_pow_char, hf, sub_sub_sub_cancel_right]

lemma coprime_or_wild [CharP F p] [Algebra L M] [IsScalarTower F L M]
    (h : finrank F L ≠ 1) :
    (∃ E : IntermediateField F M, finrank F E ≠ 1 ∧ ¬ p ∣ finrank F E) ∨
      ∃ x : L, WildRoot p F x := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p Gal(M/F)))
  let H : Subgroup Gal(M/F) := P
  have hi : finrank F (fixedField H) = H.index := by
    refine Nat.eq_of_mul_eq_mul_right (m := Nat.card H) Nat.card_pos ?_
    rw [H.index_mul_card, IsGalois.card_aut_eq_finrank, ← finrank_fixedField_eq_card,
      finrank_mul_finrank]
  by_cases e : H.index = 1
  · right
    refine wild_pgroup p M (P.isPGroup'.of_surjective H.subtype fun a ↦ ?_) h
    exact ⟨⟨a, by change a ∈ H; rw [Subgroup.index_eq_one.mp e]; trivial⟩, rfl⟩
  · left
    exact ⟨fixedField H, hi ▸ e, hi ▸ P.not_dvd_index⟩

lemma galoisStep [CharP F p] (h : finrank F M ≠ 1) :
    ∃ E : IntermediateField F M, finrank F E ≠ 1 ∧ ((¬ p ∣ finrank F E) ∨ Wild p F E) := by
  rcases coprime_or_wild p M h with ⟨E, hh, hc⟩ | ⟨x, hx⟩
  · exact ⟨E, hh, .inl hc⟩
  · obtain ⟨E, hh, hw⟩ := hx.step
    exact ⟨E, hh, .inr hw⟩

end OAI.AlgebraicGeometry.Langlands.Stability
