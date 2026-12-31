module

public import OAI.NumberTheory.Langlands.AG.Todd.Aug
public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import Mathlib.RingTheory.LocalProperties.Basic

/-!
A spanning lemma for finite p-nil augmented algebras whose conormal splits into lines.
-/

public section
namespace OAI.NumberTheory.Langlands.AG.Todd

variable {R L B S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [CommRing B] [Algebra R B] [CommRing S] {p : ℕ}

private lemma local_triv [IsLocalRing R] (h : HasRank R L 1) : Nonempty (L ≃ₗ[R] R) := by
  have := h.finite
  have := h.projective
  have : Module.Free R L := Module.free_of_flat_of_isLocalRing
  exact ⟨.ofFinrankEq _ _ (by rw [h.finrank, Module.finrank_self])⟩

private lemma line [IsLocalRing S] (h : HasRank R L 1) (φ : R →+* S) :
    ∃ g : L →ₛₗ[φ] S, IsBC g ∧ ∃ x, IsUnit (g x) := by
  let := φ.toAlgebra
  have hf := isBC_extendSL R S L
  obtain ⟨e⟩ := local_triv (h.baseChange hf)
  have hg := (IsBC.equiv e).comp hf
  refine ⟨_, hg, ?_⟩
  by_contra! hn
  have hall (y : S) : y ∈ IsLocalRing.maximalIdeal S :=
    hg.inductionOn y hn (fun _ _ ↦ add_mem) (fun r _ ↦ Submodule.smul_mem _ r)
  exact hall 1 isUnit_one

private lemma local_eq [IsLocalRing S] (φ : B →+* S)
    (h : HasRank R L 1) (f : L →ₗ[R] B) (hf : ∀ x, f x ^ p = 0)
    (b : B) (hb : b ∈ LinearMap.range f ^ p) : φ b = 0 := by
  obtain ⟨g, hg, x, hx⟩ := line h (φ.comp (algebraMap R B))
  let f' : L →ₛₗ[φ.comp (algebraMap R B)] S :=
    { toFun := fun y ↦ φ (f y)
      map_add' _ _ := by rw [map_add, map_add]
      map_smul' _ _ := by rw [map_smul, Algebra.smul_def, map_mul]; rfl }
  obtain ⟨l, hl, _⟩ := hg f'
  have divides (y : L) : φ (f x) ∣ φ (f y) := by
    change f' x ∣ f' y
    obtain ⟨u, hu⟩ := (hx.dvd : _ ∣ g y)
    rw [← hl, ← hl, hu, mul_comm, ← smul_eq_mul, map_smul]
    exact dvd_mul_left _ _
  have aux (i : ℕ) (z : B) (hz : z ∈ LinearMap.range f ^ i) : φ (f x) ^ i ∣ φ z := by
    induction i generalizing z with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ i ih =>
      rw [pow_succ] at hz ⊢
      refine Submodule.mul_induction_on hz ?_ ?_
      · rintro z hz _ ⟨y, rfl⟩
        rw [map_mul]
        exact mul_dvd_mul (ih z hz) (divides y)
      · intro a b ha hb
        rw [map_add]
        exact dvd_add ha hb
  simpa [← map_pow, hf] using aux p b hb

/-- The pth *power* of the range of a p-nil line is zero: locally this is the
principal case. -/
lemma line_range_pow (h : HasRank R L 1) (f : L →ₗ[R] B) (hf : ∀ x, f x ^ p = 0) :
    LinearMap.range f ^ p = 0 := by
  refine bot_unique (fun b hb ↦ ?_)
  change b = 0
  exact eq_zero_of_localization b fun _ _ ↦ local_eq _ h f hf b hb

private lemma nil_of_fg (U : Submodule R B) (hu : U.FG) :
    (∀ b ∈ U, b ^ p = 0) → IsNilpotent U := by
  refine Submodule.fg_induction (motive := fun V _ ↦ (∀ b ∈ V, b ^ p = 0) → IsNilpotent V) ?_ ?_ U hu
  · intro x hx
    refine ⟨p, ?_⟩
    rw [Submodule.span_pow, Set.singleton_pow,
      hx _ (Submodule.mem_span_singleton_self _), Submodule.span_zero_singleton]
    rfl
  · intro V W _ _ hv hw h
    exact (Commute.all V W).isNilpotent_add (hv fun x hx ↦ h x (Submodule.mem_sup_left hx))
      (hw fun x hx ↦ h x (Submodule.mem_sup_right hx))

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k}

lemma Aug.fg (D : Aug A) [Module.Finite A D.B] : D.I.FG := by
  let f : D.B →ₗ[A] D.B :=
    { toFun := fun x ↦ x - D.i (D.e x)
      map_add' _ _ := by rw [map_add, map_add, sub_add_sub_comm]
      map_smul' _ _ := by
        rw [D.smul, map_mul, D.e_i, map_mul]
        change _ = D.i _ * _
        rw [mul_sub]; rfl }
  refine Module.Finite.iff_fg.mp (.of_surjective (f.codRestrict D.I D.sub_mem) ?_)
  rintro ⟨x, hx⟩
  refine ⟨x, Subtype.ext ?_⟩
  change x - D.i (D.e x) = x
  rw [(D.mem x).mp hx, map_zero, sub_zero]

/-- If U generates mod square, any module containing 1 and stable by U is everything. -/
private lemma reach (V U I : Submodule R B) (hn : IsNilpotent I)
    (top : ⊤ ≤ I + 1) (gen : I ≤ U + I ^ 2) (sub : U ≤ I)
    (one : 1 ≤ V) (mul : U * V ≤ V) : V = ⊤ := by
  have step (n : ℕ) : ⊤ ≤ V + I ^ (n+1) := by
    induction n with
    | zero =>
      rw [pow_one, add_comm]
      exact top.trans (add_le_add le_rfl one)
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      calc
        I ^ (n+1) = I * I ^ n := pow_succ' ..
        _ ≤ (U + I ^ 2) * I ^ n := mul_le_mul' gen le_rfl
        _ = U * I ^ n + I ^ (n+1+1) := by rw [add_mul, ← pow_add, Nat.add_comm 2]
        _ ≤ _ := by
          refine sup_le ?_ le_sup_right
          refine (mul_le_mul' le_rfl (le_top.trans ih)).trans ?_
          rw [mul_add, pow_succ' _ (n+1)]
          exact add_le_add mul (mul_le_mul' sub le_rfl)
  obtain ⟨n, hn⟩ := hn
  specialize step n
  rw [pow_succ, hn, zero_mul, add_zero] at step
  exact top_unique step

variable {ι : Type} [Fintype ι]

open Finset in
private lemma all_products (I : Submodule R B) (hn : IsNilpotent I)
    (top : ⊤ ≤ I + 1) (W : ι → Submodule R B)
    (gen : I ≤ (⨆ i, W i) + I ^ 2) (sub : ∀ i, W i ≤ I)
    (nil : ∀ i, W i ^ p = 0) :
    (∏ i, ∑ j ∈ range p, W i ^ j) = ⊤ := by
  classical
  let V i := ∑ j ∈ range p, W i ^ j
  have eq (i) : V i = W i * V i + 1 := by
    calc
      _ = ∑ j ∈ range (p+1), W i ^ j := by rw [sum_range_succ, nil, add_zero]
      _ = _ := by simp_rw [V, sum_range_succ', mul_sum, pow_succ', pow_zero]
  apply reach (∏ i, V i) _ _ hn top gen (iSup_le sub)
  · apply one_le_prod
    intro i _
    rw [eq]
    exact le_sup_right
  · rw [Submodule.iSup_mul]
    refine iSup_le fun i ↦ ?_
    rw [← mul_prod_erase _ V (mem_univ i), ← mul_assoc]
    apply mul_le_mul' _ le_rfl
    exact (le_sup_left (b := 1)).trans_eq (eq i).symm

/-- Given a splitting of conormal, find line maps generating the algebra.
Use projectivity to lift into I; conclude via `all_products`. -/
lemma Aug.generate (D : Aug A) [Module.Finite A D.B]
    (nil : ∀ b ∈ D.I, b ^ p = 0)
    {L : ι → Type} [∀ i, AddCommGroup (L i)] [∀ i, Module A (L i)]
    (rank : ∀ i, HasRank A (L i) 1) (split : (∀ i, L i) ≃ₗ[A] D.Omega) :
    ∃ f : ∀ i, L i →ₗ[A] D.B, (∏ i, ∑ j ∈ Finset.range p, LinearMap.range (f i) ^ j) = ⊤ := by
  classical
  have : ∀ i, Module.Projective A (L i) := fun i ↦ (rank i).projective
  have := Module.Projective.of_equiv (DirectSum.linearEquivFunOnFintype A ι L)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property _ split.toLinearMap D.surj_I
  let s := D.I.subtype ∘ₗ g
  let f i := s ∘ₗ LinearMap.single A L i
  refine ⟨f, all_products D.I (nil_of_fg _ D.fg nil) D.top_le _ ?_ ?_ ?_⟩
  · intro b hb
    obtain ⟨x, hx⟩ := split.surjective (D.d b)
    refine Submodule.mem_sup.mpr ⟨s x, ?_, b - s x, D.ker (D.I.sub_mem hb (g x).2) ?_,
      add_sub_cancel ..⟩
    · rw [← Finset.univ_sum_single x, map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ le_iSup (fun i ↦ LinearMap.range (f i)) i
        (show (f i) (x i) ∈ _ from ⟨x i, rfl⟩)
    · rw [map_sub, sub_eq_zero, ← hx]
      exact LinearMap.congr_fun hg.symm x
  · rintro i _ ⟨x, rfl⟩
    exact (g (LinearMap.single A L i x)).2
  · exact fun i ↦ line_range_pow (rank i) (f i) fun x ↦ nil _ (g (LinearMap.single A L i x)).2

end OAI.NumberTheory.Langlands.AG.Todd
