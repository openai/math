module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear algebra of relative configurations

For the rank-slope argument we work in one ambient finite dimensional vector space.
We consider intervals `A ≤ B` of subspaces, words of vectors in `B \ A`, and ambient
automorphisms fixing A pointwise.

Our elementary basis API here uses words (`List V`) and a rank definition of independence
(the definition is general but the interpretation as a basis of `B/A` presumes
finite dimensionality).
It includes interval automorphism results:

* `transitive`: transitivity on one such vector
* `Basis.transitive`: transitivity on bases
* `patch`: can patch an automorphism on `B` with identity on a complementary interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def span (A : Submodule F V) (w : List V) : Submodule F V :=
  A ⊔ Submodule.span F {x | x ∈ w}

def rank (A : Submodule F V) : ℕ := Module.finrank F A

/-- Each letter in `B \ A`. -/
def Valid (A B : Submodule F V) (w : List V) : Prop :=
  ∀ x ∈ w, x ∈ B ∧ x ∉ A

/-- (In finite dimension) the letters give an ordered basis modulo A. -/
def Basis (A B : Submodule F V) (w : List V) : Prop :=
  span A w = B ∧ rank A + w.length = rank B

def Fix (e : V ≃ₗ[F] V) (A : Submodule F V) : Prop :=
  ∀ x ∈ A, e x = x

def image (e : V ≃ₗ[F] V) (A : Submodule F V) : Submodule F V :=
  A.map e.toLinearMap

variable {A B C : Submodule F V} {e e' : V ≃ₗ[F] V} {x y : V} {w u : List V}

/-! ## Spans -/

theorem le_span (A : Submodule F V) (w : List V) : A ≤ span A w := le_sup_left

theorem mem_span (A : Submodule F V) (hx : x ∈ w) : x ∈ span A w :=
  (show Submodule.span F {x | x ∈ w} ≤ span A w from le_sup_right)
    (Submodule.subset_span hx)

theorem span_le : span A w ≤ B ↔ A ≤ B ∧ ∀ x ∈ w, x ∈ B := by
  rw [span, sup_le_iff, Submodule.span_le]
  rfl

@[simp] theorem span_nil (A : Submodule F V) : span A [] = A := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [span_le, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]

theorem span_mono (h : A ≤ B) (hw : w ⊆ u) : span A w ≤ span B u :=
  span_le.mpr ⟨h.trans (le_span ..), fun _ hx => mem_span _ (hw hx)⟩

theorem span_perm (A : Submodule F V) (h : w.Perm u) : span A w = span A u :=
  le_antisymm (span_mono le_rfl h.subset) (span_mono le_rfl h.symm.subset)

theorem span_sup (A B : Submodule F V) (w : List V) :
    span (A ⊔ B) w = A ⊔ span B w := sup_assoc ..

theorem span_append (A : Submodule F V) (w u : List V) :
    span A (w ++ u) = span (span A w) u := by
  refine eq_of_forall_ge_iff fun B => ?_
  rw [span_le, span_le, span_le, List.forall_mem_append, and_assoc]

theorem span_append_sup (A : Submodule F V) (w u : List V) :
    span A (w ++ u) = span A w ⊔ span A u := by
  rw [span_append, ← span_sup, sup_eq_left.mpr (le_span ..)]

theorem span_cons (A : Submodule F V) (x : V) (w : List V) :
    span A (x :: w) = span (span A [x]) w := span_append A [x] w

theorem span_cons' (A : Submodule F V) (x : V) (w : List V) :
    span A (x :: w) = span (span A w) [x] :=
  (span_perm A (show ([x] ++ w).Perm (w ++ [x]) from List.perm_append_comm)).trans
    (span_append A w [x])

theorem span_singleton_le : span A [x] ≤ B ↔ A ≤ B ∧ x ∈ B := by
  simp [span_le]

theorem span_singleton (A : Submodule F V) (x : V) :
    span A [x] = A ⊔ Submodule.span F {x} := by
  simp [span]

theorem mem_span_singleton (A : Submodule F V) (x : V) : x ∈ span A [x] :=
  mem_span _ List.mem_cons_self

theorem span_singleton_of_mem (hx : x ∈ A) : span A [x] = A :=
  le_antisymm (span_singleton_le.mpr ⟨le_rfl, hx⟩) (le_span ..)

theorem lt_span_singleton (hx : x ∉ A) : A < span A [x] :=
  lt_of_le_not_ge (le_span ..) fun h => hx (h (mem_span_singleton A x))

theorem mem_span_singleton_iff :
    y ∈ span A [x] ↔ ∃ t : F, y - t • x ∈ A := by
  constructor
  · rw [span_singleton, Submodule.mem_sup]
    rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨t, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨t, ht⟩
    have h : t • x ∈ span A [x] := Submodule.smul_mem _ _ (mem_span_singleton A x)
    simpa only [sub_add_cancel] using Submodule.add_mem _ (le_span A [x] ht) h

theorem exists_notMem (h : A < B) : ∃ x ∈ B, x ∉ A := by
  by_contra! hn
  exact h.not_ge (fun x => hn x)

/-! ## Ambient automorphisms -/

theorem mem_image : x ∈ image e A ↔ ∃ y ∈ A, e y = x := Submodule.mem_map

@[simp] theorem apply_mem_image : e x ∈ image e A ↔ x ∈ A := by
  simp [mem_image]

theorem image_le : image e A ≤ B ↔ ∀ x ∈ A, e x ∈ B := by
  constructor
  · exact fun h x hx => h (apply_mem_image.mpr hx)
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact h y hy

theorem image_le_image : image e A ≤ image e B ↔ A ≤ B := by
  simp only [image_le, apply_mem_image]
  rfl

theorem image_sup (e : V ≃ₗ[F] V) (A B : Submodule F V) :
    image e (A ⊔ B) = image e A ⊔ image e B :=
  Submodule.map_sup A B e.toLinearMap

theorem image_inf (e : V ≃ₗ[F] V) (A B : Submodule F V) :
    image e (A ⊓ B) = image e A ⊓ image e B :=
  Submodule.map_inf e.toLinearMap e.injective

@[simp] theorem image_refl (A : Submodule F V) : image (LinearEquiv.refl F V) A = A :=
  Submodule.map_id A

theorem image_trans (e e' : V ≃ₗ[F] V) (A : Submodule F V) :
    image (e.trans e') A = image e' (image e A) :=
  Submodule.map_comp e.toLinearMap e'.toLinearMap A

@[simp] theorem image_symm_image (e : V ≃ₗ[F] V) (A : Submodule F V) :
    image e.symm (image e A) = A := by simp [← image_trans]

@[simp] theorem image_image_symm (e : V ≃ₗ[F] V) (A : Submodule F V) :
    image e (image e.symm A) = A := by simp [← image_trans]

@[simp] theorem image_inj : image e A = image e B ↔ A = B := by
  rw [le_antisymm_iff, image_le_image, image_le_image, ← le_antisymm_iff]

@[simp] theorem image_top (e : V ≃ₗ[F] V) : image e ⊤ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := e.surjective x
  exact apply_mem_image.mpr trivial

@[simp] theorem rank_image (e : V ≃ₗ[F] V) (A : Submodule F V) :
    rank (image e A) = rank A := e.finrank_map_eq A

theorem image_span (e : V ≃ₗ[F] V) (A : Submodule F V) (w : List V) :
    image e (span A w) = span (image e A) (w.map e) := by
  refine eq_of_forall_ge_iff fun B => ?_
  obtain ⟨C, rfl⟩ : ∃ C, image e C = B := ⟨_, image_image_symm e B⟩
  rw [image_le_image, span_le, span_le, image_le_image]
  simp only [List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, apply_mem_image]

theorem eqOn_span (h : ∀ x ∈ A, e x = e' x) (hw : ∀ x ∈ w, e x = e' x) :
    ∀ x ∈ span A w, e x = e' x := by
  have hle : span A w ≤ e.toLinearMap.eqLocus e'.toLinearMap := span_le.mpr ⟨h, hw⟩
  exact hle

theorem image_congr (h : ∀ x ∈ A, e x = e' x) : image e A = image e' A := by
  refine eq_of_forall_ge_iff fun B => ?_
  rw [image_le, image_le]
  exact forall₂_congr fun x hx => by rw [h x hx]

theorem Fix.mono (h : Fix e B) (hle : A ≤ B) : Fix e A :=
  fun x hx => h x (hle hx)

theorem Fix.refl (A : Submodule F V) : Fix (LinearEquiv.refl F V) A :=
  fun _ _ => rfl

theorem Fix.trans (h : Fix e A) (h' : Fix e' A) : Fix (e.trans e') A :=
  fun x hx => by rw [LinearEquiv.trans_apply, h x hx, h' x hx]

theorem Fix.symm (h : Fix e A) : Fix e.symm A :=
  fun x hx => e.injective ((e.apply_symm_apply x).trans (h x hx).symm)

theorem Fix.image (h : Fix e A) : image e A = A :=
  (image_congr (e' := .refl F V) h).trans (image_refl A)

theorem Fix.sup (h : Fix e A) (h' : Fix e B) : Fix e (A ⊔ B) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, h a ha, h' b hb]

theorem fix_span : Fix e (span A w) ↔ Fix e A ∧ w.map e = w := by
  have hw : w.map e = w ↔ ∀ x ∈ w, e x = x :=
    (show w.map e = w ↔ w.map e = w.map id from by rw [List.map_id]).trans
      List.map_inj_left
  rw [hw]
  constructor
  · exact fun h => ⟨h.mono (le_span ..), fun x hx => h x (mem_span A hx)⟩
  · exact fun ⟨h, h'⟩ => eqOn_span (e' := .refl F V) h h'

/-! ## Valid words -/

@[simp] theorem valid_nil (A B : Submodule F V) : Valid A B [] := by simp [Valid]

theorem valid_cons : Valid A B (x :: w) ↔ (x ∈ B ∧ x ∉ A) ∧ Valid A B w :=
  List.forall_mem_cons

theorem Valid.cons (h : Valid A B w) (hx : x ∈ B) (hx' : x ∉ A) :
    Valid A B (x :: w) := valid_cons.mpr ⟨⟨hx, hx'⟩, h⟩

theorem valid_append : Valid A B (w ++ u) ↔ Valid A B w ∧ Valid A B u :=
  List.forall_mem_append

theorem Valid.append (h : Valid A B w) (h' : Valid A B u) : Valid A B (w ++ u) :=
  valid_append.mpr ⟨h, h'⟩

theorem Valid.subset (h : Valid A B w) (hu : u ⊆ w) : Valid A B u :=
  fun x hx => h x (hu hx)

theorem Valid.mono_left (h : Valid B C w) (hle : A ≤ B) : Valid A C w :=
  fun x hx => ⟨(h x hx).1, fun hx' => (h x hx).2 (hle hx')⟩

theorem Valid.mono_right (h : Valid A B w) (hle : B ≤ C) : Valid A C w :=
  fun x hx => ⟨hle (h x hx).1, (h x hx).2⟩

theorem Valid.span_le (h : Valid A B w) (hle : A ≤ B) : span A w ≤ B :=
  RankSlope.span_le.mpr ⟨hle, fun x hx => (h x hx).1⟩

theorem Valid.span (h : Valid A B w) : Valid A (span A w) w :=
  fun x hx => ⟨mem_span A hx, (h x hx).2⟩

@[simp] theorem valid_image : Valid (image e A) (image e B) (w.map e) ↔ Valid A B w := by
  simp only [Valid, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, apply_mem_image]

theorem Valid.map (h : Valid A B w) (e : V ≃ₗ[F] V) :
    Valid (image e A) (image e B) (w.map e) := valid_image.mpr h

/-! ## Rank and bases -/

theorem rank_top : rank (⊤ : Submodule F V) = Module.finrank F V :=
  finrank_top ..

theorem rank_bot : rank (⊥ : Submodule F V) = 0 :=
  finrank_bot ..

theorem basis_nil (A : Submodule F V) : Basis A A [] := ⟨span_nil A, rfl⟩

theorem Basis.le (h : Basis A B w) : A ≤ B :=
  h.1 ▸ le_span A w

theorem Basis.mem (h : Basis A B w) (hx : x ∈ w) : x ∈ B :=
  h.1 ▸ mem_span A hx

theorem Basis.length (h : Basis A B w) : w.length = rank B - rank A := by
  rw [← h.2, Nat.add_sub_cancel_left]

theorem Basis.perm (h : Basis A B w) (p : w.Perm u) : Basis A B u := by
  rw [Basis, ← span_perm A p, ← p.length_eq]
  exact h

theorem Basis.append (h : Basis A B w) (h' : Basis B C u) : Basis A C (w ++ u) :=
  ⟨by rw [span_append, h.1, h'.1], by rw [List.length_append, ← add_assoc, h.2, h'.2]⟩

@[simp] theorem basis_image : Basis (image e A) (image e B) (w.map e) ↔ Basis A B w := by
  rw [Basis, ← image_span, image_inj, rank_image, rank_image, List.length_map]
  rfl

theorem Basis.map (h : Basis A B w) (e : V ≃ₗ[F] V) :
    Basis (image e A) (image e B) (w.map e) := basis_image.mpr h

variable [FiniteDimensional F V]

theorem rank_lt (h : A < B) : rank A < rank B :=
  Submodule.finrank_strictMono h

theorem rank_mono (h : A ≤ B) : rank A ≤ rank B :=
  Submodule.finrank_strictMono.monotone h

theorem eq_of_rank_le (h : A ≤ B) (hle : rank B ≤ rank A) : A = B :=
  Submodule.eq_of_le_of_finrank_le h hle

theorem rank_sup_inf (A B : Submodule F V) :
    rank (A ⊔ B) + rank (A ⊓ B) = rank A + rank B :=
  A.finrank_sup_add_finrank_inf_eq B

theorem rank_span_singleton (hx : x ∉ A) : rank (span A [x]) = rank A + 1 := by
  rw [span_singleton]
  exact Submodule.finrank_sup_span_singleton hx

theorem rank_span_le (A : Submodule F V) (w : List V) :
    rank (span A w) ≤ rank A + w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [span_cons', List.length_cons, ← add_assoc]
    by_cases hx : x ∈ span A w
    · rw [span_singleton_of_mem hx]
      exact ih.trans (Nat.le_succ _)
    · rw [rank_span_singleton hx]
      exact Nat.succ_le_succ ih

theorem basis_append : Basis A B (w ++ u) ↔
    Basis A (span A w) w ∧ Basis (span A w) B u := by
  refine ⟨?_, fun ⟨h, h'⟩ => h.append h'⟩
  rintro ⟨he, hr⟩
  rw [span_append] at he
  rw [List.length_append] at hr
  have h₁ := rank_span_le A w
  have h₂ := rank_span_le (span A w) u
  rw [he] at h₂
  exact ⟨⟨rfl, by omega⟩, ⟨he, by omega⟩⟩

theorem Basis.front (h : Basis A B (w ++ u)) : Basis A (span A w) w :=
  (basis_append.mp h).1

theorem Basis.back (h : Basis A B (w ++ u)) : Basis (span A w) B u :=
  (basis_append.mp h).2

theorem basis_singleton : Basis A (span A [x]) [x] ↔ x ∉ A := by
  constructor
  · intro h hx
    have hr : rank A + 1 = rank A := h.2.trans (congrArg rank (span_singleton_of_mem hx))
    exact Nat.succ_ne_self _ hr
  · exact fun hx => ⟨rfl, (rank_span_singleton hx).symm⟩

theorem basis_cons : Basis A B (x :: w) ↔ x ∉ A ∧ Basis (span A [x]) B w :=
  (basis_append (w := [x])).trans (and_congr_left' basis_singleton)

theorem Basis.head (h : Basis A B (x :: w)) : x ∉ A :=
  (basis_cons.mp h).1

theorem Basis.tail (h : Basis A B (x :: w)) : Basis (span A [x]) B w :=
  (basis_cons.mp h).2

theorem Basis.valid (h : Basis A B w) : Valid A B w := by
  induction w generalizing A with
  | nil => exact valid_nil A B
  | cons x w ih =>
    exact ((ih h.tail).mono_left (le_span A [x])).cons (h.mem List.mem_cons_self) h.head

theorem Basis.notMem_span (h : Basis A B (x :: w)) : x ∉ span A w := by
  have h' : Basis A B (w ++ [x]) := h.perm (List.perm_append_comm (l₁ := [x]))
  exact h'.back.head

theorem exists_basis (h : A ≤ B) : ∃ w, Basis A B w := by
  induction hn : rank B - rank A generalizing A with
  | zero =>
    obtain rfl := eq_of_rank_le h (by omega)
    exact ⟨[], basis_nil A⟩
  | succ n ih =>
    have hlt : A < B := lt_of_le_of_ne h (by rintro rfl; omega)
    obtain ⟨x, hx, hx'⟩ := exists_notMem hlt
    have he : rank B - rank (span A [x]) = n := by
      rw [rank_span_singleton hx', ← Nat.sub_sub, hn, Nat.succ_sub_one]
    obtain ⟨w, hw⟩ := ih (span_singleton_le.mpr ⟨h, hx⟩) he
    exact ⟨_, basis_cons.mpr ⟨hx', hw⟩⟩

theorem Basis.shift (h : Basis A B w) (hint : B ⊓ C = A) :
    Basis C (B ⊔ C) w := by
  have hac : A ≤ C := hint ▸ inf_le_right
  constructor
  · rw [sup_comm, ← h.1, ← span_sup, sup_eq_left.mpr hac]
  · have h₁ := rank_sup_inf B C
    rw [hint, ← h.2] at h₁
    omega

/-! ## Interval automorphism lemmas -/

omit [FiniteDimensional F V] in
private theorem dual₁ (hx : x ∉ A) :
    ∃ f : V →ₗ[F] F, (∀ a ∈ A, f a = 0) ∧ f x ≠ 0 := by
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, fun a ha => ?_, hf⟩
  have h : f a ∈ A.map f := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
  rwa [hf', Submodule.mem_bot] at h

omit [FiniteDimensional F V] in
private theorem dual₂ (hx : x ∉ A) (hy : y ∉ A) :
    ∃ f : V →ₗ[F] F, (∀ a ∈ A, f a = 0) ∧ f x = 1 ∧ f y ≠ 0 := by
  suffices ∃ f : V →ₗ[F] F, (∀ a ∈ A, f a = 0) ∧ f x ≠ 0 ∧ f y ≠ 0 by
    obtain ⟨f, h, h₁, h₂⟩ := this
    exact ⟨(f x)⁻¹ • f, fun a ha => by simp [h a ha], inv_mul_cancel₀ h₁,
      mul_ne_zero (inv_ne_zero h₁) h₂⟩
  obtain ⟨f, hf, hx⟩ := dual₁ hx
  obtain ⟨g, hg, hy⟩ := dual₁ hy
  by_cases hf' : f y = 0
  · by_cases hg' : g x = 0
    · exact ⟨f + g, fun a ha => by simp [hf a ha, hg a ha],
        by simpa [hg'] using hx, by simpa [hf'] using hy⟩
    exact ⟨g, hg, hg', hy⟩
  exact ⟨f, hf, hx, hf'⟩

theorem image_eq (h : ∀ x ∈ B, e x ∈ B) : image e B = B :=
  eq_of_rank_le (image_le.mpr h) (rank_image e B).ge

theorem transitive (hx : x ∈ B) (hy : y ∈ B) (hx' : x ∉ A) (hy' : y ∉ A) :
    ∃ e : V ≃ₗ[F] V, Fix e A ∧ image e B = B ∧ e x = y := by
  obtain ⟨f, hf, hx₁, hy₁⟩ := dual₂ hx' hy'
  let T : V →ₗ[F] V := LinearMap.id + f.smulRight (y - x)
  have ht (z) : T z = z + f z • (y - x) := rfl
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun z hz => ?_
    have h : f (T z) = f z * f y := by
      rw [ht, map_add, map_smul, map_sub, hx₁, smul_eq_mul, mul_sub, mul_one]
      exact add_sub_cancel _ _
    rw [hz, map_zero] at h
    have hz' := (mul_eq_zero.mp h.symm).resolve_right hy₁
    rwa [ht, hz', zero_smul, add_zero] at hz
  let e := LinearEquiv.ofInjectiveEndo T hi
  have he (z) : e z = z + f z • (y - x) := ht z
  refine ⟨e, fun a ha => ?_, image_eq (fun z hz => ?_), ?_⟩
  · rw [he, hf a ha, zero_smul, add_zero]
  · rw [he]
    exact B.add_mem hz (B.smul_mem _ (B.sub_mem hy hx))
  · rw [he, hx₁, one_smul, add_sub_cancel]

theorem Basis.transitive (hw : Basis A B w) (hu : Basis A B u) :
    ∃ e : V ≃ₗ[F] V, Fix e A ∧ image e B = B ∧ w.map e = u := by
  induction u generalizing A w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (hw.length.trans hu.length.symm)
    exact ⟨_, Fix.refl A, image_refl B, rfl⟩
  | cons y u ih =>
    obtain _ | ⟨x, w⟩ := w
    · cases hu.length.trans hw.length.symm
    obtain ⟨e, he, he', he''⟩ := RankSlope.transitive
      (hw.mem List.mem_cons_self) (hu.mem List.mem_cons_self) hw.head hu.head
    have hw' := hw.map e
    rw [he.image, he', List.map_cons, he''] at hw'
    obtain ⟨e', hf, hf', hf''⟩ := ih hw'.tail hu.tail
    refine ⟨e.trans e', he.trans (hf.mono (le_span ..)), by rw [image_trans, he', hf'], ?_⟩
    rw [List.map_cons, LinearEquiv.trans_apply, he'', hf y (mem_span_singleton A y)]
    rw [List.map_map] at hf''
    exact congrArg (y :: ·) hf''

theorem patch (h : Fix e A) (h' : image e B = B) (hint : B ⊓ C = A) :
    ∃ e' : V ≃ₗ[F] V, (∀ x ∈ B, e' x = e x) ∧ Fix e' C := by
  have hab : A ≤ B := hint ▸ inf_le_left
  have hac : A ≤ C := hint ▸ inf_le_right
  obtain ⟨w, hw⟩ := exists_basis hab
  have hw' := hw.map e
  rw [h.image, h'] at hw'
  obtain ⟨e', hf, -, hm⟩ := (hw.shift hint).transitive (hw'.shift hint)
  refine ⟨e', ?_, hf⟩
  rw [← hw.1]
  refine eqOn_span ?_ (List.map_inj_left.mp hm)
  exact fun x hx => (hf x (hac hx)).trans (h x hx).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
