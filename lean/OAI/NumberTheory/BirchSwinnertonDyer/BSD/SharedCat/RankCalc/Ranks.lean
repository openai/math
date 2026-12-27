module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Superadditivity of rank along two-step filtrations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RankCalc

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {W X Y Z X' Y' Z' : C}

/-- Frobenius inequality in finite length categories. -/
lemma rk_frobenius (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    rk (f ≫ g) + rk (g ≫ h) ≤ rk (f ≫ g ≫ h) + rk g := by
  have k := rk_add_rk_le_rk_comp_add_len (f ≫ factorThruImage g) (image.ι g ≫ h)
  rw [← rk_comp_mono (f ≫ _) (image.ι g), ← rk_epi_comp (factorThruImage g) (image.ι g ≫ h)]
    at k
  simpa [← rk_eq_len_image] using k

/-- A comparison of ranks paying only the source cokernel and target kernel. -/
lemma rk_le_square (a : X ⟶ X') (b : Y ⟶ Y') (f : X ⟶ Y) (f' : X' ⟶ Y')
    (h : f ≫ b = a ≫ f') :
    rk a ≤ rk b + len (kernel f') ∧ rk b ≤ rk a + len (cokernel f) := by
  constructor
  · exact (rk_le_rk_comp_add_len_kernel a f').trans
      (by rw [← h]; gcongr; exact rk_comp_le_right _ _)
  · exact (rk_le_rk_comp_add_len_cokernel f b).trans
      (by rw [h]; gcongr; exact rk_comp_le_left _ _)

lemma rk_eq_square (a : X ⟶ X') (b : Y ⟶ Y') (f : X ⟶ Y) (f' : X' ⟶ Y')
    [Epi f] [Mono f'] (h : f ≫ b = a ≫ f') :
    rk a = rk b := by
  rw [← rk_comp_mono a f', ← h, rk_epi_comp]

lemma rk_filtration (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (i : X ⟶ Y) (p : Y ⟶ Z) (i' : X' ⟶ Y') (p' : Y' ⟶ Z')
    [Mono i'] [Epi p] (w : i ≫ p = 0)
    (h : i ≫ b = a ≫ i') (k : p ≫ c = b ≫ p') :
    rk a + rk c ≤ rk b := by
  have u := rk_frobenius i b p'
  rw [← k, ← Category.assoc, w, zero_comp, rk_zero, zero_add, rk_epi_comp p, h,
    rk_comp_mono] at u
  exact u

lemma rk_idempotent_compl (a : X ⟶ X) (ha : a ≫ a = a) :
    rk (𝟙 X - a) = len X - rk a := by
  apply eq_sub_of_add_eq
  apply le_antisymm
  · apply rk_add_rk_le
    simp [Preadditive.sub_comp, ha]
  · simpa using rk_add_le (𝟙 X - a) a

/-- In the filtration inequality there is equality for an idempotent. -/
lemma rk_ses (a : X ⟶ X) (b : Y ⟶ Y) (c : Z ⟶ Z)
    {i : X ⟶ Y} {p : Y ⟶ Z} (s : IsSES i p)
    (h : i ≫ b = a ≫ i) (k : p ≫ c = b ≫ p) (e : b ≫ b = b) :
    rk b = rk a + rk c := by
  have := s.mono
  have := s.epi
  have ea : a ≫ a = a := by
    rw [← cancel_mono i, Category.assoc, ← h, ← Category.assoc, ← h, Category.assoc, e]
  have ec : c ≫ c = c := by
    rw [← cancel_epi p, ← Category.assoc, k, Category.assoc, k, ← Category.assoc, e]
  apply le_antisymm _ (rk_filtration a b c i p i p s.zero h k)
  have t := rk_filtration (𝟙 _ - a) (𝟙 _ - b) (𝟙 _ - c) i p i p s.zero
    (by simp [h]) (by simp [k])
  have l : len Y = len X + len Z := len_shortExact s.shortExact
  rw [rk_idempotent_compl _ ea, rk_idempotent_compl _ ec, rk_idempotent_compl _ e, l] at t
  linarith

attribute [local instance] Abelian.hasFiniteBiproducts

variable {κ : Type*} [Finite κ]

/-- Rank of a row. -/
def row (a : κ → (X ⟶ X')) : ℝ := rk (Pi.lift a)

omit [Length C] in
private lemma Pi.square {a : κ → (X ⟶ X')} {b : κ → (Y ⟶ Y')} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : ∀ i, f ≫ b i = a i ≫ g) :
    f ≫ Pi.lift b = Pi.lift a ≫ Limits.Pi.map (fun _ => g) := by
  ext; rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.map_π, Pi.lift_comp_π_assoc, h]

lemma row_eq_square (a : κ → (X ⟶ X')) (b : κ → (Y ⟶ Y'))
    (f : X ⟶ Y) (f' : X' ⟶ Y') [Epi f] [Mono f'] (h : ∀ i, f ≫ b i = a i ≫ f') :
    row a = row b :=
  rk_eq_square _ _ _ _ (Pi.square h)

lemma row_filtration (a : κ → (X ⟶ X')) (b : κ → (Y ⟶ Y')) (c : κ → (Z ⟶ Z'))
    (i : X ⟶ Y) (p : Y ⟶ Z) (i' : X' ⟶ Y') (p' : Y' ⟶ Z')
    [Mono i'] [Epi p] (w : i ≫ p = 0)
    (h : ∀ j, i ≫ b j = a j ≫ i') (k : ∀ j, p ≫ c j = b j ≫ p') :
    row a + row c ≤ row b :=
  rk_filtration _ _ _ _ _ _ _ w (Pi.square h) (Pi.square k)

lemma len_ker_pi_map {κ : Type*} [Fintype κ] {A B : κ → C} (f : ∀ i, A i ⟶ B i) :
    len (kernel (Limits.Pi.map f)) ≤ ∑ i, len (kernel (f i)) := by
  let p := kernel.ι (Limits.Pi.map f)
  have eq i : (p ≫ Pi.π A i) ≫ f i = 0 := by
    rw [Category.assoc, ← Pi.map_π f, kernel.condition_assoc, zero_comp]
  let q i := kernel.lift _ _ (eq i)
  have m : Mono (biproduct.lift q) := by
    constructor
    intro W a b h
    rw [← cancel_mono p]
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Category.assoc, ← kernel.lift_ι _ _ (eq i),
      show kernel.lift _ _ (eq i) = biproduct.lift q ≫ biproduct.π _ i
        from (biproduct.lift_π q i).symm,
      Category.assoc, ← Category.assoc, h, Category.assoc]
  rw [← len_biproduct]
  exact len_le_of_mono (biproduct.lift q)


lemma row_le_square (a : κ → (X ⟶ X')) (b : κ → (Y ⟶ Y'))
    (f : X ⟶ Y) (f' : X' ⟶ Y') (h : ∀ i, f ≫ b i = a i ≫ f') :
    row a ≤ row b + Nat.card κ * len (kernel f') ∧ row b ≤ row a + len (cokernel f) := by
  obtain ⟨u,v⟩ := rk_le_square _ _ _ _ (Pi.square h)
  refine ⟨u.trans ?_,v⟩
  let := Fintype.ofFinite κ
  exact add_le_add le_rfl ((len_ker_pi_map _).trans (by simp [Nat.card_eq_fintype_card]))

lemma row_single [Subsingleton κ] (a : κ → (X ⟶ Y)) (i : κ) :
    row a = rk (a i) := by
  have m : Mono (Pi.π (fun _ : κ => Y) i) := by
    constructor; intro _ _ _ h; ext j; rwa [Subsingleton.elim j i]
  rw [row, ← rk_comp_mono (Pi.lift a) (Pi.π _ i), Pi.lift_comp_π]

lemma row_nonneg (a : κ → (X ⟶ Y)) : 0 ≤ row a := rk_nonneg _


lemma row_eq_of_approx (a : κ → (X ⟶ X)) (b : κ → (Y ⟶ Y))
    (l : len X = len Y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ f : X ⟶ Y, (∀ i, f ≫ b i = a i ≫ f) ∧
      len (cokernel f) ≤ ε) :
    row a = row b := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε p
    obtain ⟨f,k,u⟩ := h (ε / (Nat.card κ + 1)) (by positivity)
    apply (row_le_square _ _ _ _ k).1.trans
    apply add_le_add le_rfl
    have lk : len (kernel f) = len (cokernel f) := by
      rw [len_kernel, len_cokernel, l]
    rw [lk]
    have := (le_div_iff₀ (by positivity)).mp u
    linarith [len_nonneg (cokernel f)]
  · apply le_of_forall_pos_le_add
    intro ε p
    obtain ⟨f,k,u⟩ := h ε p
    exact (row_le_square _ _ _ _ k).2.trans (add_le_add le_rfl u)


lemma rk_le_of_kernel (f : X ⟶ Y) (g : X ⟶ Z)
    (h : ∀ (T : C) (x : T ⟶ X), x ≫ f = 0 → x ≫ g = 0) :
    rk g ≤ rk f := by
  let i := kernel.lift _ _ (h _ _ (kernel.condition f))
  have : Mono i := mono_of_mono_fac (kernel.lift_ι ..)
  simpa only [len_kernel, sub_le_sub_iff_left] using len_le_of_mono i

/-! ### Image coverage to within an error -/

/-- The first map covers the second to rank error ε (the subobject quotient
of the second image by its intersection with the first has length ≤ ε). -/
def Covers (f : X ⟶ Z) (g : Y ⟶ Z) (ε : ℝ) : Prop :=
  ∀ ⦃T : C⦄ (t : Z ⟶ T), rk (g ≫ t) ≤ rk (f ≫ t) + ε

namespace Covers

variable {f : X ⟶ Z} {g : Y ⟶ Z} {ε : ℝ}

lemma approx (h : ∀ ε : ℝ, 0 < ε → Covers f g ε) : Covers f g 0 := by
  intro T t
  rw [add_zero]
  exact le_of_forall_pos_le_add fun ε p => h ε p t

lemma trivial (h : rk g ≤ ε) : Covers f g ε :=
  fun _ _ => le_trans ((rk_comp_le_left ..).trans h) (le_add_of_nonneg_left (rk_nonneg _))

lemma by_gap (a : X ⟶ Y) (eq : a ≫ g = f) (le : rk g ≤ rk f + ε) :
    Covers f g ε := by
  intro T t
  have h := rk_frobenius a g t
  rw [← Category.assoc,eq] at h
  linarith

lemma by_ses {p : Z ⟶ W} (s : IsSES g p)
    (h : f ≫ p = 0) (le : len Y ≤ rk f + ε) : Covers f g ε := by
  have := s.mono
  exact by_gap _ (s.lift_f _ h) (by rwa [rk_of_mono])

variable (h : Covers f g ε)
include h

lemma rank : rk g ≤ rk f + ε := by simpa using h (𝟙 _)

lemma post (p : Z ⟶ Z') : Covers (f ≫ p) (g ≫ p) ε := by
  intro _ t
  simpa using h (p ≫ t)

lemma by_more {f' : X' ⟶ Z} (a : X ⟶ X') (eq : a ≫ f' = f) :
    Covers f' g ε := by
  intro _ t
  apply (h t).trans
  rw [← eq, Category.assoc]
  exact add_le_add (rk_comp_le_right _ _) le_rfl

lemma by_less (b : Y' ⟶ Y) :
    Covers f (b ≫ g) ε := by
  intro _ t
  rw [Category.assoc]
  exact (rk_comp_le_right ..).trans (h t)

lemma of_epi {g' : Y' ⟶ Z} (b : Y ⟶ Y') [Epi b] (eq : b ≫ g' = g) :
    Covers f g' ε := by
  intro _ t
  rw [← rk_epi_comp b, ← Category.assoc, eq]
  exact h t

lemma push {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [Epi b]
    (hf : a ≫ f' = f ≫ c) (hg : b ≫ g' = g ≫ c) :
    Covers f' g' ε :=
  ((h.post c).by_more a hf).of_epi b hg

lemma pull {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (a : X' ⟶ X) (b : Y' ⟶ Y) (c : Z' ⟶ Z) [IsIso a] [IsIso b] [IsIso c]
    (hf : a ≫ f = f' ≫ c) (hg : b ≫ g = g' ≫ c) :
    Covers f' g' ε :=
  h.push (inv a) (inv b) (inv c)
    (by rw [IsIso.inv_comp_eq, ← Category.assoc, hf]; simp)
    (by rw [IsIso.inv_comp_eq, ← Category.assoc, hg]; simp)

end Covers

omit [Length C] in
/-- An operator killing the terminal and landing in the tail factors from
the shortened source to the tail. -/
lemma tail_factor {i : W ⟶ Y} {p : Y ⟶ X} {j : X' ⟶ Y} {q : Y ⟶ Z}
    (s : IsSES i p) (t : IsSES j q) (f : Y ⟶ Y) (ki : i ≫ f = 0) (kq : f ≫ q = 0) :
    ∃ m, p ≫ m ≫ j = f := by
  have := s.epi
  have k : s.desc _ ki ≫ q = 0 := by
    rw [← cancel_epi p, comp_zero, s.g_desc_assoc, kq]
  exact ⟨t.lift _ k,by rw [t.lift_f, s.g_desc]⟩


lemma row_eq_of_bridge (a : κ → (X ⟶ X)) (b : κ → (X' ⟶ X')) (c : κ → (Y ⟶ Y))
    (le : len X = len X')
    {i : W ⟶ Y} {p : Y ⟶ X} {j : X' ⟶ Y} {q : Y ⟶ Z}
    (s : IsSES i p) (t : IsSES j q)
    (ha : ∀ k, p ≫ a k = c k ≫ p) (hb : ∀ k, j ≫ c k = b k ≫ j)
    (h : ∀ ε : ℝ, 0 < ε → ∃ f : Y ⟶ Y,
        (∀ k, f ≫ c k = c k ≫ f) ∧ i ≫ f = 0 ∧ f ≫ q = 0 ∧ Covers f j ε) :
    row a = row b := by
  have := s.epi
  have := t.mono
  apply row_eq_of_approx a b le
  intro ε pos
  obtain ⟨f,d,ki,kq,r⟩ := h ε pos
  obtain ⟨m,rfl⟩ := tail_factor s t f ki kq
  refine ⟨m,fun k => ?_,?_⟩
  · rw [← cancel_mono j, ← cancel_epi p,
      Category.assoc, ← hb, ← Category.assoc m, ← Category.assoc, d,
      Category.assoc (a k), ← Category.assoc p (a k), ha, Category.assoc]
  · rw [len_cokernel,sub_le_iff_le_add']
    simpa only [rk_epi_comp,rk_comp_mono,rk_of_mono j] using r.rank

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RankCalc
