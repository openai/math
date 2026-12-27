module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open CategoryTheory Filter BSD.P3.Vol BSD.Bound Ban
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {A B C D' : Ban 𝕜 P}

/-! ## Composition and orthogonal sums -/

private lemma D_comp_of {f g : A ⟶ A} (hf : Pivot f) (hg : Pivot g)
    (h : IsIso (f ≫ g) → (IsIso f ∧ IsIso g)) :
    D (f ≫ g) = D f + D g := by
  by_cases hi : IsIso (f ≫ g)
  · obtain ⟨_,_⟩ := h hi
    exact D_comp hf hg
  have hb : D (f ≫ g) = ⊥ := not_ne_iff.mp (mt (D_ne_bot_iff _).mp hi)
  rw [hb]
  by_cases h₁ : D f = ⊥
  · rw [h₁,EReal.bot_add]
  by_cases h₂ : D g = ⊥
  · rw [h₂,EReal.add_bot]
  have := (D_ne_bot_iff _).mp h₁
  have := (D_ne_bot_iff _).mp h₂
  exact (hi inferInstance).elim

lemma D_comp_left {f g : A ⟶ A} [IsIso f] (hf : Pivot f) (hg : Pivot g) :
    D (f ≫ g) = D f + D g :=
  D_comp_of hf hg (fun _ => ⟨inferInstance, IsIso.of_isIso_comp_left f _⟩)

lemma D_comp_right {f g : A ⟶ A} [IsIso g] (hf : Pivot f) (hg : Pivot g) :
    D (f ≫ g) = D f + D g :=
  D_comp_of hf hg (fun _ => ⟨IsIso.of_isIso_comp_right _ g, inferInstance⟩)

lemma D_comp_commute {f g : A ⟶ A} (hf : Pivot f) (hg : Pivot g)
    (h : f ≫ g = g ≫ f) :
    D (f ≫ g) = D f + D g := by
  apply D_comp_of hf hg
  intro hfg
  have hgf : IsIso (g ≫ f) := h ▸ hfg
  have hi : IsIso f := by
    let j := g ≫ inv (f ≫ g)
    have ej : f ≫ j = 𝟙 A := by unfold j; rw [← Category.assoc, IsIso.hom_inv_id]
    refine ⟨j,ej,?_⟩
    rw [← cancel_epi (g ≫ f), Category.assoc, ← Category.assoc f j, ej,
      Category.id_comp, Category.comp_id]
  exact ⟨hi,IsIso.of_isIso_comp_left f _⟩

omit [P.Saturated] in
private lemma factor {a b : A ⟶ A} (h : a ≫ b = 0) :
    𝟙 _ + (a+b) = (𝟙 _ + a) ≫ (𝟙 _ + b) := by
  simp [Preadditive.add_comp, Preadditive.comp_add,h]
  abel

lemma D_id_add_two {a b : A ⟶ A} (ha : Nuclear a) (hb : Nuclear b)
    (hab : a ≫ b = 0) (hba : b ≫ a = 0) :
    D (𝟙 _ + (a+b)) = D (𝟙 _ + a) + D (𝟙 _ + b) := by
  rw [factor hab]
  apply D_comp_commute ((pivot_id_add _).mpr ha) ((pivot_id_add _).mpr hb)
  rw [← factor hab, ← factor hba, add_comm a b]

lemma D_id_add_sum {I : Type*} (s : Finset I) (a : I → (A ⟶ A))
    (h : ∀ i, Nuclear (a i))
    (hort : ∀ i j, i ≠ j → a i ≫ a j = 0) :
    D (𝟙 _ + ∑ i ∈ s, a i) = ∑ i ∈ s, D (𝟙 _ + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi, ← ih]
    have hn (j) (hj : j ∈ s) : i ≠ j := by rintro rfl; contradiction
    refine D_id_add_two (h i) (.sum (fun j _ => h j)) ?_ ?_
    · rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => hort i j (hn j hj)
    · rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j hj => hort j i (hn j hj).symm

private lemma D_id_add_sum_triangular {I : Type*} [LinearOrder I] (s : Finset I)
    (a : I → (A ⟶ A)) (h : ∀ i, Nuclear (a i))
    (hi : ∀ i, D (𝟙 _ + a i) ≠ ⊥)
    (hort : ∀ i j, j < i → a i ≫ a j = 0) :
    D (𝟙 _ + ∑ i ∈ s, a i) = ∑ i ∈ s, D (𝟙 _ + a i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hs ih =>
    have hn : i ∉ s := fun H => lt_irrefl _ (hs _ H)
    have hz : a i ≫ ∑ j ∈ s, a j = 0 := by
      rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => hort i j (hs j hj)
    rw [Finset.sum_insert hn, Finset.sum_insert hn, factor hz, ← ih]
    have := (D_ne_bot_iff _).mp (hi i)
    exact D_comp_left ((pivot_id_add _).mpr (h i))
      ((pivot_id_add _).mpr (.sum (fun j _ => h j)))

/-! ## Corner formula -/

section
variable {p : A ⟶ B} {q : B ⟶ A} (e : q ≫ p = 𝟙 _)
include e

private lemma corner_cost (hp : ocost p 0 = 0) (hq : ocost q 0 = 0)
    (a : B ⟶ B) (t : ℝ) : ocost (p ≫ a ≫ q) t = ocost a t := by
  apply le_antisymm
  · simpa [hp,hq] using
      (ocost_comp p (a ≫ q) 0 (t+0)).trans (add_le_add le_rfl (ocost_comp a q t 0))
  · simpa [hp,hq,e,Category.assoc, reassoc_of% e] using
      (ocost_comp q ((p ≫ a ≫ q) ≫ p) 0 (t+0)).trans
        (add_le_add le_rfl (ocost_comp _ p t 0))

omit [P.Saturated] in
private lemma corner_reflect (f : B ⟶ B) (F : A ⟶ A) [IsIso F]
    (hf : q ≫ F = f ≫ q) (hf' : F ≫ p = p ≫ f) :
    IsIso f := by
  refine ⟨q ≫ inv F ≫ p, ?_, ?_⟩
  · rw [← Category.assoc, ← hf, Category.assoc, IsIso.hom_inv_id_assoc,e]
  · rw [Category.assoc, Category.assoc, ← hf', IsIso.inv_hom_id_assoc,e]

omit [P.Saturated] in
private lemma corner_cancel {f g : B ⟶ B} (h : f ≫ g = 𝟙 _) :
    (𝟙 _ + p ≫ (f - 𝟙 _) ≫ q) ≫ (𝟙 _ + p ≫ (g - 𝟙 _) ≫ q) = 𝟙 _ := by
  simp [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp, Preadditive.comp_add,
    reassoc_of% e, reassoc_of% h]
  abel

/-- Extending by identity across a contractive splitting. -/
lemma D_extend (hp : ocost p 0 = 0) (hq : ocost q 0 = 0) (f : B ⟶ B) :
    D (𝟙 _ + p ≫ (f - 𝟙 _) ≫ q) = D f := by
  let F := 𝟙 _ + p ≫ (f - 𝟙 _) ≫ q
  change D F = D f
  by_cases hf : IsIso f
  · have : IsIso F := ⟨_, corner_cancel e (IsIso.hom_inv_id f),
      corner_cancel e (IsIso.inv_hom_id f)⟩
    have hI : inv F = _ := IsIso.inv_eq_of_hom_inv_id (corner_cancel e (IsIso.hom_inv_id f))
    have hr : refAvg F = refAvg f := by
      funext R
      rw [refAvg, hI, refAvg]
      simp only [F, add_sub_cancel_left, costAvg, corner_cost e hp hq]
    rw [← coe_toReal_D F, ← coe_toReal_D f, D_toReal,D_toReal,hr]
  · have hF : ¬ IsIso F := by
      intro h
      apply hf
      refine corner_reflect e f F ?_ ?_
      · simp [F, Preadditive.comp_add, reassoc_of% e, Preadditive.sub_comp]
      · simp [F, Preadditive.add_comp, e, Preadditive.comp_sub]
    simp [D,hF,hf]

lemma D_column (hp : ocost p 0 = 0) (hq : ocost q 0 = 0)
    {k : B ⟶ A} (hk : Nuclear k) :
    D (𝟙 _ + p ≫ k) = D (𝟙 _ + k ≫ p) := by
  -- Factor out the off-diagonal shear.
  let a := p ≫ k ≫ p ≫ q
  let b := p ≫ k - a
  have ha : Nuclear a := (hk.comp _).precomp _
  have hb : Nuclear b := (hk.precomp _).sub ha
  have hz : b ≫ p = 0 := by simp [b, a, e]
  have hba : b ≫ a = 0 := by simp [a, reassoc_of% hz]
  have hsq : b ≫ b = 0 := by
    change b ≫ (p ≫ k - a) = 0
    simp [reassoc_of% hz, hba]
  have hd := D_id_add_of_sq_zero _ hsq
  have hi := (D_ne_bot_iff (𝟙 _ + b)).mp (by rw [hd]; simp)
  rw [show p ≫ k = b+a from (sub_add_cancel _ _).symm, factor hba,
      D_comp_left ((pivot_id_add _).mpr hb) ((pivot_id_add _).mpr ha), hd, zero_add]
  rw [← D_extend e hp hq (𝟙 _ + k ≫ p), add_sub_cancel_left, Category.assoc k]

end

/-! ## Binary products -/

omit [P.Saturated] in
private lemma pair_diff (f : A ⟶ A) (g : B ⟶ B) :
    prodMap f g - 𝟙 _ =
      fst A B ≫ (f - 𝟙 _) ≫ inl A B + snd A B ≫ (g - 𝟙 _) ≫ inr A B := by
  apply prod_ext <;> simp

lemma Pivot.prodMap {f : A ⟶ A} {g : B ⟶ B} (hf : Pivot f) (hg : Pivot g) :
    Pivot (prodMap f g) := by
  rw [Pivot, pair_diff]
  exact ((hf.nuclear.comp _).precomp _).add ((hg.nuclear.comp _).precomp _)

lemma D_prodMap {f : A ⟶ A} {g : B ⟶ B} (hf : Pivot f) (hg : Pivot g) :
    D (prodMap f g) = D f + D g := by
  rw [← add_sub_cancel (𝟙 _) (prodMap f g), pair_diff]
  rw [D_id_add_two ((hf.nuclear.comp (inl A B)).precomp (fst A B))
        ((hg.nuclear.comp (inr A B)).precomp (snd A B)) (by simp) (by simp),
      D_extend (inl_fst A B) (by simp) (by simp),
      D_extend (inr_snd A B) (by simp) (by simp)]

/-! ## Finite products -/

variable {I : Type} {X : I → Ban 𝕜 P}

lemma nuclear_pi_iff [Finite I] (F : A ⟶ pi X) :
    Nuclear F ↔ ∀ i, Nuclear (F ≫ π X i) := by
  refine ⟨fun h _ => h.comp _,fun h => ?_⟩
  let := Fintype.ofFinite I
  rw [← liftPi_eta F,liftPi_eq_sum]
  exact Nuclear.sum fun i _ => (h i).comp _

lemma nuclear_pi_iff' [Finite I] (F : pi X ⟶ A) :
    Nuclear F ↔ ∀ i, Nuclear (ι X i ≫ F) := by
  refine ⟨fun h _ => h.precomp _,fun h => ?_⟩
  let := Fintype.ofFinite I
  rw [← descPi_eta F,descPi_eq_sum]
  exact Nuclear.sum fun i _ => (h i).precomp _

lemma pivot_pi_of_blocks [Finite I] {F : pi X ⟶ pi X}
    (hd : ∀ i, Pivot (ι X i ≫ F ≫ π X i))
    (ho : ∀ i j, i ≠ j → Nuclear (ι X i ≫ F ≫ π X j)) :
    Pivot F := by
  rw [Pivot,nuclear_pi_iff]
  intro j
  rw [nuclear_pi_iff']
  intro i
  by_cases h : i = j
  · subst j; simpa using (hd i).nuclear
  · simpa [h] using ho i j h

lemma Pivot.block [Finite I] {F : pi X ⟶ pi X} (hF : Pivot F) (i : I) :
    Pivot (ι X i ≫ F ≫ π X i) := by
  simpa [Pivot] using (hF.nuclear.comp (π X i)).precomp (ι X i)

lemma pivot_mapPi [Finite I] {f : ∀ i, X i ⟶ X i} (hf : ∀ i, Pivot (f i)) :
    Pivot (mapPi f) := by
  rw [Pivot, nuclear_pi_iff]
  intro i
  simpa using (hf i).nuclear.precomp (π X i)

lemma D_mapPi [Fintype I] {f : ∀ i, X i ⟶ X i} (hf : ∀ i, Pivot (f i)) :
    D (mapPi f) = ∑ i, D (f i) := by
  have hm : mapPi f = 𝟙 _ + ∑ i, π X i ≫ (f i - 𝟙 _) ≫ ι X i := by
    rw [add_comm, ← sub_eq_iff_eq_add, ← descPi_eta (mapPi f - _), descPi_eq_sum]
    simp
  rw [hm, D_id_add_sum _ _ (fun i => ((hf i).nuclear.comp _).precomp _)
    (fun i j h => by simp [h])]
  exact Finset.sum_congr rfl fun i _ => D_extend (ι_π_self X i) (by simp) (by simp) _

lemma D_sum_real {J : Type*} {Y : J → Ban 𝕜 P} {f : ∀ i, Y i ⟶ Y i} (s : Finset J)
    (hf : ∀ i ∈ s, IsIso (f i)) :
    ∑ i ∈ s, D (f i) = ((∑ i ∈ s, (D (f i)).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have := hf i (by simp)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, coe_toReal_D,
      ih (fun j hj => hf _ (by simp [hj]))]

section

variable [Fintype I] [LinearOrder I] {f : ∀ i, X i ⟶ X i} {F : pi X ⟶ pi X}
    (hF : Pivot F)
    (hd : ∀ i, ι X i ≫ F ≫ π X i = f i)
    (ht : ∀ i j, j < i → ι X i ≫ F ≫ π X j = 0)
    (hf : ∀ i, IsIso (f i))
include hF hd ht hf

/-- Determinant of block triangular maps with regular diagonal. -/
lemma D_triangular : D F = ∑ i, D (f i) := by
  let k (i : I) := ι X i ≫ (F - 𝟙 _)
  have hn (i) : Nuclear (k i) := hF.nuclear.precomp _
  have hc (i) : D (𝟙 _ + π X i ≫ k i) = D (f i) := by
    rw [D_column (ι_π_self X i) (by simp) (by simp) (hn i)]
    simp [k,hd]
  have hz (i j) (h : j < i) : k i ≫ π X j = 0 := by simp [k,ht i j h,h.ne']
  have he : F = 𝟙 _ + ∑ i, π X i ≫ k i := by
    rw [← descPi_eq_sum]
    simp only [k,descPi_eta,add_sub_cancel]
  rw [he]
  rw [D_id_add_sum_triangular _ _ (fun i => (hn i).precomp _)]
  · exact Finset.sum_congr rfl fun i _ => hc i
  · intro i; rw [hc]; exact D_ne_bot _
  · intro i j hij
    rw [Category.assoc, ← Category.assoc (k i), hz _ _ hij]
    simp

lemma isIso_D_triangular :
    IsIso F ∧ (D F).toReal = ∑ i, (D (f i)).toReal := by
  rw [← D_ne_bot_iff,D_triangular hF hd ht hf,D_sum_real _ (fun i _ => hf i)]
  simp

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
