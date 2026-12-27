module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Flip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IsClass

/-!
# Exterior products in cohomology

Given p : X ⊠ Y → Z, a cup pairing on cohomology
is one that computes products of cycle classes (tested on
projective sources). Existence and uniqueness if the two input
cohomology objects are projective. Compatibility with connectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] {F : BiAdd A B C}
  {X : CochainComplex A ℤ} {Y : CochainComplex B ℤ}
  {Z : CochainComplex C ℤ}
  [CochainLower X] [CochainLower Y]

/-- The pairing computes products of classes. -/
structure Cup (p : F.box X Y ⟶ Z) (i j n : ℤ) (h : i+j=n)
    (μ : F.obj (X.homology i) (Y.homology j) ⟶ Z.homology n) : Prop where
  rep {P Q} [Projective P] [Projective Q]
    {x : P ⟶ X.X i} {y : Q ⟶ Y.X j}
    {a : P ⟶ X.homology i} {b : Q ⟶ Y.homology j}
    (hx : IsClass x a) (hy : IsClass y b) :
    IsClass (F.map x y ≫ F.boxι X Y i j n h ≫ p.f n)
      (F.map a b ≫ μ)

namespace Cup

section

variable {P : A} {Q : B} {i j n : ℤ}
  (p : F.box X Y ⟶ Z) (h : i+j=n)


lemma d (x : P ⟶ X.X i) (y : Q ⟶ Y.X j)
    {i' j' n'} (hi : i+1=i') (hj : j+1=j') (hn : n+1=n') :
    (F.map x y ≫ F.boxι X Y i j n h ≫ p.f n) ≫ Z.d n n' =
      (F.map (x ≫ X.d i i') y ≫ F.boxι X Y i' j n' (by omega) ≫ p.f n') +
      (i.negOnePow : ℤ) •
        (F.map x (y ≫ Y.d j j') ≫ F.boxι X Y i j' n' (by omega) ≫ p.f n') := by
  simp [boxι_d'_assoc _ _ _ _ _ _ h hi hj hn, add_comp,
    comp_add, comp_map_assoc]

variable [Projective P] [Projective Q]
  {x x' : P ⟶ X.X i} {y y' : Q ⟶ Y.X j}
  {a : P ⟶ X.homology i} {b : Q ⟶ Y.homology j}

omit [Projective Q] in
private lemma add₁ (hx : IsClass x a) (hx' : IsClass x' a) (hy : IsClass y b)
    {c} (hc : IsClass (F.map x y ≫ F.boxι X Y i j n h ≫ p.f n) c) :
    IsClass (F.map x' y ≫ F.boxι X Y i j n h ≫ p.f n) c := by
  have h₀ : IsClass (x' - x) 0 := sub_self a ▸ hx'.sub hx
  obtain ⟨w,hw⟩ := h₀.exists_boundary (i-1) (by omega)

  have hz := IsClass.boundary (n-1)
    (F.map w y ≫ F.boxι X Y (i-1) j (n-1) (by omega) ≫ p.f (n-1)) n
  rw [d _ _ _ _ (sub_add_cancel ..) rfl (by omega), hy.d, map_zero₂,
    zero_comp, smul_zero, add_zero] at hz
  have t := hz.add hc
  rwa [zero_add, ← add_comp, ← map_add₁, hw, sub_add_cancel] at t

omit [Projective P] in
private lemma add₂ (hx : IsClass x a) (hy : IsClass y b) (hy' : IsClass y' b)
    {c} (hc : IsClass (F.map x y ≫ F.boxι X Y i j n h ≫ p.f n) c) :
    IsClass (F.map x y' ≫ F.boxι X Y i j n h ≫ p.f n) c := by
  have h₀ : IsClass (y' - y) 0 := sub_self b ▸ hy'.sub hy
  obtain ⟨w,hw⟩ := h₀.exists_boundary (j-1) (by omega)
  have hz := (IsClass.boundary (n-1)
    (F.map x w ≫ F.boxι X Y i (j-1) (n-1) (by omega) ≫ p.f (n-1)) n).zsmul i.negOnePow
  rw [d _ _ _ _ rfl (sub_add_cancel ..) (by omega), hx.d, map_zero₁,
    zero_comp, zero_add, smul_zero, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul] at hz
  have t := hz.add hc
  rwa [zero_add, ← add_comp, ← map_add₂, hw, sub_add_cancel] at t

end

variable {i j n : ℤ}
  {p : F.box X Y ⟶ Z} {h : i+j=n}
  {μ ν : F.obj (X.homology i) (Y.homology j) ⟶ Z.homology n}

lemma of_rep {x : X.homology i ⟶ X.X i} {y : Y.homology j ⟶ Y.X j}
    (hx : IsClass x (𝟙 _)) (hy : IsClass y (𝟙 _))
    (hm : IsClass (F.map x y ≫ F.boxι X Y i j n h ≫ p.f n) μ) :
    Cup p i j n h μ where
  rep {P Q _ _ x' y' a b} hx' hy' := by
    have h₁ : IsClass (a ≫ x) a := by simpa using hx.pre a
    have h₂ : IsClass (b ≫ y) b := by simpa using hy.pre b
    apply add₂ p h hx' h₂ hy'
    apply add₁ p h h₁ hx' h₂
    rw [map_comp, assoc]
    exact hm.pre _

section

variable [Projective (X.homology i)] [Projective (Y.homology j)]

lemma rep_id (hm : Cup p i j n h μ)
    {x : X.homology i ⟶ X.X i} {y : Y.homology j ⟶ Y.X j}
    (hx : IsClass x (𝟙 _)) (hy : IsClass y (𝟙 _)) :
    IsClass (F.map x y ≫ F.boxι X Y i j n h ≫ p.f n) μ := by
  simpa using hm.rep hx hy

lemma unique (hm : Cup p i j n h μ) (hn : Cup p i j n h ν) :
    μ = ν := by
  obtain ⟨_, hx⟩ := IsClass.exists_repr (𝟙 (X.homology i))
  obtain ⟨_, hy⟩ := IsClass.exists_repr (𝟙 (Y.homology j))
  exact (hm.rep_id hx hy).unique (hn.rep_id hx hy)

lemma exists_cup (p : F.box X Y ⟶ Z) (h : i+j=n) :
    ∃ μ, Cup p i j n h μ := by
  obtain ⟨_, hx⟩ := IsClass.exists_repr (𝟙 (X.homology i))
  obtain ⟨_, hy⟩ := IsClass.exists_repr (𝟙 (Y.homology j))
  refine ⟨_, of_rep hx hy (IsClass.of_zero ?_)⟩
  rw [d _ _ _ _ rfl rfl rfl]; simp [hx.d, hy.d]

end

variable {X' : CochainComplex A ℤ} {Y' : CochainComplex B ℤ}
  {Z' : CochainComplex C ℤ}
  [CochainLower X'] [CochainLower Y']

lemma post (hm : Cup p i j n h μ) (f : Z ⟶ Z') :
    Cup (p ≫ f) i j n h (μ ≫ homologyMap f n) where
  rep hx hy := by simpa using (hm.rep hx hy).map f

lemma pre (hm : Cup p i j n h μ) (f : X' ⟶ X) (g : Y' ⟶ Y) :
    Cup (F.boxMap f g ≫ p) i j n h
      (F.map (homologyMap f i) (homologyMap g j) ≫ μ) where
  rep hx hy := by simpa [map_comp] using hm.rep (hx.map f) (hy.map g)

lemma naturality [Projective (X.homology i)] [Projective (Y.homology j)]
    {p' : F.box X' Y' ⟶ Z'} {μ'}
    (hm : Cup p i j n h μ) (hm' : Cup p' i j n h μ')
    (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') (w : F.boxMap f g ≫ p' = p ≫ k) :
    F.map (homologyMap f i) (homologyMap g j) ≫ μ' = μ ≫ homologyMap k n :=
  (hm'.pre f g).unique (w ▸ hm.post k)

set_option backward.isDefEq.respectTransparency false in
lemma flip (hm : Cup p i j n h μ) :
    Cup ((F.boxFlip X Y).inv ≫ p) j i n (by omega)
      (((j*i).negOnePow : ℤ) • μ) where
  rep {P Q _ _ y x b a} hy hx := by
    change IsClass
      (F.map x y ≫ F.flip.boxι _ _ _ _ _ _ ≫ ((F.flip.boxFlip Y X).hom ≫ p).f n)
      (F.map a b ≫ (((j*i).negOnePow : ℤ) • μ))
    rw [comp_f, boxι_flip_assoc, zsmul_comp, comp_zsmul, comp_zsmul]
    exact (hm.rep hx hy).zsmul _

variable [Projective (X.homology i)] [Projective (Y.homology j)]
  {Z'' : CochainComplex C ℤ} {f : Z' ⟶ Z''} {g : Z'' ⟶ Z}

omit [Projective (X.homology i)] [Projective (Y.homology j)] in
private lemma cong {P Q} {x : P ⟶ X.X i} {y : Q ⟶ Y.X j}
    {p' : F.box X' Y' ⟶ Z'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} (w : F.boxMap a b ≫ p' = p ≫ c) :
    (F.map x y ≫ F.boxι X Y i j n h ≫ p.f n) ≫ c.f n =
      F.map (x ≫ a.f i) (y ≫ b.f j) ≫ F.boxι X' Y' i j n h ≫ p'.f n := by
  rw [assoc, assoc, ← comp_f, ← w]
  simp [map_comp]

lemma δ₁ {X'' : CochainComplex A ℤ} [CochainLower X'']
    {a : X' ⟶ X''} {b : X'' ⟶ X}
    {p' : F.box X' Y ⟶ Z'} {p'' : F.box X'' Y ⟶ Z''} {μ'}
    (hm : Cup p i j n h μ)
    (hm' : Cup p' (i+1) j (n+1) (by omega) μ')
    (e : IsSES a b) (r : IsSES f g)
    (ha : F.boxMap a (𝟙 Y) ≫ p'' = p' ≫ f)
    (hb : F.boxMap b (𝟙 Y) ≫ p = p'' ≫ g) :
    F.map (e.δ i) (𝟙 _) ≫ μ' = μ ≫ r.δ n := by
  obtain ⟨x, hx⟩ := IsClass.exists_repr (𝟙 (X.homology i))
  obtain ⟨y, hy⟩ := IsClass.exists_repr (𝟙 (Y.homology j))
  have := (e.f i).epi
  obtain ⟨t, ht⟩ := Projective.factors x (b.f i)
  obtain ⟨z, hz, w⟩ := hx.exists_δ e t ht
  rw [id_comp] at hz
  exact (hm'.rep hz hy).unique ((hm.rep_id hx hy).δ r
    (F.map t y ≫ F.boxι X'' Y i j n h ≫ p''.f n)
    (by rw [cong hb, ht, id_f, comp_id]) _
    (by rw [cong ha, w, id_f, comp_id, d _ _ _ _ rfl rfl rfl]; simp [hy.d]))

lemma δ₂ {Y'' : CochainComplex B ℤ} [CochainLower Y'']
    {a : Y' ⟶ Y''} {b : Y'' ⟶ Y}
    {p' : F.box X Y' ⟶ Z'} {p'' : F.box X Y'' ⟶ Z''} {μ'}
    (hm : Cup p i j n h μ)
    (hm' : Cup p' i (j+1) (n+1) (by omega) μ')
    (e : IsSES a b) (r : IsSES f g)
    (ha : F.boxMap (𝟙 X) a ≫ p'' = p' ≫ f)
    (hb : F.boxMap (𝟙 X) b ≫ p = p'' ≫ g) :
    (i.negOnePow : ℤ) • (F.map (𝟙 _) (e.δ j) ≫ μ') = μ ≫ r.δ n := by
  obtain ⟨x, hx⟩ := IsClass.exists_repr (𝟙 (X.homology i))
  obtain ⟨y, hy⟩ := IsClass.exists_repr (𝟙 (Y.homology j))
  have := (e.f j).epi
  obtain ⟨t, ht⟩ := Projective.factors y (b.f j)
  obtain ⟨z, hz, w⟩ := hy.exists_δ e t ht
  rw [id_comp] at hz
  exact ((hm'.rep hx hz).zsmul _).unique ((hm.rep_id hx hy).δ r
    (F.map x t ≫ F.boxι X Y'' i j n h ≫ p''.f n)
    (by rw [cong hb, ht, id_f, comp_id]) _
    (by rw [zsmul_comp, cong ha, w, id_f, comp_id, d _ _ _ _ rfl rfl rfl]; simp [hx.d]))

end Cup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
