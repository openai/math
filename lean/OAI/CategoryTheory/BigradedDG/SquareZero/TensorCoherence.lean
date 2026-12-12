import OAI.CategoryTheory.BigradedDG.SquareZero.HomologyQuotient

/-!
The weight maps on tensor products respect the left and right actions and the tensor projection.
-/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

open FilteredDG
variable {c : GradingBounds}

open Category
variable {X Y Z : FilteredCat c}

lemma pack_epi (X Y : FilteredCat c) (i j k l) : Epi (pack X Y i j k l) :=
  (Chains.epi_iff _).mpr (packSurj X Y i j k l)

attribute [local instance] proj_epi pack_epi

def gradedAction (f : X ⟶ Y) (u : Weight) {i j i' j'}
    (h : f.underlying.obj i = i') (k : f.underlying.obj j = j') :
    gradedHom X i j u ⟶ gradedHom Y i' j' u :=
  (HomTransport.hit f.underlying h k).pass.weight u

def WHomTransport (f : X ⟶ Y) (u : Weight) (i j i' j')
    (a : gradedHom X i j u ⟶ gradedHom Y i' j' u) : Prop :=
  ∃ b, HomTransport f.underlying i j i' j' b ∧
    proj (homFiltration X i j) u ≫ a = b ≫ proj (homFiltration Y i' j') u

variable {u v w : Weight}

namespace WHomTransport

lemma of {f : X ⟶ Y} {i j i' j' b} (h : HomTransport f.underlying i j i' j' b) (u) :
    WHomTransport f u i j i' j' (h.pass.weight u) :=
  ⟨_, h, proj_pass ..⟩

lemma hit (f : X ⟶ Y) (u) {i j i' j'}
    (h : f.underlying.obj i = i') (k : f.underlying.obj j = j') :
    WHomTransport f u i j i' j' (gradedAction f u h k) :=
  of (HomTransport.hit _ h k) u

lemma one (X : FilteredCat c) (u) (i j) :
    WHomTransport (𝟙 X) u i j i j (𝟙 _) :=
  ⟨_, HomTransport.one X.underlying i j, by simp⟩

variable {f : X ⟶ Y} {i j : X.Obj} {i' j' : Y.Obj}
  {a : gradedHom X i j u ⟶ gradedHom Y i' j' u}

lemma same (t : WHomTransport f u i j i' j' a) {g b}
    (s : WHomTransport g u i j i' j' b) (h : f = g) : a = b := by
  cases h
  obtain ⟨_, tr, e⟩ := t
  obtain ⟨_, tr', e'⟩ := s
  rw [← cancel_epi (proj (homFiltration X i j) u), e, e', tr.same tr' rfl]

lemma comp (t : WHomTransport f u i j i' j' a) {g : Y ⟶ Z}
    {i'' j'' b} (s : WHomTransport g u i' j' i'' j'' b) :
    WHomTransport (f ≫ g) u i j i'' j'' (a ≫ b) := by
  obtain ⟨_, tr, e⟩ := t
  obtain ⟨_, tr', e'⟩ := s
  exact ⟨_, tr.comp tr', by rw [← assoc, e, assoc, e', assoc]⟩

lemma includeWeight_eq (t : WHomTransport f u i j i' j' a)
    {b} (h : HomTransport f.underlying i j i' j' b) :
    a ≫ includeWeight (homFiltration Y i' j') u = includeWeight (homFiltration X i j) u ≫ b := by
  rw [t.same (of h u) rfl]
  exact includeWeight_pass ..

end WHomTransport

lemma feed_gradedProjection (X Y : FilteredCat c) (i j k l) (e : v+w = u) (hu : u ∈ c.weights) :
    pack X Y i j k l ≫ proj (homFiltration _ _ _) u ≫ gradedProjection X Y i j k l u v w =
    (proj (homFiltration X i j) v ⊗ₘ proj (homFiltration Y k l) w) := by
  rw [gradedProjection_proj _ _ _ _ _ _ e, projectTensor_pack _ _ _ _ _ _ (e.symm ▸ hu)]

lemma gradedProjection_natural (e : v+w = u) (hu : u ∈ c.weights)
    {X' Y' : FilteredCat c} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {i j i' j' k l k' l' a b t}
    (hf : WHomTransport f v i j i' j' a)
    (hg : WHomTransport g w k l k' l' b)
    (h : WHomTransport (f ⊗ₘ g) u (i, k) (j, l) (i', k') (j', l') t) :
    t ≫ gradedProjection X' Y' i' j' k' l' u v w =
      gradedProjection X Y i j k l u v w ≫ (a ⊗ₘ b) := by
  obtain ⟨x, p, P⟩ := hf
  obtain ⟨y, q, Q⟩ := hg
  obtain ⟨z, r, R⟩ := h
  rw [← cancel_epi (proj (homFiltration (X ⊗ Y) (i, k) (j, l)) u),
    ← cancel_epi (pack X Y i j k l), ← assoc _ t, R, assoc, ← assoc,
    ← pack_natural p q r, assoc, feed_gradedProjection _ _ _ _ _ _ e hu,
    ← assoc _ _ (a ⊗ₘ b), ← assoc _ _ (a ⊗ₘ b), feed_gradedProjection _ _ _ _ _ _ e hu,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, P, Q]

lemma gradedProjection_right (e : v+w = u) (hu : u ∈ c.weights)
    {X' : FilteredCat c} {f : X ⟶ X'}
    {i j i' j' k l a t}
    (hf : WHomTransport f v i j i' j' a)
    (h : WHomTransport (f ▷ Y) u (i, k) (j, l) (i', k) (j', l) t) :
    t ≫ gradedProjection X' Y i' j' k l u v w =
      gradedProjection X Y i j k l u v w ≫ (a ▷ gradedHom Y k l w) := by
  have h' : WHomTransport (f ⊗ₘ 𝟙 Y) u (i,k) (j,l) (i',k) (j',l) t := by simpa using h
  simpa using gradedProjection_natural e hu hf (.one ..) h'

lemma gradedProjection_left (e : v+w = u) (hu : u ∈ c.weights)
    {Y' : FilteredCat c} {g : Y ⟶ Y'}
    {i j k l k' l' b t}
    (hg : WHomTransport g w k l k' l' b)
    (h : WHomTransport (X ◁ g) u (i, k) (j, l) (i, k') (j, l') t) :
    t ≫ gradedProjection X Y' i j k' l' u v w =
      gradedProjection X Y i j k l u v w ≫ (gradedHom X i j v ◁ b) := by
  have h' : WHomTransport (𝟙 X ⊗ₘ g) u (i,k) (j,l) (i,k') (j,l') t := by simpa using h
  simpa using gradedProjection_natural e hu (.one ..) hg h'

lemma gradedProjection_flip (e : v+w = u) (hu : u ∈ c.weights) {i j k l t}
    (h : WHomTransport (β_ X Y).hom u (i, k) (j, l) (k, i) (l, j) t) :
    t ≫ gradedProjection Y X k l i j u w v =
      gradedProjection X Y i j k l u v w ≫ (β_ _ _).hom := by
  obtain ⟨z, r, R⟩ := h
  rw [← cancel_epi (proj (homFiltration (X ⊗ Y) (i, k) (j, l)) u),
    ← cancel_epi (pack X Y i j k l), ← assoc _ t, R, assoc, ← assoc, pack_braid r,
    assoc, feed_gradedProjection _ _ _ _ _ _ ((add_comm w v).trans e) hu,
    ← assoc _ _ (β_ (gradedHom X i j v) _).hom, ← assoc _ _ (β_ (gradedHom X i j v) _).hom,
    feed_gradedProjection _ _ _ _ _ _ e hu, BraidedCategory.braiding_naturality]

abbrev smallIncludeWeight (c : GradingBounds) (e) :
    gradedHom (𝟙_ (FilteredCat c)) e e 0 ⟶ 𝟙_ Cochain :=
  includeWeight _ _

lemma small_all (e) (z) :
    z ∈ (homFiltration (𝟙_ (FilteredCat c)) e e).weightSpace 0 := by
  rw [mem_eigenspace]
  rw [eigenvalue_zero, one_smul]
  rfl

lemma gradedProjection_unitor (hu : u ∈ c.weights) {i j e t}
    (h : WHomTransport (λ_ X).inv u i j (e, i) (e, j) t) :
    t ≫ gradedProjection (𝟙_ (FilteredCat c)) X e e i j u 0 u ≫
      (smallIncludeWeight c e ▷ gradedHom X i j u) = (λ_ (gradedHom X i j u)).inv := by
  have he :
      proj (homFiltration (𝟙_ (FilteredCat c)) e e) 0 ≫ smallIncludeWeight c e = 𝟙 (𝟙_ Cochain) :=
    DFunLike.ext _ _ fun z => WeightFiltration.component_of _ (small_all e z)
  obtain ⟨z, r, R⟩ := h
  rw [← cancel_epi (proj (homFiltration X i j) u), ← assoc _ t, R, ← pack_unitor r,
    assoc, assoc, ← assoc _ _ (smallIncludeWeight c e ▷ _), ← assoc _ _ (smallIncludeWeight c e ▷ _),
    feed_gradedProjection _ _ _ _ _ _ (zero_add _) hu,
    tensorHom_comp_whiskerRight, he]
  conv_rhs => rw [leftUnitor_inv_naturality, ← id_tensorHom]

lemma epi_pack_right (X Y : FilteredCat c) (i j k l) (C : Cochain) :
    Epi (pack X Y i j k l ▷ C) := by
  let p := FilteredCat.tensorTruncation X Y (i, k) (j, l)
  have e : (p.sectionMap ▷ C) ≫ (pack X Y i j k l ▷ C) = 𝟙 _ := by
    have h : p.sectionMap ≫ pack X Y i j k l = 𝟙 _ := p.section_comp
    rw [← comp_whiskerRight, h, id_whiskerRight]
  exact (Chains.epi_iff _).mpr fun y => ⟨(p.sectionMap ▷ C) y, by exact DFunLike.congr_fun e y⟩

private lemma paste {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A B D E F L R A' B' D' E' F' L' R' : C}
    {pa : A ⟶ A'} {pb : B ⟶ B'} {pd : D ⟶ D'}
    {pe : E ⟶ E'} {pf : F ⟶ F'} {pl : L ⟶ L'} {pr : R ⟶ R'}
    {ce : A ⊗ B ⟶ E} {cf : B ⊗ D ⟶ F} {cl : E ⊗ D ⟶ L} {cr : A ⊗ F ⟶ R}
    {ue : E' ⟶ A' ⊗ B'} {uf : F' ⟶ B' ⊗ D'}
    {ul : L' ⟶ E' ⊗ D'} {ur : R' ⟶ A' ⊗ F'}
    {s : L ⟶ R} {t : L' ⟶ R'}
    (m : pl ≫ t = s ≫ pr)
    (packLaw : (ce ▷ D) ≫ cl ≫ s = (α_ _ _ _).hom ≫ (A ◁ cf) ≫ cr)
    (e : ce ≫ pe ≫ ue = (pa ⊗ₘ pb)) (f : cf ≫ pf ≫ uf = (pb ⊗ₘ pd))
    (l : cl ≫ pl ≫ ul = (pe ⊗ₘ pd)) (r : cr ≫ pr ≫ ur = (pa ⊗ₘ pf))
    [Epi pl] [Epi cl] [Epi (ce ▷ D)] :
    ul ≫ (ue ▷ D') ≫ (α_ _ _ _).hom = t ≫ ur ≫ (A' ◁ uf) := by
  rw [← cancel_epi pl, ← cancel_epi cl, ← cancel_epi (ce ▷ D)]
  conv_lhs =>
    rw [← assoc _ ul, ← assoc cl, l,
      ← assoc _ (ue ▷ _), tensorHom_comp_whiskerRight,
      ← assoc, whiskerRight_comp_tensorHom, e]
  conv_rhs =>
    rw [← assoc _ t, m, assoc, ← assoc cl, ← assoc, packLaw,
      assoc, assoc, ← assoc _ ur, ← assoc cr, r, tensorHom_comp_whiskerLeft,
      whiskerLeft_comp_tensorHom, f]
  exact associator_naturality ..

lemma gradedProjection_assoc {w x y z xy yz : Weight}
    (e1 : x+y = xy) (e2 : y+z = yz) (e3 : xy+z = w) (e4 : x+yz = w)
    (hxy : xy ∈ c.weights) (hyz : yz ∈ c.weights) (hw : w ∈ c.weights)
    {i j k l m n t}
    (h : WHomTransport (α_ X Y Z).hom w ((i, k), m) ((j, l), n) (i, (k, m)) (j, (l, n)) t) :
    gradedProjection (X ⊗ Y) Z (i, k) (j, l) m n w xy z ≫
      (gradedProjection X Y i j k l xy x y ▷ gradedHom Z m n z) ≫ (α_ _ _ _).hom =
    t ≫ gradedProjection X (Y ⊗ Z) i j (k, m) (l, n) w x yz ≫
      (gradedHom X i j x ◁ gradedProjection Y Z k l m n yz y z) := by
  obtain ⟨a, r, R⟩ := h
  have := epi_pack_right X Y i j k l (totalHom Z m n)
  exact paste R (pack_assoc r)
    (feed_gradedProjection X Y i j k l e1 hxy)
    (feed_gradedProjection Y Z k l m n e2 hyz)
    (feed_gradedProjection (X ⊗ Y) Z (i, k) (j, l) m n e3 hw)
    (feed_gradedProjection X (Y ⊗ Z) i j (k, m) (l, n) e4 hw)

/-! Tensor compatibility of commuting squares, allowing post-or pre-composition on each side. -/

section
variable {S T U S' T' U' A B C : Cochain}

def PairEquality (f : Pairing S T U) (g : Pairing S' T' U')
    (a : A ⟶ S) (b : B ⟶ T) (d : U ⟶ C)
    (a' : A ⟶ S') (b' : B ⟶ T') (d' : U' ⟶ C) : Prop :=
  ∀ x y, d (f.e (a x) (b y)) = d' (g.e (a' x) (b' y))

private lemma tensor_pair_apply {V W Q P R D : Cochain}
    (f : Pairing S T U) (j : Pairing V W Q)
    (a : A ⟶ S) (b : B ⟶ T) (d : U ⟶ C)
    (l : P ⟶ V) (r : R ⟶ W) (t : Q ⟶ D)
    {i k : Algebra.BigradedComplex.Degree} (x : A) (x' : P) (hx : x' ∈ P.G i)
    (y : B) (y' : R) (hy : y ∈ B.G k) :
    (d ⊗ₘ t) ((Tensor.pair f j).e
      ((a ⊗ₘ l) ((product A P).e x x'))
      ((b ⊗ₘ r) ((product B R).e y y'))) =
    koszulSign i k • (product C D).e
      (d (f.e (a x) (b y))) (t (j.e (l x') (r y'))) :=
  (congrArg (d ⊗ₘ t) (Tensor.pair_eq f j (l.preservesDegree hx) (b.preservesDegree hy) (a x)
        (r y'))).trans
    (map_smul _ _ _)

lemma PairEquality.tensor
    {f : Pairing S T U} {g : Pairing S' T' U'}
    {a : A ⟶ S} {b : B ⟶ T} {d : U ⟶ C}
    {a' : A ⟶ S'} {b' : B ⟶ T'} {d' : U' ⟶ C}
    (h : PairEquality f g a b d a' b' d')
    {V W Q V' W' Q' P R D : Cochain}
    {j : Pairing V W Q} {k : Pairing V' W' Q'}
    {l : P ⟶ V} {r : R ⟶ W} {t : Q ⟶ D}
    {l' : P ⟶ V'} {r' : R ⟶ W'} {t' : Q' ⟶ D}
    (u : PairEquality j k l r t l' r' t') :
    PairEquality (Tensor.pair f j) (Tensor.pair g k)
      (a ⊗ₘ l) (b ⊗ₘ r) (d ⊗ₘ t) (a' ⊗ₘ l') (b' ⊗ₘ r') (d' ⊗ₘ t') := by
  intro x y
  induction x using Tensor.ind with
  | ha _ _ p q => simp only [map_add,LinearMap.add_apply,p,q]
  | hp x x' _ _ _ hx =>
    induction y using Tensor.ind with
    | ha _ _ p q => simp only [map_add,p,q]
    | hp y y' _ _ hy _ =>
      refine (tensor_pair_apply _ _ _ _ _ _ _ _ x x' hx y y' hy).trans
        (Eq.trans ?_ (tensor_pair_apply _ _ _ _ _ _ _ _ x x' hx y y' hy).symm)
      rw [h x y, u x' y']

end

abbrev mul (X : FilteredCat c) (i j k) :
    Pairing (totalHom X j k) (totalHom X i j) (totalHom X i k) :=
  X.underlying.comp i j k

section
variable {A : Cochain} (X : FilteredCat c)

def actionL (i j k) (a : A ⟶ gradedHom X j k 0) (v : Weight) :
    Pairing A (gradedHom X i j v) (gradedHom X i k v) :=
  (((mul X i j k).arg₁ (a ≫ includeWeight _ _)).arg₂ (includeWeight _ _)).post (proj _ _)

lemma actionL_includeWeight {i j k} (a : A ⟶ gradedHom X j k 0) (x) (y : gradedHom X i j v) :
    includeWeight _ _ ((actionL X i j k a v).e x y) =
      (mul X i j k).e (includeWeight _ _ (a x)) (includeWeight _ _ y) :=
  WeightFiltration.component_of _ (by
    simpa using! X.comp_eigenspace (a x).2 y.2)

def actionR (i j k) (a : A ⟶ gradedHom X i j 0) (v : Weight) :
    Pairing (gradedHom X j k v) A (gradedHom X i k v) :=
  (((mul X i j k).arg₁ (includeWeight _ _)).arg₂ (a ≫ includeWeight _ _)).post (proj _ _)

lemma actionR_includeWeight {i j k} (a : A ⟶ gradedHom X i j 0) (x : gradedHom X j k v) (y) :
    includeWeight _ _ ((actionR X i j k a v).e x y) =
      (mul X i j k).e (includeWeight _ _ x) (includeWeight _ _ (a y)) :=
  WeightFiltration.component_of _ (by
    simpa using! X.comp_eigenspace x.2 (a y).2)

lemma actionL_pairEquality (i j k) (a : A ⟶ gradedHom X j k 0) (v : Weight) :
    PairEquality (mul X i j k) (actionL X i j k a v)
      (a ≫ includeWeight _ _) (𝟙 _) (proj _ v) (𝟙 _) (proj _ v) (𝟙 _) := by
  intro x y
  rw [Chains.id_apply, Chains.id_apply, Chains.id_apply, app_comp]
  induction y using (homFiltration X i j).induction with
  | zero => simp
  | add _ _ p q => simp only [map_add,p,q]
  | weight w y hy =>
    by_cases e : w = v
    · subst w
      change _ = proj _ v ((mul X i j k).e (includeWeight _ _ (a x))
        ((homFiltration X i j).component v y))
      rw [WeightFiltration.component_of _ hy]
    have hm :
        (mul X i j k).e (includeWeight _ _ (a x)) y ∈ (homFiltration X i k).weightSpace w := by
      simpa using! X.comp_eigenspace (a x).2 hy
    rw [proj_zero _ hm e, proj_zero _ hy e, map_zero]

lemma actionR_pairEquality (i j k) (a : A ⟶ gradedHom X i j 0) (v : Weight) :
    PairEquality (mul X i j k) (actionR X i j k a v)
      (𝟙 _) (a ≫ includeWeight _ _) (proj _ v) (proj _ v) (𝟙 _) (𝟙 _) := by
  intro x y
  rw [Chains.id_apply, Chains.id_apply, Chains.id_apply, app_comp]
  induction x using (homFiltration X j k).induction with
  | zero => simp
  | add _ _ p q => simp only [map_add,LinearMap.add_apply,p,q]
  | weight w x hx =>
    by_cases e : w = v
    · subst w
      change _ = proj _ v ((mul X i j k).e ((homFiltration X j k).component v x)
        (includeWeight _ _ (a y)))
      rw [WeightFiltration.component_of _ hx]
    have hm :
        (mul X i j k).e x (includeWeight _ _ (a y)) ∈ (homFiltration X i k).weightSpace w := by
      simpa using! X.comp_eigenspace hx (a y).2
    rw [proj_zero _ hm e, proj_zero _ hx e, map_zero]; rfl

end

variable (X Y)

lemma pack_mul (i j k r s t) (x y) :
    (mul (X ⊗ Y) (i, r) (j, s) (k, t)).e
      (pack X Y j k s t x) (pack X Y i j r s y) =
    pack X Y i k r t ((Tensor.pair (mul X i j k) (mul Y r s t)).e x y) :=
  ((packHomTransport X Y i j r s).pair
      (packHomTransport X Y j k s t) (packHomTransport X Y i k r t) x y).symm

lemma projectTensor_pack_apply (i j k l) (h : v+w ∈ c.weights) (x) :
    projectTensor X Y i j k l v w (pack X Y i j k l x) =
      (proj (homFiltration X i j) v ⊗ₘ proj (homFiltration Y k l) w) x := by
  rw [← app_comp, projectTensor_pack _ _ _ _ _ _ h]

variable {A B : Cochain}

lemma projectTensor_left (h : v+w ∈ c.weights)
    {i j k r s t} (a : A ⟶ gradedHom X j k 0) (b : B ⟶ gradedHom Y s t 0) (p q) :
    projectTensor X Y i k r t v w ((mul (X ⊗ Y) (i, r) (j, s) (k, t)).e
      (pack X Y j k s t (((a ≫ includeWeight _ _) ⊗ₘ (b ≫ includeWeight _ _)) p)) q) =
    (Tensor.pair (actionL X i j k a v) (actionL Y r s t b w)).e p
      (projectTensor X Y i j r s v w q) := by
  obtain ⟨y, rfl⟩ := packSurj X Y i j r s q
  rw [pack_mul, projectTensor_pack_apply _ _ _ _ _ _ h, projectTensor_pack_apply _ _ _ _ _ _ h]
  have f := (actionL_pairEquality X i j k a v).tensor (actionL_pairEquality Y r s t b w) p y
  simp only [tensorHom_id, id_whiskerRight] at f
  exact f

lemma projectTensor_right (h : v+w ∈ c.weights)
    {i j k r s t} (a : A ⟶ gradedHom X i j 0) (b : B ⟶ gradedHom Y r s 0) (p q) :
    projectTensor X Y i k r t v w ((mul (X ⊗ Y) (i, r) (j, s) (k, t)).e p
      (pack X Y i j r s (((a ≫ includeWeight _ _) ⊗ₘ (b ≫ includeWeight _ _)) q))) =
    (Tensor.pair (actionR X i j k a v) (actionR Y r s t b w)).e
      (projectTensor X Y j k s t v w p) q := by
  obtain ⟨x, rfl⟩ := packSurj X Y j k s t p
  rw [pack_mul, projectTensor_pack_apply _ _ _ _ _ _ h, projectTensor_pack_apply _ _ _ _ _ _ h]
  have f := (actionR_pairEquality X i j k a v).tensor (actionR_pairEquality Y r s t b w) x q
  simp only [tensorHom_id, id_whiskerRight] at f
  exact f

end

end OAI.CategoryTheory.BigradedDG.SquareZero
