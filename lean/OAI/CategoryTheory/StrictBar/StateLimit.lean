import OAI.CategoryTheory.StrictBar.DecoratedExpansions

/-!
At each simplicial level we take the limit over states. Compatible maps of expansions induce the
active arrows and tensor splittings.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable {x y z : WeightedSites C true} {n m k : SimplexOp}
  (P : SplitDiagram (MarkedContext C) DG.DGCat)
  {f : x ⟶ y} {g : x ⟶ z}
  (φ : n ⟶ m) (ψ : n ⟶ k)

lemma activeMap_exists (a : Active f) :
    ∃ l : stateLimit P n x ⟶ stateLimit P m y,
      ∀ {M : State x} {N : State y} (A : DecoratedExpansion n M) (B : DecoratedExpansion m N)
        (t : CompatibleStates f M N),
        l ≫ B.componentProj P = A.componentProj P ≫ A.componentMap P B φ t a := by
  have localLine {N} (B : DecoratedExpansion m N) :
      ∃ l, ∀ {M} (A : DecoratedExpansion n M) (t : CompatibleStates f M N),
        l = A.componentProj P ≫ A.componentMap P B φ t a := by
    obtain ⟨R, h⟩ := exactState_active a N
    let D := model n R
    refine ⟨D.componentProj P ≫ D.componentMap P B φ h.compatibleStates a, fun A t => ?_⟩
    rw [← A.componentProj_change P D (h.max_active a t)]
    simp only [changeTo, assoc, componentMap_comp, id_comp]
  choose l hl using @localLine
  have w {N N'} (B : DecoratedExpansion m N) (B' : DecoratedExpansion m N') (e : N ≤ N') :
      l B ≫ B.changeTo P B' e = l B' := by
    obtain ⟨M, h⟩ := exactState_active a N
    rw [hl B (model n M) h.compatibleStates, hl B' (model n M) (h.compatibleStates.up e)]
    simp only [changeTo, assoc, componentMap_comp, comp_id]

  obtain ⟨r, h⟩ := componentProj_lift P l w
  exact ⟨r, fun A B t => (h B).trans (hl B A t)⟩

lemma splitLimit_exists (c : Complementary f g) :
    ∃ l : stateLimit P n x ⟶ stateLimit P m y ⊗ stateLimit P k z,
      ∀ {M : State x} {N : State y} {R : State z}
        (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k R)
        (t : CompatibleStates f M N) (u : CompatibleStates g M R),
        l ≫ (B.componentProj P ⊗ₘ H.componentProj P) = A.componentProj P ≫
          A.splitComponent P B H φ ψ t u c := by
  have localBranch {N R} (B : DecoratedExpansion m N) (H : DecoratedExpansion k R) :
      ∃ l, ∀ {M} (A : DecoratedExpansion n M) (t : CompatibleStates f M N) (u : CompatibleStates g M R),
        l = A.componentProj P ≫ A.splitComponent P B H φ ψ t u c := by
    obtain ⟨M, h, r⟩ := exactState_pair c N R
    let D := model n M
    refine ⟨D.componentProj P ≫ D.splitComponent P B H φ ψ h.compatibleStates r.compatibleStates c,
        fun A t u => ?_⟩
    rw [← A.componentProj_change P D (h.max_pair c r t u)]
    simp only [changeTo, assoc, splitComponent_pre, id_comp]
  choose l hl using @localBranch

  have w {N N' R R'} (B : DecoratedExpansion m N) (B' : DecoratedExpansion m N')
      (H : DecoratedExpansion k R) (H' : DecoratedExpansion k R') (d : N ≤ N') (e : R ≤ R') :
      l B H ≫ (B.changeTo P B' d ⊗ₘ H.changeTo P H' e) = l B' H' := by
    obtain ⟨M, h, r⟩ := exactState_pair c N R
    rw [hl B H (model n M) h.compatibleStates r.compatibleStates,
      hl B' H' (model n M) (h.compatibleStates.up d) (r.compatibleStates.up e)]
    simp only [changeTo, assoc, splitComponent_post, comp_id]
  obtain ⟨r, h⟩ := pair_lift P l w
  exact ⟨r, fun A B H t u => (h B H).trans (hl B H A t u)⟩

def activeMap (a : Active f) := (activeMap_exists P φ a).choose

def splitLimit (c : Complementary f g) := (splitLimit_exists P φ ψ c).choose

variable {M : State x} {N : State y} {R : State z}

@[reassoc]
lemma activeMap_componentProj (a : Active f)
    (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (t : CompatibleStates f M N) :
    activeMap P φ a ≫ B.componentProj P = A.componentProj P ≫ A.componentMap P B φ t a :=
  (activeMap_exists ..).choose_spec ..

@[reassoc]
lemma splitLimit_componentProj (c : Complementary f g)
    (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k R)
    (t : CompatibleStates f M N) (u : CompatibleStates g M R) :
    splitLimit P φ ψ c ≫ (B.componentProj P ⊗ₘ H.componentProj P) =
      A.componentProj P ≫ A.splitComponent P B H φ ψ t u c :=
  (splitLimit_exists ..).choose_spec ..

lemma activeMap_id : activeMap P (𝟙 n) (.id x) = 𝟙 _ :=
  componentProj_ext P
    (fun A => by rw [activeMap_componentProj P _ _ A A (.id _), componentMap_id, comp_id, id_comp])

@[reassoc]
lemma activeMap_comp {r : y ⟶ z} (β : m ⟶ k)
    (a : Active f) (b : Active r) :
    activeMap P φ a ≫ activeMap P β b = activeMap P (φ ≫ β) (a.comp b) := by
  refine componentProj_ext P (fun {R} H => ?_)
  obtain ⟨N, u⟩ := exactState_active b R
  obtain ⟨M, t⟩ := exactState_active a N
  let B := model m N
  let A := model n M
  rw [assoc, activeMap_componentProj P _ b B H u.compatibleStates,
      activeMap_componentProj_assoc P _ a A B t.compatibleStates, componentMap_comp,
    activeMap_componentProj P _ _ A H (t.compatibleStates.comp u.compatibleStates)]

@[reassoc]
lemma augmentation_activeMap (a : Active f) :
    DecoratedExpansion.augmentation P n x ≫ activeMap P φ a = ((bare C).obj P).map a ≫
      DecoratedExpansion.augmentation P m y := by
  refine componentProj_ext P (fun {N} B => ?_)
  obtain ⟨M, t⟩ := exactState_active a N
  rw [assoc, activeMap_componentProj P _ _ (model n M) B t.compatibleStates,
      augmentation_componentProj_assoc,
    inclComponent_componentMap, assoc, augmentation_componentProj]

@[reassoc]
lemma augmentation_splitLimit (c : Complementary f g) :
    DecoratedExpansion.augmentation P n x ≫ splitLimit P φ ψ c =
      ((bare C).obj P).fork c ≫ (DecoratedExpansion.augmentation P m y ⊗ₘ
          DecoratedExpansion.augmentation P k z) := by
  refine DecoratedExpansion.pair_ext P (fun {N R} B H => ?_)
  obtain ⟨M, t, u⟩ := exactState_pair c N R
  rw [assoc, splitLimit_componentProj P _ _ c (model n M) B H t.compatibleStates u.compatibleStates,
      augmentation_componentProj_assoc,
    inclComponent_splitComponent, assoc, tensorHom_comp_tensorHom, augmentation_componentProj, augmentation_componentProj]

@[reassoc]
lemma splitLimit_pre {w : WeightedSites C true} {l : SimplexOp} {r : w ⟶ x}
    (α : l ⟶ n) (a : Active r) (c : Complementary f g) :
    activeMap P α a ≫ splitLimit P φ ψ c = splitLimit P (α ≫ φ) (α ≫ ψ) (c.pre a) := by
  refine DecoratedExpansion.pair_ext P (fun {N R} B H => ?_)
  obtain ⟨M, t, u⟩ := exactState_pair c N R
  obtain ⟨J, s⟩ := exactState_active a M
  let A := model n M
  let D := model l J
  rw [assoc, splitLimit_componentProj P _ _ c A B H t.compatibleStates u.compatibleStates,
    activeMap_componentProj_assoc P _ a D A s.compatibleStates, splitComponent_pre,
    splitLimit_componentProj P _ _ _ D B H (s.compatibleStates.comp t.compatibleStates) (s.compatibleStates.comp u.compatibleStates)]

@[reassoc]
lemma splitLimit_post {d e : WeightedSites C true} {l r : SimplexOp}
    {p : y ⟶ d} {q : z ⟶ e} (α : m ⟶ l) (β : k ⟶ r)
    (c : Complementary f g) (a : Active p) (b : Active q) :
    splitLimit P φ ψ c ≫ (activeMap P α a ⊗ₘ activeMap P β b) =
      splitLimit P (φ ≫ α) (ψ ≫ β) (c.post a b) := by
  refine DecoratedExpansion.pair_ext P (fun {S T} D E => ?_)
  obtain ⟨N, v⟩ := exactState_active a S
  obtain ⟨R, w⟩ := exactState_active b T
  obtain ⟨M, t, u⟩ := exactState_pair c N R
  let A := model n M
  let B := model m N
  let H := model k R

  rw [assoc, tensorHom_comp_tensorHom, activeMap_componentProj P _ a B D v.compatibleStates,
      activeMap_componentProj P _ b H E w.compatibleStates,
    ← tensorHom_comp_tensorHom, splitLimit_componentProj_assoc P _ _ c A B H t.compatibleStates u.compatibleStates, splitComponent_post,
    splitLimit_componentProj P _ _ _ A D E (t.compatibleStates.comp v.compatibleStates) (u.compatibleStates.comp w.compatibleStates)]

lemma splitLimit_flip (c : Complementary f g) :
    splitLimit P ψ φ c.flip = splitLimit P φ ψ c ≫ (β_ _ _).hom := by
  refine DecoratedExpansion.pair_ext P (fun {R N} H B => ?_)
  obtain ⟨M, t, u⟩ := exactState_pair c N R
  let A := model n M
  rw [splitLimit_componentProj P _ _ _ A H B u.compatibleStates t.compatibleStates,
    assoc, ← BraidedCategory.braiding_naturality,
    splitLimit_componentProj_assoc P _ _ c A B H t.compatibleStates u.compatibleStates]
  rw [splitComponent, splitComponent, ← P.fork_flip]

def emptyIso (n : SimplexOp) {x : WeightedSites C true} (h : IsEmpty (Slot x)) :
    stateLimit P n x ≅ 𝟙_ DGCat :=
  letI := augmentation_iso P n (portless h)
  (asIso (DecoratedExpansion.augmentation P n x)).symm ≪≫ ((bare C).obj P).unit h

lemma augmentation_emptyIso (n) (h : IsEmpty (Slot x)) :
    DecoratedExpansion.augmentation P n x ≫ (emptyIso P n h).hom = (((bare C).obj P).unit h).hom :=
  letI := augmentation_iso P n (portless h)
  IsIso.hom_inv_id_assoc _ _

lemma emptyIso_componentProj (h : IsEmpty (Slot x)) (A : DecoratedExpansion n M) :
    (emptyIso P n h).hom = A.componentProj P ≫ (P.unit (A.blank h)).hom := by
  have := augmentation_iso P n (portless h)
  rw [← cancel_epi (DecoratedExpansion.augmentation P n x), augmentation_emptyIso,
      augmentation_componentProj_assoc]
  exact (P.unit_natural A.inclStrands_active (show IsEmpty (Slot x) from h) (A.blank h)).symm

lemma activeMap_emptyIso (a : Active f) (h : IsEmpty (Slot x)) (k : IsEmpty (Slot y)) :
    activeMap P φ a ≫ (emptyIso P m k).hom = (emptyIso P n h).hom := by
  have := augmentation_iso P n (portless h)
  rw [← cancel_epi (DecoratedExpansion.augmentation P n x), augmentation_emptyIso,
      augmentation_activeMap_assoc, augmentation_emptyIso]
  exact ((bare C).obj P).unit_natural a h k

lemma compatibleStates_empty (e : IsEmpty (Slot y)) : CompatibleStates f M N :=
  ⟨fun t => by obtain ⟨j,_⟩ := t; exact (e.false j).elim,
    fun p => (e.false p.slot).elim,
    fun {p} => (e.false p.slot).elim⟩

attribute [local instance] left_limits

lemma splitLimit_cons (c : Complementary f (𝟙 x)) (e : IsEmpty (Slot y)) :
    splitLimit P φ (𝟙 n) c ≫ ((emptyIso P m e).hom ⊗ₘ 𝟙 _) = (λ_ _).inv := by
  let B := model m (loose y)
  refine image_ext P (tensorLeft (𝟙_ DG.DGCat)) (fun {M} A => ?_)
  rw [show (tensorLeft (𝟙_ DG.DGCat)).map (A.componentProj P) = 𝟙 _ ⊗ₘ A.componentProj P
        from (id_tensorHom ..).symm,
    assoc, tensorHom_comp_tensorHom, id_comp, comp_id, emptyIso_componentProj P e B,
    show (B.componentProj P ≫ (P.unit (B.blank e)).hom) ⊗ₘ A.componentProj P =
      (B.componentProj P ⊗ₘ A.componentProj P) ≫ ((P.unit (B.blank e)).hom ⊗ₘ 𝟙 _) by
      rw [tensorHom_comp_tensorHom, comp_id],
    splitLimit_componentProj_assoc P _ _ c A B A (compatibleStates_empty e) (.id M),
    splitComponent, tensorHom_id, P.fork_cons _ A.extensionMap_id]
  rw [id_tensorHom, leftUnitor_inv_naturality]

end DecoratedExpansion

end

/-! Triple state branch identities. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.SimplicialTotal (SimplexOp)

namespace DecoratedExpansion

variable {x a b c ab bc : WeightedSites C true}
  {i : x ⟶ ab} {j : x ⟶ bc}
  {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
  {l : x ⟶ a} {h : x ⟶ c}

lemma live_next {t : Slot x} (d : Complementary p q) (u : t ∈ live i) :
    t ∈ live (i ≫ p) ∨ t ∈ live (i ≫ q) := by
  obtain ⟨t', w⟩ := u
  by_cases e : t' ∈ live p
  · obtain ⟨_, m⟩ := e
    exact Or.inl ⟨_, by rw [slotMap_comp, w]; exact m⟩
  · obtain ⟨_,m⟩ := show t' ∈ live q from by rw [d]; exact e
    exact Or.inr ⟨_, by rw [slotMap_comp, w]; exact m⟩

lemma exactState_triad (d : Complementary p q) (e : Complementary r s)
    (f : Complementary i h) (g : Complementary l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h)
    (A : State a) (B : State b) (D : State c) :
    ∃ M N R,
      CompatibleStates p N A ∧ CompatibleStates q N B ∧ CompatibleStates r R B ∧
        CompatibleStates s R D ∧
      CompatibleStates i M N ∧ CompatibleStates h M D ∧ CompatibleStates l M A ∧
        CompatibleStates j M R := by
  obtain ⟨N, p', q'⟩ := exactState_pair d A B
  obtain ⟨R, r', s'⟩ := exactState_pair e B D
  obtain ⟨M, i', h'⟩ := exactState_pair f N D
  obtain ⟨M', l', j'⟩ := exactState_pair g A R
  subst l
  subst h
  have w : M = M' := by
    apply ExactState.eq_cover
    intro t
    by_cases ti : t ∈ live i
    · rcases live_next d ti with k|k
      · exact ⟨_, _, _, k, i'.comp p', l'⟩
      · exact ⟨_, _, _, k, i'.comp q', e₂.symm ▸ (j'.comp r')⟩
    · exact ⟨_, _, _, by rw [f]; exact ti, h', j'.comp s'⟩
  subst M'
  exact ⟨_, _, _, p'.compatibleStates, q'.compatibleStates, r'.compatibleStates,
      s'.compatibleStates, i'.compatibleStates, h'.compatibleStates, l'.compatibleStates,
      j'.compatibleStates⟩

variable (P : SplitDiagram (MarkedContext C) DG.DGCat) (n : SimplexOp)

lemma splitLimit_coassoc
    (d : Complementary p q) (e : Complementary r s)
    (f : Complementary i h) (g : Complementary l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    splitLimit P (𝟙 n) (𝟙 n) f ≫
          splitLimit P (𝟙 n) (𝟙 n) d ▷ stateLimit P n c ≫ (α_ _ _ _).hom =
      splitLimit P (𝟙 n) (𝟙 n) g ≫ stateLimit P n a ◁ splitLimit P (𝟙 n) (𝟙 n) e := by
  refine triple_ext P (fun {S T U} A B D => ?_)
  obtain ⟨M, N, R, p', q', r', s', i', h', l', j'⟩ :=
    exactState_triad d e f g e₁ e₂ e₃ S T U
  let X := model n M
  let Y := model n N
  let Z := model n R
  have t₁ : X.extensionMap Y (𝟙 n) i' ≫ Y.extensionMap A (𝟙 n) p' = X.extensionMap A (𝟙 n) l' := by
    simp only [extensionMap_comp, id_comp, e₁]
  have t₂ : X.extensionMap Y (𝟙 n) i' ≫ Y.extensionMap B (𝟙 n) q' =
      X.extensionMap Z (𝟙 n) j' ≫ Z.extensionMap B (𝟙 n) r' := by
    simp only [extensionMap_comp, e₂]
  have t₃ : X.extensionMap Z (𝟙 n) j' ≫ Z.extensionMap D (𝟙 n) s' = X.extensionMap D (𝟙 n) h' := by
    simp only [extensionMap_comp, id_comp, e₃]

  rw [assoc, assoc, ← associator_naturality,
    whiskerRight_comp_tensorHom_assoc,
    splitLimit_componentProj P _ _ d Y A B p' q',
    ← tensorHom_comp_whiskerRight_assoc,
    splitLimit_componentProj_assoc P _ _ f X Y D i' h']
  conv_rhs => rw [assoc, whiskerLeft_comp_tensorHom,
      splitLimit_componentProj P _ _ e Z B D r' s',
      ← tensorHom_comp_whiskerLeft,
      splitLimit_componentProj_assoc P _ _ g X A Z l' j']
  exact congrArg (X.componentProj P ≫ ·) (P.fork_coassoc
    (Y.extensionMap_splays A B _ _ p' q' d)
    (Z.extensionMap_splays B D _ _ r' s' e)
    (X.extensionMap_splays Y D _ _ i' h' f)
    (X.extensionMap_splays A Z _ _ l' j' g) t₁ t₂ t₃)

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.SimplicialTotal (SimplexOp)
open DecoratedExpansion

variable (P : SplitDiagram (MarkedContext C) DG.DGCat)

def simplicialLevel (n : SimplexOp) : SplitDiagram (WeightedSites C true) DG.DGCat where
  obj := stateLimit P n
  map := activeMap P (𝟙 n)
  map_id _ := activeMap_id P
  map_comp a b := by rw [activeMap_comp,id_comp]
  unit := emptyIso P n
  unit_natural := activeMap_emptyIso P (𝟙 n)
  split c := splitLimit P (𝟙 n) (𝟙 n) c.complementary
  natural _ _ _ _ _ e t := by simp only [splitLimit_pre,splitLimit_post,e,t]
  flip c := splitLimit_flip P _ _ c.complementary
  cons c eq e := by
    cases eq
    rw [← tensorHom_id]
    exact splitLimit_cons P _ c.complementary e
  coassoc d e f g := splitLimit_coassoc P n d.complementary e.complementary f.complementary g.complementary

def simplexMap {n m : SimplexOp} (φ : n ⟶ m) : simplicialLevel P n ⟶ simplicialLevel P m where
  app x := activeMap P φ (.id x)
  natural _ := by simp only [simplicialLevel,activeMap_comp,id_comp,comp_id]
  unit h := activeMap_emptyIso P φ _ h h
  split _ := by simp only [simplicialLevel,splitLimit_pre,splitLimit_post,id_comp,comp_id]

/-- Simplicial `SplitDiagram`. -/
def run : SimplexOp ⥤ SplitDiagram (WeightedSites C true) DG.DGCat where
  obj := simplicialLevel P
  map := simplexMap P
  map_id _ := SplitDiagram.Hom.ext (funext fun _ => activeMap_id P)
  map_comp _ _ := SplitDiagram.Hom.ext (funext fun _ => by
    simp only [simplexMap, SplitDiagram.comp_app, activeMap_comp, id_comp])

def levelAugmentation (n : SimplexOp) : (bare C).obj P ⟶ simplicialLevel P n where
  app := DecoratedExpansion.augmentation P n
  natural a := (augmentation_activeMap P _ a).symm
  unit := augmentation_emptyIso P _
  split c := by
    change _ ≫ splitLimit P _ _ c.complementary = _
    rw [augmentation_splitLimit, SplitDiagram.fork_cut]

def augmentation : (Functor.const SimplexOp).obj ((bare C).obj P) ⟶ run P where
  app := levelAugmentation P
  naturality n m φ := by
    change 𝟙 _ ≫ _ = _
    rw [id_comp]
    refine SplitDiagram.Hom.ext (funext fun x => ?_)
    change DecoratedExpansion.augmentation P m x = DecoratedExpansion.augmentation P n x ≫
      activeMap P φ (.id x)
    rw [augmentation_activeMap, SplitDiagram.map_id, id_comp]

end

end OAI.CategoryTheory.StrictBar
