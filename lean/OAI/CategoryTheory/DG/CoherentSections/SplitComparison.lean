import OAI.CategoryTheory.DG.CoherentSections.MonoidalComparison
import OAI.CategoryTheory.DG.CoherentSections.Transport
import OAI.CategoryTheory.DG.SplitColimits

/-!
Monoidal comparisons that respect splitting induce maps of section systems preserving the chosen
split isomorphisms.
-/

/-! ## Rim comparisons -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' v₁ v₂ v₃ u u' u'' u₁ u₂ u₃

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open MonoidalCategory BarGluing

variable
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {Φ : C ⥤ DG.DGCat} [Φ.LaxBraided]
  {Ψ : D ⥤ DG.DGCat} [Ψ.LaxBraided]
  {H : D ⥤ C} [H.LaxBraided]
  {r : Bool}

variable
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [SymmetricCategory E]
  {Ω : E ⥤ DG.DGCat} [Ω.LaxBraided]
  {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {I : Type u''} [Category.{v''} I] [HasProjections I]
  {F : SplitDiagram J C} {G : SplitDiagram K D} {N : SplitDiagram I E}
  {s : Bool}

open LaxMonoidal

structure SplitSystemMap (r : Bool) (T : J ⥤ K) (g : TensorSegal F Φ) (h : TensorSegal G Ψ)
    extends SystemMap r T g.sectionSystem h.sectionSystem where
  pair (a b : J) : Φ.obj (F.obj a ⊗ F.obj b) ⟶
    (variance r).obj (Ψ.obj (G.obj (T.obj a) ⊗ G.obj (T.obj b)))
  split {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q) :
    Φ.map (F.split c) ≫ pair a b =
      app y ≫ (variance r).map (Ψ.map (G.split (preservesSlots.cuts c)))

  tensor (a b : J) :
    μ Φ (F.obj a) (F.obj b) ≫ pair a b =
      (app a ⊗ₘ app b) ≫ μ (variance r) _ _ ≫ (variance r).map (μ Ψ _ _)
  splitIso {x y a b : J} {p : y ⟶ a} {q : y ⟶ b} (t : Section F Φ x)
    (f : x ⟶ y) (c : Cuts p q) :
    Section.splitIso (castLiftedObject t) (T.map f) (preservesSlots.cuts c) =
      orientIso r ((t.splitIso f c).map (pair a b))

section
variable {A B L A' B' L' : DG.DGCat}

theorem RespectsMap.compVariance
    {a : A ⟶ (variance r).obj B} {b : B ⟶ (variance s).obj L}
    {a' : A' ⟶ (variance r).obj B'} {b' : B' ⟶ (variance s).obj L'}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : L ⟶ L'}
    (p : RespectsMap a a' f g) (q : RespectsMap b b' g h) :
    RespectsMap (compVariance r s a b) (compVariance r s a' b') f h := by
  unfold RespectsMap at *
  unfold CoherentSections.compVariance
  rw [← assoc, p, assoc, ← (variance r).map_comp_assoc, q,
    (variance r).map_comp_assoc, composeVariance_natural]
  simp only [assoc]

@[reassoc] lemma composeVariance_pair (r s : Bool) (A B : DG.DGCat) :
    μ (variance r) _ _ ≫ (variance r).map (μ (variance s) A B) ≫ composeVariance r s _ =
      (composeVariance r s A ⊗ₘ composeVariance r s B) ≫ μ (variance (r ^^ s)) A B := by
  cases r <;> cases s
  · unfold composeVariance; dsimp only
    erw [id_tensorHom_id]
    rfl
  · unfold composeVariance; dsimp only
    erw [id_tensorHom_id]
    rfl
  · unfold composeVariance; dsimp only
    erw [id_tensorHom_id]
    rfl
  · rw [← assoc]
    exact NatTrans.IsMonoidal.tensor (τ := DGCat.oppSquare.inv) _ _

lemma compVariance_laxTensor
    (a : A ⟶ (variance r).obj B) (b : B ⟶ (variance s).obj L)
    (a' : A' ⟶ (variance r).obj B') (b' : B' ⟶ (variance s).obj L') :
    compVariance r s (laxTensor a a') (laxTensor b b') =
      laxTensor (compVariance r s a b) (compVariance r s a' b') := by
  unfold compVariance laxTensor
  rw [assoc, (variance r).map_comp_assoc, ← μ_natural_assoc, composeVariance_pair,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, assoc, assoc]

end

namespace SplitSystemMap
variable {T : J ⥤ K} {U : K ⥤ I} {g : TensorSegal F Φ} {h : TensorSegal G Ψ} {k : TensorSegal N Ω}

abbrev app' (f : SplitSystemMap r T g h) (x : J) :
    dgFiber F Φ x ⟶ (variance r).obj (dgFiber G Ψ (T.obj x)) :=
  f.app x

abbrev liftedObject (f : SplitSystemMap r T g h) {x} :
    Section F Φ x → Section G Ψ (T.obj x) :=
  f.castLiftedObject

lemma val (f : SplitSystemMap r T g h) {x y} (t : Section F Φ x) (a : x ⟶ y) :
    (f.liftedObject t).val (T.map a) = orientObj r ((f.app' y).obj (t.val a)) := by
  have e := f.cast_objectVal (g.sectionSystem.push t a)
  rw [f.cast_push] at e
  rw [← Section.head_push, ← Section.head_push]
  exact e

@[ext (iff := false)]
theorem ext {c d : SplitSystemMap r T g h}
    (a : ∀ x, c.app x = d.app x) (b : ∀ x y, c.pair x y = d.pair x y) :
    c = d := by
  have v : c.toSystemMap = d.toSystemMap := by
    refine SystemMap.ext a (fun {x} t => ?_)
    apply (Section.restrict_bijective c.preservesSlots).injective
    apply Section.ext
    · funext y f
      exact (c.val t f).trans (Eq.trans (by unfold app'; rw [a]) (d.val t f).symm)
    · funext y z w p q f e
      exact (c.splitIso t f e).trans (Eq.trans (by rw [b]) (d.splitIso t f e).symm)
  have w := funext (fun x => funext (b x))
  cases c; cases d; cases v; cases w; rfl

lemma respectsMap_split (c : SplitSystemMap r T g h)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :
    RespectsMap (c.app' x) (c.pair a b)
      (Φ.map (F.split d)) (Ψ.map (G.split (c.preservesSlots.cuts d))) :=
  c.split d

lemma respectsMap_tensor (c : SplitSystemMap r T g h) (a b : J) :
    RespectsMap (laxTensor (c.app' a) (c.app' b)) (c.pair a b)
      (μ Φ _ _) (μ Ψ _ _) := by
  unfold RespectsMap laxTensor
  rw [assoc]
  exact c.tensor a b

def comp (c : SplitSystemMap r T g h) (d : SplitSystemMap s U h k) :
    SplitSystemMap (r ^^ s) (T ⋙ U) g k where
  toSystemMap := c.toSystemMap.comp d.toSystemMap
  pair a b := compVariance r s (c.pair a b) (d.pair _ _)
  split e := (c.respectsMap_split e).compVariance (d.respectsMap_split _)
  tensor a b := by
    have w := (c.respectsMap_tensor a b).compVariance (d.respectsMap_tensor _ _)
    rw [compVariance_laxTensor] at w
    unfold RespectsMap laxTensor at w
    rw [assoc] at w
    exact w
  splitIso t f e := by
    rw [orientIso_compVariance _ _ _ _ (t.invertible f e), ← c.splitIso]
    exact d.splitIso _ _ _

def refl (g : TensorSegal F Φ) : SplitSystemMap false (𝟭 J) g g where
  toSystemMap := SystemMap.refl _
  pair _ _ := 𝟙 (Φ.obj _)
  split _ := rfl
  tensor _ _ := by
    erw [SystemMap.refl_app, SystemMap.refl_app, id_tensorHom_id]
    rfl
  splitIso t f c := (BundledGrassmannHom.map_id (t.splitIso f c)).symm

end SplitSystemMap

variable {T : J ⥤ K}

lemma Section.push_restrict (p : PreservesCuts T) {x y : J} (t : Section G Ψ (T.obj x))
    (f : x ⟶ y) :
    (t.restrict p).push f = (t.push (T.map f)).restrict p := by
  apply Section.ext <;> funext <;> simp

lemma Section.head_restrict (p : PreservesCuts T) {x : J} (t : Section G Ψ (T.obj x)) :
    (t.restrict p).head = t.head := by
  rw [head, restrict_val, T.map_id]

namespace Arrow
variable {x y : J}

def restrict (p : PreservesCuts T) (s : Arrow G Ψ (T.obj x)) :
    Arrow (p.pullObj G) Ψ x :=
  ⟨_, _, s.hom.restrict p⟩

lemma push_restrict (p : PreservesCuts T) (s : Arrow G Ψ (T.obj x)) (f : x ⟶ y) :
    (s.restrict p).push f = (s.push (T.map f)).restrict p :=

  ext (s.src.push_restrict p f) (s.dst.push_restrict p f)
    (by simp [push, restrict])

lemma head_restrict (p : PreservesCuts T) (s : Arrow G Ψ (T.obj x)) :
    (s.restrict p).head = s.head := by
  simp [restrict, head, Hom.head]

lemma restrict_bijective (p : PreservesSlots T) :
    Function.Bijective (restrict (G := G) (Ψ := Ψ) (x := x) p.toPreservesCuts) := by
  constructor
  · rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ e
    obtain rfl : a = a' := (Section.restrict_bijective p).injective (congrArg src e)
    obtain rfl : b = b' := (Section.restrict_bijective p).injective (congrArg dst e)
    have eq : s.restrict p.toPreservesCuts = s'.restrict p.toPreservesCuts :=
      eq_of_heq (mk.inj e).2.2
    rw [(Hom.restrict_bijective p).injective eq]
  · rintro ⟨a, b, s⟩
    obtain ⟨a, rfl⟩ := (Section.restrict_bijective p).surjective a
    obtain ⟨b, rfl⟩ := (Section.restrict_bijective p).surjective b
    obtain ⟨s, rfl⟩ := (Hom.restrict_bijective p).surjective s
    exact ⟨⟨a, b, s⟩, rfl⟩

end Arrow

namespace SplitSystemMap

variable {g : TensorSegal F Φ} (h : TensorSegal G Ψ)
  (p : PreservesSlots T)
  (f : SplitSystemMap r (𝟭 J) g (h.restrict p.toPreservesCuts))

private def extendSection {x : J} (t : Section F Φ x) : Section G Ψ (T.obj x) :=
  Extension.inflate p (f.castLiftedObject t)

private def extendArrow {x : J} (s : Arrow F Φ x) : Arrow G Ψ (T.obj x) :=
  ((Arrow.restrict_bijective p).surjective (f.castLiftedArrow s)).choose

private lemma restrict_extendSection {x : J} (t : Section F Φ x) :
    (extendSection h p f t).restrict p.toPreservesCuts = f.castLiftedObject t :=
  Extension.restrict_inflate ..

private lemma restrict_extendArrow {x : J} (s : Arrow F Φ x) :
    (extendArrow h p f s).restrict p.toPreservesCuts = f.castLiftedArrow s :=
  ((Arrow.restrict_bijective p).surjective _).choose_spec

def inflate : SplitSystemMap r T g h where
  preservesSlots := p
  app := f.app
  natural e := f.natural e
  castLiftedObject := extendSection h p f
  castLiftedArrow := extendArrow h p f
  pair := f.pair
  split e := f.split e
  tensor a b := f.tensor a b

  cast_push t k := by
    apply (Section.restrict_bijective p).injective
    rw [restrict_extendSection h]
    exact (f.cast_push t k).trans
      ((congrArg (Section.push · k) (restrict_extendSection h p f t).symm).trans
        (Section.push_restrict _ _ _))
  cast_objectVal t := by
    change (extendSection h p f t).head = _
    rw [← Section.head_restrict p.toPreservesCuts, restrict_extendSection h]
    exact f.cast_objectVal _
  cast_src s := by
    apply (Section.restrict_bijective p).injective
    rw [restrict_extendSection h]
    exact (congrArg Arrow.src (restrict_extendArrow h p f s)).trans (f.cast_src _)
  cast_dst s := by
    apply (Section.restrict_bijective p).injective
    rw [restrict_extendSection h]
    exact (congrArg Arrow.dst (restrict_extendArrow h p f s)).trans (f.cast_dst _)

  cast_send s k := by
    apply (Arrow.restrict_bijective p).injective
    rw [restrict_extendArrow h]
    exact (f.cast_send s k).trans
      ((congrArg (Arrow.push · k) (restrict_extendArrow h p f s).symm).trans
        (Arrow.push_restrict _ _ _))
  cast_arrowVal s := by
    change (extendArrow h p f s).head = _
    rw [← Arrow.head_restrict p.toPreservesCuts, restrict_extendArrow h]
    exact f.cast_arrowVal s
  splitIso t k c := by
    change ((extendSection h p f t).restrict p.toPreservesCuts).splitIso k c = _
    rw [restrict_extendSection h]
    exact f.splitIso t k c

end SplitSystemMap

end CoherentSections

end

end OAI.CategoryTheory.DG

/-! ## Travel comparison -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' v₁ v₂ v₃ u u' u'' u₁ u₂ u₃

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open MonoidalCategory BarGluing

variable
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {Φ : C ⥤ DG.DGCat} [Φ.LaxBraided]
  {Ψ : D ⥤ DG.DGCat} [Ψ.LaxBraided]

  {r : Bool}

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {F : SplitDiagram J C}

section
variable {H : D ⥤ C} [H.LaxBraided] {G : SplitDiagram J D}

structure LaxMap (H : D ⥤ C) [H.LaxBraided] (F : SplitDiagram J C) (G : SplitDiagram J D) where
  edge (x : J) : F.obj x ⟶ H.obj (G.obj x)
  natural {x y : J} {f : x ⟶ y} (h : Active f) :
    RespectsMap (edge x) (edge y) (F.map h) (G.map h)
  blank {x : J} (e : IsEmpty (Slot x)) :
    RespectsMap (edge x) (LaxMonoidal.ε H) (F.unit e).hom (G.unit e).hom
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    RespectsMap (edge x) (laxTensor (edge a) (edge b)) (F.split c) (G.split c)

namespace LaxMap

open LaxMonoidal OplaxMonoidal

@[simps] def ofHom {H : D ⥤ C} [H.Braided]
    (u : F ⟶ (SplitDiagram.post J H).obj G) :
    LaxMap H F G where
  edge := u.app
  natural h := u.natural h
  blank e := by
    have k := u.unit e
    rw [SplitDiagram.post_obj_unit] at k
    rw [RespectsMap, ← k, assoc, assoc, Monoidal.η_ε, comp_id]
  split c := by
    have k := u.split c
    rw [SplitDiagram.post_obj_split] at k
    rw [RespectsMap, laxTensor, ← assoc]
    erw [← k, assoc, assoc, Monoidal.δ_μ, comp_id]

variable (u : LaxMap H F G) (B : MonoidalComparison Φ Ψ H r)
  {x y : J}

@[simps] def send (t : Section F Φ x) : Section G Ψ x where
  val {y} f := B.val (u.edge y) (t.val f)
  splitIso f c := B.mapIso (laxTensor (u.edge _) (u.edge _)) (t.splitIso f c)
  map_active f h := by rw [t.map_active f h,B.val_natural (u.natural h)]
  blank f e := by rw [← B.val_natural (u.blank e),t.blank,B.val_unit]
  invertible f c := ((t.invertible f c).pushforward _).orient _
  src f c := by
    rw [MonoidalComparison.mapIso, orientIso_src _ ((t.invertible f c).pushforward _),
        BundledGrassmannHom.map_src, t.src]
    exact B.val_natural (u.split c) _
  dst f c := by
    rw [MonoidalComparison.mapIso, orientIso_dst _ ((t.invertible f c).pushforward _),
        BundledGrassmannHom.map_dst, t.dst]
    exact B.val_tensorObj ..

  splitIso_active f c c' hg hl hr el er := by
    rw [t.splitIso_active f c c' hg hl hr el er]
    exact B.orientIso_natural ((u.natural hl).tensor (u.natural hr)) (t.invertible _ _)
  trivialize f c e := by
    rw [t.trivialize f c e, B.orientIso_one', B.val_natural (u.split c)]
  flip f c := by
    rw [t.flip]
    exact B.orientIso_natural (RespectsMap.flip _ _) (t.invertible _ _)
  coassoc := by
    intro y a b c ab bc i j p q r s l h f d e m n e₁ e₂ e₃
    have left := B.orientIso_splitLeft (u.edge c) (u.split d)
      (t.invertible f m) (t.invertible (f ≫ i) d) (t.dst f m) (t.src _ _)
    have right := B.orientIso_splitRight (u.edge a) (u.split e)
      (t.invertible f n) (t.invertible (f ≫ j) e) (t.dst f n) (t.src _ _)
    exact left.symm.trans
      ((congrArg (B.mapIso _) (t.coassoc f d e m n e₁ e₂ e₃)).trans right)

variable {t t' : Section F Φ x}

@[simps] def move (s : CoherentSections.Hom t t') :
    CoherentSections.Hom (u.send B (chooseDirection r t t'))
      (u.send B (chooseDirection r t' t)) where
  component {y} f := B.mapArrow (u.edge y) (s.component f)
  src f := by
    rw [MonoidalComparison.mapArrow, orientArrow_src, BundledGrassmannHom.map_src,
        BundledGrassmannHom.map_dst, s.src, s.dst]
    cases r <;> rfl
  dst f := by
    rw [MonoidalComparison.mapArrow, orientArrow_dst, BundledGrassmannHom.map_src,
        BundledGrassmannHom.map_dst, s.src, s.dst]
    cases r <;> rfl
  natural f h := by rw [s.natural f h,B.mapArrow_natural (u.natural h)]
  blank f e := by
    rw [MonoidalComparison.mapArrow, s.blank f e, BundledGrassmannHom.map_one, orientArrow_one,
        send_val,
      Component.blank_eq (T := t) (U := chooseDirection r t t') e]
  square := by
    intro y a b p q f c
    have d : CommSquare (t.splitIso f c) (t'.splitIso f c)
        ((s.component f).map (Φ.map (F.split c)))
        (tensorArrow Φ (s.component (f ≫ p)) (s.component (f ≫ q))) := by
      refine ⟨?_, ?_, ?_, ?_, s.square f c⟩
      · rw [BundledGrassmannHom.map_src, s.src, t.src]
      · rw [BundledGrassmannHom.map_dst, s.dst, t'.src]
      · rw [tensorArrow_src, s.src, s.src, t.dst]
      · rw [tensorArrow_dst, s.dst, s.dst, t'.dst]
    rw [← B.mapArrow_natural (u.split c), ← B.mapArrow_tensorArrow]
    have w := (d.pushforward (B.map (laxTensor (u.edge a) (u.edge b)))).orient r
      ((t.invertible f c).pushforward _) ((t'.invertible f c).pushforward _)
    cases r <;> exact w.w

def splitSystemMap (g : TensorSegal F Φ) (h : TensorSegal G Ψ) :
    SplitSystemMap r (𝟭 J) g h where
  preservesSlots := PreservesSlots.id _
  app x := B.map (u.edge x)
  natural k := B.map_natural (u.natural k)
  castLiftedObject := u.send B
  cast_push _ _ := rfl
  cast_objectVal _ := rfl
  castLiftedArrow s := Arrow.mk _ _ (u.move B s.hom)
  cast_src _ := rfl
  cast_dst _ := rfl
  cast_send _ _ := by cases r <;> rfl
  cast_arrowVal _ := rfl
  pair a b := B.map (laxTensor (u.edge a) (u.edge b))
  split c := B.map_natural (u.split c)
  tensor _ _ := B.map_pair ..
  splitIso _ _ _ := rfl

end LaxMap
end

variable {K : Type u'} [Category.{v'} K] [HasProjections K]
  {T : J ⥤ K} {G : SplitDiagram K D}

variable
    {H : D ⥤ C} [H.Braided]
    (p : PreservesSlots T)
    (u : F ⟶ (SplitDiagram.post J H).obj (p.pullObj G))
    (α : H ⋙ Φ ⟶ Ψ ⋙ variance r) [α.IsMonoidal]
    (g : TensorSegal F Φ) (h : TensorSegal G Ψ)

def inducedMap :
    SplitSystemMap r T g h :=
  SplitSystemMap.inflate h p ((LaxMap.ofHom u).splitSystemMap ⟨α, inferInstance⟩ g
      (h.restrict p.toPreservesCuts))

lemma inducedMap_app (x : J) :
    (inducedMap p u α g h).app x = Φ.map (u.app x) ≫ α.app _ := rfl

end CoherentSections

end

end OAI.CategoryTheory.DG
