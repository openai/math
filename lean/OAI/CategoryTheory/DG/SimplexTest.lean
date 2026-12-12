import OAI.CategoryTheory.DG.AsphericCovers
import OAI.Topology.Prism

/-!
The simplex category tests homotopy finality and total equivalence for diagrams on prisms.
-/

/-!
## Simplex testing

The diagonal `Δᵒᵖ` tests total spaces of discrete diagrams indexed by products of simplex
and prism categories (opposite).
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits SimplicialHomotopy

local notation "Bop" => SimplexCategoryᵒᵖ

variable {I J : Type} [SmallCategory I] [SmallCategory J]

lemma resolves_simplex_iff {X Y : SmallSSet} (f : X ⟶ Y) :
    Resolves f ↔ WeakEq f :=
  hocolimEquiv_ho_iff_diagonal (whiskerRight f discreteSSet)

namespace HomotopyFinal

lemma resolves_iff {u : I ⥤ J} (hu : HomotopyFinal u) {X Y : J ⥤ Type} (f : X ⟶ Y) :
    Resolves (whiskerLeft u f) ↔ Resolves f := by
  have m (Z : J ⥤ Type) : DiscreteHocolimEquiv u (𝟙 (u ⋙ Z)) :=
    DiscreteHocolimEquiv.of_preservesHocolim _ (hu.preservesHocolim _)
  exact ((m Y).before_iff (𝟭 I) (whiskerLeft u f)).symm.trans ((m X).then_iff (𝟭 J) f)

lemma test {u : Bop ⥤ I} (hu : HomotopyFinal u) {X Y : I ⥤ Type} (f : X ⟶ Y) :
    Resolves f ↔ WeakEq (C := SmallSSet) (whiskerLeft u f) :=
  (hu.resolves_iff f).symm.trans (resolves_simplex_iff _)

end HomotopyFinal

/-- The category of elements of a simplicial set (with our variance). -/
lemma aspheric_elements_iff (X : SmallSSet) :
    Aspheric X.Elements ↔ WeakEq (terminal.from X) := by
  have h : Aspheric (⊤_ SmallSSet).Elements := by
    let (n : Bop) : Unique ((⊤_ SmallSSet).obj n) := Types.isTerminalEquivUnique _
      (IsTerminal.isTerminalObj ((evaluation _ _).obj n) _ terminalIsTerminal)
    apply Aspheric.isInitial (i := (⊤_ SmallSSet).elementsMk (⊥_ Bop) default)
    refine IsInitial.ofUniqueHom (fun x => ⟨initial.to x.1, Subsingleton.elim ..⟩) ?_
    exact fun _ _ => CategoryTheory.Functor.Elements.Hom.ext (initial.hom_ext ..)
  rw [← resolves_simplex_iff, resolves_iff]
  exact ⟨fun hx => hx.nerveMap_weakEq h _, fun w => (aspheric_iff w).mpr h⟩

private def commaElements (u : I ⥤ J) (j : J) :
    StructuredArrow j u ≌ (u ⋙ coyoneda.obj (Opposite.op j)).Elements where
  functor := {
    obj := fun x => (u ⋙ coyoneda.obj (Opposite.op j)).elementsMk x.right x.hom
    map := fun f => ⟨f.right, StructuredArrow.w f⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  inverse := {
    obj := fun x => StructuredArrow.mk x.2
    map := fun f => StructuredArrow.homMk f.1 f.2
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

def simplicialCorepresentable (u : Bop ⥤ I) (i : I) : SmallSSet :=
  u ⋙ coyoneda.obj (Opposite.op i)

lemma homotopyFinal_simplex_iff (u : Bop ⥤ I) :
    HomotopyFinal u ↔ ∀ i, WeakEq (terminal.from (simplicialCorepresentable u i)) :=
  forall_congr' fun i => (aspheric_iff_of_equivalence (commaElements u i)).trans
    (aspheric_elements_iff (simplicialCorepresentable u i))

open CartesianMonoidalCategory in
lemma HomotopyFinal.pair {u : Bop ⥤ I} {v : Bop ⥤ J} (hu : HomotopyFinal u) (hv : HomotopyFinal v) :
    HomotopyFinal (u.prod' v) := by
  rw [homotopyFinal_simplex_iff] at *
  rintro ⟨i, j⟩
  rw [terminal.hom_ext (terminal.from (simplicialCorepresentable _ _))
    (fst (simplicialCorepresentable u i) (simplicialCorepresentable v j) ≫ terminal.from _)]
  exact (weakEq_fst _ (hv _)).comp (hu _)

namespace PrismTest

open SSet MonoidalCategory Simplicial

private def intervalCoordinate : Topology.Prism.simplexFunctor.obj ⦋1⦌ ⟶ Topology.Prism.interval :=
  ⟨fun x => ⟨x.val 1, Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex x.prop 1⟩,
   .affine (Topology.AffinePlot.simplexCell _) (LinearMap.proj 1).toAffineMap (fun _ => rfl)⟩

def timeCoordinate {n : Bop} (t : (Δ[1] : SmallSSet).obj n) :
    Topology.Prism.simplexFunctor.obj n.unop ⟶ Topology.Prism.interval :=
  Topology.Prism.simplexFunctor.map (SSet.stdSimplex.objEquiv t) ≫ intervalCoordinate

lemma timeCoordinate_natural {m n : Bop} (f : m ⟶ n) (t : (Δ[1] : SmallSSet).obj m) :
    timeCoordinate ((Δ[1] : SmallSSet).map f t) = Topology.Prism.simplexFunctor.map f.unop ≫
      timeCoordinate t :=
  congrArg (· ≫ intervalCoordinate) (Topology.Prism.simplexFunctor.map_comp f.unop _)

private lemma constant (m n : SimplexCategory) (j : Fin (n.len+1))
    (x : Topology.AffinePlot.standardSimplex m) :
    Topology.Prism.simplexFunctor.map (SimplexCategory.const m n j) x =
      OAI.Analysis.FunctionSimplex.stdSimplex.vertex j := by
  let a := SimplexCategory.const m ⦋0⦌ 0
  let b := SimplexCategory.const ⦋0⦌ n j
  change Topology.Prism.simplexFunctor.map (a ≫ b) x = _
  rw [Topology.Prism.simplexFunctor.map_comp, ConcreteCategory.comp_apply,
    Topology.AffinePlot.dim0 (Topology.Prism.simplexFunctor.map a x) (OAI.Analysis.FunctionSimplex.stdSimplex.vertex 0)]
  exact OAI.Analysis.FunctionSimplex.stdSimplex.map_vertex b 0

lemma timeCoordinate_zero {X : SmallSSet} {n : Bop} (z : X.obj n) :
    timeCoordinate (((ι₀ : X ⟶ _).app n z).2) = Topology.Prism.const _ 0 := by
  apply Topology.Prism.ext
  intro x
  change intervalCoordinate (Topology.Prism.simplexFunctor.map (SimplexCategory.const _ _ 0) x) = 0
  rw [constant]
  apply Subtype.ext
  rfl

lemma timeCoordinate_one {X : SmallSSet} {n : Bop} (z : X.obj n) :
    timeCoordinate (((ι₁ : X ⟶ _).app n z).2) = Topology.Prism.const _ 1 := by
  apply Topology.Prism.ext
  intro x
  change intervalCoordinate (Topology.Prism.simplexFunctor.map (SimplexCategory.const _ _ 1) x) = 1
  rw [constant]
  apply Subtype.ext
  rfl

abbrev space (P : Topology.Prism) : SmallSSet :=
  simplicialCorepresentable Topology.Prism.simplexFunctor.op (Opposite.op P)

private def contract (P : Topology.Prism) : space P ⊗ Δ[1] ⟶ space P where
  app n := ↾fun z =>
    (Topology.Prism.interpolationMap z.1.unop (Topology.Prism.const _ P.point) (timeCoordinate z.2)).op
  naturality m n f := by
    ext z
    change (Topology.Prism.interpolationMap (Topology.Prism.simplexFunctor.map f.unop ≫ z.1.unop)
        (Topology.Prism.const _ P.point)
      (timeCoordinate ((Δ[1] : SmallSSet).map f z.2))).op = _
    rw [timeCoordinate_natural]
    rfl

lemma space_weakEq (P : Topology.Prism) : WeakEq (terminal.from (space P)) := by
  let X := space P
  let c : ⊤_ SmallSSet ⟶ X := {
    app := fun _ => ↾fun _ => (Topology.Prism.const _ P.point).op
    naturality := fun _ _ _ => rfl }
  refine sat _ ⟨ho c, ?_, ?_⟩
  · rw [← ho_comp, ← ho_id]
    symm
    refine ho_homotopy (homotopy (contract P) ?_ ?_)
    · ext n z
      change (Topology.Prism.interpolationMap z.unop (Topology.Prism.const _ P.point)
        (timeCoordinate (((ι₀ : X ⟶ _).app n z).2))).op = z
      rw [timeCoordinate_zero]
      exact congrArg Quiver.Hom.op (Topology.Prism.ext fun x => Topology.Prism.interpolation_zero
          (z.unop x) _)
    · ext n z
      change (Topology.Prism.interpolationMap z.unop (Topology.Prism.const _ P.point)
        (timeCoordinate (((ι₁ : X ⟶ _).app n z).2))).op = (Topology.Prism.const _ P.point).op
      rw [timeCoordinate_one]
      exact congrArg Quiver.Hom.op (Topology.Prism.ext fun x => Topology.Prism.interpolation_one
          (z.unop x) _)
  · rw [← ho_comp, ← ho_id]
    exact congrArg ho (terminal.hom_ext ..)

end PrismTest

lemma homotopyFinal_prism : HomotopyFinal Topology.Prism.simplexFunctor.op :=
  (homotopyFinal_simplex_iff _).mpr (fun P => PrismTest.space_weakEq P.unop)

lemma homotopyFinal_prism_pair : HomotopyFinal ((𝟭 _).prod' Topology.Prism.simplexFunctor.op) :=
  HomotopyFinal.pair (.right_adjoint (𝟭 _)) homotopyFinal_prism

/-- Diagonal test also when source and target diagrams have different shapes. -/
lemma HomotopyFinal.test_over {w : Bop ⥤ I} (hw : HomotopyFinal w) (u : I ⥤ J)
    (hu : HomotopyFinal (w ⋙ u))
    {X : I ⥤ Type} {Y : J ⥤ Type} (f : X ⟶ u ⋙ Y) :
    DiscreteHocolimEquiv u f ↔ WeakEq (C := SmallSSet) (whiskerLeft w f) := by
  have m : DiscreteHocolimEquiv w (𝟙 (w ⋙ X)) :=
    DiscreteHocolimEquiv.of_preservesHocolim _ (hw.preservesHocolim _)
  have n : DiscreteHocolimEquiv (w ⋙ u) (𝟙 ((w ⋙ u) ⋙ Y)) :=
    DiscreteHocolimEquiv.of_preservesHocolim _ (hu.preservesHocolim _)
  exact ((m.then_iff u f).symm.trans (n.before_iff (𝟭 _) (whiskerLeft w f))).trans
    (resolves_simplex_iff (whiskerLeft w f))

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits

local notation "Bop" => SimplexCategoryᵒᵖ

namespace SimplicialHomotopy

section
variable {I : Type} [SmallCategory I] [IsFiltered I]

private def preColimit {X Y : I ⥤ Type} (f : X ⟶ Y)
    (inj : ∀ i, Function.Injective (f.app i))
    (reach : ∀ i (y : Y.obj i), ∃ (j : I) (g : i ⟶ j) (x : X.obj j),
      f.app j x = Y.map g y)
    {c : Cocone Y} (h : IsColimit c) :
    IsColimit ((Cocone.precompose f).obj c) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro z
    obtain ⟨i, y, rfl⟩ := Types.jointly_surjective_of_isColimit h z
    obtain ⟨j, g, x, e⟩ := reach i y
    refine ⟨j, x, ?_⟩
    change c.ι.app i y = c.ι.app j (f.app j x)
    rw [e]
    exact (ConcreteCategory.congr_hom (c.w g) y).symm

  · intro i x y e
    obtain ⟨j, g, k⟩ := (Types.FilteredColimit.isColimit_eq_iff' h
      (f.app i x) (f.app i y)).mp e
    exact ⟨j, g, inj _ (by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, k])⟩

private def preColimitSS {X Y : I ⥤ SmallSSet} (f : X ⟶ Y)
    (inj : ∀ i n, Function.Injective ((f.app i).app n))
    (reach : ∀ i n (y : (Y.obj i).obj n), ∃ (j : I) (g : i ⟶ j) (x : (X.obj j).obj n),
      (f.app j).app n x = (Y.map g).app n y)
    {c : Cocone Y} (h : IsColimit c) :
    IsColimit ((Cocone.precompose f).obj c) :=
  evaluationJointlyReflectsColimits _ fun n =>
    preColimit (whiskerRight f ((evaluation Bop _).obj n))
      (fun i => inj i n) (fun i => reach i n) (isColimitOfPreserves _ h)

end

lemma weakEq_seq {X : ℕ ⥤ SmallSSet} {c : Cocone X} (h : IsColimit c)
    (step : ∀ n, WeakEq (X.map (homOfLE (Nat.le_succ n)))) :
    WeakEq (c.ι.app 0) := by
  let p : (const ℕ).obj (X.obj 0) ⟶ X := {
    app := fun n => X.map (homOfLE (Nat.zero_le _))
    naturality := fun _ _ _ => (id_comp _).trans (X.map_comp _ _)
  }

  refine weakEq_filtered.condition _ _ _ _
    (isColimitConstCocone _ _) h p ?_ _ ?_
  · intro n
    change WeakEq (X.map (homOfLE (Nat.zero_le n)))
    induction n with
    | zero => erw [X.map_id 0]; exact WeakEq.id _
    | succ n ih =>
      erw [X.map_comp (homOfLE (Nat.zero_le n)) (homOfLE (Nat.le_succ n))]
      exact ih.comp (step n)
  · intro n
    exact (id_comp _).trans (c.w _).symm

lemma seq_weakEq_of_interleave {X Y : ℕ ⥤ SmallSSet} (f : X ⟶ Y)
    (hx : ∀ n, WeakEq (X.map (homOfLE (Nat.le_succ n))))
    (hy : ∀ n, WeakEq (Y.map (homOfLE (Nat.le_succ n))))
    (inj : ∀ i n, Function.Injective ((f.app i).app n))
    (reach : ∀ i n (y : (Y.obj i).obj n), ∃ (j : ℕ) (g : i ⟶ j) (x : (X.obj j).obj n),
      (f.app j).app n x = (Y.map g).app n y) :
    WeakEq (f.app 0) :=
  ((weakEq_seq (colimit.isColimit Y) hy).left).mp
    (weakEq_seq (preColimitSS f inj reach (colimit.isColimit Y)) hx)

variable {X Y : SmallSSet}

private abbrev seq (t : Y ⟶ Y) : ℕ ⥤ SmallSSet :=
  ofSequence (X := fun _ => Y) (fun _ => t)

private lemma seq_act (t : Y ⟶ Y) (n : Bop) (y : Y.obj n) (i k : ℕ) :
    ((seq t).map (homOfLE (Nat.le_add_right i k))).app n y =
      (t.app n)^[k] y := by
  induction k with
  | zero => erw [(seq t).map_id i]; rfl
  | succ k ih =>
    erw [(seq t).map_comp (homOfLE (Nat.le_add_right i k))
        (homOfLE (Nat.le_succ (i+k))),
      ofSequence_map_homOfLE_succ, NatTrans.comp_app, ConcreteCategory.comp_apply, ih]
    exact (Function.iterate_succ_apply' _ _ _).symm

lemma repeated_WeakEq (f : X ⟶ Y) {s : X ⟶ X} {t : Y ⟶ Y}
    (hs : WeakEq s) (ht : WeakEq t) (comm : s ≫ f = f ≫ t)
    (inj : ∀ n, Function.Injective (f.app n))
    (reach : ∀ n (y : Y.obj n), ∃ k : ℕ, (t.app n)^[k] y ∈ Set.range (f.app n)) :
    WeakEq f := by
  let φ : seq s ⟶ seq t :=
    NatTrans.ofSequence (fun _ => f) (by
      intro n
      erw [ofSequence_map_homOfLE_succ, ofSequence_map_homOfLE_succ]
      exact comm)
  refine seq_weakEq_of_interleave φ ?_ ?_ (fun _ => inj) ?_
  · intro n
    erw [ofSequence_map_homOfLE_succ]
    exact hs
  · intro n
    erw [ofSequence_map_homOfLE_succ]
    exact ht
  · intro i n y
    obtain ⟨k, x, h⟩ := reach n y
    exact ⟨_, _, x, h.trans (seq_act t n y i k).symm⟩

end SimplicialHomotopy

section

universe w z

variable {C : Type z} [Category.{w} C] [Relative C] [ExtendsLeft C] [PointwiseConservative C]
variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {X Y : I × J ⥤ C}

lemma HocolimEquiv.rows (f : DerivedHom X Y)
    (h : ∀ i, HocolimEquiv (Y := Prod.sectR i J ⋙ Y) (𝟭 J) (res (Prod.sectR i J) f)) :
    HocolimEquiv (Y := Y) (𝟭 _) f := by
  obtain ⟨Z, g, hg⟩ := lan_exists (CategoryTheory.Prod.fst I J) Y
  apply (hg.hocolimEquiv.before_iff (𝟭 _) f).mp
  rw [res_id]
  apply IsLan.hocolimEquiv
  apply (lan_fst_iff (f ≫ g)).mpr
  intro i
  erw [HoAction.comp, assoc]
  have k := (h i).cocone ((lan_fst_iff g).mp hg i)
  rwa [res_id] at k

lemma Resolves.rows {X Y : I × J ⥤ Type} (f : X ⟶ Y)
    (h : ∀ i, Resolves (whiskerLeft (Prod.sectR i J) f)) :
    Resolves f := by
  unfold Resolves DiscreteHocolimEquiv
  refine HocolimEquiv.rows _ fun i => ?_
  rw [res_ho]
  exact h i

end

lemma Resolves.interleave {I : Type} [SmallCategory I] {p : Bop ⥤ I}
    (hp : HomotopyFinal p)
    {X Y : I ⥤ Type} (f : X ⟶ Y) {s : X ⟶ X} {t : Y ⟶ Y}
    (hs : Resolves s) (ht : Resolves t) (comm : s ≫ f = f ≫ t)
    (inj : ∀ i, Function.Injective (f.app i))
    (reach : ∀ i (y : Y.obj i), ∃ k : ℕ, (t.app i)^[k] y ∈ Set.range (f.app i)) :
    Resolves f :=
  (hp.test f).mpr (SimplicialHomotopy.repeated_WeakEq _
    ((hp.test s).mp hs) ((hp.test t).mp ht)
    (congrArg (whiskerLeft p) comm)
    (fun n => inj (p.obj n)) (fun n => reach (p.obj n)))

end

end OAI.CategoryTheory.DG
