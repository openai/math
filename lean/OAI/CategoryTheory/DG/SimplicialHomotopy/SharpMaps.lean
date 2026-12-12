import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import OAI.CategoryTheory.DG.SimplicialBar

/-!
We test when pullback along a simplicial map preserves weak equivalences and apply the test to the
bar projection.
-/

/-! Sharp maps (`SharpMap`) in `SmallSSet`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

open MonoidalCategory CartesianMonoidalCategory
open SSet Simplicial SSet.modelCategoryQuillen
open HomotopicalAlgebra
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

variable {B E : SmallSSet}

variable {T P : SmallSSet}

def SharpMap (e : E ⟶ B) : Prop :=
  ∀ ⦃T P : SmallSSet⦄ ⦃b : T ⟶ B⦄ ⦃p : P ⟶ T⦄ ⦃f : P ⟶ E⦄,
    IsPullback f p e b →
    ∀ ⦃T' P' : SmallSSet⦄ ⦃b' : T' ⟶ T⦄ ⦃p' : P' ⟶ T'⦄ ⦃f' : P' ⟶ P⦄,
      IsPullback f' p' p b' → WeakEq b' → WeakEq f'

theorem SharpMap.lift {e : E ⟶ B} (h : SharpMap e) {f : P ⟶ E} {p : P ⟶ T} {b : T ⟶ B}
    (sq : IsPullback f p e b) : WeakEq b → WeakEq f :=
  h (show IsPullback (𝟙 E) e e (𝟙 B) from .of_horiz_isIso ⟨by simp⟩) sq

theorem SharpMap.pull {e : E ⟶ B} (h : SharpMap e) {f : P ⟶ E} {p : P ⟶ T} {b : T ⟶ B}
    (sq : IsPullback f p e b) : SharpMap p :=
  fun _ _ _ _ _ s => h (s.paste_horiz sq)

theorem SharpMap.fibration (e : E ⟶ B) [he : Fibration e] : SharpMap e := by
  intro _ _ _ p _ s _ _ _ _ _ t h
  have : Fibration p := ⟨MorphismProperty.of_isPullback s he.1⟩
  exact right_proper t h

attribute [local instance] Over.cartesianMonoidalCategory

theorem pull_tensor (X : Over B) {T U : Over B} (g : T ⟶ U) :
    IsPullback (X ◁ g).left (pullback.snd X.hom T.hom) (pullback.snd X.hom U.hom) g.left := by
  refine .of_right ?_ (Over.whiskerLeft_left_snd g) (.of_hasPullback X.hom U.hom)
  rw [Over.whiskerLeft_left_fst, g.w]
  exact .of_hasPullback _ _

theorem tensor_pull {X Y : Over B} (f : X ⟶ Y) (T : Over B) :
    IsPullback (f ▷ T).left (pullback.fst X.hom T.hom) (pullback.fst Y.hom T.hom) f.left := by
  refine .of_right ?_ (Over.whiskerRight_left_fst f) (.flip (.of_hasPullback Y.hom T.hom))
  rw [Over.whiskerRight_left_snd, f.w]
  exact .flip (.of_hasPullback _ _)

theorem sharpMap_iff (X : Over B) :
    SharpMap X.hom ↔ ∀ ⦃T U : Over B⦄ (g : T ⟶ U), WeakEq g.left → WeakEq (X ◁ g).left := by
  refine ⟨fun h _ _ g => h (.of_hasPullback ..) (pull_tensor X g), ?_⟩
  intro h _ _ b _ _ s _ _ b' _ f' t w
  let g : Over.mk (b' ≫ b) ⟶ Over.mk b := Over.homMk b' rfl
  have eqn : f' ≫ s.isoPullback.hom =
      (t.paste_horiz s).isoPullback.hom ≫ (X ◁ g).left := by
    apply pullback.hom_ext
    · erw [assoc, assoc, Over.whiskerLeft_left_fst (R := X) g,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst]
    · erw [assoc, assoc, Over.whiskerLeft_left_snd (R := X) g, s.isoPullback_hom_snd,
        ← assoc, IsPullback.isoPullback_hom_snd]
      exact t.w
  apply (WeakEq.iso s.isoPullback.hom).left.mp
  rw [eqn]
  exact (WeakEq.iso _).comp (h g w)

def OverWeakEq {X Y : Over B} (f : X ⟶ Y) : Prop :=
  ∀ T : Over B, WeakEq (f ▷ T).left

theorem OverWeakEq.sharpMap_iff {X Y : Over B} {f : X ⟶ Y} (hf : OverWeakEq f) :
    SharpMap X.hom ↔ SharpMap Y.hom := by
  rw [SimplicialHomotopy.sharpMap_iff, SimplicialHomotopy.sharpMap_iff]
  refine forall_congr' fun T => forall_congr' fun U => forall_congr' fun g =>
    imp_congr_right fun _ => ?_
  rw [← (hf T).right, ← Over.comp_left, ← whisker_exchange, Over.comp_left, (hf U).left]

variable {X Y : Over B} {f : X ⟶ Y}

theorem SharpMap.overWeakEq (x : SharpMap X.hom) (y : SharpMap Y.hom) (w : WeakEq f.left) :
    OverWeakEq f := by
  intro T
  let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) T.hom
  let U := Over.mk d.p
  let g : T ⟶ U := Over.homMk d.i d.fac
  apply ((sharpMap_iff _).mp y g d.hi.2).left.mp
  rw [← Over.comp_left, ← whisker_exchange, Over.comp_left]
  refine ((sharpMap_iff _).mp x g d.hi.2).comp ?_
  have : Fibration U.hom := ⟨d.hp⟩
  exact (SharpMap.fibration U.hom) (.flip (.of_hasPullback ..)) (tensor_pull f U) w

theorem over_tensor_iff (f : X ⟶ Y) (b : T ⟶ B)
    {a : P ⟶ X.left} {p : P ⟶ T} (s : IsPullback a p X.hom b)
    {Q : SmallSSet} {c : Q ⟶ Y.left} {q : Q ⟶ T} (t : IsPullback c q Y.hom b)
    (h : P ⟶ Q) (hc : h ≫ c = a ≫ f.left) (hq : h ≫ q = p) :
    WeakEq (f ▷ Over.mk b).left ↔ WeakEq h := by
  have eqn : h ≫ t.isoPullback.hom = s.isoPullback.hom ≫ (f ▷ Over.mk b).left := by
    apply pullback.hom_ext
    · erw [assoc, assoc, Over.whiskerRight_left_fst (R := Over.mk b) f, t.isoPullback_hom_fst,
        ← assoc, s.isoPullback_hom_fst, hc]
    · erw [assoc, assoc, Over.whiskerRight_left_snd (R := Over.mk b) f, t.isoPullback_hom_snd,
        s.isoPullback_hom_snd, hq]
  rw [← (WeakEq.iso t.isoPullback.hom).left, eqn, (WeakEq.iso s.isoPullback.hom).right]

theorem SharpMap.cube {e : E ⟶ B} {E' T' B' P' : SmallSSet} {e' : E' ⟶ B'}
    (x : SharpMap e) (y : SharpMap e')
    {a : P ⟶ E} {p : P ⟶ T} {b : T ⟶ B} (s : IsPullback a p e b)
    {a' : P' ⟶ E'} {p' : P' ⟶ T'} {b' : T' ⟶ B'} (s' : IsPullback a' p' e' b')
    (f : E ⟶ E') (t : T ⟶ T') (g : B ⟶ B')
    (w : f ≫ e' = e ≫ g) (v : t ≫ b' = b ≫ g)
    (h : P ⟶ P') (ha : h ≫ a' = a ≫ f) (hp : h ≫ p' = p ≫ t)
    (wf : WeakEq f) (wt : WeakEq t) (wg : WeakEq g) : WeakEq h := by
  have S := IsPullback.of_hasPullback e' g
  have U := IsPullback.of_hasPullback p' t
  let F : Over.mk e ⟶ Over.mk (pullback.snd e' g) :=
    Over.homMk (pullback.lift f e w) (pullback.lift_snd ..)
  have hF : OverWeakEq F := by
    refine SharpMap.overWeakEq x (y.pull S) ?_
    change WeakEq (pullback.lift f e w)
    apply (y.lift S wg).left.mp
    rw [pullback.lift_fst]
    exact wf
  have US := U.paste_horiz s'
  rw [v] at US
  have r := US.of_right' S
  have hh : WeakEq (pullback.lift h p hp) := by
    refine (over_tensor_iff F b s r _ ?_ (pullback.lift_snd ..)).mp (hF _)
    change _ = a ≫ pullback.lift f e w
    apply pullback.hom_ext
    · rw [assoc, S.lift_fst, assoc, pullback.lift_fst, ← assoc, pullback.lift_fst, ha]
    · rw [assoc, S.lift_snd, assoc, pullback.lift_snd, ← assoc, pullback.lift_snd, s.w]
  simpa only [pullback.lift_fst] using hh.comp (y s' U wt)

theorem SharpMap.toTerminal (E : SmallSSet) : SharpMap (terminal.from E) := by
  have key : ∀ {P T : SmallSSet} {a : P ⟶ E} {p : P ⟶ T} {b},
      IsPullback a p (terminal.from E) b → WeakEq (CartesianMonoidalCategory.lift a p) := by
    intro P T a p b s
    have : IsIso (CartesianMonoidalCategory.lift a p) := by
      refine ⟨s.lift (fst _ _) (snd _ _) (terminal.hom_ext _ _), s.hom_ext ?_ ?_,
        CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩ <;> simp
    exact WeakEq.iso _
  intro T _ _ p a s _ _ b q f t w
  apply (key s).left.mp
  have eqn : f ≫ CartesianMonoidalCategory.lift a p =
      CartesianMonoidalCategory.lift (f ≫ a) q ≫ E ◁ b := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [t.w]
  rw [eqn]
  exact (key (t.paste_horiz s)).comp (weakEq_whiskerLeft w E)

open MorphismProperty

def overArrow (i : T ⟶ P) (b : P ⟶ B) : Over.mk (i ≫ b) ⟶ Over.mk b :=
  Over.homMk i rfl

theorem hasLiftingProperty_over (i : T ⟶ P) (f : X ⟶ Y)
    (h : ∀ b : P ⟶ B, HasLiftingProperty (overArrow i b) f) :
    HasLiftingProperty i f.left := by
  constructor
  intro u v s
  let a := overArrow i (v ≫ Y.hom)
  let V : Over.mk (v ≫ Y.hom) ⟶ Y := Over.homMk v rfl
  let U : Over.mk (i ≫ v ≫ Y.hom) ⟶ X :=
    Over.homMk u (by rw [← s.w_assoc, f.w]; rfl)
  have S : CommSq U a f V := ⟨by ext1; exact s.w⟩
  have : HasLiftingProperty a f := h _
  exact .mk' ⟨S.lift.left,
    congrArg (Over.forget _).map S.fac_left,
    congrArg (Over.forget _).map S.fac_right⟩

theorem over_left_adjoint (X : Over B) : (tensorLeft X ⋙ Over.forget B).IsLeftAdjoint :=
  letI : MonoidalClosed (Over B) :=
    cartesianClosedOfEquiv (overEquivPresheafCostructuredArrow B).symm
  inferInstance

theorem over_anodyne (L : Over B ⥤ SmallSSet) [L.IsLeftAdjoint]
    (test : ∀ (n : ℕ) (i : Fin (n + 2)) (b : Δ[n+1] ⟶ B),
      anodyneExtensions (L.map (overArrow (horn (n+1) i).ι b)))
    (f : X ⟶ Y) (hf : anodyneExtensions f.left) : anodyneExtensions (L.map f) := by
  let adj := Adjunction.ofIsLeftAdjoint L
  intro _ _ p hp
  rw [adj.hasLiftingProperty_iff]
  have he : fibrations _ (L.rightAdjoint.map p).left := by
    rw [fibrations_eq]
    intro _ _ i hi
    obtain ⟨n, ⟨j⟩⟩ := (iSup_iff _ _).mp hi
    refine hasLiftingProperty_over _ _ fun b => (adj.hasLiftingProperty_iff _ p).mp ?_
    exact test n j b p hp
  have := hf _ he
  exact .over ..

/-- `SharpMap` criterion testing on all horns over the base. -/
theorem SharpMap.of_horns (X : Over B)
    (test : ∀ (n : ℕ) (i : Fin (n + 2)) (b : Δ[n+1] ⟶ B),
      WeakEq (X ◁ overArrow (horn (n+1) i).ι b).left) :
    SharpMap X.hom := by
  let L := tensorLeft X ⋙ Over.forget B
  have : L.IsLeftAdjoint := over_left_adjoint X
  rw [sharpMap_iff]
  intro T U f wf
  change WeakEq (L.map f)
  let d := factorizationData (cofibrations _) (trivialFibrations _) f.left
  let i : T ⟶ Over.mk (d.p ≫ U.hom) := Over.homMk d.i (by
    change _ ≫ d.p ≫ _ = _
    rw [← assoc, d.fac, f.w])
  let p : Over.mk (d.p ≫ U.hom) ⟶ U := Over.homMk d.p rfl
  rw [← show i ≫ p = f by ext1; exact d.fac, L.map_comp]
  apply WeakEq.comp
  · refine ((anodyne_iff _).mp (over_anodyne L ?_ i ?_)).2
    · intro n j b
      apply (anodyne_iff _).mpr
      refine ⟨(pull_tensor X _).mono_fst_of_mono ?_, test n j b⟩
      exact inferInstanceAs (Mono (horn (n+1) j).ι)
    · apply (anodyne_iff _).mpr
      have wp : WeakEq d.p := d.hp.2
      exact ⟨d.hi, wp.left.mp (d.fac.symm ▸ wf)⟩
  · have hp : trivialFibrations _ p.left := d.hp
    exact (of_isPullback (pull_tensor X p).flip hp).2

/-- It suffices after pullback to every simplex of the base. -/
theorem SharpMap.of_simplex (e : E ⟶ B)
    (test : ∀ (n : ℕ) (b : Δ[n] ⟶ B), SharpMap (pullback.snd e b)) :
    SharpMap e :=
  SharpMap.of_horns (Over.mk e) fun n i b =>
    (test _ b).lift (pull_tensor _ _) ((anodyne_iff _).mp
      (anodyneExtensions.horn_ι (n := n+1) i)).2

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

/-! Projection from the bar construction to the nerve. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

open MonoidalCategory CartesianMonoidalCategory
open SSet Simplicial SSet.modelCategoryQuillen
open HomotopicalAlgebra
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

variable {B E : SmallSSet}

open OAI.AlgebraicTopology.SimplicialSet
open OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit (hocolim simplicialReplacement replacementMap diagonalFlipIso flipMap rowIso)

local notation "Bd" => SimplexCategoryᵒᵖ

variable {X X' : I ⥤ SmallSSet} {Y : J ⥤ SmallSSet}

theorem discKan (A : Type) : KanComplex (discreteSSet.obj A) := by
  let : Groupoid (Discrete A) := Groupoid.ofIsGroupoid
  have := Lifting.GroupoidNerve.kanComplex_nerve (Discrete A)
  have eqn : terminal.from (discreteSSet.obj A) = (nerveDiscrete A).inv ≫ terminal.from _ :=
    terminal.hom_ext _ _
  suffices Fibration (terminal.from (discreteSSet.obj A)) from ⟨this.1⟩
  rw [eqn]
  infer_instance

theorem discFibration {A : Type} [KanComplex E] (p : E ⟶ discreteSSet.obj A) : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  obtain ⟨n, ⟨k⟩⟩ := (MorphismProperty.iSup_iff _ _).mp hi
  constructor
  intro u v s
  have S : CommSq u (horn (n+1) k).ι (terminal.from E) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  refine .mk' ⟨S.lift, S.fac_left, ?_⟩
  obtain ⟨j, hj⟩ := exists_ne k
  have t : stdSimplex.map (SimplexCategory.δ j) ≫ S.lift ≫ p =
      stdSimplex.map (SimplexCategory.δ j) ≫ v := by
    change stdSimplex.δ j ≫ S.lift ≫ p = stdSimplex.δ j ≫ v
    rw [← horn.ι_ι k j hj, assoc, assoc, S.fac_left_assoc, s.w]
  apply SSet.yonedaEquiv.injective
  replace t := congrArg SSet.yonedaEquiv t
  rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at t
  exact t

local notation "kon" => CategoryTheory.Functor.const

section
variable {U V W Z : Bd ⥤ SmallSSet} {r : U ⟶ V} {s : U ⟶ W} {a : V ⟶ Z} {b : W ⟶ Z}

theorem diagonal_pullback (h : IsPullback r s a b) :
    IsPullback (diagonal.map r) (diagonal.map s) (diagonal.map a) (diagonal.map b) :=
  .of_forall_isPullback_app fun n => (h.app n).app n

theorem switch_pullback (h : IsPullback r s a b) :
    IsPullback (flipMap r) (flipMap s) (flipMap a) (flipMap b) :=
  .of_forall_isPullback_app fun n =>
    .of_forall_isPullback_app fun m => (h.app m).app n

theorem diagonal_switch_weakEq (h : WeakEq (flipMap r)) : WeakEq (diagonal.map r) := by
  apply (WeakEq.iso (diagonalFlipIso V).hom).left.mp
  exact (WeakEq.iso (diagonalFlipIso U).hom).comp (diagonal_homotopical h)

/-- Diagonal of a morphism over constant B. -/
def diagonalOver (f : U ⟶ V) {u : U ⟶ (kon Bd).obj B} {v : V ⟶ (kon Bd).obj B}
    (w : f ≫ v = u) :
    Over.mk (X := B) (diagonal.map u) ⟶ Over.mk (diagonal.map v) :=
  Over.homMk (diagonal.map f) (by
    change diagonal.map f ≫ diagonal.map v = diagonal.map u
    rw [← diagonal.map_comp, w])

theorem diagonal_overWeakEq (f : U ⟶ V) {u : U ⟶ (kon Bd).obj B} {v : V ⟶ (kon Bd).obj B}
    (w : f ≫ v = u) (h : WeakEq (flipMap f)) :
    OverWeakEq (diagonalOver f w) := by
  intro T
  let k := (kon Bd).map T.hom
  have S := IsPullback.of_hasPullback v k
  have R := IsPullback.of_hasPullback f (pullback.fst v k)
  have RS := (R.flip.paste_horiz S.flip).flip
  rw [w] at RS
  refine (over_tensor_iff (diagonalOver f w) T.hom
    (diagonal_pullback RS) (diagonal_pullback S)
    (diagonal.map (pullback.snd f (pullback.fst v k)))
    (diagonal_pullback R).w.symm (diagonal.map_comp _ _).symm).mpr ?_
  apply diagonal_switch_weakEq
  intro n
  have := discKan (T.left.obj n)
  have : Fibration ((flipMap k).app n) :=
    discFibration (discreteSSet.map (T.hom.app n))
  exact SharpMap.fibration _ ((switch_pullback S).app n).flip ((switch_pullback R).app n).flip (h n)

end

/-! Projection of the bar model to the nerve. -/

private def nerveProjection (X : I ⥤ SmallSSet) :
    simplicialReplacement X ⟶ (kon Bd).obj (nerve I) where
  app _ := nerveMap (Functor.Elements.π _)
  naturality _ _ _ := rfl

def barBase (X : I ⥤ SmallSSet) : hocolim X ⟶ nerve I :=
  diagonal.map (nerveProjection X)

def barOver (I : Type) [SmallCategory I] : (I ⥤ SmallSSet) ⥤ Over (nerve I) where
  obj X := Over.mk (barBase X)
  map f := Over.homMk (HomotopyColimit.map f) rfl
  map_id _ := rfl
  map_comp _ _ := rfl

theorem barOver_weakEq {f : X ⟶ X'} (h : WeakEq f) : OverWeakEq ((barOver I).map f) := by
  refine diagonal_overWeakEq (u := nerveProjection X) (v := nerveProjection X')
    (replacementMap f) rfl ?_
  intro n
  apply (WeakEq.iso (rowIso (T := X') (m := n)).hom).left.mp
  rw [← HomotopyColimit.rowIso_natural f]
  exact (WeakEq.iso _).comp (Coproduct.weakEquiv_map _ fun _ => h _)

theorem barBase_app (n : Bd) (x : (hocolim X).obj n) :
    (barBase X).app n x = (barCoords X n x).1 := rfl

theorem barBase_simplex {n : Bd} (s : (nerve I).obj n) (x : (X.obj (s.obj 0)).obj n) :
    (barBase X).app n (barSimplex s x) = s := by rw [barBase_app, barCoords_simplex]

theorem barCoords_map (u : I ⥤ J) (n : Bd) (x : (hocolim (u ⋙ Y)).obj n) :
    barCoords Y n ((HomotopyColimit.reindex u Y).app n x) =
      ⟨(nerveMap u).app n (barCoords (u ⋙ Y) n x).1, (barCoords (u ⋙ Y) n x).2⟩ := rfl

theorem map_simplex (u : I ⥤ J) {n : Bd} (s : (nerve I).obj n)
    (x : ((u ⋙ Y).obj (s.obj 0)).obj n) :
    (HomotopyColimit.reindex u Y).app n (barSimplex s x) = barSimplex ((nerveMap u).app n s) x := by
  apply (barCoords Y n).injective
  rw [barCoords_map, barCoords_simplex, barCoords_simplex]

theorem simplex_injective {n : Bd} (s : (nerve I).obj n) :
    Function.Injective (barSimplex (X := X) s) := by
  intro x y h
  replace h := congrArg (barCoords X n) h
  rw [barCoords_simplex, barCoords_simplex] at h
  have := sigma_mk_injective h
  exact this

theorem barBase_pull (u : I ⥤ J) (Y : J ⥤ SmallSSet) :
    IsPullback (HomotopyColimit.reindex u Y) (barBase (u ⋙ Y)) (barBase Y) (nerveMap u) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro x y ⟨a, b⟩
    obtain ⟨s, x, rfl⟩ := barSimplex_surjective x
    obtain ⟨t, y, rfl⟩ := barSimplex_surjective y
    rw [barBase_simplex, barBase_simplex] at b
    subst t
    rw [map_simplex, map_simplex] at a
    have : x = y := simplex_injective (X := Y) ((nerveMap u).app n s) a
    rw [this]
  · intro x s b
    obtain ⟨t, x, rfl⟩ := barSimplex_surjective x
    rw [barBase_simplex] at b
    subst t
    exact ⟨barSimplex s x, map_simplex .., barBase_simplex ..⟩

def nervePt (i : I) : ⊤_ SmallSSet ⟶ nerve I where
  app _ := ↾fun _ => (kon _).obj i
  naturality _ _ _ := rfl

abbrev terminalUnique (n : Bd) : Unique ((⊤_ SmallSSet).obj n) :=
  Types.isTerminalEquivUnique _
    (terminalIsTerminal.isTerminalObj ((evaluation _ (Type)).obj n) _)

theorem barBase_fiber (X : I ⥤ SmallSSet) (i : I) :
    IsPullback (HomotopyColimit.inclusion X i) (terminal.from _) (barBase X) (nervePt i) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  let := terminalUnique n
  let s : (nerve I).obj n := (kon _).obj i
  have now (x : (X.obj i).obj n) : (HomotopyColimit.inclusion X i).app n x = barSimplex s x := by
    apply (barCoords X n).injective
    rw [barCoords_simplex]
    rfl
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro x y ⟨a, -⟩
    rw [now, now] at a
    exact simplex_injective _ a
  · intro x y b
    obtain ⟨t, x, rfl⟩ := barSimplex_surjective x
    rw [barBase_simplex] at b
    subst t
    exact ⟨x, now x, Subsingleton.elim ..⟩

theorem barBase_const_sharpMap (I : Type) [SmallCategory I] (E : SmallSSet) :
    SharpMap (barBase ((kon I).obj E)) := by
  let p : (kon I).obj E ⟶ (kon I).obj E := 𝟙 _
  refine (SharpMap.toTerminal E).pull (b := terminal.from _) (f := HomotopyColimit.ofCocone p) ?_
  apply IsPullback.of_forall_isPullback_app
  intro n
  let := terminalUnique n
  rw [Types.isPullback_iff]
  refine ⟨ConcreteCategory.ext_apply (fun _ => Subsingleton.elim ..), ?_, ?_⟩
  · rintro x y ⟨a, b⟩
    obtain ⟨s, x, rfl⟩ := barSimplex_surjective x
    obtain ⟨t, y, rfl⟩ := barSimplex_surjective y
    rw [barBase_simplex, barBase_simplex] at b
    subst t
    rw [bound_simplex, bound_simplex] at a
    change x = y at a
    rw [a]
  · exact fun x s _ => ⟨barSimplex s x, bound_simplex p .., barBase_simplex ..⟩

theorem barBase_terminal {i : I} (t : IsTerminal i) (h : Inverts ⊤ X) :
    SharpMap (barBase X) := by
  let f : X ⟶ (kon I).obj (X.obj i) := {
    app := fun _ => X.map (t.from _)
    naturality := fun a b f => by
      change X.map f ≫ X.map (t.from b) = X.map (t.from a) ≫ 𝟙 _
      rw [comp_id, ← X.map_comp]
      exact congrArg _ (t.hom_ext _ _)
  }
  have hf : WeakEq f := fun _ => h _ trivial
  exact (barOver_weakEq hf).sharpMap_iff.mpr (barBase_const_sharpMap ..)

theorem barBase_sharpMap (h : Inverts ⊤ X) : SharpMap (barBase X) := by
  apply SharpMap.of_simplex
  intro n b
  let u : Fin (n+1) ⥤ I := SSet.yonedaEquiv b
  let d : Δ[n] ⟶ nerve (Fin (n+1)) := SSet.yonedaEquiv.symm (𝟭 _)
  have eqn : d ≫ nerveMap u = b :=
    (SSet.yonedaEquiv_symm_comp (X := nerve (Fin (n+1))) (𝟭 _) _).trans
      (SSet.yonedaEquiv.symm_apply_apply b)
  have w : SharpMap (barBase (u ⋙ X)) :=
    barBase_terminal (Preorder.isTerminalTop _) (fun _ _ f _ => h (u.map f) trivial)
  rw [← eqn]
  exact w.pull ((IsPullback.of_hasPullback _ _).of_right' (barBase_pull u X))

theorem barBase_map_weakEq (u : I ⥤ J) (hu : WeakEq (nerveMap u)) (h : Inverts ⊤ Y) :
    WeakEq (HomotopyColimit.reindex u Y) :=
  (barBase_sharpMap h).lift (barBase_pull u Y) hu

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG
