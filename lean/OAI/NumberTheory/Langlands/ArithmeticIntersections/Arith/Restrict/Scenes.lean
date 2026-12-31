module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Returns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Scene
public import OAI.NumberTheory.Langlands.MulFrame
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Reflection
import Mathlib.Tactic.MkIffOfInductiveProp
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Existence of scenes
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Scene
variable {R : Arith}

@[mk_iff]
structure Stable (D : Set R.Token) : Prop where
  unit (s) : Token.obj s (tUnit _) ∈ D
  prod {s X} : Token.obj s X ∈ D → ∀ {Y}, Token.obj s Y ∈ D → Token.obj s (X ⊗ₒ Y) ∈ D
  fiber {X} : Token.obj .c X ∈ D → Token.obj .g (R.η X) ∈ D

private theorem stable : ∀ᶠ D in club R.Token, Stable D := by
  have r : Reflects (Stable (R := R)) := by
    change Reflects fun D => Stable D
    simp only [stable_iff]
    ec_reflect
  exact r (by simp [stable_iff])

def ambient (D : Set R.Token) (h : Stable D) : Scene D where
  Tag {s} X := PLift (Token.obj s X ∈ D)
  seed x := ⟨x⟩
  prod x y := ⟨h.prod x.1 y.1⟩
  unit _ := ⟨h.unit _⟩
  fiber x := ⟨h.fiber x.1⟩
  Ok {s _ _} _ _ f := Token.arr s f ∈ D

private theorem Reflects.ignore {p q : Set R.Token → Prop} (hp : p univ) (r : Reflects q) :
    Reflects (fun D => p D → q D) :=
  fun h => (r (h hp)).mono fun _ w _ => w


private theorem plift {p q : Prop} : (PLift p → q) ↔ (p → q) :=
  ⟨fun h x => h ⟨x⟩, fun h x => h x.1⟩

private theorem Reflects.finish {p : Set R.Token → Prop} (h : Reflects p) (hp : p univ) :
    ∀ᶠ D in club R.Token, p D := h hp

private theorem law : ∀ᶠ D in club R.Token, ∀ h, (ambient D h).Laws := by
  simp only [laws_iff, ambient, CTag, plift]
  refine Reflects.finish (Reflects.ignore (by simp [stable_iff]) ?_) (by simp)
  ec_reflect

  all_goals apply Ranges.token
  · rename_i h
    exact fun _ _ e => h.cancel.mp (arrInj e)
  · rename_i h
    exact fun _ _ e => h.cancel.mp (arrInj e)
  all_goals
    first
    | exact fun _ _ e => IsoA.ext (arrInj e)
    | intro _ _ e; cases e; rfl

theorem club_scene : ∀ᶠ D in club R.Token, ∃ v : Scene D, v.Laws := by
  filter_upwards [stable, law] with D h w using ⟨_, w h⟩

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R : Arith}

def fiberFrame (m : Map R R) {X Y : R.C} (x : IsoA (m.c X) Y) :
    IsoA (m.g (R.η X)) (R.η Y) :=
  (m.fiber.app X).symm.trans (R.η.iso x)

section
variable (m : Map R R) {X Y : R.C} (x : IsoA (m.c X) X) (y : IsoA (m.c Y) Y)

theorem fiberFrame_map (f : Mor X Y) :
    m.g.atMor (fiberFrame m x) (fiberFrame m y) (R.η.map f) = R.η.map (m.c.atMor x y f) := by
  simp only [AF.atMor, fiberFrame, IsoA.trans_inv, IsoA.symm_inv, IsoA.trans_hom, IsoA.symm_hom,
    AF.iso_inv, AF.iso_hom, AF.map_seq, Mor.seq_assoc]
  have h : R.η.map (m.c.map f) ≫ₐ (m.fiber.app _).hom =
      (m.fiber.app _).hom ≫ₐ m.g.map (R.η.map f) := m.fiber.natural f
  rw [← Mor.seq_assoc (m.fiber.app _).hom, ← h, Mor.seq_assoc, IsoA.hom_inv_seq]


theorem fiberFrame_mul :
    m.g.atMor (m.gT.mulFrame (fiberFrame m x) (fiberFrame m y))
      (fiberFrame m (m.cT.mulFrame x y)) (R.ηT.mul X Y).hom = (R.ηT.mul X Y).hom := by
  rw [AF.atMor_eq_iff', STFun.mulFrame_inv]
  simp only [fiberFrame, IsoA.trans_inv, IsoA.symm_inv, AF.iso_inv, STFun.mulFrame_inv,
    AF.map_seq, tMap_seq, Mor.seq_assoc]
  erw [← m.fiber_mul, ← Mor.seq_assoc, R.ηT.mul_nat]
  simp
  rfl

theorem fiberFrame_unit :
    m.g.atMor m.tg.unit.symm (fiberFrame m m.tc.unit.symm) R.ηT.unit.hom =
      R.ηT.unit.hom := by
  rw [AF.atMor_eq_iff']
  exact m.fiber_unit.symm

end

def castIso {A : Ac} {X Y : A} (e : X = Y) : IsoA X Y := e ▸ IsoA.refl X

/-! ## Changes of frame for tokens

Encode tokens in frames by composing with frame isos and evaluating tensor
comparisons. To check a token is fixed under a map, use these formulas with
cast frames on the endpoints.
-/


variable (m : Map R R) {s : Side} {X Y Z X' Y' Z' : s.cat R}
  (x : s.functor m X = X') (y : s.functor m Y = Y') (z : s.functor m Z = Z')

theorem token_arr (f : Mor X Y) (g : Mor X' Y') :
    m.token (.arr s f) = .arr s g ↔
      (s.functor m).atMor (castIso x) (castIso y) f = g := by
  subst X' Y'
  simp [Map.token, castIso]

theorem token_prod (i : IsoA (X ⊗ₒ Y) Z) (j : IsoA (X' ⊗ₒ Y') Z') :
    m.token (.mul s i) = .mul s j ↔
      (s.functor m).atMor ((s.functor m).mulFrame (castIso x) (castIso y)) (castIso z)
        i.hom = j.hom := by
  subst X' Y' Z'
  simp [Map.token, castIso, AF.atMor, STFun.mulFrame_inv]
  exact ⟨fun h => congrArg IsoA.hom h, fun h => IsoA.ext h⟩

theorem token_unit (i : IsoA (tUnit _) X) (j : IsoA (tUnit _) X') :
    m.token (.unit s i) = .unit s j ↔
      (s.functor m).atMor (s.functor m).unit.symm (castIso x) i.hom = j.hom := by
  subst X'
  simp [Map.token, castIso, AF.atMor]
  exact ⟨fun h => congrArg IsoA.hom h, fun h => IsoA.ext h⟩

theorem token_fiber {A A' : R.C} {P P' : R.G}
    (a : m.c A = A') (p : m.g P = P')
    (i : IsoA (R.η A) P) (j : IsoA (R.η A') P') :
    m.token (.fiber i) = .fiber j ↔
      m.g.atMor (fiberFrame m (castIso a)) (castIso p) i.hom = j.hom := by
  subst A' P'
  simp [Map.token, castIso, fiberFrame, AF.atMor]
  exact ⟨fun h => congrArg IsoA.hom h, fun h => IsoA.ext h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Maneuver

variable {R : Arith} {D : Set R.Token} (m : Maneuver D)

structure Tag {s : Side} (X : s.cat R) where
  active : m.I → Prop
  ev : ∀ᶠ i in m.l, active i
  atI (i : m.I) : active i → IsoA (s.functor (m.f i) X) X

def Ok {s : Side} {X Y : s.cat R} (x : m.Tag X) (y : m.Tag Y) (f : Mor X Y) : Prop :=
  ∀ᶠ i in m.l, ∀ a b, (s.functor (m.f i)).atMor (x.atI i a) (y.atI i b) f = f

def scene : Scene D where
  Tag := m.Tag
  seed h := ⟨_, m.stationary_obj.mp h, fun _ => castIso⟩
  prod {s _ _} x y := ⟨_, x.ev.and y.ev, fun i a =>
    (s.functor (m.f i)).mulFrame (x.atI i a.1) (y.atI i a.2)⟩
  unit s := ⟨fun _ => True, eventually_true _, fun i _ => (s.functor (m.f i)).unit.symm⟩
  fiber x := ⟨_, x.ev, fun i a => fiberFrame (m.f i) (x.atI i a)⟩
  Ok := m.Ok


private theorem iff_mem {s : Side} {X Y : s.cat R}
    {x : m.Tag X} {y : m.Tag Y} {f : Mor X Y} {t : R.Token}
    (h : ∀ i a b, (m.f i).token t = t ↔
      (s.functor (m.f i)).atMor (x.atI i a) (y.atI i b) f = f) :
    m.scene.Ok x y f ↔ t ∈ D := by
  rw [m.stationary]
  apply eventually_congr
  filter_upwards [x.ev, y.ev] with i a b
  exact ⟨fun e => (h i a b).mpr (e _ _), fun e a b => (h i a b).mp e⟩

theorem scene_laws : m.scene.Laws := by
  constructor
  case arr => intros; exact m.iff_mem fun i a b => token_arr _ a b _ _
  case prod => intros; exact m.iff_mem fun i a b => token_prod _ a.1 a.2 b _ _
  case unit => intros; exact m.iff_mem fun i _ b => token_unit _ b _ _
  case fiber => intros; exact m.iff_mem fun i a b => token_fiber _ a b _ _
  all_goals dsimp only [Scene.CTag, scene, Ok]
  · intros; exact Eventually.of_forall fun _ _ _ => AF.atMor_aid ..
  · intros; exact Eventually.of_forall fun _ _ _ => AF.atMor_zero ..
  · intro _ _ _ _ _ _ h
    filter_upwards [h] with i e a b; rw [AF.atMor_neg, e]
  · intro _ _ _ _ _ _ h _ k
    filter_upwards [h, k] with i e d a b; rw [AF.atMor_add, e, d]
  · intro _ _ _ _ y _ _ _ h _ k
    filter_upwards [h, k, y.ev] with i e d r a b
    rw [AF.atMor_seq _ _ (y.atI i r), e, d]
  · intro _ _ _ _ y _ z _ h hm _ k
    filter_upwards [h, k, z.ev] with i e d r a b
    specialize d a r
    rw [AF.atMor_seq _ _ (y.atI i b), e] at d
    exact hm.cancel.mp d
  · intro _ _ x _ y _ _ _ h hm _ k
    filter_upwards [h, k, x.ev] with i e d r a b
    specialize d r b
    rw [AF.atMor_seq _ _ (y.atI i a), e] at d
    exact hm.cancel.mp d
  · intro _ _ _ _ _ _ _ _ _ _ h _ k
    filter_upwards [h, k] with i e d a b
    rw [STFun.atMor_tMap, e, d]
  · intros; exact Eventually.of_forall fun _ _ _ => STFun.atMor_tAssoc ..
  · intros; exact Eventually.of_forall fun _ _ _ => STFun.atMor_tBraid ..
  · intros; exact Eventually.of_forall fun _ _ _ => TFun.atMor_tLUnit ..
  · intros; exact Eventually.of_forall fun _ _ _ => TFun.atMor_tRUnit ..
  · intro _ _ _ _ _ h
    filter_upwards [h] with i e a b
    erw [fiberFrame_map, e]
  · intros; exact Eventually.of_forall fun _ _ _ => fiberFrame_mul ..
  · exact Eventually.of_forall fun _ _ _ => fiberFrame_unit ..

end Maneuver
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
