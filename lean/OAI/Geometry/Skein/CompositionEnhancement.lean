import OAI.Geometry.Skein.CohomologyEnhancement
import OAI.Geometry.Skein.CompositionSystems

/-!
Lifts of composition carry associativity and unit comparisons, which transfer along maps of systems.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

namespace CategoryTheory.DG.MarkedDG

variable {X X' Y Y' : MarkedDG}

def state (x : X.Obj) : 𝟙_ MarkedDG ⟶ X := X.point x

def factorL (X : MarkedDG) (y : Y.Obj) : X ⟶ X ⊗ Y :=
  (ρ_ X).inv ≫ (𝟙 X ⊗ₘ state y)

def factorR (x : X.Obj) (Y : MarkedDG) : Y ⟶ X ⊗ Y :=
  (λ_ Y).inv ≫ (state x ⊗ₘ 𝟙 Y)

lemma factorR_obj (x : X.Obj) : (factorR x Y).obj = fun y => (x, y) := rfl

lemma state_map (x : X.Obj) (f : X ⟶ X') : state x ≫ f = state (f.obj x) :=
  point_ext rfl

universe u
variable (F : LaxLabels.{u} MarkedDG)

def labelOfObj (x : X.Obj) : F.obj X :=
  F.map (state x) F.unit

lemma map_labelOfObj (f : X ⟶ Y) (x : X.Obj) :
    F.map f (labelOfObj F x) = labelOfObj F (f.obj x) := by
  rw [labelOfObj, ← LaxLabels.map_comp, state_map, labelOfObj]

lemma map_factorL (y : Y.Obj) (a : F.obj X) :
    F.map (factorL X y) a = F.pair a (labelOfObj F y) := by simp [factorL,labelOfObj]

lemma map_factorR (x : X.Obj) (b : F.obj Y) :
    F.map (factorR x Y) b = F.pair (labelOfObj F x) b := by simp [factorR,labelOfObj]

lemma labelOfObj_pair (x : X.Obj) (y : Y.Obj) :
    labelOfObj F (X := X ⊗ Y) (x, y) = F.pair (labelOfObj F x) (labelOfObj F y) := by
  rw [← map_factorR, map_labelOfObj, factorR_obj]

lemma factorL_nat (y : Y.Obj) (f : X ⟶ X') (g : Y ⟶ Y') :
    factorL X y ≫ (f ⊗ₘ g) = f ≫ factorL X' (g.obj y) := by
  apply Geometry.Skein.DiskEnhancement.laxLabels_ext; intros; simp [map_factorL, map_labelOfObj]

lemma factorR_nat (x : X.Obj) (f : X ⟶ X') (g : Y ⟶ Y') :
    factorR x Y ≫ (f ⊗ₘ g) = g ≫ factorR (f.obj x) Y' := by
  apply Geometry.Skein.DiskEnhancement.laxLabels_ext; intros; simp [map_factorR, map_labelOfObj]

end CategoryTheory.DG.MarkedDG

namespace CategoryTheory.DG.CohomologyCat

variable {X X' Y Y' : CohomologyCat}

lemma factorL_nat (y : Y.Obj) (f : X ⟶ X') (g : Y ⟶ Y') :
    factorL X y ≫ (f ⊗ₘ g) = f ≫ factorL X' (g.obj y) := by
  apply Geometry.Skein.DiskEnhancement.laxLabels_ext; intros; simp [map_factorL, map_labelOfObj]

lemma factorR_nat (x : X.Obj) (f : X ⟶ X') (g : Y ⟶ Y') :
    factorR x Y ≫ (f ⊗ₘ g) = g ≫ factorR (f.obj x) Y' := by
  apply Geometry.Skein.DiskEnhancement.laxLabels_ext; intros; simp [map_factorR, map_labelOfObj]

end CategoryTheory.DG.CohomologyCat

namespace Geometry.Skein.DiskEnhancement.DGModel

variable {X Y : CohomologyCat} (A : DGModel X) (B : DGModel Y)

lemma over_slotL (y : Y.Obj) : Over A (A.box B)
    (MarkedDG.factorL _ (Y := B.cat) y) (CohomologyCat.factorL _ (Y := Y) y) :=
  A.over_right.comp (A.over_id.tensor (B.over_state y))

lemma over_slotR (x : X.Obj) : Over B (A.box B)
    (MarkedDG.factorR (X := A.cat) x _) (CohomologyCat.factorR (X := X) x _) :=
  B.over_left.comp ((A.over_state x).tensor B.over_id)

end Geometry.Skein.DiskEnhancement.DGModel

namespace Geometry.Skein.DiskEnhancement.CompositionSystem

open OAI.CategoryTheory.DG.MarkedDG DGModel

variable {N M P Q : Type*} (L : CompositionSystem N) {R : CompositionSystem M}
  {S : CompositionSystem P}
  {T : CompositionSystem Q}

structure Lift where
  cell (x y : N) : DGModel (L.cell x y)
  mul (x y z : N) : (cell x y).cat ⊗ (cell y z).cat ⟶ (cell x z).cat
  mul_over (x y z : N) :
    Over ((cell x y).box (cell y z)) (cell x z) (mul x y z) (L.mul x y z)

namespace Lift

variable {L}
variable (A : L.Lift) (B : R.Lift) (C : S.Lift) (D : T.Lift)
variable {x y z : N}

abbrev cat (x y : N) := (A.cell x y).cat

lemma mul_obj (a : L.Label x y) (b : L.Label y z) :
    (A.mul x y z).obj (a, b) = L.stack a b :=
  congrFun (A.mul_over x y z).obj _

def prefixBy (a : L.Label x y) (z : N) : A.cat y z ⟶ A.cat x z :=
  factorR (X := A.cat x y) a _ ≫ A.mul x y z

def appendBy (x : N) (b : L.Label y z) : A.cat x y ⟶ A.cat x z :=
  factorL _ (Y := A.cat y z) b ≫ A.mul x y z

lemma prefix_over (a : L.Label x y) (z : N) :
    Over (A.cell y z) (A.cell x z) (A.prefixBy a z) (L.prefixBy a z) :=
  (over_slotR ..).comp (A.mul_over ..)

lemma append_over (x : N) (b : L.Label y z) :
    Over (A.cell x y) (A.cell x z) (A.appendBy x b) (L.appendBy x b) :=
  (over_slotL ..).comp (A.mul_over ..)

/-- The associator is enhanced via the given lift. -/
def Associative : Prop :=
  ∀ x y z w : N, LiftsComparison (A.cell x w)
    ((A.mul x y z ⊗ₘ 𝟙 (A.cat z w)) ≫ A.mul x z w)
    ((α_ _ _ _).hom ≫ (𝟙 (A.cat x y) ⊗ₘ A.mul y z w) ≫ A.mul x y w)
    (fun i => L.assoc i.1.1 i.1.2 i.2)

/-- Unit comparison paths for a lift. -/
structure Unital (U : L.UnitConstraints) : Prop where
  left (x y : N) : LiftsComparison (A.cell x y) (A.prefixBy (U.unit x) y) (𝟙 _) U.left
  right (x y : N) : LiftsComparison (A.cell x y) (A.appendBy x (U.unit y)) (𝟙 _) U.right

variable {f : N → M} {g : M → P} {h : P → Q}
variable {F : L.Map R f} {G : R.Map S g} {H : S.Map T h}

/-- Lift a `CompositionSystem` map to enhancements. -/
structure Map (F : L.Map R f) where
  cell (x y : N) : A.cat x y ⟶ B.cat (f x) (f y)
  over (x y : N) : Over (A.cell x y) (B.cell (f x) (f y)) (cell x y) (F.cell x y)
  mul (x y z : N) :
    A.mul x y z ≫ cell x z = (cell x y ⊗ₘ cell y z) ≫ B.mul (f x) (f y) (f z)

def identity : A.Map A L.identity where
  cell _ _ := 𝟙 _
  over x y := over_id _
  mul x y z := by simp

/-- Vertical rigidity. -/
def Rigid : Prop := Subsingleton (A.Map A L.identity)

def along (B : R.Lift) (f : N → M) : (R.along f).Lift where
  cell x y := B.cell (f x) (f y)
  mul x y z := B.mul (f x) (f y) (f z)
  mul_over _ _ _ := B.mul_over ..

lemma Associative.along {B : R.Lift} (s : B.Associative) (f : N → M) :
    (B.along f).Associative :=
  fun x y z w => s (f x) (f y) (f z) (f w)

variable {A B C D}

namespace Map

variable (u : A.Map B F) (v : B.Map C G) (w : C.Map D H)

lemma ext {u v : A.Map B F} (e : ∀ x y, u.cell x y = v.cell x y) : u = v := by
  cases u; cases v
  congr; funext x y; exact e x y

def seq : A.Map C (F.seq G) where
  cell x y := u.cell x y ≫ v.cell _ _
  over x y := (u.over x y).comp (v.over ..)
  mul x y z := by
    rw [← Category.assoc, u.mul, Category.assoc, v.mul,
      ← Category.assoc, tensorHom_comp_tensorHom]

/-- Read over pointwise identical-on-nodes map, with identical cells. -/
def read {F' : L.Map R f} (e : ∀ x y, F.cell x y = F'.cell x y) : A.Map B F' where
  cell := u.cell
  over x y := (e x y) ▸ u.over x y
  mul := u.mul

def localize : A.Map (B.along f) F.localize where
  cell := u.cell
  over := u.over
  mul := u.mul

lemma post_lift (full : G.Full) (t : A.Map C (F.seq G)) :
    ∃ u : A.Map B F, u.seq v = t := by
  choose k over factor using fun x y =>
    (v.over ..).post_lift (full _ _) (ψ := F.cell x y) (t.over x y)
  refine ⟨⟨k, over, ?_⟩, ext factor⟩
  intro x y z
  apply (v.over ..).post_cancel (full _ _) ((A.mul_over ..).comp (over x z))
  · rw [F.mul]
    exact ((over x y).tensor (over y z)).comp (B.mul_over ..)
  · rw [Category.assoc, factor, t.mul, Category.assoc, v.mul, ← Category.assoc,
      tensorHom_comp_tensorHom, factor, factor]

lemma pre_lift {R : CompositionSystem N} {B : R.Lift}
    {F : L.Map R (fun x => x)} {g : N → P} {G : R.Map S g} (u : A.Map B F)
    (rich : F.FullyFaithful) (t : A.Map C (F.seq G)) :
    ∃ v : B.Map C G, u.seq v = t := by
  choose k over factor using fun x y =>
    (u.over ..).pre_lift (rich ..) (ψ := G.cell x y) (t.over x y)
  refine ⟨⟨k, over, ?_⟩, ext factor⟩
  intro x y z
  have pt := (u.over x y).tensor (u.over y z)
  apply pt.pre_cancel ((rich ..).tensor (rich ..)) ((B.mul_over ..).comp (over x z))
  · rw [G.mul]
    exact ((over x y).tensor (over y z)).comp (C.mul_over ..)
  · rw [← Category.assoc, ← u.mul, Category.assoc, factor, t.mul, ← Category.assoc,
      tensorHom_comp_tensorHom, factor, factor]

end Map

lemma Rigid.eq (r : A.Rigid) (u : A.Map A L.identity) : u = A.identity :=
  Subsingleton.elim (h := r) _ _

lemma rigid_of (q : ∀ u : A.Map A L.identity, ∀ x y, u.cell x y = 𝟙 _) : A.Rigid :=
  ⟨fun u v => Lift.Map.ext fun x y => (q u x y).trans (q v x y).symm⟩

lemma Rigid.unique (r : A.Rigid) (full : F.Full) (u v : A.Map B F) : u = v := by
  let t : A.Map B (L.identity.seq F) := v.read fun _ _ => (id_comp _).symm
  obtain ⟨s, e⟩ := u.post_lift full t
  rw [r.eq s] at e
  exact Lift.Map.ext fun x y =>
    (id_comp _).symm.trans (congrArg (fun p => p.cell x y) e)

lemma Rigid.fullyFaithful {R : CompositionSystem N} {B : R.Lift} {F : L.Map R (fun x => x)}
    (u : A.Map B F) (rich : F.FullyFaithful) :
    A.Rigid ↔ B.Rigid := by
  constructor
  · intro r
    apply rigid_of
    intro t x y
    have e := r.unique (rich.seq (CompositionSystem.Map.FullyFaithful.identity (L := R))).full
      (u.seq t) (u.seq B.identity)
    exact (u.over ..).pre_cancel (rich ..) (t.over x y) (over_id _)
      (congrArg (fun p => p.cell x y) e)
  · intro r
    apply rigid_of
    intro t x y
    let v : A.Map B (F.seq R.identity) :=
      (t.seq u).read fun _ _ => (id_comp _).trans (comp_id _).symm
    obtain ⟨s, e⟩ := u.pre_lift rich v
    rw [r.eq s] at e
    apply (u.over x y).post_cancel (rich.full _ _) (t.over x y) (over_id _)
    rw [id_comp]
    exact (congrArg (fun p => p.cell x y) e.symm).trans (comp_id _)

lemma pull (B : R.Lift) (full : F.Full) :
    ∃ A : L.Lift, Nonempty (A.Map B F) := by
  choose a k over using fun x y => DGModel.pull (B.cell ..) (full x y)
  choose m over' sq using fun x y z =>
    (over x z).post_lift (full x z) (ψ := L.mul x y z)
      (by rw [F.mul]; exact ((over x y).tensor (over y z)).comp (B.mul_over ..))
  exact ⟨⟨a, m, over'⟩, ⟨⟨k, over, sq⟩⟩⟩

lemma push (A : L.Lift) {R : CompositionSystem N} {F : L.Map R (fun x => x)}
    (rich : F.FullyFaithful) :
    ∃ B : R.Lift, Nonempty (A.Map B F) := by
  choose b k over using fun x y => DGModel.push (A.cell ..) (rich x y)
  choose m over' sq using fun x y z =>
    ((over x y).tensor (over y z)).pre_lift
      ((rich ..).tensor (rich ..)) (ψ := R.mul x y z)
      (by rw [← F.mul]; exact (A.mul_over ..).comp (over x z))
  exact ⟨⟨b, m, over'⟩, ⟨⟨k, over, fun x y z => (sq x y z).symm⟩⟩⟩

lemma Map.prefix_nat (u : A.Map B F) (a : L.Label x y) (z : N) :
    A.prefixBy a z ≫ u.cell x z =
      u.cell y z ≫ B.prefixBy ((F.cell x y).obj a) (f z) := by
  unfold Lift.prefixBy
  rw [Category.assoc, u.mul, ← Category.assoc, factorR_nat, Category.assoc, (u.over ..).obj]

lemma Map.append_nat (u : A.Map B F) (x : N) (b : L.Label y z) :
    A.appendBy x b ≫ u.cell x z =
      u.cell x y ≫ B.appendBy (f x) ((F.cell y z).obj b) := by
  unfold Lift.appendBy
  rw [Category.assoc, u.mul, ← Category.assoc, factorL_nat, Category.assoc, (u.over ..).obj]

end Lift

variable {L}

lemma Map.prefix_nat {f : N → M} (F : L.Map R f)
    {x y} (a : L.Label x y) (z : N) :
    L.prefixBy a z ≫ F.cell x z =
      F.cell y z ≫ R.prefixBy ((F.cell x y).obj a) (f z) := by
  unfold prefixBy
  rw [Category.assoc, F.mul, ← Category.assoc, CohomologyCat.factorR_nat, Category.assoc]

lemma Map.append_nat {f : N → M} (F : L.Map R f)
    {y z} (x : N) (b : L.Label y z) :
    L.appendBy x b ≫ F.cell x z =
      F.cell x y ≫ R.appendBy (f x) ((F.cell y z).obj b) := by
  unfold appendBy
  rw [Category.assoc, F.mul, ← Category.assoc, CohomologyCat.factorL_nat, Category.assoc]

end Geometry.Skein.DiskEnhancement.CompositionSystem

namespace Geometry.Skein.DiskEnhancement.DGModel

variable {X Y X' Y' : CohomologyCat}

structure LiftedPair (A : DGModel X) (B : DGModel Y) where
  σ : X ⟶ Y
  τ : X ⟶ Y
  p : X.Obj → ArrowUnit Y.dg
  via : CohomologyCat.Comparison σ τ p
  s : A.cat ⟶ B.cat
  t : A.cat ⟶ B.cat
  os : Over A B s σ
  ot : Over A B t τ

namespace LiftedPair

variable {A : DGModel X} {B : DGModel Y} {A' : DGModel X'} {B' : DGModel Y'}

def ComparisonLifts (P : LiftedPair A B) : Prop := LiftsComparison B P.s P.t P.p

variable {f : A.cat ⟶ A'.cat} {φ : X ⟶ X'}
variable {g : B.cat ⟶ B'.cat} {ψ : Y ⟶ Y'}

structure Square (P : LiftedPair A B) (Q : LiftedPair A' B')
    (_ : Over A A' f φ) (_ : Over B B' g ψ) : Prop where
  s : P.s ≫ g = f ≫ Q.s
  t : P.t ≫ g = f ≫ Q.t
  p (i : X.Obj) : ψ.arrowUnit (P.p i) = Q.p (φ.obj i)

variable {P : LiftedPair A B} {Q : LiftedPair A' B'}
variable {of' : Over A A' f φ} {og : Over B B' g ψ}

lemma Square.pull (e : P.Square Q of' og) (ff : CohomologyCat.QuasiFullyFaithful ψ)
    (h : Q.ComparisonLifts) :
    P.ComparisonLifts := by
  apply og.post_liftsComparison ff
  · intro i
    rw [P.os.obj, P.ot.obj]
    exact P.via.representsIso i
  · rw [e.s, e.t]
    exact (LiftsComparison.pre h f).congr fun i => by rw [e.p,of'.obj]

lemma Square.push (e : P.Square Q of' og) (dk : CohomologyCat.DKEquivalence φ)
    (h : P.ComparisonLifts) :
    Q.ComparisonLifts := by
  apply of'.pre_liftsComparison dk Q.os Q.ot Q.via
  rw [← e.s, ← e.t]
  exact (LiftsComparison.post h og).congr e.p

end LiftedPair
end Geometry.Skein.DiskEnhancement.DGModel

namespace Geometry.Skein.DiskEnhancement.CompositionSystem.Lift

open OAI.CategoryTheory.DG.MarkedDG DGModel

variable {N M : Type*} {L : CompositionSystem N} {R : CompositionSystem M}
variable (A : L.Lift) (B : R.Lift)

def assocPair (x y z w : N) :
    LiftedPair (((A.cell x y).box (A.cell y z)).box (A.cell z w)) (A.cell x w) :=
  ⟨_, _, _, L.assoc_via x y z w, _, _,
   ((A.mul_over ..).tensor (over_id _)).comp (A.mul_over ..),
   (over_assoc ..).comp (((over_id _).tensor (A.mul_over ..)).comp (A.mul_over ..))⟩

def leftUnitPair (U : L.UnitConstraints) (x y : N) :
    LiftedPair (A.cell x y) (A.cell x y) :=
  ⟨_, _, _, U.left_via x y, _, _, A.prefix_over (U.unit x) y, over_id _⟩

def rightUnitPair (U : L.UnitConstraints) (x y : N) :
    LiftedPair (A.cell x y) (A.cell x y) :=
  ⟨_, _, _, U.right_via x y, _, _, A.append_over x (U.unit y), over_id _⟩

variable {A B}
variable {f : N → M} {F : L.Map R f}
variable (u : A.Map B F)

lemma Map.assoc_square (x y z w : N) :
    (A.assocPair x y z w).Square (B.assocPair (f x) (f y) (f z) (f w))
      (((u.over ..).tensor (u.over ..)).tensor (u.over ..)) (u.over ..) := by
  constructor
  · dsimp only [assocPair]
    rw [Category.assoc, u.mul, ← Category.assoc, tensorHom_comp_tensorHom, id_comp, u.mul,
      ← Category.assoc, tensorHom_comp_tensorHom, comp_id]
  · dsimp only [assocPair]
    simp only [Category.assoc]
    rw [u.mul, ← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom, id_comp, u.mul,
      associator_naturality_assoc, ← Category.assoc (u.cell x y ⊗ₘ _),
      tensorHom_comp_tensorHom, comp_id]
  · exact fun i => F.assoc i.1.1 i.1.2 i.2

lemma Associative.pull (u : A.Map B F) (full : F.Full) (s : B.Associative) : A.Associative :=
  fun x y z w => (u.assoc_square x y z w).pull (full _ _) (s ..)

lemma Associative.push {R : CompositionSystem N} {B : R.Lift} {F : L.Map R (fun x => x)}
    (u : A.Map B F) (rich : F.FullyFaithful) (s : A.Associative) : B.Associative :=
  fun x y z w => (u.assoc_square x y z w).push
    (((rich ..).tensor (rich ..)).tensor (rich ..)) (s ..)

variable {U : L.UnitConstraints} {V : R.UnitConstraints} (p : F.Preserves U V)

include p in
lemma Map.left_square (x y : N) :
    (A.leftUnitPair U x y).Square (B.leftUnitPair V (f x) (f y)) (u.over ..) (u.over ..) := by
  constructor
  · dsimp only [leftUnitPair]
    rw [u.prefix_nat, p.unit]
  · dsimp only [leftUnitPair]
    rw [id_comp, comp_id]
  · exact fun i => p.left i

include p in
lemma Map.right_square (x y : N) :
    (A.rightUnitPair U x y).Square (B.rightUnitPair V (f x) (f y)) (u.over ..) (u.over ..) := by
  constructor
  · dsimp only [rightUnitPair]
    rw [u.append_nat, p.unit]
  · dsimp only [rightUnitPair]
    rw [id_comp, comp_id]
  · exact fun i => p.right i

lemma Unital.pull (u : A.Map B F) (p : F.Preserves U V) (full : F.Full) (s : B.Unital V) :
    A.Unital U :=
  ⟨fun x y => (u.left_square p x y).pull (full _ _) (s.left ..),
   fun x y => (u.right_square p x y).pull (full _ _) (s.right ..)⟩

lemma Unital.push {R : CompositionSystem N} {V : R.UnitConstraints} {B : R.Lift}
    {F : L.Map R (fun x => x)}
    (u : A.Map B F) (p : F.Preserves U V) (rich : F.FullyFaithful) (s : A.Unital U) :
    B.Unital V :=
  ⟨fun x y => (u.left_square p x y).push (rich ..) (s.left ..),
   fun x y => (u.right_square p x y).push (rich ..) (s.right ..)⟩

end Geometry.Skein.DiskEnhancement.CompositionSystem.Lift

end

end OAI
