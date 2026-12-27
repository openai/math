module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops

/-!
# Changes of grading and differential

`asGraded`, `raise`, `twist`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}
  {E : Sheaf X}

section Graded

/-- Zero the differential. -/
@[instance_reducible] def asGraded (A : Sheaf X) : Sheaf X :=
  { A with
    stalk := fun x => (A.stalk x).asGraded
    good_d := fun _ => A.good_zero _ }

@[simp] theorem asGraded_good {w} : A.asGraded.Good x w ↔ A.Good x w := Iff.rfl

@[simp] theorem asGraded_d (a) : (A.asGraded.stalk x).d a = 0 := rfl

instance [∀ x, Module R (A.stalk x)] : Module R (A.asGraded.stalk x) :=
  (inferInstance : Module R (A.stalk x))

instance [m : ∀ x, Module R (A.stalk x)] [A.Linear R]
    {n : ∀ x, Module R (A.asGraded.stalk x)} [e : Same m n] :
    @Linear _ _ A.asGraded R _ n := by
  obtain rfl := e.eq
  exact ⟨fun x => (inferInstance : (A.stalk x).asGraded.Linear R), @Linear.smul _ _ A R _ _ _⟩

def Map.asGraded (u : A.Map f B i) : A.asGraded.Map f B.asGraded i :=
  ⟨fun y => (u y).asGraded, u.good⟩

theorem Map.asGraded_apply (u : A.Map f B i) (y a) : u.asGraded y a = u y a := rfl

def Pair.asGraded (p : A.Pair D E) : A.asGraded.Pair D.asGraded E.asGraded :=
  ⟨fun x => (p x).asGraded,p.good⟩

theorem Pair.asGraded_apply (p : A.Pair D E) (z a b) :
    p.asGraded z a b = p z a b := rfl

theorem Map.Semilinear.asGraded [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    {σ : R →+* S} {u : A.Map f B i} (h : u.Semilinear σ) :
    u.asGraded.Semilinear σ := h

theorem Pair.Bilinear.asGraded [∀ x, Module R (A.stalk x)] [∀ x, Module R (D.stalk x)]
    [∀ x, Module R (E.stalk x)] {p : A.Pair D E} (h : p.Bilinear R) :
    p.asGraded.Bilinear R :=
  fun x => ⟨(h x).smul_left,(h x).smul_right⟩

theorem pull_asGraded : A.asGraded.pull f = (A.pull f).asGraded := rfl

variable (A)

def ΓGraded : A.Γ.asGraded.Hom A.asGraded.Γ :=
  Γ.lift (fun x => (A.eval x).asGraded) (fun w => (w:A.Γ).good)

@[simp] theorem ΓGraded_apply (w : A.Γ) (z) : A.ΓGraded w z = w z := rfl

theorem ΓGraded_bijective : Function.Bijective A.ΓGraded :=
  ⟨fun _ _ e => Γ.ext fun x => DFunLike.congr_fun e x,
   fun w => ⟨Γ.mk _ w.good w.joint,rfl⟩⟩

theorem ΓGraded_linear (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] [A.Linear R] :
    A.ΓGraded.Linear R := fun _ _ => rfl

abbrev ΓOnGraded (U : Set X) : (A.ΓOn U).asGraded.Hom (A.asGraded.ΓOn U) :=
  (A.restrict U).ΓGraded

variable {A}

@[instance_reducible] def Sub.asGraded (s : A.Sub) : A.asGraded.Sub where
  at_ x := { s x with d_mem' := fun _ _ => (s x).zero_mem }
  stable' := s.stable

theorem Sub.mem_asGraded {s : A.Sub} {a} : a ∈ s.asGraded x ↔ a ∈ s x := Iff.rfl

instance {s : A.Sub} [m : ∀ x, Module R (A.stalk x)] [s.Linear R]
    {n : ∀ x, Module R (A.asGraded.stalk x)} [e : Same m n] :
    @Sub.Linear _ _ _ s.asGraded R _ n := by
  obtain rfl := e.eq
  exact ⟨fun x => ⟨fun r _ h => (s x).smul_mem r h⟩⟩

end Graded

section Raise

/-- Raise degrees by i, twisting the differential. -/
@[instance_reducible] def raise (A : Sheaf X) (i : ℤ) : Sheaf X :=
  { A with
    stalk := fun x => (A.stalk x).raise i
    good_part := fun h j => A.good_part h (j-i)
    good_d := fun h => (A.good_d h).tw i
    bdd := by
      obtain ⟨j,h⟩ := A.bdd
      exact ⟨j+i,fun x => (h x).raise i⟩ }

@[simp] theorem raise_good {w} : (A.raise i).Good x w ↔ A.Good x w := Iff.rfl

theorem raise_d (a) : ((A.raise i).stalk x).d a = tw i ((A.stalk x).d a) := rfl

instance [∀ x, Module R (A.stalk x)] : Module R ((A.raise i).stalk x) :=
  (inferInstance : Module R (A.stalk x))

instance [m : ∀ x, Module R (A.stalk x)] [A.Linear R]
    {n : ∀ x, Module R ((A.raise i).stalk x)} [e : Same m n] :
    @Linear _ _ (A.raise i) R _ n := by
  obtain rfl := e.eq
  exact ⟨fun x => (inferInstance : ((A.stalk x).raise i).Linear R), @Linear.smul _ _ A R _ _ _⟩

theorem GE.raise (h : A.GE i) (j) : (A.raise j).GE (i+j) :=
  fun x => (h x).raise j
theorem LE.raise (h : A.LE i) (j) : (A.raise j).LE (i+j) :=
  fun x => (h x).raise j

@[instance_reducible] def raiser (A : Sheaf X) (i) : A.Hom (A.raise i) i :=
  ⟨fun x => (A.stalk x).raiser i,fun h => h⟩

@[instance_reducible] def lower (A : Sheaf X) (i) : (A.raise i).Hom A (-i) :=
  ⟨fun x => (A.stalk x).lower i,fun h => h⟩

theorem raiser_apply (A : Sheaf X) (i z a) : A.raiser i z a = a := rfl
theorem lower_apply (A : Sheaf X) (i z a) : A.lower i z a = a := rfl

@[simp] theorem lower_raiser (A : Sheaf X) (i z a) :
    (A.lower i).here z ((A.raiser i).here z a) = a := rfl

@[simp] theorem raiser_lower (A : Sheaf X) (i z a) :
    (A.raiser i).here z ((A.lower i).here z a) = a := rfl

theorem bijective_raiser (A : Sheaf X) (i) : (A.raiser i).Bijective :=
  fun _ => Function.bijective_id

theorem bijective_lower (A : Sheaf X) (i) : (A.lower i).Bijective :=
  fun _ => Function.bijective_id

theorem raiser_linear (A : Sheaf X) (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] (i) :
    (A.raiser i).Linear R := fun _ _ _ => rfl
theorem lower_linear (A : Sheaf X) (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] (i) :
    (A.lower i).Linear R := fun _ _ _ => rfl

namespace Map

variable (u : A.Map f B i)

def raiseUnsigned (j) : (A.raise j).Map f (B.raise j) i :=
  ⟨fun y => (u y).raiseUnsigned j, u.good⟩

theorem raiseUnsigned_apply (j y a) : u.raiseUnsigned j y a = u y a := rfl

/-- Act on shifted sheaves; sign as for DG. -/
def raise (j) : (A.raise j).Map f (B.raise j) i where
  at_ y := (u y).raise j
  good' h := ((u.good h).tw (i*j)).congr (.of_forall fun z => ((u z).raise_apply j _).symm)

theorem raise_apply (j y a) : u.raise j y a = tw (i*j) (u y a) :=
  (u y).raise_apply j a

theorem raise_apply₀ (u : A.Map f B) (j y a) : u.raise j y a = u y a := rfl

@[simp] theorem raise_raiser (j y a) :
    (u.raise j).getHere y ((A.raiser j).here (no_index (f y)) a) =
      tw (i*j) (B.raiser j y (u y a)) :=
  u.raise_apply j y a

@[simp] theorem lower_raise (j y a) :
    (B.lower j).here y ((u.raise j).getHere y a) = tw (i*j) (u y (A.lower j (f y) a)) :=
  u.raise_apply j y a

theorem Semilinear.raise [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    {σ : R →+* S} {u : A.Map f B i} (h : u.Semilinear σ) (j) :
    (u.raise j).Semilinear σ :=
  fun y => (h y).raise j

def fromRaise : (A.raise i).Map f B := ⟨fun y => (u y).fromRaise,u.good⟩

def toRaise : A.Map f (B.raise (-i)) := ⟨fun y => (u y).toRaise,u.good⟩

theorem fromRaise_apply (y a) : u.fromRaise y a = u y a := rfl
theorem toRaise_apply (y a) : u.toRaise y a = u y a := rfl

end Map

namespace Pair

variable (p : A.Pair D E) (i j k : ℤ) (e : i+j = k)

def raise : (A.raise i).Pair (D.raise j) (E.raise k) where
  at_ x := (p x).raise i j k e
  good' h m := (p.good ((raise_good.mp h).par j) m).congr
    (.of_forall fun z => ((p z).raise_apply i j k e ..).symm)

theorem raise_apply (z a b) : p.raise i j k e z a b = p z ((A.stalk z).par j a) b :=
  (p z).raise_apply i j k e a b

theorem Bilinear.raise [∀ x, Module R (A.stalk x)] [A.Linear R]
    [∀ x, Module R (D.stalk x)] [∀ x, Module R (E.stalk x)]
    {p : A.Pair D E} (h : p.Bilinear R) :
    (p.raise i j k e).Bilinear R :=
  fun x => (h x).raise i j k e

end Pair

theorem pull_raise : (A.raise i).pull f = (A.pull f).raise i := rfl

variable (A)

def ΓRaise (i) : (A.Γ.raise i).Hom (A.raise i).Γ :=
  (A.raiser i).Γ.fromRaise

theorem ΓRaise_apply (i) (w : A.Γ) (z) : A.ΓRaise i w z = w z := rfl

theorem ΓRaise_bijective (i) : Function.Bijective (A.ΓRaise i) :=
  (A.bijective_raiser i).Γ

theorem ΓRaise_linear (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] [A.Linear R] (i) :
    (A.ΓRaise i).Linear R := fun _ _ => rfl

abbrev ΓOnRaise (U : Set X) (i) : ((A.ΓOn U).raise i).Hom ((A.raise i).ΓOn U) :=
  (A.restrict U).ΓRaise i

variable {A}

@[instance_reducible] def Sub.raise (s : A.Sub) (i) : (A.raise i).Sub where
  at_ x := {
    toAddSubgroup := (s x).toAddSubgroup
    d_mem' := fun _ h => (s x).tw_mem ((s x).d_mem h) i
    part_mem' := fun _ h j => (s x).part_mem h (j-i) }
  stable' := s.stable

theorem Sub.mem_raise {s : A.Sub} {a} : a ∈ s.raise i x ↔ a ∈ s x := Iff.rfl

instance {s : A.Sub} [m : ∀ x, Module R (A.stalk x)] [s.Linear R]
    {n : ∀ x, Module R ((A.raise i).stalk x)} [e : Same m n] :
    @Sub.Linear _ _ _ (s.raise i) R _ n := by
  obtain rfl := e.eq
  exact ⟨fun x => ⟨fun r _ h => (s x).smul_mem r h⟩⟩

def Sub.raiseComparison (s : A.Sub) (i) :
    (s.sheaf.raise i).Hom (s.raise i).sheaf :=
  ((A.raiser i).subMap s (s.raise i) (fun _ _ h => h)).fromRaise

theorem Sub.raiseComparison_coe (s : A.Sub) (i z a) :
    (s.raiseComparison i z a).1 = a.1 := rfl

theorem Sub.raiseComparison_bijective (s : A.Sub) (i) :
    (s.raiseComparison i).Bijective :=
  fun _ => Function.bijective_id

end Raise

section Twist

def SquareZero (δ : A.Hom A 1) : Prop := ∀ x a, δ x (δ x a) = 0

/-- Add a second differential. -/
@[instance_reducible] def twist (A : Sheaf X) (δ : A.Hom A 1) (h : SquareZero δ) : Sheaf X :=
  { A with
    stalk := fun x => (A.stalk x).twist (δ x) (h x)
    good_d := fun k => (A.good_d k).add (δ.good k) }

variable (δ : A.Hom A 1) (h : SquareZero δ)

@[simp] theorem twist_good {w} : (A.twist δ h).Good x w ↔ A.Good x w := Iff.rfl
theorem twist_d (a) : ((A.twist δ h).stalk x).d a = (A.stalk x).d a + δ x a := rfl

instance [∀ x, Module R (A.stalk x)] : Module R ((A.twist δ h).stalk x) :=
  (inferInstance : Module R (A.stalk x))

theorem twist_linear [∀ x, Module R (A.stalk x)] [A.Linear R] (l : δ.Linear R) :
    (A.twist δ h).Linear R :=
  ⟨fun x => DG.twist_linear (l x) (h x), @Linear.smul _ _ A R _ _ _⟩

theorem twist_asGraded : (A.twist δ h).asGraded = A.asGraded := rfl

theorem squareZero_Γ (h : SquareZero δ) (w) : δ.Γ (δ.Γ w) = 0 :=
  Γ.ext fun x => h x (w x)

variable (A)
def ΓTwist : (A.Γ.twist δ.Γ (squareZero_Γ δ h)).Hom (A.twist δ h).Γ :=
  Γ.lift (fun x => (A.eval x).twist δ.Γ (δ x) _ (h x) (fun _ => rfl)) (fun w => (w:A.Γ).good)

theorem ΓTwist_apply (w : A.Γ) (z) : A.ΓTwist δ h w z = w z := rfl

theorem ΓTwist_bijective : Function.Bijective (A.ΓTwist δ h) :=
  ⟨fun _ _ e => Γ.ext fun x => DFunLike.congr_fun e x,
   fun w => ⟨Γ.mk _ w.good w.joint,rfl⟩⟩

variable {A}

def Map.twist (u : A.Map f B i)
    (δ : A.Hom A 1) (δ' : B.Hom B 1) (h h')
    (e : ∀ y a, δ' y (u y a) = tw i (u y (δ (f y) a))) :
    (A.twist δ h).Map f (B.twist δ' h') i :=
  ⟨fun y => (u y).twist _ _ (h _) (h' y) (e y), u.good⟩

theorem Map.twist_apply (u : A.Map f B i)
    (δ : A.Hom A 1) (δ' : B.Hom B 1) (h h' e y a) :
    u.twist δ δ' h h' e y a = u y a := rfl

def Pair.twist (p : A.Pair D E)
    (δ : A.Hom A 1) (δ' : D.Hom D 1) (δ'' : E.Hom E 1) (h h' h'')
    (e : ∀ x a b, δ'' x (p x a b) = p x (δ x a) b + p x ((A.stalk x).odd a) (δ' x b)) :
    (A.twist δ h).Pair (D.twist δ' h') (E.twist δ'' h'') :=
  ⟨fun x => (p x).twist _ _ _ (h x) (h' x) (h'' x) (e x), p.good⟩

theorem Pair.twist_apply (p : A.Pair D E)
    (δ : A.Hom A 1) (δ' : D.Hom D 1) (δ'' : E.Hom E 1) (h h' h'' e z a b) :
    p.twist δ δ' δ'' h h' h'' e z a b = p z a b := rfl

end Twist

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
