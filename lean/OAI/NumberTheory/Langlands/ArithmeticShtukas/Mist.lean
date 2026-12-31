module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Picture
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hinge
public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# Through mist: dispatching annual markers to absolute air

Across two systems of years we have a cut comparison (`Hinge`).
Here we prepare to extend this to an exact length-preserving
functor for the category of air (bulk plan), including
unbounded objects. See `Link`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist

open Filter LatticeModifications Icarus WireSys
open scoped Ac ENNReal _root_.Topology

variable {I J : Type} {K : Ac.{0}} [Tensor K]
variable {U : UFrame I} {V : UFrame J}

structure Beacon (K : Ac.{0}) [Tensor K] (U : UFrame I) where
  c : I → Canvas K
  bulk : Bulk U (fun i => (c i).H.C)

abbrev Straws (I : Type) (K : Ac.{0}) := Ac.pi (fun _ : I => K)

abbrev cull (b : U.Branch V) (K : Ac.{0}) : AF (Straws I K) (Straws J K) :=
  AF.pi (fun j => Ac.eval _ (b.base j))

namespace Beacon

variable (S : Beacon K U)
variable {X Y : Straws I K}

abbrev f (i) := (S.c i).see
abbrev p (i) := (S.c i).port
abbrev sys (i) := (S.c i).sys
abbrev stipend (i) := S.bulk.factor i * (S.p i).W
abbrev plan := S.bulk.plan

abbrev Cuts (X : Straws I K) := ∀ i, Sb (S.f i (X i))

abbrev push (f : Mor X Y) (x : S.Cuts X) : S.Cuts Y :=
  fun i => ((S.f i).map ((Ac.eval _ i).map f)).push (x i)

abbrev pull (f : Mor Y X) (x : S.Cuts X) : S.Cuts Y :=
  fun i => ((S.f i).map ((Ac.eval _ i).map f)).pull (x i)

variable [Serre.Available.{0}]

abbrev world := S.plan.cat

abbrev send : AF (Straws I K) S.world :=
  S.plan.into (fun i => (Ac.eval _ i).seq (S.f i)) (fun _ => trivial)

abbrev fuse (x : S.Cuts X) : Sb (S.send X) :=
  S.plan.sub (S.send X) x

end Beacon

variable {S : Beacon K U} {T : Beacon K V} {b : U.Branch V}
variable {X Y : Straws I K}

structure Dispatch (S : Beacon K U) (T : Beacon K V) (b : U.Branch V)
    extends Hinge b S.sys T.sys

abbrev Rows (T : Beacon K V) (X : Straws I K) := ∀ i j, Sb (T.f j (X i))

variable (θ : Dispatch S T b)

structure Valid (θ : Dispatch S T b) : Prop where
  spans : ∀ᶠ i in U.f, (S.f i).SubquotDense
  stip : ∀ᶠ i in U.f,
    Tendsto T.stipend (b.over i).f (𝓝 (S.stipend i))

def Tracks (x : S.Cuts X) (y : T.Cuts (cull b K X)) : Prop :=
  ∃ w : Rows T X, y = (fun j => w (b.base j) j) ∧
    ∀ᶠ i in U.f, (θ.raw i).rel (x i) (w i)

section
variable [Serre.Available.{0}]

structure Link where
  α : AF S.world T.world
  exact : α.Exact
  value (W) : elen _ (α W) = elen _ W
  η : AI (S.send.seq α) ((cull b K).seq T.send)
  cuts {X : Straws I K} {x : S.Cuts X} {y : T.Cuts (cull b K X)} :
    Tracks θ x y →
      (η.app X).hom.push (α.sub (S.fuse x)) = T.fuse y

end
namespace Dispatch

lemma lifts (x : S.Cuts X) : ∃ y, Tracks θ x y := by
  let w : Rows T X := fun i => (θ.raw i).lift (x i)
  exact ⟨_, w, rfl, θ.valid.mono fun _ h => h.lift_rel _⟩

lemma top (X : Straws I K) : Tracks θ (⊤ : S.Cuts X) ⊤ :=
  ⟨⊤,rfl,θ.valid.mono fun _ h => h.top⟩

lemma bot (X : Straws I K) : Tracks θ (⊥ : S.Cuts X) ⊥ :=
  ⟨⊥,rfl,θ.valid.mono fun _ h => h.bot⟩

variable {x x' : S.Cuts X} {y y' : T.Cuts (cull b K X)}

lemma push (f : Mor X Y) (h : Tracks θ x y) :
    Tracks θ (S.push f x) (T.push ((cull b K).map f) y) := by
  obtain ⟨w,rfl,h⟩ := h
  refine ⟨fun i j => ((T.f j).map ((Ac.eval _ i).map f)).push (w i j), rfl, ?_⟩
  filter_upwards [θ.valid,h] with i hi u
  exact hi.map ((Ac.eval _ i).map f) u

lemma pull (f : Mor Y X) (h : Tracks θ x y) :
    Tracks θ (S.pull f x) (T.pull ((cull b K).map f) y) := by
  obtain ⟨w,rfl,h⟩ := h
  refine ⟨fun i j => ((T.f j).map ((Ac.eval _ i).map f)).pull (w i j), rfl, ?_⟩
  filter_upwards [θ.valid,h] with i hi u
  exact hi.pre ((Ac.eval _ i).map f) u

lemma inf (h : Tracks θ x y) (h' : Tracks θ x' y') :
    Tracks θ (x ⊓ x') (y ⊓ y') := by
  obtain ⟨w,rfl,h⟩ := h
  obtain ⟨w',rfl,h'⟩ := h'
  refine ⟨w ⊓ w',rfl,?_⟩
  filter_upwards [θ.valid,h,h'] with i hi u v
  exact hi.inf u v

lemma sup (h : Tracks θ x y) (h' : Tracks θ x' y') :
    Tracks θ (x ⊔ x') (y ⊔ y') := by
  obtain ⟨w,rfl,h⟩ := h
  obtain ⟨w',rfl,h'⟩ := h'
  refine ⟨w ⊔ w',rfl,?_⟩
  filter_upwards [θ.valid,h,h'] with i hi u v
  exact hi.sup u v

end Dispatch

private lemma raw {R : I → WireSys K} {Z : J → WireSys K}
    (k : Hinge b R Z) {P : I → K} {x : ∀ i, (R i).pred (P i)}
    {y : ∀ j, (Z j).pred (P (b.base j))} (h : k.Lifts P x y) :
    ∃ w : ∀ i j, (Z j).pred (P i), y = (fun j => w (b.base j) j) ∧
      ∀ᶠ i in U.f, (k.raw i).rel (x i) (w i) := by
  classical
  let w i j := if e : b.base j = i then
    localize b (fun i j => (Z j).pred (P i)) y i j e else ⊥
  have e : y = fun j => w (b.base j) j :=
    funext (fun j => by simp [w, localize])
  exact ⟨w,e,(Hinge.raw_test w).mp (e ▸ h)⟩

lemma track {x : S.Cuts X} {y : T.Cuts (cull b K X)}
    (h : θ.Lifts X x y) : Tracks θ x y :=
  (raw θ.toHinge h :)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
