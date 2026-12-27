module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.PortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Panorama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FloorChoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System

/-!
# Frames along a path

A Parade is a path of raw rectangle frames. Recall that `Valid` means
strong at some rate. Use a common rate, also witnessing stability
on the faces of our ridges.

The goal will be vanishing along such a path for the positive
complex. We also set up a common testing mesh.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped BSD.P4.Rect.BottomWeight

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} (K : Ridge n) {p : Cfg}
variable (C : Type*) [Category* C] [Abelian C]

structure Parade (r : Rate p) where
  raw : Track n (Raw p C)
  strong (i) : Strong (raw.obj i) r
  stable (i) : StableOn (raw.obj i) r ↑(K.list i)
  iso (i : Fin n) (j) (h : j.face ⊆ K.list (.left i)) :
    IsIso ((raw.map (.back i)).app j)

variable {K C} {r : Rate p}

namespace Parade

variable (P : Parade K C r)

theorem x (i) : Valid (P.raw.obj i) :=
  ⟨_, P.strong i⟩

abbrev V : Pan K (PIP C) :=
  K.pull (fun i => (P.x i).V) (fun a => (P.x _).vhom (P.x _) (P.raw.map a))

end Parade

def Ridge.Long (K : Ridge n) (m : ℤ) : Prop :=
  ∀ i, max 1 m + 10 ≤ (K.list i).card

/-- Common testing mesh. -/
structure Quilt (K : Ridge n) (p : Cfg) where
  axes : Finset ℝ
  le (i) : K.list i ⊆ axes
  mesh : Tests p.Ok axes
  firm : mesh.val.Firm p.span p.bw

namespace Quilt

variable (Q : Quilt K p)

abbrev Part := FaceIx Q.axes

abbrev lift (i) : K.Look i ⥤ Q.Part :=
  (simplexFaceMap (Q.le i)).functor

abbrev stars : Q.Part ⥤ p.Plays := Tests.stars Q.mesh

abbrev star := Q.stars.obj

lemma face (s) : (Q.star s).val.face = s.val := Q.mesh.val.face _

abbrev test (i) := Tests.res Q.mesh (Q.le i)

lemma test_firm (i) : (Q.test i).val.Firm p.span p.bw := by
  obtain ⟨r,h,k⟩ := Q.firm
  exact ⟨r, fun _ h' => h _ (Q.le i h'), fun s => k ((Q.lift i).obj s)⟩

end Quilt

universe u v
/-- Section over an entire quilt. Convenient source of panoramas. -/
structure Sweep (Q : Quilt K p) (D : Type u) [Category.{v} D] where
  row (i : Zig n) : Q.Part ⥤ D
  jump {i j} (a : i ⟶ j) (s) : (row i).obj s ⟶ (row j).obj s
  move {i j} (a : i ⟶ j) {s t} (u : s ⟶ t) :
    (row i).map u ≫ jump a t = jump a s ≫ (row j).map u

variable {Q : Quilt K p} {D E : Type*} [Category* D] [Category* E]

namespace Sweep

attribute [reassoc] move

abbrev pt (X : Sweep Q D) (i) := (X.row i).obj

@[instance_reducible]
def pan (X : Sweep Q D) : Pan K D where
  node i := Q.lift i ⋙ X.row i
  edge {_ j} a := {
    app := fun s => X.jump a ((Q.lift j).obj s)
    naturality := fun _ _ u => X.move a ((Q.lift j).map u)
  }

@[instance_reducible]
def map (X Y : Sweep Q D) (f : ∀ i s, X.pt i s ⟶ Y.pt i s)
    (row : ∀ i {s t} (u : s ⟶ t), (X.row i).map u ≫ f i t = f i s ≫ (Y.row i).map u)
    (jump : ∀ {i j} (a : i ⟶ j) s, X.jump a s ≫ f j s = f i s ≫ Y.jump a s) :
    X.pan ⟶ Y.pan :=
  ⟨fun {i} s => f i ((Q.lift i).obj s), fun _ => row _ _, fun a _ => jump a _⟩

@[instance_reducible]
def post (X : Sweep Q D) (F : D ⥤ E) : Sweep Q E where
  row i := X.row i ⋙ F
  jump a s := F.map (X.jump a s)
  move a _ _ u := by simpa using! F.congr_map (X.move a u)

end Sweep

@[instance_reducible]
def Quilt.sweep (Q : Quilt K p)
    (S : Zig n → p.Plays ⥤ D) (m : ∀ {i j}, (i ⟶ j) → (S i ⟶ S j)) :
    Sweep Q D where
  row i := Q.stars ⋙ S i
  jump a s := (m a).app (Q.star s)
  move a _ _ u := (m a).naturality (Q.stars.map u)

@[instance_reducible]
def Parade.sweep (P : Parade K C r) (Q : Quilt K p)
    (v : Q.Part → Frame p)
    (f : ∀ {s t}, (s ⟶ t) → (v s ⟶ v t))
    (id : ∀ i s, (P.raw.obj i).map (f (𝟙 s)) = 𝟙 _)
    (comp : ∀ i {s t u} (a : s ⟶ t) (b : t ⟶ u),
      (P.raw.obj i).map (f a) ≫ (P.raw.obj i).map (f b) = (P.raw.obj i).map (f (a ≫ b))) :
    Sweep Q C where
  row i := ⟨fun s => (P.raw.obj i).obj (v s), fun a => (P.raw.obj i).map (f a),
    id i, fun a b => (comp i a b).symm⟩
  jump a s := (P.raw.map a).app (v s)
  move a _ _ u := (P.raw.map a).naturality (f u)

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
