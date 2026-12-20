module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Plus

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {G : Sheet}

namespace Shell

variable (S : Shell G)

/-- Interval frames. -/
@[ext] structure Free where
  base : S.F
  slice : G.Slice

def embed (A : S.F) : S.Free := ⟨A, (S.η A).whole⟩

namespace Free
variable {S}

abbrev obj (A : S.Free) : G.Ob := A.slice.obj

def plus (A B : S.Free) : S.Free :=
  ⟨S.plus A.base B.base, A.slice ⊞ B.slice⟩

def sub [G.Reg] (A : S.Free) (X : G.Cut) : S.Free :=
  ⟨A.base, A.slice.thenDo (A.obj.subSlice X)⟩

def quot [G.Coker] (A : S.Free) (X : G.Cut) : S.Free :=
  ⟨A.base, A.slice.thenDo (A.obj.quotSlice X)⟩

def move (A : S.Free) (f : G.Arr) : S.Free :=
  ⟨A.base, A.slice.thenDo ⟨A.obj, A.obj, f.tgt, A.obj.id, f⟩⟩

/-- In the lawful setting, `Ok` is precisely slice validity with regular
endpoints. The closure constructor just allows defining the shell for
arbitrary regularity predicate. -/
inductive Ok (reg : S.F → G.Cut → Prop) : S.Free → Prop
| mk {A : S.Free} : A.slice.Valid → A.slice.host = S.η A.base →
    reg A.base A.slice.lo → reg A.base A.slice.hi → Ok reg A
| plus {A B} : Ok reg A → Ok reg B → Ok reg (A.plus B)

end Free

variable (reg : S.F → G.Cut → Prop)

abbrev free : Shell G where
  F := S.Free
  Ok := Free.Ok reg
  η := Free.obj
  plus := Free.plus
  ok_plus := .plus
  eta_plus _ _ := rfl

def freeShapes [G.Ab] : (S.free reg).Shapes where
  sub := Free.sub
  quot := Free.quot
  move := Free.move

lemma freeStrict [G.Ab] : (S.freeShapes reg).Strict :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

@[simp] lemma free_eta (A : S.Free) : (S.free reg).η A = A.obj := rfl

@[simp] lemma free_plus (A B : S.Free) :
    (S.free reg).plus A B = A.plus B := rfl

@[simp] lemma obj_embed (A : S.F) : (S.embed A).obj = S.η A := rfl

@[simp] lemma embed_plus (A B : S.F) :
    S.embed (S.plus A B) = (S.embed A).plus (S.embed B) := by
  refine Free.ext rfl ?_
  change (S.η (S.plus A B)).whole = (S.η A).whole ⊞ (S.η B).whole
  rw [eta_plus]
  refine Slice.ext rfl rfl rfl ?_ ?_ <;>
    exact (Arr.id_plus_id ..).symm

namespace Box

variable {S} {T R : Shell G} [G.Tensor]
variable (P : S.Box T R)

/-- Product of free frames. -/
def freeBox (A : S.Free) (B : T.Free) : R.Free :=
  ⟨P.box A.base B.base, A.slice * B.slice⟩

@[simp] lemma embed_box (A B) :
    R.embed (P.box A B) = P.freeBox (S.embed A) (T.embed B) := by
  refine Free.ext rfl ?_
  change (R.η (P.box A B)).whole = (S.η A).whole * (T.η B).whole
  rw [eta_box]
  refine Slice.ext rfl rfl rfl ?_ ?_ <;> exact Tensor.id_mul ..

variable (s : S.F → G.Cut → Prop) (t : T.F → G.Cut → Prop) (r : R.F → G.Cut → Prop)

def FreeOK : Prop :=
  ∀ {A B}, (S.free s).Ok A → (T.free t).Ok B →
    (R.free r).Ok (P.freeBox A B)

variable {s t r}

def free (h : P.FreeOK s t r) : (S.free s).Box (T.free t) (R.free r) where
  box := P.freeBox
  ok := h
  eta_box _ _ := rfl

@[simp] lemma free_box (h : P.FreeOK s t r) (A B) :
    (P.free h).box A B = P.freeBox A B := rfl

end Box
end Shell

namespace Chart

section Values
variable {S : Shell G} {V : Type*} [Sub V] (c : Chart S V)

def free : Chart (S.free c.Reg) V where
  D A := {
    Reg := fun X => (S.free c.Reg).Ok A ∧ X ≤ A.obj.full ∧
      c.Reg A.base (A.slice.pull X)
    deg := fun X => c.deg A.base (A.slice.pull X) - c.deg A.base A.slice.lo
  }

lemma free_reg (A X) : c.free.Reg A X ↔
    (S.free c.Reg).Ok A ∧ X ≤ A.obj.full ∧
      c.Reg A.base (A.slice.pull X) := Iff.rfl

lemma free_deg (A X) : c.free.deg A X =
    c.deg A.base (A.slice.pull X) - c.deg A.base A.slice.lo := rfl

lemma map_free {W : Type*} [Sub W] (f : V → W)
    (hf : ∀ a b, f (a - b) = f a - f b) :
    c.free.map f = (c.map f).free := by
  refine congrArg Chart.mk ?_
  funext A
  exact congrArg (Deg.mk _) (funext fun X => hf _ _)

end Values

/-- The free interval extension theorem. -/
class FreeTheory : Prop where
  ok_iff {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → ∀ A, ((S.free c.Reg).Ok A ↔ c.SliceOK A.base A.slice)
  law {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → c.free.Law
  full {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → c.free.Full (S.freeShapes c.Reg)
  sliced {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} {A} :
    c.Law → (S.free c.Reg).Ok A →
      c.free.Sliced (S.embed A.base) A.slice A
  embed_ok {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} {A} :
    c.Law → (S.Ok A ↔ (S.free c.Reg).Ok (S.embed A))
  embed_same {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → ∀ A, (c.free.D (S.embed A)).Same (c.D A)
  closed {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ}
      [G.Length] [G.Ranked] :
    c.Law → c.Closed → c.free.Closed
  freeOK {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.Length] [G.Ranked] [G.ProductLength] {S T R : Shell G}
      {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ} {P : S.Box T R} :
    c.Law → d.Law → e.Law → c.Boxed d e P →
      P.FreeOK c.Reg d.Reg e.Reg
  boxed {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.Length] [G.Ranked] [G.ProductLength] {S T R : Shell G}
      {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ} {P : S.Box T R} :
    c.Law → d.Law → e.Law → c.Boxed d e P →
      ∀ h, c.free.Boxed d.free e.free (P.free h)
  monoidal {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.Length] [G.Ranked] [G.ProductLength] {S : Shell G}
      {c : Chart S ℝ} {P : S.Box S S} {I : S.F} :
    c.Law → c.Monoidal P I →
      ∀ h, c.free.Monoidal (P.free h) (S.embed I)

end Chart
end OAI.NumberTheory.BSD.RADCOM
