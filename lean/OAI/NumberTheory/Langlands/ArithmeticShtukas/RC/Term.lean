module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ATBasic

/-! Mixed coefficient words on shared wires. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {N I L D E K : Ac.{0}}
  [Tensor N] [Tensor I] [Tensor L] [Tensor K]

/-- Mixed expression. -/
inductive Word (i : TFun N I) (l : TFun N L) : N → N → Type where
| act {X Y} : Mor (i X) (i Y) → Word i l X Y
| low {X Y} : Mor (l X) (l Y) → Word i l X Y
| add {X Y} : Word i l X Y → Word i l X Y → Word i l X Y
| seq {X Y Z} : Word i l X Y → Word i l Y Z → Word i l X Z

variable {i : TFun N I} {l : TFun N L} {X Y Z : N}

/-- Interpretation of letters (also used in arithmetic specializations). -/
structure Subst (i : TFun N I) (l : TFun N L) (w : N → D) where
  act {X Y : N} : Mor (i X) (i Y) → Mor (w X) (w Y)
  low {X Y : N} : Mor (l X) (l Y) → Mor (w X) (w Y)


namespace Subst
variable {w : N → D}

def eval (s : Subst i l w) (p : Word i l X Y) : Mor (w X) (w Y) :=
  Word.rec (motive := fun X Y _ => Mor (w X) (w Y))
    s.act s.low (fun _ _ a b => a+b) (fun _ _ a b => a ≫ₐ b) p

def post (s : Subst i l w) (F : AF D E) : Subst i l (fun X => F (w X)) :=
  ⟨fun a => F.map (s.act a), fun g => F.map (s.low g)⟩

variable (s : Subst i l w)

@[simp] theorem eval_act (a : Mor (i X) (i Y)) : s.eval (.act a) = s.act a := rfl
@[simp] theorem eval_low (g : Mor (l X) (l Y)) : s.eval (.low g) = s.low g := rfl
@[simp] theorem eval_add (p q : Word i l X Y) : s.eval (.add p q) = s.eval p + s.eval q := rfl
@[simp] theorem eval_seq (p : Word i l X Y) (q : Word i l Y Z) :
    s.eval (.seq p q) = s.eval p ≫ₐ s.eval q := rfl

theorem eval_post (F : AF D E) (p : Word i l X Y) :
    (s.post F).eval p = F.map (s.eval p) := by
  induction p with
  | act | low => rfl
  | add _ _ a b => rw [eval_add,eval_add,a,b,F.map_add]
  | seq _ _ a b => rw [eval_seq,eval_seq,a,b,F.map_seq]


end Subst

abbrev LowSet (l : TFun N L) := ∀ {X Y}, Mor (l X) (l Y) → Prop

def Word.Uses (G : LowSet l) (p : Word i l X Y) : Prop :=
  Word.rec (motive := fun _ _ _ => Prop) (fun _ => True) G
    (fun _ _ => And) (fun _ _ => And) p

open Subst in
theorem Subst.intertwine {w w' : N → D} {s : Subst i l w} {t : Subst i l w'}
    {G : LowSet l} (e : ∀ X, Mor (w X) (w' X))
    (ha : ∀ ⦃X Y⦄ (f : Mor (i X) (i Y)), s.act f ≫ₐ e Y = e X ≫ₐ t.act f)
    (hg : ∀ ⦃X Y⦄ (g : Mor (l X) (l Y)), G g → s.low g ≫ₐ e Y = e X ≫ₐ t.low g)
    {p : Word i l X Y} (h : p.Uses G) :
    s.eval p ≫ₐ e Y = e X ≫ₐ t.eval p := by
  induction p with
  | act => exact ha _
  | low => exact hg _ h
  | add _ _ a b => rw [eval_add, eval_add, Mor.add_seq, Mor.seq_add, a h.1, b h.2]
  | seq _ _ a b =>
    rw [eval_seq, eval_seq, Mor.seq_assoc, b h.2, ← Mor.seq_assoc, a h.1, Mor.seq_assoc]

structure Arm (i : TFun N I) (b : TFun N K) where
  leg : TFun I K
  link : TI (i.seq leg) b


structure Arena (i : TFun N I) (l : TFun N L) (K : Ac.{0}) [Tensor K] where
  wire : TFun N K
  active : Arm i wire
  low : Arm l wire

variable {b : TFun N K}

def armWhisker (i : TFun N I) (f : Mor (i X) (i Y)) (Z : N) :
    Mor (i (X ⊗ₒ Z)) (i (Y ⊗ₒ Z)) :=
  (i.mul X Z).inv ≫ₐ (f ▷ₐ i Z) ≫ₐ (i.mul Y Z).hom

namespace Arm

variable (a : Arm i b)

def cast (f : Mor (i X) (i Y)) : Mor (b X) (b Y) :=
  (a.link.app X).inv ≫ₐ a.leg.map f ≫ₐ (a.link.app Y).hom

theorem cast_map (f : Mor X Y) : a.cast (i.map f) = b.map f :=
  (a.link.toAI.inv_conj f).symm

theorem cast_sq (f : Mor (i X) (i Y)) :
    (a.link.app X).hom ≫ₐ a.cast f = a.leg.map f ≫ₐ (a.link.app Y).hom := by
  unfold cast
  rw [IsoA.hom_inv_seq]

private def linkMul (X Y) :
    IsoA (a.leg (i X) ⊗ₒ a.leg (i Y)) (b (X ⊗ₒ Y)) :=
  ((i.seq a.leg).mul X Y).trans (a.link.app _)

private theorem linkMul_hom (X Y) :
    (linkMul a X Y).hom = (a.link.app X).hom ⊗ₐ (a.link.app Y).hom ≫ₐ (b.mul X Y).hom :=
  a.link.mul X Y

private theorem linkMul_cast (f : Mor (i X) (i Y)) (Z) :
    (linkMul a X Z).hom ≫ₐ a.cast (armWhisker i f Z) =
      a.leg.map f ▷ₐ a.leg (i Z) ≫ₐ (linkMul a Y Z).hom := by
  change (((a.leg.mul _ _).hom ≫ₐ a.leg.map (i.mul _ _).hom) ≫ₐ
    (a.link.app _).hom) ≫ₐ _ =
    _ ≫ₐ ((a.leg.mul _ _).hom ≫ₐ a.leg.map (i.mul _ _).hom) ≫ₐ (a.link.app _).hom
  rw [Mor.seq_assoc, a.cast_sq, Mor.seq_assoc, ← Mor.seq_assoc (a.leg.map _),
    ← a.leg.map_seq, armWhisker, IsoA.hom_inv_seq, a.leg.map_seq]
  rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc, ← a.leg.mul_nat_right, Mor.seq_assoc]

theorem castWhisker (f : Mor (i X) (i Y)) (Z) :
    (b.mul _ _).hom ≫ₐ a.cast (armWhisker i f Z) =
      a.cast f ▷ₐ b Z ≫ₐ (b.mul Y Z).hom := by
  apply ((a.link.app X).tensor (a.link.app Z)).hom_isIso.cancel_left.mp
  change _ ⊗ₐ _ ≫ₐ _ = _ ⊗ₐ _ ≫ₐ _
  rw [← Mor.seq_assoc, ← a.linkMul_hom, a.linkMul_cast,
    a.linkMul_hom, ← Mor.seq_assoc, ← Mor.seq_assoc, tMap_seq_tMap, tMap_seq_tMap, a.cast_sq]
  simp

end Arm

def Word.wire (f : Mor X Y) : Word i l X Y := .act (i.map f)

def Word.whisker (p : Word i l X Y) (Z : N) : Word i l (X ⊗ₒ Z) (Y ⊗ₒ Z) :=
  Word.rec (motive := fun x y _ => Word i l (x ⊗ₒ Z) (y ⊗ₒ Z))
    (fun a => .act (armWhisker _ a Z))
    (fun g => .low (armWhisker _ g Z))
    (fun _ _ => .add)
    (fun _ _ => .seq) p

namespace Arena

variable (R : Arena i l K)

def sub : Subst i l R.wire := ⟨R.active.cast,R.low.cast⟩

theorem eval_wire (f : Mor X Y) :
    R.sub.eval (.wire f) = R.wire.map f :=
  R.active.cast_map f

theorem eval_whisker (p : Word i l X Y) (Z) :
    (R.wire.mul X Z).hom ≫ₐ R.sub.eval (p.whisker Z) =
      R.sub.eval p ▷ₐ R.wire Z ≫ₐ (R.wire.mul Y Z).hom := by
  induction p with
  | act => exact R.active.castWhisker _ _
  | low => exact R.low.castWhisker _ _
  | add _ _ a b =>
    change _ ≫ₐ (R.sub.eval _ + R.sub.eval _) = _
    unfold Word.whisker at a b
    rw [Mor.seq_add,a,b, Subst.eval_add, add_tMap, Mor.add_seq]
  | seq _ _ a b =>
    change _ ≫ₐ R.sub.eval _ ≫ₐ R.sub.eval _ = _
    unfold Word.whisker at a b
    rw [← Mor.seq_assoc, a, Mor.seq_assoc, b, Subst.eval_seq, wr_seq, Mor.seq_assoc]

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
