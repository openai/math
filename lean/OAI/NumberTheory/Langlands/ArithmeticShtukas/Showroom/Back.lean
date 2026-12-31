module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage
public import OAI.NumberTheory.Langlands.LowFlip
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.AbelOp

/-!
# Stage with opposite

An opposite door is on the literal flipped passive model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}]
  {B D : Cloud} [B.Central] [D.Central]

namespace Stage

def Back (R : Stage B) : Prop :=
  ∃ K : Door B.op (Low.flip R.F),
    ∀ {d} (hd : 0 < d) {X} (u : R.Cut d X) p,
      K.Pair hd (X := X.op) u.op p.op ↔ R.door.Pair hd u p

namespace Back

variable {R : Stage B} (h : R.Back) {d : ℝ} (hd : 0 < d) {X : B.N}

@[instance_reducible] def minus : Stage B.op where
  C := R.C.op
  F := Low.flip R.F
  door := h.choose

lemma pair (u : R.Cut d X) p :
    h.minus.door.Pair hd (X := X.op) u.op p.op ↔ R.door.Pair hd u p :=
  h.choose_spec hd u p

lemma on (u : R.Cut d X) :
    h.minus.door.On hd (X := X.op) u.op ↔ R.door.On hd u := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨Sb.unop p, (h.pair hd _ _).mp ?_⟩
    erw [Sb.op_unop]
    exact hp
  · rintro ⟨p,hp⟩; exact ⟨_,(h.pair hd _ _).mpr hp⟩


lemma full (k : R.Full) : h.minus.Full := by
  intro d hd X u
  have e := (h.on hd (X := (X : B.N.op).unop) (Sb.unop u)).mpr (k hd _)
  erw [Sb.op_unop] at e
  exact e

end Back
end Stage

namespace Frame

variable {I : Type} {U : UFrame I}
  {S : Stage D} {R : Stage B} {f : I → TFun D.N B.N}
  (F : Frame S R U f) (s : S.Back) (r : R.Back)

def Back : Prop :=
  ∃ G : Frame s.minus r.minus U (fun i => (f i).op),
    ∀ {d X} (p : Raw R f d X),
      G.stitch (X := X.op) (fun i => (p i).op) = (F.stitch p).op

namespace Back

variable {F s r}
  (h : F.Back s r) {d : ℝ} {X : D.N}

def minus : Frame s.minus r.minus U (fun i => (f i).op) := h.choose

lemma stitch (p : Raw R f d X) :
    h.minus.stitch (X := X.op) (fun i => (p i).op) = (F.stitch p).op :=
  h.choose_spec p

end Back
end Frame
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
