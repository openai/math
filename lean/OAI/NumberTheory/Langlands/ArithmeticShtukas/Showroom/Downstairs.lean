module

public import OAI.NumberTheory.Langlands.ShowroomReverse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.DoorCenter

/-! # The opposite brewed cloud -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac WindowOp

variable [Serre.Available.{0}] [Brew] {I : Type} (B : Cloud) [B.Central] (U : UFrame I)

abbrev house := U.brew fun _ => B
abbrev loft := (house B U).op

abbrev room (i : I) : TFun (loft B U).N B.op.N := (passT B U i).op

abbrev FloorMat (X Y : (loft B U).N) :=
  ∀ i, B.op.W.Mat (room B U i X) (room B U i Y)

def sendMat (X Y) (f : FloorMat B U X Y) : (loft B U).W.Mat X Y :=
  (house B U).W.mop (U.bmat _ Y.unop X.unop fun i => B.W.munop (f i))

variable (X Y Z : (loft B U).N) (f : FloorMat B U X Y)

lemma sendMat_wire (u : Mor X Y) :
    sendMat B U X Y (fun i => B.op.W.wire.map ((room B U i).map u)) =
      (loft B U).W.wire.map u :=
  congrArg (house B U).W.mop (U.bmat_wire _ _ _ (Mor.unop u))

lemma sendMat_seq (g : FloorMat B U Y Z) :
    sendMat B U X Z (fun i => f i ≫ₐ g i) = sendMat B U X Y f ≫ₐ sendMat B U Y Z g :=
  congrArg (house B U).W.mop (U.bmat_seq _ _ _ _
    (fun i => B.W.munop (g i)) (fun i => B.W.munop (f i)))

lemma sendMat_add (g : FloorMat B U X Y) :
    sendMat B U X Y (fun i => f i + g i) = sendMat B U X Y f + sendMat B U X Y g :=
  congrArg (house B U).W.mop (U.bmat_add _ _ _
    (fun i => B.W.munop (f i)) (fun i => B.W.munop (g i)))

lemma sendMat_wr :
    sendMat B U (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun i => B.op.R.active.wr (f i) (room B U i Z)) =
      (loft B U).R.active.wr (sendMat B U X Y f) Z := by
  apply (house B U).W.outOp_injective
  erw [(house B U).R.outOp_wr]
  refine Eq.trans ?_ (congrArg Mor.op (U.bmat_wr _ Y.unop X.unop Z.unop
    (fun i => B.W.munop (f i))))
  refine congrArg Mor.op (U.bmat_congr _ _ _ _ _ (fun i => ?_))
  exact congrArg Mor.unop (B.R.outOp_wr (f i) (room B U i Z))

lemma sendMat_empty (h : ∀ i, B.op.R.stored.Supports ⊥ (f i)) :
    (loft B U).R.stored.Supports ⊥ (sendMat B U X Y f) :=
  (oppMat _).mpr (U.supports_bmat _ _ _ _ (fun _ => ⊥)
    (.of_forall fun i => (oppMat _).mp (h i)))

abbrev FloorSub (d) (X : (loft B U).N) :=
  ∀ i, Sb (B.op.W.eval d (room B U i X))

def sendSub (d) (X) (p : FloorSub B U d X) : Sb ((loft B U).W.eval d X) :=
  (U.bsub _ d X.unop fun i => Sb.unop (p i)).op

variable (d : ℝ)

lemma sendSub_push (p) :
    sendSub B U d Y (fun i => (B.op.W.coeff (f i) d).push (p i)) =
      ((loft B U).W.coeff (sendMat B U X Y f) d).push (sendSub B U d X p) := by
  change _ = (U.bedge _ d d Y.unop X.unop
    (fun i => Mor.unop (B.op.W.coeff (f i) d))).op.push (U.bsub _ d _ _).op
  erw [← Sb.op_pull, ← U.bsub_pull]
  refine congrArg Sb.op (congrArg (U.bsub _ d Y.unop) (funext fun i => ?_))
  exact Sb.unop_push ..

lemma sendSub_pull (p) :
    sendSub B U d X (fun i => (B.op.W.coeff (f i) d).pull (p i)) =
      ((loft B U).W.coeff (sendMat B U X Y f) d).pull (sendSub B U d Y p) := by
  change _ = (U.bedge _ d d Y.unop X.unop
    (fun i => Mor.unop (B.op.W.coeff (f i) d))).op.pull (U.bsub _ d _ _).op
  erw [← Sb.op_push, ← U.bsub_push]
  refine congrArg Sb.op (congrArg (U.bsub _ d X.unop) (funext fun i => ?_))
  exact Sb.unop_pull ..

abbrev Mid (A : Cloud) (X Y : A.N) :=
  Mor (A.intoCenter.F X) (A.intoCenter.F Y)

abbrev FloorMid (X Y : (loft B U).N) :=
  ∀ i, Mid B.op (room B U i X) (room B U i Y)

def send (X Y) (f : FloorMid B U X Y) : Mid (loft B U) X Y :=
  (loft B U).R.stored.centerMk
    (sendMat B U X Y fun i => B.op.R.stored.coeArrow (f i))
    (sendMat_empty B U X Y _ fun i => B.op.R.stored.supports_coeArrow (f i))

lemma send_wire (u : Mor X Y) :
    send B U X Y (fun i => B.op.intoCenter.F.map ((room B U i).map u)) =
      (loft B U).intoCenter.F.map u :=
  (loft B U).R.stored.center_ext (sendMat_wire B U X Y u)

variable (f : FloorMid B U X Y)

lemma send_seq (g : FloorMid B U Y Z) :
    send B U X Z (fun i => f i ≫ₐ g i) = send B U X Y f ≫ₐ send B U Y Z g :=
  (loft B U).R.stored.center_ext (sendMat_seq B U X Y Z _ _)

lemma send_add (g : FloorMid B U X Y) :
    send B U X Y (fun i => f i + g i) = send B U X Y f + send B U X Y g :=
  (loft B U).R.stored.center_ext (sendMat_add B U X Y _ _)

lemma send_wr :
    send B U (X ⊗ₒ Z) (Y ⊗ₒ Z)
      (fun i => f i ▷ₐ B.op.intoCenter.F (room B U i Z)) =
        send B U X Y f ▷ₐ (loft B U).intoCenter.F Z := by
  apply (loft B U).R.stored.center_ext
  erw [(loft B U).R.stored.coeArrow_wr]
  refine Eq.trans ?_ (sendMat_wr B U X Y Z fun i => B.op.R.stored.coeArrow (f i))
  exact congrArg (sendMat B U _ _) (funext fun i => B.op.R.stored.coeArrow_wr ..)

abbrev Stage.edge [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] (S : Stage A)
    (d : ℝ) {X Y : A.N} (f : Mid A X Y) :
    Mor (win d (S.F X)) (win d (S.F Y)) :=
  (Low.eval S.door.recenter d).map f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
