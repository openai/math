module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
public import OAI.NumberTheory.Langlands.ThroughOp

/-!
# Static assembly of active arrows

First in the positive orientation (to the actor), then in the
opposite (which uses its own acting categories).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Static

open Display
open scoped Ac

variable [Serre.Available.{0}] [Brew] [Blend]
    {I L : Type} {U : UFrame I} {V : UFrame L}
    {D : DiskChart} {B : Cloud} [B.Central] [Abel B.C.op]
    {S : Slots B D V} {a : Band D}
    (R : Rig S a U) [Abel R.actor.C.op]

section Positive

omit [B.Central] [Abel B.C.op] [Abel R.actor.C.op]

abbrev map (i : I) : AF R.actor.N B.N := U.pass (fun _ => B) i

abbrev Strips (X Y : R.actor.N) :=
  (i : I) → B.W.Mat (map R i X) (map R i Y)

variable {X Y Z : R.actor.N}

def pick (f : Strips R X Y) : R.actor.W.Mat X Y :=
  R.static.mat (U.bmat _ X Y f)

theorem pick_seq (f : Strips R X Y) (g : Strips R Y Z) :
    pick R (fun i => f i ≫ₐ g i) = pick R f ≫ₐ pick R g := by
  unfold pick
  rw [U.bmat_seq,R.static.mat_seq]

theorem pick_wire (f : Mor X Y) :
    pick R (fun i => B.W.wire.map ((map R i).map f)) =
      R.actor.W.wire.map f := by
  unfold pick map
  rw [U.bmat_wire]
  exact R.static.mat_wire f

theorem pick_zero :
    pick R (fun _ => 0 : Strips R X Y) = 0 := by
  unfold pick
  rw [U.bmat_zero,R.static.mat_zero]

theorem pick_aid :
    pick R (fun _ => aid _ : Strips R X X) = aid _ := by
  unfold pick
  rw [U.bmat_aid]
  exact R.static.mat_aid _

theorem pick_wr (f : Strips R X Y) (Z : R.actor.N) :
    pick R (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (fun i => B.R.active.wr (f i) (map R i Z)) =
      R.actor.R.active.wr (pick R f) Z := by
  unfold pick map
  rw [U.bmat_wr]
  have h := R.static.wr_square (U.bmat _ X Y f) Z
  change _ ≫ₐ R.actor.W.wire.map (aid _) = R.actor.W.wire.map (aid _) ≫ₐ _ at h
  simp only [AF.map_aid,Mor.seq_aid,Mor.aid_seq] at h
  exact h.symm

/-- Store compatibility (static rig). -/
def Moves := ∀ m, R.static.Move m m

theorem pick_supports (h : Moves R) {f : Strips R X Y} {r : I → B.S.Region}
    (k : ∀ i, B.R.stored.Supports (r i) (f i)) :
    R.actor.R.stored.Supports (U.cls r) (pick R f) := by
  intro j l e
  unfold pick
  have q := U.supports_bmat _ _ _ f r (.of_forall k)
  rw [← h j, ← h l, q e]

end Positive

abbrev each (i : I) : AF R.actor.op.N B.op.N := (map R i).op

abbrev Parts (X Y : R.actor.op.N) :=
  (i : I) → B.op.W.Mat (each R i X) (each R i Y)

variable {X Y Z : R.actor.op.N}

def scoop (f : Parts R X Y) : R.actor.op.W.Mat X Y :=
  R.actor.W.mop (pick R (fun i => B.W.munop (f i)))

theorem scoop_zero :
    scoop R (fun _ => 0 : Parts R X Y) = 0 :=
  congrArg R.actor.W.mop (pick_zero R (X := Y.unop) (Y := X.unop))

theorem scoop_aid :
    scoop R (fun _ => aid _ : Parts R X X) = aid _ :=
  congrArg R.actor.W.mop (pick_aid R (X := X.unop))

theorem scoop_seq (f : Parts R X Y) (g : Parts R Y Z) :
    scoop R (fun i => f i ≫ₐ g i) = scoop R f ≫ₐ scoop R g :=
  congrArg R.actor.W.mop (pick_seq R (X := Z.unop) (Y := Y.unop) (Z := X.unop)
    (fun i => B.W.munop (g i)) (fun i => B.W.munop (f i)))

theorem scoop_wire (f : Mor X Y) :
    scoop R (fun i => B.op.W.wire.map ((each R i).map f)) =
      R.actor.op.W.wire.map f :=
  congrArg R.actor.W.mop (pick_wire R (Mor.unop f))

theorem scoop_iso (f : Parts R X Y) (h : ∀ i, (f i).IsIso) :
    (scoop R f).IsIso := by
  choose g a b using h
  exact ⟨scoop R g,by rw [← scoop_seq,funext a,scoop_aid],by rw [← scoop_seq,funext b,scoop_aid]⟩

omit [Serre.Available] [Brew] [Blend] in
private theorem un_wr (C : Cloud) [C.Central] [Abel C.C.op]
    {X Y : C.op.N} (f : C.op.W.Mat X Y) (Z : C.op.N) :
    C.W.munop (C.op.R.active.wr f Z) = C.R.active.wr (C.W.munop f) Z.unop :=
  congrArg Mor.unop (C.R.outOp_wr f Z)

theorem scoop_wr (f : Parts R X Y) (Z : R.actor.op.N) :
    scoop R (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (fun i => B.op.R.active.wr (f i) (each R i Z)) =
      R.actor.op.R.active.wr (scoop R f) Z := by
  have h := un_wr R.actor (scoop R f) Z
  change _ = R.actor.R.active.wr (pick R _) Z.unop at h
  erw [← pick_wr] at h
  unfold scoop
  have e : (fun i => B.W.munop (B.op.R.active.wr (f i) (each R i Z)) :
          Strips R (Y.unop ⊗ₒ Z.unop) (X.unop ⊗ₒ Z.unop)) =
        fun i => B.R.active.wr (B.W.munop (f i)) (map R i Z.unop) :=
    funext fun i => un_wr B (f i) _
  erw [e]
  exact congrArg R.actor.W.mop h.symm

theorem scoop_wl (f : Parts R X Y) (Z : R.actor.op.N) :
    scoop R (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y) (fun i => B.op.R.active.wl (each R i Z) (f i)) =
      R.actor.op.R.active.wl Z (scoop R f) := by
  unfold Active.wl
  erw [← scoop_wire,← scoop_wire,← scoop_wr,← scoop_seq,← scoop_seq]
  rfl

omit [Serre.Available] [Brew] [Blend] in
private theorem un_support (C : Cloud) [C.Central] [Abel C.C.op]
    {X Y : C.op.N} {f : C.op.W.Mat X Y} {r} (h : C.op.R.stored.Supports r f) :
    C.R.stored.Supports r (C.W.munop f) := by
  intro m n e
  exact ((congrArg Mor.unop (C.R.outOp_move f m)).symm.trans
    (congrArg C.W.munop (h e))).trans (congrArg Mor.unop (C.R.outOp_move f n))

theorem scoop_supports (h : Moves R) {f : Parts R X Y} {r : I → B.S.Region}
    (k : ∀ i, B.op.R.stored.Supports (r i) (f i)) :
    R.actor.op.R.stored.Supports (U.cls r) (scoop R f) := by
  have g := pick_supports R h (X := Y.unop) (Y := X.unop)
    (f := fun i => B.W.munop (f i)) (fun i => un_support B (k i))
  exact R.actor.R.supports_of_outOp (fun _ _ e => congrArg Mor.op (g e))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Static
