module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Span.Bridge

/-! # Universal coupon map from the bridge -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

open scoped Ac
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
  {s : Set I} {P : Pre O K s}

namespace Span
variable (S : Span P)

def scriptA : Script S.venue (P.S S.j) where
  map f := stamp f.val.1
  obj x := spot_obj x.dst
  add _ _ := rfl
  seq _ _ := rfl
  unit := rfl
  t _ _ := rfl
  L _ := rfl
  R _ := rfl
  B _ _ := rfl
  A _ _ _ := rfl

def scriptB : Script S.venue.ac.op (P.S S.i) where
  map f := stamp f.unop.val.2
  obj x := spot_obj x.unop.src
  add _ _ := rfl
  seq _ _ := rfl
  unit := rfl
  t _ _ := rfl
  L _ := rfl
  R _ := rfl
  B _ _ := rfl
  A _ _ _ := rfl

def projectA : TFun S.venue (P.venue S.j) := S.scriptA.tfun _

def projectB : TFun S.venue.ac.op (P.venue S.i) := S.scriptB.tfun _

theorem project_linear : VLinear S.projectA := fun _ _ _ _ => rfl

def joint {x y : S.venue} : Mor x y →+ P.V :=
  AddMonoidHom.mk' (fun f => fire f.val.1 x.v) (fun f g => fire_add f.val.1 g.val.1 _)

section
variable {x y z w : S.venue}

lemma joint_src (f : Mor x y) :
    S.joint f = fire f.val.2 y.v := match_sq f

lemma joint_dst (f : Mor x y) :
    S.joint f = fire f.val.1 x.v := rfl

lemma gate_joint (f : Mor x y) :
    P.gate S.i S.j (spot x.src) (spot y.dst) (S.joint f) = S.joint f := by
  change fire (aid x.src) (fire (aid y.dst) (S.joint f)) = _
  rw [joint_dst, fire_aid, ← joint_dst, joint_src, fire_aid]

lemma joint_tensor (f : Mor x y) (g : Mor z w) :
    S.joint (f ⊗ₐ g) = P.t (S.joint f) (S.joint g) :=
  fire_t f.val.1 g.val.1 x.v z.v

end

def channel : PairMap P S.i S.j S.projectB S.projectA where
  ne := S.ne
  val := S.joint
  lives _ := S.local_all _
  pre f g := by
    rw [joint_src, joint_src]
    exact (fire_fire f.val.2 g.val.2 _).symm
  post f g := (fire_fire g.val.1 f.val.1 _).symm
  tensor f g := by
    rw [← joint_tensor]
    exact (S.gate_joint _).symm
  unit := by
    change P.act S.j _ P.u = P.gate S.i S.j (P.S S.i).e (P.S S.j).e P.u
    rw [Pre.gate_apply, P.valid.eu, P.valid.eu]
    exact P.valid.eu _

section
variable {C : Ac} [Tensor C] {B : TFun C.op (P.venue S.i)}
  {A : TFun C (P.venue S.j)} (m : PairMap P S.i S.j B A)

def send (X : C) : S.venue :=
  ⟨B X.op, A X, m.val (aid X), m.input _, m.output _⟩

lemma postA {X Y} (f : Mor X Y) :
    fire (A.map f) (m.val (aid X)) = m.val f :=
  (m.post _ f).symm.trans (by rw [Mor.aid_seq])

def sendAF : AF C S.venue where
  obj := S.send m
  map f := ⟨(A.map f, B.map f.op),
    (S.postA m f).trans ((m.pre f _).symm.trans (by rw [Mor.seq_aid])).symm⟩
  map_aid X := ext_sq (A.map_aid X) (B.map_aid X.op)
  map_seq f g := ext_sq (A.map_seq f g) (B.map_seq g.op f.op)
  map_add f g := ext_sq (A.map_add f g) (B.map_add f.op g.op)

def lift : TFun C S.venue where
  toAF := S.sendAF m
  mul X Y := fuse (B.mul X.op Y.op) (A.mul X Y) (by
    change P.gate S.i S.j _ _ (P.t (m.val (aid X)) (m.val (aid Y))) = m.val (aid _)
    rw [← tMap_aid, m.tensor]
    rfl)
  unit := fuse B.unit A.unit m.unit.symm
  mul_nat f g := component (A.mul_nat f g) (B.op.mul_nat f g)
  assoc X Y Z := component (A.assoc X Y Z) (B.op.assoc X Y Z)
  braid X Y := component (A.braid X Y) (B.op.braid X Y)
  lunit X := component (A.lunit X) (B.op.lunit X)
  runit X := component (A.runit X) (B.op.runit X)

lemma channel_lift {X Y} (f : Mor X Y) :
    S.channel.val ((S.lift m).map f) = m.val f :=
  S.postA m f

lemma lift_faithful (h : A.Faithful) : (S.lift m).Faithful := by
  intro X Y f g e
  exact h (congrArg out e)

end

lemma lift_linear {C : Venue O} {B : TFun C.ac.op (P.venue S.i)}
    {A : TFun C (P.venue S.j)} (m : PairMap P S.i S.j B A)
    (l : VLinear A) (l' : VLinear (C := C.op) B) :
    VLinear (S.lift m) :=
  fun _ _ a f => ext_sq (l a f) (l' a f.op)

end Span
end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
