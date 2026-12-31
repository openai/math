module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse.Light
public import OAI.NumberTheory.Langlands.VitrinePolish
public import OAI.NumberTheory.Langlands.Opp
public import OAI.NumberTheory.Langlands.WireSys.Preamp

/-!
# Through film of the opposite actor
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse

open CategoryTheory.Langlands

open scoped Ac WindowOp
open LatticeModifications Low WireSys

variable [Wires.ExtensionKit.{0, 0}]
  {A : Cloud} [A.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] [StarTensor C] [WindowTensor C]
  {F : TFun A.N (FB C)}

variable [QLinear A.op.C] {D : Dock A F}
variable (L : LampHouse D) (V : D.Burst)

local notation "J" => A.op.armorInner.incl

variable (d : Width)

/-- Wider battery pack at the negative armor center. -/
abbrev pack := V.K.op.after J

def partly := (V.amp d.property).op.post (shutter A d)

omit [StarTensor C] [WindowTensor C] in
theorem partly_dances :
    (partly V d).Dances (.id A.S) (fun X => (A.op.armor.ctrl d).storage (J X)) where
  support {X} i p := A.supports_turnCut d _ _ ((V.dances d.property).support (X := X.unop) i p)
  equiv {m i j} h {X} p := by
    change _ = A.turnCut d ((V.amp d.property).close j _)
    refine (A.move_turnCut d _ m).trans (congrArg _ ?_)
    exact ((V.dances d.property).equiv h (X := X.unop) p).trans
      (congrArg _ (V.K.relocate_op (port F d.property).sys (X := X.unop) h p))

def raw : ((L.lens d).pull J).sys.Amplifier V.K.op ((A.op.armor.port d).pull J).sys :=
  (partly V d).pre ((L.rotate d).inv (L.rotate_surj d))

theorem raw_dances :
    (L.raw V d).Dances (.id _) (fun X => (A.op.armor.ctrl d).storage (J X)) :=
  (partly_dances V d).pre _

theorem raw_close {X : A.N} (i) (p : Sb (win d (F (V.K.bat i ⊗ₒ X)))) :
    (L.raw V d).close i (X := X.op) p.op =
      A.turnCut d ((V.amp d.property).close i p) := by
  refine (congrArg ((L.raw V d).close i (X := X.op)) (L.rotate_toOp d p).symm).trans ?_
  exact congrArg ((partly V d).close i) ((L.rotate d).inv_app (L.rotate_surj d) _)

theorem raw_full : (L.raw V d).Full := by
  intro X z
  obtain ⟨y, rfl⟩ := A.turnCut_surjective d (Y := (X : A.N.op).unop) z
  obtain ⟨i, p, rfl⟩ := V.full d.property y
  exact ⟨i, _, L.raw_close V d _ _⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem clean : (L.raw V d).Polish (L.bulb d) where
  bij := A.op.armorInner.bij
  base {X} x := by
    obtain ⟨p, rfl⟩ := L.rotate_surj d x
    change _ = (partly V d).base ((L.rotate d).inv _ _)
    refine (congrArg _ (L.rotate_toOp d (X := (X : A.N.op).unop) p)).trans ?_
    exact (L.bulb_op d (X := (X : A.N.op).unop) p).trans
      ((congrArg _ (V.base _ _).symm).trans
        (congrArg (partly V d).base.app ((L.rotate d).inv_app (L.rotate_surj d) p).symm))

def rehearsal : (L.lens d).sys.Amplifier (pack V) (A.op.armor.port d).sys :=
  (L.clean V d).lift

theorem closes {X : A.N} (i) (p : Sb (win d (F (V.K.bat i ⊗ₒ X)))) :
    (L.rehearsal V d).close i (X := J X.op) p.op =
      A.turnCut d ((V.amp d.property).close i p) := by
  erw [rehearsal, (L.clean V d).lift_close, ← L.raw_close V d]
  exact congrArg _ ((L.lens d).sys.toPP.map_aid _)

theorem shows {X : A.N} (i) (p : Sb (win d (F (V.K.bat i ⊗ₒ X)))) :
    (A.op.widen d).sb ((L.rehearsal V d).close i (X := J X.op) p.op) =
      ((V.amp d.property).close i p).op := by
  rw [closes]
  exact widen_turn d _

theorem up_actor (X : A.N) {s t : ℝ} (le : s ≤ t) :
    A.op.center.W.up le (J X.op) = (A.W.down le X).op := by
  apply (A.op.center.W.down_epic le _).cancel.mp
  erw [A.op.center.W.down_up]
  exact (congrArg Mor.op (A.W.down_up le X)).symm

theorem feed {c d : Width} (le : c.val ≤ d.val) (i) {Z : A.op.armor.B.N}
    (x : Sb (win d (L.gear ((pack V).bat i ⊗ₒ Z)))) :
    (A.op.widen c).sb ((L.rehearsal V c).close i ((up _ le).pull x)) =
      (A.op.center.W.up le Z).pull ((A.op.widen d).sb ((L.rehearsal V d).close i x)) := by
  obtain ⟨X, rfl⟩ : ∃ X : A.N, J X.op = Z := ⟨_, rfl⟩
  obtain ⟨p, rfl⟩ : ∃ p : Sb (win d (F (V.K.bat i ⊗ₒ X))), p.op = x := ⟨_, Sb.op_unop _⟩
  have e : up (L.gear ((pack V).bat i ⊗ₒ J X.op)) le = (down (F (V.K.bat i ⊗ₒ X)) le).op :=
    up_onOp _ _
  erw [shows, up_actor, e, ← Sb.op_push, ← Sb.op_push, shows, V.down_push]
  rfl

def film : Film A.op L.gear where
  book := V.D
  pack := pack V
  amp d := L.rehearsal V d
  full d := (L.clean V d).full (L.raw_full V d)
  dances d := (L.clean V d).dances (L.raw_dances V d)
  panel le i x := L.feed V le i x

theorem film_base :
    ((L.film V).amp d).base = L.bulb d :=
  (L.clean V d).lift_base

theorem cofinal : (L.film V).pack.Cofinal A.op.armor.B.rank := by
  intro X
  obtain ⟨X, rfl⟩ : ∃ Y : A.N, J Y.op = X := ⟨_, rfl⟩
  intro hx
  obtain ⟨i, Y,⟨u⟩⟩ := V.cofinal X hx
  exact ⟨i, J Y.op,⟨(J).iso (X := (V.K.bat i).op) (Y := (Y ⊗ₒ X).op) u.op.symm⟩⟩

theorem spin_scalar (s) (i) (X : A.op.armor.B.N) :
    ((L.film V).amp d).spin i (X := X) (Y := X) (tau s _) =
      (A.op.scalar d s).app ((A.op.armor.eye d).eval X) := by
  let Z := (L.film V).pack.bat i
  have e : Z ◁ₐ A.op.tick s X = A.op.tick s (Z ⊗ₒ X) := by
    apply (tBraid X Z).hom_isIso.cancel_left.mp
    rw [← A.op.tick_natural, ← A.op.tick_wr]
    exact (tBraid_nat ..).symm
  rw [← A.op.eval_tick, ← L.tick, ← e]
  exact ((L.film V).amp d).tick_passive i _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse
