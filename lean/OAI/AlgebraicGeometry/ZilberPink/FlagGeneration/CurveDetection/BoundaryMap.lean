module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-!
# Boundary morphisms preserving the normal parameter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Tangent Filter _root_.Topology
open scoped unitInterval

variable {D U D' U' : Hall}

namespace Coast

structure Arrow (C : Coast D U) (C' : Coast D' U') where
  face : Hom D D'
  full : Hom C.F C'.F
  out : Pass U U'
  t : full.ψ C'.t = C.t
  base : C'.base.comp face = full.comp C.base
  loc : C'.loc.comp out.toHom = full.comp C.loc

namespace Arrow
variable {C : Coast D U} {C' : Coast D' U'}
  (f : Arrow C C') {x y : D.Pt}

def square : C.edge.Square C'.edge where
  ambient := f.full.ψ
  face := f.face.ψ
  openMap := f.out.ψ
  pos := Nat.zero_lt_one
  power := by rw [pow_one]; exact f.t
  onFace := congrArg Hom.ψ f.base
  onOpen := congrArg Hom.ψ f.loc

lemma wet (u) : C'.wet (f.out.lift u) = f.full.pt (C.wet u) := by
  unfold Coast.wet
  rw [f.out.loc_lift]
  exact congrArg (fun h => h.pt (U.loc u)) f.loc

def send (a : C.Wave x) : C'.Wave (f.face.pt x) where
  ray := ⟨(compC f.full.ψ) ∘ a.ray.point, a.ray.z⟩
  lift := f.out.lift ∘ a.lift
  cont := f.out.lift.continuous.comp_continuousOn a.cont
  loc i hi := by
    change ((a.ray.point i).comp f.full.ψ) = _
    rw [a.loc _ hi]
    exact congrArg (forget C'.F) (f.wet _).symm
  runs := {
    start := by
      change ((a.ray.point 0).comp f.full.ψ) = _
      rw [a.runs.start]
      exact congrArg (fun h => forget C'.F (h.pt x)) f.base.symm
    finish := by
      change ((a.ray.point 1).comp f.full.ψ) = _
      rw [a.runs.finish]
      exact congrArg (forget C'.F) (f.wet _).symm
    cont := (compC f.full.ψ).continuous.comp a.runs.cont
    arg := a.runs.arg.mono (by
      change {i | a.ray.point i (f.full.ψ C'.t) ≠ 0} ⊆ _
      rw [f.t])
    exp := fun i => by
      change a.ray.point i (f.full.ψ C'.t) ≠ 0 → _ = a.ray.point i (f.full.ψ C'.t)
      rw [f.t]
      exact a.runs.exp i
  }

lemma sends (a : C.Wave x) : f.square.Sends a.ray (f.send a).ray where
  point _ := rfl
  arg _ _ := (by rw [show f.square.e = 1 from rfl,Nat.cast_one,mul_one]; rfl)

private lemma loc_eval (u) :
    (U.eval u).comp f.square.openMap = U'.eval (f.out.lift u) :=
  congrArg (forget U') (f.out.loc_lift u).symm

lemma up [Current] (a : C.Wave x) (b : C.Wave y) (r : D.Route x y) :
    f.out.sendLift _ _ (a.up b r) =
      (f.send a).up (f.send b) (f.face.send rfl rfl r) :=
  f.square.send_up a.runs b.runs (f.send a).runs (f.send b).runs rfl rfl
    (f.loc_eval _) (f.loc_eval _) (f.sends a) (f.sends b) r

lemma inertia [Current] (a : C.Wave x) :
    f.out.sendLift _ _ a.inertia = (f.send a).inertia := by
  have ha : f.square.Sends (a.ray.turn 1) ((f.send a).ray.turn 1) :=
    ⟨fun _ => rfl, fun _ _ => by
      rw [show f.square.e = 1 from rfl,Nat.cast_one,mul_one]; rfl⟩
  refine (f.square.send_up a.runs (a.runs.turn 1)
    (f.send a).runs ((f.send a).runs.turn 1)
    rfl rfl (f.loc_eval _) (f.loc_eval _) (f.sends a) ha (.refl _)).trans ?_
  erw [send_refl]; rfl

open Coefficients

lemma gentle {n : Type} [DecidableEq n] [Fintype n] {L : Coeff U' n}
    (h : Gentle D' U' C'.edge L) :
    Gentle D U C.edge (L.pull f.out) :=
  fun _ a => h _ (f.send a)

variable [Current] {S : Hall}

lemma up_comp (j : Hom S D) {s t : S.Pt}
    (a : C.Wave (j.pt s)) (b : C.Wave (j.pt t)) (r : S.Route s t) :
    f.out.sendLift _ _ (a.up b (j.send rfl rfl r)) =
      (f.send a).up (f.send b) ((f.face.comp j).send rfl rfl r) := by
  rw [f.up, ← j.comp_send]

def link {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]
    {L : Coeff U' n} {V : Panel 2 S k} (j : Hom S D)
    (H : Link C'.edge L (f.face.comp j) V) :
    Link C.edge (L.pull f.out) j V where
  dR := H.dR
  filt := H.filt
  β s a := H.β s (f.send a)
  onto s a := H.onto s (f.send a)
  ar s t a b r := by
    erw [H.ar _ _ _ (f.send b), ← f.up_comp j a b]
    rfl
  cmp s a := H.cmp s (f.send a)
  turn s a T h := H.turn s (f.send a) T (by erw [← f.inertia a]; exact h)
