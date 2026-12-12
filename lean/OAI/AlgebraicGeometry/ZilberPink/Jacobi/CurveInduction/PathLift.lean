module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.MarkedProjection
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.SheetLift

/-!
# Lifting streaks to the coast

Routing formulas as in FlagGeneration.CurveDetection.BoundaryMap.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

namespace Station

variable {c} {T : Hall} (p : c.Station T)

lemma on_face : c.B.base.comp p.j = c.facePi.comp p.face := by
  change _ = c.pi.comp (c.bend.loc.comp p.face)
  rw [p.face_comm,p.comm]
lemma on_open : c.B.loc.comp c.down = c.facePi.comp c.side := by
  change _ = c.pi.comp (c.bend.loc.comp c.side)
  rw [c.side_comm,c.down_comm]

def square : p.coast.edge.Square c.B.edge where
  ambient := c.facePi.ψ
  face := p.j.ψ
  openMap := c.down.ψ
  pos := Nat.zero_lt_one
  power := by rw [pow_one]; rfl
  onFace := congrArg Hom.ψ p.on_face
  onOpen := congrArg Hom.ψ on_open

variable {x y : T.Pt}

abbrev BaseArc (x : T.Pt) := c.reach.Wave (p.j.pt x)

structure PathLiftData (a : p.BaseArc x) where
  w : p.coast.Wave x
  lifts (i) : c.down.pt (c.U.loc (w.lift i)) = c.B.U.loc (a.lift i)
  z : w.ray.z = a.ray.z

lemma drop_eq (u : c.U.Mark) : c.bend.loc.pt (p.coast.wet u) = c.drop u :=
  congrArg (fun f => f.pt (c.U.loc u)) c.side_comm

lemma drop_limit_iff (l : I → c.U.Mark) :
    Tendsto (fun i => p.coast.wet (l i)) (𝓝[>] 0) (𝓝 (p.coast.base.pt x)) ↔
      Tendsto (fun i => c.drop (l i)) (𝓝[>] 0) (𝓝 (p.k.pt x)) := by
  have e : c.bend.loc.pt (p.coast.base.pt x) = p.k.pt x :=
    congrArg (fun f => f.pt x) p.face_comm
  erw [c.bend.openImm.isOpenEmbedding.isInducing.tendsto_nhds_iff]
  erw [e, show (c.bend.loc.pt ∘ fun i => p.coast.wet (l i)) = (fun i => c.drop (l i)) from
    funext fun i => p.drop_eq (l i)]

lemma cast_off {n : Type} [DecidableEq n] [Fintype n] {L : Coeff c.U n} {W}
    (D : Induced c.down c.bar L W) (a : p.BaseArc x) : Nonempty (p.PathLiftData a) := by
  obtain ⟨z,-,-,surj,lim⟩ := c.waves D a
  obtain ⟨j,hj⟩ := surj (p.k.pt x) (congrArg (fun f => f.pt x) p.comm)
  let lift := D.sheetLift j ∘ a.lift
  refine ⟨⟨p.coast.wave x lift a.ray.z ((D.sheetLift j).continuous.comp_continuousOn a.cont)
    (c.read_wave a).1 ((p.drop_limit_iff _).mpr (hj ▸ lim j)) ?_,
    fun i => D.sheetLift_over j (a.lift i), rfl⟩⟩
  exact fun i hi => (c.lip_q D a j i hi).trans (congrArg (fun y => y c.q) (p.drop_eq _).symm)

namespace PathLiftData

variable {p} {a : p.BaseArc x} {d : p.BaseArc y}
  (l : p.PathLiftData a) (m : p.PathLiftData d)

lemma drop_limit : Tendsto (fun i => c.drop (l.w.lift i)) (𝓝[>] 0) (𝓝 (p.k.pt x)) :=
  (p.drop_limit_iff _).mp (p.coast.wave_limit l.w)

lemma sends : p.square.Sends l.w.ray a.ray where
  point i := by
    rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl | hi
    · rw [l.w.runs.start, a.runs.start]
      exact congrArg (fun f => x.toRingHom.comp f.ψ) p.on_face.symm
    rw [l.w.loc _ hi, a.loc _ hi]
    have e : c.facePi.pt (p.coast.wet (l.w.lift i)) = c.B.loc.pt (c.B.U.loc (a.lift i)) := by
      rw [← l.lifts]
      exact congrArg (fun f => f.pt (c.U.loc (l.w.lift i))) (on_open (c := c)).symm
    exact congrArg (forget _) e
  arg _ _ := by rw [l.z, show p.square.e = 1 from rfl,Nat.cast_one,mul_one]

lemma eval_lift :
    (c.U.eval (l.w.lift 1)).comp p.square.openMap = c.B.U.eval (a.lift 1) :=
  congrArg (forget _) (l.lifts 1)

variable [Current]

lemma up (r : T.Route x y) :
    c.down.send (l.lifts 1) (m.lifts 1)
        (l.w.up m.w ((Hom.id T).send rfl rfl r)) =
      a.up d (p.j.send rfl rfl r) := by
  erw [Hom.id_send r]
  exact p.square.send_up l.w.runs m.w.runs a.runs d.runs rfl rfl
    l.eval_lift m.eval_lift l.sends m.sends r

lemma inertia :
    c.down.send (l.lifts 1) (l.lifts 1) l.w.inertia = a.inertia := by
  have g : p.square.Sends (l.w.ray.turn 1) (a.ray.turn 1) :=
    ⟨l.sends.point, fun i _ => by
      rw [show p.square.e = 1 from rfl,Nat.cast_one,mul_one]
      exact congrArg (fun z => z i + ((1:ℤ):ℂ)) l.z.symm⟩
  refine (p.square.send_up l.w.runs (l.w.runs.turn 1)
    a.runs (a.runs.turn 1) rfl rfl l.eval_lift l.eval_lift l.sends g (.refl _)).trans ?_
  erw [send_refl]
  rfl

end PathLiftData

end Station

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
