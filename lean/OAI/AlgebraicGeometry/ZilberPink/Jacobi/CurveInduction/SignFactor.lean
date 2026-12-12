module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.MarkedProjection
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.System
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignAndTate

/-!
# Sign factor trivial along the station

Applies Sparks.signal and Link.pre.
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

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [Current]

section
open Sparks

variable {U D : Hall} {e : Edge D.A U.A} {j : Hom T D} {V : Panel 2 T m}
  {L L' : Coeff U n}

private lemma same (rod : L'.toArithmeticSystem = L.toArithmeticSystem) (grade : L'.grade = L.grade)
    (P : L'.P = L.P) (f : Link e L j V) : Nonempty (Link e L' j V) :=
  ⟨⟨f.dR, by rw [grade]; exact f.filt,
    f.β, f.onto, by rw [rod]; exact f.ar, by rw [P]; exact f.cmp,
    by rw [rod]; exact f.turn⟩⟩

private lemma pull_same (f : Link e L j V) :
    Nonempty (Link e (L.pull (Pass.id U)) j V) :=
  -- Explicit equalities avoid expensive kernel computation comparing projections.
  same ((L.pull_toArithmeticSystem _).trans L.toArithmeticSystem.pull_id) (L.pull_grade _)
    (funext fun u => L.pull_P (Pass.id _) u) f

section
variable {H : Hall} (g : Pass U H) (a : H.Aˣ) (z : U.Aˣ) (L : Coeff H n)
omit [Current]
private lemma scaled_rod : (scaled g a z L).toArithmeticSystem = (L.twist a).toArithmeticSystem.pull g := rfl
private lemma scaled_grade : (scaled g a z L).grade = L.grade := rfl
private lemma scaled_P (u) :
    ((scaled g a z L).P u).val = ratio g a z u • (L.P (g.lift u)).val := rfl
end

private lemma twist (C : Coast D U) (f : Link C.edge L j V)
    (a : U.Aˣ) (b : C.F.Aˣ) (fac : a.val = C.loc.ψ b.val)
    (dry : (C.base.comp j).ψ b.val = 1) :
    Nonempty (Link C.edge (L.twist a) j V) := by
  obtain ⟨sig⟩ := signal (f := Pass.id U) (a := a) (z := 1) b
    (by simpa using fac) dry
  obtain ⟨g⟩ := pull_same f
  refine same (L := scaled (Pass.id U) a 1 L)
    ((scaled_rod ..).trans (ArithmeticSystem.pull_id _)).symm ((L.twist_grade a).trans (scaled_grade ..).symm)
    ?_ (g.pre (sig.pulse L))
  funext u
  apply Units.ext
  rw [scaled_P, Coeff.twist_P, ratio, Units.val_one,map_one,div_one]
  rfl

end

lemma light {V : Panel 2 S m} {L : Coeff b.star.U.H n} (s : c.Spin)
    (hL : AtProjection V b L) (g : Pass T S) (hg : p.projection = g.toHom) :
    Nonempty (Link p.coast.edge (s.flare L) (Hom.id T) (V.pull g)) := by
  obtain ⟨f⟩ := p.prepare hL g hg
  let B : c.F.Aˣ := Units.map c.bend.loc.ψ.toMonoidHom s.beacon
  apply twist p.coast f _ B
  · change c.gap.loc.ψ s.beacon.val = (c.bend.loc.comp c.side).ψ s.beacon.val
    rw [c.side_comm]
  · change p.face.ψ (c.bend.loc.ψ s.beacon.val) = 1
    rw [p.face_apply]
    change p.k.ψ (c.port.loc.ψ (1 + b.Q h * _)) = 1
    rw [map_add,map_one,map_mul,← q_val,map_add,map_one,map_mul,p.wet,zero_mul,add_zero]

end Station

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
