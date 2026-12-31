module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story
public import OAI.ArithmeticGeometry.Langlands.IntegerMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Using tents as reading tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands

open Measurements

variable {p : ℕ} [Fact p.Prime] {N L : Type}

def putHeat (c : LocalScene p N) (a : Apt N) (L : Type) [Finite L] (t M : ℝ) :
    State c.D.data L :=
  c.D.record (0, t) id ⊔ c.D.record (a.atTime t M) id

def peak (s : Rise) (a b M T : ℝ) (q : Plane) :=
  M * q.re⁺ + T * tent s a b q.re

variable [Nontrivial N] [VerticalSystem]

def putRead [Finite L] (c : LocalScene p N) (ap : Apt N)
    (r : Measurements.Reading p L) (s : Rise) (a b t M T : ℝ) :
    State c.D.data L :=
  putHeat c ap L t M ⊔ c.test ap t r (peak s a b M T)

abbrev Hopper (p : ℕ) [Fact p.Prime] := AlgClosure ℚ →ₐ[ℚ] QpBar p

def Hopper.ang (emb : Hopper p) (F : GField) : F →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp (emb.toRingHom.comp F.emb)

def Reading.radio (r : Reading) (ι : r.F →+* Cp p) : Measurements.Reading p r.lab :=
  .physical (fun i => integerMap ι (r.y i))

namespace Story

def Cube.radio (q : Cube) (ι : q.F →+* Cp p) : Measurements.Reading p q.letters :=
  .arith (ι.comp q.color.toRingEquiv.toRingHom) q.q OKMod.rep

variable (x : Story) (c : LocalScene p N) (ap : Apt N) (emb : Hopper p) (s : ℕ)

def Phys.ply (q : Phys) (t u v : ℝ) : State c.D.data q.r.lab :=
  putRead c ap (q.r.radio (emb.ang _)) (q.slope s) q.r.a q.r.b t (u*q.M) (v*q.T)

def Box.ply (q : Box) (j : Fin q.J) (t u v : ℝ) : State c.D.data q.c.letters :=
  putRead c ap (q.c.radio (emb.ang _)) (rise s) (q.drawer j).a (q.drawer j).b t
    (u*(q.M/q.α j)) (v*(q.T/q.α j))

def Heat.ply (q : Heat) (t u v : ℝ) : State c.D.data (q.lab s) :=
  putHeat c ap _ t (u*q.M + v*q.T)

def slotPly (t u v : ℝ) : (i : x.Slot s) → State c.D.data (x.lab i)
  | .inl i => (x.phys i.1).ply c ap emb s t u v
  | .inr (.inl i) => (x.box i.1).ply c ap emb s i.2.1 t u v
  | .inr (.inr i) => (x.heat i).ply c ap s t u v

def ply (t u v : ℝ) : State c.D.data (x.Word s) :=
  ⨆ i, (x.slotPly c ap emb s t u v i).pull (fun w => w i)

end Story

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
