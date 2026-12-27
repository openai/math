module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EW.Generators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Calibrate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# The rectangular lattices and the scalar ring

Distinguished axes of a Realization. Defines the integral and
rational rings and the action on all coefficient groups.
-/

namespace BSD.P2.Realization

open P3 P3.Vol

variable (R : Realization)

lemma rect_quantized (D : R.Rect) : (R.field D).Quantized R.q.up (R.vol D) := by
  exact Probe.Stone.Privacy.quantized_up (R.q_le_rect D) (R.rect_width D)

@[instance_reducible]
def V (D : R.Rect) : Lat R.sat :=
  (R.field D).lattice (R.q_le_field D) (R.rect_quantized D)

lemma V_disc (D : R.Rect) :
    (R.V D).disc = (R.label D).obj (.of ℤ ℤ) := rfl

lemma V_arch (D : R.Rect) :
    (R.V D).arch = (R.field D).arch (R.q_le_field D) := rfl

lemma V_incl (D : R.Rect) :
    (R.V D).incl = (R.field D).incl R.q.up := rfl

lemma V_dim (D : R.Rect) : (R.V D).dim = R.vol D :=
  Probe.Stone.Privacy.lattice_dim ..

/-- Reference box lattice. -/
abbrev W := R.V .base

@[simp] lemma W_dim : R.W.dim = 1 := (R.V_dim _).trans R.vol_base

abbrev A := R.W.A
abbrev Λ := R.W.Λ
abbrev plot : Log.Plot R.A := R.W.plotA


attribute [-simp] End.one_def End.mul_def

/-- Integral action as natural endomorphisms. -/
def actCoeff : R.A →+* End R.coeff := (EW.liftEnd R.coeff).comp R.W.actDisc

def act (M : ModuleCat ℤ) : R.A →+* End (R.coeff.obj M) :=
  (((evaluation (ModuleCat.{0} ℤ) R.sat.RAb).obj M).mapEndRingHom R.coeff).comp R.actCoeff

lemma actCoeff_app (a : R.A) (M : ModuleCat ℤ) :
    (R.actCoeff a).coeHom.app M = (R.act M a).coeHom := rfl

lemma act_Z_apply (a : R.A) : R.act EW.Z a = R.W.actDisc a :=
  EW.liftEnd_app R.coeff _

lemma act_Z : R.act EW.Z = R.W.actDisc := RingHom.ext (R.act_Z_apply)

@[reassoc]
lemma act_naturality (a : R.A) {M N : ModuleCat ℤ} (f : M ⟶ N) :
    R.coeff.map f ≫ (R.act N a).coeHom = (R.act M a).coeHom ≫ R.coeff.map f :=
  (R.actCoeff a).coeHom.naturality f

/-- Reduction modulo m. -/
@[instance_reducible]
def reduce (m : ℕ) : R.A →+* End (R.Wmod m) :=
  R.act (CoeffMod.cyc m)

lemma act_cyc (m : ℕ) : R.act (CoeffMod.cyc m) = R.reduce m := rfl

lemma reduce_zero : R.reduce 0 = R.W.actDisc := R.act_Z

@[simp]
lemma red_reduce {m n : ℕ} (h : m ∣ n) (a : R.A) :
    R.red h (R.reduce n a) = R.reduce m a :=
  (R.red_iff ..).mpr (R.act_naturality _ _).symm

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
