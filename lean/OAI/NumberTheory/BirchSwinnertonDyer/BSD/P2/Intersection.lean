module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Intersection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Filter

/-- An effective compact seam and a pin on the first axis. -/
structure Prescription where
  p : Seam
  pos : 0 ≤ p
  compact : p.Compact
  a : Pole
  pin : a.IsPin
  nonneg : 0 ≤ a

namespace Prescription

variable {P Q : Prescription} {F : Level}

def Disjoint (P Q : Prescription) : Prop :=
  apart P.p Q.p ∧ apart P.a Q.a

def AtLevel (P : Prescription) (F : Level) : Prop :=
  P.p.AtLevel F ∧ P.a.AtLevel F

def mu (P : Prescription) : ℝ := P.p.mu + P.a.width
def nu (P : Prescription) : ℝ := P.p.nu

def seamTerm (P Q : Prescription) (w : Place F) (x : F.Time) :=
  ∫ y, P.p.down F x * Q.p.down F (x*y) ∂gamma F w

def pinTerm (P Q : Prescription) (w : Place F) (x : F.Time) :=
  P.p.down F x * Q.a.down F (x.g • w)

def integrand (P Q : Prescription) (w : Place F) (x : F.Time) :=
  x.R * (P.seamTerm Q w x + P.pinTerm Q w x + Q.pinTerm P w x)

/-- Local intersection number (at level F). The identity has measure zero for
the displacement integral (gamma_one). Both integrals exist under the hypotheses,
see below. -/
def number (P Q : Prescription) (w : Place F) :=
  F.mass w * ∫ x, P.integrand Q w x

lemma eventually_atLevel (P : Prescription) : ∀ᶠ F in atTop, P.AtLevel F :=
  P.p.eventually_atLevel.and P.a.eventually_atLevel

lemma common_level (P Q : Prescription) : ∃ F, P.AtLevel F ∧ Q.AtLevel F :=
  (P.eventually_atLevel.and Q.eventually_atLevel).exists

private def rx (P : Prescription) : Rx := ⟨P.p,P.a,0⟩

lemma finite_support (P Q : Prescription) :
    (Function.support (P.number Q : Place F → ℝ)).Finite :=
  Rx.finite_support_localContact (P := P.rx) (Q := Q.rx) P.compact Q.compact

private lemma reg (h : P.AtLevel F) : P.rx.Reg F :=
  ⟨⟨P.pos,P.nonneg,le_rfl⟩,P.pin,rfl,
    ⟨⟨⟨P.pos,P.compact⟩,P.p.continuous.lowerSemicontinuous⟩,P.p.bv,h.1⟩,⟨h.1,h.2,.zero F⟩⟩

private lemma inf_zero (hd : P.Disjoint Q) : P.rx ⊓ Q.rx = 0 := by
  have aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : x = 0 ∨ y = 0) : x ⊓ y = 0 := by
    rcases d with rfl|rfl
    · exact inf_eq_left.mpr hy
    · exact inf_eq_right.mpr hx
  exact Rx.ext
    (Profile.ext fun z => aux (P.pos z) (Q.pos z) (hd.1 z))
    (Pole.ext fun z => aux (P.nonneg z) (Q.nonneg z) (hd.2 z))
    (inf_idem 0)

variable (hp : P.AtLevel F) (hq : Q.AtLevel F) (hd : P.Disjoint Q)
include hp hq hd

lemma integrable_inner (w : Place F) (x : F.Time) :
    Integrable (fun y => P.p.down F x * Q.p.down F (x*y)) (gamma F w) :=
  Rx.integrable_inner (reg hp) (reg hq) (inf_zero hd) w x

lemma integrable (w : Place F) : Integrable (P.integrand Q w) :=
  Rx.integrable_integrand (reg hp) (reg hq) (inf_zero hd) w

/-- The local terms sum to the global spectral contact expression. -/
theorem total :
    HasSum (P.number Q : Place F → ℝ)
      (P.mu * Q.nu + Q.mu * P.nu - P.p.cross Q.p) := by
  have e : P.rx.contact Q.rx = P.mu * Q.nu + Q.mu * P.nu - P.p.cross Q.p := by
    rw [mul_comm Q.mu]
    simp [Rx.contact, Rx.mu, Rx.nu, rx, mu, nu]
  have number_eq : (P.number Q : Place F → ℝ) = P.rx.localContact Q.rx := rfl
  rw [← e, number_eq]
  exact Rx.hasSum_localContact (reg hp) (reg hq) (inf_zero hd)

end Prescription
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
