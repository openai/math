module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-!
# Local notions for modular Galois representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open BSD.Common

variable {R S : Type*} [CommRing R] [CommRing S]
variable {p q : Nat.Primes}

/-- Scalar matrix predicate. -/
def Mat.IsScalar (m : Mat R) : Prop := ∃ t : R, m = t • (1 : Mat R)

variable [TopologicalSpace R] [TopologicalSpace S]

namespace GRep

/-- Restriction. -/
def loc (ρ : GRep Gℚ R) (q : Nat.Primes) : GRep (Gq q) R :=
  ρ.comp (Modular.loc q)

lemma loc_apply (ρ : GRep Gℚ R) (q : Nat.Primes) (σ : Gq q) :
    ρ.loc q σ = ρ (Modular.loc q σ) := rfl

lemma loc_tr (ρ : GRep Gℚ R) (q : Nat.Primes) (σ : Gq q) :
    (ρ.loc q).tr σ = ρ.tr (Modular.loc q σ) := rfl

def Unram (ρ : GRep (Gq q) R) : Prop := ∀ σ ∈ Iq q, ρ σ = 1

def Tame (ρ : GRep (Gq q) R) : Prop := ∀ σ ∈ Wq q, ρ σ = 1

def AbelianInertia (ρ : GRep (Gq q) R) : Prop :=
  ∀ x ∈ Iq q, ∀ y ∈ Iq q, Commute (ρ x) (ρ y)

def UnramAt (ρ : GRep Gℚ R) (q : Nat.Primes) : Prop := (ρ.loc q).Unram

lemma unramAt_iff (ρ : GRep Gℚ R) (q : Nat.Primes) :
    ρ.UnramAt q ↔ ∀ g ∈ (ratPlace q).inertia, ρ g = 1 :=
  ⟨fun h _ ⟨σ,hσ,e⟩ => e ▸ h σ hσ, fun h σ hσ => h _ ⟨σ,hσ,rfl⟩⟩

lemma change_loc (ρ : GRep Gℚ R) (f : R →+* S) (hf : Continuous f) (q : Nat.Primes) :
    (ρ.change f hf).loc q = (ρ.loc q).change f hf := rfl

lemma Unram.change {ρ : GRep (Gq q) R} (h : ρ.Unram) (f : R →+* S) (hf : Continuous f) :
    (ρ.change f hf).Unram := by
  intro σ hσ
  rw [change_apply,h σ hσ]
  exact map_one f.mapMatrix

lemma UnramAt.change {ρ : GRep Gℚ R} (h : ρ.UnramAt q) (f : R →+* S) (hf : Continuous f) :
    (ρ.change f hf).UnramAt q :=
  Unram.change h f hf

section
variable (S) [Algebra R S] [ContinuousSMul R S]

lemma extend_loc (ρ : GRep Gℚ R) (q : Nat.Primes) :
    (ρ.extend S).loc q = (ρ.loc q).extend S := rfl

lemma Unram.extend {ρ : GRep (Gq q) R} (h : ρ.Unram) : (ρ.extend S).Unram :=
  h.change _ _

lemma UnramAt.extend {ρ : GRep Gℚ R} (h : ρ.UnramAt q) : (ρ.extend S).UnramAt q :=
  h.change _ _

end

section
variable [Algebra ℤ_[p] R]

lemma Cyclo.loc {ρ : GRep Gℚ R} (h : ρ.Cyclo p) (q : Nat.Primes) :
    (ρ.loc q).Cyclo p := by
  intro σ
  rw [loc_apply,h,cyc_loc]

lemma Cyclo.Iq {ρ : GRep (Gq q) R} (h : ρ.Cyclo p) (hq : q ≠ p)
    {σ : Gq q} (hσ : σ ∈ Iq q) : (ρ σ).det = 1 := by
  rw [h,cyc_Iq hq hσ,Units.val_one,map_one]

lemma Cyclo.Fq {ρ : GRep (Gq q) R} (h : ρ.Cyclo p) (hq : q ≠ p) :
    (ρ (Fq q)).det = q.val := by rw [h,cyc_Fq hq,map_natCast]

lemma Cyclo.Frob {ρ : GRep Gℚ R} (h : ρ.Cyclo p) (hq : q ≠ p) :
    (ρ (Frob q)).det = q.val := (h.loc _).Fq hq

end
end GRep

/-- Local cyclotomic lift over Cp of residual representation. -/
structure LocalLift (r : GRep (Gq q) (ZMod p)) (ρ : GRep (Gq q) (Cp p)) : Prop where
  cyclo : ρ.Cyclo p
  red (g) (i j : Fin 2) : Reduces (ρ g i j) (r g i j)

/-- Local cyclotomic lift over ℤp of residual representation. -/
structure LocalRestore (r : GRep (Gq q) (ZMod p)) (ρ : GRep (Gq q) ℤ_[p]) : Prop where
  cyclo : ρ.Cyclo p
  red : ρ.extend (ZMod p) = r

variable {r : GRep (Gq q) (ZMod p)}

lemma LocalLift.red_tr {ρ : GRep (Gq q) (Cp p)} (h : LocalLift r ρ) (g : Gq q) :
    Reduces (ρ.tr g) (r.tr g) := by
  simp only [GRep.tr,Matrix.trace_fin_two]
  exact (h.red ..).add (h.red ..)

lemma LocalRestore.lift {ρ : GRep (Gq q) ℤ_[p]} (h : LocalRestore r ρ) :
    LocalLift r (ρ.extend (Cp p)) where
  cyclo := h.cyclo.extend _
  red g i j := by rw [← h.red]; exact Reduces.zcp (ρ g i j)

namespace Start
variable {X : Start p}

lemma Lift.loc {ρ : GRep Gℚ (Cp p)} (h : X.Lift ρ) (q : Nat.Primes) :
    LocalLift (X.r.loc q) (ρ.loc q) :=
  ⟨h.cyclo.loc _,fun _ => h.red _⟩

lemma Restore.loc {ρ : GRep Gℚ ℤ_[p]} (h : X.Restore ρ) (q : Nat.Primes) :
    LocalRestore (X.r.loc q) (ρ.loc q) :=
  ⟨h.cyclo.loc _,by rw [← GRep.extend_loc,h.red]⟩
end Start
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
