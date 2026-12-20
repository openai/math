module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs
public import OAI.NumberTheory.Transcendence.Shared.ModPower
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Complete

/-!
# Constants and windows
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

abbrev win (j : ℕ) := Set.Ioo (-(j:ℤ)) (j:ℤ)

variable (p : ℕ) [Fact p.Prime]
abbrev W := WittVector p (k p)
abbrev Wn (n : ℕ) := ModPower p (W p) n

section
omit [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S]

def mpEquiv (n : ℕ) (e : R ≃+* S) : ModPower p R n ≃+* ModPower p S n :=
  RingEquiv.ofRingHom (ModPower.map p n e) (ModPower.map p n e.symm)
    (by rw [← ModPower.map_comp]; simp [ModPower.map_id]) (by rw [← ModPower.map_comp]; simp [ModPower.map_id])

lemma mpEquiv_mk (n : ℕ) (e : R ≃+* S) (x : R) :
    mpEquiv p n e (ModPower.mk p n x) = ModPower.mk p n (e x) :=
  ModPower.map_mk p n (e : R →+* S) x
end

def aW : W p ≃+* W p := WittVector.frobeniusEquiv p _
def aWn (n : ℕ) : Wn p n ≃+* Wn p n := mpEquiv p n (aW p)

def φW := (aW p).symm
def φWn (n : ℕ) := (aWn p n).symm

def zWitt (R : Type*) [CommRing R] [CharP R p] : ℤ_[p] →+* WittVector p R :=
  (WittVector.map (ZMod.castHom (dvd_refl p) R)).comp (WittVector.fromPadicInt p)

def zW : ℤ_[p] →+* W p := zWitt p (k p)
def zWn (n : ℕ) : ℤ_[p] →+* Wn p n := (ModPower.mk p n).comp (zW p)

lemma aWn_mk (n : ℕ) (x : W p) :
    aWn p n (ModPower.mk p n x) = ModPower.mk p n (aW p x) :=
  mpEquiv_mk p n _ x

lemma φWn_mk (n : ℕ) (x : W p) :
    φWn p n (ModPower.mk p n x) = ModPower.mk p n (φW p x) :=
  mpEquiv_mk p n (φW p) x

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
