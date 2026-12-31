module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.MotionTier
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Tucked

/-!
Ballast at an endpoint: congruence of quoted fees from an analytic placing.
Do not need equality of sites, only of fee-values for every fee in the
real vector space of costs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
open LatticeModifications FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable (v : Vesper l y)
open Pillar Filter _root_.Topology

variable {σ : Type} (O : Orchard σ)
variable (loc : {t : Venue l y} → {Z : Finset ℕ} → t.Pose Z → O.S)
variable (Z : Finset ℕ)

def Anchor (z : v.a.End) (t : Venue l y) : Prop :=
  ∀ (x : v.Placing Z) (P : t.Pose Z), x.Models (v.inc z) P →
    ∀ a ∈ O.costs, a (loc P) = a (loc (x.pose v.center))

def Fused : Prop :=
  ∀ z z' : v.b.End, ∀ (P : (v.point z.val).Pose Z) (P' : (v.point z'.val).Pose Z),
    P.offset = P'.offset →
    (∀ s, Matches (P.pair s) (P'.pair s)) →
    ∀ a ∈ O.costs, a (loc P) = a (loc P')

lemma anchor {z : v.a.End} {t : Venue l y} (h : v.Fused O loc Z)
    (touch : ∀ (P : t.Pose Z) (P' : (v.point z.val).Pose Z),
      P.offset = P'.offset → (∀ s, Touch ⊥ (P'.pair s) (P.pair s)) →
      ∀ a ∈ O.costs, a (loc P) = a (loc P')) :
    v.Anchor O loc Z z t := by
  intro x P hp a ha
  exact (touch P (x.pose (v.inc z)) hp.1.symm hp.2 a ha).trans
    (h (v.inc z) v.center (x.pose _) (x.pose _) rfl (fun s => (x.path s).still _ _) a ha)

variable {Z} {I : Type} (U : UFrame I)

/-- Site of a core pose: use fee-wise ultralimit when tucked. -/
def pier (x : I → v.Placing Z) : O.S := by
  classical
  exact if h : O.Tucked then
    (h.limit U.ultra fun i => loc ((x i).pose v.center)).choose
  else loc ((x (show ∀ᶠ _i in U.f, True from .of_forall fun _ => trivial).exists.choose).pose v.center)

lemma pier_tendsto (h : O.Tucked) (x : I → v.Placing Z)
    {a} (ha : a ∈ O.costs) :
    Tendsto (fun i => a (loc ((x i).pose v.center))) U.f (𝓝 (a (v.pier O loc U x))) := by
  rw [pier,dite_eq_left h]
  exact (h.limit U.ultra fun i => loc ((x i).pose v.center)).choose_spec a ha

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
