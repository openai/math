module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Sustenance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.ValidPlain

/-! Completing ordinary D economics from actual guest reimbursement and BP. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary

lemma Voyage.Funded.aura {I : Type} {U : UFrame I} {v : t.Voyage l y U}
    {r} (h : v.Funded r) : t.Aura U v.f v.x v.z v.A r where
  sky := h.sky
  clear hw award tie := v.clear hw award tie
  replays {m} j _ _ := v.reissue m j
  ep hv {z w g} welcome fits {p k} seen hp hk {e} he pos q tie := by
    have host : v.Hosts z w g := ⟨welcome,fits⟩
    have aw := (v.auth_iff v.core p r).mp hp e he
    have qwin := (v.plain_fair pos).ep_valid v.core z hv pos (q := q)
      (seen.mono fun i h => h _ (pos i)) tie aw
    have qaw : (v.fcap w).WinAward v.era (v.ftier w) r (v.width e) q :=
      (v.plain_raw pos host).valid qwin
    exact (h.win host e he).rdist qaw
      (Award.win (d := v.width e) hk (.of_forall fun j => (pos j.1).le))
      (.of_forall fun j => pos j.1)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
