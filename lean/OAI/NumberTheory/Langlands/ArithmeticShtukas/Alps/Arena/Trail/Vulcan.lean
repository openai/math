module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone.Pot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Crane
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Vestal

/-! Term color agreement follows from the crane protocol. -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

namespace Trail
variable {k : a.Trail}

variable [VelocityKit.{0}] [AddCommGroup D]

private lemma vestal (h : a.Manor) (v : a.Vitrified) (p : a.Permafrost)
    (col : k.Colors) {z d} (day : a.old.head.live z d) (b) :
    k.Vestal z (a.office.duo.cut d b) (k.office.duo.cut d b) := by
  have eq : a.old.head = k.edict.head := h.head k.seen
  exact ⟨h.toGround,p,h.key.stove v.roasty day b,(h.ep k).stove (v.right k).roasty (eq ▸ day) b,
    fun m r => (k.loan_iff ..).mpr (col m r day b)⟩

theorem Crane.crimson [OpenWater] (h : a.Manor) (v : a.Vitrified) (p : a.Permafrost)
    (col : k.Colors) (c : k.Crane) :
    k.Crimson := by
  intro A μ z d m r day σ hs τ ht b
  have loan := (vestal h v p col day b).rekindle c m r ⟨_,hs,rfl⟩ ⟨_,ht,rfl⟩
  exact (k.loan_iff μ (A := A) (fun i => (a.office.duo.cut d b).signed i (A i) (σ i))
    (fun v => (k.office.duo.cut d b).signed v (A v.1) (τ v))).mp loan

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
