module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Oxygen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Pastel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Calendar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber.Repaid

/-! # Painting over port changes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol.Pastel

open Alps

variable {M : Model t hp s l y} {v : t.Valid}
variable {x : Rise l y I} {k : Cabin} {d : Deck U}

lemma paint_eq (p : Pastel M v) (ρ : k.Reindex x.cabin) (r : x.Forms t) :
    M.paint x ρ r =
      t.recopy v x.host (b := fun _ => k) (fun _ => ρ) r :=
  funext fun _ => p _ ρ _

lemma paint_agree (p : Pastel M v) (ρ : k.Reindex x.cabin)
    {r r' : x.Forms t} (a : Theme.Agree d r r') :
    Theme.Agree d (M.paint x ρ r) (M.paint x ρ r') := by
  rw [p.paint_eq,p.paint_eq]
  exact Filter.Eventually.mono a fun i h w hw =>
    congrArg (fun z => t.rehouse v (x.host i) ρ z) (h w hw)

lemma paint_status (a : t.Amber l y) (p : Pastel M a.valid)
    (ρ : k.Reindex x.cabin) {r} (h : x.Status t f d r) :
    (x.recore k).Status t f d (M.paint x ρ r) := by
  rw [p.paint_eq]
  refine ⟨h.recore k, ?_, h.tray, fun i => ?_⟩
  · exact a.recopy_ok (x := x.host) (b := fun _ => k) (fun _ => ρ) h.under
      (fun c hc => (h.permit.atCard c hc).mono fun _ j => j.balmy) h.ok

  · exact ⟨(h.sound i).names,t.repost_on a.valid (x.host i) ρ (h.sound i).on_tray⟩

lemma paint_port (a : t.Amber l y) (p : Pastel M a.valid)
    (ρ : k.Reindex x.cabin) {r} (h : x.Port t f d r) :
    (x.recore k).Port t f d (M.paint x ρ r) :=
  ⟨p.paint_status a ρ h.toStatus,h.spans⟩

lemma painter (a : t.Amber l y) (p : Pastel M a.valid) :
    Painter M f where
  port h _ ρ := p.paint_port a ρ h
  incl h _ ρ :=
    ⟨p.paint_port a ρ h.src,p.paint_port a ρ h.tgt,h.sub,p.paint_agree ρ h.agree⟩

end Tyrol.Pastel
end OAI.NumberTheory.Langlands.ArithmeticShtukas
