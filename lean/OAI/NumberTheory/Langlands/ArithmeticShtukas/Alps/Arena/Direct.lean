module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Dies
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Vibration

/-!
# Carrying single-mode licenses through sponsorship

See `Strikes` for the EP spark criterion.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Nickel

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}

namespace Arena

variable {a : Arena x t s U f D ι} [AddCommGroup D]
  {P : Input a.engine} {n : ℕ} {w : Qty} {θ : ℚ →+ Entry I D}

lemma Trail.Strikes.mirror {k : a.Trail} {Q : Input k.engine}
    (h : k.Strikes P Q) (g : a.Ground)
    {d} (hd : Tendsto d U.f atTop) {r} (ht : 0 < r) {E q}
    (sl : (forge n w P).Slice a.old.st E d θ r q) :
    ∃ u : k.Play q, u.Mirrors ∧ u.Stands ∧
      (forge n w Q).Slice k.edict.st (E ∘ Sigma.fst) (d ∘ Sigma.fst) (x.repeatRate θ) r
        u.motion := by
  obtain ⟨v, hv, sl'⟩ := h.vibrate g hd ht sl
  exact ⟨⟨fun i => (v i).act⟩, hv.mono (fun _ h => h.1),
    (x.tendsto_rate_fst.eventually hv).mono (fun i h => h.2 i.2), sl'⟩

lemma Sponsor.bright (b : a.Sponsor) (g : a.Ground)
    (h : (forge n w P).Bright θ a.old)
    (ep : ∀ k : a.Trail,
      ∃ q, k.Strikes P q ∧ (forge n w q).Bright (x.repeatRate θ) k.edict) :
    (forge n w P).Bright θ (a.edict a.beta) := by
  refine ⟨h.axis, ?_⟩
  intro E res d hd t ht q sl
  refine ⟨h.license E res d hd t ht q sl, ?_⟩
  apply b.backs
  intro k
  obtain ⟨_, strike, bright⟩ := ep k
  obtain ⟨u, mirror, _, sl'⟩ := strike.mirror g hd ht sl
  exact ⟨u, mirror, bright.license _ (k.repeat_reserve g res) _
    (hd.comp x.tendsto_rate_fst) _ ht _ sl'⟩

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
