module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Gild
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Drum
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Ray
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nautical

/-!
# Sun renewal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Place Wall Lander Mitten
variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {Flt : Fleet B.rates p}
variable {x : Rise l y I}

section
variable {D ι : Type} [AddCommGroup D] {a : Arena x t s U f D ι}

private theorem Arena.Sponsor.renewSun (sp : a.Sponsor) (ok : a.Ground)
    (level : ∀ i, a.j.level i = Cloud.normalize (a.H i))
    {c : Sun a.engine} {b d}
    (old : c.Emits U a.old.toOrders b d)
    (away : ∀ k : a.Trail, ∃ c' : Sun k.engine,
      c'.Emits (x.burst U) k.edict.toOrders b d ∧
      ∀ i, (k.twins i).fleet.Echo (a.j.level i)
        (.pure _ _ (c.active i ())) (fun j => .pure _ _ (c'.active ⟨i, j⟩ ()))) :
    let e := a.edict a.beta
    e.guard.OK U c.shot ∧ c.Emits U e.toOrders b d := by
  refine ⟨?_, ⟨sp.pulses old.pulse ?_, old.kill⟩⟩
  · obtain ⟨k,-⟩ := ok.has false (fun _ _ => 1)
    obtain ⟨_, _, leg⟩ := away k
    refine .of_forall (fun i _ _ _ => ?_)
    have echo := leg i
    rw [level] at echo
    exact echo.legal.regrade (sub_zero _).symm
  · intro k
    obtain ⟨c', e, leg⟩ := away k
    refine ⟨c'.pulse, .of_forall (fun i => ?_), e.pulse _ (.of_forall fun _ => rfl)⟩
    change (k.twins i).fleet.Echo _ (c.pulse.car i ())
      (fun j => c'.pulse.car ⟨i, j⟩ ())
    simp only [ray_car]
    exact (leg i).regrade deg_empty.symm

end

namespace Maze

variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {w : m.Warranty s l Flt}

variable (M : Maze t w z L Q)

namespace Finance

variable [JacketKit] {μ : Mist l y t} {v : t.Valid}
variable {M} (pays : M.Finance v) {k : Floor z U} {r : k.x.Forms t}
  (h : k.Tower μ f r)

theorem rays (sp : (pays.paid k h).Sponsor) :
    pays.Rays h (pays.paid k h).beta := by
  intro b c d r
  obtain ⟨old, t₀, rfl, away⟩ := pays.emits_both h r
  refine sp.renewSun (pays.paid_ground k h) (fun _ => rfl) old (fun p => ⟨_, away p, fun i => ?_⟩)
  exact Yard.Fleet.echo_pure _ _
    (t.seesD_tick v z.v.a k.cabin (p.turns i) _ t₀ _)
    (t.seesA_tick v z.v.a k.cabin (p.turns i) _ t₀ _)

end Finance
end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
