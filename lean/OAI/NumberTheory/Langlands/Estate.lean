module

public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-!
# Legacy estate

The two ingredients baked into our syntax:
bare is ordinary bare minus the apart cubes. Paid is a legacy edict
enhanced with all paying shots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {e : Edict M D ι} {o : Office M D}

lemma Keystone.grant (k : Keystone e o) : Keystone (e.grant o) o where
  basic := ⟨k.basic.toBasic,k.basic.heading⟩
  guard := k.guard
  inj := k.inj
  rise := by
    intro z hz r b hr hb A hA x hx
    obtain ⟨l,p,h⟩ := k.rise z hz r b hr hb A hA x hx
    exact ⟨l,⟨p.sound,p.width,p.usage,@p.support,@p.guard,p.motion⟩,h⟩
  aboard := k.aboard
  floor := k.floor
  regular := k.regular
  ray := k.ray
  basis := {
    motion := k.basis.motion
    apart := k.basis.apart
    fired := fun b p f h => .inl (k.basis.fired b p f h) }
  appro := {
    motion := k.appro.motion
    apart := k.appro.apart
    fired := fun b p f h => Or.rec (k.appro.fired b p f h) id }

lemma Keystone.hush (k : Keystone e o) : Keystone e.hush o where
  basic := ⟨k.basic.toBasic,k.basic.heading⟩
  guard := k.guard
  inj := k.inj
  rise := by
    intro z hz r b hr hb A hA x hx
    obtain ⟨l,p,h⟩ := k.rise z hz r b hr hb A hA x hx
    exact ⟨l,⟨p.sound,p.width,p.usage,@p.support,@p.guard,p.motion⟩,h⟩
  aboard := k.aboard
  floor := k.floor
  regular := k.regular
  ray := k.ray
  basis := {
    motion := k.basis.motion
    apart := fun _ h => h
    fired := k.basis.fired }
  appro := {
    motion := k.appro.motion
    apart := fun _ h => False.elim h
    fired := k.appro.fired }

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

open Wall Custodian Teller

variable {Flt : Fleet B.rates p}
variable [JacketKit]
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {a : Arena x t s U f D ι}

variable [Period.TillKit]

namespace Maze
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {w : m.Warranty s l Flt}
variable {M : Maze t w z L Q} {k : Floor z U}

namespace Key

variable (key : M.Key)
include key

omit [JacketKit] in
lemma fits {r : k.x.Forms t} (v : t.Valid) (e : M.Earns k r v) :
    (M.till k r e.lit).deposit.Fits (k.run t s).buttons (dims S) :=
  (key.register v e).fits

omit [JacketKit] in
lemma epFits {e} {n : k.x.Pages m} (a : M.Visits k e n) :
    (M.epTill k e n a.lit).deposit.Fits (k.epRun w).buttons (dims S) :=
  (key.epRegister a).fits

end Key
end Maze

variable [SundayKit] [DepositLaw] [Bare.Hand] [Forge.BurstLaw] [OpenWater]
variable [AddCommGroup D] [Module ℚ D]

namespace Story

theorem estate (h : Story μ c a) : a.Estate := by
  have ages := h.ground.ages c
  refine ⟨h.ground,ages,?_,?_,?_⟩
  · cases h with
    | bare => exact ages.year.keystone.hush
    | paid _ p _ y =>
      exact (p.fits _ (p.earns y.toStatus y.high)).served.keystone.grant
  · cases h with
    | bare => exact fun w => w
    | paid => exact fun w => .inr w
  · cases h with
    | bare => exact fun d => (ages.trail d).keystone
    | paid _ p _ y =>
      intro d
      exact (p.epFits (p.visits y.toArea (Rise.Clear.toPageOK d.seen) y.high)).served.keystone

omit [SundayKit] [DepositLaw] [Bare.Hand] [Forge.BurstLaw] [OpenWater] [Period.TillKit] in
/-- The bare case never issues apart on D. -/
lemma agen_delay (h : Story μ c a) (w : a.Manor) : a.Agen := by
  refine ⟨w, ?_⟩
  cases h with
  | bare => intro _ _ _ h; exact False.elim h
  | paid => intro _ _ _ h; exact h

end Story
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
