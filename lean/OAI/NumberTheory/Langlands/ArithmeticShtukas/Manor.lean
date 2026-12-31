module

public import OAI.NumberTheory.Langlands.Estate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Boots

/-!
# Manor: literal penetration
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open LatticeModifications PIT Supply Pillar
open scoped Ac

variable {I D : Type} {M : Machine I} {o : Office M D}

private lemma force_eq (p : Film) (X) (n) :
    p.force X n = snow (p.depth X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Film.force, snow, ← ih]
    exact p.force_natural _ _

private lemma Boots.sole (w : Boots o) : o.Sole := by
  intro a
  obtain ⟨n,h⟩ := w a
  refine ⟨n, fun b i A => ?_⟩
  rw [Film.foot, force_eq]
  exact h n le_rfl b i A

private lemma bare_sole (F : Face) (v : Viewer M) : (bareOffice F v).Sole := by
  intro a
  refine ⟨1, fun b i A => ?_⟩
  cases b
  · exact le_top
  · let tick := (v.lamp i).τ.app ((v.lamp i).eval (M.V i A))
    change (tick ≫ₐ aid _).range ≤ tick.push ⊤
    rw [Mor.seq_aid, Mor.push_top]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Place Supply PIT
open scoped Ac
open Wall Custodian Teller Mitten

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}
    {x : Rise l y I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop}
    {f : Face} {D ι : Type}
    {Flt : Fleet B.rates p}
    {μ : Mist l y t}
    {c : t.DayRights s l y Flt} {a : Arena x t s U f D ι}
    [AddCommGroup D] [Module ℚ D]

namespace Maze

variable {z : Island l y} {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
    {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ} {w : m.Warranty s l Flt} {v : t.Valid}
    {M : Maze t w z L Q} {k : Floor z U} {r : k.x.Forms t}

private lemma Finance.bootsD (pays : M.Finance v) (e : M.Earns k r v) :
    Boots (M.cup k r e.lit).office := by
  have s := e.operating.ground
  refine boots (pays.register v e).opened ?_ s.sleeve
    (fun i => (s.width i).trans (e.operating.width i).symm)
  intro A i
  exact pays.agrees.flat _ _ _ _

private lemma Key.bootsEP (h : M.Key) {e n} (d : M.Visits k e n) :
    Boots (M.flask k e n d.lit).office := by
  have s := d.operating.ground
  refine boots (h.epRegister d).opened ?_ s.sleeve
    (fun i => (s.width i).trans (d.operating.width i).symm)
  intro A i
  rfl

end Maze


variable [JacketKit] [Period.TillKit] [SundayKit] [DepositLaw] [Bare.Hand] [Forge.BurstLaw] [OpenWater]

public theorem Story.full_estate (h : Story μ c a) : a.Manor := by
  refine ⟨h.estate, ?_, ?_⟩
  · cases h with
    | bare => exact bare_sole _ _
    | paid _ pays _ t => exact (pays.bootsD (pays.earns t.toStatus t.high)).sole
  · cases h with
    | bare => exact fun _ => bare_sole _ _
    | paid _ pays _ t =>
      exact fun k =>
        (pays.bootsEP (pays.visits t.toArea (Rise.Clear.toPageOK k.seen) t.high)).sole

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
