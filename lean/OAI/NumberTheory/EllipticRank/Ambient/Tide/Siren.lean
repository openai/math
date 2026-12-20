module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Klaxon
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.DialPrice
public import OAI.NumberTheory.EllipticRank.Ambient.Ink
public import OAI.NumberTheory.EllipticRank.FQ.Qualified

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ
open Flow (Test)

namespace Scenery
variable (z : Scenery) {p : Nat.Primes} (A : z.Port p)
  {I T : Type} [Finite I] [Finite T] (X : A.Land I) {α : Type}

lemma klaxon_retime (v h) (x : α → T → z.Tape I) (f : ℝ → ℝ) :
    (z.klaxon A X v h x).retime f = z.klaxon A X v (f h) x := by
  simp only [klaxon, Scanner.scan, Ray.radio, Test.sum_retime]
  rfl

end Scenery
namespace Production
variable (P : Production) {p : Nat.Primes} (A : P.Port p)
  {I T : Type} [Finite I] [Finite T] {R : P.Shape} {r : Voice R}

/-- Tapes linearly drawn from a horn. -/
abbrev BandRead (T I : Type) (r : Voice R) := r.Band →+ (T → P.Tape I)

variable (f : P.BandRead T I r) (X : A.Land I)

/-- Group-specific alarm command. -/
def siren : P.frame.Cmd r
  | ⟨⟨q,v⟩,_⟩ =>
    if e : p = q then
      (e ▸ (fun w => P.klaxon A X w 0 f) : FinEmb P.K q → Sheet P.scene q r.Band) v
    else 0

lemma valid_siren (h : P.Inked) : P.frame.Valid (P.siren A f X) := by
  rintro ⟨⟨q,v⟩,hv⟩
  by_cases e : p = q
  · subst q
    rw [siren,dite_eq_left rfl]
    refine ⟨P.klaxon_additive A X v 0 f,P.klaxon_bounded A X v 0 f, ?_⟩
    refine Qualified.sum (fun _ _ => Qualified.sum fun _ _ => Qualified.sum fun _ _ u m => ?_)
    cases Test.mem_probe.mp m
    exact h _ _ rfl
  · simp [siren,e]

/-- Physical tapes on the production floor. -/
abbrev broadcast (x : P.Ore R) (f : P.BandRead T I r) :=
  f ∘ (r.code ∘ P.call x)

lemma siren_emb (hp : p ∈ P.primes) (v : FinEmb P.K p) :
    P.siren A f X (P.emb hp v) = P.klaxon A X v 0 f := by
  simp [siren, show (P.emb hp v).val = ⟨p, v⟩ from rfl]
  rfl

lemma siren_heard (hp : p ∈ P.primes) (x : P.Ore R) (v : FinEmb P.K p) :
    P.earshot x (P.siren A f X) v = P.klaxon A X v P.scanTime (P.broadcast x f) := by
  simp only [earshot]
  simp [hp, siren_emb]
  change (((P.klaxon A X v 0 f).shift _).retime _).pull _ = _
  rw [Scenery.klaxon_shift,zero_add,Scenery.klaxon_retime,mul_comm,Scenery.klaxon_pull]
  rfl

lemma siren_fee (hp : p ∈ P.primes) (x : P.Ore R) :
    P.fee x p (P.siren A f X) =
      P.dialFee p (fun v => P.alarmFee A X v (P.floor x) (P.broadcast x f)) := by
  unfold fee; simp_rw [P.siren_heard _ f X hp]; rfl

end Production

end OAI.NumberTheory.EllipticRank.Casting
