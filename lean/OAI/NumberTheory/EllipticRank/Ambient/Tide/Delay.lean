module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Siren
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Rod
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Reel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ
open Flow (Test)

namespace Scenery
variable (z : Scenery) {p : Nat.Primes} (A : z.Port p)
  {I : Type} (d : A.Chip → ℕ) {X : A.Land I}

open Atlas
lemma quay_time (c : A.Chip) (y) :
    y ∈ z.quay A ((time d).pull X) c.v c.i ↔
      c.P.u ^ d c • y ∈ z.quay A X c.v c.i := by
  obtain ⟨x,rfl⟩ := (xray z.kit.b).surjective y
  rw [quay,quay, ← map_smul, xray_flat,xray_flat]
  change c.P.U ^ d c • c.P.push x ∈ X c ↔
    c.P.push (c.P.u ^ d c • x) ∈ X c
  rw [← map_smul]
  congr! 2
  change (algebraMap _ _ c.P.u) ^ d c • x = _
  rw [← map_pow, algebraMap_smul]

open Spectrum

lemma fits_less (v) {a : ℝ} (ha : 0 ≤ a) :
    (z.horn A v).Fits (z.scanTime-a) :=
  fun i => (mul_le_mul_of_nonneg_left (sub_le_self _ ha) (A.g.cell i).pos'.le).trans
    (A.fits v z.wf i)

lemma reads_time [Fintype I] (h : A.sea I ≤ X) {α : Type} (v)
    (w : World z.scene p α) (x : α → I × Arch z.K → ℤ) :
    let M := z.horn A v
    M.Reads (z.scanTime) w x (z.quay A ((time d).pull X) v) ↔
      ∀ i, ∀ r ∈ (M.ray i).D.dual (z.quay A X v i),
        (A.P v).u ^ d ⟨v,i⟩ • r ∈ (M.ray i).hears (z.scanTime) w x :=
  forall_congr' fun i => Pane.turn _ (z.quay_floor A h v i)
    (Ray.hear_floor _ (A.fits v z.wf i) w x) _ (z.quay_time A d ⟨v,i⟩)

variable [Laws z.theater.P] {c : z.StageDoor} [Fintype I] {T : Type} [Finite T]

lemma checks {v b} (fit : (z.horn A v).Fits b)
    (x : c.Ω → T → z.Tape I) (X : A.Land I) :
    Checks c v (z.klaxon A X v b x)
      (fun w => ∀ j, (z.horn A v).Reads b w (fun i => x i j) (z.quay A X v)) := by
  let := Fintype.ofFinite T
  rw [klaxon_eq]
  exact Checks.sum fun j => Scanner.checks _ fit _ _

end Scenery

namespace Production
variable (P : Production) {p : Nat.Primes} (A : P.Port p)
  {R : P.Shape} {r : Voice R}
  {I T : Type} [Finite I] [Finite T] (x : P.Ore R) (f : P.BandRead T I r)

abbrev delay (t : P.frame.Cmd r) (a : ℝ) : P.frame.Cmd r :=
  fun v => (t v).shift (-a)

lemma delayed (hp : p ∈ P.primes) (X : A.Land I) (a : ℝ) (v : FinEmb P.K p) :
    P.earshot x (P.delay (P.siren A f X) a) v =
      P.klaxon A X v (P.scanTime-a*P.n) (P.broadcast x f) := by
  simp [earshot, hp, delay, siren_emb]
  change ((((P.klaxon A X v 0 f).shift (-a)).shift _).retime _).pull _ = _
  rw [Test.shift_shift,Scenery.klaxon_shift,zero_add,Scenery.klaxon_retime,
    neg_add_eq_sub,mul_comm,sub_mul,Scenery.klaxon_pull]
  rfl

variable [Laws P.theater.P] (hp : p ∈ P.primes)
  (d : A.Chip → ℕ) {a : ℝ} {X : A.Land I} (h : A.sea I ≤ X) (ha : 0 ≤ a*P.n)
include hp h ha

lemma delay_lo (lo : ∀ c : A.Chip, a*P.n*c.cell.b ≤ d c * c.P.μ) :
    P.Bonus x p (P.delay (P.siren A f X) a)
      (P.siren A f ((Atlas.time d).pull X)) := by
  let := Fintype.ofFinite I
  intro v
  rw [P.delayed _ _ _ hp,P.siren_heard _ _ _ hp]
  refine (P.checks A (P.fits_less A v ha) _ _).implies
    (P.checks A (A.fits v P.wf) _ _) (fun w k j => ?_)
  exact (P.reads_time A d h v w _).mpr fun i _ hr =>
    Ray.played_lo _ ha (lo ⟨v,i⟩) (k j i hr)

lemma delay_hi (hi : ∀ c : A.Chip, d c * c.P.μ ≤ a*P.n*c.cell.a) :
    P.Bonus x p (P.siren A f ((Atlas.time d).pull X))
      (P.delay (P.siren A f X) a) := by
  let := Fintype.ofFinite I
  intro v
  rw [P.delayed _ _ _ hp,P.siren_heard _ _ _ hp]
  refine (P.checks A (A.fits v P.wf) _ _).implies
    (P.checks A (P.fits_less A v ha) _ _) (fun w k j i _ hr => ?_)
  exact Ray.played_hi _ ha (hi ⟨v,i⟩)
    ((P.reads_time A d h v w _).mp (k j) i _ hr)

end Production

end OAI.NumberTheory.EllipticRank.Casting
