module
public import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Matrix
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Hit
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Normal

/-!
# The single-slot compilation

With the trivial right test we can replace the hit by a stamp.
This shows the standalone base price (after debit) tends to zero.
It is crucial this test uses the **same** actual column meter.

With the actual right test we have a trade. The replay identities
yield exactly the tapeout in the compilation invariant.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose Filter Topology
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Dusk
open Fan Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A}
         {τ : Type} {D : Decor τ}
         {B : frame}

open OAI.NumberTheory.HeckeWeil.G

/-- Trivial test, exposing all rows. -/
abbrev bare (F : NF) (B : frame) : Test F B Unit :=
  Spin.trivial _ F

namespace Slot

variable (w : Slot F A B) (s : Span) (R : Trial M)

section Base

variable (l : Bool) (v : Tape.Local F A)

abbrev base (t : ℕ+) : Flight Plane (K v) :=
  (w.slid s R l v t).expose 0

lemma solo_base :
    R.solo c l v (w.base s R l v) = R.drop c l v (w.reel s R (bare F B) l v) := by
  rw [Trial.solo, Trial.drop_mint, Trial.drop_mint, mint_eq, mint_eq]
  refine pack_congr (.of_forall fun i => ?_)
  let t : ℕ+ := ⟨i.t, i.pos⟩
  let y : Y := ⟨R.n, t⟩
  let x := w.slid s R l v t
  refine Aero.mint_eq
    ((Equiv.prodComm ..).trans ((Equiv.refl _).prodCongr (.symm (.prodPUnit (B y)))))
    ?_ ?_ ?_
  · intro _ _ _ h a e
    exact ⟨(h a e).2, fun e' => Prod.ext ((h a e).1 e') rfl⟩
  · rintro ⟨b,j⟩
    funext _
    change x.val j b = ∑ r, x.val j r * v.val.2 ((bare F B).mat y (r,()) (b,()))
    let : DecidableEq (B y × Unit) := Classical.typeDecidableEq _
    rw [Finset.sum_eq_single b]
    · rw [show (bare F B).mat y (b,()) (b,()) = 1 from Matrix.one_apply_eq _, map_one, mul_one]
    · intro r _ h
      have hne : (r,()) ≠ (b,()) := fun e => h (congrArg Prod.fst e)
      rw [show (bare F B).mat y (r,()) (b,()) = 0 from Matrix.one_apply_ne hne, map_zero,
        mul_zero]
    · simp
  · rintro ⟨b,j⟩
    exact congrArg (R.meterUnit l * ·) (add_comm 0 (x.w j))

variable {s} {b : Bid}

lemma strike_bare (hs : s.Good)
    (hb : (w.card s R (bare F B) b).Good) (h0 : b.pad = 0) :
    Play.get l v (w.strike s R (bare F B) b c) =
      stamp _ _ (c.deck.a.site (R.ratio l • harbor R.u)) id := by
  have hΔ : (w.card s R (bare F B) b).Δ = 0 := by
    change R.nominal * (2 * b.pad) = _
    rw [h0, mul_zero, mul_zero]
  rw [strike, Play.hit_eq_tell c R.scale_pos hs.k.1 hb hΔ _
    (w.dist_eq R _ b hs)]
  change stamp _ _ _ id + cash (R.ratio l * (-(R.nominal * b.pad))) = _
  rw [h0, mul_zero, neg_zero, mul_zero, map_zero, add_zero]
  rfl

/-- Base cost with offset equals the stamp-closed caption cost. -/
lemma base_cost (hs : s.Good)
    (hb : (w.card s R (bare F B) b).Good) (h0 : b.pad = 0)
    (y : Play c (w.P R.n)) (r)
    (hy : Play.get l v (w.caption s R c) = Play.get l v y + cash r)
    (d : Day c.deck.S v.val.1) :
    cost d (R.solo c l v (w.base s R l v) + coin (w.offset s R l r)) =
      cost d (Play.get l v y +
        stamp _ _ (c.deck.a.site (R.ratio l • harbor R.u)) id) := by
  rw [solo_base, (w.replay_script s R _ b c l v y r hy).charge, script, map_add (Play.get ..),
    w.strike_bare R l v hs hb h0, Play.get_pull, add_comm]
  have he (a : c.deck.S.Site) :
      stamp _ v.val.1 a (id : Unit × w.P R.n → _) =
        pre Prod.snd (stamp _ _ a id) := by
    rw [pre_stamp]
    exact stamp_congr _ _ _ fun _ _ => ⟨congrArg Prod.snd, Prod.ext rfl⟩
  rw [he, ← map_add]
  exact cost_equiv d (.punitProd _) _

end Base

variable {L : Layout τ} (h : Test F B (D.Let L))

/-- These are the tickets for which we are compiling. -/
def tickets (i : ℕ) : Slots F A D := fun l v => {
  L := L
  R := input B
  H := s.distance l
  x := fun j => (w.air (hop i l) v (s.horizon l) j.toY).gene j.k
  y := h.lane v.val.2
}

lemma model (dir : D.dir = zen) (l : Bool) (v : Tape.Local F A) (p : Session c v) :
    (⟨L, (w.reel s R h l v p.t).gene p.k⟩ : Sigma (Card (K v) D)) =
      ((w.tickets s h R.i).one l v).card (p.coord R.n) := by
  rw [reel, slid, ← dir]
  rfl

lemma earned (dir : D.dir = zen) (l : Bool) (v : Tape.Local F A) (p : Session c v) :
    ((w.tickets s h R.i).one l v).earned R l p =
      (R.trim l p (w.base s R l v p.t)).unbotD 0 * R.meterUnit l := by
  rw [Trial.trim, base, slid, ← dir, Flight.quote_expose]
  rfl

variable {s} [Fintype (Tape.Local F A)]

lemma compiles (dir : D.dir = zen) {G : Gala c}
    (hs : s.Good)
    {cm : ℝ} (hc : Clears G R.scale R.u (w.caption s R c) (R.nominal * cm))
    {fm : ℝ} (b : Bid)
    (hg : (w.card s R h b).Good) (hf : b.budget / c.rhythm.mass = R.nominal * fm)
    (b₀ : Bid) (hg₀ : (w.card s R (bare F B) b₀).Good) (h₀ : b₀.pad = 0) :
    Compiles G R (w.tickets s h R.i).one (cm + fm) := by
  obtain ⟨y,hy,hcash,hzero⟩ := (clears_iff ..).mp hc
  refine .mk (w.script s R h b c y) ?_ ?_
  · refine (((Trade.hit hs.k _ _ hg (w.dist_eq R h b hs) id).add
      (Trade.bonus _)).add (hy.pull _)).mono (fun _ _ h => h.2) ?_
    rw [add_zero, mul_add, ← hf, add_comm]
  · intro l v
    obtain ⟨r,hr⟩ := hcash l v
    refine ⟨⟨w.reel s R h l v, w.offset s R l r,
      w.model s R h dir l v, fun d => ?_, w.replay_script s R h b c l v y r hr⟩⟩
    simp only [w.earned s R h dir]
    exact R.lands_zero G l _ _ d ((w.base_cost R l v hs hg₀ h₀ y r hr _).trans (hzero l v d))

omit [Fintype (Tape.Local F A)] in
lemma bare_bound (y : Y) (j) : |(bare F B).score y j| ≤ 0 :=
  le_of_eq (abs_zero)

variable [Charge.Theory]

lemma light (dir : D.dir = zen) {G : Gala c}
    (hw : w.spin.Light) (hh : h.Light) (hs : s.Good)
    (hc : Clears G R.scale R.u (w.caption s R c) 0) :
    Compiles G R (w.tickets s h R.i).one 0 := by
  obtain ⟨b,hb⟩ := hh.bound
  obtain ⟨d,hg⟩ := Charge.Theory.light _ _ hw hh
  obtain ⟨e,hg₀⟩ := Charge.Theory.light _ (bare F B) hw (Spin.light_trivial ..)
  have hp := mul_pos (mul_pos R.nominal_pos hs.t) hs.j
  rw [← zero_add (0:ℝ)]
  exact w.compiles R h dir hs (by rwa [mul_zero])
    ⟨b,d,0⟩ (hg _ _ _ _ _ _ _ hp R.nominal_pos.le hb)
    (by rw [mul_zero]; exact zero_div _)
    ⟨0,e,0⟩ (hg₀ _ _ _ _ _ _ _ hp R.nominal_pos.le bare_bound) rfl

/-- Matrix-hit fee for paid slots. -/
def matrixFee (c : Camp F M A) (i : ℕ) (m C J : ℝ) : ℝ :=
  rate i / c.rhythm.mass * (m + C / Real.sqrt J) / J

lemma paid (dir : D.dir = zen) (G : Gala c) {m : ℝ} (hw : w.spin.Paid M m) (hh : h.Light) :
    ∃ C, ∀ (R : Trial M) (s : Span), s.Good → 1 ≤ s.J → s.J^2 ≤ s.T →
      ∀ cm : ℝ, Clears G R.scale R.u (w.caption s R c) (R.nominal * cm) →
      Compiles G R (w.tickets s h R.i).one (cm + matrixFee c R.i m C s.J) := by
  obtain ⟨b,hb⟩ := hh.bound
  obtain ⟨d,C,_,hg⟩ := Charge.Theory.paid _ _ _ _ _ hw hh hb
  obtain ⟨e,C₀,_,hg₀⟩ := Charge.Theory.paid _ (bare F B) _ _ _ hw (Spin.light_trivial ..) bare_bound
  refine ⟨C, fun R s hs hj ht cm hc => w.compiles R h dir hs hc
    ⟨b,d,U M R.n / s.J * (m + C / Real.sqrt s.J)⟩
    (hg _ _ _ _ _ _ (rate_pos _) (rate_le_one _) hj ht) ?_
    ⟨0,e,U M R.n / s.J * (m + C₀ / Real.sqrt s.J)⟩
    (hg₀ _ _ _ _ _ _ (rate_pos _) (rate_le_one _) hj ht) rfl⟩
  change U M R.n / s.J * (m + C / Real.sqrt s.J) / _ = _
  rw [matrixFee, ← mul_div_assoc, ← mul_assoc, ← mul_div_assoc]
  rw [Trial.nominal, roomUnit, unit, div_mul_cancel₀ _ (rate_pos _).ne']
  ring

end Slot
end OAI.NumberTheory.BSD.RADCOM.CT.Deliver
