module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Vocal
import OAI.NumberTheory.HeckeWeil.AR.Charge

/-!
# Passage with signals

A full passage (unit scales) from clear trivially centered rooms
can be fed: choose target signals preserving passage at nonnegative
times. The target room is then vocal and pairing is read exactly.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} [Copies F] {S : Signals F} {σ : Type*} {A : F}

namespace Passage

section
variable {U : σ → Web F} [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
variable {W : Web F} [Lat W] [Blocks W] {p : Passage U W (fun _ => 1)}

lemma Full.read (hp : p.Full) (f : σ → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) :
    ∃ a, p.Read f a := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨x, hx⟩ := hp (A := F.unit) (fun i => AR.anchor (f i)) ⟨C, fun i => by
    simpa [size_anchor, Lat.rate_one] using hC i⟩
  exact ⟨len x, by simpa [len_anchor, Lat.rate_one] using hx.len_one⟩

lemma Rel.pair {x y : W A} {f g} (hx : p.Rel f x) (hy : p.Rel g y) :
    p.Read (fun i => AR.pair (f i) (g i)) (AR.pair x y) := by
  simpa [AR.pair, sub_eq_add_neg, div_eq_inv_mul] using
    ((hx.size_one.add hy.size_one).add ((hx.dist_one hy).mul (-1))).mul (2⁻¹)


lemma ray (hp : p.Full) (x : Tits (W A)) (f : ∀ i, Tits (U i A))
    (hx : ∀ t, 0 ≤ t → p.Rel (fun i => f i t) (x t))
    {y : W A} {g} (hy : p.Rel g y)
    (bd : ∃ C, ∀ i, |rayPair (f i) (g i)| ≤ C) :
    p.Read (fun i => rayPair (f i) (g i)) (rayPair x y) := by
  obtain ⟨a, ha⟩ := hp.read _ bd
  suffices a = rayPair x y by rwa [← this]
  have bound (t : ℝ) (ht : 0 ≤ t) :
      |t * (a - rayPair x y)| ≤ size y ^ 2 / 2 := by
    have h₁ := (ha.mul t).le ((hx t ht).pair hy) (.of_forall fun i =>
      (rayPair_sandwich (f i) (g i) ht).1)
    have h₂ := ((hx t ht).pair hy).le ((ha.mul t).add (hy.size_one.mul (2⁻¹)))
      (.of_forall fun i => by simpa [div_eq_inv_mul] using (rayPair_sandwich (f i) (g i) ht).2)
    obtain ⟨h₃, h₄⟩ := rayPair_sandwich x y ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra h
  have pos := abs_pos.mpr (sub_ne_zero.mpr h)
  have hh := bound ((size y ^ 2 / 2 + 1)/|a-rayPair x y|) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (_:ℝ) / _), div_mul_cancel₀ _ pos.ne'] at hh
  linarith


lemma cue (p : Passage U W (fun _ => 1)) (m : Cue A) (t : ℝ) :
    p.Rel (fun i => m.run (U i) t) (m.run W t) := by
  induction m with
  | anchor => exact p.scalar _
  | act g _ h => exact h.act g
  | ten _ _ h k => exact h.ten k
  | stack I _ h => exact p.stack I h
  | mix I g _ h => exact h.mix I g

end
end Passage

variable {W : Web F} [Lat W] [Blocks W]

/-- A fed passage. -/
structure Feed (r : σ → Room S) (W : Web F) [Lat W] [Blocks W]
    (p : Passage (fun i => (r i).W) W (fun _ => 1)) where
  full : p.Full
  clear : Clear r
  triv : ∀ i, TrivialCenter (r i).W
  play : Run S W
  rel {A : F} (x : S.Var A) {t : ℝ} (ht : 0 ≤ t) :
    p.Rel (fun i => (r i).play x t) (play x t)

variable {r : σ → Room S} {p : Passage (fun i => (r i).W) W (fun _ => 1)}

lemma Passage.Full.feed (hp : p.Full) (clear : Clear r) (triv : ∀ i, TrivialCenter (r i).W) :
    Nonempty (Feed r W p) := by
  have ex {A : F} (x : S.Var A) (t : ℝ) :
      ∃ y : W A, 0 ≤ t → p.Rel (fun i => (r i).play x t) y := by
    by_cases ht : 0 ≤ t
    · simp [ht]
      obtain ⟨C, hC⟩ := clear.speed x
      exact hp _ ⟨t*C, fun i => by
        rw [(clear.sound x).size_apply i ht]
        exact mul_le_mul_of_nonneg_left (hC i) ht⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose y hy using @ex
  exact ⟨hp, clear, triv, y, fun x _ ht => hy x _ ht⟩

namespace Feed

variable (d : Feed r W p)

abbrev room : Room S where
  W := W
  play := d.play

lemma vocal : Vocal d.room where
  ray x := by
    intro s t hs ht
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow]
    refine ((d.rel x hs).dist_one (d.rel x ht)).eq
      (((d.rel x le_rfl).dist_one (d.rel x zero_le_one)).mul _)
      (.of_forall fun i => ?_)
    rw [d.clear.ray i x hs ht, mul_pow]
  zero x := (d.rel x le_rfl).eq p.zero (.of_forall fun i => d.clear.zero i x)
  tight x := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨C, _, hC⟩ := d.clear.tails x _ (half_pos hε)
    refine ⟨_, capped_clip (d.play x 1) (-C) C, ?_⟩
    rw [dist_comm]
    exact lt_of_le_of_lt (((d.rel x zero_le_one).clip _ _).dist_le (d.rel x zero_le_one)
      (.of_forall fun i => by simpa only [div_one] using hC i)) (half_lt_self hε)
  center x := by
    refine ((d.rel x zero_le_one).shift_one (-len (d.play x 1))).center
      (.of_forall fun i => ?_)
    have := d.triv i
    rw [(d.rel x zero_le_one).len_one.eq (p.const _) (.of_forall fun j => d.clear.len_eq j i x)]
    exact center_dev _

lemma rel_note (z : Broadcast S A) {t : ℝ} (ht : 0 ≤ t) :
    p.Rel (fun i => z.run (r i).play t) (z.run d.play t) := by
  induction z with
  | var x s hs => exact d.rel x (mul_nonneg ht hs.le)
  | cue m => exact p.cue m t
  | ten _ _ h k => exact h.ten k

end Feed

def direction (s : Room S) (z : Broadcast S A) : Tits (s.W A) :=
  heading (z.run s.play)

lemma direction_apply (hr : Clear r) (i : σ) (z : Broadcast S A) {t : ℝ} (ht : 0 ≤ t) :
    direction (r i) z t = z.run (r i).play t :=
  heading_apply ((z.sound hr).ray i) ((z.sound hr).zero i) ht

lemma direction_pairing (hr : Clear r) (i : σ) (z : Broadcast S A) (m : Cue A) (t : ℝ) :
    rayPair (direction (r i) z) (m.run (r i).W t) = (r i).pairing z m t :=
  ray_pair_congr (fun _ => direction_apply hr i z) _

lemma pairing_bound (hr : Clear r) (z : Broadcast S A) (m : Cue A) :
    ∃ C, ∀ i {t : ℝ}, 0 ≤ t → |(r i).pairing z m t| ≤ t*C := by
  obtain ⟨B, hB⟩ := (z.sound hr).speed
  have mc := m.sound (fun i => (r i).W)
  obtain ⟨D, hD⟩ := mc.speed
  refine ⟨B*D, fun i t ht => ?_⟩
  rw [← direction_pairing hr]
  refine (abs_rayPair ..).trans ?_
  rw [direction_apply hr i z zero_le_one, mc.size_apply i ht, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hB i) (hD i) (size_nonneg _)
    ((size_nonneg _).trans (hB i))) ht

lemma Feed.pairing (d : Feed r W p) (z : Broadcast S A) (m : Cue A) {t : ℝ} (ht : 0 ≤ t) :
    p.Read (fun i => (r i).pairing z m t) (d.room.pairing z m t) := by
  let x : Tits (W A) := note (lead d.room) z
  have e : rayPair x (m.run W t) = d.room.pairing z m t :=
    ray_pair_congr (fun _ => d.vocal.at_note z) _
  rw [← e]
  simp_rw [← direction_pairing d.clear]
  refine Passage.ray d.full x (fun i => direction (r i) z) (fun s hs => ?_) (p.cue _ _) ?_
  · rw [show x s = _ from d.vocal.at_note z hs]
    exact (d.rel_note z hs).congr (fun i => (direction_apply d.clear i z hs).symm)
  · obtain ⟨C, hC⟩ := pairing_bound d.clear z m
    simp_rw [direction_pairing d.clear]
    exact ⟨_, fun i => hC i ht⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
