module

import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.GeoBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Seed.Trace
import OAI.NumberTheory.Langlands.Merge
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Detection at a witness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters
open _root_.Filter
variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}
variable {W : WorldF F} {d : Seed W} {t : ℝ}

/-- The specialization of the generic state after scaling. -/
def flow (w : FinPlace F) (t : ℝ) (x : State W.gen A) :=
  W.sun w (dilate t x)

variable [Standard W]

lemma flow_ray (x : State W.gen A) :
    ((W.sun w).dir x).ray 0 t = flow w t x :=
  Solar.dir_ray ..

lemma flow_zero : flow w t (0 : State W.gen A) = 0 := by simp [flow]

lemma flow_push (e : Gate A C) (x : State W.gen A) :
    flow w t (push e x) = push e (flow w t x) := by
  unfold flow; rw [← push_dilate, Solar.map_push]

lemma flow_anchor (W : WorldF F) [Standard W] (w : FinPlace F) (A : Letter) (ht : 0 ≤ t) :
    flow w t (anchor W.gen A 1) = anchor (W.loc w) A t := by
  rw [flow, dilate_anchor _ _ _ ht, mul_one, Solar.map_anchor]

lemma flow_tens (x : State W.gen A) (y : State W.gen C) :
    flow w t (x ⊗ₑ y) = flow w t x ⊗ₑ flow w t y := by
  unfold flow; rw [dilate_tens, Solar.map_tens]

lemma flow_speed (x : State W.gen A) (ht : 0 ≤ t) :
    dist (flow w t x) 0 ^ 2 = t^2 * dist x 0 ^ 2 := by
  rw [← flow_ray, Tits.dist_ray_base _ _ ht, Solar.dir_speed, mul_pow]

lemma velocity_le {X : Type} [MetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X]
    (ξ η : Tits X) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → dist (ξ.ray 0 t) (η.ray 0 t) ^ 2 ≤ t^2 * c) :
    dist ξ η ^ 2 ≤ c := by
  apply le_of_tendsto ((ξ.tendsto_ratio η 0 0).pow 2)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [div_pow]
  exact (div_le_iff₀' (sq_pos_of_pos ht)).mpr (h _ ht)

class Recognizable (W : WorldF F) : Prop where
  isom (w : FinPlace F) (A : Letter) :
    Isometry ((W.sun w).dir : State W.gen A → _)

variable [Recognizable W]

lemma recognize_le (w : FinPlace F) {x x' : State W.gen A} {c : ℝ}
    (h : ∀ t : ℝ, 0 < t → dist (flow w t x) (flow w t x') ^ 2 ≤ t^2 * c) :
    dist x x' ^ 2 ≤ c := by
  rw [← (Recognizable.isom (W := W) w A).dist_eq x x']
  apply velocity_le
  simpa only [flow_ray]

lemma recognize (w : FinPlace F) {x x' : State W.gen A}
    (h : ∀ t : ℝ, 0 < t → flow w t x = flow w t x') :
    x = x' := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply recognize_le w
  intro t ht
  simp [h _ ht]

lemma recognize_low (w : FinPlace F) {x : State W.gen A}
    (h : ∀ t : ℝ, 0 < t → LowAll (flow w t x) 0) : LowAll x 0 := by
  intro B f
  apply recognize w
  intro t ht
  have h := h t ht B f
  rw [Low, anchor_zero, Emit] at h
  rwa [anchor_zero, flow_push, flow_tens, flow_zero]

namespace Seed

def Shows (d : Seed W) (x : State W.gen A) (y : A → 𝓞 F) (I : Band) : Prop :=
  ∀ ⦃w : FinPlace F⦄ ⦃b⦄ (h : Witness w y I b) {t : ℝ},
    0 < t → flow w t x = d.ray h.split y I t

variable [Good d] [EchoKit] {x : State W.gen A}

omit [Recognizable W] in
lemma Shows.dir (hx : d.Shows x y I) (h : Witness w y I b) :
    (W.sun w).dir x = (d.receiver h.split y).dir (frame _ I) :=
  ((d.laws h.split y).dir_iff (d.receive h)).mpr fun _ => hx h

omit [Recognizable W] in
lemma Shows.size (hx : d.Shows x y I) (l : Lit y I) : dist x 0 ^ 2 = I.len := by
  obtain ⟨w, _, h⟩ := l
  simpa only [hx h one_pos, d.size_ray h zero_le_one, one_pow, one_mul]
    using (flow_speed (w := w) x zero_le_one).symm

omit [Recognizable W] in
lemma Shows.lon (hx : d.Shows x y I) (l : Lit y I) : lon x = I.len := by
  obtain ⟨w, _, h⟩ := l
  have a := congrArg EN.lon (hx h one_pos)
  simpa only [flow, Solar.lon_map, lon_dilate x zero_le_one,
    d.lon_ray h zero_le_one, one_mul] using a

lemma Shows.low (hx : d.Shows x y I) (l : Lit y I) : LowAll x 0 := by
  obtain ⟨w, _, h⟩ := l
  apply recognize_low w
  intro t ht
  rw [hx h ht]
  exact d.low_ray h ht.le

omit [Recognizable W] in
lemma shows_zero (e : I.len = 0) : d.Shows 0 y I := by
  intro w b h t ht
  have a := d.size_ray h ht.le
  rw [flow_zero]
  symm
  rw [e, mul_zero, sq_eq_zero_iff, dist_eq_zero] at a
  exact a

omit [Good d] [EchoKit] in
lemma Shows.eq (hx : d.Shows x y I) {z} (hz : d.Shows z y I) (l : Lit y I) :
    x = z := by
  obtain ⟨w, _, h⟩ := l
  exact recognize w (fun _ ht => (hx h ht).trans (hz h ht).symm)

end Seed

structure Stitch (I J K : Band) : Prop where
  hi : 0 ≤ I.len
  hj : 0 ≤ J.len
  mid : I.hi = J.lo
  left : K.lo = I.lo
  right : K.hi = J.hi

variable {K : Band}

namespace Stitch

lemma le_left (e : Stitch I J K) : I ≤ K :=
  ⟨e.left.le, by rw [e.mid, e.right]; exact sub_nonneg.mp e.hj⟩

lemma le_right (e : Stitch I J K) : J ≤ K :=
  ⟨by rw [e.left, ← e.mid]; exact sub_nonneg.mp e.hi, e.right.ge⟩

lemma lit_left (e : Stitch I J K) (l : Lit y K) : Lit y I :=
  l.shorten e.hi (Band.len_mono e.le_left)

lemma lit_right (e : Stitch I J K) (l : Lit y K) : Lit y J :=
  l.shorten e.hj (Band.len_mono e.le_right)

end Stitch

namespace Seed

variable [Good d] [EchoKit] {x z : State W.gen A}

lemma Shows.merge (e : Stitch I J K) (hx : d.Shows x y I) (hz : d.Shows z y J) :
    d.Shows (coneAdd x z) y K := by
  intro w b h t ht
  have hi := h.shorten e.hi (Band.len_mono e.le_left)
  have hj := h.shorten e.hj (Band.len_mono e.le_right)
  have L := d.laws h.split y
  exact (L.dir_iff (d.receive h)).mp
    (L.merge (d.receive hi) (d.receive hj) (d.receive h)
      (Fold.splice _ e.hi e.hj e.mid e.left e.right)
      (hx.dir hi) (hz.dir hj) ((Recognizable.isom (W := W) w A).dist_eq ..)).2 t ht

lemma Shows.nested (hx : d.Shows x y I) (hz : d.Shows z y J)
    (hi : 0 ≤ I.len) (l : Lit y J) (e : I ≤ J) :
    dist x z ^ 2 = J.len - I.len := by
  obtain ⟨w, _, h⟩ := l
  have g := h.shorten hi (Band.len_mono e)
  have q := (d.laws h.split y).pairing_sub (d.receive h) (d.receive g) (Fold.sub _ e)
  rw [← hx.dir g, ← hz.dir h, pairing,
      (Recognizable.isom (W := W) w A).dist_eq z x,
      Solar.dir_speed, Solar.dir_speed] at q
  change _ = 1 * Fr.rate 1 (frame _ I) at q
  rw [Fold.rate _ hi, hz.size h.lit, hx.size g.lit, dist_comm z x] at q
  linarith

end Seed

/-- The generic installation desideratum. -/
def Installed (d : Seed W) (Q : Query W) : Prop :=
  ∀ {A : Letter} {I} {y : A → 𝓞 F}, Lit y I → d.Shows (Q.q y I) y I

namespace Installed

variable [Seed.Good d] [EchoKit] {Q : Query W} (k : Installed d Q)
include k

lemma merge (e : Stitch I J K) (l : Lit y K) :
    Q.q y K = coneAdd (Q.q y I) (Q.q y J) :=
  (k l).eq (Seed.Shows.merge e (k (e.lit_left l)) (k (e.lit_right l))) l

omit [Recognizable W] in
lemma early (h : Witness w y I b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc 0 δ,
      On (flow w t (Q.q y I)) (residue w b y) := by
  refine ⟨log w.p.val * exp I.lo,
    mul_pos (log_pos (by exact_mod_cast w.p.property.one_lt)) (exp_pos _), fun t ht => ?_⟩
  rw [k h.lit h ht.1]
  exact d.early h ht.1.le ht.2

lemma zero (l : Lit y I) (e : I.len = 0) : Q.q y I = 0 :=
  (k l).eq (Seed.shows_zero e) l

variable [PredictionResults]

lemma relabel (l : Lit y I) (e : Gate A C) :
    push e (Q.q y I) = Q.q (y ∘ e.symm) I := by
  obtain ⟨w, _, h⟩ := l
  have g := h.gate e.symm
  apply recognize w
  intro t ht
  rw [flow_push, k h.lit h ht, k g.lit g ht, d.relabel h ht.le e]

lemma unscale (h : Witness w y I b) {u : 𝓞 F} (hu : ‖emb h.split u‖ = 1) :
    Q.q (fun a => u * y a) I = Q.q y I := by
  apply recognize w
  intro t ht
  have g := h.mul hu
  rw [k g.lit g ht, k h.lit h ht, d.ray_mul h ht.le hu]

lemma unit (l : Lit y I) (u : (𝓞 F)ˣ) :
    Q.q (fun a => (u : 𝓞 F) * y a) I = Q.q y I := by
  obtain ⟨_, _, h⟩ := l
  exact k.unscale h (emb_unit_norm h.split u)

lemma duplicate (l : Lit y I) (C : Letter) :
    Q.q (fun p : A.prod C => y p.1) I = Q.q y I ⊗ₑ 0 := by
  obtain ⟨w, _, h⟩ := l
  apply recognize w
  intro t ht
  have g : Witness w (fun p : A.prod C => y p.1) I _ :=
    h.comp Equip.prod_fst
  rw [k g.lit g ht, flow_tens, k h.lit h ht, flow_zero, d.duplicate h ht.le]

omit [Recognizable W] in
lemma digit {z : A.prod C → 𝓞 F} {n : ℕ} (h : Witness w z J b)
    (r : ReadsDigit h.split y z n) (c : Nat.card C = w.q ^ n)
    (hl : 0 ≤ I.len) (lo : J.lo = I.lo) (hi : J.hi = I.hi + n * log w.q)
    (ht : t ∈ Set.Icc 0 (log w.q * exp I.hi)) :
    flow w t (Q.q z J) = flow w t (Q.q y I) ⊗ₑ anchor (W.loc w) C t := by
  have g := h.down r c hl (by unfold Band.len; rw [lo, hi]; ring)
  rcases ht.1.eq_or_lt with e|e
  · subst t
    simp [flow]
  rw [k h.lit h e, k g.lit g e]
  exact d.ray_digit h r c hl lo hi ht.1 ht.2

end Installed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
