module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Feed
public import OAI.NumberTheory.BSD.RADCOM.C02.Zoom
import OAI.NumberTheory.HeckeWeil.AR.Charge

/-!
# Room zoom and pairing slope
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} [Copies F] {S : Signals F} {A : F}
variable {σ : Type*} {r : σ → Room S}

section
variable (L : Room S) {s : ℝ} (hs : 0 < s)
include hs

lemma zoom_dist (x y : (L.zoom s).W A) :
    dist x y = dist x.val y.val / s := by
  change Rescale.factor s⁻¹ * _ = _
  rw [Rescale.factor_eq (inv_pos.mpr hs), inv_mul_eq_div]

lemma zoom_size (x : (L.zoom s).W A) : size x = size x.val / s :=
  zoom_dist L hs x 0

lemma zoom_len (x : (L.zoom s).W A) : len x = len x.val / s := by
  change Rescale.factor s⁻¹ * _ = _
  rw [Rescale.factor_eq (inv_pos.mpr hs), inv_mul_eq_div]

lemma zoom_anchor (t : ℝ) : (anchor t : (L.zoom s).W A).val = anchor (s*t) := by
  change anchor (t / Rescale.factor s⁻¹) = _
  rw [Rescale.factor_eq (inv_pos.mpr hs), div_inv_eq_mul, mul_comm]

lemma zoom_clip (x : (L.zoom s).W A) (a b : ℝ) :
    (clip x a b).val = clip x.val (s*a) (s*b) := by
  rw [clip, clip, ← zoom_anchor L hs, ← zoom_anchor L hs]; rfl


lemma zoom_cue (m : Cue A) (t : ℝ) :
    (m.run (L.zoom s).W t).val = m.run L.W (s*t) := by
  induction m with
  | anchor => rw [Cue.run, zoom_anchor L hs, Cue.run, mul_assoc]
  | stack _ _ h =>
    rw [Cue.run, Cue.run]
    simp_rw [← h]; rfl
  | act _ _ h | mix _ _ _ h =>
    rw [Cue.run, Cue.run, ← h]; rfl
  | ten _ _ h k =>
    rw [Cue.run, Cue.run, ← h, ← k]; rfl

lemma zoom_broadcast (z : Broadcast S A) (t : ℝ) :
    (z.run (L.zoom s).play t).val = z.run L.play (s*t) := by
  induction z with
  | var => rw [Broadcast.run, Broadcast.run, mul_assoc]; rfl
  | cue => exact zoom_cue L hs _ t
  | ten _ _ h k =>
    rw [Broadcast.run, Broadcast.run, ← h, ← k]; rfl

lemma zoom_pairing (z : Broadcast S A) (rz : IsRay (z.run L.play))
    (zz : z.run L.play 0 = 0) (m : Cue A) (t : ℝ) :
    (L.zoom s).pairing z m t = L.pairing z m (s*t) / s := by
  let x := direction L z
  have e (u : ℝ) (hu : 0 ≤ u) : x u = z.run L.play u := heading_apply rz zz hu
  rw [Room.pairing, Room.pairing, ← ray_pair_congr e]
  rw [rayPair]
  apply Tendsto.limUnder_eq
  refine (((tendsto_rayPair x _).comp (tendsto_id.const_mul_atTop hs)).div_const s).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [Function.comp_apply, id_eq, zoom_size L hs, zoom_dist L hs, zoom_broadcast L hs,
    zoom_cue L hs, e _ (mul_nonneg hs.le hu.le)]
  field_simp

end

variable (hr : Clear r)
include hr

lemma pairing_zoom (i : σ) {s : ℝ} (hs : 0 < s) (z : Broadcast S A) (m : Cue A) (t : ℝ) :
    ((r i).zoom s).pairing z m t = (r i).pairing z m (s*t) / s :=
  zoom_pairing _ hs z ((z.sound hr).ray i) ((z.sound hr).zero i) m t

lemma clear_zoom (s : σ → ℝ) (hs : ∀ i, 0 < s i) :
    Clear (fun i => (r i).zoom (s i)) where
  zero i _ x := by
    apply Rescale.ext
    change (r i).play x (s i * 0) = 0
    rw [mul_zero, hr.zero]
  ray i _ x := isRay_of_dist (v := dist ((r i).play x 0) ((r i).play x 1)) (by
    intro t u ht hu
    rw [zoom_dist _ (hs i)]
    change dist ((r i).play x (s i*t)) ((r i).play x (s i*u)) / _ = _
    rw [hr.ray i x (mul_nonneg (hs i).le ht) (mul_nonneg (hs i).le hu),
      ← mul_sub, abs_mul, abs_of_pos (hs i), mul_assoc, mul_div_cancel_left₀ _ (hs i).ne'])
  speed x := by
    obtain ⟨C, hC⟩ := hr.speed x
    refine ⟨C, fun i => ?_⟩
    rw [zoom_size _ (hs i)]
    change size ((r i).play x (s i * 1)) / _ ≤ C
    rw [mul_one, (hr.sound x).size_apply i (hs i).le, mul_div_cancel_left₀ _ (hs i).ne']
    exact hC i
  len_eq i j _ x := by
    rw [zoom_len _ (hs i), zoom_len _ (hs j)]
    change len ((r i).play x (s i * 1)) / _ = len ((r j).play x (s j * 1)) / _
    rw [mul_one, mul_one, (hr.sound x).len_apply i (hs i).le,
      (hr.sound x).len_apply j (hs j).le, mul_div_cancel_left₀ _ (hs i).ne',
      mul_div_cancel_left₀ _ (hs j).ne', hr.len_eq i j]
  tails x ε hε := by
    obtain ⟨C, p, hC⟩ := (hr.sound x).tails_all ε hε
    refine ⟨C, p, fun i => ?_⟩
    rw [zoom_dist _ (hs i), zoom_clip _ (hs i), div_le_iff₀' (hs i), mul_neg]
    change dist (clip ((r i).play x (s i*1)) _ _) ((r i).play x (s i*1)) ≤ _
    rw [mul_one]
    exact hC i (hs i).le

lemma clear_comp {τ : Type*} (f : τ → σ) : Clear (fun a => r (f a)) where
  zero _ := hr.zero _
  ray _ := hr.ray _
  speed x := (hr.speed x).imp fun _ h _ => h _
  len_eq _ _ := hr.len_eq _ _
  tails x ε hε := (hr.tails x ε hε).imp fun _ h => ⟨h.1, fun a => h.2 (f a)⟩

lemma pairing_lower (i : σ) (z : Broadcast S A) (m : Cue A) {s t a : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (h : t * a ≤ (r i).pairing z m t) :
    s * a ≤ (r i).pairing z m s := by
  rw [← direction_pairing hr] at h ⊢
  have mc := m.sound (fun i => (r i).W)
  rw [← (mc.ray i).chord_fraction hs hst]
  refine le_trans ?_ (rayPair_chord ..)
  rw [mc.zero, rayPair_origin, mul_zero, zero_add]
  exact le_trans (by rw [← mul_assoc, fraction_mul hs hst])
    (mul_le_mul_of_nonneg_left h (fraction s t).property.1)

lemma pairing_silent (i : σ) (z : Broadcast S A) :
    (r i).pairing z (.anchor A 0) 1 = 0 := by
  rw [← direction_pairing hr]
  simp [Cue.run]

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
