module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Reduction
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Generation
import OAI.NumberTheory.HeckeWeil.AR.Sun

/-!
# Specialization in rank windows; transfer and loss control
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR Set First

universe u v

variable {ι : Type v} {ν : ι → ℝ} [AngleAPI.{u,v}] (A : Arith.{u} ν)
    (i : ι) {t : ℝ}

/-- Specialization of a bounded nonnegative flag in a local rank window. -/
def screen (ht : 0 ≤ t) {x : A.X} (hx : InCap 0 t x) : Win (A.Y i) t :=
  ⟨A.R i x, by
    rw [max_eq_left ht]
    exact specialize_cap (A.arith.mono i) (A.isSpec i) ht hx⟩

variable (ht : 0 ≤ t) {x : A.X} (hx : InCap 0 t x)

lemma len_screen : len (screen A i ht hx) = len x := (A.arith.solar i).len _

lemma screen_le_iff (z) :
    screen A i ht hx ≤ z ↔ ∀ s, 0 < s → ∀ h : s ≤ t,
      Win.widen h (A.red i s (cut x s)) ≤ z := by
  have g := generation (A.arith.mono i) (A.isSpec i) ht hx (len_screen A i ht hx).le
  change A.R i x ≤ z.val ↔ _
  refine ⟨fun e s hs h => (g.1 ⟨s, ⟨hs.le, h⟩, rfl⟩).trans e, fun e => g.2 ?_⟩
  rintro _ ⟨s, ⟨hs, h⟩, rfl⟩
  rcases hs.eq_or_lt with rfl | hs
  · exact ((A.isSpec i).nonpos _ le_rfl).trans_le z.nonneg
  exact e s hs h

lemma screen_bound (u : A.L) (bound : ∀ s, 0 < s → s ≤ t → cut x s ≤ u) :
    screen A i ht hx ≤ A.red i t u :=
  (screen_le_iff ..).mpr fun s hs h =>
    (A.widen_red_le i _ h).trans (A.red_mono i t (bound s hs h))

lemma screen_le {y : A.X} (hy : InCap 0 t y)
    (cmp : ∀ a b, 0 < a → a < b → b ≤ t →
      A.red i (b-a) (cut x b) ≤ A.red i (b-a) (cut y a)) :
    screen A i ht hx ≤ screen A i ht hy :=
  show A.R i x ≤ A.R i y from
  specialize_le (A.arith.mono i) (A.isSpec i) (A.arith.solar i).len ht hx hy cmp

variable {A} {B : Arith.{u} ν}

lemma screen_map (r : Arrow A B) {y : B.X} (hy : InCap 0 t y)
    (map : ∀ s, 0 < s → s ≤ t → r.map (cut x s) ≤ cut y s) :
    (r.loc i t).map (screen A i ht hx) ≤ screen B i ht hy := by
  rw [Pull.map_le_iff, screen_le_iff]
  intro s hs h
  rw [← Pull.map_le_iff, r.loc_widen]
  refine le_trans ?_ ((screen_le_iff B i ht hy _).mp le_rfl s hs h)
  exact (Win.widen_le_widen ..).mpr ((r.loc_red ..).trans (B.red_mono i s (map _ hs h)))

omit [AngleAPI] in
private lemma kernel_loss {L L' : Type*} [RankLat L] [RankLat L']
    (r : Pull L L') {u v} (h : u ≤ v) :
    len u - len (r.map u) ≤ len v - len (r.map v) := by
  rw [r.len_map, r.len_map, sub_sub_cancel, sub_sub_cancel]
  exact len_mono (inf_le_inf h le_rfl)

include ht hx in
/-- Compare two specialized flags after dropping tape widths. If the
wider screens compare, their common part still compares downstairs,
and loss in length is controlled by a single upstairs object
(e.g. the first packet). -/
theorem screen_loss (r : Arrow A B)
    {y : A.X} (hy : InCap 0 t y)
    {x' y' : B.X} (hx' : InCap 0 t x') (hy' : InCap 0 t y')
    (lx : len x' = len x) (ly : len y' = len x)
    (mx : ∀ s, 0 < s → s ≤ t → r.map (cut x s) ≤ cut x' s)
    (my : ∀ s, 0 < s → s ≤ t → r.map (cut y s) ≤ cut y' s)
    (cmp : ∀ a b, 0 < a → a < b → b ≤ t →
      A.red i (b-a) (cut x b) ≤ A.red i (b-a) (cut y a))
    (u : A.L) (hu : ∀ s, 0 < s → s ≤ t → cut x s ≤ u)
    {C : ℝ} (hc : t * len u - len ((r.loc i t).map (A.red i t u)) ≤ C) :
    dist (B.R i x') (B.R i y') ^ 2 ≤ t * (2 * C) := by
  let w := (r.loc i t).map (screen A i ht hx)
  have wx : w ≤ screen B i ht hx' := screen_map i ht hx r hx' mx
  have wy : w ≤ screen B i ht hy' :=
    ((r.loc i t).map_mono (screen_le A i ht hx hy cmp)).trans (screen_map i ht hy r hy' my)
  have d : len x - len w ≤ C := by
    rw [← len_screen A i ht hx]
    refine (kernel_loss (r.loc i t) (screen_bound A i ht hx u hu)).trans ?_
    rwa [A.len_red i _ ht]
  refine (dist_sq_cap (screen B i ht hx').cap (screen B i ht hy').cap).trans ?_
  rw [max_eq_left ht, sub_zero]
  apply mul_le_mul_of_nonneg_left _ ht
  refine (d1_triangle (screen B i ht hx') w (screen B i ht hy')).trans ?_
  rw [d1_of_ge wx, d1_of_le wy, len_screen, len_screen, lx, ly, two_mul]
  exact add_le_add d d

end OAI.NumberTheory.BSD.RADCOM.Jet
