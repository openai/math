module

import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BlendAPI

/-! Closure of the trace relation, to take mesh limits. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
open LMS Filter Topology

namespace Trace

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : Step → LMS C} {G : LMS C}
  (T : Trace S G) {A B : Row C}

lemma pos : ∀ᶠ z in T.lim, 0 < z.2 :=
  T.small.eventually self_mem_nhdsWithin

def sep (x y : ∀ i, ℝ → S i A) (z : ℕ × ℝ) : ℝ :=
  dist (x (.geo z.1) z.2) (y (.geo z.1) z.2) / z.2

/-- Closure of the relation in joint distances (rescaled on the family side). -/
def Adheres (x : ∀ i, ℝ → S i A) (p : G A) : Prop :=
  ∀ ε > (0 : ℝ), ∃ x' p', T.gives x' p' ∧ dist p p' < ε ∧ ∀ᶠ z in T.lim, sep x x' z ≤ ε

variable {x y : ∀ i, ℝ → S i A} {p q : G A}

lemma adheres (h : T.gives x p) : T.Adheres x p :=
  fun ε hε ↦ ⟨x, p, h, by simpa, Eventually.of_forall (by simpa [sep] using hε.le)⟩

lemma converge {x : ∀ i, ℝ → S i A}
    (h : ∀ ε > (0 : ℝ), ∃ x' p', T.gives x' p' ∧ ∀ᶠ z in T.lim, sep x x' z ≤ ε) :
    ∃ p, T.Adheres x p := by
  obtain ⟨e, _, he, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose X P hP hX using fun n => h _ (he n)
  have c : CauchySeq P := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt (b := e m + e n) ?_ ?_⟩
    · refine le_of_tendsto (T.metric (hP m) (hP n)) ?_
      filter_upwards [hX m, hX n, T.pos] with z hm hn hz
      refine le_trans ?_ (add_le_add hm hn)
      rw [sep, sep, ← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle_left ..) hz.le
    · exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.1 hp ε hε).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  rw [dist_comm] at hn
  exact ⟨X n, P n, hP n, hn, (hX n).mono fun _ h => h.trans hn'.le⟩

variable {T}

lemma Adheres.metric (hx : T.Adheres x p) (hy : T.Adheres y q) :
    Tendsto (sep x y) T.lim (𝓝 (dist p q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let r := ε/5
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨x', p', hx', hp, hx⟩ := hx r hr
  obtain ⟨y', q', hy', hq, hy⟩ := hy r hr
  have h' : Tendsto (sep x' y') T.lim (𝓝 (dist p' q')) := T.metric hx' hy'
  filter_upwards [T.pos, hx, hy, Metric.tendsto_nhds.1 h' r hr] with z hz hx hy hz'
  have hb : dist (sep x y z) (sep x' y' z) ≤ r + r := by
    refine le_trans ?_ (add_le_add hx hy)
    unfold sep
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hz, ← Real.dist_eq,
      ← add_div]
    exact div_le_div_of_nonneg_right (dist_dist_dist_le ..) hz.le
  calc
    _ ≤ dist (sep x y z) (sep x' y' z) +
        (dist (sep x' y' z) (dist p' q') + dist (dist p q) (dist p' q')) :=
      (dist_triangle ..).trans (add_le_add le_rfl (dist_triangle_right ..))
    _ < (r+r) + (r + (r+r)) := add_lt_add_of_le_of_lt hb
      (add_lt_add hz' ((dist_dist_dist_le ..).trans_lt (add_lt_add hp hq)))
    _ = _ := by unfold r; ring

lemma Adheres.eq_of_eventuallyEq (hx : T.Adheres x p) (hy : T.Adheres y q)
    (h : ∀ᶠ z in T.lim, x (.geo z.1) z.2 = y (.geo z.1) z.2) : p = q := by
  refine dist_eq_zero.mp (tendsto_nhds_unique (hx.metric hy) ?_)
  exact tendsto_const_nhds.congr' <| h.mono fun _ h => by simp [sep, h]

lemma Adheres.map (hx : T.Adheres x p)
    (f : ∀ i, ℝ → S i A → S i B) (g : G A → G B)
    (hf : ∀ i t a b, dist (f i t a) (f i t b) ≤ dist a b)
    (hg : ∀ a b, dist (g a) (g b) ≤ dist a b)
    (h : ∀ x' p', T.gives x' p' → T.gives (fun i t => f i t (x' i t)) (g p')) :
    T.Adheres (fun i t => f i t (x i t)) (g p) := by
  intro ε hε
  obtain ⟨x', p', hx, hp, hx'⟩ := hx ε hε
  refine ⟨_, _, h _ _ hx, (hg _ _).trans_lt hp, ?_⟩
  filter_upwards [hx', T.pos] with z hx' hz
  exact (div_le_div_of_nonneg_right (hf ..) hz.le).trans hx'

lemma Adheres.act (hx : T.Adheres x p) (e : A.Iso B) :
    T.Adheres (fun i t => (S i).act e (x i t)) (G.act e p) :=
  hx.map (fun i _ => (S i).act e) _ (by simp) (by simp) fun _ _ h => T.act h e

lemma Adheres.le_shift (hx : T.Adheres x p) {r : ℝ}
    (h : ∀ᶠ z in T.lim, x (.geo z.1) z.2 ≤ BT.shift 0 (z.2 * r)) :
    p ≤ BT.shift 0 r := by
  have hb : T.gives (A := A) _ _ := T.shift (T.zero A) r
  have hs := hx.map
    (fun i t a => a ⊔ BT.shift 0 (t*r)) (fun a => a ⊔ BT.shift 0 r)
    (by intros; exact BTMetric.dist_sup_right_le ..) (by intros; exact BTMetric.dist_sup_right_le ..)
    (fun _ _ h => T.sup h hb)
  exact sup_eq_right.mp (hs.eq_of_eventuallyEq (T.adheres hb) (h.mono fun _ => sup_eq_right.mpr))

lemma Adheres.shift_le (hx : T.Adheres x p) {r : ℝ}
    (h : ∀ᶠ z in T.lim, BT.shift 0 (z.2 * r) ≤ x (.geo z.1) z.2) :
    BT.shift 0 r ≤ p := by
  have hb : T.gives (A := A) _ _ := T.shift (T.zero A) r
  have hs := hx.map
    (fun i t a => a ⊔ BT.shift 0 (t*r)) (fun a => a ⊔ BT.shift 0 r)
    (by intros; exact BTMetric.dist_sup_right_le ..) (by intros; exact BTMetric.dist_sup_right_le ..)
    (fun _ _ h => T.sup h hb)
  exact sup_eq_left.mp (hs.eq_of_eventuallyEq hx (h.mono fun _ => sup_eq_left.mpr))

end Trace
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
