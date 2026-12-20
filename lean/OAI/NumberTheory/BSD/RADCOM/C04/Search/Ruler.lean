module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Slice
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Tune
import OAI.NumberTheory.HeckeWeil.Money

/-!
Axis-local geometry of central cells.

At the scale index on that axis, a *ruler* measures lengths on the axis.
A central age cell occupies the interval between consecutive marks (`tick`) on the ruler.
There are k such cells, on top of a small initial segment. With the transverse cutting
(only axis zero, the common x-column for the given bin), a cell has amount v/k.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Set

variable {g n k : ℕ} {i : Axis g}

structure Ruler (n k : ℕ) (i : Axis g) where
  u : ℕ

def ruler (n k : ℕ) (j : Scale g) (i : Axis g) : Ruler n k i := ⟨j i⟩

def breadth (n : ℕ) (i : Axis g) : ℝ :=
  if i = 0 then 1 - binWidth n else 1

namespace Ruler

variable (r : Ruler n k i)

def w : ℝ := widthOne n i r.u

def V : ℝ := vOne n i r.u

structure Ready (r : Ruler n k i) : Prop extends Env g n k where
  scale : (r.u : ℝ) ≤ Real.log n

/-! ### Axis-zero columns and bins
X geometry; only used on axis zero.
-/

def wide : Seg := ⟨-r.w, r.w⟩
def heart : Seg := ⟨-(r.w/(4*n)), r.w/(4*n)⟩
def point (t : ℝ) : ℝ := centerBase n 0 r.w + t * r.w
def stripe (b : Fin n) (m : Fin (grids g n)) : Seg :=
  ⟨r.point (off g n b m), r.point (off g n b m) + r.w⟩

def pin (b : Fin n) : Seg :=
  ⟨r.point (binU n b), r.point (binU n b + 1 / (n : ℝ)^2)⟩

def common (b : Fin n) : Seg :=
  ⟨r.point (binU n b), r.point (binL n b + 1)⟩

/-- On other axes than zero, syntactically independent of bin. -/
def column (b : Fin n) : Seg :=
  if i = 0 then r.common b else r.wide

/-! ### Height and central shapes -/

def tick (t : ℕ) : ℝ :=
  r.w * (((t : ℝ)+1) * η k) / breadth n i

/-- Component. -/
def outer : Shape n i := ⟨r.wide, 2 * r.w⟩

/-- Envelope for the start. -/
def apron : Shape n i := ⟨r.wide, r.tick 0⟩

/-- Core containing probes. -/
def core : Shape n i := ⟨r.heart, r.tick 0⟩

/-- Marker shape (on positive axes harmless). -/
def mark (b : Fin n) : Shape n i := ⟨r.pin b, r.tick 0⟩

def pre (b : Fin n) (t : ℕ) : Shape n i := ⟨r.column b, r.tick t⟩

def cell (b : Fin n) (a : Fin k) : Slice n i :=
  ⟨r.column b, ⟨r.tick a, r.tick (a+1)⟩⟩

lemma pre_const (hi : i ≠ 0) (b c : Fin n) (t) :
    r.pre b t = r.pre c t := by
  simp [pre, column, hi]

lemma cell_event (hi : i ≠ 0) (b : Fin n) (a : Fin k) :
    (r.cell b a).event = {c | c.u i ∈ Ioc (r.tick a) (r.tick (a+1))} := by
  simp only [cell, Slice.event, hi, false_implies, true_and, Seg.set]

lemma cell_pre (b a) : (r.cell b a).event ⊆ (r.pre b (a+1)).event :=
  fun _ p => ⟨p.1, p.2.2⟩

lemma V_eq (e : i = 0) : r.V = r.w ^ 2 := by simp [V, w, vOne, widthOne, e]
lemma V_ne (e : i ≠ 0) : r.V = r.w := by simp [V, w, widthOne, e]

lemma pin_width (b) : (r.pin b).width = r.w / (n : ℝ)^2 := by
  simp only [pin, point, Seg.width]; ring

lemma base_transverse (b) : transverse i (r.column b) * r.w = breadth n i * r.V := by
  unfold transverse breadth
  split
  · rename_i e
    rw [r.V_eq e]
    simp only [column, ite_eq_left e, Seg.width, common, point, binU]
    ring
  · rw [r.V_ne ‹_›]

namespace Ready

variable {r} (h : r.Ready)
include h

lemma V_small : r.V ≤ N n ^ (-0.999 : ℝ) := h.vOne_hi i h.scale

lemma V_large : (N n ^ 4)⁻¹ ≤ r.V := h.vOne_lo i _

lemma Vpos : 0 < r.V := vOne_pos h.pos ..

lemma wpos : 0 < r.w := by
  unfold w widthOne
  split
  · exact div_pos (scaleOne_pos h.pos _) (pow_pos (N_pos n) _)
  · exact h.Vpos

lemma wsmall : 2 * r.w ≤ 1/n := by
  by_cases e : i = 0
  · money only [r.V_eq e, h.V_small, h.wpos, h.N_lo, h.huge]
  · money only [r.V_ne e, h.V_small, h.N_lo, h.huge]

lemma w_bound : 2 * r.w ≤ bound n i := by
  unfold bound; split <;> money only [h.wsmall, h.three]

lemma breadth_spec : breadth n i ∈ Icc (1-1/(n:ℝ)) 1 := by
  unfold breadth
  split <;> money only [binWidth_le h.three, binWidth_pos h.three]

lemma breadth_pos : 0 < breadth n i := by money only [h.breadth_spec, h.three]

/-! Columns and bands. -/

lemma point_mono : Monotone r.point :=
  fun _ _ le => add_le_add le_rfl (mul_le_mul_of_nonneg_right le h.wpos.le)

lemma wide_ok : r.wide.Inside (xspan n) := by
  simp only [wide, xspan, Seg.Inside]
  money only [h.wpos, h.wsmall]

lemma stripe_wide (b m) : (r.stripe b m).Inside r.wide := by
  simp only [Seg.Inside, stripe, wide, point, centerBase]
  money only [off_mem' h.three b m, h.wpos, h.three]

lemma pin_le (b) : (r.pin b).lo ≤ (r.pin b).hi :=
  h.point_mono (le_add_of_nonneg_right (by positivity))

lemma pin_left (b) : (r.pin b).hi ≤ r.heart.lo := by
  have eq : r.heart.lo = r.point (1-3/(4*n)) := by
    simp only [heart, point, centerBase]
    ring
  rw [eq]
  exact h.point_mono (by money only [binU_le h.three b, h.huge])

lemma heart_common (b) : r.heart.Inside (r.common b) := by
  refine ⟨(h.pin_le b).trans (h.pin_left b), ?_, ?_⟩
  · exact neg_le_self (div_nonneg h.wpos.le (by positivity))
  · simp only [heart, common, point, centerBase]
    money only [binL_nonneg h.three b, h.wpos]

lemma common_stripe (b m) : (r.common b).Inside (r.stripe b m) := by
  have c := h.heart_common b
  have off := off_mem h.three b m
  refine ⟨h.point_mono off.2, c.1.trans (c.2.1.trans c.2.2), ?_⟩
  simp only [common, stripe, point]
  money only [off.1, h.wpos]

lemma common_wide (b) : (r.common b).Inside r.wide :=
  (h.common_stripe b ⟨0,grids_pos g h.pos⟩).trans (h.stripe_wide ..)

lemma pin_gap {b c : Fin n} (lt : b < c) : (r.pin b).hi ≤ (r.pin c).lo :=
  h.point_mono ((bin_gap h.three lt).trans (binL_lt h.three c).le)

lemma pin_common {b c : Fin n} (le : b ≤ c) : (r.pin c).Inside (r.common b) := by
  have mid := h.heart_common b
  refine ⟨?_, h.pin_le _, (h.pin_left c).trans (mid.2.1.trans mid.2.2)⟩
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (h.pin_le b).trans (h.pin_gap lt)

lemma pin_test {c : Fin n} {x} (mem : x ∈ (r.pin c).set) (b m) :
    x ∈ (r.stripe b m).set ↔ b ≤ c := by
  constructor
  · intro yes
    by_contra! lt
    have le : (r.pin c).hi ≤ (r.stripe b m).lo :=
      h.point_mono ((bin_gap h.three lt).trans (off_mem h.three b m).1.le)
    exact yes.1.not_ge (mem.2.trans le)
  · intro le
    exact (h.common_stripe b m).subset ((h.pin_common le).subset mem)

lemma pin_wide (b) : (r.pin b).Inside r.wide :=
  (h.pin_common le_rfl).trans (h.common_wide b)

lemma heart_wide : r.heart.Inside r.wide :=
  (h.heart_common ⟨0,h.pos⟩).trans (h.common_wide _)

lemma heart_column (b) : r.heart.Inside (r.column b) := by
  unfold column; split
  · exact h.heart_common b
  · exact h.heart_wide

lemma column_wide (b) : (r.column b).Inside r.wide := by
  unfold column; split
  · exact h.common_wide b
  · exact .refl h.wide_ok.nonneg

/-! Ticks and amounts. -/

lemma tick_mono : Monotone r.tick := by
  intro x y le
  unfold tick
  gcongr
  · exact h.breadth_pos.le
  · exact h.wpos.le
  · exact h.ηpos.le

lemma tick_nonneg (t) : 0 ≤ r.tick t := by
  have := h.breadth_pos; have := h.wpos; have := h.ηpos
  unfold tick; positivity

lemma tick_normalized {t : ℕ} (le : t ≤ k) :
    r.tick t / r.w ≤ ((t:ℝ)+1)/k + η k := by
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr h.kpos
  have := h.breadth_pos; have := h.wpos
  unfold tick η
  field_simp
  have loss : (1 - breadth n i) * ((t:ℝ) + 2) ≤ 1 := by
    money only [le, h.breadth_spec, h.big, h.small]
  linarith only [loss]

lemma tick_outer {t : ℕ} (le : t ≤ k) : r.tick t ≤ 2 * r.w := by
  money only [le, h.tick_normalized le, h.wpos, h.big]

lemma zero_lower : r.w * η k ≤ r.tick 0 := by
  unfold tick
  money only [h.wpos, h.breadth_spec, h.three]

lemma zero_score : r.tick 0 / r.w ≤ 2 * η k := by
  money only [h.tick_normalized (Nat.zero_le k)]

lemma cell_score (a : Fin k) :
    r.tick (a+1) / r.w ≤ ((a.val:ℝ)+1)/k + 2 * η k := by
  refine (h.tick_normalized a.isLt).trans_eq ?_
  unfold η; push_cast; ring

lemma pre_amount (b t) :
    (r.pre b t).amount = ((t:ℝ)+1) * (η k * r.V) := by
  simp only [Shape.amount, pre, tick, ← mul_div_assoc, ← mul_assoc, r.base_transverse]
  rw [div_eq_iff h.breadth_pos.ne']
  ring

lemma cell_amount (b a) :
    (r.cell b a).amount = η k * r.V := by
  simp only [cell, Slice.amount, Seg.width, mul_sub]
  change (r.pre b (a+1)).amount - (r.pre b a).amount = _
  rw [h.pre_amount, h.pre_amount]
  push_cast; ring

lemma wide_bound : transverse i r.wide * r.w ≤ 2 * r.V := by
  unfold transverse
  split
  · rw [r.V_eq ‹_›]
    simp only [wide, Seg.width]
    exact le_of_eq (by ring)
  · rw [r.V_ne ‹_›]; linarith only [h.wpos]

lemma outer_amount : r.outer.amount ≤ 4 * r.V := by
  simp only [Shape.amount, outer]
  linarith only [h.wide_bound]

lemma apron_amount : r.apron.amount ≤ 4 * (η k * r.V) := by
  have nn : 0 ≤ transverse i r.wide := transverse_nonneg (fun _ => h.wide_ok)
  simp only [Shape.amount, apron]
  money only [nn, h.wide_bound, h.zero_score, h.wpos]

lemma mark_amount (b) (e : i = 0) :
    η k * r.V / (n:ℝ)^2 ≤ (r.mark b).amount := by
  simp only [Shape.amount, mark, transverse, ite_eq_left e, r.pin_width, r.V_eq e]
  money only [h.zero_lower, h.wpos]

/-! Validity and containment. -/

lemma tick_bound {t : ℕ} (le : t ≤ k) : r.tick t ∈ Icc 0 (bound n i) :=
  ⟨h.tick_nonneg _, (h.tick_outer le).trans h.w_bound⟩

lemma outer_ok : r.outer.Ok :=
  ⟨fun _ => h.wide_ok, mul_nonneg (by norm_num) h.wpos.le, h.w_bound⟩

lemma apron_ok : r.apron.Ok :=
  ⟨fun _ => h.wide_ok, h.tick_bound k.zero_le⟩

lemma core_ok : r.core.Ok :=
  ⟨fun _ => h.heart_wide.trans h.wide_ok, h.tick_bound k.zero_le⟩

lemma mark_ok (b) : (r.mark b).Ok :=
  ⟨fun _ => (h.pin_wide b).trans h.wide_ok, h.tick_bound k.zero_le⟩

lemma pre_ok (b) {t} (le : t ≤ k) : (r.pre b t).Ok :=
  ⟨fun _ => (h.column_wide b).trans h.wide_ok, h.tick_bound le⟩

lemma cell_ok (b a) : (r.cell b a).Ok :=
  ⟨fun _ => (h.column_wide b).trans h.wide_ok,
    h.tick_nonneg _, h.tick_mono (Nat.le_succ _), (h.tick_bound a.isLt).2⟩

lemma apron_outer : r.apron.event ⊆ r.outer.event :=
  Shape.subset (fun _ => Subset.rfl) (h.tick_outer k.zero_le)

lemma mark_apron (b) : (r.mark b).event ⊆ r.apron.event :=
  Shape.subset (fun _ => (h.pin_wide b).subset) le_rfl

lemma pre_apron (b) : (r.pre b 0).event ⊆ r.apron.event :=
  Shape.subset (fun _ => (h.column_wide b).subset) le_rfl

lemma core_apron : r.core.event ⊆ r.apron.event :=
  Shape.subset (fun _ => h.heart_wide.subset) le_rfl

lemma core_pre (b t) : r.core.event ⊆ (r.pre b t).event :=
  Shape.subset (fun _ => (h.heart_column b).subset) (h.tick_mono t.zero_le)

lemma core_outer : r.core.event ⊆ r.outer.event :=
  h.core_apron.trans h.apron_outer

lemma pre_outer (b) {t} (le : t ≤ k) : (r.pre b t).event ⊆ r.outer.event :=
  Shape.subset (fun _ => (h.column_wide b).subset) (h.tick_outer le)

lemma pre_mono (b) {s t} (le : s ≤ t) : (r.pre b s).event ⊆ (r.pre b t).event :=
  Shape.subset (fun _ => Subset.rfl) (h.tick_mono le)

lemma mark_not_core (e : i = 0) (b) {c} (hy : c ∈ (r.mark b).event) :
    c ∉ r.core.event :=
  fun hc => (hc.1 e).1.not_ge ((hy.1 e).2.trans (h.pin_left b))

lemma mark_not_before (e : i = 0) {b d} {c} (hy : c ∈ (r.mark b).event) (lt : d < b) :
    c ∉ (r.mark d).event :=
  fun hc => (hy.1 e).1.not_ge ((hc.1 e).2.trans (h.pin_gap lt))

/-! Earlier scales give good probe shapes. -/

lemma earlier {s : Ruler n k i} (lt : s.u < r.u) : s.Ready :=
  ⟨h.toEnv, (Nat.cast_le.mpr lt.le).trans h.scale⟩

lemma wide_ratio {s : Ruler n k i} (lt : s.u < r.u) :
    s.w * n^4 ≤ r.w := by
  have grow : scaleOne n s.u * n^4 ≤ scaleOne n r.u := by
    unfold scaleOne
    money only [lt, h.three]
  unfold w widthOne vOne
  split <;> money only [grow, N_pos n]

lemma fits {s : Ruler n k i} (lt : s.u < r.u) :
    s.outer.event ⊆ r.core.event := by
  apply Shape.subset
  · intro _
    simp only [outer, core, heart, wide, Seg.set]
    apply Ioc_subset_Ioc <;> money only [h.wide_ratio lt, h.wpos, h.three]
  · simp only [outer, core]
    money only [h.wide_ratio lt, h.zero_lower, h.wpos, h.big, h.small]

lemma outer_small : r.outer.amount ≤ η k := by
  money only [h.outer_amount, h.V_small, h.bank, h.N_lo]

lemma pre_lo (b t) : 1 / N n ^ 6 ≤ (r.pre b t).amount := by
  rw [h.pre_amount]; money only [h.V_large, h.bank, h.N_lo]

lemma pre_hi (b) {t} (le : t ≤ k) : (r.pre b t).amount ≤ η k ^ 2 := by
  rw [h.pre_amount]; money only [le, h.V_small, h.bank, h.N_lo]

end Ready

/-- Good probe shape at the current axis. -/
structure Suitable (s : Shape n i) : Prop where
  ok : s.Ok
  core : s.event ⊆ r.core.event
  lo : 1 / N n ^ 6 ≤ s.amount
  hi : s.amount ≤ η k ^ 2

lemma Ready.suitable {r s : Ruler n k i} (h : r.Ready) (lt : s.u < r.u)
    (b) {t} (le : t ≤ k) :
    r.Suitable (s.pre b t) :=
  ⟨(h.earlier lt).pre_ok b le, ((h.earlier lt).pre_outer b le).trans (h.fits lt),
    (h.earlier lt).pre_lo b t, (h.earlier lt).pre_hi b le⟩

end Ruler

lemma ruler_w (n k) (j : Scale g) (i) : (ruler n k j i).w = width n j i := rfl
lemma ruler_V (n k) (j : Scale g) (i) : (ruler n k j i).V = v n j i := rfl

namespace EnvJ

variable {j : Scale g} (h : EnvJ n k j)
include h

lemma ready (i) : (ruler n k j i).Ready := ⟨h.toEnv, h.scale i⟩

lemma width_pos (i) : 0 < width n j i := (h.ready i).wpos

lemma cell_box (i b a) :
    Box {i} ((ruler n k j i).cell b a).event (η k * v n j i) := by
  simpa only [(h.ready i).cell_amount, ruler_V] using Box.slice ((h.ready i).cell_ok b a)

lemma band_ok (b : Fin n) (m : Fin (grids g n)) :
    (band n j b m).Inside (xspan n) :=
  ((h.ready 0).stripe_wide b m).trans (h.ready 0).wide_ok

lemma pre_band {b t c} (mem : c ∈ ((ruler n k j 0).pre b t).event)
    (m : Fin (grids g n)) : c.x ∈ (band n j b m).set :=
  ((h.ready 0).common_stripe b m).subset (by
    simpa [Ruler.pre, Ruler.column] using mem.1 rfl)

lemma mark_band {d c} (mem : c ∈ ((ruler n k j 0).mark d).event)
    (b : Fin n) (m : Fin (grids g n)) :
    c.x ∈ (band n j b m).set ↔ b ≤ d :=
  (h.ready 0).pin_test (mem.1 rfl) b m

lemma cover (i : Axis g) (b : Fin n) (m : Fin (grids g n)) {s} (pos : 0 < s) :
    simplex j b m s ⊆ (ruler n k j i).outer.event := by
  rintro c ⟨col, height⟩
  constructor
  · rintro rfl
    exact ((h.ready 0).stripe_wide b m).subset col
  · change _ ≤ 2 * width n j i
    have le := Finset.single_le_sum (fun i _ =>
      div_nonneg (c.u_pos i).le (h.width_pos i).le) (Finset.mem_univ i)
    apply (div_le_iff₀ (h.width_pos i)).mp
    linarith only [le, height, pos]

end EnvJ
end OAI.NumberTheory.BSD.RADCOM.Find.Search
