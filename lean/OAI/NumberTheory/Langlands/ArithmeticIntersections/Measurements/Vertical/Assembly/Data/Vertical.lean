module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Cost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Fence

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Vertical projections on names
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw
variable {b c : ℝ}

/-! ## Vertical tail bounds

We use eventual bounds, not requiring the signal live at *all* times
to the right (resp. left). This helps compare projections across times.
-/

section

def Low (d : Data p N L) (w : d.W) (x : d.Z) (c : ℝ) : Prop :=
  ∃ t b, d.Right w t x b c

lemma Right.low (hx : d.Right w t x b c) : d.Low w x c := ⟨_, _, hx⟩

lemma Low.ray (hx : d.Low w x c) (a) : d.Ray w a x (vert 1 (-c)) :=
  let ⟨_, _, h⟩ := hx; h.ray a

lemma Right.later (hx : d.Right w t x b c) {s : ℝ} (hs : t ≤ s) :
    ∃ b', d.Right w s x b' c := by
  refine ⟨b-(s-t)*c, fun r hr => ?_⟩
  rw [show b-(s-t)*c-(r-s)*c = b-(r-t)*c by ring]
  exact hx r (hs.trans hr)

variable [Law d]

lemma Right.rename (hx : d.Right w t x b c) (ρ) :
    d.Right (d.renameW ρ w) t (d.renameZ ρ x) b c :=
  fun _ h => (hx _ h).rename _

lemma Low.rename (hx : d.Low w x c) (ρ) : d.Low (d.renameW ρ w) (d.renameZ ρ x) c :=
  let ⟨_, _, h⟩ := hx; (h.rename ρ).low

lemma Low.extend (hx : d.Low w x c) (k : w ≤ u) : d.Low u x c :=
  let ⟨_, _, h⟩ := hx; (h.extend k).low

lemma low_zero : d.Low w 0 c := ⟨0, 0, fun _ _ => val_zero⟩

lemma Low.neg (hx : d.Low w x c) : d.Low w (-x) c :=
  let ⟨_, _, h⟩ := hx; h.neg.low

lemma Low.add (hx : d.Low w x c) (hy : d.Low w y c) : d.Low w (x+y) c := by
  obtain ⟨s, _, hx⟩ := hx
  obtain ⟨t, _, hy⟩ := hy
  obtain ⟨b, hx⟩ := hx.later (le_max_left s t)
  obtain ⟨b', hy⟩ := hy.later (le_max_right s t)
  exact ((hx.mono (min_le_left b b') le_rfl).add
    (hy.mono (min_le_right ..) le_rfl)).low

lemma Low.sub (hx : d.Low w x c) (hy : d.Low w y c) : d.Low w (x-y) c := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

end

section

def High (d : Data p N L) (w : d.W) (x : d.Z) (c : ℝ) : Prop :=
  ∃ t b, d.Left w t x b c

lemma Left.high (hx : d.Left w t x b c) : d.High w x c := ⟨_, _, hx⟩

lemma High.ray (hx : d.High w x c) (a) : d.Ray w a x (vert (-1) c) :=
  let ⟨_, _, h⟩ := hx; h.ray a

lemma Left.earlier (hx : d.Left w t x b c) {s : ℝ} (hs : s ≤ t) :
    ∃ b', d.Left w s x b' c := by
  refine ⟨b-(s-t)*c, fun r hr => ?_⟩
  rw [show b-(s-t)*c-(r-s)*c = b-(r-t)*c by ring]
  exact hx r (hr.trans hs)

variable [Law d]

lemma Left.rename (hx : d.Left w t x b c) (ρ) :
    d.Left (d.renameW ρ w) t (d.renameZ ρ x) b c :=
  fun _ h => (hx _ h).rename _

lemma High.rename (hx : d.High w x c) (ρ) : d.High (d.renameW ρ w) (d.renameZ ρ x) c :=
  let ⟨_, _, h⟩ := hx; (h.rename ρ).high

lemma High.extend (hx : d.High w x c) (k : w ≤ u) : d.High u x c :=
  let ⟨_, _, h⟩ := hx; (h.extend k).high

lemma high_zero : d.High w 0 c := ⟨0, 0, fun _ _ => val_zero⟩

lemma High.neg (hx : d.High w x c) : d.High w (-x) c :=
  let ⟨_, _, h⟩ := hx; h.neg.high

lemma High.add (hx : d.High w x c) (hy : d.High w y c) : d.High w (x+y) c := by
  obtain ⟨s, _, hx⟩ := hx
  obtain ⟨t, _, hy⟩ := hy
  obtain ⟨b, hx⟩ := hx.earlier (min_le_left s t)
  obtain ⟨b', hy⟩ := hy.earlier (min_le_right s t)
  exact ((hx.mono (min_le_left b b') le_rfl).add
    (hy.mono (min_le_right ..) le_rfl)).high

lemma High.sub (hx : d.High w x c) (hy : d.High w y c) : d.High w (x-y) c := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

end

lemma vert_fst_ne (c) : (vert 1 (-c)).1 ≠ 0 := by simp [vert]
lemma vert_fst_neg_ne (c) : (vert (-1) c).1 ≠ 0 := by simp [vert]

variable [Law d] [Nontrivial N]

lemma Low.null (hx : d.Low w x c) (hx' : d.High w x c) (hc : c ≠ 0)
    (live : d.Live w t x) : d.Null w t x := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  apply live.null_of_opposite (hx.ray a) _ (vert_fst_ne _) (neg_ne_zero.mpr hc)
  rw [vert_neg, neg_neg]; exact hx'.ray a

/-- Any literal vertical splitting preserves grade. -/
lemma Low.val (hx : d.Low w x c) (hy : d.High w y c) (hc : c ≠ 0)
    (live : d.Live w t x) (h : d.Val w t (x+y) b) : d.Val w t x b := by
  obtain ⟨_, k, z, hz, hz'⟩ := CoreLaw.vertical h hc
  apply live.val_of_free k
  apply hz.val.of_null_sub
  apply (hz.low.sub (hx.extend k.le)).null _ hc (hz.val.1.sub (live.extend k.le))
  rw [show z-x = y-(x+y-z) by abel]
  exact (hy.extend k.le).sub hz'.high

omit [Nontrivial N] in
lemma Proto.generic_rep {R} (pR : Proto w t R) :
    ∀ᶠ u in generic w, ∃ x, R u x := by
  obtain ⟨_, k, _, h⟩ := pR.realize
  exact replay_generic k fun _ f _ le => ⟨_, pR.extend (pR.rename h f) le⟩

namespace Name

variable {X Y : d.Name w t}

/-- Literal vertical split of a representative (criterion for low part). -/
def LowRep (X : d.Name w t) (c : ℝ) (u : d.W) (x : d.Z) : Prop :=
  d.Live u t x ∧ d.Low u x c ∧ ∃ y, d.High u y c ∧ X.Rep u (x+y)

omit [Law d] [Nontrivial N] in
lemma LowRep.le (hx : X.LowRep c u x) : w ≤ u :=
  let ⟨_, _, h⟩ := hx.2.2; h.le

omit [Nontrivial N] in
lemma LowRep.add (hx : X.LowRep c u x) (hy : Y.LowRep c u y) :
    (X+Y).LowRep c u (x+y) := by
  obtain ⟨lx, hx, _, hx', rx⟩ := hx
  obtain ⟨ly, hy, _, hy', ry⟩ := hy
  exact ⟨lx.add ly, hx.add hy, _, hx'.add hy',
    by rw [add_add_add_comm]; exact rx.add ry⟩

omit [Law d] [Nontrivial N] in
lemma Rep.lowRep {z} (hx : X.Rep u z) (hr : d.Right u t x b c)
    (hl : d.Left u t (z-x) b c) : X.LowRep c u x :=
  ⟨hr.val.1, hr.low, _, hl.high, by simpa⟩

lemma lowProto (X : d.Name w t) (hc : c ≠ 0) : Proto w t (X.LowRep c) where
  valid h := ⟨h.le, h.1⟩
  extend := by
    rintro _ _ _ ⟨l, hx, _, hy, h⟩ k
    exact ⟨l.extend k, hx.extend k, _, hy.extend k, h.extend k⟩
  rename := by
    rintro _ _ _ ⟨l, hx, _, hy, h⟩ f
    exact ⟨l.rename _, hx.rename _, _, hy.rename _, by rw [← map_add]; exact h.rename f⟩
  realize := by
    obtain ⟨_, k, _, h⟩ := X.realize
    obtain ⟨_, g⟩ := h.live.has
    obtain ⟨_, k', _, hr, hl⟩ := CoreLaw.vertical g hc
    exact ⟨_, k.trans_free k', _, (h.extend k'.le).lowRep hr hl⟩
  unique := by
    rintro _ _ _ ⟨lx, hx, _, hx', rx⟩ ⟨ly, hy, _, hy', ry⟩ b
    apply (hx.sub hy).val (hx'.sub hy') hc (lx.sub ly)
    rw [← add_sub_add_comm]
    exact rx.unique ry b

/-- Low projection at a vertical cut. -/
def low (hc : c ≠ 0) : d.Name w t →+ d.Name w t where
  toFun X := (X.lowProto hc).name
  map_add' X Y := by
    obtain ⟨_, k, ⟨_, hx⟩, _, hy⟩ :=
      free_get ((X.lowProto hc).generic_rep.and (Y.lowProto hc).generic_rep)
    exact eq_of_rep k (((X+Y).lowProto hc).rep (hx.add hy))
      (((X.lowProto hc).rep hx).add ((Y.lowProto hc).rep hy))
  map_zero' := by
    have h : (0 : d.Name w t).LowRep c w 0 :=
      ⟨live_zero, low_zero, _, high_zero, by rw [add_zero]; exact rep_zero le_rfl⟩
    exact eq_of_rep cost_refl ((lowProto _ hc).rep h) (rep_zero le_rfl)

lemma LowRep.rep (hx : X.LowRep c u x) (hc : c ≠ 0) : (low hc X).Rep u x :=
  (X.lowProto hc).rep hx

/-- A literal strong split at *any* anchor time computes the vertical
projection, provided the original signal represents at the target time. -/
lemma Rep.low_split (hx : X.Rep u x) {s} (hr : d.Right u s y b c)
    (hl : d.Left u s (x-y) b c) (hc : c ≠ 0) :
    (low hc X).Rep u y := by
  have live : d.Live u t y := by
    rcases le_total s t with h | h
    · exact (hr _ h).1
    · simpa using hx.live.sub (hl _ h).1
  exact LowRep.rep ⟨live, hr.low, _, hl.high, by simpa⟩ hc

lemma Rep.low_eq (hx : X.Rep u x) (k : d.Free w u) (l : d.Low u x c) (hc : c ≠ 0) :
    low hc X = X := by
  have h : X.LowRep c u x := ⟨hx.live, l, _, high_zero, by simpa⟩
  exact eq_of_rep k (h.rep hc) hx

lemma Rep.low_eq_zero (hx : X.Rep u x) (k : d.Free w u) (l : d.High u x c) (hc : c ≠ 0) :
    low hc X = 0 := by
  have h : X.LowRep c u 0 := ⟨live_zero, low_zero, _, l, by simpa⟩
  exact eq_of_rep k (h.rep hc) (rep_zero k.le)

lemma map_low (hc : c ≠ 0) (h : w ≤ u) (X : d.Name w t) :
    map h (low hc X) = low hc (map h X) := by
  obtain ⟨_, k, _, hx⟩ := ((map h X).lowProto hc).realize
  apply eq_of_rep k _ (hx.rep hc)
  obtain ⟨l, hx, _, hy, hxy⟩ := hx
  exact ⟨k.le, LowRep.rep ⟨l, hx, _, hy, hxy.2⟩ hc⟩

lemma low_grade (hc : c ≠ 0) (g : Grade X b) : Grade (low hc X) b := by
  obtain ⟨_, k, _, hx⟩ := (X.lowProto hc).realize
  apply (hx.rep hc).grade k
  obtain ⟨l, hx, _, hy, h⟩ := hx
  exact hx.val hy hc l (h.of_grade g)

lemma Limits.low_map {f} (hx : Limits f X) (hc : c ≠ 0) :
    Limits (fun i => low hc (f i)) (low hc X) := by
  apply hx.transfer
  intro i u k b g
  rw [map_low, map_low, ← map_sub]
  exact low_grade hc g

/-! ## Truncation to a symmetric vertical band -/

open Model

lemma radius_neg_ne (n) : -radius n ≠ 0 := neg_ne_zero.mpr (radius_pos n).ne'

def trunc (n : ℕ) : d.Name w t →+ d.Name w t :=
  low (radius_pos n).ne' - low (radius_neg_ne n)

lemma trunc_eq (n) (X : d.Name w t) :
    trunc n X = low (radius_pos n).ne' X - low (radius_neg_ne n) X := rfl

lemma map_trunc (n) (h : w ≤ u) (X : d.Name w t) :
    map h (trunc n X) = trunc n (map h X) := by
  rw [trunc_eq, map_sub, map_low, map_low, trunc_eq]

lemma trunc_grade (n) (g : Grade X b) : Grade (trunc n X) b :=
  (low_grade _ g).sub (low_grade _ g)

lemma Limits.trunc_map {f} (hx : Limits f X) (n) :
    Limits (fun i => trunc n (f i)) (trunc n X) :=
  (hx.low_map _).sub (hx.low_map _)

/-- A simultaneous representative of the band truncation at every time,
after a free extension. -/
lemma realize_trunc (hx : d.Live u t x) (n : ℕ) :
    ∃ v, d.Free u v ∧ ∃ y, d.Compact v y ∧
      ∀ {w s} {X : d.Name w s}, X.Rep v x → (trunc n X).Rep v y := by
  obtain ⟨_, g⟩ := hx.has
  obtain ⟨_, k, y, ry, ly⟩ := CoreLaw.vertical g (radius_pos n).ne'
  obtain ⟨_, k', z, rz, lz⟩ := CoreLaw.vertical (g.extend k.le) (radius_neg_ne n)
  have ry := ry.extend k'.le
  have ly := ly.extend k'.le
  have h : -radius n ≤ radius n := by linarith [radius_pos n]
  refine ⟨_, k.trans_free k', y-z, ?_, fun hx => ?_⟩
  · refine ⟨_, _, -radius n, _, ?_, ry.sub (rz.mono le_rfl h)⟩
    rw [show y-z = (x-z) - (x-y) by abel]
    exact lz.sub (ly.mono le_rfl h)
  · rw [trunc_eq]
    exact (hx.low_split ry ly _).sub (hx.low_split rz lz _)

lemma tendsto_radius : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun n => show (n:ℝ) ≤ radius n from le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
