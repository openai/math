module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth.Layer

import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Pool
import OAI.NumberTheory.Langlands.EntryDepth
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Sharpness from local tests

Reduction: `Descends.sharp`. The tests: strict lower bound;
for the upper bound, kernel contained in prefix up to any duration
strictly above that bound.

* On individual slots, we have exact loss for long durations: read
  it on wide tapes. So too for the grade: ≥ by subtraction
  (`snake`); then global loss bound forces equality at each v.
* `Time.high`: kernel length is continuous in duration, and constant
  once kernel contained in a fixed prefix. So the long-duration loss
  is already achieved exactly at the bound.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth

open OrdFrame Mixed Digit
open scoped Ac

/-! ## Kernel cost exact at sufficiently long durations -/

section

open Filter

section
variable {C : Ac} [Abel C] [Measured C] {X Y Z X' Y' Z' : C}
    {f : Mor X X'} {g : Mor Y Y'} {h : Mor Z Z'}
    {i : Mor X Y} {i' : Mor X' Y'} {q : Mor Y Z} {q' : Mor Y' Z'}

/-- Transfer kernel length to the image of a monic vertical arrow. -/
lemma transfer (m : i.Monic) (m' : i'.Monic)
    (e : i ≫ₐ g = f ≫ₐ i') :
    rk f.ker = rk (i.range ⊓ g.ker) := by
  rw [← m'.ker_seq f, ← e, Mor.ker_seq, Sb.rk_eq, Length.sb_pull,
    m.ker, Length.sb_bot, add_zero, inf_comm]
  rfl

lemma snake (m : i.Monic) (m' : i'.Monic)
    (k : q.ker = i.range) (e : i ≫ₐ g = f ≫ₐ i') (e' : q ≫ₐ h = g ≫ₐ q') :
    rk g.ker - rk f.ker ≤ rk h.ker := by
  rw [transfer m m' e, ← k, inf_comm, Sb.rk_eq, Sb.rk_eq, Sb.rk_eq,
    ← (len _).sb_push_add q g.ker, add_sub_cancel_right]
  apply Length.sb_mono
  rw [Mor.push_le_iff, ← Mor.ker_seq, e']
  rw [Mor.ker_seq, ← g.pull_bot]
  exact g.pull_mono bot_le
end

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
    {σ : Coat (T.K n)} {g g' : Pairing σ} {p : Nat.Primes} {s : ℝ}

local notation "K" => T.K n

lemma shuttle_damage {c d : Chart (T.K n)}
    (h : Move c d (Finsupp.single p s))
    (e : c.p = d.p) (w : c.w = d.w + s)
    (v : FinPlace K) (hv : v.p = p) :
    ∀ᶠ b in atTop,
      rk (((y.L.winAt v 0 b).map (y.shuttle c d (Finsupp.single p s))).ker) =
        y.L.deg (y.slot d) - y.L.deg (y.slot c) := by
  rw [charge y e w]
  let W := d.B o
  have hw : c.p.f.mass ≤ W.w := e.symm ▸ (d.bfit o).le
  have hw' : d.p.f.mass ≤ W.w := (d.bfit o).le
  have hs := Finsupp.single_nonneg.mp h.nn
  let U := o.width (W.w + s)
  have ew : U.w = W.w + s := o.width_w (add_nonneg W.nonneg hs)
  have hu : c.p.f.mass ≤ U.w := hw.trans (by rw [ew]; linarith)
  have hop : Hop U.w W.w (Finsupp.single p s) := ⟨h.nn, W.nonneg, by simp [ew]⟩
  have r : Rise U.w W.w (Finsupp.single p s) := ⟨h.nn, by simp [ew]⟩
  filter_upwards [eventually_ge_atTop 0, y.damage v hop hw] with b hb damage
  rw [transfer (y.pool_monic v hb hu) (y.pool_monic v hb hw') (y.pool_step v hb h r),
    y.pool_strip v hb hu]
  rw [hv, Finsupp.single_eq_same] at damage
  exact damage

variable {y} {l : Layer y g} {l' : Layer y g'} {f : Mor l.obj l'.obj}

lemma Descends.damage_le (d : Descends l l' p s f) (h : Step g g' s)
    (v : FinPlace K) (hv : v.p = p) :
    ∀ᶠ b in atTop,
      y.L.deg l'.obj - y.L.deg l.obj ≤ rk (((y.L.winAt v 0 b).map f).ker) := by
  have w : g.thin.w = g'.thin.w + s := by rw [g.width, g'.width, h.width]
  filter_upwards [
    shuttle_damage y (h.fat p) (g.thick_eq.trans g'.thick_eq.symm) h.width v hv,
    shuttle_damage y (h.slim p) (g.thin_eq.trans g'.thin_eq.symm) w v hv] with b ht hs
  rw [l'.deg, l.deg, sub_sub_sub_comm, ← ht, ← hs]
  refine snake ((g.snug y).win v 0 b) ((g'.snug y).win v 0 b) (l.win_ker ..) ?_ (d.win ..)
  rw [← AF.map_seq, ← AF.map_seq]
  exact y.L.winAt_map_congr v (h.square p y) _ _

lemma Descends.damage (d : Descends l l' p s f) (h : Step g g' s)
    (v : FinPlace K) (hv : v.p = p) :
    ∀ᶠ b in atTop,
      rk (((y.L.winAt v 0 b).map f).ker) = y.L.deg l'.obj - y.L.deg l.obj := by
  let x := y.L.deg l'.obj - y.L.deg l.obj
  have iso := d.iso h
  have low : ∀ᶠ b in atTop,
      ∀ i ∈ FinPlace.placesOver K p, x ≤ y.L.loss i f ⊤ ⊥ 0 b := by
    rw [eventually_all_finset]
    intro i hi
    filter_upwards [d.damage_le h i ((i.mem_placesOver _).mp hi)] with b hb
    rwa [y.L.loss_iso b iso]
  filter_upwards [low] with b hb
  have mv := (v.mem_placesOver p).mpr hv
  rw [← y.L.loss_iso b iso]
  apply le_antisymm _ (hb v mv)
  by_contra! worse
  have : x < x := calc
    x = ∑ i ∈ FinPlace.placesOver K p, i.toPlace.weight * x := by
      rw [← Finset.sum_mul, FinPlace.sum_weight_placesOver, one_mul]
    _ < y.L.tally (FinPlace.placesOver K p) b f := Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (y.L.n_pos i).le)
      ⟨v, mv, mul_lt_mul_of_pos_left worse (y.L.n_pos v)⟩
    _ ≤ x := le_sub_iff_add_le'.mpr (y.L.tally_le _ b iso)
  exact this.false

end

/-! ## Duration endpoint by cutting -/

section

open Filter _root_.Topology

namespace Time
variable {I : Type} {n : I → ℝ} (R : AR n)
variable {X Y : R.C} (f : Mor X Y) (i : I)

def k (a b : ℝ) := rk (((R.winAt i a b).map f).ker)

lemma rate (a b : ℝ) :
    k R f i a b + (len _).rk ((R.winAt i a b).map f) =
      max (b - a) 0 * R.spanLen X := by
  rw [k, Sb.rk_eq, Length.ker_add_rk]
  exact (R.win_law i X).len_all a b

lemma zero_iff (a b : ℝ) :
    (R.winAt i a b).map f = 0 ↔ k R f i a b = max (b - a) 0 * R.spanLen X := by
  rw [← (len_faithful _).rk_eq_zero, ← rate, eq_comm (a := k R f i a b),
    add_eq_left]

lemma shift (S : R.Stationary) (a b t : ℝ) :
    k R f i a b = k R f i (a + t) (b + t) := by
  have sm : (S.shift i t).Scales 1 :=
    AF.scales_one_iff.mpr ⟨S.shift_exact i t, S.len_shift i t⟩
  have ep : (((S.iso i t).app X).hom.seg a b).Epic :=
    (((S.iso i t).app X).seg a b).hom_epic
  have mono : (((S.iso i t).app Y).hom.seg a b).Monic :=
    (((S.iso i t).app Y).seg a b).hom_monic
  apply add_right_cancel (b := (len _).rk ((R.winAt i a b).map f))
  rw [rate, ← sm.rk_eq, ← Length.rk_seq_monic _ _ mono, S.natural_at,
    Length.rk_epic_seq _ ep, rate, add_sub_add_right_eq_sub]

lemma duration (S : R.Stationary) (a b : ℝ) : k R f i a b = k R f i 0 (b - a) := by
  simpa [sub_eq_add_neg] using shift R f i S a b (-a)

def rem (b c : ℝ) : ℝ :=
  rk (((R.win i X).ch 0 c b c).push (((R.winAt i 0 c).map f).ker))

lemma split {b c : ℝ} (h : 0 ≤ b) (h' : b ≤ c) :
    k R f i 0 c = k R f i 0 b + rem R f i b c := by
  have sq : (R.win i X).ch 0 b 0 c ≫ₐ (R.winAt i 0 c).map f =
      (R.winAt i 0 b).map f ≫ₐ (R.win i Y).ch 0 b 0 c :=
    ((R.win i).map f).seg_nat le_rfl h'
  rw [k, (R.win_law i X).toExact.rk_split h h', ← Mor.ker_seq, sq,
    ((R.win_law i Y).toExact.monic 0 h').ker_seq]
  rfl

lemma mono {b c : ℝ} (h : 0 ≤ b) (h' : b ≤ c) : k R f i 0 b ≤ k R f i 0 c := by
  rw [split R f i h h']
  exact le_add_of_nonneg_right ((len _).sb_nonneg _)

lemma rate_le {b c : ℝ} (h : 0 ≤ b) (h' : b ≤ c) :
    k R f i 0 c ≤ k R f i 0 b + (c - b) * R.spanLen X := by
  rw [split R f i h h']
  exact add_le_add le_rfl (((len _).sb_le _).trans_eq ((R.win_law i X).len h'))

lemma high (S : R.Stationary) {t x : ℝ} (ht : 0 ≤ t)
    (early : ∀ b c, t < b → b ≤ c →
      ((R.win i X).ch 0 c b c).push (((R.winAt i 0 c).map f).ker) = ⊥)
    (late : ∀ᶠ c in atTop, k R f i 0 c = x)
    (a b : ℝ) (hb : t ≤ b - a) :
    k R f i a b = x := by
  have strict (u : ℝ) (hu : t < u) : k R f i 0 u = x := by
    obtain ⟨c, hc, hl⟩ := ((eventually_ge_atTop u).and late).exists
    rwa [split R f i (ht.trans hu.le) hc, rem, early _ _ hu hc, Sb.rk_eq, Length.sb_bot,
      add_zero] at hl
  rw [duration R f i S]
  refine le_antisymm ?_ ?_
  · exact (mono R f i (ht.trans hb) (le_add_of_nonneg_right zero_le_one)).trans_eq
      (strict _ (hb.trans_lt (lt_add_one _)))
  · have lim : Tendsto (fun c => k R f i 0 (b - a) + (c - (b - a)) * R.spanLen X)
        (𝓝[>] (b - a)) (𝓝 (k R f i 0 (b - a))) := by
      have t' : Tendsto id (𝓝[>] (b - a)) (𝓝 (b - a)) := tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id
      simpa using (((t'.sub_const (b - a)).mul_const (R.spanLen X)).const_add (k R f i 0 (b - a)))
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [← strict c (hb.trans_lt hc)]
    exact rate_le R f i (ht.trans hb) (le_of_lt hc)

lemma low (S : R.Stationary) {t : ℝ}
    (early : ∀ b, 0 ≤ b → b < t → (R.winAt i 0 b).map f = 0)
    (a b : ℝ) (hab : a ≤ b) (hb : b - a ≤ t) :
    (R.winAt i a b).map f = 0 := by
  rw [zero_iff, duration R f i S, max_eq_left (sub_nonneg.mpr hab)]
  refine le_antisymm ?_ ?_
  · have h := rate R f i 0 (b - a)
    rw [sub_zero, max_eq_left (sub_nonneg.mpr hab)] at h
    exact (le_add_of_nonneg_right ((len _).rk_nonneg _)).trans h.le
  · obtain rfl | h := hab.eq_or_lt
    · rw [sub_self, zero_mul]
      exact (len _).sb_nonneg _
    have t' : Tendsto id (𝓝[<] (b - a)) (𝓝 (b - a)) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    apply le_of_tendsto (t'.mul_const (R.spanLen X))
    filter_upwards [self_mem_nhdsWithin, t'.eventually (le_mem_nhds (sub_pos.mpr h))]
      with c hc hc0
    change 0 ≤ c at hc0
    have hh := (zero_iff R f i _ _).mp (early c hc0 (hc.trans_le hb))
    rw [sub_zero, max_eq_left hc0] at hh
    exact hh.ge.trans (mono R f i hc0 (le_of_lt hc))
end Time

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} {y : Yoke o T n}
    {σ : Coat (T.K n)} {g g' : Pairing σ} {p : Nat.Primes} {s : ℝ}

local notation "K" => T.K n
variable {l : Layer y g} {l' : Layer y g'}

public lemma Descends.sharp {f : Mor l.obj l'.obj}
    (d : Descends l l' p s f) (h : Step g g' s)
    (low : ∀ v : FinPlace K, v.p = p → ∀ b, 0 ≤ b → b < σ.lower p s →
      (y.L.winAt v 0 b).map f = 0)
    (high : ∀ v : FinPlace K, v.p = p → ∀ b c, σ.upper p s < b → b ≤ c →
      ((y.L.win v l.obj).ch 0 c b c).push (((y.L.winAt v 0 c).map f).ker) = ⊥) :
    Sharp y σ p s f := by
  have a := σ.ordered p h.nn
  let S : y.L.Stationary := (y.M.shift n).loose .all
  exact ⟨d.iso h, a, h.loss l l',
    fun v hv => Time.low _ _ _ S (low v hv),
    fun v hv => Time.high _ _ _ S (a.1.trans a.2) (high v hv) (d.damage h v hv),
    d.away h⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth
