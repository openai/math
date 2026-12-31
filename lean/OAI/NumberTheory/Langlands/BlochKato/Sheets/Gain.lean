module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.RollTrail

/-!
# Deep-span gain coefficient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F} {M : F.Model} {p : Nat.Primes}

variable {s c : ℝ} {Y : ℝ → F} {g : Gap F}

theorem Housed.le (h : Housed M p s c Y) (t) : Y t ≤ M.val :=
  (h t).2.trans (F.triangle_le ..)

theorem Housed.mono (h : Housed M p s c Y) {d} (hd : c ≤ d) :
    Housed M p s d Y := fun t =>
  ⟨(F.triangle_anti p s (add_le_add le_rfl hd) _).trans (h t).1,
    (h t).2.trans (F.triangle_anti p s (sub_le_sub le_rfl hd) _)⟩

theorem Housed.trail (h : Housed M p s c Y) (f : Film g p M.val 1)
    (hs : 0 < s) (r : F.Rolls p s Y) :
    ∃ d, Trail s (fun t => g M.val (Y t)) 1 d := by
  have lo := ((f.intrinsic hs).shift (-(c+c))).cast (add_zero _).symm rfl
  obtain ⟨u,_,_,t⟩ := f.rolls hs (r.roll c)
    (fun t => by simpa only [sub_add_cancel, roll] using (h (t-c)).1)
    lo Trail.zero (.of_forall fun t => by
      rw [add_zero, show t + -(c+c) = t-c-c by abel]
      exact g.anti_right (h _).2)
  exact ⟨_, (t.shift c).transfer (.of_forall fun _ => by simp [roll])⟩

namespace Permit

/-- Enlarge Y to read k at a. -/
def plus (p : Nat.Primes) (s : ℝ) (Y : ℝ → F) (a : ℝ) (k : F) :=
  fun t => Y t ⊔ F.triangle p s (t-a) k

theorem rolls_plus (r : F.Rolls p s Y) (a k) :
    F.Rolls p s (plus p s Y a k) :=
  r.sup ((F.rolls_triangle p s k).roll a)

variable {k : F}

theorem housed_plus (h : Housed M p s c Y) (hk : k ≤ M.val) (a) :
    Housed M p s (max c a) (plus p s Y a k) := fun t =>
  let u := h.mono (le_max_left _ a) t
  ⟨u.1.trans le_sup_left,
    sup_le u.2 ((F.triangle_mono p s _ hk).trans
      (F.triangle_anti p s (sub_le_sub le_rfl (le_max_right ..)) _))⟩

/-- Full translation read gap has a linear asymptotic. -/
theorem gain (h : Housed M p s c Y) (f : Film g p M.val 1)
    (hs : 0 < s) (r : F.Rolls p s Y) (hk : k ≤ M.val) (a) :
    ∃ d, Trail s (fun t => g (F.triangle p s t k) (Y (t+a))) 0 d := by
  have hb := housed_plus h hk a
  obtain ⟨d,u⟩ := h.trail f hs r
  obtain ⟨e,v⟩ := hb.trail f hs (rolls_plus r _ _)
  refine ⟨_, ((u.shift a).drop (v.shift a) (.of_forall fun t => ?_)).cast (sub_self _) rfl⟩
  rw [← g.add (hb.le _) (show Y (t+a) ≤ plus p s Y a k (t+a) from le_sup_left), plus,
    add_sub_cancel_right, sup_comm, Gap.sup, add_comm]

theorem span_le (hs : 0 < s) {t} (l : Band s t) :
    span p l k ≤ F.triangle p s t k := by
  refine Finset.sup_le fun y _ => F.monoCut_le_triangle p s ?_ y.property.1
      (le_of_eq (sub_add_cancel ..).symm) k
  exact sub_nonneg.mpr ((le_div_iff₀' hs).mp y.property.2)

private lemma grid (hs : 0 < s) {δ t} (hd : 0 < δ) (ht : 0 ≤ t) :
    ∃ l : Band s t, ∀ {a b}, 0 ≤ a → 0 ≤ b → t+δ ≤ a+s*b →
      ∃ y ∈ l, t-s*y.val ≤ a ∧ y.val ≤ b := by
  classical
  let top : Set.Icc 0 (t/s) := ⟨_, div_nonneg ht hs.le, le_rfl⟩
  have nn (n : ℕ) : 0 ≤ ((n:ℝ)*δ)/s := by positivity
  let val (n : ℕ) : Set.Icc 0 (t/s) :=
    ⟨min ((n:ℝ)*δ/s) (t/s), le_min (nn n) top.property.1, min_le_right ..⟩
  let l := insert top ((Finset.range (⌊t/δ⌋₊ + 1)).image val)
  refine ⟨l, fun {a b} ha hb hab => ?_⟩
  rcases le_total (t/s) b with hi|lo
  · refine ⟨top, Finset.mem_insert_self .., ?_, hi⟩
    change t - s * (t/s) ≤ a
    rwa [mul_div_cancel₀ _ hs.ne', sub_self]
  let n := ⌊s*b/δ⌋₊
  have hn : n ≤ ⌊t/δ⌋₊ := Nat.floor_mono
    (div_le_div_of_nonneg_right ((le_div_iff₀' hs).mp lo) hd.le)
  have v : (n:ℝ)*δ/s ≤ b := (div_le_iff₀' hs).mpr
    ((le_div_iff₀ hd).mp (Nat.floor_le (by positivity)))
  have w : s*b < ((n:ℝ)+1)*δ :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨val n, Finset.mem_insert_of_mem (Finset.mem_image_of_mem val
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))), ?_, (min_le_left ..).trans v⟩
  change t - s * min _ _ ≤ a
  rw [min_eq_left (v.trans lo), mul_div_cancel₀ _ hs.ne']
  linarith only [hab,w]

/-- One finite list testing the full translate triangle up to δ slack. -/
theorem net (F : Fam B.D) (p : Nat.Primes) (hs : 0 < s) {δ} (hd : 0 < δ)
    (t : ℝ) :
    ∃ l : Band s t, 0 ≤ t → ∀ k : F, F.triangle p s (t+δ) k ≤ span p l k := by
  by_cases ht : 0 ≤ t
  swap
  · exact ⟨∅, fun h => (ht h).elim⟩
  obtain ⟨l,u⟩ := grid hs hd ht
  refine ⟨l, fun _ k => (F.triangle_le_iff ..).mpr fun {a} ha {b} hb hab => ?_⟩
  obtain ⟨y,hy,h1,h2⟩ := u ha hb hab
  rw [span]
  exact Finset.le_sup_of_le hy (F.monoCut_anti p h1 h2 k)

theorem grid_limit {d δ a} (hd : 0 < δ) (h : Housed M p s c Y)
    (f : Film g p M.val 1) (hs : 0 < s) (r : F.Rolls p s Y)
    (gains : Trail s (fun t => g (F.triangle p s t k) (Y (t+a))) 0 d)
    (l : ∀ t, Band s t) (test : ∀ t, 0 ≤ t → F.triangle p s (t+δ) k ≤ span p (l t) k)
    {T : ℕ → ℝ} (lim : Tendsto T atTop atTop)
    (deep : Tendsto (fun i => ENNReal.ofReal (s/T i) * g (span p (l (T i)) k) (Y (T i+a)))
      atTop (𝓝 0)) : d ≤ δ := by
  obtain ⟨u,v⟩ := h.trail f hs r
  have slab : Trail s (fun t => g (Y (t+a)) (Y (t+δ+a))) 0 δ := by
    refine (((v.shift a).shift δ).drop (v.shift a) (.of_forall fun t => ?_)).cast (sub_self _)
      (by ring)
    rw [add_comm (g _ _) (g M.val _), g.add (h.le _) (r.anti (by linarith))]
  have left := (((gains.shift δ).cast rfl (show d+0*δ=d by ring)).enn_limit hs).comp lim
  have right := deep.add ((slab.enn_limit hs).comp lim)
  rw [zero_add] at right
  refine (ENNReal.ofReal_le_ofReal_iff hd.le).mp (le_of_tendsto_of_tendsto left right ?_)
  filter_upwards [lim.eventually (eventually_ge_atTop 0)] with i hi
  simp only [Function.comp_apply, ← mul_add]
  gcongr
  exact (g.mono_left (test _ hi)).trans (g.triangle _ _ _)

end Permit

end OAI.NumberTheory.Langlands.BlochKato.Sheets
