module

import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.HeckeWeil.AR.ConvexCost
public import OAI.NumberTheory.HeckeWeil.AR.WBT

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter
open scoped unitInterval Topology

lemma halfTime_induction (p : I → Prop) (closed : IsClosed {t | p t})
    (zero : p 0) (one : p 1)
    (half : ∀ a b, p a → p b → p (Set.Icc.convexComb a b halfTime))
    (t : I) : p t := by
  obtain ⟨a, ⟨pa, ha⟩, left⟩ :=
    (closed.inter (isClosed_Iic (a := t))).isCompact.exists_isGreatest
      ⟨0, zero, t.property.1⟩
  obtain ⟨b, ⟨pb, hb⟩, right⟩ :=
    (closed.inter (isClosed_Ici (a := t))).isCompact.exists_isLeast
      ⟨1, one, t.property.2⟩
  change a ≤ t at ha
  change t ≤ b at hb
  rcases ha.eq_or_lt with rfl | ha
  · exact pa
  have e : (a : ℝ) < b := ha.trans_le hb
  let m := Set.Icc.convexComb a b halfTime
  have em : (m : ℝ) = (1 - 1 / 2) * a + 1 / 2 * b := rfl
  rcases le_total m t with h | h
  · have : (m : ℝ) ≤ a := left (a := m) ⟨half a b pa pb, h⟩
    linarith
  · have : (b : ℝ) ≤ m := right (a := m) ⟨half a b pa pb, h⟩
    linarith

lemma GeoConvex.of_half {X : Type*} [Cat X] {f : X → WithTop ℝ}
    (lsc : LowerSemicontinuous f)
    (half : ∀ x y, let m := halfChord x y; f m + f m ≤ f x + f y) :
    GeoConvex f := by
  apply of_bound
  intro x y a b hx hy
  apply halfTime_induction
  · exact lsc.isClosed_epigraph.preimage
      (show Continuous (fun t : I => (chord x y t,
        (((1 - (t : ℝ)) * a + t * b : ℝ) : WithTop ℝ))) from
        Continuous.prodMk (by fun_prop) (WithTop.continuous_coe.comp (by fun_prop)))
  · simpa using hx
  · simpa using hy
  · intro s t hs ht
    rw [chord_convexComb]
    apply (WT.mul_le_iff (show 0 < (1 + 1 : ℝ) by norm_num)).mp
    rw [WT.add_mul zero_le_one zero_le_one, WithTop.coe_one, one_mul]
    refine ((half ..).trans (add_le_add hs ht)).trans ?_
    rw [← WithTop.coe_add, ← WithTop.coe_mul, WithTop.coe_le_coe,
      show (Set.Icc.convexComb s t halfTime : ℝ) = (1 - 1 / 2) * s + 1 / 2 * t from rfl]
    exact le_of_eq (by ring)

namespace Fold
section
variable {X : Type*} [ShiftLat X]

/-- One fold: shift by opposite amounts, sort. -/
def step (r : ℝ) (p : X × X) :=
  let u := shift p.1 r
  let v := shift p.2 (-r)
  (u ⊓ v, u ⊔ v)

/-- A finite schedule of folds, last fold first. -/
def run : List ℝ → X × X → X × X
  | [], p => p
  | r :: l, p => step r (run l p)

private def Width (p : X × X) (R : ℝ) : Prop :=
  p.1 ≤ p.2 ∧ p.2 ≤ shift p.1 R

private lemma halve {p : X × X} {R : ℝ} (hR : 0 ≤ R) (h : Width p R) :
    Width (step (R / 4) p) (R / 2) := by
  dsimp only [Width, step]
  refine ⟨inf_le_left.trans le_sup_left, ?_⟩
  rw [shift_inf]
  refine sup_le (le_inf (le_shift _ (by positivity)) ?_) (le_inf ?_ (le_shift _ (by positivity)))
  · rw [shift_shift]; exact shift_le_shift h.1 (by linarith)
  · refine (shift_le_shift h.2 le_rfl).trans ?_
    rw [shift_shift, shift_shift]
    exact shift_le_shift le_rfl (by linarith)

/-- On any metric space compatible in a weak sense (`bound`), we can bring the
pair together by folding. Also used for establishing curvature in `AreaCat`. -/
lemma thin [MetricSpace X] {x y : X} (hx : Capped x) (hy : Capped y)
    (bound : ∀ a b : X, ∀ r : ℝ, 0 ≤ r → a ≤ b → b ≤ shift a r →
      dist a b ≤ √(rate X) * r) :
    ∃ l : ℕ → List ℝ, Tendsto
      (fun n => dist (run (l n) (x, y)).1 (run (l n) (x, y)).2) atTop (𝓝 0) := by
  obtain ⟨a, ha, hx, hy⟩ := hx.common hy
  let R := a - (-a)
  have hR : 0 ≤ R := sub_nonneg.mpr (by linarith)
  have recu (n : ℕ) : ∃ l, Width (run l (x, y)) (R / 2 ^ n) := by
    induction n with
    | zero =>
      refine ⟨[0], ?_⟩
      simp only [run, step, shift_zero, neg_zero, pow_zero, div_one, Width]
      exact ⟨inf_le_sup, (hx.sup hy).le_shift (hx.inf hy)⟩
    | succ n ih =>
      obtain ⟨l, h⟩ := ih
      rw [pow_succ, ← div_div]
      exact ⟨_ :: l, halve (by positivity) h⟩
  choose l h using recu
  have t : Tendsto (fun n : ℕ => R / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have g := t.const_mul (√(rate X))
  rw [mul_zero] at g
  exact ⟨l, squeeze_zero (fun _ => dist_nonneg)
    (fun n => bound _ _ _ (by positivity) (h n).1 (h n).2) g⟩

end

variable {X : Type*} [WBT X]

lemma stable (l) (p q : X × X) :
    dist (run l p).1 (run l q).1 ^ 2 + dist (run l p).2 (run l q).2 ^ 2 ≤
    dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact (dist_sq_sort ..).trans (by simpa using ih)

lemma mid (l) (p : X × X) :
    halfChord (run l p).1 (run l p).2 = halfChord p.1 p.2 := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    dsimp only [run, step]
    rw [halfChord_sort, halfChord_eq, chord_shift, coe_halfTime,
      show (1 - 1 / 2) * r + 1 / 2 * (-r) = 0 by ring, shift_zero]
    exact ih

/-- Balanced pair of midpoints is accessible to arbitrary accuracy. -/
lemma limit {x y : X} (hx : Tight x) (hy : Tight y) :
    (halfChord x y, halfChord x y) ∈ closure (Set.range (fun l => run l (x, y))) := by
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨u, hu, dx⟩ := Metric.mem_closure_iff.mp hx (ε / 4) (by positivity)
  obtain ⟨v, hv, dy⟩ := Metric.mem_closure_iff.mp hy (ε / 4) (by positivity)
  obtain ⟨l₀, tl⟩ := thin hu hv (fun a b r hr h k =>
    (dist_mono_left h k).trans_eq (by rw [dist_comm, dist_to_shift, abs_of_nonneg hr]))
  obtain ⟨n, dl⟩ := (tl.eventually_lt_const he).exists
  let l := l₀ n
  change dist (run l (u, v)).1 (run l (u, v)).2 < ε at dl
  let p := run l (x, y)
  let q := run l (u, v)
  have e : dist p.1 q.1 + dist p.2 q.2 < ε := by
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    have h : dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 < (ε / 4) ^ 2 + (ε / 4) ^ 2 :=
      (stable ..).trans_lt (add_lt_add (by gcongr) (by gcongr))
    linarith only [h, sq_nonneg ε, sq_nonneg (dist p.1 q.1 - dist p.2 q.2)]
  have d := dist_triangle4 p.1 q.1 q.2 p.2
  rw [dist_comm q.2 p.2] at d
  refine ⟨p, ⟨l, rfl⟩, ?_⟩
  rw [show halfChord x y = halfChord p.1 p.2 from (mid l (x, y)).symm, Prod.dist_eq]
  simp only [dist_halfChord_left, dist_halfChord_right, max_self]
  linarith only [e, d, (show dist q.1 q.2 < ε from dl)]

lemma cost {f : X → WithTop ℝ} (sub : Submod f)
    (move : ∀ x y r, f (shift x r) + f (shift y (-r)) = f x + f y)
    (l) (p : X × X) :
    f (run l p).1 + f (run l p).2 ≤ f p.1 + f p.2 := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact (sub ..).trans ((move ..).trans_le ih)

end Fold

/-- On a tight lattice, submodularity implies convexity, assuming
l.s.c. and shift compatibility. -/
theorem Submod.geoConvex {X : Type*} [BT X] {f : X → WithTop ℝ}
    (sub : Submod f) (lsc : LowerSemicontinuous f)
    (move : ∀ x y r, f (shift x r) + f (shift y (-r)) = f x + f y) :
    GeoConvex f := by
  have h : LowerSemicontinuous (fun p : X × X => f p.1 + f p.2) :=
    (lsc.comp continuous_fst).add (lsc.comp continuous_snd)
  apply GeoConvex.of_half lsc
  intro x y
  refine closure_minimal ?_ (h.isClosed_preimage (f x + f y))
    (Fold.limit (bt_tight x) (bt_tight y))
  rintro _ ⟨l, rfl⟩
  exact Fold.cost sub move l (x, y)

end OAI.NumberTheory.HeckeWeil.AR
