module

public import OAI.NumberTheory.HeckeWeil.AR.BaryBasic

/-!
# Barycenters preserve closed convex relations

A random short interpolation toward a sample brings one closer (under
expected squared distance) to the barycenter up to a second-order error.
Use for families in several spaces at once, with common sample.
Such moves stay within the relation, which must therefore contain the tuple of barycenters.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped BigOperators unitInterval

variable {ι X Y Z : Type*} [Fintype ι] [Nonempty ι] [Cat X] [Cat Y] [Cat Z]

/-- Expected progress of the random step towards a uniform sample. -/
private lemma progress (x : ι → X) (p : X) (t : I) :
    (𝔼 i, dist (bar x) (chord p (x i) t) ^ 2) ≤
      (1 - (t : ℝ)) * dist (bar x) p ^ 2 + (t : ℝ) ^ 2 * barCost x (bar x) := by
  refine (Finset.expect_le_expect (fun i _ => cn p (x i) t (bar x))).trans ?_
  rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.mul_expect]
  simp only [dist_comm _ (x _)]
  have h : 0 ≤ (1 - (t : ℝ)) * t := mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1
  have hm : barCost x (bar x) ≤ barCost x p := bar_min x (Set.mem_univ p)
  unfold barCost at *
  linarith only [mul_le_mul_of_nonneg_left hm h]

/-- A closed set admitting this progress must contain the target.
Take a point near minimal cost, and compare cost to one step. -/
private lemma hit {S : Type*} [MetricSpace S] {R : Set S} {b : S}
    (hc : IsClosed R) (hn : R.Nonempty) (cost : S → ℝ)
    (hd : ∀ p, dist b p ^ 2 ≤ cost p)
    (C : ℝ)
    (step : ∀ p ∈ R, ∀ t : I, ∃ q ∈ R,
      cost q ≤ (1 - (t : ℝ)) * cost p + (t : ℝ) ^ 2 * C) :
    b ∈ R := by
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := exists_between
    (show 0 < min 1 (ε ^ 2 / (|C| + 1)) by positivity)
  have htε := (lt_div_iff₀ (by positivity : 0 < |C| + 1)).mp (lt_min_iff.mp ht').2
  have hb : BddBelow (cost '' R) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact (sq_nonneg _).trans (hd p)
  obtain ⟨_, ⟨p, hp, rfl⟩, hap⟩ := exists_lt_of_csInf_lt (hn.image cost)
    (lt_add_of_pos_right _ (sq_pos_of_pos ht))
  obtain ⟨q, hq, h⟩ := step p hp ⟨t, ht.le, (lt_min_iff.mp ht').1.le⟩
  change cost q ≤ (1 - t) * cost p + t ^ 2 * C at h
  have hi := csInf_le hb (Set.mem_image_of_mem cost hq)
  refine ⟨p, hp, lt_of_pow_lt_pow_left₀ 2 hε.le ((hd p).trans_lt ?_)⟩
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [mul_lt_mul_of_pos_left htε ht, hap, h, hi,
    mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg t)]

lemma bar_rel₃ (R : X → Y → Z → Prop)
    (hc : IsClosed {p : X × Y × Z | R p.1 p.2.1 p.2.2})
    (hg : ∀ ⦃x y z⦄, R x y z → ∀ ⦃x' y' z'⦄, R x' y' z' →
      ∀ t, R (chord x x' t) (chord y y' t) (chord z z' t))
    {x : ι → X} {y : ι → Y} {z : ι → Z}
    (h : ∀ i, R (x i) (y i) (z i)) :
    R (bar x) (bar y) (bar z) := by
  let cost (p : X × Y × Z) :=
    dist (bar x) p.1 ^ 2 + dist (bar y) p.2.1 ^ 2 + dist (bar z) p.2.2 ^ 2
  let C := barCost x (bar x) + barCost y (bar y) + barCost z (bar z)
  refine hit (b := (bar x, bar y, bar z)) hc ?_ cost ?_ C ?_
  · inhabit ι
    exact ⟨(_, _, _), h default⟩
  · rintro ⟨p, q, r⟩
    simp only [Prod.dist_eq, cost]
    have hx := sq_nonneg (dist (bar x) p)
    have hy := sq_nonneg (dist (bar y) q)
    have hz := sq_nonneg (dist (bar z) r)
    rcases max_choice (dist (bar x) p) (max (dist (bar y) q) (dist (bar z) r)) with he | he
    · rw [he]; linarith
    rw [he]
    rcases max_choice (dist (bar y) q) (dist (bar z) r) with e | e <;> rw [e] <;> linarith
  · rintro ⟨p, q, r⟩ hr t
    let f i := (chord p (x i) t, chord q (y i) t, chord r (z i) t)
    have key : (𝔼 i, cost (f i)) ≤ (1 - (t : ℝ)) * cost (p, q, r) + (t : ℝ) ^ 2 * C := by
      simp only [cost, f, C, Finset.expect_add_distrib]
      linarith only [progress x p t, progress y q t, progress z r t]
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty key
    exact ⟨f i, hg hr (h i) t, hi⟩

lemma bar_rel (R : X → Y → Prop) (hc : IsClosed {p : X × Y | R p.1 p.2})
    (hg : ∀ ⦃x y⦄, R x y → ∀ ⦃x' y'⦄, R x' y' → ∀ t, R (chord x x' t) (chord y y' t))
    {x : ι → X} {y : ι → Y} (h : ∀ i, R (x i) (y i)) :
    R (bar x) (bar y) :=
  bar_rel₃ (fun a b (_ : X) => R a b)
    (hc.preimage (continuous_fst.prodMk continuous_snd.fst))
    (fun _ _ _ hp _ _ _ hq => hg hp hq)
    (z := x) h

lemma bar_mem {S : Set X} (hc : IsClosed S) (hg : Geoconvex S)
    {x : ι → X} (h : ∀ i, x i ∈ S) : bar x ∈ S :=
  bar_rel (fun a (_ : X) => a ∈ S)
    (hc.preimage continuous_fst)
    (fun _ _ hp _ _ hq => hg hp hq)
    (y := x) h

lemma map_bar {f : X → Y} (hc : Continuous f)
    (hg : ∀ x y t, f (chord x y t) = chord (f x) (f y) t)
    (x : ι → X) :
    f (bar x) = bar (fun i => f (x i)) := by
  refine bar_rel (fun a b => f a = b)
    (isClosed_eq (hc.comp continuous_fst) continuous_snd) ?_ (fun _ => rfl)
  rintro a _ rfl b _ rfl t
  exact hg a b t

lemma _root_.Isometry.map_bar {f : X → Y} (hf : Isometry f)
    (x : ι → X) :
    f (bar x) = bar (fun i => f (x i)) :=
  AR.map_bar hf.continuous hf.map_chord x

lemma map_bar₂ {f : X → Y → Z} (hc : Continuous (fun p : X × Y => f p.1 p.2))
    (hg : ∀ x x' y y' t,
      f (chord x x' t) (chord y y' t) = chord (f x y) (f x' y') t)
    (x : ι → X) (y : ι → Y) :
    f (bar x) (bar y) = bar (fun i => f (x i) (y i)) := by
  refine bar_rel₃ (fun a b c => f a b = c)
    (isClosed_eq (continuous_op f hc continuous_fst continuous_snd.fst) continuous_snd.snd)
    ?_ (fun _ => rfl)
  rintro a b _ rfl a' b' _ rfl t
  exact hg ..

end OAI.NumberTheory.HeckeWeil.AR
