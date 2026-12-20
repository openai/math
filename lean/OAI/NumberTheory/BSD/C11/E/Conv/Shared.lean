module

public import OAI.NumberTheory.BSD.C11.E.Conv.Row
public import OAI.NumberTheory.BSD.C11.D.Random.Spec
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.BSD.C03.Slope.Tilt
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.C11.D.Random.Row

/-!
# Common random evaluations give penalized tail inclusions

Run random image estimation on three rows, two inputs and an output.
Use the same draws on all three, with a target in each factor, the target
in the product being their box. (A penalty on just one factor can be
realized by pairing each target with a top target of zero cost on the
other side.) Multiplication preserves these target conditions exactly.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR Filter
open scoped Topology BigOperators

/-! ## Extend the inclusion from differentiability points -/

section

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  (R : Rect L M P)

private lemma avoids_zero {s : Set ℝ} (h : s.Countable) :
    ∃ᶠ x in 𝓝[>] (0 : ℝ), x ∉ s := by
  intro e
  obtain ⟨b, hb, hi⟩ := (nhdsGT_basis _).eventually_iff.mp e
  have z := (h.mono (show Set.Ioo 0 b ⊆ s from fun _ hx => not_not.mp (hi hx))).measure_zero
    MeasureTheory.volume
  rw [Real.volume_Ioo, sub_zero] at z
  exact (ENNReal.ofReal_pos.mpr hb).ne' z

private lemma tail_all {d : Degree L} {e : Degree M} {f : Degree P}
    (hd : d.Closed) (he : e.Closed) (hf : f.Closed)
    (h : ∀ s t, DifferentiableAt ℝ d.call s → DifferentiableAt ℝ e.call t →
      DifferentiableAt ℝ f.call (s + t) →
      R.box (d.strict s) (e.strict t) ≤ f.strict (s + t))
    (s t : ℝ) :
    R.box (d.strict s) (e.strict t) ≤ f.strict (s + t) := by
  have lift (u : ℝ → ℝ) (hu : Continuous u) (hm : StrictMono u) (v) (hv : u 0 = v) :
      Tendsto u (𝓝[>] 0) (𝓝[>] v) := by
    subst v
    exact tendsto_nhdsWithin_iff.mpr ⟨(hu.tendsto 0).mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin (fun _ hx => hm hx)⟩
  have ms : StrictMono (fun x => s + x) := fun _ _ h => add_lt_add_right h _
  have mt : StrictMono (fun x => t + x) := fun _ _ h => add_lt_add_right h _
  have mb : StrictMono (fun x => s + x+(t + x)) := ms.add mt
  have ds := (hd.tendsto_strict_right s).comp (lift _ (by fun_prop) ms _ (add_zero _))
  have dt := (he.tendsto_strict_right t).comp (lift _ (by fun_prop) mt _ (add_zero _))
  have db := (hf.tendsto_strict_right (s + t)).comp (lift _ (by fun_prop) mb _ (by simp))
  refine le_of_tendsto_of_tendsto_of_frequently
    ((R.continuous_box.tendsto _).comp (ds.prodMk_nhds dt)) db ?_
  have cs := d.countable_not_differentiableAt_call.preimage ms.injective
  have ct := e.countable_not_differentiableAt_call.preimage mt.injective
  have cb := f.countable_not_differentiableAt_call.preimage mb.injective
  exact (avoids_zero (cs.union (ct.union cb))).mono (fun x hx => h _ _
    (not_not.mp fun n => hx (.inl n))
    (not_not.mp fun n => hx (.inr (.inl n)))
    (not_not.mp fun n => hx (.inr (.inr n))))

private lemma tail_close (a : L) (b : M) (c : P)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x y z, R.box x y ≤ z ∧
      dist x a + dist y b + dist z c ≤ ε) :
    R.box a b ≤ c := by
  have hc : IsClosed {t : (L × M) × P | R.box t.1.1 t.1.2 ≤ t.2} :=
    isClosed_le (R.continuous_box.comp continuous_fst) continuous_snd
  refine hc.closure_subset (a := ((a, b), c)) (Metric.mem_closure_iff.mpr ?_)
  intro ε hε
  obtain ⟨x, y, z, hle, hd⟩ := h _ (half_pos hε)
  refine ⟨((x, y), z), hle, ?_⟩
  rw [dist_comm, Prod.dist_eq, Prod.dist_eq]
  simp only [max_lt_iff]
  have hx := dist_nonneg (x := x) (y := a)
  have hy := dist_nonneg (x := y) (y := b)
  have hz := dist_nonneg (x := z) (y := c)
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private lemma sample_close (a : L) (b : M) (c : P)
    {I : Type} [Fintype I] [Nonempty I] (x : I → L) (y : I → M) (z : I → P) (ε : ℝ)
    (hx : 𝔼 i, dist (x i) a ≤ ε / 3)
    (hy : 𝔼 i, dist (y i) b ≤ ε / 3)
    (hz : 𝔼 i, dist (z i) c ≤ ε / 3)
    (h : ∀ i, R.box (x i) (y i) ≤ z i) :
    ∃ x y z, R.box x y ≤ z ∧ dist x a + dist y b + dist z c ≤ ε := by
  have hs : 𝔼 i, (dist (x i) a + dist (y i) b + dist (z i) c) ≤ ε := by
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
    exact (add_le_add (add_le_add hx hy) hz).trans_eq (by ring)
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hs
  exact ⟨_, _, _, h i, hi⟩

open Penalty

private lemma cost_family {S : Type*} (p : Penalty S) (f : S → L) (x : L) :
    (ofFamily p.weight (fun i => f (p.target i))).cost x = (p.push f).cost x := by
  rw [ofFamily_cost, push_cost, sum_eq_sum_idx]
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (p.weight_nonneg i)]

private lemma cost_top {S : Type*} (p : Penalty S) (x : L) :
    (p.push (fun _ => (⊤ : L))).cost x = 0 := by
  rw [push_cost, sum_const, gap_eq_zero.mpr le_top, mul_zero]

private lemma synchronize (d : Degree L) (e : Degree M) (f : Degree P)
    (p : Penalty L) (q : Penalty M) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (u : I → L) (v : I → M),
      d.penalize p = d.penalize (ofFamily w u) ∧
      e.penalize q = e.penalize (ofFamily w v) ∧
      f.penalize (R.penalty p q) = f.penalize (ofFamily w (fun i => R.box (u i) (v i))) := by
  let t : Penalty (L × M) := p.push (fun a => (a, ⊤)) + q.push (fun b => (⊤, b))
  refine ⟨t.Spots, inferInstance, t.weight, fun i => (t.target i).1, fun i => (t.target i).2,
    d.penalize_congr (fun x _ => ?_),
    e.penalize_congr (fun x _ => ?_),
    f.penalize_congr (fun x _ => ?_)⟩
  · rw [cost_family t Prod.fst]
    simp only [t, add_push, push_push, push_id', add_cost, cost_top, add_zero]
  · rw [cost_family t Prod.snd]
    simp only [t, add_push, push_push, push_id', add_cost, cost_top, zero_add]
  · rw [cost_family t (fun y => R.box y.1 y.2)]
    simp only [t, add_push, push_push, Rect.penalty, Rect.box_top_left, Rect.box_top_right]

end

/-! ## Images of random sections -/

private lemma exists_deg (x : ℝ) :
    ∃ d : ℕ+ → ℤ, Tendsto (fun m => (d m : ℝ) / (m : ℕ) ^ 2) deep (𝓝 x) := by
  refine ⟨fun m => ⌊x * (m : ℕ) ^ 2⌋,
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun m : ℕ+ => x - 1 / (m : ℕ) ^ 2) ?_ tendsto_const_nhds (fun m => ?_) (fun m => ?_)⟩
  · simpa using (tendsto_const_nhds (x := x)).sub
      ((tendsto_const_nhds (x := 1)).div_atTop deep.tendsto_sq)
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    exact (Int.lt_floor_add_one _).le
  · exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

variable {C : Stage} [C.Full] {X Y : C.Obj} {T I : Type} [AddCommGroup T]

lemma Row.Product.images [C.Tensor]
    {A : Row T X} {B : Row T Y} {D : Row T (X ⊗ₒ Y)}
    (h : A.Product B D) {w : I → ℝ} (u : I → X.Cut) (v : I → Y.Cut)
    {m : ℕ+} (s : Samples w T m) (b : T) :
    A.image (s.tests u) b ⊗ₛ B.image (s.tests v) b ≤
      D.image (s.tests (fun i => u i ⊗ₛ v i)) b := by
  obtain ⟨f, hf⟩ := h
  rw [image, image, image, ← Hom.map_tens, ← hf, Hom.comp_map]
  apply Hom.map_mono
  refine D.le_sec.mpr fun t => ?_
  rw [← Hom.comp_map, hf, Hom.map_tens, Samples.le_tests]
  rintro j rfl
  exact Cut.tens_mono ((A.le_sec.mp le_rfl _).trans (s.tests_le u j))
    ((B.le_sec.mp le_rfl _).trans (s.tests_le v j))

namespace Atlas
variable [Sites T] {P Q R : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]

@[expose] def testRow (A : Atlas T P X) (x : P) (m : ℕ+) (d : ℤ) : Row T X :=
  (A.wing ((m : ℕ) • x)).row (d, 0)

private def trial (A : Atlas T P X) (x : P) (m : ℕ+) (d : ℤ)
    (u : I → X.Cut) {w : I → ℝ} (s : Samples w T m) : X.Cut :=
  (A.testRow x m d).image (s.tests u) 0

private lemma trial_dist [RandomEvalGap] [Fintype I] [DecidableEq I]
    (A : Atlas T P X) (x : P) (w : I → ℝ) (u : I → X.Cut)
    {t : ℝ} (ht : DifferentiableAt ℝ ((A.degree x).penalize (.ofFamily w u)).call t)
    {d : ℕ+ → ℤ} (hd : Tendsto (fun m => (d m : ℝ) / (m : ℕ) ^ 2) deep (𝓝 (-t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in deep, 𝔼 s : Samples w T m, dist (trial A x m (d m) u s)
      (((A.degree x).penalize (.ofFamily w u)).strict t) ≤ ε :=
  (A.eval_random x w u t ht d hd ε hε).mono (fun m h => h (fun _ => (d m, 0)) (fun _ => rfl) 0)

variable [C.Tensor] [C.TensorFlat] [C.TensorVol]
variable (A : Atlas T P X) (B : Atlas T Q Y) (D : Atlas T R (X ⊗ₒ Y))
variable (x : P) (y : Q) (z : R)

/-- Tensor condition at the probes of interest, in the pure twists on all multiples. -/
@[expose] def Compatible : Prop :=
  ∀ m a b, (A.testRow x m a).Product (B.testRow y m b) (D.testRow z m (a + b))

theorem box_penalized [RandomEvalGap] (h : A.Compatible B D x y z)
    (p : Penalty X.Cut) (q : Penalty Y.Cut) (s t : ℝ) :
    (X.rect Y).box (((A.degree x).penalize p).strict s)
      (((B.degree y).penalize q).strict t) ≤
    ((D.degree z).penalize ((X.rect Y).penalty p q)).strict (s + t) := by
  obtain ⟨J, inst, w, u, v, e₁, e₂, e₃⟩ :=
    synchronize (X.rect Y) (A.degree x) (B.degree y) (D.degree z) p q
  rw [e₁, e₂, e₃]
  classical
  refine tail_all _ ((A.degree_closed x).penalize _)
    ((B.degree_closed y).penalize _) ((D.degree_closed z).penalize _)
    (fun s t hs ht hst => tail_close _ _ _ _ fun ε hε => ?_) s t
  obtain ⟨a, ha⟩ := exists_deg (-s)
  obtain ⟨b, hb⟩ := exists_deg (-t)
  have hab : Tendsto (fun m => (↑(a m + b m) : ℝ) / (m : ℕ) ^ 2) deep (𝓝 (-(s + t))) := by
    simpa only [Int.cast_add, add_div, neg_add] using ha.add hb
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨m, hx, hy, hz⟩ := ((A.trial_dist x w u hs ha hε').and
    ((B.trial_dist y w v ht hb hε').and
      (D.trial_dist z w _ hst (d := fun m => a m + b m) hab hε'))).exists
  exact sample_close _ _ _ _ _ _ _ ε hx hy hz
    (fun i => (h m (a m) (b m)).images u v i 0)

end Atlas
end OAI.NumberTheory.BSD.C11.D
