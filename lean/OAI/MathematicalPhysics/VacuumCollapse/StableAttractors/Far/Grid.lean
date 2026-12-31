module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Sampler
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

/-! # Grid kinematics (Beam.4)

Families of compatible cubic collisions, by the rectangle
identity (`Rect`). For the null gap use identification of
words by marginals. The null square measures variances in
each of the two axes. We perturb these axes; the only way
the test can be tiny is if both marginals are point masses.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far

set_option autoImplicit false

open scoped Entries

section
namespace Rect

def w (x y : ℝ) := 1 + x ^ 2 + y ^ 2

/-- Stereographic direction with null covector additive across
rectangles. -/
def point (x y : ℝ) : X 4 :=
  ![-w x y, 2 * x, 2 * y, 1 - x ^ 2 - y ^ 2]

def frame (x y r : ℝ) : Mat 3 :=
  ![![1 - r * x ^ 2, -r * x * y, -r * x],
    ![-r * x * y, 1 - r * y ^ 2, -r * y],
    ![r * x, r * y, r - 1]]

def lab (x y : ℝ) : Label :=
  let A := frame x y (2 / w x y)
  ⟨A 2, w x y, A 0, A 1⟩

theorem pos (x y : ℝ) : 0 < w x y := by unfold w; positivity

theorem frame_ok (x y r : ℝ) (h : r * w x y = 2) : (frame x y r).IsRot := by
  entries (defs := [Mat.IsRot, frame, w]) [h]

theorem lab_ok (x y : ℝ) : (lab x y).Ok :=
  ⟨pos x y, frame_ok _ _ _ (div_mul_cancel₀ _ (pos _ _).ne')⟩

theorem cov_lab (x y : ℝ) : (lab x y).cov = point x y := by
  have h := div_mul_cancel₀ 2 (pos x y).ne'
  simp only [Label.cov, lab]
  entries (defs := [frame, w, point]) [h]

theorem dir_eq {x y z t : ℝ} :
    (lab x y).dir = (lab z t).dir ↔ x = z ∧ y = t := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have p := div_mul_cancel₀ 2 (pos x y).ne'
  simp only [lab] at h
  entries (defs := [frame]) (gb := 3) [p, h]

abbrev Corners := (ℝ × ℝ) × (ℝ × ℝ)

/-- Specify the two opposite corners of an axis-aligned rectangle.
This determines a collision. -/
def row (c : Corners) : Collision 3 :=
  ⟨![lab c.2.1 c.1.2, lab c.1.1 c.2.2, lab c.1.1 c.1.2], lab c.2.1 c.2.2⟩

lemma resonance (c : Corners) : ∑ i, sign i • ((row c).leaf i).cov = (row c).out.cov := by
  obtain ⟨⟨a, b⟩, x, y⟩ := c
  rw [Fin.sum_univ_three]
  change (1 : ℤ) • (lab x b).cov + (1 : ℤ) • (lab a y).cov +
    (-1 : ℤ) • (lab a b).cov = (lab x y).cov
  simp only [cov_lab, one_smul, neg_smul]
  entries (defs := [w, point])

theorem row_ok {x y a b : ℝ} (hx : a ≠ x) (hy : b ≠ y) : (row ((a, b), (x, y))).Ok where
  arity := Or.inl rfl
  leaf j := by fin_cases j <;> exact lab_ok _ _
  out := lab_ok x y
  inj := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [row, dir_eq, hx, hy, hx.symm, hy.symm]
  sep j := by fin_cases j <;> simp [row, dir_eq, hx, hy]
  resonance := resonance _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[local fun_prop]
private lemma triple {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y z : E → F} (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hz : Differentiable ℝ z) :
    Differentiable ℝ fun p => ![x p, y p, z p] := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

@[local fun_prop]
lemma diff {x y : E → ℝ} (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) :
    Differentiable ℝ fun p => lab (x p) (y p) := by
  have dw : Differentiable ℝ fun p => w (x p) (y p) := by unfold w; fun_prop
  have df : Differentiable ℝ fun p => frame (x p) (y p) (2 / w (x p) (y p)) := by
    simp only [div_eq_mul_inv, frame]; fun_prop (disch := exact fun _ => (pos _ _).ne')
  have d := differentiable_pi.mp df
  exact Label.isometryEquiv.symm.differentiable.comp
    ((d 2).prodMk (dw.prodMk ((d 0).prodMk (d 1))))

theorem row_diff : Differentiable ℝ row := by
  have dl : Differentiable ℝ fun p => (row p).leaf := by simp only [row]; fun_prop
  have do' : Differentiable ℝ fun p => (row p).out := by simp only [row]; fun_prop
  exact Collision.isometryEquiv.symm.differentiable.comp (dl.prodMk do')

end Rect
end

namespace Grid
open scoped Dominance
open Finset Sampler

/-! ## Word projection via marginals

Slots are a rectangle. Modulo the recipe relations, a word (signed
integer array) is specified by its two marginals (on axis slots,
including the hub). If both have single-slot form, so does the word.
-/

variable {s : Finset ℕ} {w : Word}

abbrev slots (s) := ins s ∪ outs s

def px : Addr → Addr
  | [1, i] | [0, i, _] => xPort i
  | _ => []

def py : Addr → Addr
  | [2, j] | [0, _, j] => yPort j
  | _ => []

def xs (s : Finset ℕ) := insert [] (s.image xPort)
def ys (s : Finset ℕ) := insert [] (s.image yPort)

def splitWord (x y : Addr) (n : ℤ) :=
  single x n + single y n - single ([] : Addr) n

lemma slot_info {a : Addr} (h : a ∈ slots s) :
    px a ∈ xs s ∧ py a ∈ ys s ∧ ∀ n,
      (recipe s).proj (single a n) = (recipe s).proj (splitWord (px a) (py a) n) := by
  rw [slots, mem_union, mem_ins, mem_outs] at h
  rcases h with (rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩
  · simp [px, py, xs, ys, splitWord]
  · simp [px, py, xs, ys, xPort, hi, splitWord]
  · simp [px, py, xs, ys, yPort, hj, splitWord]
  refine ⟨?_, ?_, fun n => ?_⟩
  · exact mem_insert_of_mem (mem_image_of_mem xPort hi)
  · exact mem_insert_of_mem (mem_image_of_mem yPort hj)
  have r := (wf s).proj_leaves (key_mem _ hi hj)
  rw [recipe_row] at r
  change _ = (recipe s).proj (single (out i j) 1) at r
  rw [Recipe.proj_single, ← r, ← Recipe.proj_zsmul]
  congr 1
  change n • (∑ k : Fin 3, single (![xPort i, yPort j, []] k) (sign k)) =
    splitWord (xPort i) (yPort j) n
  simp [Fin.sum_univ_three, sign, smul_add, Finsupp.smul_single, splitWord, sub_eq_add_neg]

lemma rectangle {a b} (ha : a ∈ xs s) (hb : b ∈ ys s) :
    ∃ c ∈ slots s, px c = a ∧ py c = b := by
  rw [xs, mem_insert, mem_image] at ha
  rw [ys, mem_insert, mem_image] at hb
  rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
  · exact ⟨_, mem_union_left _ (hub_mem _), rfl, rfl⟩
  · exact ⟨_, mem_union_left _ (y_mem _ hj), rfl, rfl⟩
  · exact ⟨_, mem_union_left _ (x_mem _ hi), rfl, rfl⟩
  · exact ⟨_, mem_union_right _ (out_mem _ hi hj), rfl, rfl⟩

def total (w : Word) := ∑ i ∈ w.support, w i

lemma harmonic (hw : w.support ⊆ slots s)
    (x : ∃ a ∈ xs s, w.mapDomain px = single a (total w))
    (y : ∃ b ∈ ys s, w.mapDomain py = single b (total w)) : ¬ (recipe s).Mixed w := by
  obtain ⟨a, ha, x⟩ := x
  obtain ⟨b, hb, y⟩ := y
  obtain ⟨c, hc, rfl, rfl⟩ := rectangle ha hb
  intro m
  apply m c (total w)
  rw [(slot_info hc).2.2, splitWord, ← x, ← y, total, Finsupp.single_finsetSum]
  simp only [Finsupp.mapDomain, Finsupp.sum, ← sum_add_distrib, ← sum_sub_distrib]
  conv_lhs => rw [← w.sum_single, Finsupp.sum]
  rw [Recipe.proj_sum, Recipe.proj_sum]
  exact sum_congr rfl fun i hi => (slot_info (hw hi)).2.2 _

/-- Marginal as real weights; include hub even in zero case. -/
def weights (p : Addr → Addr) (w : Word) : Weights :=
  ⟨insert [] (w.mapDomain p).support, fun a => w.mapDomain p a⟩

lemma mean (p : Addr → Addr) (w : Word) (x) :
    (weights p w).mean x = eval (fun a => x (p a)) w := by
  have h := eval_eq x (subset_insert [] (w.mapDomain p).support)
  rw [eval, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])] at h
  simpa only [eval, zsmul_eq_mul] using! h.symm

lemma total_weights (p : Addr → Addr) (w : Word) : (weights p w).total = total w := by
  rw [← Weights.mean_one, mean]
  simp [eval, Finsupp.sum, total]

lemma concentrate (hw : w.support ⊆ slots s) (p : Addr → Addr)
    {A : Finset Addr} (hub : [] ∈ A) (axis : ∀ i ∈ slots s, p i ∈ A)
    (h : ∀ U ⊆ (weights p w).s, (weights p w).score (bit U) = 0) :
    ∃ a ∈ A, w.mapDomain p = single a (total w) := by
  obtain ⟨a, ha, e, g⟩ := (weights p w).delta (insert_nonempty ..) h
  refine ⟨a, ?_, ?_⟩
  · rcases mem_insert.mp ha with rfl | ha
    · exact hub
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support ha)
    exact axis i (hw hi)
  · ext b
    by_cases q : b = a
    · subst b; rw [Finsupp.single_eq_same]
      rw [total_weights] at e
      simpa [weights] using e
    rw [Finsupp.single_eq_of_ne q]
    by_contra d
    exact d (by simpa [weights] using g b (mem_insert_of_mem (Finsupp.mem_support_iff.mpr d)) q)

/-! ## Weighted variance

Null test as sum of scores (negative unnormalized variance).
-/

lemma square (w) (x y : Box Addr) :
    nullTest (fun i => Rect.lab (x i) (y i)) w =
      4 * ((weights id w).score x + (weights id w).score y) := by
  let m := weights id w
  have e : momentum (fun i => Rect.lab (x i) (y i)) w =
      ![m.mean (-(1 + x * x + y * y)), m.mean ((2 : ℝ) • x), m.mean ((2 : ℝ) • y),
        m.mean (1 - x * x - y * y)] := by
    ext i
    simp only [m, mean, momentum, eval, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Rect.cov_lab]
    fin_cases i <;> refine sum_congr rfl fun a _ => ?_ <;> simp [Rect.point, Rect.w, pow_two]
  rw [nullTest, e]
  simp only [map_add, map_neg, map_smul, map_sub, Weights.mean_one, Weights.score, m]
  entries (defs := [mink])

lemma pullback (p : Addr → Addr) (x : Box Addr) (w) :
    (weights id w).score (x ∘ p) = (weights p w).score x := by
  simp only [Weights.score, total_weights, mean]
  rfl

/-! ## Perturbations

For each axis independently (two sets of parameters), vary
its grid coordinates, even at the hub. Then each word test is
quadratic.
-/

abbrev Params := Box (Bool × Addr)
def part (b : Bool) (z : Params) : Box Addr := fun i => z (b, i)
def base : Box Addr := fun i => if i = [] then 0 else 1
def coord (r : ℝ) (x : Box Addr) := base + r • x

def draw (r : ℝ) (z : Params) (i : Addr) :=
  Rect.lab (coord r (part false z) (px i)) (coord r (part true z) (py i))

def test (r : ℝ) : Batch (Bool × Addr) := fun w _ z => nullTest (draw r z) w

lemma score_line (m : Weights) (r : ℝ) (y : Box Addr) :
    Leading (fun z => m.score (coord r z)) y (r ^ 2 * m.score y) := by
  intro x t
  let u := coord r x
  have e (t : ℝ) : coord r (x + t • y) = u + (t * r) • y := by
    ext; simp only [u, coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have q (a : ℝ) : (u + a • y) * (u + a • y) =
      u * u + (2 * a) • (u * y) + (a ^ 2) • (y * y) := by
    ext; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [Weights.score, e, q, map_add, map_smul, smul_eq_mul]
  ring

lemma test_eq (r w i z) : test r w i z =
    4 * ((weights px w).score (coord r (part false z)) +
      (weights py w).score (coord r (part true z))) := by
  rw [← pullback, ← pullback py]
  exact square w _ _

lemma lead (r w i y) :
    Leading (test r w i) y
      (r ^ 2 * (4 * ((weights px w).score (part false y) +
        (weights py w).score (part true y)))) := by
  intro x t
  have add (k) (t : ℝ) : part k (x + t • y) = part k x + t • part k y := rfl
  simp only [test_eq, add, score_line _ _ _ _ t]
  ring

@[local fun_prop]
lemma cont (m : Weights) : Continuous m.mean := by
  change Continuous (fun x : Box Addr => ∑ i ∈ m.s, m.p i * x i)
  fun_prop

lemma quad (r w i) : Quad (test r w i) where
  cont := by
    change Continuous (fun z => test _ _ _ z)
    simp_rw [test_eq]
    unfold Weights.score coord part
    fun_prop
  line y := ⟨_, lead _ _ _ y⟩

/-- If our normalized leading coefficients, when integral, have
to vanish, then we're in the single-slot case. -/
lemma collapse {r} (hw : w.support ⊆ slots s)
    (mute : ∀ z, z = 0 ∨ 1 ≤ |z| → Muted (test r w none) r z) :
    ¬ (recipe s).Mixed w := by
  have zero {U V} (hu : U ⊆ (weights px w).s) (hv : V ⊆ (weights py w).s) :
      (weights px w).score (bit U) + (weights py w).score (bit V) = 0 := by
    let y : Params := fun (b, i) => if b then bit V i else bit U i
    have hy : y ∈ cube := by
      constructor <;> rintro ⟨_ | _, i⟩
      · exact (bit_mem U).1 i
      · exact (bit_mem V).1 i
      · exact (bit_mem U).2 i
      · exact (bit_mem V).2 i
    apply (mul_eq_zero_iff_left (show (4 : ℝ) ≠ 0 by norm_num)).mp
    refine (mute _ ?_).2 y hy (lead _ _ _ _)
    rw [Weights.score_bit _ hu, Weights.score_bit _ hv, total_weights, total_weights]
    simp only [weights]
    norm_cast
    rw [le_abs]; omega
  have empty (m : Weights) : m.score (bit ∅) = 0 := by
    simp [Weights.score_bit]
  apply harmonic hw
  · exact concentrate hw px (mem_insert_self ..) (fun _ h => (slot_info h).1)
      (fun _ h => by simpa [empty] using zero h (empty_subset _))
  · exact concentrate hw py (mem_insert_self ..) (fun _ h => (slot_info h).2.1)
      (fun _ h => by simpa [empty] using zero (empty_subset _) h)

/-! ## Geometry of perturbations -/

def center : Rect.Corners := ((0, 0), (1, 1))

def corners (r : ℝ) (z : Params) (i j : ℕ) : Rect.Corners :=
  let x := coord r (part false z)
  let y := coord r (part true z)
  ((x [], y []), (x (xPort i), y (yPort j)))

lemma collide (r z i j) :
    collision (draw r z) i j = Rect.row (corners r z i j) := by
  apply Collision.ext_leg
  rintro (_ | k)
  · rfl
  · fin_cases k <;> rfl

lemma dist_corners {r : ℝ} {z : Params} (hr : 0 ≤ r) (hz : z ∈ cube) (i j) :
    dist (corners r z i j) center ≤ r := by
  have h (b a) : dist (coord r (part b z) a) (base a) ≤ r := by
    change dist (base a + r * z (b, a)) _ ≤ _
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hr (hz.1 _))]
    exact mul_le_of_le_one_right hr (hz.2 _)
  exact max_le (max_le (h false []) (h true [])) (max_le (h false (xPort i)) (h true (yPort j)))

lemma res (r z) : (recipe s).Resonant (draw r z) := by
  intro k hk
  obtain ⟨i, _, j, _, rfl⟩ := (mem_keys s).mp hk
  change ∑ u, sign u • ((collision (draw r z) i j).leaf u).cov =
    (collision (draw r z) i j).out.cov
  rw [collide]
  exact Rect.resonance _

lemma freq {K : Scale} {r : ℋ ℝ} {z : ℋ Params} (hr : K.Mag 0 r) (hz : Ev (z ∈ cube))
    (a : ℋ Addr) : K.Mag 0 (draw r z a).freq := by
  have h (b) (i : ℋ Addr) : K.Bd 0 (coord r (part b z) i) := by
    have u : Ev (|z (b, i)| ≤ 1) := by evt [hz]; rw [abs_of_nonneg (hz.1 _)]; exact hz.2 _
    have v : Ev (|base i| ≤ 1) := by evt []; unfold base; split <;> norm_num
    change K.Bd 0 (base i + r * z (b, i))
    dominance only [hr, u, v]
  simp only [draw, Rect.lab, Rect.w]
  dominance only [h false (px a), h true (py a)]

/-! ## Sampling -/

def params (s : Finset ℕ) (r : ℝ) := pick (slots s) (test r)

lemma clear {K : Scale} {s : ℋ (Finset ℕ)} {r : ℋ ℝ}
    (card : K.Bd 0 (Nat.cast (R := ℝ) s.card))
    (hr : K.Mag 0 r) :
    Clear K (recipe s) (ins s) (outs s) (draw r (params s r)) := by
  have good : Ev (params s r ∈ cube) := Ev.all (pick_mem ..)
  refine clear_of_gap (Ev.all (uniform _)) (Ev.all (wf _))
    (Ev.all (fun _ _ => Rect.lab_ok ..)) (fun a _ => freq hr good a) (Ev.all (res _ _)) ?_
  intro n w hw
  by_contra h
  have ca : K.Bd 0 (Nat.cast (R := ℝ) (slots s).card) := by
    have : Ev (|((slots s).card : ℝ)| ≤ (s.card + 1) * (s.card + 1)) := by
      evt []
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast card_union_bound s
    dominance only [this, card]
  have q := small ca (Ev.all (quad r)) n w
    (by evt [hw]; exact ⟨hw.1, hw.2.2⟩) (i := none) (by evt []; simp) h
  apply Ev.const_iff.mp
  evt [q.muted_gap hr.lo zero_lt_one, hw] with m hw
  exact collapse hw.1 m hw.2.1

lemma result : Spec model labels := by
  obtain ⟨d, dp, key⟩ := perturb (Rect.row_diff center) (P := fun _ => True) (by simp)
  apply of_exists
  refine ⟨Rect.row center, fun s t => draw (rad d t) (params s (rad d t)),
    Rect.row_ok zero_ne_one zero_ne_one, ?_, ?_⟩
  · intro t ht s i j _ _
    rw [collide]
    exact (key t _ (dist_corners (rad_bounds dp t).1 (pick_mem ..) i j)).2.trans (max_le ht le_rfl)
  intro K s t ht hlo card
  exact clear card (rad_mag dp ht hlo)

end Grid

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far
