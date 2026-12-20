module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Defs
public import OAI.NumberTheory.BSD.C02.Landing.Empirical
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra
import OAI.NumberTheory.ShaFiniteness.Flags.Calculus

/-!
# Scored bases in price spaces

`W.showcase R g p` is the point in a price space for a change of basis `g` and
bounded scores `p`. Order calculations need not refer to the prices: it
suffices to exhibit lattice inclusions on the columns. A useful sufficient
criterion for an inclusion in a join is a matrix decomposition. For
columns in a common basis, this implies a join formula.

## Calls and empirical law

Length on diagonals is a trace on the score arrays, identifying calls for
a common basis with the empirical displacement law.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.WOps
open Landing HeckeWeil.AR Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {D : Catalog S}
variable {A B C E : Row I}
variable (W : WOps a D) (R T : Rack D)

/-- Diagonal lattice. -/
def steps (p : Pitch A) : W R A :=
  W.act (p.spin a).change 0

/-- Lattice for a basis in register `B`, with columns indexed by `A` and scores `p`. -/
def showcase (g : Change a A B) (p : Pitch A) : W R B :=
  W.act g (W.steps R p)


/-! ## Inclusions -/

variable [WCore W]

private theorem include_zero
    (g : Change a A C) (h : Change a B C)
    (hle : (h.inv * g.hom).Integral) :
    W.act g (W.o R A) ≤ W.act h 0 := by
  rw [← sup_idem (W.act h _)]
  exact W.act_zero_subadd R g h h hle Mat.integral_zero (by simp)

private theorem spin_mono
    {p q : Pitch A} (z : Spin a p) (w : Spin a q)
    (hle : ∀ᶠ i in a.U, ∀ j, p i j ≤ q i j) :
    W.act z.change (W.o R A) ≤ W.act w.change 0 := by
  have h : Respects (1 : Mat a A A) p q := by
    apply respects_of_high Mat.integral_one
    filter_upwards [hle] with i hi j k hj
    simp [Matrix.one_apply] at hj
    exact hj ▸ hi k
  exact W.include_zero R _ _ (by simpa only [Mat.mul_one] using h.integral z w)

theorem steps_mono {p q : Pitch A}
    (h : ∀ᶠ i in a.U, ∀ j, p i j ≤ q i j) :
    W.steps R p ≤ W.steps R q :=
  W.spin_mono R _ _ h

/-- Independence from scalar choices. -/
theorem steps_eq {p : Pitch A} (z : Spin a p) :
    W.steps R p = W.act z.change 0 :=
  le_antisymm
    (W.spin_mono R _ z (Eventually.of_forall fun _ _ => le_rfl))
    (W.spin_mono R z _ (Eventually.of_forall fun _ _ => le_rfl))

theorem showcase_eq (g : Change a A B) {p : Pitch A} (z : Spin a p) :
    W.showcase R g p = W.act (z.change.trans g) 0 := by
  rw [showcase, W.steps_eq R z, W.act_trans]

theorem showcase_mono (g : Change a A B) {p q : Pitch A}
    (h : ∀ᶠ i in a.U, ∀ j, p i j ≤ q i j) :
    W.showcase R g p ≤ W.showcase R g q :=
  W.act_mono g (W.steps_mono R h)

theorem showcase_le (g : Change a A C) (h : Change a B C) {p : Pitch A} {q : Pitch B}
    (hle : Respects (h.inv * g.hom) p q) :
    W.showcase R g p ≤ W.showcase R h q := by
  rw [W.showcase_eq R g (p.spin a), W.showcase_eq R h (q.spin a)]
  apply W.include_zero
  rw [Change.trans_inv, Change.trans_hom]
  simpa only [Mat.mul_assoc] using hle.integral (p.spin a) (q.spin a)

/-- Inclusion in a join via explicit decomposition (matrices needn't be invertible). -/
theorem showcase_le_sup (g : Change a A E) (h : Change a B E) (k : Change a C E)
    {M : Mat a B A} {N : Mat a C A} {p : Pitch A} {q : Pitch B} {r : Pitch C}
    (hle : Respects M p q) (hle' : Respects N p r)
    (he : g.hom = h.hom * M + k.hom * N) :
    W.showcase R g p ≤ W.showcase R h q ⊔ W.showcase R k r := by
  rw [W.showcase_eq R g (p.spin a), W.showcase_eq R h (q.spin a),
    W.showcase_eq R k (r.spin a)]
  apply W.act_zero_subadd R _ _ _
    (hle.integral (p.spin a) (q.spin a)) (hle'.integral (p.spin a) (r.spin a))
  rw [Change.trans_hom, Change.trans_hom, Change.trans_hom, he, Mat.add_mul]
  simp only [Mat.mul_assoc, Change.hom_inv_cancel_left]

theorem showcase_max (g : Change a A B) (p q : Pitch A) :
    W.showcase R g (max p q) = W.showcase R g p ⊔ W.showcase R g q := by
  obtain ⟨M,N,hM,hN,he⟩ := split_max_pitch a p q
  exact le_antisymm
    (W.showcase_le_sup R g g g hM hN (by rw [← Mat.mul_add, he, Mat.mul_one]))
    (sup_le (W.showcase_mono R g (Eventually.of_forall fun _ _ => le_max_left ..))
      (W.showcase_mono R g (Eventually.of_forall fun _ _ => le_max_right ..)))

/-- For integral bases it suffices to check monotonicity of scores on the support of
the transition. -/
theorem showcase_le_of_high
    {g : Change a A C} {h : Change a B C} (hg : g.Integral) (hh : h.Integral)
    {p : Pitch A} {q : Pitch B}
    (hle : ∀ᶠ i in a.U, ∀ k j, (h.inv * g.hom) i k j ≠ 0 → p i j ≤ q i k) :
    W.showcase R g p ≤ W.showcase R h q :=
  W.showcase_le R g h (respects_of_high (hh.2.mul hg.1) hle)

/-! ## Diagonal formulas -/

theorem showcase_refl (p : Pitch A) :
    W.showcase R (.refl a A) p = W.steps R p := W.act_refl _

theorem steps_add (p : Pitch A) {q : Pitch A} (z : Spin a q) :
    W.steps R (p + q) = W.act z.change (W.steps R p) := by
  rw [W.steps_eq R ((p.spin a).mul z), Spin.change_mul, W.act_trans]
  rfl

theorem steps_const (A : Row I) (s : ℝ) :
    W.steps R (.const A s) = shift 0 s := by
  rw [W.steps_eq R (Spin.const A (a.rate_token s)), Spin.change_const]
  exact WAlgebra.act_token ..

theorem steps_zero (A : Row I) :
    W.steps R (0 : Pitch A) = 0 :=
  (W.steps_const R A 0).trans (shift_zero _)

theorem steps_shift (p : Pitch A) (s : ℝ) :
    W.steps R (p + .const A s) = shift (W.steps R p) s := by
  rw [W.steps_add R p (Spin.const A (a.rate_token s)), Spin.change_const]
  exact WAlgebra.act_token ..

theorem steps_via {R T} (e : Rack.Iso R T) (p : Pitch A) :
    W.via e (W.steps R p) = W.steps T p := by
  rw [steps, WAlgebra.via_act, WAlgebra.via_zero]
  rfl

theorem steps_prod (p : Pitch A) (q : Pitch B) :
    W.steps (R*T) (p.prod q) = W.ten (W.steps R p) (W.steps T q) := by
  rw [W.steps_eq _ ((p.spin a).prod (q.spin a)), Spin.change_prod,
    steps, steps, ← WAlgebra.act_ten, WAlgebra.ten_zero]

theorem steps_sum (h : Row.Match a.U A B) (p : Pitch A) (q : Pitch B) :
    W.steps R (p.sum q) = W.sum h (W.steps R p) (W.steps R q) := by
  rw [W.steps_eq _ ((p.spin a).sum (q.spin a)), Spin.change_sum,
    ← W.sum_zero R h, W.act_sum _ _ h h]
  rfl

theorem steps_pull (e : Row.Iso B A) (p : Pitch A) :
    W.steps R (p.pull (fun i => e i)) = W.perm e.symm (W.steps R p) := by
  rw [← W.showcase_refl R (p.pull _)]
  change _ = W.showcase R (.perm a e.symm) p
  apply le_antisymm
  · apply W.showcase_le_of_high R Change.integral_refl (Change.integral_perm _)
    filter_upwards with i k j h
    simp only [Change.perm_inv, Change.refl_hom, Mat.mul_one] at h
    change Mat.perm a e i k j ≠ 0 at h
    simp [Mat.perm_apply] at h
    exact h ▸ le_refl _
  · apply W.showcase_le_of_high R (Change.integral_perm _) Change.integral_refl
    filter_upwards with i k j h
    simp [Change.perm_hom, Mat.perm_apply] at h
    change p i j ≤ p i (e i k)
    rw [h]
    simp [Row.Iso.symm]

/-! ## Naturality -/

theorem showcase_trans (g : Change a A B) (h : Change a B C) (p : Pitch A) :
    W.showcase R (g.trans h) p = W.act h (W.showcase R g p) :=
  W.act_trans ..

theorem showcase_via {R T} (e : Rack.Iso R T) (g : Change a A B) (p : Pitch A) :
    W.via e (W.showcase R g p) = W.showcase T g p := by
  rw [showcase, WAlgebra.via_act, steps_via]; rfl

theorem showcase_shift (g : Change a A B) (p : Pitch A) (s : ℝ) :
    W.showcase R g (p + .const A s) = shift (W.showcase R g p) s := by
  rw [showcase, steps_shift, W.act_shift]; rfl

theorem showcase_const {g : Change a A B} (hg : g.Integral) (s : ℝ) :
    W.showcase R g (.const A s) = shift 0 s := by
  rw [showcase, steps_const, W.act_shift, W.act_zero R hg]

theorem showcase_zero {g : Change a A B} (hg : g.Integral) :
    W.showcase R g 0 = 0 := (W.showcase_const R hg 0).trans (shift_zero _)

theorem showcase_prod (g : Change a A C) (h : Change a B E) (p : Pitch A) (q : Pitch B) :
    W.showcase (R*T) (g.prod h) (p.prod q) =
      W.ten (W.showcase R g p) (W.showcase T h q) := by
  rw [showcase, steps_prod, WAlgebra.act_ten]; rfl

theorem showcase_sum (g : Change a A C) (h : Change a B E)
    (hh : Row.Match a.U C E) (p : Pitch A) (q : Pitch B) :
    W.showcase R (g.sum h) (p.sum q) =
      W.sum hh (W.showcase R g p) (W.showcase R h q) := by
  have hk := g.matches.trans (hh.trans h.matches.symm)
  rw [showcase, W.steps_sum R hk, W.act_sum _ _ hk hh]; rfl

/-! ## The trace calculation -/

theorem steps_trace (A : Row I) :
    Pitch.Trace a.U (fun p : Pitch A => len (W.steps R p)) where
  mono h := len_mono (W.steps_mono R h)
  const s := by rw [steps_const, len_shift, len_zero, WAlgebra.rate_one, zero_add, one_mul]
  add p q := by rw [W.steps_add R p (q.spin a), WCore.len_act]; rfl
  pull p e := by
    rw [steps_pull, perm, WCore.len_act, W.act_zero R (Change.integral_perm _), len_zero, add_zero]

theorem steps_len (p : Pitch A) :
    Tendsto (fun i => 𝔼 j, p i j) a.U (𝓝 (len (W.steps R p))) :=
  (W.steps_trace R A).tends a.U p

theorem showcase_len {g : Change a A B} (hg : g.Integral) (p : Pitch A) :
    Tendsto (fun i => 𝔼 j, p i j) a.U (𝓝 (len (W.showcase R g p))) := by
  rw [showcase, WCore.len_act, W.act_zero R hg, len_zero, add_zero]
  exact W.steps_len R p

theorem showcase_gap (g : Change a A B) (p q : Pitch A) :
    Tendsto (fun i => 𝔼 j, max ((p - q) i j) 0) a.U
      (𝓝 (gap (W.showcase R g p) (W.showcase R g q))) := by
  rw [gap_eq_sup, ← W.showcase_max, showcase, showcase, WCore.len_act,
    WCore.len_act g (W.steps R q), add_sub_add_right_eq_sub]
  refine ((W.steps_len R (max p q)).sub (W.steps_len R q)).congr fun i => ?_
  simp only [← Finset.expect_sub_distrib, Pitch.max_apply, Pitch.sub_apply,
    ← max_sub_sub_right, sub_self]

theorem showcase_displ (g : Change a A B) {p q : Pitch A} {μ : Measure ℝ}
    (h : Empirical a.U (q - p) μ) :
    displ (W.showcase R g p) (W.showcase R g q) = μ := by
  have := h.prob
  refine displ_unique (h.int continuous_id) fun s => ?_
  rw [call, ← showcase_shift]
  refine tendsto_nhds_unique (W.showcase_gap ..) ?_
  simp only [Pitch.sub_apply, Pitch.add_apply, Pitch.const_apply, ← sub_sub]
  exact h.tends (f := fun x => max (x-s) 0) (by fun_prop)

theorem showcase_displ_zero {g : Change a A B} (hg : g.Integral)
    {p : Pitch A} {μ : Measure ℝ} (h : Empirical a.U p μ) :
    displ 0 (W.showcase R g p) = μ := by
  rw [← W.showcase_zero R hg]
  apply W.showcase_displ
  rwa [show p - (0 : Pitch A) = p by ext; simp]

theorem showcase_dist_sq (g : Change a A B) (p q : Pitch A) :
    Tendsto (fun i => 𝔼 j, ((q - p) i j)^2) a.U
      (𝓝 (dist (W.showcase R g p) (W.showcase R g q)^2)) := by
  obtain ⟨μ, h⟩ := exists_empirical a.U (q-p)
  rw [← displ_second (bt_tight _) (bt_tight _), W.showcase_displ R g h]
  exact h.tends (f := fun x => x^2) (by fun_prop)

theorem showcase_speed (g : Change a A B) (p : Pitch A) (s t : ℝ) :
    dist (W.showcase R g (s • p)) (W.showcase R g (t • p)) =
      |s-t| * dist (W.showcase R g ((0:ℝ) • p)) (W.showcase R g ((1:ℝ) • p)) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, sq_abs]
  refine tendsto_nhds_unique (W.showcase_dist_sq ..)
    (((W.showcase_dist_sq ..).const_mul _).congr fun i => ?_)
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro j _
  simp only [Pitch.sub_apply, Pitch.smul_apply, one_mul, zero_mul, sub_zero,
    ← sub_mul, mul_pow, sub_sq_comm t s]

end OAI.NumberTheory.BSD.C02.WOps
