module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecODE

/-!
# Long products and transport

For repeated transfer matrices (see C; Vm). As usual, stability here is
moderate growth — we assume it for every subproduct.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {U W : Work}
open scoped Matrix.Norms.Elementwise
open Finset

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {𝕜 : Type} [NormedField 𝕜]

theorem matrix_mul_bound (A : Matrix I J 𝕜) (B : Matrix J L 𝕜) :
    ‖A * B‖ ≤ Fintype.card J * (‖A‖ * ‖B‖) := by
  have p : 0 ≤ (Fintype.card J : ℝ) * (‖A‖ * ‖B‖) := by positivity
  change ‖fun i l => ∑ j, A i j * B j l‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg p).mpr fun i =>
    (pi_norm_le_iff_of_nonneg p).mpr fun l => ?_
  have term (j : J) : ‖A i j * B j l‖ ≤ ‖A‖ * ‖B‖ :=
    (norm_mul_le ..).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _))
  simpa using norm_sum_le_of_le univ (fun j _ => term j)

theorem matrix_mul_small {b : Budget}
    {A : Hy (Matrix I J 𝕜)} {B : Hy (Matrix J L 𝕜)}
    (h : ‖A‖ ≲[b] 1) (g : ‖B‖ ≺[b] 1) : ‖A * B‖ ≺[b] 1 := by
  have t : Ev (‖A * B‖ ≤ Fintype.card J * (‖A‖ * ‖B‖)) := .of_forall (matrix_mul_bound ..)
  ugrow [t, h, g]

private theorem sum_small {E : Type} [NormedAddCommGroup E] {b : Budget}
    {n : Hy ℕ} (hn : ↑n ≲[b] 1) (f : Hy (ℕ → E))
    (h : ∀ i : Hy ℕ, Ev (i < n) → ‖f i‖ ≺[b] 1) :
    ‖∑ i ∈ range n, f i‖ ≺[b] 1 := by
  obtain ⟨C, bC, _, e⟩ := b.uniform_little (· < n) (fun i => ‖f i‖) (fun _ => 1)
    (fun i hi => by ugrow [h i hi])
  have : Ev (‖∑ i ∈ range n, f i‖ ≤ n * C) :=
    filter_all _ => by
      have t (i) (hi : i ∈ range n) : ‖f i‖ ≤ C := by simpa using (¡e) i (mem_range.mp hi)
      simpa using norm_sum_le_of_le (range n) t
  ugrow [this, hn, bC]

section Products
variable [DecidableEq I]

private theorem expand {R : Type} [Ring R]
    (K : ℕ → ℕ → R) (f v : ℕ → R) (n : ℕ)
    (diag : ∀ i ≤ n, K i i = 1)
    (step : ∀ j < n, ∀ i ≤ j, K i (j + 1) = f j * K i j)
    (j : ℕ) (hj : j ≤ n) :
    v j - K 0 j = K 0 j * (v 0 - K 0 0) +
      ∑ i ∈ range j, K (i + 1) j * (v (i + 1) - f i * v i) := by
  induction j with
  | zero => simp [diag 0 hj]
  | succ j ih =>
    rw [sum_range_succ, diag _ hj, one_mul, step j hj 0 (Nat.zero_le _), mul_assoc]
    let e i := v (i + 1) - f i * v i
    have : ∑ i ∈ range j, K (i + 1) (j + 1) * e i =
        f j * ∑ i ∈ range j, K (i + 1) j * e i := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i hi => by rw [step j hj _ (mem_range.mp hi), mul_assoc]
    unfold e at this
    rw [this, ←add_assoc, ←mul_add, ←ih (Nat.le_of_lt hj), mul_sub]
    abel

private theorem stable {b : Budget} {n : Hy ℕ} (hn : ↑n ≲[b] 1)
    (K : Hy (ℕ → ℕ → Matrix I I 𝕜)) (f : Hy (ℕ → Matrix I I 𝕜))
    (diag : Ev (∀ i ≤ n, K i i = 1))
    (step : Ev (∀ j < n, ∀ i ≤ j, K i (j + 1) = f j * K i j))
    (bound : ∀ i j : Hy ℕ, Ev (i ≤ j) → Ev (j ≤ n) → ‖K i j‖ ≲[b] 1)
    (j : Hy ℕ) (v : Hy (ℕ → Matrix I I 𝕜)) (hj : Ev (j ≤ n))
    (init : ‖v 0 - K 0 0‖ ≺[b] 1)
    (err : ∀ i : Hy ℕ, Ev (i < j) → ‖v (i + 1) - f i * v i‖ ≺[b] 1) :
    ‖v j - K 0 j‖ ≺[b] 1 := by
  let e : Hy (ℕ → Matrix I I 𝕜) := fun i => K (i + 1) j * (v (i + 1) - f i * v i)
  have : Ev (‖v j - K 0 j‖ ≤ ‖K 0 j * (v 0 - K 0 0)‖ + ‖∑ i ∈ range j, e i‖) :=
    filter_all _ => by
      rw [expand K f v n ¡diag ¡step j ¡hj]
      exact norm_add_le ..
  have bj : ↑j ≲[b] 1 := by
    have : Ev ((j : ℝ) ≤ n) := hj.mono fun h => Nat.cast_le.mpr h
    exact .trans (.of_le (.of_forall (Nat.cast_nonneg _)) this) hn
  ugrow [this, matrix_mul_small (bound 0 _ (.of_forall (Nat.zero_le _)) hj) init,
    sum_small bj e (fun i hi => matrix_mul_small (bound (i + 1) _ hi hj) (err i hi))]

variable [NormedSpace ℝ 𝕜] [Coords 𝕜] [CoordSpace 𝕜] [CompField 𝕜]

/-- Matrix product with moderate subproducts.
`K i j` is the product over `[i,j)`, adding factors on the left.
Computable length and factors. -/
theorem Comp.mat_product {n : Var ℕ} (hn : Comp P W (n : Var ℝ))
    (K : Var (ℕ → ℕ → Matrix I I 𝕜)) (f : Var (ℕ → Matrix I I 𝕜))
    (diag : Here W (∀ i ≤ n, K i i = 1))
    (step : Here W (∀ j < n, ∀ i ≤ j, K i (j + 1) = f j * K i j))
    (bound : ∀ [Point], Active W → ∀ i j : Hy ℕ, Ev (i ≤ j) → Ev (j ≤ n) → ‖K i j‖ ≲[P.poly] 1)
    (factor : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Comp P U (i : Var ℝ) → Here U (i < n) → Comp P U (f i)) :
    Comp P W (K 0 n) := by
  refine Comp.roll P .fixed hn.safe.run .one
    (.of fun _ => filter_all _ => ⟨le_rfl, (¡P.huge_D.one_lt).le⟩) (K 0)
    (mat_one.congr (here_all ((¿diag) 0 (Nat.zero_le _)).symm)) (fun i x => f i * x - x)
    (fun a i => bound a 0 i (.of_forall (Nat.zero_le _))) ?_ ?_
  · intro U e i x hi bi cx _
    exact ((factor e i ((hn.mono e).smaller_nat hi (here_all (¿bi).le)) bi).mat_mul cx).sub cx
  · intro _ a j v hj init _ err
    exact stable (hn.bound a) K f (diag.ev a) (step.ev a) (bound a) j v hj init
      (fun i hi => by simpa only [one_smul, sub_sub_sub_cancel_right] using err i hi)

end Products

section Linear

open Euler
open Set (uIcc)

private theorem first_centered {b : Budget} {a : Hy ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E} :
    JetAt b 1 1 (fun z : ℝ × E => z.1 - a) (a, x) := by
  refine JetAt.of_hasFDerivAt (k := 0)
    (JetAt.const (c := ContinuousLinearMap.fst ℝ ℝ E) (.const _)) ?_ ?_
  · simp only [sub_self, norm_zero]
    exact .zero
  · exact filter_all _ => Filter.Eventually.of_forall fun _ =>
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.sub_const a

private theorem matrix_field {b : Budget} {R : Hy (ℝ → Matrix I I ℝ)} {a : Hy ℝ} {x : Hy (Matrix I I ℝ)}
    (hr : JetAt b 1 1 R a) (hx : ‖x‖ ≲[b] 1) :
    JetAt b 1 1 (fun z => R z.1 * z.2) (a, x) := by
  have f : JetAt b 1 1 (fun z => R z.1) (a, x) :=
    JetAt.comp_centered (f := Prod.fst) hr first_centered (.const _)
  have g : JetAt b 1 1 Prod.snd (a, x) :=
    JetAt.of_clm (L := ContinuousLinearMap.snd ℝ ℝ (Matrix I I ℝ)) (.const _) hx
  let mult := (LinearMap.mul ℝ (Matrix I I ℝ)).mkContinuous₂
    (Fintype.card I) (fun v w => (matrix_mul_bound v w).trans (mul_assoc ..).symm.le)
  have h := f.bilinear mult g (.const _)
  simpa only [one_mul] using! h

variable [DecidableEq I]

/-- Computing a linear evolution. We don't have to use Gronwall in
a long time interval: use a product of the short-interval evolutions.
Here `K t s` transports from `s` to `t`.

Uniform bounds at level `k` in the hypotheses. No bound assumed on
the initial time; can compute the coefficient at relative times
onwards.
-/
theorem Comp.flow (P : Plan) {k : ℕ} (hk : k ≤ P.stage)
    (R : Var (ℝ → Matrix I I ℝ)) (K : Var (ℝ → ℝ → Matrix I I ℝ)) {s t : Var ℝ}
    (duration : Comp P W (t - s)) (forward : Here W (s ≤ t))
    (diag : Here W (∀ a, K a a = 1))
    (mul : Here W (∀ a b c, a ≤ b → b ≤ c → K c a = K c b * K b a))
    (solve : Here W (∀ a b, a ≤ b → HasDerivAt (fun x => K x a) (R b * K b a) b))
    (reg : ∀ [Point], Active W → ∀ a : Hy ℝ, JetAt (Budget.level k) 1 1 R a)
    (bound : ∀ [Point], Active W → ∀ a b : Hy ℝ, Ev (a ≤ b) → ‖K b a‖ ≲[Budget.level k] 1)
    (rhs : ∀ ⦃U⦄, U ⊒[P] W → ∀ a : Var ℝ, Comp P U (a - s) → Here U (s ≤ a) → Comp P U (R a)) :
    Comp P W (K t s) := by
  have short {U} (e : U ⊒[P] W) (a b : Var ℝ)
      (ca : Comp P U (a - s)) (cb : Comp P U (b - s))
      (ab : Here U (s ≤ a ∧ a ≤ b ∧ b - a ≤ 1)) : Comp P U (K b a) := by
    have lo : Here U (∀ c ∈ uIcc a b, a ≤ c) := here_all by
      dsimp only at *; rw [Set.uIcc_of_le (¿ab).2.1]; exact fun c h => h.1
    refine ode_jet P hk (fun c => K c a) (fun z => R z.1 * z.2)
      (mat_one.congr (here_all ((¿(diag.mono e)) a).symm))
      ((cb.sub ca).congr (here_all by dsimp only; rw [sub_sub_sub_cancel_right])) ?_ ?_ ?_ ?_
    · exact fun z => .of_le ((ab.ev z).mono (fun h => sub_nonneg.mpr h.2.1))
        ((ab.ev z).mono (fun h => h.2.2))
    · exact here_all fun c hc => ((¿(solve.mono e)) a c ((¿lo) c hc)).hasDerivWithinAt
    · intro _ z c x hc hx
      have g := bound (z.up e) a c (filter_all _ => (¡(lo.ev z)) c ¡hc)
      apply matrix_field (reg (z.up e) c)
      have : Ev (‖x‖ ≤ ‖x - K c a‖ + ‖K c a‖) := .of_forall (norm_le_norm_sub_add ..)
      ugrow [this, hx, g]
    · intro V d c x cc cx hc _
      exact (rhs (d.trans e) c
        ((cc.add (ca.mono d)).congr (here_all sub_add_sub_cancel ..))
        (here_all le_trans (¿(ab.mono d)).1 ((¿(lo.mono d)) c ¿hc))).mat_mul cx
  obtain ⟨n, hn, bn⟩ := (duration.add .one).round_nat
    (here_all add_nonneg (sub_nonneg.mpr ¿forward) zero_le_one) 1 (by norm_num)
  have gap : Here W (0 < n ∧ (t - s) / n ≤ 1) := here_all by
    have p := (abs_lt.mp ¿bn).2
    have q := (¿forward)
    dsimp only at *
    have pn : 0 < (n : ℝ) := by linarith
    exact ⟨by exact_mod_cast pn, (div_le_one pn).mpr (by linarith)⟩
  let y : Var (ℕ → ℝ) := node s t n
  have m : Here W (Monotone y) := here_all node_mono ¿forward n
  have prod : Comp P W (K (y n) (y 0)) := by
    apply hn.mat_product (fun i j => K (y j) (y i)) (fun j => K (y (j + 1)) (y j))
    · exact here_all fun i _ => (¿diag) _
    · exact here_all fun j _ i h => (¿mul) _ _ _ ((¿m) h) ((¿m) (Nat.le_succ _))
    · intro _ z i j le _
      exact (bound z _ _ (filter_all _ => (¡(m.ev z)) ¡le)).mono
        ((Budget.level_mono hk).trans P.stage_le_poly)
    · intro U e i ci l
      refine short e _ _ ((duration.mono e).node_rel (hn.safe.mono e) ci.safe.run
        (here_all (¿l).le))
        ((duration.mono e).node_rel (hn.safe.mono e) (ci.safe.add .one).run l) ?_
      exact here_all ⟨(node_zero s t n).symm.trans_le ((¿(m.mono e)) (Nat.zero_le i)),
        (¿(m.mono e)) (Nat.le_succ _), (node_gap ..).trans_le (¿(gap.mono e)).2⟩
  exact prod.congr (here_all by
    dsimp only [y]; rw [node_zero, node_last _ _ (¿gap).1])

end Linear

variable [DecidableEq J]

/-- Recover a matrix from its image, given a moderately sized
left inverse (not assumed computable). -/
theorem Comp.of_mat_image {A : Var (Matrix I J ℝ)} {X : Var (Matrix J L ℝ)}
    (c : Comp P W A) (d : Comp P W (A * X))
    (inv : ∀ [Point], Active W → ∃ B : Hy (Matrix J I ℝ), Ev (B * A = 1) ∧ ‖B‖ ≲[P.poly] 1) :
    Comp P W X := by
  refine Comp.of_clipped_residual P .fixed .fixed ?_ (fun y => y) (fun y => A * y - A * X)
    (fun _ _ _ h => h)
    (fun _ e _ h => ((c.mono e).mat_mul h).sub (d.mono e))
    (fun _ _ h => h) ?_
  · intro _ z
    obtain ⟨B, e, b⟩ := inv z
    have : Ev (‖X‖ ≤ Fintype.card I * (‖B‖ * ‖A * X‖)) :=
      filter_all _ => by
        have h := matrix_mul_bound B (A * X)
        rwa [←Matrix.mul_assoc, ¡e, Matrix.one_mul] at h
    ugrow [this, b, d.bound_norm z]
  · intro _ z y _
    obtain ⟨B, e, b⟩ := inv z
    constructor
    · intro h
      simpa only [Matrix.mul_sub] using matrix_mul_small (c.bound_norm z) h
    · intro h
      have : Ev (‖B * (A * y - A * X)‖ = ‖y - X‖) :=
        filter_all _ => by
          rw [← Matrix.mul_sub, ←Matrix.mul_assoc, ¡e, Matrix.one_mul]
      ugrow [this, matrix_mul_small b h]

theorem Plan.decay (P : Plan) [Point] {c : Hy ℝ} (p : Ev (0 < c))
    (rate : 1 ≲[Budget.level P.stage] c) :
    Real.exp (-c * (P.base : ℝ) ^ 2) ≺[P.poly] 1 := by
  have big : Ev (1 ≤ c * (P.base : ℝ)) := by
    ugrow [P.huge_base.one_strict, P.huge_base.pos, p, rate, Budget.level_le_subpow P.stage P.base]
  have : Ev (0 ≤ Real.exp (-c * (P.base : ℝ) ^ 2) ∧
      Real.exp (-c * (P.base : ℝ) ^ 2) ≤ (P.D : ℝ)⁻¹) :=
    filter_all _ => ⟨(Real.exp_pos _).le, by
      rw [neg_mul, Real.exp_neg]
      apply inv_anti₀ (by unfold Model.D; positivity)
      calc
        (P.D : ℝ) ≤ Real.exp ((P.base : ℝ) * 1) := by
          rw [Model.D, Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul]
          gcongr
          exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
        _ ≤ _ := by
          rw [Real.exp_le_exp, sq, ←mul_assoc, mul_comm _ 1]
          exact mul_le_mul_of_nonneg_right ¡big (by positivity)⟩
  ugrow [this, P.strict_D]

/-- Recover the slow projection by sampling very far out.
The lift and projection undo each other on the slow fibers.
Assume the flow (from the specified start) approaches the
lift-projection product exponentially. -/
theorem Comp.slow_projection (P : Plan)
    (lift : Var (ℝ → Matrix I J ℝ))
    (proj : Var (ℝ → Matrix J I ℝ))
    (s : Var ℝ) (flow : Var (ℝ → Matrix I I ℝ))
    (split : Here W (∀ t, s ≤ t → proj t * lift t = 1))
    (bound : ∀ [Point], Active W → ∀ t : Hy ℝ, Ev (s ≤ t) → ‖proj t‖ ≲[P.poly] 1)
    (decay : ∀ [Point], Active W → ∃ c : Hy ℝ, Ev (0 < c) ∧ 1 ≲[Budget.level P.stage] c ∧
      ∀ t : Hy ℝ, Ev (s ≤ t) → ‖flow t - lift t * proj s‖ ≲[P.poly] Real.exp (-c * (t - s)))
    (cl : ∀ t : Var ℝ, Comp P W (t - s) → Here W (s ≤ t) → Comp P W (lift t))
    (cf : ∀ t : Var ℝ, Comp P W (t - s) → Here W (s ≤ t) → Comp P W (flow t)) :
    Comp P W (proj s) := by
  let t : Var ℝ := s + (P.base : ℝ) ^ 2
  have eq : Here W (t - s = (P.base : ℝ) ^ 2) := here_all add_sub_cancel_left ..
  have ct : Comp P W (t - s) := (Comp.base.pow 2).congr (here_all (¿eq).symm)
  have st : Here W (s ≤ t) := here_all le_add_of_nonneg_right (sq_nonneg _)
  refine (cl t ct st).of_mat_image ((cf t ct st).close ?_)
    (fun z => ⟨proj t, filter_all _ => (¡(split.ev z)) t ¡(st.ev z), bound z t (st.ev z)⟩)
  intro _ z
  obtain ⟨c, p, r, d⟩ := decay z
  have : Ev (‖lift t * proj s - flow t‖ = ‖flow t - lift t * proj s‖ ∧
      Real.exp (-c * (t - s)) = Real.exp (-c * (P.base : ℝ) ^ 2)) :=
    filter_all _ => ⟨norm_sub_rev .., congrArg (fun a => Real.exp (-c * a)) ¡(eq.ev z)⟩
  ugrow [this, d t (st.ev z), P.decay p r]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
