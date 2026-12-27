module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Mode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Square

/-!
# Critical-mode frame at arbitrarily large irrational radii

The frequency probes prove that the images of the two anchors are linearly
independent in the vertical cokernel. Since it has dimension two, they form
an edge basis.
`Post.beam_eventually` controls the coordinates of their twists, yielding
the determinant estimate in `North.hasMode`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase

open Common Common.Hodge CY CY.S Band Filter Topology IsUltrametricDist

variable {p : Nat.Primes}
variable {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]

namespace Post
variable {V : CRep ℚ_[p] (Gp p)} {v : Coord V}
  (P : Post v) {s : Step p} {w : F} (o : Spot P.D P.k s w)

def probe (i : v.ι) : Box F (v.D (core p)) →L[F] F :=
  let eval : P.low →L[ℚ_[p]] F := ⟨o.f.toLinearMap, o.continuous⟩
  Box.extend p (∑ j ∈ Finset.range s.m, (1+w)^j •
    eval.comp ((P.test s i).comp (v.gal (gamma p ^ j))))

lemma probe_val (i a x) :
    P.probe o i (Box.tmul a x) =
      a * ∑ j ∈ Finset.range s.m, (1+w)^j * o.f (P.test s i (v.gal (gamma p ^ j) x)) := by
  rw [probe]
  simp only [Box.extend_tmul, sum_apply]
  rfl


lemma probe_echo {j t x} (h : P.Echo s j t x) (i) :
    P.probe o i (Box.tmul 1 x) = if i=j then o.scalar ^ t else 0 := by
  rw [probe_val, one_mul, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (show 0<s.m from pow_pos p.2.pos _))]
  · rw [pow_zero, pow_zero, one_mul, CY.gal_one, P.test_zero s h]
    split
    · exact map_pow ..
    · exact map_zero _
  · intro l hl ne
    rw [P.test_off s h _ _ (Finset.mem_range.mp hl) ne, map_zero, mul_zero]

lemma probe_v (i a x) :
    P.probe o i (v.v w _ (Box.tmul a x)) =
      a * ((1+w)^s.m * o.f (P.test s i (v.gal s.σ x)) - o.f (P.test s i x)) := by
  rw [Coord.v, _root_.sub_apply, smul_apply, Box.right_tmul,
    ContinuousLinearMap.id_apply, map_sub, map_smul, smul_eq_mul,
    probe_val, probe_val, mul_left_comm, ← mul_sub]
  let g (j) := (1+w)^j * o.f (P.test s i (v.gal (gamma p ^ j) x))
  have h0 : o.f (P.test s i x) = g 0 := by simp [g, CY.gal_one]
  congr 1
  conv_rhs => rw [h0]
  change _ = g s.m - g 0
  rw [← Finset.sum_range_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  rw [pow_succ', pow_succ, CY.gal_mul, mul_assoc]

def Quiet (δ : ℝ) (s : Step p) :=
  ∀ i x, ‖P.test s i (v.gal s.σ x) - P.gust s * P.test s i x‖ ≤ δ * ‖x‖

lemma soft {δ : ℝ} (h : 0 ≤ δ) (q : P.Quiet δ s) (i) :
    ∀ x, ‖P.probe o i (v.v w _ x)‖ ≤ δ * ‖x‖ := by
  have n : ‖(1+w)^s.m‖ = 1 := by rw [norm_pow, weight_unit _ o.small, one_pow]
  have ne : (1+w)^s.m ≠ 0 := norm_ne_zero_iff.mp (by rw [n]; simp)
  apply Box.norm_le (f:=fun x => P.probe o i (v.v w _ x)) (by fun_prop) (by simp) h
  intro a x
  rw [probe_v, norm_mul, mul_left_comm δ]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
  have r := q i x
  rw [← o.norm, map_sub, map_mul,
    show o.f (P.gust s) = _ from o.resonance] at r
  refine le_trans (le_of_eq ?_) r
  symm
  rw [← one_mul ‖_‖, ← n, ← norm_mul, mul_sub, mul_inv_cancel_left₀ ne]

variable {δ ε : ℝ}

/-- Control on a relation between anchors and a bounded vector `z`.
`r` will be the spectral size of `z` as read by the probe family. -/
lemma estimate (h : 0 ≤ δ) (q : P.Quiet δ s)
    (coercive : ∀ x, ‖x‖ ≤ 2 * ‖v.v w (core p) x‖)
    (e : 0 ≤ ε) (e' : ε < 1)
    (a : v.ι → F) (z : Box F (v.D (core p))) {r : ℝ} (r0 : 0 ≤ r)
    (rel : ∑ j, a j • v.qv w _ (Box.tmul 1 (P.anchor s j)) = v.qv w _ z)
    (hδ : δ * 2 * (11/10) ≤ ε)
    (hz : δ * 2 * ‖z‖ ≤ ε * r)
    (scale : ∀ i, ‖P.probe o i z‖ ≤ r)
    (i) :
    ‖a i - P.probe o i z‖ ≤ ε * r := by
  let y := ∑ j, a j • Box.tmul (1 : F) (P.anchor s j)
  obtain ⟨x, hx⟩ := (v.qv_eq_zero (x:=y-z) w).mp (by
    rw [map_sub, sub_eq_zero]; simpa [y])
  have py (i) : P.probe o i y = a i := by
    simp [y, P.probe_echo o (P.echo s _)]
  have ny : ‖y‖ ≤ 11/10 * ‖a‖ := by
    rw [mul_comm]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun j _ => ?_)
    rw [norm_smul]
    refine mul_le_mul (norm_le_pi_norm ..)
      ((Box.norm_tmul_le ..).trans ?_) (norm_nonneg _) (norm_nonneg _)
    rw [norm_one, one_mul]
    exact P.anchor_le ..
  have err (i) : ‖a i - P.probe o i z‖ ≤ max (ε * r) (ε * ‖a‖) := by
    rw [← py, ← map_sub, ← hx]
    refine (P.soft o h q ..).trans ((mul_le_mul_of_nonneg_left (coercive x) h).trans ?_)
    rw [hx, ← mul_assoc]
    have hn : ‖y-z‖ ≤ max ‖z‖ (11/10 * ‖a‖) := by
      rw [norm_sub_rev]
      exact (norm_diff_le ..).trans (max_le_max le_rfl ny)
    rcases le_max_iff.mp hn with g | g
    · exact le_max_of_le_left ((mul_le_mul_of_nonneg_left g (by positivity)).trans hz)
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left g (by positivity)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)))
  have a_le : ‖a‖ ≤ r := by
    apply CY.tiny r0 e'
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left r0)).mpr fun j => ?_
    rw [← sub_add_cancel (a j) (P.probe o j z)]
    exact (norm_add_le_max ..).trans (max_le ((err j).trans
      (max_le_max (mul_le_of_le_one_left r0 e'.le) le_rfl)) (le_max_of_le_left (scale j)))
  exact (err i).trans (max_le le_rfl (mul_le_mul_of_nonneg_left a_le e))

structure Beam {w : F} {s : Step p} (o : Spot P.D P.k s w)
    (T : Finset ℕ) (ε : ℝ) : Prop where
  ind : LinearIndependent F (fun j => v.qv w (core p) (Box.tmul 1 (P.anchor s j)))
  approx {t : ℕ} (ht : t ∈ T)
      (j) {x} (h : P.Echo s j t x) (a : v.ι → F)
      (rel : ∑ i, a i • v.qv w _ (Box.tmul 1 (P.anchor s i)) = v.qv w _ (Box.tmul 1 x))
      (i) :
    ‖a i - (if i=j then o.scalar ^ t else 0)‖ ≤ ε * ‖o.scalar ^ t‖

lemma beam {T : Finset ℕ}
    (h : 0 ≤ δ) (q : P.Quiet δ s)
    (coercive : ∀ x, ‖x‖ ≤ 2 * ‖v.v w (core p) x‖)
    (e : 0 ≤ ε) (e' : ε < 1)
    (hδ : δ * 2 * (11/10) ≤ ε)
    (ht : ∀ t ∈ T, δ * 2 * cap p t ≤ ε * P.D.size ^ t) :
    P.Beam o T ε := by
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro a rel i
    simpa using P.estimate o h q coercive e e' a 0 le_rfl (by simpa)
      hδ (by simp) (by simp) i
  · intro t hT j x hx a rel i
    rw [← P.probe_echo o hx]
    refine P.estimate o h q coercive e e' a _ (norm_nonneg _) rel hδ ?_ ?_ i
    · rw [norm_pow, o.norm_scalar]
      refine le_trans ?_ (ht t hT)
      refine mul_le_mul_of_nonneg_left ((Box.norm_tmul_le ..).trans ?_) (by positivity)
      rw [norm_one, one_mul]; exact P.echo_le s hx
    · intro i
      rw [P.probe_echo o hx]
      split <;> simp

lemma beam_eventually [IsModuleTopology ℚ_[p] V] (T : Finset ℕ)
    (e : 0 < ε) (e' : ε < 1) :
    ∀ᶠ n in atTop, ∀ (s : Step p), s.t = n →
      ∀ {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
        [IsUltrametricDist K] [CompleteSpace K] (w : K)
        (o : Spot P.D P.k s w),
        (∀ x, ‖x‖ ≤ 2 * ‖v.v w (core p) x‖) →
        P.Beam o T ε := by
  have small (c : ℝ) {r : ℝ} (h : 0 < r) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * 2 * c ≤ r :=
    ((continuous_id.mul continuous_const).mul continuous_const).continuousWithinAt.eventually
      (ge_mem_nhds (by simpa))
  have sm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ T,
      δ * 2 * cap p t ≤ ε * P.D.size ^ t :=
    (eventually_all_finset T).mpr fun t _ => small _ (mul_pos e (pow_pos P.D.size_pos t))
  obtain ⟨δ, h₁, h₂, h₃⟩ := ((eventually_mem_nhdsWithin).and ((small (11/10) e).and sm)).exists
  filter_upwards [P.test_almost (show 0 < δ from h₁)] with n h s hs K _ _ _ _ w o hv
  exact P.beam o (le_of_lt h₁) (h s hs) hv e.le e' h₂ h₃
end Post

/-! ## The edge basis -/

section
variable {E : Type} [NormedField E] [IsUltrametricDist E] {ε : ℝ} {x y : E}

private lemma power (h : Near ε x y) (e : 0 ≤ ε) (n : ℕ) : Near ε (x^n) (y^n) := by
  induction n with
  | zero => simpa using Near.refl e (1 : E)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

private lemma determinant (M : Matrix (Fin 2) (Fin 2) E) (e : 0 ≤ ε) (e' : ε < 1)
    (h : ∀ i j, ‖M i j - if i=j then x else 0‖ ≤ ε * ‖x‖) :
    Near ε M.det (x ^ 2) := by
  have diag (i) : Near ε (M i i) x := Near.of_bound e' (by simpa using h i i)
  have small : ‖M 0 1 * M 1 0‖ ≤ ε * ‖x*x‖ := by
    rw [norm_mul, norm_mul, ← mul_assoc]
    have l : ‖M 0 1‖ ≤ ε * ‖x‖ := by simpa using h 0 1
    have r : ‖M 1 0‖ ≤ ε * ‖x‖ := by simpa using h 1 0
    gcongr
    exact r.trans (mul_le_of_le_one_left (norm_nonneg _) e'.le)
  rw [Matrix.det_fin_two, sq]
  apply Near.of_bound e'
  rw [sub_right_comm]
  exact (CY.norm_diff_le ..).trans (max_le ((diag 0).mul (diag 1)).bound small)
end

variable {V : Hue p} (P : Post V.c)

private def Lit (V : Hue p) (w : F) : Prop :=
  V.Bright w ∧ ∀ x, ‖x‖ ≤ 2 * ‖V.c.v w (core p) x‖

private lemma shift_top (k : ℕ) : Tendsto (fun n => k+n) atTop atTop := by
  simpa only [add_comm k] using tendsto_add_atTop_nat k

private lemma lit_eventually :
    ∀ᶠ n in atTop, ∀ {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
      [IsUltrametricDist F] [CompleteSpace F] (w : F), ‖w‖ = P.D.rad (P.k+n) → Lit V w := by
  filter_upwards [(shift_top P.k).eventually
    (safe_outside_eventually P.D.left P.D.right P.good.integral
      (show 1<(11/10:ℝ) by norm_num) (by norm_num))] with n h F _ _ _ _ w hw
  have h := h F w hw
  have le (x) : ‖x‖ ≤ 2 * ‖V.c.v w (core p) x‖ := by
    have aux {J} (e : J ≤ core p) (side : J.hi < P.D.r ∨ P.D.r < J.lo) :
        ‖down e x‖ ≤ 2 * ‖V.c.v w (core p) x‖ := by
      refine ((h J e side).2 _).trans ?_
      rw [← down_v]
      exact mul_le_mul (by norm_num) (down_le ..) (norm_nonneg _) (by norm_num)
    exact ends_test x (aux _ (Or.inl P.D.left)) (aux _ (Or.inr P.D.right))
  refine ⟨⟨?_, (h _ (core p).pt_lo (Or.inl P.D.left)).1⟩, le⟩
  rw [injective_iff_map_eq_zero]
  intro x e
  simpa [e] using le x

open Module
open scoped BSD.ModuleTop

private lemma rank (hc : V.c.Integral) {w : F} (hw : ‖w‖ < 1) (hb : V.Bright w) :
    finrank F (V.Vert w) = Fintype.card (Fin 2) := by
  obtain ⟨I, ⟨X⟩, h⟩ := V.c.candle hc isUnit_one hw
  let e := LinearEquiv.ofBijective _ (V.c.proj_bijective hb.bij 1)
  have l := (X.finrank_eq_charge (V.c.cube_pure' hb.inj hb.bij 1)).trans h
  rw [finrank_eq_card_basis V.b] at l
  exact e.symm.finrank_eq.trans (by exact_mod_cast l)

private lemma clear {s : Step p} {w : F} (hb : V.Bright w)
    (o : Spot P.D P.k s w)
    (T : Finset ℕ) (ε : ℝ) (e : 0 < ε) (e' : ε < 1)
    (h : 2 * ‖jump s‖ ≤ ε * P.D.size)
    (b : P.Beam o T ε) :
    Nonempty (V.Clear (P.anchor s) T (s.k P.k) ε w) := by
  let v : Fin 2 → V.Vert w := fun i => V.send w (P.anchor s i)
  have i : LinearIndependent F v := b.ind
  let edge := Basis.mk i (i.span_eq_top_of_card_eq_finrank
    (rank P.good.integral o.small hb).symm).ge
  have val : ⇑edge = v := Basis.coe_mk ..
  refine ⟨⟨hb, edge, congrFun val, o.big h e.le, ?_⟩⟩
  intro t ht x hx
  have l := power (o.close (h.trans (mul_le_of_le_one_right e.le P.D.size_lt.le))) e.le (2*t)
  rw [pow_mul, pow_mul, neg_sq, ← pow_mul, ← pow_mul] at l
  refine Near.trans ?_ l
  rw [mul_comm, pow_mul, Basis.det_apply]
  apply determinant _ e.le e'
  intro i j
  rw [Basis.toMatrix_apply]
  let z := V.send w (x j)
  refine b.approx ht j (hx j) (fun i => edge.repr z i) ?_ i
  change ∑ i : Fin 2, edge.repr z i • v i = z
  rw [← val, Basis.sum_repr]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.hasMode (p : Nat.Primes) : HasMode p := by
  intro V hc T _ ε r e e' hr
  obtain ⟨P⟩ := Post.exists_post hc
  have u : ∀ᶠ n in atTop, r < P.D.rad (P.k+n) :=
    ((tendsto_rad p P.D.r).comp (shift_top P.k)).eventually (lt_mem_nhds hr)
  obtain ⟨n, hn, l, j, b, lit⟩ :=
    ((eventually_gt_atTop 0).and (u.and ((jump_small p (half_pos (mul_pos e P.D.size_pos))).and
      ((P.beam_eventually T e e').and (lit_eventually P))))).exists
  obtain ⟨s, rfl⟩ := Step.exists_step p n hn
  refine ⟨_, l, Ready.rad_lt_one .., P.D.solo _, s.k P.k, P.anchor s, ?_⟩
  intro F _ _ _ _ w hw
  obtain ⟨o⟩ := Spot.exists_spot (s:=s) P.ready hw
  have h := lit w hw
  exact clear P h.1 o T ε e e' (by linarith [j s rfl]) (b s rfl w o h.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase
