module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SobProd

/-!
# Sobolev product estimates

A sharp convolution estimate in frequency, applied to products
of periodic fields (including negative Sobolev orders). Includes
the tame high-low plus low-high bound. Part of the Fourier
foundations.

The proof is based on positive kernels and Cauchy-Schwarz on
suitable slices. Split according to the smallest of the three
frequencies; in each piece hold fixed one of the two larger ones
and check an ℓ² bound for the kernel, with weights absorbed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

/-! ## Positive trilinear kernels -/

variable {I J : Type} {c d r : ℝ}

theorem Schur.of_hs {m : J → I → ℝ} (hm : ∀ j i, 0 ≤ m j i) (hc : 0 ≤ c)
    (h : ∀ s t, ∑ j ∈ s, ∑ i ∈ t, m j i ^ 2 ≤ c ^ 2) :
    Schur m c := by
  refine ⟨hm, fun p q x y _ _ hx hy => le_of_sq_le_sq ?_ hc⟩
  have H := Finset.sum_mul_sq_le_sq_mul_sq (q ×ˢ p)
    (fun a => m a.1 a.2) (fun a => x a.2 * y a.1)
  simp only [Finset.sum_product, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum] at H
  exact H.trans ((mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (by positivity) hy).trans hx)).trans (h q p))

section
variable [AddCommGroup I] {m n : I → I → ℝ}

/-- Positive trilinear kernel on `(j-i, i, j)`, with ℓ² bound `c`. -/
structure Young (m : I → I → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  pos (j i) : 0 ≤ m j i
  schur {x : Arr I} {r} : Ball 1 x r → Schur (fun j i => m j i * ‖x (j-i)‖) (c*r)

namespace Young

theorem mono (h : Young m c) (hc : c ≤ d) : Young m d :=
  ⟨h.nonneg.trans hc, h.pos,
    fun hx => (h.schur hx).mono (mul_le_mul_of_nonneg_right hc hx.nonneg)⟩

theorem of_le (h : Young m c) (hn : ∀ j i, 0 ≤ n j i) (hm : ∀ j i, n j i ≤ m j i) :
    Young n c :=
  ⟨h.nonneg, hn,
    fun hx => (h.schur hx).of_le (fun j i => mul_nonneg (hn j i) (norm_nonneg _))
      (fun j i => mul_le_mul_of_nonneg_right (hm j i) (norm_nonneg _))⟩

theorem add (h : Young m c) (g : Young n d) : Young (fun j i => m j i + n j i) (c+d) :=
  ⟨add_nonneg h.nonneg g.nonneg, fun j i => add_nonneg (h.pos j i) (g.pos j i),
    fun hx => by simp_rw [add_mul]; exact (h.schur hx).add (g.schur hx)⟩

theorem max (h : Young m c) (g : Young n d) :
    Young (fun j i => max (m j i) (n j i)) (c+d) :=
  (h.add g).of_le (fun j i => le_sup_of_le_left (h.pos j i)) fun j i =>
    max_le (le_add_of_nonneg_right (g.pos j i)) (le_add_of_nonneg_left (h.pos j i))

theorem mul (h : Young m c) (hd : 0 ≤ d) : Young (fun j i => d * m j i) (d*c) :=
  ⟨mul_nonneg hd h.nonneg, fun j i => mul_nonneg hd (h.pos j i),
    fun hx => by simp_rw [mul_assoc]; exact (h.schur hx).mul hd⟩

theorem flip (h : Young m c) : Young (fun i j => m j i) c :=
  ⟨h.nonneg, fun i j => h.pos j i,
    fun hx => by simpa only [reindexOp_apply, neg_sub] using (h.schur (hx.reindex neg_injective)).flip⟩

theorem of_row (hm : ∀ j i, 0 ≤ m j i) (hc : 0 ≤ c)
    (h : ∀ j s, ∑ i ∈ s, m j i ^ 2 ≤ c ^ 2) :
    Young m c := by
  refine ⟨hc, hm, fun {x r} hx => ?_⟩
  rw [← Real.sqrt_sq hc, ← Real.sqrt_sq hx.nonneg]
  refine Schur.of_factor (fun j i => mul_nonneg (hm j i) (norm_nonneg _))
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fun _ _ => (mul_pow _ _ _).le)
    (sq_nonneg _) (sq_nonneg _) h fun i s => ?_
  simpa [reindexOp_apply] using (hx.reindex (sub_left_injective (b := i))).bound s

theorem of_col (hm : ∀ j i, 0 ≤ m j i) (hc : 0 ≤ c)
    (h : ∀ i s, ∑ j ∈ s, m j i ^ 2 ≤ c ^ 2) :
    Young m c :=
  (of_row (fun i j => hm j i) hc h).flip

theorem of_diff (hm : ∀ j i, 0 ≤ m j i) (hc : 0 ≤ c)
    (h : ∀ k s, ∑ i ∈ s, m (k+i) i ^ 2 ≤ c ^ 2) :
    Young m c := by
  classical
  refine ⟨hc, hm, fun {x r} hx =>
    Schur.of_hs (fun j i => mul_nonneg (hm j i) (norm_nonneg _)) (mul_nonneg hc hx.nonneg)
      fun s t => ?_⟩
  let u := (s ×ˢ t).image fun p => p.1 - p.2
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ t, ∑ k ∈ u, (m (k+i) i * ‖x k‖)^2 :=
      Finset.sum_le_sum fun i hi => by
        have sub : s.image (· - i) ⊆ u := Finset.image_subset_iff.mpr fun j hj =>
          Finset.mem_image.mpr ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, rfl⟩
        apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
        rw [Finset.sum_image sub_left_injective.injOn]
        simp
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simp_rw [mul_pow, ← Finset.sum_mul]
      refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k t) (sq_nonneg _)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa using hx.bound u) (sq_nonneg _)

variable {w v z : Wt I} {x : Arr I} {T : Op I I}

/-- Use a positive kernel as a majorant for the weighted matrix entries. -/
theorem testBd (h : Young m c) (hx : Ball v x r)
    (hT : ∀ j i, z j / (v (j-i) * w i) * ‖mat T j i‖ ≤ m j i * ‖x (j-i)‖) :
    TestBd w z T (c*r) := by
  refine .of_schur (h.schur hx.weight) fun j i => ?_
  have g := hT j i
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (v.pos _) (w.pos _))] at g
  rw [norm_weightOp]
  exact g.trans_eq (by ring)

theorem bd (h : Young m c) (hx : Ball v x r) (ht : ByRows w T)
    (hT : ∀ j i, z j / (v (j-i) * w i) * ‖mat T j i‖ ≤ m j i * ‖x (j-i)‖) :
    Bd w z T (c*r) :=
  .of_test ht (h.testBd hx hT)

end Young
end

/-! ## Sharp kernel bound -/

variable {n : ℕ} {a b s t u : ℝ}

/-- The frequency bracket. -/
private abbrev scale (p : Λ n) := brk (freq p)

private def low (a b : ℝ) (p q : Λ n) :=
  if scale p ≤ scale q then sob a p * sob b q else 0

private theorem low_nonneg (a b : ℝ) (p q : Λ n) : 0 ≤ low a b p q :=
  ite_nonneg (mul_nonneg (Wt.nonneg _ _) (Wt.nonneg _ _)) le_rfl

theorem sob_sq (s : ℝ) (k : Λ n) : sob s k ^ 2 = sob (s+s) k := by
  rw [sq, sob_add, Wt.mul_apply]

theorem sum_sob_sq_le (hs : s < -(n : ℝ) / 2) (S : Finset (Λ n)) :
    ∑ k ∈ S, sob s k ^ 2 ≤ radialC n (s+s) := by
  simp_rw [sob_sq]
  exact sum_sob_le (by linarith) _

private theorem low_endpoint (hab : a+b = -(n : ℝ) / 2) (hb : b < 0)
    (q : Λ n) (S : Finset (Λ n)) :
    ∑ p ∈ S, low a b p q ^ 2 ≤ radialC n (a+a) := by
  simp_rw [low, apply_ite (· ^ 2), zero_pow (by decide : 2 ≠ 0), ← Finset.sum_filter,
    mul_pow, sob_sq, ← Finset.sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (sum_sob_inside (by linarith) _ (brk_nonneg _) (fun _ h => (Finset.mem_filter.mp h).2))
    (Wt.nonneg _ _))
  rw [sob_apply, mul_assoc, ← Real.rpow_add (brk_pos _),
    show a+a+n+(b+b)=0 by linarith, Real.rpow_zero, mul_one]

private theorem low_col
    (h : (b ≤ 0 ∧ a+b < -(n : ℝ) / 2) ∨ (b < 0 ∧ a+b ≤ -(n : ℝ) / 2)) :
    ∃ C, 0 ≤ C ∧ ∀ (q : Λ n) S, ∑ p ∈ S, low a b p q ^ 2 ≤ C ^ 2 := by
  by_cases he : a+b = -(n : ℝ) / 2
  · have hb : b < 0 := h.elim (fun hn => (hn.2.ne he).elim) And.left
    exact ⟨_, Real.sqrt_nonneg _, fun q S =>
      (low_endpoint he hb q S).trans_eq (Real.sq_sqrt (radialC_nonneg _ _)).symm⟩
  · have hb : b ≤ 0 := h.elim And.left (fun g => g.1.le)
    have hab : a+b < -(n : ℝ) / 2 := h.elim And.right (fun g => g.2.lt_of_ne he)
    refine ⟨_, Real.sqrt_nonneg _, fun q S => le_trans ?_
      ((sum_sob_sq_le hab S).trans_eq (Real.sq_sqrt (radialC_nonneg _ _)).symm)⟩
    refine Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (low_nonneg _ _ _ _) ?_ _
    unfold low
    split
    next hp =>
      rw [sob_add, Wt.mul_apply]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (brk_pos _) hp hb) (Wt.nonneg _ _)
    next => exact Wt.nonneg _ _

private theorem young_low
    {f : Λ n → Λ n → Λ n} (hf : ∀ i, Function.Injective fun j => f j i)
    (h : (b ≤ 0 ∧ a+b < -(n : ℝ) / 2) ∨ (b < 0 ∧ a+b ≤ -(n : ℝ) / 2)) :
    ∃ C, Young (fun j i => low a b (f j i) i) C := by
  classical
  obtain ⟨C, hC, hh⟩ := low_col h
  exact ⟨C, .of_col (fun _ _ => low_nonneg _ _ _ _) hC fun i s => by
    simpa only [Finset.sum_image (hf i).injOn] using hh i (s.image fun j => f j i)⟩

private theorem low_min (a b c : ℝ) {p q k : Λ n}
    (hpq : scale p ≤ scale q) (hpk : scale p ≤ scale k)
    (hq : scale q ≤ scale p + scale k) (hk : scale k ≤ scale p + scale q) :
    sob a p * sob b q * sob c k ≤ 2 ^ |b| * low a (b+c) p k := by
  have h : sob b q ≤ 2 ^ |b| * sob b k :=
    rpow_le_mul_of_le (brk_pos _) (brk_pos _) (by linarith) (by linarith) _
  rw [low, ite_eq_left hpk, sob_add, Wt.mul_apply]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Wt.nonneg _ _))
    (Wt.nonneg _ _)).trans_eq (by ring)

private theorem scale_sum (q k : Λ n) :
    scale (q+k) ≤ scale q + scale k := by
  rw [scale, freq_add]
  exact brk_add_le _ _

private theorem scale_sub (p k : Λ n) :
    scale (p-k) ≤ scale p + scale k := by
  rw [scale, freq_sub]
  exact brk_sub_le _ _

private theorem three (a b c : ℝ) (p k : Λ n) :
    let q := p - k
    sob a p * sob b q * sob c k ≤
      max (2 ^ |b| * low a (b+c) p k)
        (max (2 ^ |a| * low b (a+c) q k)
             (2 ^ |b| * low c (b+a) k p)) := by
  intro q
  have hp : scale p ≤ scale q + scale k := by simpa [q] using scale_sum q k
  have hq : scale q ≤ scale p + scale k := scale_sub p k
  have hk : scale k ≤ scale p + scale q := by simpa [q] using scale_sub p q
  rcases le_total (min (scale p) (scale q)) (scale k) with h | h
  · rcases le_total (scale p) (scale q) with g | g
    · exact le_sup_of_le_left (low_min _ _ _ g (by rwa [min_eq_left g] at h) hq hk)
    · rw [min_eq_right g] at h
      rw [mul_comm (sob a p)]
      exact le_sup_of_le_right (le_sup_of_le_left (low_min _ _ _ g h hp (by rwa [add_comm])))
  · obtain ⟨g, h⟩ := le_min_iff.mp h
    rw [mul_comm, mul_comm (sob a p), ← mul_assoc]
    exact le_sup_of_le_right (le_sup_of_le_right (low_min _ _ _ h g
      (by rwa [add_comm]) (by rwa [add_comm])))

/-- The positive kernel bound underlying the Sobolev product estimate. -/
theorem SobProd.young (h : SobProd n s t u) :
    ∃ C, Young (fun p k : Λ n => sob u p / (sob s (p-k) * sob t k)) C := by
  obtain ⟨_, h₁⟩ := young_low (a := u) (b := -s + -t) (n := n)
    (f := fun p _ => p) (fun _ => Function.injective_id) (by
      rw [show u+(-s + -t) = -(s+t-u) by ring, neg_div, neg_lt_neg_iff, neg_le_neg_iff,
        ← neg_add, neg_nonpos, neg_neg_iff_pos]
      exact h.imp (fun g => ⟨g.1, g.2.2.2⟩) (fun g => ⟨g.1, g.2.2.2⟩))
  obtain ⟨_, h₂⟩ := young_low (a := -s) (b := u + -t) (n := n)
    (f := (· - ·)) (fun _ => sub_left_injective) (by
      rw [show -s+(u + -t) = -(s+t-u) by ring, neg_div, neg_lt_neg_iff, neg_le_neg_iff,
        ← sub_eq_add_neg, sub_nonpos, sub_neg]
      exact h.imp (fun g => g.2.2) (fun g => g.2.2))
  obtain ⟨_, h₃⟩ := young_low (a := -t) (b := -s + u) (n := n)
    (f := fun k _ => k) (fun _ => Function.injective_id) (by
      rw [show -t+(-s + u) = -(s+t-u) by ring, neg_div, neg_lt_neg_iff, neg_le_neg_iff,
        add_comm (-s), ← sub_eq_add_neg, sub_nonpos, sub_neg]
      exact h.imp (fun g => ⟨g.2.1, g.2.2.2⟩) (fun g => ⟨g.2.1, g.2.2.2⟩))
  have nn (v : ℝ) : 0 ≤ (2 : ℝ) ^ |v| := by positivity
  have H := (h₁.mul (nn (-s))).max ((h₂.mul (nn u)).max (h₃.flip.mul (nn (-s))))
  refine ⟨_, H.of_le (fun _ _ => div_nonneg (Wt.nonneg _ _)
    (mul_nonneg (Wt.nonneg _ _) (Wt.nonneg _ _))) fun p k => ?_⟩
  refine le_trans ?_ (three _ _ _ p k)
  rw [sob_neg, sob_neg, Wt.inv_apply, Wt.inv_apply, div_eq_mul_inv, mul_inv, ← mul_assoc]

/-! ### Simpler rapid kernels -/

namespace Young

theorem sob_in (hs : s < -(n : ℝ) / 2) :
    Young (fun (_ i : Λ n) => sob s i) √(radialC n (s+s)) :=
  of_row (fun _ _ => Wt.nonneg _ _) (Real.sqrt_nonneg _) fun _ S =>
    (sum_sob_sq_le hs S).trans_eq (Real.sq_sqrt (radialC_nonneg _ _)).symm

theorem sob_out (hs : s < -(n : ℝ) / 2) :
    Young (fun (j _ : Λ n) => sob s j) √(radialC n (s+s)) :=
  (sob_in hs).flip

theorem sob_diff (hs : s < -(n : ℝ) / 2) :
    Young (fun (j i : Λ n) => sob s (j-i)) √(radialC n (s+s)) := by
  refine of_col (fun _ _ => Wt.nonneg _ _) (Real.sqrt_nonneg _) fun i S => ?_
  rw [Real.sq_sqrt (radialC_nonneg _ _)]
  simpa only [Finset.sum_image sub_left_injective.injOn] using sum_sob_sq_le hs (S.image (· - i))

end Young

/-! ## Convolution -/

namespace SobProd

theorem bd_dom (h : SobProd n s t u) :
    ∃ C, 0 ≤ C ∧ ∀ {x : Arr (Λ n)} {r} {T : Op (Λ n) (Λ n)} {A},
      Ball (sob s) x r → 0 ≤ A → ByRows (sob t) T →
      (∀ p k, ‖mat T p k‖ ≤ A * ‖x (p-k)‖) →
      Bd (sob t) (sob u) T (A*C*r) := by
  obtain ⟨C, hC⟩ := h.young
  refine ⟨C, hC.nonneg, fun hx hA ht hT => (hC.mul hA).bd hx ht fun p k => ?_⟩
  exact (mul_le_mul_of_nonneg_left (hT p k) (hC.pos p k)).trans_eq (by ring)

theorem bd_convOp (h : SobProd n s t u) :
    ∃ C, 0 ≤ C ∧ ∀ {x : Arr (Λ n)} {r}, Ball (sob s) x r →
      Bd (sob t) (sob u) (convOp x) (C*r) := by
  obtain ⟨C, hC⟩ := h.young
  exact ⟨C, hC.nonneg, fun hx => hC.bd hx (produces_convOp _).byRows
    fun p k => by rw [mat_convOp]⟩

/-- Upgrade a product estimate by distributing an extra (subadditive
up to constant) weight to the two inputs. We use the identity
`w(p) = M(p,k) (w(p-k) + w(k))` with bounded `M`. -/
theorem conv_weight (h : SobProd n s t u) :
    ∃ C, 0 ≤ C ∧ ∀ {w : Wt (Λ n)} {c} {x y : Arr (Λ n)} {a b A B},
      0 ≤ c → (∀ q k, w (q+k) ≤ c * (w q + w k)) →
      Ball (sob s) x a → Ball (sob s * w) x A →
      Ball (sob t) y b → Ball (sob t * w) y B →
      Ball (sob u * w) (convOp x y) (c*C * (A*b + a*B)) := by
  obtain ⟨C, hC, H⟩ := h.bd_dom
  refine ⟨C, hC, fun {w c x y _ _ _ _} hc hw hx hx' hy hy' => ?_⟩
  let m p k := w p / (w (p-k) + w k)
  have pos p k := add_pos (w.pos (p-k)) (w.pos k)
  let T (z : Arr (Λ n)) := scalarK (fun p k => m p k * z (p-k))
  have id : weightOp w ∘ₗ convOp x = T (weightOp w x) + T x ∘ₗ weightOp w := by
    rw [convOp_eq]
    change diagOp _ ∘ₗ scalarK _ = scalarK _ + scalarK _ ∘ₗ diagOp _
    rw [diagOp_comp_scalarK, scalarK_comp_diagOp, ← map_add]
    refine congrArg scalarK (funext fun p => funext fun k => ?_)
    have eq : w p = m p k * (w (p-k) + w k) :=
      (div_mul_cancel₀ _ (pos p k).ne').symm
    rw [Pi.add_apply, Pi.add_apply, weightOp_apply, eq]
    push_cast
    ring
  have bd {z : Arr (Λ n)} {r} (hz : Ball (sob s) z r) :
      Bd (sob t) (sob u) (T z) (c*C*r) := by
    refine H hz hc (produces_scalarK _).byRows fun p k => ?_
    have hm : 0 ≤ m p k := div_nonneg (w.nonneg _) (pos p k).le
    have hm' : m p k ≤ c := (div_le_iff₀ (pos p k)).mpr (by simpa using hw (p-k) k)
    rw [mat_scalarK, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
    exact mul_le_mul_of_nonneg_right hm' (norm_nonneg _)
  rw [← ball_weightOp_iff, ← LinearMap.comp_apply, id, LinearMap.add_apply,
    mul_add, ← mul_assoc, ← mul_assoc (c*C)]
  exact ((bd (ball_weightOp_iff.mpr hx')).ap hy).add ((bd hx).ap (ball_weightOp_iff.mpr hy'))

end SobProd

theorem sob_at_add_le (hd : 0 ≤ d) (q k : Λ n) :
    sob d (q+k) ≤ 2 ^ d * (sob d q + sob d k) := by
  wlog h : scale q ≤ scale k generalizing q k
  · rw [add_comm, add_comm (sob d q)]
    exact this k q (le_of_not_ge h)
  calc
    _ ≤ (2 * scale k) ^ d := Real.rpow_le_rpow (brk_nonneg _)
      ((scale_sum _ _).trans (by linarith)) hd
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (brk_nonneg _)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Wt.nonneg _ _)) (by positivity)

theorem SobProd.conv_tame (h : SobProd n s t u) (hd : 0 ≤ d) :
    ∃ C, 0 ≤ C ∧ ∀ {x y : Arr (Λ n)} {a b A B},
      Ball (sob s) x a → Ball (sob (s+d)) x A →
      Ball (sob t) y b → Ball (sob (t+d)) y B →
      Ball (sob (u+d)) (convOp x y) (C * (A*b + a*B)) := by
  obtain ⟨C, hC, H⟩ := h.conv_weight
  simp_rw [sob_add]
  exact ⟨_, mul_nonneg (by positivity) hC, H (by positivity) (sob_at_add_le hd)⟩

/-! ## Multiplication operators -/

namespace SobProd

theorem bd_mulOp (h : SobProd n s t u) :
    ∃ C, 0 ≤ C ∧ ∀ {f : V n → ℂ} {r}, TorBall (sob s) f r →
      Bd (sob t) (sob u) (mulOp f) (C*r) := by
  obtain ⟨C, hC, H⟩ := h.bd_convOp
  exact ⟨C*2, by positivity, fun hf => by rw [mul_assoc]; exact H hf.analyze_ball⟩

open scoped Matrix.Norms.Elementwise in
theorem bd_vmulOp (h : SobProd n s t u) (I J : Type) [Fintype I] [Fintype J] :
    ∃ C, 0 ≤ C ∧ ∀ {f : V n → Matrix J I ℂ} {r}, TorBall (sob s) f r →
      Bd (vsob t) (vsob u) (vmulOp f) (C*r) := by
  obtain ⟨C, hC, H⟩ := h.bd_mulOp
  refine ⟨∑ _j : J, ∑ _i : I, C, by positivity, fun hf => ?_⟩
  simp_rw [Finset.sum_mul]
  exact .of_entry fun j i => by rw [entry_vmulOp]; exact H (hf.mat_apply j i)

end SobProd

/-! ## Physical product estimates -/

open scoped FastInstances FastInstances.Normed

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem rayAnalyze_smul {f : V n → ℝ} {g : V n → E}
    (hf : Continuous f) (hg : Continuous g) (L : E →L[ℝ] ℝ) :
    rayAnalyze L (fun x => f x • g x) =
      convOp (analyze fun x => ↑(f x)) (rayAnalyze L g) := by
  rw [rayAnalyze_def, rayAnalyze_def, ← mulOp_eq,
    mulOp_analyze (memLp_tvol (by fun_prop) _) (memLp_tvol (by fun_prop) _)]
  exact congrArg analyze (funext fun x => by simp)

theorem SobProd.tor_smul_tame (h : SobProd n s t u) (hd : 0 ≤ d) :
    ∃ C, 0 ≤ C ∧ ∀ {f : V n → ℝ} {g : V n → E} {a b A B},
      TorBall (sob s) f a → TorBall (sob (s+d)) f A →
      TorBall (sob t) g b → TorBall (sob (t+d)) g B →
      TorBall (sob (u+d)) (fun x => f x • g x) (C * (A*b + a*B)) := by
  obtain ⟨C, hC, H⟩ := h.conv_tame hd
  exact ⟨C, hC, fun hf hf' hg hg' =>
    .of_test (fun x k => by rw [hf.per, hg.per]) (hf.continuous.smul hg.continuous)
      fun L hL => by
        rw [rayAnalyze_smul hf.continuous hg.continuous]
        exact H hf.analyze_real hf'.analyze_real (hg.test hL) (hg'.test hL)⟩

variable [FiniteDimensional ℝ E]

/-- Tame bilinear estimate with additional `d` derivatives. -/
theorem SobProd.tor_bilin_extra (h : SobProd n s t u) (hd : 0 ≤ d) :
    ∃ C, 0 ≤ C ∧ ∀ (L : E →L[ℝ] F →L[ℝ] G) {f : V n → E} {g : V n → F} {a b A B},
      TorBall (sob s) f a → TorBall (sob (s+d)) f A →
      TorBall (sob t) g b → TorBall (sob (t+d)) g B →
      TorBall (sob (u+d)) (fun x => L (f x) (g x)) (C * ‖L‖ * (A*b + a*B)) := by
  obtain ⟨C, hC, H⟩ := h.tor_smul_tame (E := G) hd
  refine ⟨frameCost E * C, mul_nonneg (frameCost_nonneg _) hC, ?_⟩
  intro L f g a b A B hf hf' hg hg'
  let e := Module.finBasis ℝ E
  let v i := (e.coord i).toContinuousLinearMap
  have id : (fun x => L (f x) (g x)) = ∑ i, fun x => v i (f x) • L (e i) (g x) := by
    funext x
    conv => lhs; rw [← e.sum_repr (f x)]
    simp only [map_sum, map_smul, Finset.sum_apply, sum_apply, smul_apply]
    rfl
  rw [id, show frameCost E = ∑ i, ‖e i‖ * ‖v i‖ from rfl]
  simp_rw [Finset.sum_mul]
  refine .sum fun i _ => ?_
  have aux {w r} (hg : TorBall w g r) :
      TorBall w (fun x => L (e i) (g x)) (‖L‖ * ‖e i‖ * r) :=
    (hg.clm _).mono (mul_le_mul_of_nonneg_right (L.le_opNorm _) hg.nonneg)
  exact (H (hf.clm _) (hf'.clm _) (aux hg) (aux hg')).mono (le_of_eq (by ring))

/-- Sharp bilinear estimate for periodic fields. -/
theorem SobProd.tor_bilin (h : SobProd n s t u) (L : E →L[ℝ] F →L[ℝ] G) :
    ∃ C, 0 ≤ C ∧ ∀ {f : V n → E} {g : V n → F} {a b},
      TorBall (sob s) f a → TorBall (sob t) g b →
      TorBall (sob u) (fun x => L (f x) (g x)) (C * (a*b)) := by
  obtain ⟨C, hC, H⟩ := h.tor_bilin_extra (E := E) (F := F) (G := G) (d := 0) le_rfl
  simp only [add_zero] at H
  exact ⟨C * ‖L‖ * 2, by positivity, fun hf hg => by
    rw [mul_assoc, two_mul]; exact H L hf hf hg hg⟩

theorem SobProd.tor_bilin_tame (hr : (n : ℝ) / 2 < r) (hs : r ≤ s) (L : E →L[ℝ] F →L[ℝ] G) :
    ∃ C, 0 ≤ C ∧ ∀ {f : V n → E} {g : V n → F} {a b A B},
      TorBall (sob r) f a → TorBall (sob s) f A →
      TorBall (sob r) g b → TorBall (sob s) g B →
      TorBall (sob s) (fun x => L (f x) (g x)) (C * (A*b + a*B)) := by
  obtain ⟨C, hC, H⟩ := (SobProd.self hr).tor_bilin_extra (E := E) (F := F) (G := G) (sub_nonneg.mpr hs)
  rw [add_sub_cancel] at H
  exact ⟨_, mul_nonneg hC (norm_nonneg _), H L⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
