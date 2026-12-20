module
public import OAI.NumberTheory.BSD.C09.Spread.Defs
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Spread.Phase

/-!
# Thin transfers

For the generality of the exit estimate and partially expanded limits,
we prove convergence for transfers with asymptotic mass tests (and
arbitrary finite index type varying along the filter).
Here we define this statement and derive both expansion limits from it.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C09.Sprinkle

open Filter Sum Function QHerm

variable {ι κ α : Type} [Fintype κ]

/-- Weight squares converge against every test on labels, while weights
are strictly positive and vanish uniformly. -/
structure Thin {η : α → Type} [∀ i, Fintype (η i)] (l : Filter α)
    (f : ∀ i, η i → κ) (w : ∀ i, η i → ℝ) (v : κ → ℝ) : Prop where
  nonneg : ∀ b, 0 ≤ v b
  tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, 0 < w i x ∧ w i x ≤ ε
  test (c : κ → ℝ) :
    Tendsto (fun i => ∑ x, w i x ^ 2 * c (f i x)) l (𝓝 (∑ b, v b ^ 2 * c b))

class ThinLimit (N : Numerics) : Prop where
  tendsto (N) {ι κ α : Type} [Fintype ι] [Fintype κ] (P : WGraph ι)
    {η : α → Type} [∀ i, Fintype (η i)] {l : Filter α}
    {f : ∀ i, η i → κ} {w : ∀ i, η i → ℝ} {v : κ → ℝ}
    (thin : Thin l f w v)
    {D : α → QHerm (ι ⊕ κ)} {D₀} (hD : Tendsto D l (𝓝 D₀)) :
    Tendsto (fun i => N.V (P.join 0) ((D i).transfer (f i) (w i) (fun _ => (N.a : ℝ)⁻¹)))
      l (𝓝 (N.mixedV P (D₀.transfer id v 1)))

variable {l : Filter α} {n : α → ℕ}

def unif (n : ℕ) : ℝ := 1 / Real.sqrt n

theorem sq_unif (m : ℕ) : unif m ^ 2 = (m : ℝ)⁻¹ := by
  rw [unif, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem tiny_unif (hn : Tendsto n l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, 0 < unif (n i) ∧ unif (n i) ≤ ε := by
  have h : Tendsto unif atTop (𝓝 0) := by
    unfold unif
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [hn.eventually (eventually_gt_atTop 0), (h.comp hn).eventually_le_const hε]
    with i hi hx using ⟨by unfold unif; positivity, hx⟩

private theorem test_unif {m : ℕ} (hm : 0 < m) (c : κ → ℝ) :
    ∑ x : κ × Fin m, unif m ^ 2 * c x.1 = ∑ x, c x := by
  simp [Fintype.sum_prod_type, sq_unif, hm.ne']

theorem thin_unif (hn : Tendsto n l atTop) :
    Thin l (fun i (x : κ × Fin (n i)) => x.1) (fun i _ => unif (n i)) 1 where
  nonneg := by simp
  tiny _ hε := (tiny_unif hn hε).mono fun _ h _ => h
  test c := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [test_unif hi]
    simp

variable (N : Numerics) [ThinLimit N]

theorem tendsto_expand [Fintype ι] (P : WGraph ι)
    {D : α → QHerm (ι ⊕ κ)} {D₀}
    (hD : Tendsto D l (𝓝 D₀)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => N.V (P.join 0) ((D i).expand N.a (n i)))
      l (𝓝 (N.mixedV P D₀)) := by
  simpa only [transfer_id, expand, unif] using ThinLimit.tendsto N P (thin_unif hn) hD

section Mixed

variable {η σ : Type}

def label (f : η → κ) (g : σ → κ) (n m : ℕ) :
    (η × Fin n) ⊕ (σ × Fin m) → κ :=
  Sum.elim (f ∘ Prod.fst) (g ∘ Prod.fst)

def twoUnif (n m : ℕ) : (η × Fin n) ⊕ (σ × Fin m) → ℝ :=
  Sum.elim (fun _ => unif n) (fun _ => unif m)

omit [Fintype κ] in
theorem expand_expandMixed (D : QHerm (ι ⊕ κ)) (a n m : ℕ) (f : η → κ) (g : σ → κ) :
    (D.expandMixed a n f g).expand a m =
      (D.transfer (label f g n m) (twoUnif n m) (fun _ => (a : ℝ)⁻¹)).submatrix
        (Equiv.sumAssoc _ _ _) := by
  classical
  unfold expand expandMixed transferMixed
  ext ((i|i)|i) ((j|j)|j) : 2 <;>
    simp [transfer_ll, transfer_lr, transfer_rl, transfer_rr, label, twoUnif, unif, smul_smul,
      mul_comm] <;> congr!

variable [Fintype η] [Fintype σ]
variable {f : η → κ} {g : σ → κ}

theorem thin_twoUnif (h : Bijective (Sum.elim f g)) {m : α → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) :
    Thin l (fun i => label f g (n i) (m i)) (fun i => twoUnif (n i) (m i)) 1 where
  nonneg := by simp
  tiny _ hε := by
    filter_upwards [tiny_unif hn hε, tiny_unif hm hε] with i hi hj
    rintro (x|x)
    · exact hi
    · exact hj
  test c := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hm.eventually (eventually_gt_atTop 0)]
      with i hi hj
    simp only [Pi.one_apply, one_pow, one_mul]
    rw [Fintype.sum_sum_type, ← h.sum_comp c, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (test_unif hi (c ∘ f)).symm (test_unif hj (c ∘ g)).symm

private theorem iterated {F : α × ℕ → ℝ} {u : α → ℝ} {x : ℝ}
    (h : Tendsto F (l ×ˢ atTop) (𝓝 x))
    (hu : ∀ i, Tendsto (fun j => F (i,j)) atTop (𝓝 (u i))) :
    Tendsto u l (𝓝 x) := by
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff] at *
  intro ε hε
  filter_upwards [eventually_curry_iff.mp ((h ε hε).filter_mono curry_le_prod)] with i hi
  exact Metric.isClosed_closedBall.mem_of_tendsto (hu i) hi

variable [Fintype ι] [N.CenterBasic]

theorem tendsto_expandMixed (P : WGraph ι)
    (h : Bijective (Sum.elim f g)) {D : α → QHerm (ι ⊕ κ)} {D₀}
    (hD : Tendsto D l (𝓝 D₀)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => N.mixedV (P.join 0) ((D i).expandMixed N.a (n i) f g))
      l (𝓝 (N.mixedV P D₀)) := by
  refine iterated (F := fun z =>
    N.V ((P.join 0).join 0) (((D z.1).expandMixed N.a (n z.1) f g).expand N.a z.2)) ?_ ?_
  · have h₂ := ThinLimit.tendsto N P
      (thin_twoUnif h (hn.comp tendsto_fst) tendsto_snd) (hD.comp tendsto_fst)
    rw [transfer_id] at h₂
    refine h₂.congr (fun z => ?_)
    rw [expand_expandMixed]
    exact (N.V_reindex _ _ (Equiv.sumAssoc _ _ _)).symm.trans (by
      congr 1
      exact Edges.ext (by rintro ((x|x)|x) ((y|y)|y) <;> rfl))
  · intro i
    exact tendsto_expand N _ tendsto_const_nhds tendsto_id

end Mixed

end OAI.NumberTheory.BSD.C09.Sprinkle

namespace OAI.NumberTheory.BSD.C09.SpreadExit

open Filter Function Sum QHerm Sprinkle

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {l : Filter α} {n : α → ℕ}

private theorem thin_prior (b : κ) (hn : Tendsto n l atTop)
    (k : ∀ i, Fin (n i)) {s : ℝ} (hs : 0 ≤ s)
    (hk : Tendsto (fun i => frac (k i).castSucc) l (𝓝 s)) :
    Thin l (fun i (x : Prior b (k i)) => x.1) (fun i _ => unif (n i))
      (fun c => if c = b then Real.sqrt s else 1) where
  nonneg c := by split <;> positivity
  tiny _ hε := (tiny_unif hn hε).mono fun _ h _ => h
  test c := by
    simp_rw [Fintype.sum_sigma]
    apply tendsto_finsetSum
    intro j _
    simp only [sq_unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    apply Tendsto.mul_const
    by_cases h : j = b
    · simpa [count, frac, h, Real.sq_sqrt hs, div_eq_mul_inv] using hk
    · simp [count, h, fun i => (k i).pos.ne']
      exact tendsto_const_nhds

variable (N : Numerics) [ThinLimit N] [N.CenterBasic] (P : WGraph ι) (b : κ)
variable {D : α → QHerm (ι ⊕ κ)} {D₀ : QHerm (ι ⊕ κ)}
variable {r : α → ℝ} {r₀ : ℝ}

private theorem tendsto_score (hD : Tendsto D l (𝓝 D₀)) (hr₀ : 0 < r₀)
    (hr : Tendsto r l (𝓝 r₀)) (hn : Tendsto n l atTop)
    (k : ∀ i, Fin (n i)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hk : Tendsto (fun i => frac (k i).castSucc) l (𝓝 s)) :
    Tendsto (fun i => score N P (D i) b (r i) (k i)) l
      (𝓝 (N.exitBound P D₀ b r₀ (phase r₀ s))) := by
  have hp := p_pos hr₀ hs
  have hk' : Tendsto (fun i => frac (k i).succ) l (𝓝 s) := by
    simp_rw [frac_succ]
    simpa using hk.add ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hn)
  rw [← phase_volume _ _ _ _ hr₀ hs]
  refine Tendsto.mul ?_ (tendsto_factor N.a hr hk hk' hr₀.ne' hp.ne')
  rw [← trial_transfer]
  exact ThinLimit.tendsto N _ (thin_prior b hn k hs.1 hk)
    (tendsto_trial b hD (tendsto_debit hr hk hp.ne') tendsto_const_nhds)

private theorem eventually_score_le (hD : Tendsto D l (𝓝 D₀)) (hr₀ : 0 < r₀)
    (hr : Tendsto r l (𝓝 r₀)) (hn : Tendsto n l atTop) {x : ℝ}
    (hx : ∀ s ∈ Set.Icc (0:ℝ) 1, N.exitBound P D₀ b r₀ s < x) :
    ∀ᶠ i in l, ∀ k : Fin (n i), score N P (D i) b (r i) k ≤ x := by
  by_contra! h
  let β := Σ i : α, {k : Fin (n i) // x < score N P (D i) b (r i) k}
  let g : β → α := Sigma.fst
  have : (comap g l).NeBot := by
    rw [comap_neBot_iff_frequently]
    refine h.mono ?_
    rintro i ⟨k,hk⟩
    exact ⟨⟨i,⟨k,hk⟩⟩, rfl⟩
  let L := Ultrafilter.of (comap g l)
  have hg : Tendsto g L l := tendsto_iff_comap.mpr (Ultrafilter.of_le _)
  let k (j : β) : Fin (n (g j)) := j.2.val
  obtain ⟨s,hs,hk⟩ : ∃ s ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun j => frac (k j).castSucc) L (𝓝 s) :=
    isCompact_Icc.ultrafilter_le_nhds' (L.map _)
      (show ∀ᶠ j in (L : Filter β), _ from Eventually.of_forall (fun _ => frac_mem _))
  have he := tendsto_score N P b (hD.comp hg) hr₀ (hr.comp hg) (hn.comp hg) k hs hk
  exact (hx _ (phase_mem hr₀ hs)).not_ge (ge_of_tendsto' he fun j => j.2.property.le)

private theorem asymptotic [N.SpreadBase]
    (hD : Tendsto D l (𝓝 D₀)) (hr₀ : 0 < r₀)
    (hr : Tendsto r l (𝓝 r₀)) (hn : Tendsto n l atTop) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      N.exitError P (D i) b (r i) (n i) ≤ N.exitBound P D₀ b r₀ x + ε := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    (N.exitBound_continuous P D₀ b hr₀).continuousOn
  refine ⟨x,hx,fun ε hε => ?_⟩
  filter_upwards [eventually_score_le N P b hD hr₀ hr hn
    (fun _ hs => (h hs).trans_lt (lt_add_of_pos_right _ hε)),
    hr.eventually_const_lt hr₀, hn.eventually (eventually_gt_atTop 0)] with i hi hi' hi''
  exact exitError_le _ _ _ _ _ hi'' hi' hi

theorem spread [N.SpreadBase] : N.Spread where
  exitError_asymptotic P b := fun hD hr₀ hr hn => asymptotic N P b hD hr₀ hr hn

end OAI.NumberTheory.BSD.C09.SpreadExit

/-! ## Test calculus -/

namespace OAI.NumberTheory.BSD.C09.Sprinkle

open Filter Function Sum QHerm

variable {ι κ σ α : Type}

def liftCol (x : QCol (ι ⊕ κ)) (f : σ → κ) (w : σ → ℝ) : QCol (ι ⊕ σ) :=
  Matrix.of fun i j => Sum.elim (1 : ι → ℝ) w i • x (Sum.map id f i) j

theorem transfer_shift (D : QHerm (ι ⊕ κ)) (x : QCol (ι ⊕ κ)) (t : ℝ)
    (f : σ → κ) (w c : σ → ℝ) :
    (D + t • rankOne x).transfer f w c =
      D.transfer f w c + t • rankOne (liftCol x f w) := by
  rw [transfer, add_sub_right_comm, transfer, add_right_comm _ (spreadDiag _)]
  congr 1
  ext i j : 2
  simp [liftCol, smul_add, rankOne_apply, -rankOne_m]
  rw [smul_comm _ t, mul_comm, mul_smul]

theorem transfer_mono [Fintype ι] [Fintype κ] [Fintype σ]
    {D E : QHerm (ι ⊕ κ)} (h : D ≤ E)
    (f : σ → κ) (w c : σ → ℝ) :
    D.transfer f w c ≤ E.transfer f w c := by
  rw [transfer, transfer]
  exact add_le_add_left
    (weight_le (submatrix_le (sub_le_sub_right h _) _) _) _

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem norm_liftCol_sq [Fintype σ]
    (x : QCol (ι ⊕ κ)) (f : σ → κ) (w : σ → ℝ) :
    ‖liftCol x f w‖ ^ 2 =
      (∑ i, ‖x (inl i) ()‖ ^ 2) + ∑ j, w j ^ 2 * ‖x (inr (f j)) ()‖ ^ 2 := by
  simp [Matrix.frobenius_norm_sq, Fintype.sum_sum_type, liftCol, norm_smul, mul_pow]

/-- Expected envelope under a thin transfer. -/
def scale (N : Numerics) (D : QHerm (ι ⊕ κ)) (v : κ → ℝ) : ℝ :=
  Real.exp ((∑ i, ((N.a : ℝ) * D.diag (inl i) - 1)) +
    ∑ j, v j ^ 2 * ((N.a : ℝ) * (D.diag (inr j) - 1)))

theorem continuous_scale (N : Numerics) (v : κ → ℝ) :
    Continuous (fun D : QHerm (ι ⊕ κ) => scale N D v) := by
  unfold scale; fun_prop

omit [Fintype κ] in
theorem M_transfer (N : Numerics) [Fintype σ]
    (D : QHerm (ι ⊕ κ)) (f : σ → κ) (w : σ → ℝ) :
    N.M (D.transfer f w (fun _ => (N.a : ℝ)⁻¹)) =
      Real.exp ((∑ i, ((N.a : ℝ) * D.diag (inl i) - 1)) +
        ∑ j, w j ^ 2 * ((N.a : ℝ) * (D.diag (inr (f j)) - 1))) := by
  simp only [Numerics.M, Numerics.envelope, Numerics.width, Fintype.sum_sum_type, transfer_diag_l,
    transfer_diag_r, mul_add, mul_inv_cancel₀ N.a_pos.ne', mul_left_comm, add_sub_cancel_right]

private theorem sum_cond (p : κ → Prop) [DecidablePred p]
    (c : {x // p x} → ℝ) (z : κ → ℝ)
    (hy : ∀ x : {x // p x}, z x.val = c x)
    (hn : ∀ x, ¬p x → z x = 0) :
    ∑ x, z x = ∑ x, c x := by
  rw [← Fintype.sum_subtype_add_sum_subtype p z]
  have hn' (x : {x // ¬p x}) := hn _ x.property
  simp_rw [hy, hn']
  simp

variable {η : α → Type} [∀ i, Fintype (η i)]
variable {l : Filter α} {f : ∀ i, η i → κ} {w : ∀ i, η i → ℝ} {v : κ → ℝ}

def restr (p : κ → Prop) (g : σ → κ) (x : {x // p (g x)}) : {b // p b} :=
  ⟨g x.val,x.property⟩

theorem Thin.restrict (h : Thin l f w v) (p : κ → Prop) [DecidablePred p] :
    Thin l (fun i => restr p (f i)) (fun i => w i ∘ Subtype.val) (v ∘ Subtype.val) where
  nonneg b := h.nonneg b.val
  tiny ε hε := (h.tiny ε hε).mono (fun _ ht x => ht x.val)
  test c := by
    let z (x : κ) := if hx : p x then c ⟨x,hx⟩ else 0
    rw [← sum_cond p _ (fun x => v x ^ 2 * z x)]
    · refine (h.test z).congr (fun i => ?_)
      exact sum_cond _ _ _ (fun x => by simp [z, restr, x.property])
        (fun x hx => by simp [z, hx])
    · intro x; simp [z, x.property]
    · intro x hx; simp [z, hx]

theorem Thin.fiber_mass [DecidableEq κ] (h : Thin l f w v) (b : κ) :
    Tendsto (fun i => ∑ x : {x // f i x = b}, w i x.val ^ 2) l (𝓝 (v b ^ 2)) := by
  let : Unique {x // x = b} :=
    { default := ⟨b,rfl⟩, uniq := fun x => Subtype.ext x.property }
  let : Fintype {x // x = b} := Subtype.fintype _
  simpa [Fintype.sum_unique, (default : {x // x = b}).property] using (h.restrict (· = b)).test 1

theorem Thin.vary (h : Thin l f w v)
    {c : α → κ → ℝ} {c₀ : κ → ℝ} (hc : ∀ b, Tendsto (fun i => c i b) l (𝓝 (c₀ b))) :
    Tendsto (fun i => ∑ x, w i x ^ 2 * c i (f i x)) l (𝓝 (∑ b, v b ^ 2 * c₀ b)) := by
  classical
  refine (tendsto_finsetSum Finset.univ (fun b _ => (h.fiber_mass b).mul (hc b))).congr ?_
  intro i
  rw [← Fintype.sum_fiberwise (f i) (fun x => w i x ^ 2 * c i (f i x))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => by rw [x.property])

theorem Thin.norm (h : Thin l f w v)
    {x : α → QCol (ι ⊕ κ)} {x₀} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => ‖liftCol (x i) (f i) (w i)‖) l (𝓝 ‖liftCol x₀ id v‖) := by
  have e (j) : Tendsto (fun i => ‖x i j ()‖ ^ 2) l (𝓝 (‖x₀ j ()‖ ^ 2)) := by
    have hc : Continuous (fun m : QCol (ι ⊕ κ) => ‖m j ()‖ ^ 2) := by fun_prop
    exact (hc.tendsto _).comp hx
  have h₂ : Tendsto (fun i => ‖liftCol (x i) (f i) (w i)‖ ^ 2) l
      (𝓝 (‖liftCol x₀ id v‖ ^ 2)) := by
    simp_rw [norm_liftCol_sq]
    exact (tendsto_finsetSum _ (fun j _ => e (inl j))).add
      (h.vary (c := fun i j => ‖x i (inr j) ()‖ ^ 2) (fun j => e (inr j)))
  simpa [Real.sqrt_sq] using h₂.sqrt

theorem Thin.envelope (h : Thin l f w v) (N : Numerics)
    {D : α → QHerm (ι ⊕ κ)} {D₀} (hD : Tendsto D l (𝓝 D₀)) :
    Tendsto (fun i => N.M ((D i).transfer (f i) (w i) (fun _ => (N.a : ℝ)⁻¹)))
      l (𝓝 (scale N D₀ v)) := by
  have e := tendsto_pi_nhds.mp ((QHerm.continuous_diag.tendsto _).comp hD)
  simp_rw [M_transfer, scale]
  refine (Real.continuous_exp.tendsto _).comp (Tendsto.add (tendsto_finsetSum _ ?_) ?_)
  · exact fun j _ => ((e (inl j)).const_mul _).sub_const _
  · exact h.vary (c := fun i j => (N.a : ℝ) * ((D i).diag (inr j) - 1))
      (fun j => ((e (inr j)).sub_const _).const_mul _)

end OAI.NumberTheory.BSD.C09.Sprinkle
