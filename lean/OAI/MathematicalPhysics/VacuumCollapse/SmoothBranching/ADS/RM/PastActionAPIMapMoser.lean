module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Tame calculus on physical slabs

We supplement `LocalPWAPI` (slab Gagliardo–Nirenberg) with Moser estimates
for applications to gauge, persistence and continuation (ADS `xlocal`).

* `dNorm_bilin_eds`, `dNorm_bilin`: tame product estimate, including
  products of derivatives whose orders are added to the output order.
* `dNorm_comp_sub`, `dNorm_comp_zero`: smooth postcomposition on compact ranges.

The postcomposition proof iterates Leibniz on frame derivatives.
We keep the induction simple by estimating differences directly,
and allowing extra products of differentiated input factors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

variable {ι E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Moser

abbrev Word := List (Fin 4)

structure Zone where
  a : ℝ
  b : ℝ
  length : a + 1 / 4 ≤ b

def Zone.S (z : Zone) := iSlab (Icc z.a z.b)

def Zone.μ (z : Zone) := iSlabVol (Icc z.a z.b)

lemma Zone.compact (z : Zone) : IsCompact z.S :=
  isCompact_Icc.prod
    (isClosed_le continuous_const (show Continuous S3.z from
      (continuous_apply _).comp continuous_subtype_val)).isCompact

lemma Zone.nonempty (z : Zone) : z.S.Nonempty :=
  ⟨(z.a, 1), ⟨le_rfl, (le_add_of_nonneg_right (by positivity)).trans z.length⟩,
   show (0 : ℝ) ≤ 1 from zero_le_one⟩

lemma Zone.ae (z : Zone) : ∀ᵐ x ∂z.μ, x ∈ z.S :=
  ae_restrict_mem z.compact.measurableSet

lemma Zone.memLp (z : Zone) {f : ESU → ℝ} (hf : ContinuousOn f z.S) :
    MemLp f 2 z.μ := by
  have : IsFiniteMeasure z.μ :=
    ⟨by unfold Zone.μ iSlabVol; rw [Measure.restrict_apply_univ]; exact z.compact.measure_lt_top⟩
  obtain ⟨C, hC⟩ := z.compact.bddAbove_image hf.norm
  exact .of_bound (hf.aestronglyMeasurable z.compact.measurableSet) C
    (z.ae.mono fun _ hx => hC (mem_image_of_mem _ hx))

/-- L² upper bound via majorants, no measurability needed on the left. -/
def Cost (z : ι → Zone) (d : ι → ℝ) (f : ι → ESU → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ g : ESU → ℝ,
    (∀ x ∈ (z i).S, f i x ≤ g x) ∧ MemLp g 2 (z i).μ ∧ lpNorm g 2 (z i).μ ≤ C * d i

namespace Cost
variable {z : ι → Zone} {d : ι → ℝ} {f g : ι → ESU → ℝ}

lemma mono (hf : Cost z d f) (h : ∀ i x, x ∈ (z i).S → g i x ≤ f i x) :
    Cost z d g := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun i => ?_⟩
  obtain ⟨g, hg, hg'⟩ := hf i
  exact ⟨g, fun x hx => (h i x hx).trans (hg x hx), hg'⟩

lemma add (hf : Cost z d f) (hg : Cost z d g) :
    Cost z d (fun i x => f i x + g i x) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun i => ?_⟩
  obtain ⟨g₁, h₁, m₁, n₁⟩ := hf i
  obtain ⟨g₂, h₂, m₂, n₂⟩ := hg i
  rw [add_mul]
  exact ⟨g₁ + g₂, fun x hx => add_le_add (h₁ x hx) (h₂ x hx), m₁.add m₂,
    (lpNorm_add_le m₁ (by norm_num)).trans (add_le_add n₁ n₂)⟩

lemma sum {α : Type} {f : α → ι → ESU → ℝ} (s : Finset α)
    (h : ∀ a ∈ s, Cost z d (f a)) : Cost z d (fun i x => ∑ a ∈ s, f a i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, le_rfl, fun i => ⟨0, by simp, MemLp.zero, by simp⟩⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma const_mul (hf : Cost z d f) {c : ℝ} (hc : 0 ≤ c) : Cost z d (fun i x => c * f i x) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨c * C, mul_nonneg hc hC, fun i => ?_⟩
  obtain ⟨g, h, m, n⟩ := hf i
  refine ⟨c • g, fun x hx => mul_le_mul_of_nonneg_left (h x hx) hc, m.const_smul c, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left n hc

/-- Final use: over a zone family. -/
lemma lp {E : Type} [NormedAddCommGroup E] {f : ι → ESU → E}
    (h : Cost z d (fun i x => ‖f i x‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, lpNorm (f i) 2 (z i).μ ≤ C * d i := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, fun i => ?_⟩

  obtain ⟨g, h, m, n⟩ := hf i
  apply le_trans _ n
  by_cases hmeas : AEStronglyMeasurable (f i) (z i).μ
  · exact ENNReal.toReal_mono m.eLpNorm_ne_top (eLpNorm_mono_ae_real hmeas ((z i).ae.mono h))
  · rw [lpNorm_of_not_aestronglyMeasurable hmeas]
    exact lpNorm_nonneg

end Cost

variable {z : ι → Zone} {d : ι → ℝ}

lemma dNorm_of_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → ESU → E} {k : ℕ} (hd : ∀ i, 0 ≤ d i)
    (h : ∀ w : Word, w.length ≤ k → Cost z d (fun i x => ‖Ederivs w (f i) x‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, dNorm k (z i).μ (f i) ≤ C * d i := by
  choose! C hC hn using fun w hw => (h w hw).lp
  refine ⟨1 + ∑ w ∈ frameWords k, C w,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun w hw => hC w (mem_frameWords.mp hw)),
    fun i => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  apply le_add_of_nonneg_of_le (hd i)
  exact Finset.sum_le_sum fun w hw => hn w (mem_frameWords.mp hw) i

lemma product [LocalPWAPI] {k n : ℕ}
    {f : ι → Fin (n + 1) → ESU → E} {B : ι → Fin (n + 1) → ℝ}
    (hf : ∀ i j x, x ∈ (z i).S → CmAt ESU k (f i j) x)
    (hb : ∀ i j x, x ∈ (z i).S → ‖f i j x‖ ≤ B i j)
    {w : Fin (n + 1) → Word} (hw : ∑ j, (w j).length ≤ k)
    {A : ℝ} (hA : 0 ≤ A)
    (hd : ∀ i j, dNorm k (z i).μ (f i j) *
      ∏ j' ∈ Finset.univ.erase j, B i j' ≤ A * d i) :
    Cost z d (fun i x => ∏ j, ‖Ederivs (w j) (f i j) x‖) := by
  obtain ⟨C, hC, hk⟩ := slabEstimates E k (Fintype.card (Fin (n + 1)))
  have hc := zero_le_one.trans hC
  refine ⟨C * (↑(Fintype.card (Fin (n + 1))) * A), by positivity, fun i =>
    ⟨_, fun _ _ => le_rfl, (z i).memLp ?_, ?_⟩⟩
  · refine continuousOn_finsetProd _ fun j _ x hx => ?_
    have hj : (w j).length ≤ k :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (w j).length) (Finset.mem_univ j)).trans hw
    exact ((hf i j x hx).frDs ESU.isDFrame (w j)
      (r := 0) (by simpa using hj)).continuousAt.norm.continuousWithinAt
  · rw [mul_assoc, mul_assoc]
    refine ((hk (z i).length).1.tame le_rfl (hf i) hw (hb i)).trans ?_

    apply mul_le_mul_of_nonneg_left _ hc
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Zone.μ] using
      (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hd i j)

/-! ## Smooth postcomposition -/

/- Core induction: estimate

  norm (E^w(H ∘ u) - E^w(H ∘ v)) × tail

where tail is a product of norms of derivatives of u or v. Total order ≤ k.
Indeed peel off the last frame letter of w; expand by Leibniz on the
chain-rule product. When taking the difference, terms which still have it
on the postcomposition simply recur (lower length, one more tail factor).
When the difference has moved to an input factor, use a version of this
argument with no difference on the postcomposition and *one marked factor*
in the tail, which is applied to u−v (see `weighted`).

Everything terminates in product estimates for the inputs. -/

structure Pair (K : Set E) (k : ℕ) where
  z : Zone
  u : ESU → E
  v : ESU → E
  cu : ∀ x ∈ z.S, CmAt ESU k u x
  cv : ∀ x ∈ z.S, CmAt ESU k v x
  ku : MapsTo u z.S K
  kv : MapsTo v z.S K
  A : ℝ
  bound : ∀ x ∈ z.S, ‖u x - v x‖ ≤ A

variable {K : Set E} {k : ℕ}

def Pair.cut (p : Pair K k) :=
  dNorm k p.z.μ (p.u - p.v) + p.A * (dNorm k p.z.μ p.u + dNorm k p.z.μ p.v)

omit [FiniteDimensional ℝ E] in
lemma Pair.nonneg (p : Pair K k) : 0 ≤ p.A := by
  obtain ⟨x, hx⟩ := p.z.nonempty
  exact (norm_nonneg _).trans (p.bound x hx)

structure Factor where
  word : Word
  left : Bool

def Factor.take (f : Factor) (p : Pair K k) := cond f.left p.u p.v

variable {n : ℕ}

def tail (a : Fin n → Factor) (p : Pair K k) (x : ESU) :=
  ∏ j, ‖Ederivs (a j).word ((a j).take p) x‖

def rank (a : Fin n → Factor) := ∑ j, (a j).word.length

lemma rank_cons (f) (a : Fin n → Factor) :
    rank (Fin.cons f a) = f.word.length + rank a := by simp [rank, Fin.sum_univ_succ]

omit [FiniteDimensional ℝ E] in
lemma tail_cons (f) (a : Fin n → Factor) (p : Pair K k) (x) :
    tail (Fin.cons f a) p x = ‖Ederivs f.word (f.take p) x‖ * tail a p x := by
  simp [tail, Fin.prod_univ_succ]

omit [FiniteDimensional ℝ E] in
lemma tail_nonneg (a : Fin n → Factor) (p : Pair K k) (x) : 0 ≤ tail a p x :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

lemma entry [LocalPWAPI] (hK : IsCompact K)
    (v : Word) (a : Fin n → Factor) (hv : v.length + rank a ≤ k) :
    Cost Pair.z Pair.cut (fun (p : Pair K k) x => ‖Ederivs v (p.u - p.v) x‖ * tail a p x) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let B := max C 1
  have hb : 1 ≤ B := le_max_right ..
  have hb' : 0 ≤ B := zero_le_one.trans hb
  let f (p : Pair K k) : Fin (n + 1) → ESU → E := Fin.cons (p.u - p.v) fun j => (a j).take p
  let b (p : Pair K k) : Fin (n + 1) → ℝ := Fin.cons p.A fun _ => B

  let w : Fin (n + 1) → Word := Fin.cons v fun j => (a j).word
  have hw : ∑ j, (w j).length ≤ k := by simpa [w, Fin.sum_univ_succ, rank] using hv
  have hf (p) (j) (x) (hx : x ∈ p.z.S) : CmAt ESU k (f p j) x := by
    cases j using Fin.cases with
    | zero =>
      simp only [f, Fin.cons_zero]
      exact (p.cu _ hx).sub (p.cv _ hx)
    | succ j =>
      simp only [f, Fin.cons_succ, Factor.take]
      cases (a j).left
      · exact p.cv x hx
      · exact p.cu x hx
  have hn (p) (j) (x) (hx : x ∈ p.z.S) : ‖f p j x‖ ≤ b p j := by
    cases j using Fin.cases with
    | zero => simpa [f, b] using p.bound x hx
    | succ j =>
      simp only [f, b, Fin.cons_succ, Factor.take]
      apply le_trans _ (le_max_left ..)
      cases (a j).left
      · exact hC ⟨_, p.kv hx, rfl⟩
      · exact hC ⟨_, p.ku hx, rfl⟩
  refine (product hf hn hw (pow_nonneg hb' n) ?_).mono (by
    intro p x _
    simp [tail, f, w, Fin.prod_univ_succ])
  intro p j

  have hbpos (j) : 0 ≤ b p j := by
    cases j using Fin.cases <;> simp [b, hb', p.nonneg]
  cases j using Fin.cases with
  | zero =>
    have he : ∏ j ∈ Finset.univ.erase 0, b p j = B ^ n := by
      have h : ∀ j ∈ Finset.univ.erase 0, b p j = B := by
        intro j hj
        cases j using Fin.cases with
        | zero => simp at hj
        | succ => simp [b]
      simpa using Finset.prod_eq_pow_card h
    rw [he, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb' _)
    simp only [f, Fin.cons_zero, Pair.cut]
    exact le_add_of_nonneg_right
      (mul_nonneg p.nonneg (add_nonneg dNorm_nonneg dNorm_nonneg))
  | succ j =>
    have he : ∏ i ∈ Finset.univ.erase j.succ, b p i ≤ p.A * B ^ n := by
      rw [show p.A * B ^ n = ∏ i, b p i by simp [b, Fin.prod_univ_succ],
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j.succ)]
      exact le_mul_of_one_le_right (Finset.prod_nonneg (fun j _ => hbpos j))
        (by simpa [b] using hb)
    apply le_trans (mul_le_mul_of_nonneg_left he dNorm_nonneg)
    rw [← mul_assoc, mul_comm _ (B ^ n), mul_comm _ p.A]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb' _)
    apply le_add_of_nonneg_of_le dNorm_nonneg
    apply mul_le_mul_of_nonneg_left _ p.nonneg
    simp only [f, Fin.cons_succ, Factor.take]
    cases (a j).left
    · exact le_add_of_nonneg_left dNorm_nonneg
    · exact le_add_of_nonneg_right dNorm_nonneg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma chain {w : Word} {u : ESU → E} {x} {H : E → F}
    (hu : CmAt ESU k u x) (hk : w.length + 1 ≤ k)
    (hH : ContDiffAt ℝ ((w.length : ℕ∞ω) + 1) H (u x)) (i : Fin 4) :
    Ederivs (w ++ [i]) (H ∘ u) x = ∑ s : FrSplit w,
      (Ederivs s.left (fderiv ℝ H ∘ u) x) (Ederivs (s.right ++ [i]) u x) := by
  have h : (w.length : ℕ∞ω) + 1 ≤ k := by simpa using Nat.cast_le (α := ℕ∞ω) |>.mpr hk
  have h1 : (1 : ℕ∞ω) ≤ (w.length : ℕ∞ω) + 1 := le_add_of_nonneg_left (by simp)
  simp only [Ederivs, frDs_append]
  apply Eq.trans _ (ESU.isDFrame.frDs_bilin w
    ((hu.of_le ((le_add_of_nonneg_right (by simp)).trans h)).postcomp (hH.fderiv_right le_rfl))
    (hu.frDs ESU.isDFrame [i] (by simpa using h))
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)))
  apply frDs_congr
  filter_upwards [(hu.of_le (h1.trans h)).eventually ESU.isDFrame.reg (by simp),
    hu.continuousAt.eventually ((hH.of_le h1).eventually (by simp))] with y hy hy'
  exact frD_postcomp _ hy (hy'.differentiableAt (by simp)) _

/-- A differentiated postcomposition multiplied by extra derivatives, one
of which is a derivative of the difference. -/
lemma weighted [LocalPWAPI] (hK : IsCompact K)
    (w v : Word) (a : Fin n → Factor) (hw : w.length + v.length + rank a ≤ k)
    {H : E → F} {d : ℕ} (hd : w.length ≤ d) (hH : ∀ x ∈ K, ContDiffAt ℝ d H x) :
    Cost Pair.z Pair.cut (fun (p : Pair K k) x =>
      ‖Ederivs w (H ∘ p.v) x‖ * (‖Ederivs v (p.u - p.v) x‖ * tail a p x)) := by
  induction d generalizing n F w with
  | zero =>
    obtain rfl : w = [] := by simpa using hd
    obtain ⟨C, hC⟩ := hK.bddAbove_image (show ContinuousOn H K from
      fun x hx => (hH x hx).continuousAt.continuousWithinAt).norm
    refine ((entry hK v a (by simpa using hw)).const_mul (le_max_right C 0)).mono ?_
    intro p x hx
    exact mul_le_mul_of_nonneg_right ((hC (mem_image_of_mem _ (p.kv hx))).trans (le_max_left ..))
      (mul_nonneg (norm_nonneg _) (tail_nonneg ..))
  | succ d ih =>
    cases w using List.reverseRecOn with
    | nil => exact ih _ _ hw (Nat.zero_le _) fun x hx => (hH x hx).of_le (by simp)
    | append_singleton w i =>
      rw [List.length_append] at hw hd
      change _ + 1 ≤ _ at hd

      change _ + 1 + _ + _ ≤ _ at hw
      let hH' := fun x hx => (hH x hx).fderiv_right (m := d) (by simp)
      refine (Cost.sum Finset.univ (fun (s : FrSplit w) _ =>
        ih s.left (Fin.cons ⟨s.right ++ [i], false⟩ a) ?_ ?_ hH')).mono ?_
      · simp only [rank_cons, List.length_append, List.length_singleton]
        have := s.length_add
        omega
      · have := s.length_add
        omega
      · intro p x hx
        rw [chain (p.cv x hx) (by omega)
          ((hH _ (p.kv hx)).of_le (by simpa using Nat.cast_le (α := ℕ∞ω) |>.mpr hd))]
        apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le ..)
          (mul_nonneg (norm_nonneg _) (tail_nonneg ..)))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        conv_rhs => rw [tail_cons, mul_left_comm (‖_‖ : ℝ) _ (tail ..), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm ..)
          (mul_nonneg (norm_nonneg _) (tail_nonneg ..))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma clm_sub (a b : E →L[ℝ] F) (u v : E) :
    ‖a u - b v‖ ≤ ‖a - b‖ * ‖u‖ + ‖b‖ * ‖u - v‖ := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub (a u) (b u) (b v))
  rw [← map_sub]
  exact add_le_add ((a - b).le_opNorm _) (b.le_opNorm _)

lemma split [LocalPWAPI] (hK : IsCompact K)
    (w : Word) (a : Fin n → Factor) (hw : w.length + rank a ≤ k)
    {H : E → F} {d : ℕ} (hd : w.length ≤ d) (hH : ∀ x ∈ K, ContDiffAt ℝ (d + 1) H x) :
    Cost Pair.z Pair.cut (fun (p : Pair K k) x =>
      ‖Ederivs w (H ∘ p.u) x - Ederivs w (H ∘ p.v) x‖ * tail a p x) := by
  induction d generalizing n F w with
  | zero =>
    obtain rfl : w = [] := by simpa using hd
    have hl : LocallyLipschitzOn K H := by
      intro x hx
      obtain ⟨L, t, ht, h⟩ :=
        (show ContDiffAt ℝ 1 H x from by simpa using hH x hx).exists_lipschitzOnWith
      exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

    obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hK
    refine ((entry hK [] a hw).const_mul L.coe_nonneg).mono fun p x hx => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hL.norm_sub_le (p.ku hx) (p.kv hx)) (tail_nonneg ..)
  | succ d ih =>
    cases w using List.reverseRecOn with
    | nil =>
      exact ih _ _ hw (Nat.zero_le _) (fun x hx => (hH x hx).of_le
        (add_le_add_left (by simp) _))
    | append_singleton w i =>
      simp only [List.length_append, List.length_singleton] at hw hd
      have hH' := fun x hx => (hH x hx).fderiv_right (m := d + 1) (by simp)
      have hH'' := fun x hx => (hH' x hx).of_le (show (d : ℕ∞ω) ≤ d + 1 from
        le_add_of_nonneg_right (by simp))
      have sl (s : FrSplit w) : s.left.length ≤ d := by have := s.length_add; omega
      refine (Cost.sum Finset.univ (fun (s : FrSplit w) _ =>
        (ih s.left (Fin.cons ⟨s.right ++ [i], true⟩ a) ?_ (sl s) hH').add
        (weighted hK s.left (s.right ++ [i]) a ?_ (sl s) hH''))).mono ?_
      · simp only [rank_cons, List.length_append, List.length_singleton]
        have := s.length_add
        omega
      · simp only [List.length_append, List.length_singleton]
        have := s.length_add
        omega
      · intro p x hx

        have h₁ : (w.length : ℕ∞ω) + 1 ≤ (d.succ : ℕ∞ω) + 1 :=
          add_le_add_left (Nat.cast_le.mpr (by omega)) _
        rw [chain (p.cu x hx) (by omega) ((hH _ (p.ku hx)).of_le h₁),
            chain (p.cv x hx) (by omega) ((hH _ (p.kv hx)).of_le h₁),
            ← Finset.sum_sub_distrib]
        apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le ..) (tail_nonneg ..))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        have hr : ((s.right ++ [i]).length : ℕ∞ω) ≤ k := by
          apply Nat.cast_le.mpr
          simp only [List.length_append, List.length_singleton]
          have := s.length_add
          omega
        have hs : Ederivs (s.right ++ [i]) (p.u - p.v) x =
            Ederivs (s.right ++ [i]) p.u x - Ederivs (s.right ++ [i]) p.v x :=
          ESU.isDFrame.frDs_sub _ ((p.cu x hx).of_le hr) ((p.cv x hx).of_le hr)
        rw [tail_cons, hs, ← mul_assoc, ← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (clm_sub ..) (tail_nonneg ..)

lemma estimate [LocalPWAPI] (hK : IsCompact K) {H : E → F}
    (hH : ∀ x ∈ K, ContDiffAt ℝ (k + 1) H x) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Pair K k,
      dNorm k p.z.μ (H ∘ p.u - H ∘ p.v) ≤ C * p.cut := by
  apply dNorm_of_cost
  · intro p
    exact add_nonneg dNorm_nonneg (mul_nonneg p.nonneg (add_nonneg dNorm_nonneg dNorm_nonneg))
  intro w hw
  refine (split hK w Fin.elim0 (by simpa [rank] using hw) hw hH).mono fun p x hx => ?_
  simp only [tail, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hH' := fun y hy => (hH y hy).of_le
    (show (k : ℕ∞ω) ≤ k + 1 from le_add_of_nonneg_right (by simp))
  have hu := (p.cu x hx).postcomp (hH' _ (p.ku hx))
  have hv := (p.cv x hx).postcomp (hH' _ (p.kv hx))
  exact le_of_eq (congrArg norm (ESU.isDFrame.frDs_sub w
    (hu.of_le (Nat.cast_le.mpr hw)) (hv.of_le (Nat.cast_le.mpr hw))))

end Moser
open Moser

public theorem dNorm_comp_sub [LocalPWAPI] {K : Set E} (hK : IsCompact K)
    {k : ℕ} {H : E → F} (hH : ∀ x ∈ K, ContDiffAt ℝ (k + 1) H x) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a + 1 / 4 ≤ b →
      ∀ {u v : ESU → E},
      (∀ x ∈ iSlab (Icc a b), CmAt ESU k u x) →
      (∀ x ∈ iSlab (Icc a b), CmAt ESU k v x) →
      MapsTo u (iSlab (Icc a b)) K → MapsTo v (iSlab (Icc a b)) K →
      ∀ {A : ℝ}, (∀ x ∈ iSlab (Icc a b), ‖u x - v x‖ ≤ A) →
      let μ := iSlabVol (Icc a b)
      dNorm k μ (H ∘ u - H ∘ v) ≤
        C * (dNorm k μ (u - v) + A * (dNorm k μ u + dNorm k μ v)) := by
  obtain ⟨C, hC, h⟩ := estimate hK hH
  exact ⟨C, hC, fun {a b} hab {u v} cu cv ku kv {A} hp =>
    h ⟨⟨a, b, hab⟩, u, v, cu, cv, ku, kv, A, hp⟩⟩

public theorem dNorm_comp_zero [LocalPWAPI] {K : Set E} (hK : IsCompact K) (hK₀ : 0 ∈ K)
    {k : ℕ} {H : E → F} (hH : ∀ x ∈ K, ContDiffAt ℝ (k + 1) H x) (hzero : H 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a + 1 / 4 ≤ b →
      ∀ {u : ESU → E}, (∀ x ∈ iSlab (Icc a b), CmAt ESU k u x) →
      MapsTo u (iSlab (Icc a b)) K →
      dNorm k (iSlabVol (Icc a b)) (H ∘ u) ≤ C * dNorm k (iSlabVol (Icc a b)) u := by
  obtain ⟨C, hC, h⟩ := dNorm_comp_sub hK hH
  obtain ⟨A, hA⟩ := hK.bddAbove_image continuous_norm.continuousOn
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA ⟨_, hK₀, rfl⟩)
  refine ⟨C * (1 + A), by positivity, fun {a b} hab {u} cu ku => ?_⟩
  have hbound (x) (hx : x ∈ iSlab (Icc a b)) : ‖u x - (0 : ESU → E) x‖ ≤ A := by
    rw [Pi.zero_apply, sub_zero]
    exact hA ⟨_, ku hx, rfl⟩
  have hh := h hab cu (v := 0) (fun _ _ => cmAt_const) ku (fun _ _ => hK₀) hbound
  have h0 : dNorm k (iSlabVol (Icc a b)) (0 : ESU → E) = 0 := by
    simp [dNorm, Ederivs, frDs_zero]
  dsimp only at hh
  rw [mul_assoc, add_mul, one_mul]
  rw [show H ∘ (0 : ESU → E) = 0 from funext (fun _ => hzero), sub_zero, h0, sub_zero, add_zero] at hh
  exact hh

/-! ## Bilinear estimates -/

namespace Moser

structure Field (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (z : Zone) where
  f : ESU → E
  B : ℝ
  cm : ∀ x ∈ z.S, CmAt ESU k f x
  bound : ∀ x ∈ z.S, ‖f x‖ ≤ B

namespace Field
variable {k : ℕ} {z : Zone}

def D (u : Field E k z) := dNorm k z.μ u.f

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma b_nn (u : Field E k z) : 0 ≤ u.B := by
  obtain ⟨_, hx⟩ := z.nonempty
  exact (norm_nonneg _).trans (u.bound _ hx)

def lift (u : Field E k z) (I : E →ₗᵢ[ℝ] F) : Field F k z where
  f := I ∘ u.f
  B := u.B
  cm x hx := (u.cm x hx).postcomp I.toContinuousLinearMap.contDiff.contDiffAt
  bound x hx := by simpa using u.bound x hx

lemma lift_ed (u : Field E k z) (I : E →ₗᵢ[ℝ] F) {w : Word} (hw : w.length ≤ k)
    {x} (hx : x ∈ z.S) : ‖Ederivs w (u.lift I).f x‖ = ‖Ederivs w u.f x‖ := by
  have h := ESU.isDFrame.frDs_clm w ((u.cm x hx).of_le (Nat.cast_le.mpr hw))
    I.toContinuousLinearMap
  exact (congrArg norm h).trans (I.norm_map _)

lemma ed_ae (u : Field E k z) {w : Word} (hw : w.length ≤ k) :
    AEStronglyMeasurable (Ederivs w u.f) z.μ :=
  ContinuousOn.aestronglyMeasurable (fun x hx =>
    ((u.cm x hx).frDs ESU.isDFrame w (r := 0) (by simpa using hw)).continuousAt.continuousWithinAt)
    z.compact.measurableSet

lemma lift_D (u : Field E k z) (I : E →ₗᵢ[ℝ] F) : (u.lift I).D = u.D := by
  unfold D dNorm
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mem_frameWords] at hw
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  rw [eLpNorm_congr_norm_ae ((u.lift I).ed_ae hw) (u.ed_ae hw) (z.ae.mono fun _ hx => u.lift_ed I hw hx)]

end Field

structure Test (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) where
  z : Zone
  u : Field E k z
  v : Field F k z

variable {k : ℕ}

def Test.cut (p : Test E F k) := p.u.B * p.v.D + p.v.B * p.u.D

lemma mixed [LocalPWAPI] (a b : Word) (hk : a.length + b.length ≤ k) :
    Cost Test.z Test.cut (fun (p : Test E F k) x =>
      ‖Ederivs a p.u.f x‖ * ‖Ederivs b p.v.f x‖) := by
  let l := LinearIsometry.inl ℝ E F
  let r := LinearIsometry.inr ℝ E F
  let u (p : Test E F k) : Fin 2 → Field (E × F) k p.z :=
    ![p.u.lift l, p.v.lift r]

  have hw : ∑ j : Fin 2, (![a, b] j).length ≤ k := by simpa [Fin.sum_univ_two] using hk
  refine (product (fun p j => (u p j).cm) (fun p j => (u p j).bound) hw zero_le_one ?_).mono ?_
  · intro p j
    change (u p j).D * _ ≤ _
    rw [one_mul, mul_comm]
    have hj : j = 0 ∨ j = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j
    obtain rfl|rfl := hj
    · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.prod_singleton]
      change p.v.B * (p.u.lift l).D ≤ _
      rw [p.u.lift_D]
      exact le_add_of_nonneg_left (mul_nonneg p.u.b_nn dNorm_nonneg)
    · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton]
      change p.u.B * (p.v.lift r).D ≤ _
      rw [p.v.lift_D]
      exact le_add_of_nonneg_right (mul_nonneg p.v.b_nn dNorm_nonneg)
  · intro p x hx
    rw [Fin.prod_univ_two, ← p.u.lift_ed l (by omega) hx, ← p.v.lift_ed r (by omega) hx]
    exact le_rfl

lemma bilinear [LocalPWAPI] (a b : Word) (L : E →L[ℝ] F →L[ℝ] G)
    {j : ℕ} (hk : j + a.length + b.length ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Test E F k,
      dNorm j p.z.μ (fun x => L (Ederivs a p.u.f x) (Ederivs b p.v.f x)) ≤ C * p.cut := by
  apply dNorm_of_cost
  · intro p
    exact add_nonneg (mul_nonneg p.u.b_nn dNorm_nonneg) (mul_nonneg p.v.b_nn dNorm_nonneg)
  intro w hw
  refine (Cost.sum Finset.univ (fun (s : FrSplit w) _ =>
    (mixed (s.left ++ a) (s.right ++ b) ?_).const_mul (norm_nonneg L))).mono ?_
  · rw [List.length_append, List.length_append]; have := s.length_add; omega
  · intro p x hx
    have hu := (p.u.cm x hx).frDs ESU.isDFrame a
      (r := w.length) (by rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega))
    have hv := (p.v.cm x hx).frDs ESU.isDFrame b
      (r := w.length) (by rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega))
    simp only [Ederivs, frDs_append]
    rw [ESU.isDFrame.frDs_bilin w hu hv]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun s _ => by
      rw [← mul_assoc]
      exact L.le_opNorm₂ ..)

end Moser

public theorem dNorm_bilin_eds [LocalPWAPI] (L : E →L[ℝ] F →L[ℝ] G) (s t : List (Fin 4))
    {j k : ℕ} (hk : j + s.length + t.length ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a + 1 / 4 ≤ b →
      ∀ {u : ESU → E} {v : ESU → F},
      (∀ x ∈ iSlab (Icc a b), CmAt ESU k u x) →
      (∀ x ∈ iSlab (Icc a b), CmAt ESU k v x) →
      ∀ {A B : ℝ}, (∀ x ∈ iSlab (Icc a b), ‖u x‖ ≤ A) →
      (∀ x ∈ iSlab (Icc a b), ‖v x‖ ≤ B) →
      let μ := iSlabVol (Icc a b)
      dNorm j μ (fun x => L (Ederivs s u x) (Ederivs t v x)) ≤
        C * (A * dNorm k μ v + B * dNorm k μ u) := by
  obtain ⟨C, hC, h⟩ := bilinear s t L hk
  exact ⟨C, hC, fun {a b} hab {u v} cu cv {A B} bu bv =>
    h ⟨⟨a, b, hab⟩, ⟨u, A, cu, bu⟩, ⟨v, B, cv, bv⟩⟩⟩

public theorem dNorm_bilin [LocalPWAPI] (L : E →L[ℝ] F →L[ℝ] G) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a + 1 / 4 ≤ b →
      ∀ {u : ESU → E} {v : ESU → F},
      (∀ x ∈ iSlab (Icc a b), CmAt ESU k u x) →
      (∀ x ∈ iSlab (Icc a b), CmAt ESU k v x) →
      ∀ {A B : ℝ}, (∀ x ∈ iSlab (Icc a b), ‖u x‖ ≤ A) →
      (∀ x ∈ iSlab (Icc a b), ‖v x‖ ≤ B) →
      let μ := iSlabVol (Icc a b)
      dNorm k μ (fun x => L (u x) (v x)) ≤
        C * (A * dNorm k μ v + B * dNorm k μ u) :=
  dNorm_bilin_eds L [] [] le_rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
