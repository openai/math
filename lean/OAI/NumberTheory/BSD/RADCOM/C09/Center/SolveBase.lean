module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.BaseLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Recover
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

open Filter
open scoped Topology Quaternion Classical

variable {ι κ α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a) [S.Laws]

lemma tendstoZeroCenter [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (r : ι → ℕ)
    {l : Filter α} (A : α → Edges ι Packet)
    (he : Tendsto (fun n => (A n).err r) l (𝓝 0))
    (hq : ∀ n i j, (A n i j).q = 0) :
    Tendsto (fun n => S.v (B + A n) k) l (𝓝 (S.v B k)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hf
  have hf' : ∃ᶠ n in l, ¬ dist (S.v (B + A n) k) (S.v B k) < ε := by
    simpa using hf
  have hx (m : ℕ) := (hf'.and_eventually
    (he.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (m+1:ℝ) by positivity)))).exists
  choose n hn₁ hn₂ using hx
  have he' := squeeze_zero (fun m => (A (n m)).err_nonneg r)
    (fun m => (show (A (n m)).err r < 1 / (m+1:ℝ) from hn₂ m).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp
    (Laws.zeroCenter (S := S) B k r (fun m => A (n m)) he' (fun m => hq (n m)))
    ε hε).exists
  exact hn₁ m hm

def oppo (A : Edges ι Packet) : Edges ι Packet where
  toFun i j := (A i j).oppo
  diag _ := by simp
  flip _ _ := by rw [Packet.star_oppo, Edges.flip]

@[simp] lemma oppo_apply (A : Edges ι Packet) (i j) : oppo A i j = (A i j).oppo := rfl
@[simp] lemma err_oppo (A : Edges ι Packet) (r : ι → ℕ) :
    (oppo A).err r = A.err r := by simp [Edges.err]

def off (D : HMat ι) (i j : ι) : ℍ := if i = j then 0 else D j i

section
variable [Fintype ι]

omit [S.Laws] in
def pen (k : ι → ℝ) (D : HMat ι) (A : Edges ι Packet) : ℝ :=
  (∑ i, ∑ j, (Real.sqrt a * ‖(A i j).q - off D i j‖ + Real.sqrt S.C * (A i j).δ)) *
    budget k * Real.exp 1

omit [S.Laws] in
lemma pen_nonneg (k : ι → ℝ) (D : HMat ι) (A : Edges ι Packet) :
    0 ≤ S.pen k D A := by
  unfold pen; have := budget_pos k
  refine mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_) this.le) (Real.exp_pos _).le
  have := (A i j).δ_nonneg; positivity

lemma tendsto_inf (B : Edges ι Packet) {l : Filter α} {r A w} {D : HMat ι}
    (h : Centering a l r A w D) (k : ι → ℝ) :
    Tendsto (fun n => S.v (B + A n) k) l
      (𝓝 (⨅ C : Edges ι Packet, (S.v (B + C) k + S.pen k D C))) := by
  let f C := S.v (B+C) k + S.pen k D C
  have hb : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨C,rfl⟩; exact add_nonneg (S.v_nonneg ..) (S.pen_nonneg ..)⟩
  have hq (i j) : Tendsto (fun n => (A n i j).q) l (𝓝 (off D i j)) := by
    by_cases hij : i = j
    · subst j; simp [off, tendsto_const_nhds]
    · simpa [off, hij] using h.q hij
  rw [tendsto_order]
  constructor
  · intro b hb'
    have hterm (i j) : Tendsto (fun n => Real.sqrt a * ‖(A n i j).q - off D i j‖ +
        Real.sqrt S.C * (A n i j).δ) l (𝓝 0) := by
      simpa using ((((hq i j).sub_const (off D i j)).norm.const_mul (Real.sqrt a)).add
        ((h.δ i j).const_mul (Real.sqrt S.C)))
    have hp : Tendsto (fun n => S.pen k D (A n)) l (𝓝 0) := by
      unfold pen
      simpa using (((tendsto_finsetSum _ (fun i _ =>
        tendsto_finsetSum _ (fun j _ => hterm i j))).mul_const (budget k)).mul_const
          (Real.exp 1))
    filter_upwards [hp.eventually_lt_const (sub_pos.mpr hb')] with n hn
    have hn' := ciInf_le hb (A n)
    unfold f at hn'
    linarith only [hn, hn']
  · intro b hb'
    let : Nonempty (Edges ι Packet) := ⟨0⟩
    obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt hb'
    have hvol := S.tendstoZeroCenter (B+C) k r (l := l)
      (fun n => A n + oppo (A n)) (by simpa using h.err.add h.err) (by simp)
    have hcost : Tendsto
        (fun n => (∑ i, ∑ j, S.p ((C + oppo (A n)) i j)) * budget k * Real.exp 1)
        l (𝓝 (S.pen k D C)) := by
      unfold pen
      refine ((tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
        ?_))).mul_const _).mul_const _
      unfold p
      apply Tendsto.add
      · apply Tendsto.const_mul
        apply Tendsto.norm
        simpa [sub_eq_add_neg] using (hq i j).neg.const_add (C i j).q
      · apply Tendsto.const_mul
        simpa using (h.δ i j).const_add (C i j).δ
    filter_upwards [(hvol.add hcost).eventually_lt_const hC] with n hn
    refine lt_of_le_of_lt ?_ hn
    have hbound := S.add_bound (B + A n) (C + oppo (A n)) k
    rw [add_add_add_comm B] at hbound
    exact (sub_le_iff_le_add'.mp hbound)

end

lemma isC [Finite ι] (B : Edges ι Packet) (D : HMat ι) :
    S.IsCenter B D (S.center B D) := by
  let := Fintype.ofFinite ι
  unfold center
  apply Classical.epsilon_spec
  refine ⟨⨅ C, (S.v (B+C) (widths a D) + S.pen (widths a D) D C), ?_⟩
  intro α l r A k h
  have hw := S.v_sub_tendsto (fun n => B + A n) (h.tendsto_widths S.pos) tendsto_const_nhds
  simpa using hw.add (S.tendsto_inf B h (widths a D))

lemma ofProd {β : Type} {l : Filter α} {m : Filter β} [m.NeBot]
    {f : α × β → ℝ} {g : α → ℝ} {x : ℝ}
    (h : Tendsto f (l ×ˢ m) (𝓝 x))
    (hf : ∀ i, Tendsto (fun j => f (i,j)) m (𝓝 (g i))) :
    Tendsto g l (𝓝 x) := by
  intro s hs
  change ∀ᶠ i in l, g i ∈ s
  obtain ⟨t, ht, hc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [eventually_curry_iff.mp ((h.mono_left curry_le_prod).eventually ht)] with i hi
  exact hts (hc.mem_of_tendsto (hf i) hi)

public lemma iterCenter [Finite ι] (B : Edges ι Packet)
    {l : Filter α} {r A k} {D : HMat ι} {f : α → HMat ι} {D'}
    (h : Centering a l r A k D) (hf : Tendsto f l (𝓝 D')) :
    Tendsto (fun n => S.center (B + A n) (f n + wdiag a (k n))) l
      (𝓝 (S.center B (D' + D))) := by
  obtain ⟨s, hs, h⟩ := h.exists_injective
  let g (p : α × ℕ) := Edges.recover s (f p.1) p.2
  have hg : Centering a (l ×ˢ atTop) s g (fun p => widths a (f p.1)) D' := by
    constructor
    · exact Edges.tendsto_err_recover s _ tendsto_snd
    · simp only [g, Edges.coeff_recover S.pos hs]
      exact hf.comp tendsto_fst
  rw [add_comm D']
  refine ofProd (S.isC B _ ((h.comp tendsto_fst).add hg)) (fun i => ?_)
  simp only [g, ← add_assoc, add_comm (k i)]
  exact S.isC _ _ ((Edges.centering_recover S.pos hs (f i)).shift_const (k i))

section
variable [Finite ι] (B : Edges ι Packet)

lemma cont : Continuous (S.center B) := by
  refine continuous_iff_continuousAt.mpr fun D => ?_
  simpa [ContinuousAt] using S.iterCenter B (Centering.zero_edges (r := 0)
    (tendsto_const_nhds (x := (0 : ι → ℝ)))) (tendsto_id (x := 𝓝 D))

include S in
public lemma recoverD (D : HMat ι) :
    ∃ r A, Centering a (atTop : Filter ℕ) r A (fun _ => widths a D) D := by
  obtain ⟨r,hr⟩ := exists_injective_rank ι
  exact ⟨r, _, Edges.centering_recover S.pos hr D⟩

lemma diagonalCase (k : ι → ℝ) :
    S.center B (wdiag a k) = S.v B k := by
  have h := S.isC B _ (Centering.zero_edges (r := 0)
    (tendsto_const_nhds (x := k) (f := (atTop : Filter ℕ))))
  simp only [Pi.zero_apply, add_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end

lemma vanish [Finite ι] (B : Edges ι Packet) {D} {i} (h : widths a D i ≤ 0) :
    S.center B D = 0 := by
  obtain ⟨_,_,hD⟩ := S.recoverD D
  exact tendsto_nhds_unique (S.isC B D hD)
    (tendsto_const_nhds.congr' (.of_forall fun _ => (S.v_vanish _ h).symm))

section
variable [Fintype ι]

lemma push_diag (D : HMat ι) (s : ι → ℝ) (i j : ι) :
    D.push (HMat.diag s).mat i j = (s j * s i) • D i j := by
  simp [HMat.mat_push, QMat.mul_apply, QMat.diag_apply, finsum_eq_sum_of_fintype,
    mul_smul, apply_ite star]
  rw [Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul]

lemma scale_case (B : Edges ι Packet) (D : HMat ι) (s : ι → ℝ) (hs : 0 ≤ s)
    (hsupp : ∀ i, s i ≠ 1 → ∀ j, B i j = 0) :
    S.center B (D.push (HMat.diag s).mat) = (∏ i, s i ^ 2) * S.center B D := by
  by_cases h : ∃ i, s i = 0
  · obtain ⟨i,hi⟩ := h
    rw [S.vanish B (i := i), Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    simp only [widths, HMat.diagonal, push_diag, hi]
    simp
  let r i := Real.log (s i) + Real.log (s i)
  have hs' i := Real.exp_log (lt_of_le_of_ne' (hs i) (fun e => h ⟨i,e⟩))
  have hr i : Real.exp (r i) = s i * s i := by rw [Real.exp_add, hs']
  have hr' i j : Real.exp ((r i + r j)/2) = s i * s j := by
    rw [show (r i + r j)/2 = Real.log (s i) + Real.log (s j) from by unfold r; ring,
      Real.exp_add, hs', hs']
  have hB : B.rescale r = B := by
    apply Edges.ext; intro i j
    by_cases hi : s i = 1
    · by_cases hj : s j = 1
      · simp [r, hi, hj]
      · have hz : B i j = 0 := by rw [← Edges.flip, hsupp _ hj, star_zero]
        simp [hz]
    · simp [hsupp _ hi]
  obtain ⟨g,A,hD⟩ := S.recoverD D
  have hD' : Centering a atTop g (fun n => (A n).rescale r)
      (fun _ i => Real.exp (r i) * widths a D i) (D.push (HMat.diag s).mat) := by
    apply Centering.of_entries'
    · intro i
      rw [push_diag, ← coe_widths_div S.pos D]
      simp only [mul_div_assoc, hr]
      rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      exact tendsto_const_nhds
    · intro i j hij
      simp only [push_diag, Edges.rescale_apply, Packet.q_biscale, hr']
      exact (hD.q hij).const_smul _
    · intro i j
      simp only [Edges.rescale_apply, Packet.δ_biscale]
      simpa only [mul_zero] using (hD.δ i j).const_mul (Real.exp ((r i + r j)/2))
    · intro i j hij
      simp only [Edges.rescale_apply, Packet.comass_biscale]
      simpa only [mul_zero] using (hD.comass hij).const_mul (Real.exp (r i))
  apply tendsto_nhds_unique (S.isC B _ hD')
  refine ((S.isC B D hD).const_mul _).congr' (.of_forall fun n => ?_)
  simpa only [Edges.rescale_add,hB,Real.exp_sum,hr,pow_two] using
    (S.v_scale (B + A n) (widths a D) r).symm

end

lemma sec_case [Finite ι] (B : Edges ι Packet)
    (D : HMat ι) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + wdiag a (atOne i s)) - S.center B D ∈
      Set.Icc 0 (s * S.center (B.erase i) (D.select Subtype.val)) := by
  obtain ⟨_,A,h⟩ := S.recoverD D
  have ht := (S.isC B _ (h.shift_const (atOne i s))).sub (S.isC B _ h)
  have ht' := (S.isC (B.erase i) _ (h.erase i)).const_mul s
  have hv n := S.v_secant (B + A n) (widths a D) i hs
  constructor
  · exact ge_of_tendsto' ht fun n => (hv n).1
  · exact le_of_tendsto_of_tendsto' ht ht' fun n => (hv n).2

lemma cv_case [Finite ι] (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.center B (D + wdiag a (atOne i s))) := by
  obtain ⟨_,A,h⟩ := S.recoverD D
  have ht s := S.isC B _ (h.shift_const (atOne i s))
  refine ⟨convex_univ, fun x hx y hy s t hs ht' hst => ?_⟩
  exact le_of_tendsto_of_tendsto' (ht _) (((ht x).const_smul s).add ((ht y).const_smul t))
    fun n => (S.v_convex _ _ i).2 hx hy hs ht' hst

public theorem base : S.BaseLaw where
  isCenter := S.isC
  continuous_center := S.cont
  center_nonneg B D := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    exact ge_of_tendsto' (S.isC B _ h) fun _ => S.v_nonneg ..
  center_bound B D := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    exact le_of_tendsto' (S.isC B _ h) fun _ => S.v_bound ..
  center_le_budget B D := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    exact le_of_tendsto' (S.isC B _ h) fun _ => S.v_budget ..
  center_eq_zero := S.vanish
  center_wdiag := S.diagonalCase
  center_wdiag_zero _ := by rw [S.diagonalCase, S.v_zero]
  center_reindex B D f := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    symm
    apply tendsto_nhds_unique (S.isC B _ h)
    exact (S.isC _ _ (h.submatrix f f.injective)).congr'
      (.of_forall fun _ => S.v_reindex _ f _)
  center_block B B' D D' := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    obtain ⟨_,_,h'⟩ := S.recoverD D'
    apply tendsto_nhds_unique (S.isC _ _ (h.block_zero h'))
    refine ((S.isC B _ h).mul (S.isC B' _ h')).congr' (.of_forall fun _ => ?_)
    dsimp only
    rw [← Edges.block_add, add_zero, S.v_block]
  center_secant := S.sec_case
  center_convex := S.cv_case
  center_scale := S.scale_case

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
