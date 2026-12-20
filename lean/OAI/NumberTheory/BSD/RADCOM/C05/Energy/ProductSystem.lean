module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Product
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SystemClosed

/-!
# Products, closedness and growth

* Projection to factors
* Characterization of admissibility
* The quantitative growth bound
* Testing before/after grading

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open OAI.NumberTheory.ShaFiniteness.WProd Energy

variable {B : Blocks} {v : Dims B}

section Product
variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
    (w : ι → {r : ℝ // 0 < r})

section Scalar
variable {d : ∀ i, Deg (L i) ℝ}

lemma eGood_wprod (h : ∀ i, (d i).EGood) : (wprod w d).EGood :=
  (full_wprod w (fun i => (h i).full)).eGood
    (eFin_wprod w (fun i => (h i).toEFin)).small

variable {w}

lemma eClosed_real_of_wprod (h : ∀ i, (d i).EBase) (g : (wprod w d).EClosed) (i) :
    (d i).EClosed := by
  classical
  let f : L i → WProd L w := fun x => WProd.mk (Function.update ⊥ i x)
  have fi x : f x i = x := by simp [f]
  have fj x j (hj : j ≠ i) : f x j = ⊥ := Function.update_of_ne hj _ _
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => WProd.tendsto_iff.mpr fun j => ?_
    obtain rfl | hj := eq_or_ne j i
    · simp_rw [fi]; exact tendsto_id
    · simp_rw [fun y => fj y _ hj]; exact tendsto_const_nhds
  have reg x : (wprod w d).Reg (f x) ↔ (d i).Reg x := by
    rw [reg_wprod]
    refine ⟨fun hx => fi x ▸ hx i, fun hx j => ?_⟩
    obtain rfl | hj := eq_or_ne j i
    · rwa [fi]
    · rw [fj _ _ hj]
      exact (h j).bot
  have deg x : (wprod w d).deg (f x) = (w i).1 * (d i).deg x := by
    rw [deg_wprod, Finset.sum_eq_single i]
    · rw [fi, smul_eq_mul]
    · intro j _ hj
      rw [fj _ _ hj, (h j).deg_bot, smul_zero]
    · simp
  have ct : Continuous (fun p : L i × ℝ => (f p.1, (w i).1 * p.2)) := by fun_prop
  unfold EClosed at g ⊢
  simpa only [preimage_ofPred_eq, reg, deg, mul_le_mul_iff_right₀ (w i).2] using g.preimage ct

lemma eGood_of_wprod (h : ∀ i, (d i).EBase) (g : (wprod w d).EGood) (i) :
    (d i).EGood :=
  ⟨eFin_of_wprod h g.small i, eClosed_real_of_wprod h g.closed i⟩

lemma adm_wprod_real_iff (h : ∀ i, (d i).EGood) {x : F (WProd L w)} :
    (wprod w d).Adm x ↔ ∀ i, (d i).Adm (get x i) := by
  refine ⟨fun hx i => ?_, adm_wprod⟩
  obtain ⟨y, hy, ht, hf⟩ := (eGood_wprod w h).approx hx
  have ho : Tendsto (fun n => (wprod w d).obj (y n)) atTop (𝓝 ((wprod w d).obj x)) :=
    hf.sub (((continuous_size.continuousAt.tendsto.comp ht).pow 2).div_const _)
  have ht' : Tendsto (fun n => get (y n) i) atTop (𝓝 (get x i)) :=
    tendsto_pi_nhds.mp (continuous_get.continuousAt.tendsto.comp ht) i
  refine ((h i).fClosed.limit ht'
    (tendsto_const_nhds (x := (d i).s) |>.sub
      ((tendsto_const_nhds (x := (wprod w d).s) |>.sub ho).div_const (w i).1))
    (.of_forall fun n => ?_)).1
  have had := (hy n).adm_get fun i => (h i).toEBase
  refine ⟨had i, le_trans (b := (d i).obj (get (y n) i)) ?_ ?_⟩
  · rw [s_wprod w fun i => (h i).toEFin, obj_wprod had, ← Finset.sum_sub_distrib,
      sub_le_comm, le_div_iff₀' (w i).2, mul_sub]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left ((h j).obj_le (had j)) (w j).2.le))
      (Finset.mem_univ i)
  · rw [obj]
    exact sub_le_self _ (by positivity)

variable (w)

lemma sigma_sq_wprod (h : ∀ i, (d i).EFin) :
    (wprod w d).sigma ^ 2 = ∑ i, (w i).1 * (d i).sigma ^ 2 := by
  rw [(eFin_wprod w h).sigma_sq, s_wprod w h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).sigma_sq]; ring

lemma eBound_real_wprod {c : ι → ℝ} (h : ∀ i, (d i).EBound (c i)) :
    (wprod w d).EBound √(∑ i, (w i).1 * c i ^ 2) := by
  have k i := (h i).eFin
  apply (eFin_wprod w k).bound.mono
  apply Real.le_sqrt_of_sq_le
  rw [sigma_sq_wprod w k]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sigma_nonneg _) (h i).sigma_le _) (w i).2.le

variable {w}
lemma eBound_real_of_wprod (h : ∀ i, (d i).EBase) {c : ℝ} (g : (wprod w d).EBound c) (i) :
    (d i).EBound (c / √(w i).1) := by
  have k := eFin_of_wprod h g.eFin.small
  apply (k i).bound.mono
  rw [le_div_iff₀' (Real.sqrt_pos.mpr (w i).2)]
  apply le_trans _ g.sigma_le
  apply le_of_sq_le_sq _ (sigma_nonneg _)
  rw [mul_pow, Real.sq_sqrt (w i).2.le, sigma_sq_wprod w k]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (w j).2.le (sq_nonneg (d j).sigma))
    (Finset.mem_univ i)

end Scalar

variable (d : ∀ i, Deg (L i) (Form v))

omit [∀ i, RankLat (L i)] in
lemma wprod_test (X : Form v) :
    (wprod w d).test X = wprod w (fun i => (d i).test X) := by
  ext x
  · rfl
  · simp [deg_test, deg_wprod]

lemma wprod_side {J : Type*} [Fintype J] (f : J → F (WProd L w)) (a) :
    (wprod w d).side f a = wprod w (fun i => (d i).side (fun j => get (f j) i) a) := by
  simp only [side, wprod_test, wprod_charges]

variable {d}

lemma eBound_wprod {c : ι → ℝ} (h : ∀ i, (d i).EBound (c i)) :
    (wprod w d).EBound √(∑ i, (w i).1 * c i ^ 2) := by
  rw [(eBase_wprod w fun i => (h i).toEBase).eBound_iff (Real.sqrt_nonneg _)]
  intro p
  have hn : 0 ≤ p.sq.dot 1 := Form.dot_nonneg p.sq_nonneg zero_le_one
  rw [wprod_test]
  have hh := eBound_real_wprod w fun i => (h i).test p.sq_nonneg
  simpa only [mul_pow, ← mul_assoc, ← Finset.sum_mul, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq hn] using hh

variable {w} in
lemma eBound_of_wprod (h : ∀ i, (d i).EBase) {c : ℝ} (g : (wprod w d).EBound c) (i) :
    (d i).EBound (c / √(w i).1) := by
  rw [(h i).eBound_iff (div_nonneg g.nonneg (Real.sqrt_nonneg _))]
  intro p
  rw [div_mul_eq_mul_div]
  apply eBound_real_of_wprod (w := w) (fun i => (h i).test p.sq_nonneg) _ i
  rw [← wprod_test]
  exact g.test p.sq_nonneg

lemma eGrowth_wprod (h : ∀ i, (d i).EGrowth) : (wprod w d).EGrowth := by
  choose c hc using fun i => (h i).bound
  exact (eBound_wprod w hc).eGrowth

lemma eSystem_wprod (h : ∀ i, (d i).ESystem) : (wprod w d).ESystem where
  toEGrowth := eGrowth_wprod w fun i => (h i).toEGrowth
  closed := eClosed_of_tests fun X hX => by
    rw [wprod_test]
    exact (eGood_wprod w fun i => (h i).testPD hX).closed

variable {w}

lemma eGrowth_of_wprod (h : ∀ i, (d i).EBase) (g : (wprod w d).EGrowth) (i) :
    (d i).EGrowth := by
  obtain ⟨c, hc⟩ := g.bound
  exact (eBound_of_wprod h hc i).eGrowth

lemma eSystem_of_wprod (h : ∀ i, (d i).EBase) (g : (wprod w d).ESystem) (i) :
    (d i).ESystem where
  toEGrowth := eGrowth_of_wprod h g.toEGrowth i
  closed := eClosed_of_tests fun X hX =>
    eClosed_real_of_wprod (w := w) (fun i => (h i).test hX.nonneg)
      (by rw [← wprod_test]; exact (g.testPD hX).closed) i

lemma adm_wprod_iff (h : ∀ i, (d i).ESystem) {x : F (WProd L w)} :
    (wprod w d).Adm x ↔ ∀ i, (d i).Adm (get x i) := by
  rw [← (eSystem_wprod w h).adm_testPD Form.pd_one, wprod_test,
    adm_wprod_real_iff fun i => (h i).testPD Form.pd_one]
  exact forall_congr' fun i => (h i).adm_testPD Form.pd_one

end Product

section Grade

variable {L : Type*} [RankLat L] (d : Deg L (Form v)) (X : Form v) (c : FChain L)

lemma interval_test (a b : L) :
    (d.interval a b).test X = (d.test X).interval a b := by
  ext
  · rfl
  · simp [deg_test]

lemma layerD_test (i) :
    (d.layerD c i).test X = (d.test X).layerD c i :=
  interval_test ..

lemma grade_test :
    (d.grade c).test X = (d.test X).grade c := by
  simp only [grade, wprod_test, interval_test]

lemma test_avg : (d.test X).avg = X.dot d.avg := by
  simp [avg, deg_test]

lemma test_means (i) : (d.test X).means c i = X.dot (d.means c i) := by
  rw [means, ← layerD_test, test_avg, means]

@[simp] lemma chainReg_test :
    (d.test X).ChainReg c ↔ d.ChainReg c :=
  ⟨fun h => ⟨h.lo, h.hi⟩, fun h => ⟨h.lo, h.hi⟩⟩

variable {d c}

lemma ChainReg.test (h : d.ChainReg c) : (d.test X).ChainReg c :=
  (chainReg_test ..).mpr h

lemma EClosed.interval {V : Type*} [NormedAddCommGroup V] [Preorder V]
    [IsOrderedAddMonoid V] {d : Deg L V} (h : d.EClosed)
    (a b : L) [Fact (a ≤ b)] :
    (d.interval a b).EClosed := by
  have hc : Continuous (fun x : Icc a b × V => ((x.1 : L), x.2 + d.deg a)) := by fun_prop
  unfold EClosed at h ⊢
  simpa only [reg_interval, deg_interval, le_sub_iff_add_le, preimage_ofPred_eq] using
    h.preimage hc

lemma ESystem.full_grade_test {X : Form v} (h : d.ESystem) (hc : d.ChainReg c) (hX : X.PD) :
    ((d.grade c).test X).Full := by
  rw [grade_test]
  exact (h.testPD hX).full.grade (hc.test _)

lemma ESystem.closed_grade (h : d.ESystem) (hc : d.ChainReg c) : (d.grade c).EClosed :=
  eClosed_of_tests fun _ hX => (h.full_grade_test hc hX).closed

lemma EBase.eSystem_layerD (h : d.EBase) (hc : d.ChainReg c) (g : (d.grade c).ESystem) (i) :
    (d.layerD c i).ESystem :=
  eSystem_of_wprod (h.eBase_layerD hc) g i

section
variable {d : Deg L ℝ}

lemma EGood.eGood_grade (h : d.EGood) (hc : d.ChainReg c) (g : (d.grade c).Small) :
    (d.grade c).EGood :=
  (h.full.grade hc).eGood g

lemma EBase.eGood_layerD (h : d.EBase) (hc : d.ChainReg c) (g : (d.grade c).EGood) (i) :
    (d.layerD c i).EGood :=
  eGood_of_wprod (h.eBase_layerD hc) g i

end

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : Deg L V} {x : F c.Gr}

lemma FinReg.grade_translate (hx : (d.grade c).FinReg x) (a : c.ι → ℝ) :
    (d.grade c).FinReg (WProd.translate a x) :=
  FinReg.translate hx a

lemma FinReg.fd_grade_translate [CompleteSpace V] [Preorder V] [IsOrderedAddMonoid V]
    (hx : (d.grade c).FinReg x) (h : d.EBase) (hc : d.ChainReg c) (a : c.ι → ℝ) :
    (d.grade c).fd (WProd.translate a x) =
      (d.grade c).fd x + (d.grade c).fd (c.center a) :=
  FinReg.fd_translate (h.eBase_layerD hc) hx a

end

lemma EBase.grade_translate (h : d.EBase) (hc : d.ChainReg c) (g : (d.grade c).ESystem)
    {x : F c.Gr} (hx : (d.grade c).Adm x) (a : c.ι → ℝ) :
    (d.grade c).Adm (translate a x) ∧
    (d.grade c).fd (translate a x) = (d.grade c).fd x + (d.grade c).fd (c.center a) := by
  have hx' := (adm_wprod_iff (h.eSystem_layerD hc g)).mp hx
  exact ⟨adm_translate (h.eBase_layerD hc) hx' a, fd_translate (h.eBase_layerD hc) hx' a⟩

lemma EBase.grade_translate_real {d : Deg L ℝ}
    (h : d.EBase) (hc : d.ChainReg c) (g : (d.grade c).EGood)
    {x : F c.Gr} (hx : (d.grade c).Adm x) (a : c.ι → ℝ) :
    (d.grade c).Adm (translate a x) ∧
    (d.grade c).fd (translate a x) = (d.grade c).fd x + (d.grade c).fd (c.center a) := by
  have hx' := (adm_wprod_real_iff (h.eGood_layerD hc g)).mp hx
  exact ⟨adm_translate (h.eBase_layerD hc) hx' a, fd_translate (h.eBase_layerD hc) hx' a⟩

end Grade

end OAI.NumberTheory.BSD.RADCOM.Deg
