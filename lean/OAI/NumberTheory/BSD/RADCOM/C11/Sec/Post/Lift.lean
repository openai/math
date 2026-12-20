module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Spec
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.EI
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Post.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SystemClosed
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
import OAI.NumberTheory.BSD.RADCOM.C05.EI.IntProbe
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Integral

noncomputable section

open MeasureTheory Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Set hiding pair_comm

namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid

open Sheet Energy

variable {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] {V : C.Ob}
  {g : Grid V I Λ} {A : Atlas I Λ}

open scoped ENNReal

namespace SurfaceData

private lemma antitone_limit (f : ℕ → ℝ → ℝ)
    (ha : ∀ t, Antitone (fun n ↦ f n t)) (hi : ∀ n, Integrable (f n))
    (b : ℝ) (hb : ∀ n, b ≤ ∫ t, f n t) :
    ∃ r : ℝ → ℝ, Integrable r ∧ (b ≤ ∫ t, r t) ∧
      ∀ᵐ t ∂volume, (∀ n, r t ≤ f n t) ∧ ∀ c, (∀ n, c ≤ f n t) → c ≤ r t := by
  let d := fun (n : ℕ) t ↦ ENNReal.ofReal (f 0 t - f n t)
  let D := fun t ↦ ⨆ n, d n t
  have dm (n) : AEMeasurable (d n) volume :=
    ((hi 0).sub (hi n)).aemeasurable.ennreal_ofReal
  have H : AEMeasurable D volume := .iSup dm
  have bound : ∫⁻ t, D t ≤ ENNReal.ofReal ((∫ t, f 0 t) - b) := by
    rw [lintegral_iSup' dm (.of_forall (fun t _ _ hn ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (ha t hn))))]
    refine iSup_le fun n ↦ ?_
    unfold d
    rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume) (f := fun t ↦ f 0 t - f n t)
      (show Integrable (fun t ↦ f 0 t - f n t) from (hi 0).sub (hi n))
      (.of_forall fun t ↦ sub_nonneg.mpr (ha t n.zero_le)),
      integral_sub (hi 0) (hi n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (hb n))
  have ne := (bound.trans_lt ENNReal.ofReal_lt_top).ne
  have ae := ae_lt_top' H ne
  have hi' := integrable_toReal_of_lintegral_ne_top H ne
  refine ⟨fun t ↦ f 0 t - (D t).toReal,(hi 0).sub hi',?_,?_⟩
  · have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hb 0))] at hh
    rw [integral_sub (hi 0) hi', integral_toReal H ae]
    exact le_sub_comm.mp hh
  · filter_upwards [ae] with t ht
    constructor
    · intro n
      exact sub_le_comm.mp ((ENNReal.ofReal_le_iff_le_toReal ht.ne).mp
        (le_iSup (fun n ↦ d n t) n))
    · intro c hc
      have hh : D t ≤ ENNReal.ofReal (f 0 t - c) :=
        iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (hc n))
      have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hc 0))] at hh'
      exact le_sub_comm.mp hh'

variable (h : g.SurfaceData A) (x : I → ℤ)

lemma delta_lift (P : F V.Lat) (b : ℝ)
    (hb : ∀ n, b ≤ (h.U x n).fd P) :
    (g.deltaLat A x).Adm P ∧ b ≤ (g.deltaLat A x).fd P := by
  have ha (t) : Antitone (fun n ↦ (h.U x n).slab P t) := by
    intro m n hn
    simp only [Deg.slab, h.U_top]
    exact sub_le_sub (h.scores.anti x (cut P t).property hn) le_rfl
  obtain ⟨r,hi,hr,hae⟩ := antitone_limit _ ha (fun n ↦ (h.U_adm x n P).integrable) b hb
  have key : ∀ᵐ t ∂volume, (g.deltaLat A x).Reg (cut P t) ∧
      r t = (g.deltaLat A x).slab P t := by
    filter_upwards [hae] with t ht
    simp only [Deg.slab, h.U_top, le_sub_iff_add_le] at ht
    obtain ⟨hok,hle⟩ := h.hypo x _ ht.1
    exact ⟨hok,(le_sub_iff_add_le.mpr hle).antisymm
      (ht.2 _ (fun n ↦ by rw [sub_add_cancel]; exact h.le_U x n _ hok))⟩
  have he : r =ᵐ[volume] (g.deltaLat A x).slab P := key.mono fun _ ht ↦ ht.2
  exact ⟨⟨key.mono (fun _ ht ↦ ht.1),hi.congr he⟩,hr.trans_eq (integral_congr_ae he)⟩

variable [C.Ab] [DeltaQuad]

lemma delta_dot {Y} (hY : (g.dLat A).Reg Y) :
    (zSq x).dot ((g.dLat A).deg Y) = (g.deltaLat A x).deg Y :=
  (Beta.sq_dot ..).trans (DeltaQuad.quad hY x)

include h in
lemma d_closed : (g.dLat A).EClosed := by
  have he : {p | (g.dLat A).Reg p.1 ∧ p.2 ≤ (g.dLat A).deg p.1} =
      ⋂ z, {p : V.Lat × (1 : Beta).Form I |
        (g.deltaLat A z).Reg p.1 ∧ (zSq z).dot p.2 ≤ (g.deltaLat A z).deg p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨hp,hp'⟩ z
      rw [← delta_dot z hp]
      exact ⟨hp z, Form.monotone_dot (Beta.sq_nonneg _ _) hp'⟩
    · intro hp
      have hr : (g.dLat A).Reg p.1 := fun z ↦ (hp z).1
      refine ⟨hr,Form.le_iff_quad_int.mpr fun z ↦ ?_⟩
      rw [← Beta.sq_dot, ← Beta.sq_dot]
      exact (hp z).2.trans_eq (delta_dot z hr).symm
  rw [Deg.EClosed, he]
  exact isClosed_iInter fun z ↦
    (h.deltaLat_full z).closed.preimage (continuous_fst.prodMk
      ((zSq z).dot.continuous_of_finiteDimensional.comp continuous_snd))

variable [SectionBasic]

include h in
lemma d_system : (g.dLat A).ESystem := by
  have hf := g.dFacts A
  have base : (g.dLat A).EBase := {
    sup := fun h₁ h₂ ↦ hf.law.sup h₁ h₂
    inf := fun h₁ h₂ ↦ hf.law.inf h₁ h₂
    supermod := fun h₁ h₂ ↦ hf.law.supermod h₁ h₂
    bot := hf.law.bot
    deg_bot := hf.law.deg_bot
    top := hf.reg_full
  }
  refine ⟨⟨base,?_⟩,h.d_closed⟩
  let M := ∑ i, ‖A.cost i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M * √(rate (F V.Lat)), fun P hP ↦ Form.le_iff_probe.mpr fun p ↦ ?_⟩
  have hP' := base.adm hP
  let X := p.sq
  have hX : 0 ≤ X := p.sq_nonneg
  have hX1 : 0 ≤ X.dot 1 := by
    simpa using Form.monotone_dot hX (zero_le_one' _)
  let r := M * X.dot 1
  have hr : 0 ≤ r := mul_nonneg hM hX1
  have hb (i) : |X.dot (A.cost i)| ≤ r :=
    (Form.abs_dot_le_of_nonneg hX _).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j ↦ ‖A.cost j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
        hX1)
  have hs : ((g.dLat A).test X).fd P ≤ d1 P 0 * r := by
    rw [← integral_dist_cut, ← integral_mul_const]
    refine integral_mono_ae (hP'.test X).integrable
      ((integrable_dist_cut P 0).mul_const r) ?_
    filter_upwards [hP'.ae] with t ht
    rw [Deg.slab, cut_zero]
    split
    · rw [dist_top, sub_le_iff_le_add', ← sub_le_iff_le_add,
        sub_eq_add_neg, ← mul_neg]
      exact hf.bound' ht hX (fun i ↦ (abs_le.mp (hb i)).1)
    · rw [dist_bot, sub_zero]
      exact hf.bound ht hX (fun i ↦ (abs_le.mp (hb i)).2)
  rw [← hP'.fd_test, map_smul, smul_eq_mul]
  exact hs.trans ((mul_le_mul_of_nonneg_right (d1_le P 0) hr).trans_eq (by
    change _ * (M * X.dot 1) = M * _ * dist P 0 * X.dot 1
    ring))

include h

omit h [SectionBasic] in
lemma test_subdegree :
    ((g.dLat A).test (zSq x)).Subdegree (g.deltaLat A x) where
  reg hy := hy x
  eq hy := delta_dot x hy

lemma delta_fd {P} (hP : (g.dLat A).Adm P) :
    (zSq x).dot ((g.dLat A).fd P) = (g.deltaLat A x).fd P :=
  (hP.fd_test _).symm.trans
    ((test_subdegree (g := g) (A := A) x).fd h.d_system.top (hP.test _))

/-- Every finite score is an upper bound on admissible flags. -/
lemma U_upper {P} (hP : (g.dLat A).Adm P) (n) :
    (zSq x).dot ((g.dLat A).fd P) ≤ (h.U x n).fd P := by
  rw [h.delta_fd x hP]
  exact h.fd_le_U x n ((test_subdegree (g := g) (A := A) x).adm h.d_system.top (hP.test _))

lemma adm_of_delta (P : F V.Lat) (hp : ∀ z, (g.deltaLat A z).Adm P) :
    (g.dLat A).Adm P := by
  have ae : ∀ᵐ t ∂volume, (g.dLat A).Reg (cut P t) :=
    ae_all_iff.mpr (fun z ↦ (hp z).ae)
  have hi (z) : Integrable (((g.dLat A).test (zSq z)).slab P) := by
    apply (hp z).integrable.congr
    filter_upwards [ae] with t ht
    rw [Deg.slab, Deg.slab, (test_subdegree (g := g) (A := A) z).eq ht,
      (test_subdegree (g := g) (A := A) z).eq h.d_system.top]
  refine (h.d_system.adm_testPD Form.pd_one).mp ⟨ae,?_⟩
  let e (i : I) : I → ℤ := Pi.single i 1
  have trace : ∑ i, zSq (e i) = 1 := by
    refine Eq.trans ?_ (Beta.sum_sq_single (I := I) 1)
    refine Finset.sum_congr rfl fun i _ ↦ congrArg ((1 : Beta).sq) (funext fun j ↦ ?_)
    simp [e,Pi.single_apply]
  apply (integrable_finsetSum Finset.univ (fun i _ ↦ hi (e i))).congr
  refine Eventually.of_forall fun t ↦ ?_
  simp only [Deg.slab_test, ← trace, map_sum, LinearMap.sum_apply]

theorem d_lift (P : F V.Lat) (b : (I → ℤ) → ℝ)
    (hb : ∀ z n, b z ≤ (h.U z n).fd P) :
    (g.dLat A).Adm P ∧ ∀ z, b z ≤ (zSq z).dot ((g.dLat A).fd P) := by
  have hd (z) := h.delta_lift z P _ (hb z)
  have hp := h.adm_of_delta P (fun z ↦ (hd z).1)
  exact ⟨hp,fun z ↦ (hd z).2.trans_eq (h.delta_fd z hp).symm⟩

end SurfaceData

public theorem provide_sectionEval [SurfaceTheorem] [DeltaQuad] [SectionBasic] : SectionEval := by
  constructor
  intro C _ _ _ _ V I Λ _ _ _ g A P b test
  obtain ⟨h⟩ := (SurfaceTheorem.surface g A).data
  refine h.d_lift P b (fun z n ↦ ?_)
  obtain ⟨s,c,hc,X,hX,hU⟩ := h.U_presentation z n
  rw [(hU _).2]
  exact test z s c X hX (fun Q hQ ↦ (h.U_upper z hQ n).trans_eq (hU Q).2)

namespace SurfaceData

variable (h : g.SurfaceData A)
  [C.Ab] [DeltaQuad] [SectionBasic]

include h

/-- The surface inequality lifts to d, certifies scalar optimum as chart
optimum, and thus calls agree. -/
theorem payoff (x) {J : Type} [Fintype J] {Y : J → V.Lat}
    (hY : ∀ j, (g.dLat A).Reg (Y j)) {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    let D := ((g.dLat A).test (zSq x)).charges (fun j ↦ indic (Y j)) a
    let S := g.charLat A x Y a
    let P := S.opt
    (g.dLat A).Adm P ∧ D.IsOpt P ∧ D.H = S.H ∧
    ∀ y r, g.payment A x y (fun j ↦ (Y j).val) a r ≤
      (zSq y).dot ((g.dLat A).fd P) + ∑ j, a j * (r j : ℝ)^2 * pair (indic (Y j)) P := by
  intro D S P
  have pay (r) := h.d_lift P _ (fun y n ↦
    sub_le_iff_le_add.mpr (h.payment_le x y hY ha r n))
  have hs : D.Subdegree S := (test_subdegree x).charges _ _
  have hS : S.EGood := h.char_good x Y ha
  have hD : D.EBase :=
    (h.d_system.toEBase.test (Beta.sq_nonneg _ _)).charges _ ha
  have haD : D.Adm P := ((pay 0).1.test _).charges _ _
  refine ⟨(pay 0).1,hs.isOpt hD haD hS.isOpt,?_,fun y r ↦
    sub_le_iff_le_add.mp ((pay r).2 y)⟩
  have ho := hs.opt hD hS.toEFin (hs.energy_eq_of_opt hD haD hS.isOpt)
  have hf : D.EFin := ⟨hD,hs.small hS.small⟩
  funext t
  rw [← hf.flag_call, ho, hS.flag_call]

theorem integralBound : (g.dLat A).IntegralBound (g.euler A) () := by
  intro x J _ Y hY a ha
  obtain ⟨hp,ho,_,hpay⟩ := h.payoff x hY ha
  refine ⟨_,hp,ho, fun y r ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hpay y r)
  unfold payment
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)) rfl
  intro j _
  congr 1
  have he : y + r j • x = fun k ↦ y k + r j * x k := by ext; simp
  rw [he]
  exact delta_dot _ (hY j)

end SurfaceData

public theorem provide_sectionEI [SurfaceTheorem] [DeltaQuad] [SectionBasic] : SectionEI := by
  constructor
  intro C _ _ _ _ V I Λ _ _ _ g A
  obtain ⟨h⟩ := (SurfaceTheorem.surface g A).data
  refine ⟨h.integralBound.ei h.d_system.toEGrowth ?_ rfl,h.d_system.closed⟩
  exact Euler.IsSymm.sum fun _ _ ↦ (Form.Q_symm _ _).smul _

public theorem provide_deltaCalls [SurfaceTheorem] [DeltaQuad] [SectionBasic] : DeltaCalls := by
  constructor
  intro C _ _ _ _ V I Λ _ _ _ g A x J _ Z a hZ ha
  obtain ⟨h⟩ := (SurfaceTheorem.surface g A).data
  let Y (j) : V.Lat := ⟨Z j,d_le (hZ j)⟩
  have hY (j) : (g.dLat A).Reg (Y j) := hZ j
  refine Eq.trans ?_ ((h.payoff x hY ha).2.2.1.trans (g.charLat_copy A x Y a).H.symm)
  exact LatCopy.H {
    le := fun hy ↦ d_le hy
    reg := fun _ ↦ .rfl
    eq := fun W ↦ by
      rw [Deg.addCuts_deg, Deg.deg_charges]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [pair_indic, smul_eq_mul, mul_comm _ (a j), inf_comm (Y j)]
      rfl
  }

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
