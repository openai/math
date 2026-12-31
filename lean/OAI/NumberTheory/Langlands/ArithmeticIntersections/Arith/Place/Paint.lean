module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CellAPI
public import OAI.Probability.Langlands.CappedBasic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Paint calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Paint

open Probability.Langlands

open Filter _root_.MeasureTheory
open scoped Ac _root_.Topology

variable {R : Arith} {v : R.Place} [v.Central]
variable {X Y Z W : R.Bundle}

abbrev Hom (v : R.Place) [v.Central] (X Y : R.Bundle) :=
  Mor (v.atL X.inB) (v.atL Y.inB)

def atStage (A : v.Paint X) (B : v.Paint Y) (f : Hom v X Y) (n : ℕ) : Hom v X Y :=
  (A.boost n).hom ≫ₐ f ≫ₐ (B.boost n).inv

variable [LocalSingAPI R]

lemma capped {D E : v.L} (e : v.Eval) (f : Mor D E) : Capped (v.singLaw e f) where
  finite := inferInstance
  cap := (v.exists_hasBound f).imp fun _ hb => v.singLaw_ceiling e hb

lemma singCall_id (e : v.Eval) (X : R.Bundle) (t : ℝ) :
    v.singCall e (aid (v.atL X.inB)) t = X.rank * max (-t) 0 := by
  rw [singCall, v.singLaw_aid, callPayoff_smul_measure, callPayoff_dirac,
      zero_sub]
  congr 1
  exact ENNReal.toReal_ofReal (R.rank_nonneg _)

lemma valid_zero : (0 : v.Paint X).Valid := by
  refine fun ε he => ⟨0, fun _ _ _ _ e => ?_⟩
  change v.singCall _ (aid _ ≫ₐ aid _) _ ≤ _
  simpa [singCall_id] using he.le

namespace Valid

variable {A : v.Paint X} {B : v.Paint Y} {C : v.Paint Z}

lemma uniform (hA : A.Valid) (hB : B.Valid) (f : Hom v X Y) :
    TendstoUniformly (fun n (x : v.Eval × ℝ) => v.singCall x.1 (A.atStage B f n) x.2)
      (fun x => A.call B x.1 f x.2) atTop := by
  have h : UniformCauchySeqOn (fun n (x : v.Eval × ℝ) =>
      v.singCall x.1 (A.atStage B f n) x.2) atTop Set.univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
    obtain ⟨M,hM⟩ := hA (ε/3) (by positivity)
    obtain ⟨N,hN⟩ := hB (ε/3) (by positivity)
    refine ⟨max M N, ?_⟩
    rintro m hm n hn ⟨e,t⟩ -
    have step i (hi : max M N ≤ i) j (hj : max M N ≤ j) :
        v.singCall e (A.atStage B f i) t - v.singCall e (A.atStage B f j) t < ε := by
      let p := (A.boost i).hom ≫ₐ (A.boost j).inv
      let q := (B.boost j).hom ≫ₐ (B.boost i).inv
      let g := A.atStage B f j
      have w : p ≫ₐ g ≫ₐ q = A.atStage B f i := by simp [p,q,g,atStage]
      have s := v.singCall_seq e p (g ≫ₐ q) 0 t
      have s' := v.singCall_seq e g q t 0
      rw [w, zero_add] at s
      rw [add_zero] at s'
      linarith only [s, s', he,
        hM i (max_le_iff.mp hi).1 j (max_le_iff.mp hj).1 e,
        hN j (max_le_iff.mp hj).2 i (max_le_iff.mp hi).2 e]
    exact Real.dist_eq .. ▸ abs_sub_lt_iff.mpr ⟨step m hm n hn, step n hn m hm⟩
  exact tendstoUniformlyOn_univ.mp <| h.tendstoUniformlyOn_of_tendsto fun _ hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchySeq hx))

lemma tendsto (hA : A.Valid) (hB : B.Valid) (e : v.Eval) (f : Hom v X Y) (t) :
    Tendsto (fun n => v.singCall e (A.atStage B f n) t) atTop (𝓝 (A.call B e f t)) :=
  (hA.uniform hB f).tendsto_at (e,t)

lemma continuous (hA : A.Valid) (hB : B.Valid) (f : Hom v X Y) (t) :
    Continuous fun e => A.call B e f t :=
  ((hA.uniform hB f).comp (fun e => (e,t))).continuous
    (.of_forall fun _ => v.continuous_singCall _ _)


lemma shape (hA : A.Valid) (hB : B.Valid) (e : v.Eval) (f : Hom v X Y) :
    CallShape (A.call B e f) where
  nonneg t := ge_of_tendsto' (hA.tendsto hB e f t) fun _ => callPayoff_nonneg ..
  anti _ _ h := le_of_tendsto_of_tendsto' (hA.tendsto hB e f _) (hA.tendsto hB e f _)
    (fun _ => (capped ..).secants.antitone h)
  continuous := ((hA.uniform hB f).comp (fun t => (e,t))).continuous
    (.of_forall fun _ => (capped ..).continuous)
  tendsto := by
    refine ((hA.uniform hB f).comp (fun t => (e,t))).tendsto_of_eventually_tendsto
      (.of_forall fun n => ?_) tendsto_const_nhds
    obtain ⟨a,h⟩ := (capped e (A.atStage B f n)).cap
    exact tendsto_const_nhds.congr'
      ((eventually_ge_atTop a).mono fun _ h' => ((capped ..).call_eq_zero.mpr
        (measure_mono_null (Set.Ioi_subset_Ioi h') h)).symm)
  convex := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb w => ?_⟩
    exact le_of_tendsto_of_tendsto' (hA.tendsto hB e f _)
      (((hA.tendsto hB e f x).const_smul a).add ((hA.tendsto hB e f y).const_smul b))
      fun _ => (capped ..).secants.convexOn.2 hx hy ha hb w

variable (hA : A.Valid) (hB : B.Valid)

lemma aid_call (hA : A.Valid) (e : v.Eval) (t) :
    A.call A e (aid _) t = X.rank * max (-t) 0 := by
  refine tendsto_nhds_unique (hA.tendsto hA e (aid _) t) ?_
  simp only [atStage, Mor.aid_seq, IsoA.hom_inv, singCall_id]
  exact tendsto_const_nhds

include hA hB

lemma zero (e : v.Eval) (t) : A.call B e 0 t = 0 := by
  refine tendsto_nhds_unique (hA.tendsto hB e 0 t) ?_
  simp [atStage, singCall, v.singLaw_zero, callPayoff]

lemma add (e : v.Eval) (f g) (t) :
    A.call B e (f+g) t ≤ A.call B e f t + A.call B e g t := by
  refine le_of_tendsto_of_tendsto' (hA.tendsto hB e (f+g) t)
    ((hA.tendsto hB e f t).add (hA.tendsto hB e g t)) fun _ => ?_
  rw [atStage, Mor.add_seq, Mor.seq_add]
  exact v.singCall_add ..

lemma neg (e : v.Eval) (f) :
    A.call B e (-f) = A.call B e f := by
  ext t
  refine tendsto_nhds_unique (hA.tendsto hB e (-f) t) ?_
  simpa [atStage, singCall, v.singLaw_neg] using hA.tendsto hB e f t

lemma seq (hC : C.Valid) (e : v.Eval) (f g s t) :
    A.call C e (f ≫ₐ g) (s+t) ≤ A.call B e f s + B.call C e g t := by
  refine le_of_tendsto_of_tendsto' (hA.tendsto hC ..)
    ((hA.tendsto hB e f s).add (hB.tendsto hC e g t)) fun n => ?_
  simpa [atStage] using v.singCall_seq e (A.atStage B f n) (B.atStage C g n) s t

lemma interval (e : v.Eval) {D : v.L} (f : Mor (v.atL X.inB) D) (g : Mor D (v.atL Y.inB))
    {s t : ℝ} (hst : s ≤ t) :
    A.call B e (f ≫ₐ g) s - A.call B e (f ≫ₐ g) t ≤ Bundle.rank (v.ofL D) * (t-s) := by
  refine le_of_tendsto' ((hA.tendsto hB ..).sub (hA.tendsto hB ..)) fun n => ?_
  refine ((capped ..).interval hst).trans
    (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hst))
  simpa [atStage] using v.singLaw_mass_le e
    ((A.boost n).hom ≫ₐ f) (g ≫ₐ (B.boost n).inv)

end Valid

lemma call_flat (e : v.Eval) (f : Hom v X Y) :
    (0 : v.Paint X).call 0 e f = v.singCall e f := by
  ext t
  refine tendsto_nhds_unique (valid_zero.tendsto valid_zero e f t) ?_
  change Tendsto (fun _ => v.singCall e (aid _ ≫ₐ f ≫ₐ aid _) t) _ _
  rw [Mor.seq_aid, Mor.aid_seq]
  exact tendsto_const_nhds

/-! ## Tensor of paints -/

variable [SlopeTensor R]

def tensor (A : v.Paint X) (B : v.Paint Y) : v.Paint (X.tensor Y) where
  boost n := (A.boost n).tensor (B.boost n)

variable {A : v.Paint X} {B : v.Paint Y} {C : v.Paint Z} {D : v.Paint W}

omit [LocalSingAPI R] in
lemma atStage_tensor (f : Hom v X Y) (g : Hom v Z W) (n) :
    (A.tensor C).atStage (B.tensor D) (f ⊗ₐ g) n =
      A.atStage B f n ⊗ₐ C.atStage D g n := by
  exact
    ((congrArg (_ ≫ₐ ·) (tMap_seq_tMap f g (B.boost n).inv (D.boost n).inv)).trans
      (tMap_seq_tMap (A.boost n).hom (C.boost n).hom ..))

lemma singCall_right (e : v.Eval) (f : Hom v X Y) (Z : R.Bundle) (s : ℝ) :
    v.singCall e (f ▷ₐ v.atL Z.inB) s = Z.rank * v.singCall e f s := by
  rw [singCall, v.singLaw_tensor, Measure.conv_comm, v.singLaw_aid, Measure.conv_smul_left,
      Measure.dirac_zero_conv, callPayoff_smul_measure]
  exact congrArg (· * _) (ENNReal.toReal_ofReal (R.rank_nonneg _))

lemma singCall_left (e : v.Eval) (X : R.Bundle) (g : Hom v Z W) (s : ℝ) :
    v.singCall e (v.atL X.inB ◁ₐ g) s = X.rank * v.singCall e g s := by
  rw [← singCall_right, singCall, v.singLaw_tensor, Measure.conv_comm,
      singCall, v.singLaw_tensor]


lemma singCall_tensor_le (e : v.Eval) (f : Hom v X Y) (g : Hom v Z W) (s t : ℝ) :
    v.singCall e (f ⊗ₐ g) (s+t) ≤
      Z.rank * v.singCall e f s + Y.rank * v.singCall e g t := by
  rw [← singCall_right, ← singCall_left, ← wr_seq_wl]
  exact v.singCall_seq ..

lemma small (a b ε : ℝ) (he : 0 < ε) : ∃ δ > 0, a * δ + b * δ ≤ ε := by
  have h : Continuous (fun δ => a * δ + b * δ) := by fun_prop
  have f : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a * δ + b * δ ≤ ε :=
    mem_nhdsWithin_of_mem_nhds (h.continuousAt.eventually (ge_mem_nhds (by simpa)))
  have p : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin (s := Set.Ioi 0)
  exact (p.and f).exists

lemma Valid.tensor (hA : A.Valid) (hB : B.Valid) : (A.tensor B).Valid := by
  intro ε he
  obtain ⟨δ,hd,h⟩ := small Y.rank X.rank ε he
  obtain ⟨M,hM⟩ := hA δ hd
  obtain ⟨N,hN⟩ := hB δ hd
  refine ⟨max M N, fun n hn m hm e => le_trans ?_ h⟩
  let f := (A.boost n).hom ≫ₐ (A.boost m).inv
  let g := (B.boost n).hom ≫ₐ (B.boost m).inv
  have s := singCall_tensor_le e f g 0 0
  rw [add_zero, show f ⊗ₐ g = ((A.tensor B).boost n).hom ≫ₐ ((A.tensor B).boost m).inv
      from (tMap_seq_tMap ..).symm] at s
  rcases max_le_iff.mp hn with ⟨h₁,h₂⟩
  rcases max_le_iff.mp hm with ⟨h₃,h₄⟩
  exact s.trans <| add_le_add
    (mul_le_mul_of_nonneg_left (hM n h₁ m h₃ e) (R.rank_nonneg _))
    (mul_le_mul_of_nonneg_left (hN n h₂ m h₄ e) (R.rank_nonneg _))

lemma Valid.tensor_lim (hA : A.Valid) (hB : B.Valid) (hC : C.Valid) (hD : D.Valid)
    (e : v.Eval) (f : Hom v X Y) (g : Hom v Z W) (s) :
    Tendsto (fun n => v.singCall e (A.atStage B f n ⊗ₐ C.atStage D g n) s) atTop
      (𝓝 ((A.tensor C).call (B.tensor D) e (f ⊗ₐ g) s)) := by
  refine ((hA.tensor hC).tendsto (hB.tensor hD) e (f ⊗ₐ g) s).congr fun n => ?_
  rw [atStage_tensor]

lemma Valid.tensor_le (hA : A.Valid) (hB : B.Valid) (hC : C.Valid) (hD : D.Valid)
    (e : v.Eval) (f : Hom v X Y) (g : Hom v Z W) (s t) :
    (A.tensor C).call (B.tensor D) e (f ⊗ₐ g) (s+t) ≤
      Z.rank * A.call B e f s + Y.rank * C.call D e g t :=
  le_of_tendsto_of_tendsto' (hA.tensor_lim hB hC hD ..)
    (((hA.tendsto hB ..).const_mul _).add ((hC.tendsto hD ..).const_mul _))
    fun _ => singCall_tensor_le ..

lemma Valid.spectator (hA : A.Valid) (hB : B.Valid) (hC : C.Valid)
    (e : v.Eval) (f : Hom v X Y) (s) :
    (A.tensor C).call (B.tensor C) e (f ▷ₐ v.atL Z.inB) s = Z.rank * A.call B e f s := by
  refine tendsto_nhds_unique (hA.tensor_lim hB hC hC e f (aid _) s) ?_
  refine ((hA.tendsto hB e f s).const_mul Z.rank).congr fun n => ?_
  rw [show C.atStage C (aid _) n = aid _ by simp [atStage], singCall_right]

/-! ## Stability via convolution -/

private def Upper (μ : Measure ℝ) : Prop :=
  ∀ a, Integrable (fun x => max (x-a) 0) μ

variable {μ ν μ' ν' : Measure ℝ}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν']

private lemma pair (hμ : Upper μ) (hν : Upper ν) (t : ℝ) :
    Integrable (fun z : ℝ × ℝ => max (z.1 - (t-z.2)) 0) (μ.prod ν) := by
  refine (((hμ t).comp_fst ν).add ((hν 0).comp_snd μ)).mono' (by fun_prop) (.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (le_max_right ..)]
  simp only [Pi.add_apply]
  exact max_le (by
    linarith only [le_max_left (z.1-t) 0, le_max_left (z.2-0) 0]) (add_nonneg (le_max_right ..)
      (le_max_right ..))

private lemma convolution (hμ : Upper μ) (hν : Upper ν) (t : ℝ) :
    callPayoff (μ ∗ ν) t = ∫ y, callPayoff μ (t-y) ∂ν := by
  rw [callPayoff, Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x y, x+y-t = x-(t-y) from fun _ _ => by ring]
  exact integral_prod_symm _ (pair hμ hν t)

private lemma perturb (hμ : Upper μ) (hν : Upper ν) (hμ' : Upper μ')
    {δ : ℝ} (h : ∀ t, dist (callPayoff μ t) (callPayoff μ' t) ≤ δ) (s) :
    dist (callPayoff (μ ∗ ν) s) (callPayoff (μ' ∗ ν) s) ≤ ν.real Set.univ * δ := by
  rw [convolution hμ hν, convolution hμ' hν, ← smul_eq_mul, ← integral_const]
  have i : Integrable (fun y => callPayoff μ (s-y)) ν := (pair hμ hν _).integral_prod_right
  have j : Integrable (fun y => callPayoff μ' (s-y)) ν := (pair hμ' hν _).integral_prod_right
  rw [dist_eq_norm, ← integral_sub i j]
  exact norm_integral_le_of_norm_le (integrable_const _) <|
    .of_forall fun _ => (dist_eq_norm ..).symm.le.trans (h _)

private lemma lower (hμ : Capped μ) (hν : Capped ν) (s t) {c} (hc : 0 ≤ c) :
    callPayoff μ s * (callPayoff ν t - callPayoff ν (t+c)) ≤
      c * callPayoff (μ ∗ ν) (s+t) := by
  have L : Integrable (fun y => callPayoff μ (s+t-y)) ν :=
    (pair hμ.hinge hν.hinge (s+t)).integral_prod_right
  rw [convolution hμ.hinge hν.hinge]
  conv_lhs => rhs; unfold callPayoff
  rw [← integral_sub (hν.hinge _) (hν.hinge _),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (((hν.hinge _).sub (hν.hinge _)).const_mul _) (L.const_mul _) ?_
  intro y
  change callPayoff μ s * (max (y-t) 0 - max (y-(t+c)) 0) ≤ c * _
  rcases le_total y t with hy|hy
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, mul_zero]
    exact mul_nonneg hc (callPayoff_nonneg ..)
  · rw [max_eq_left (by linarith), mul_comm c]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (y-(t+c)) 0])
      (callPayoff_nonneg μ s)
      |>.trans (mul_le_mul_of_nonneg_right (hμ.secants.antitone (by linarith)) hc)

variable (hA : A.Valid) (hB : B.Valid) (hC : C.Valid) (hD : D.Valid)
include hA hB hC hD

lemma Valid.tensor_pos (e : v.Eval) {f : Hom v X Y} {g : Hom v Z W} {s t}
    (hf : 0 < A.call B e f s) (hg : 0 < C.call D e g t) :
    0 < (A.tensor C).call (B.tensor D) e (f ⊗ₐ g) (s+t) := by
  obtain ⟨c,hc,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and <|
    ((hC.shape hD e g).tendsto.comp (tendsto_atTop_add_const_left atTop t tendsto_id)).eventually
    (gt_mem_nhds hg)).exists
  refine pos_of_mul_pos_right ((mul_pos hf (sub_pos.mpr (show C.call D e g (t+c) < _ from h))).trans_le
    (le_of_tendsto_of_tendsto'
      ((hA.tendsto hB ..).mul ((hC.tendsto hD ..).sub (hC.tendsto hD ..)))
      ((hA.tensor_lim hB hC hD ..).const_mul c) ?_)) hc.le
  intro n
  rw [show v.singCall e (_ ⊗ₐ _) _ = callPayoff (_ ∗ _) _ from congrArg
    (fun μ => callPayoff μ (s+t)) (v.singLaw_tensor ..)]
  exact lower (capped ..) (capped ..) s t hc.le

lemma Valid.product (e : v.Eval) {f : Hom v X Y} {g : Hom v Z W}
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hf : A.call B e f = callPayoff μ) (hg : C.call D e g = callPayoff ν) :
    (A.tensor C).call (B.tensor D) e (f ⊗ₐ g) = callPayoff (μ ∗ ν) := by
  ext t
  refine tendsto_nhds_unique (hA.tensor_lim hB hC hD ..) (Metric.tendsto_nhds.mpr fun ε he => ?_)
  obtain ⟨δ,hd,k⟩ := small Z.rank (μ.real Set.univ) (ε/2) (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp (hA.uniform hB f) δ hd,
    Metric.tendstoUniformly_iff.mp (hC.uniform hD g) δ hd] with n hn hn'
  rw [singCall, v.singLaw_tensor]
  let ρ := v.singLaw e (C.atStage D g n)
  refine (dist_triangle _ (callPayoff (μ ∗ ρ) t) _).trans_lt
    ((add_le_add ?_ ?_).trans_lt (k.trans_lt (half_lt_self he)))
  · refine (perturb (capped ..).hinge (capped ..).hinge (integrable_hinge hμ) (δ := δ) ?_ t).trans
      (mul_le_mul_of_nonneg_right ?_ hd.le)
    · intro u
      rw [← hf, dist_comm]
      exact (hn (e,u)).le
    · simpa using! (v.singLaw_mass_le e (aid _) (C.atStage D g n))
  · rw [Measure.conv_comm μ ρ, Measure.conv_comm μ ν]
    refine perturb (capped ..).hinge (integrable_hinge hμ) (integrable_hinge hν) (fun u => ?_) t
    rw [← hg, dist_comm]
    exact (hn' (e,u)).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Paint
