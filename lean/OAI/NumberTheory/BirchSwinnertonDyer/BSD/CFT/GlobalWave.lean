module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Theta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.ArchTest.ArchWave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.FiniteTest.FiniteWave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Period

/-!
# Tate global test function

Use Poisson summation and unfolding to build a theta series with Mellin value
the completed Euler product up to a constant.
-/
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter MeasureTheory RestrictedProduct
open scoped ComplexConjugate NNReal

variable {K : Type} [Field K] [NumberField K] [Places K]

private lemma dual (P : Phases K) (h : P.Exact) :
    ∃ D : DualTable K (AQ K), ∀ k x, D.χ k (qa x) = P.e (x * diag K k) := by
  have ne (x) : P.e x ≠ 0 := norm_pos_iff.mp (by rw [P.norm_e]; exact one_pos)
  have same (x y : Ade K) :
      qa x = qa y ↔ ∀ k, P.e (x * diag K k) = P.e (y * diag K k) := by
    rw [← sub_eq_zero,← map_sub,qa,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
    simpa only [sub_mul,AddChar.map_sub_eq_div,div_eq_one_iff_eq (ne _)]
      using! ((h (x-y)).trans (exists_congr fun _ => eq_comm)).symm
  choose s hs using (open_qa (K:=K)).surjective
  let f (k : K) z := P.e (s z * diag K k)
  have lift (k : K) x : f k (qa x) = P.e (x * diag K k) := (same _ _).mp (hs _) _
  let F (k) : C(AQ K, ℂ) := ⟨f k,open_qa.isQuotientMap.continuous_iff.mpr (by
      rw [show _ ∘ qa = _ from funext (lift k)]
      exact P.continuous.comp (continuous_id'.mul continuous_const))⟩
  have lift (k) x : F k (qa x) = P.e (x * diag K k) := lift k x
  refine ⟨⟨F, fun _ _ => P.norm_e _,?_,?_,?_,?_⟩, lift⟩
  · intro k x y
    rcases open_qa.surjective x with ⟨x,rfl⟩
    rcases open_qa.surjective y with ⟨y,rfl⟩
    rw [← map_add,lift,lift,lift,add_mul,AddChar.map_add_eq_mul]
  · intro k l; ext x : 1
    change P.e (_ * _) = P.e _ * P.e _
    rw [map_add,mul_add,AddChar.map_add_eq_mul]
  · intro x y e
    by_contra! hf
    apply e
    exact (hs x).symm.trans (((same _ _).mpr hf).trans (hs y))
  · intro k l g; by_contra e
    have all (x) : P.e x = 1 := by
      let y := x * diag K ((k-l)⁻¹)
      have : x = y * diag K (k-l) := by
        rw [show y = x * _ from rfl,mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr e),map_one,mul_one]
      rw [this,map_sub,mul_sub,AddChar.map_sub_eq_div,div_eq_one_iff_eq (ne _), ← lift, ← lift,g]
    classical
    let v : Place K := .finite (Classical.arbitrary _)
    let w : Place K := .infinite (Classical.arbitrary _)
    let x : Ade K := single O v 1
    obtain ⟨y,hx⟩ := (h x).mp fun _ => all _
    have hz : y = 0 := (map_eq_zero (algebraMap K w.Completion)).mp (by
      rw [← diag_apply y w,←hx]
      exact single_eq_of_ne O _ (by simp [v,w]))
    have j : x v = 1 := single_eq_same ..
    rw [hx,hz,diag_apply,map_zero] at j
    exact zero_ne_one j

private lemma prod_tail {A R : Type} [CommMonoid R] [TopologicalSpace R] {f : A → R}
    (h : ∀ᶠ i in cofinite, f i = 1) : HasProd f (∏ᶠ i, f i) := by
  have fs : (Function.mulSupport f).Finite := h
  rw [finprod_eq_prod_of_mulSupport_subset f (s:=fs.toFinset) (by simp)]
  exact hasProd_prod_of_ne_finset_one (by simp [Function.mulSupport])

private lemma prod_nonzero {A R : Type} [RCLike R] {f : A → R} {z : R}
    (h : HasProd f z) (e : z ≠ 0) (i : A) : f i ≠ 0 := by
  intro hi; apply e; apply h.unique
  refine tendsto_const_nhds.congr' ?_
  show ∀ᶠ S in atTop, 0 = ∏ i ∈ S, f i
  filter_upwards [eventually_ge_atTop ({i} : Finset A)] with S hS
  exact (Finset.prod_eq_zero (hS (Finset.mem_singleton_self i)) hi).symm

private lemma prod_change {A : Type} {f g : A → ℝ} {z : ℝ} (h : HasProd f z) (e : z ≠ 0)
    (p : ∀ᶠ i in cofinite, g i = f i) : Multipliable g := by
  have u : Multipliable (fun i => g i / f i) := by
    apply (prod_tail ?_).multipliable
    filter_upwards [p] with i hi
    rw [hi,div_self (prod_nonzero h e i)]
  simpa [div_mul_cancel₀ _ (prod_nonzero h e _)] using u.mul h.multipliable

namespace Global

local instance (priority := 1100) (v : Place K) : MeasurableSpace (v.Completion) := borel _
local instance (v : Place K) : BorelSpace (v.Completion) := ⟨rfl⟩

local instance (priority := 1100) (v : Place K) : MeasurableSpace (v.Completionˣ) := borel _
local instance (v : Place K) : BorelSpace (v.Completionˣ) := ⟨rfl⟩

local instance (priority := 1100) : MeasurableSpace (Ade K) := borel _
local instance : BorelSpace (Ade K) := ⟨rfl⟩

local instance (priority := 1100) : MeasurableSpace (AQ K) := borel _
local instance : BorelSpace (AQ K) := ⟨rfl⟩

local instance (priority := 1100) : MeasurableSpace (Ide K) := borel _
local instance : BorelSpace (Ide K) := ⟨rfl⟩

variable {m : Ray K} {D : Standard.Differentials K}
variable (W : ∀ v, m.Wave D v)

def test (x : Ade K) : ℂ := ∏ᶠ v, (W v).f (x v)

lemma regular : ∀ᶠ v in cofinite, ∀ x ∈ O v, (W v).f x = 1 :=
  m.regular_tail.mono fun v => (W v).on_O

lemma test_tail (x : Ade K) : ∀ᶠ v in cofinite, (W v).f (x v) = 1 := by
  filter_upwards [regular W,x.2] with v hv hx; exact hv _ hx

lemma test_prod (x : Ade K) : HasProd (fun v => (W v).f (x v)) (test W x) :=
  prod_tail (test_tail W x)

lemma test_trivial (h : m.χ = 1) : test W 0 = 1 :=
  finprod_eq_one_of_forall_eq_one fun v => (W v).zero h

open scoped ComplexOrder in
lemma positive (h : test W 0 ≠ 0) : test W 0 = 1 ∧ ∀ x, 0 ≤ test W x := by
  have g (v) := (W v).pos (prod_nonzero (test_prod W _) h v)
  refine ⟨finprod_eq_one_of_forall_eq_one (fun v => (g v).1), fun x => ?_⟩
  refine ge_of_tendsto' (test_prod W x) (fun S => Finset.prod_nonneg fun v _ => ?_)
  obtain ⟨r,p,e⟩ := (g v).2 (x v)
  simpa [e]

def scaled (a : Ide K) (x : Ade K) : ℂ := test W (forget a * x)

section fourier

variable {μ : Measure (Ade K)} {c : ℝ≥0}
   (cmp : RP.Compatible μ (fun v => (W v).μ) c)

include cmp

lemma major (a : Ide K) : Majorized (scaled W a) μ := by
  let g v (x : v.Completion) := (W v).g (a v * x)
  have tail : ∀ᶠ v in cofinite, ∀ x ∈ O v, g v x = 1 := by
    filter_upwards [m.regular_tail,a.2] with v r h
    rw [show g v = _ from (W v).regular_g r h]
    exact fun x hx => Set.indicator_of_mem hx _
  refine ⟨(RP.continuous_finprod O_open (regular W) (fun v => (W v).cont)).comp
    (continuous_const.mul continuous_id'), fun x => ∏ᶠ v, g v (x v),
    (cmp.integral O_open g tail (fun v => int_scale v _ (W v).int_g _)
      ?_ (prod_tail ?_)).1, ?_⟩
  · apply (prod_tail ?_).multipliable
    filter_upwards [m.regular_tail,a.2] with v r h
    exact (W v).regular_g_abs r h
  · filter_upwards [m.regular_tail,a.2] with v r h
    exact (W v).regular_g_int r h
  · let S (v : Place K) := {x : v.Completion | ‖x‖ ≤ 1}
    have nh : RP.box S ∈ 𝓝 (0:Ade K) := by
      refine RP.box_nhds O_open (fun v => ?_) (Place.eventually_cofinite_iff.mpr
        (.of_forall fun _ _ => id))
      exact continuous_norm.continuousAt (ge_mem_nhds (by simp))
    have t : Tendsto (fun x => forget a * x) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_const (y:=forget a)).mul continuous_id' |>.tendsto 0
    refine ⟨_,t nh, fun x y h => ?_⟩
    have gy : ∀ᶠ v in cofinite, g v (y v) = 1 := by
      filter_upwards [tail,y.2] with v e hy; exact e _ hy
    refine le_of_tendsto_of_tendsto' (Filter.Tendsto.norm (test_prod W _))
      (Filter.Tendsto.norm (prod_tail gy)) (fun S => ?_)
    rw [norm_prod,norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (W v).dom _ _ ?_
    change ‖(a v : v.Completion) * x v - _‖ ≤ 1
    rw [← mul_sub]
    exact h v

omit cmp in
def scalar : ℂ := ∏ᶠ v, (W v).scalar

lemma four (a : Ide K) (y : Ade K) :
    ∫ x, scaled W a x * Standard.phases.e (x*y) ∂μ =
      (c:ℂ) * ((modulus (q a):ℂ)⁻¹ * scalar W) * conj (scaled W (m.b D / a) y) := by
  let f v := (W v).four (a v) (y v)
  have un : (fun x => scaled W a x * Standard.phases.e (x*y)) = fun x => ∏ᶠ v, f v (x v) :=
    funext fun x => (finprod_mul_distrib (show Function.HasFiniteMulSupport _ from test_tail W (forget a * x))
      (Standard.phases.fs (x*y))).symm
  have d : HasProd (fun v => modAt v ((a v)⁻¹)) (modulus (q a⁻¹)) := by
    rw [modulus_q]
    exact prod_tail (show ∀ᶠ v in cofinite, modAt v (a⁻¹ v) = 1 from modAt_finite a⁻¹)
  have u : HasProd (fun v => (modAt v (a v) : ℂ)⁻¹) (modulus (q a):ℂ)⁻¹ := by
    simpa [Function.comp_def,map_inv₀] using d.map Complex.ofRealHom Complex.continuous_ofReal
  have j : HasProd (fun v => (W v).scalar) (scalar W) :=
    prod_tail (m.regular_tail.mono fun v => (W v).scalar_reg)
  have l : HasProd (fun v => ∫ x, f v x ∂(W v).μ)
      ((modulus (q a):ℂ)⁻¹ * (scalar W * conj (scaled W (m.b D / a) y))) := by
    simp only [f, Ray.Wave.four_scale]
    exact u.mul (j.mul ((test_prod W (forget (m.b D / a)*y)).map _ Complex.continuous_conj))
  rw [un,(cmp.integral O_open f ?_ (fun v => (W v).int_four ..) ?_ l).2]
  · simp [NNReal.smul_def,mul_assoc]
  · filter_upwards [m.regular_tail,Standard.phases.tail,a.2,y.2] with v r sm ha hy x hx
    unfold f Ray.Wave.four
    rw [(W v).on_O r (a v * x) ((O v).mul_mem ha.1 hx),one_mul]
    exact sm _ ((O v).mul_mem hx hy)
  · apply (prod_tail ?_).multipliable
    filter_upwards [m.regular_tail,a.2] with v r ha
    simp only [f, Ray.Wave.norm_four]
    simpa only [(W v).g_reg r] using! (W v).regular_g_abs r ha

end fourier

def sum (x : Classes K) : ℂ :=
  ∑' k, test W (forget ((open_q.surjective x).choose * principal K k))

lemma sum_q (a : Ide K) :
    sum W (q a) = ∑' k, test W (forget (a * principal K k)) := by
  let b := (open_q.surjective (q a)).choose
  have h : q b = q a := (open_q.surjective (q a)).choose_spec
  obtain ⟨l,e⟩ := (QuotientGroup.eq_iff_div_mem (N:=(principal K).range)).mp h
  rw [← (Equiv.mulLeft l).tsum_eq]
  unfold sum
  refine tsum_congr fun k => ?_
  rw [Equiv.coe_mulLeft,map_mul (principal K),e,← mul_assoc,mul_div_cancel]

lemma sum_all (a : Ide K) (h : Summable fun k => scaled W a (diag K k)) :
    ∑' k, scaled W a (diag K k) = sum W (q a) + test W 0 := by
  classical
  rw [h.tsum_eq_add_tsum_ite 0, add_comm, sum_q]
  congr 1
  · rw [← Units.val_injective.tsum_eq]
    · refine tsum_congr fun k => ?_
      rw [_root_.ite_eq_right k.ne_zero, map_mul]
      rfl
    · intro k hk
      by_cases e : k = 0
      · exact (hk (_root_.ite_eq_left e)).elim
      · exact ⟨Units.mk0 k e,rfl⟩
  · rw [map_zero,scaled,mul_zero]

omit [Places K] in
lemma countable : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable

lemma poisson :
    ∃ C : ℂ, ∀ x : Classes K,
      sum W x + test W 0 = C * (modulus x : ℂ)⁻¹ * conj (sum W (q (m.b D) / x) + test W 0) := by
  let S : TopologicalSpace.PositiveCompacts (AQ K) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by change (interior Set.univ).Nonempty; simp⟩
  let ν := Measure.addHaarMeasure S
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀:=S)⟩
  have : Countable K := countable
  obtain ⟨μ,ha,un⟩ : ∃ μ, Measure.IsAddHaarMeasure μ ∧
      Unfold qa (fun x k => x + diag K k) μ ν :=
    exists_unfold_add ν (diag K).toAddMonoidHom qa open_qa
      (QuotientAddGroup.ker_mk' _).symm diag_discrete
  have rp : ∃ c, 0 < c ∧ RP.Compatible μ (fun v => (W v).μ) c :=
    RP.compatible_add (fun v => (O v).toAddSubgroup) μ _ O_open
      ((Place.eventually_cofinite_iff.mpr (.of_forall O_compact)).and
        (m.regular_tail.mono fun v => (W v).μ_reg))
  obtain ⟨c,_,cmp⟩ := rp
  have summ (a) : Summable (fun k => ‖scaled W a (diag K k)‖) := by
    simpa only [zero_add] using (un.tsum open_qa (major W cmp a)).1 0
  obtain ⟨T,lift⟩ := dual (K:=K) _ Standard.exact
  refine ⟨c * scalar W,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := open_q.surjective x
  rw [← map_div q (m.b D) a, ← sum_all W a (summ _).of_norm, ← sum_all W _ (summ _).of_norm,
    Complex.conj_tsum, ← tsum_mul_left]
  apply un.poisson open_qa qa_zero T (major W cmp a)
  · simp only [norm_mul,Complex.norm_conj]
    exact (summ _).mul_left _
  · intro k
    simp only [lift]
    rw [four W cmp]
    ring

def f (x : Classes K) := m.χ x * sum W x

open scoped ComplexOrder in
lemma f_positive (h : test W 0 ≠ 0) :
    test W 0 = 1 ∧ ∀ x, ∃ r : ℝ, 0 ≤ r ∧ f W x = m.χ x * r := by
  obtain ⟨e,p⟩ := positive W h
  refine ⟨e,fun x => ?_⟩
  obtain ⟨u,v⟩ := Complex.nonneg_iff.mp (show 0 ≤ sum W x from tsum_nonneg (fun _ => p _))
  exact ⟨_,u,congrArg (m.χ x * ·) (Complex.ext rfl v.symm)⟩

lemma inversion :
    ∃ ε : ℂ, ∀ x : Classes K,
      f W x + m.χ x * test W 0 =
        ε * Complex.exp (-((m.logConductor/2 + logSize x : ℝ) : ℂ)) *
          conj (f W (q (m.b D)/x) + m.χ (q (m.b D)/x) * test W 0) := by
  obtain ⟨C,h⟩ := poisson W
  let A : ℂ := ((m.logConductor/2:ℝ):ℂ)
  let b := q (m.b D)
  refine ⟨C * m.χ b * Complex.exp A, fun x => ?_⟩
  let y := b/x
  have k : m.χ x = m.χ b * conj (m.χ y) := by
    have t : b = x * y := (mul_div_cancel x b).symm
    rw [t,map_mul,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,m.norm_χ]
    simp
  have u : Complex.exp A * Complex.exp (-(A + logSize x)) = (modulus x : ℂ)⁻¹ := by
    rw [← Complex.exp_add,show A + -(A + (logSize x:ℂ)) = -logSize x by ring,Complex.exp_neg,
      ← Complex.ofReal_exp,logSize,Real.exp_log (modulus_pos _)]
  unfold f
  rw [Complex.ofReal_add,mul_assoc (_ * m.χ b),u,← mul_add,← mul_add,map_mul,h x,k]
  ring

def term (s : ℂ) (x : Classes K) :=
  Complex.exp (s * ((m.logConductor / 2 + logSize x : ℝ):ℂ)) * f W x

variable [MeasurableSpace (Classes K)] [BorelSpace (Classes K)]
  (ν : Measure (Classes K)) [ν.IsHaarMeasure]

omit [MeasurableSpace (Classes K)] [BorelSpace (Classes K)] in
lemma kernel : (principal K).range = (q (K:=K)).ker :=
  (QuotientGroup.ker_mk' (principal K).range).symm

lemma mellin :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 < s.re →
      Integrable (term W s) ν ∧ ∫ x, term W s x ∂ν = c * m.completed s := by
  have : Countable K := countable
  have : Countable Kˣ := Units.val_injective.countable
  obtain ⟨μ,ha,un⟩ := exists_unfold_mul ν (principal K) (q (K:=K)) open_q
    kernel principal_discrete
  obtain ⟨c,p,cmp⟩ := RP.compatible_mul U μ (fun v => (W v).ν) U_open
    ((Place.eventually_cofinite_iff.mpr (.of_forall U_compact)).and
      (m.regular_tail.mono fun v => (W v).ν_reg))
  refine ⟨c,p,fun s hs => ?_⟩
  let g v := m.melland v (W v).f s
  have tail : ∀ᶠ v in cofinite, ∀ x ∈ U v, g v x = 1 := by
    filter_upwards [m.weight_tail,regular W] with v h j x hx
    rw [show g v x = m.weight v s x * (W v).f x from rfl,h _ _ hx,j _ hx.1,one_mul]
  have abs : Multipliable (fun v => ∫ x, ‖g v x‖ ∂(W v).ν) := by
    have r : 1 < (s.re : ℂ).re := hs
    refine prod_change (((1 : Ray K).hasProd r).map normHom continuous_norm)
      (norm_ne_zero_iff.mpr (Ray.unscaled_ne _ r)) ?_
    exact m.regular_tail.mono fun v h => (W v).abs_reg h s hs
  have prod : HasProd (fun v => ∫ x, g v x ∂(W v).ν) (m.unscaled s) := by
    simpa only [g,fun v => ((W v).mellin s hs).2] using m.hasProd hs
  obtain ⟨int,eq⟩ := cmp.integral U_open g tail (fun v => ((W v).mellin s hs).1) abs prod
  obtain ⟨F,iF,eF,jF⟩ := (un _ int).2
  have fac (a : Ide K) :
      ∏ᶠ v, g v (a v) = Complex.exp (s * logSize (q a)) * m.χ (q a) * test W (forget a) := by
    rw [← m.weight_prod]
    have fs : ∀ᶠ v in cofinite, m.weight v s (a v) = 1 := by
      filter_upwards [m.weight_tail,a.2] with v h ha; exact h _ _ ha
    exact finprod_mul_distrib (show Function.HasFiniteMulSupport _ from fs)
      (show Function.HasFiniteMulSupport _ from test_tail W (forget a))
  have fac2 : term W s = fun x => Complex.exp (s * m.logConductor / 2) * F x := by
    funext x; obtain ⟨a,rfl⟩ := open_q.surjective x
    have pr (k) : q (a * principal K k) = q a := by rw [map_mul,q_one]; exact mul_one (q a)
    simp_rw [eF,fac,pr]
    rw [term,f,sum_q,tsum_mul_left,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_ofNat,mul_add, ← mul_div_assoc, Complex.exp_add]
    ring
  rw [fac2,integral_const_mul, ← jF,eq,Ray.completed,NNReal.smul_def,Complex.real_smul]
  exact ⟨iF.const_mul _,by ring⟩

omit [MeasurableSpace (Classes K)] [BorelSpace (Classes K)] in
lemma hasWave (m : Ray K) (D : Standard.Differentials K) (v : Place K) :
    Nonempty (m.Wave D v) := by
  cases v with
  | finite w =>
    borelize w.Completion w.Completionˣ
    exact Ray.FiniteTest.exists_wave m w D
  | infinite w =>
    borelize w.Completion w.Completionˣ
    exact Ray.ArchTest.exists_wave w m D

public theorem theta (m : Ray K) :
    ∃ (T : Theta ν) (c : ℝ), 0 < c ∧ T.χ = m.χ ∧ T.L = logSize ∧
      ∀ s : ℂ, 1 < s.re → T.value s = c * m.completed s := by
  let D : Standard.Differentials K := Classical.arbitrary _
  let W v := Classical.choice (hasWave m D v)
  obtain ⟨ε,inv⟩ := inversion W
  obtain ⟨c,p,int⟩ := mellin W ν
  refine ⟨⟨logSize,m.logConductor/2,m.χ,f W,test W 0,q (m.b D),ε,
    logSize_mul,logSize_cont,logSize_surj,by rw [m.size_b]; ring, m.finite,
    test_trivial W, f_positive W, inv, fun s h => (int s h).1,?_⟩,
    c,p,rfl,rfl,fun s h => (int s h).2⟩
  change ∫ x, term W 2 x ∂ν ≠ 0
  have hs : 1 < (2 : ℂ).re := by norm_num
  rw [(int 2 hs).2]
  exact mul_ne_zero (by exact_mod_cast p.ne')
    (mul_ne_zero (Complex.exp_ne_zero _) (m.unscaled_ne hs))

end Global

public theorem compact_kernel : IsCompact {x : Classes K | logSize x = 0} := by
  borelize (Classes K)
  let ν := Measure.haar (G:=Classes K)
  obtain ⟨T, c, p, h, l, _⟩ := Global.theta (K:=K) ν (1 : Ray K)
  rw [← l]
  exact T.compact_kernel h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
