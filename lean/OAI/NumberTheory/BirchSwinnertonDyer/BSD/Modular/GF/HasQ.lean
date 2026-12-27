module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Mer.Slash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Laurent
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.Periodic

/-! Laurent q-expansions of meromorphic functions. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Modular.GF
open Function.Periodic UpperHalfPlane Auto Topology Filter
open scoped LaurentSeries Real

def qp (d : ℕ) (z : ℂ) : ℂ := qParam d z

variable {d : ℕ}

lemma qp_ne (z) : qp d z ≠ 0 := qParam_ne_zero _
lemma qp_add (z w) : qp d (z+w) = qp d z * qp d w := by
  simp [qp,qParam,mul_add,add_div,Complex.exp_add]
lemma qp_self (hd : 0 < d) : qp d d = 1 := by
  have h : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [qp,qParam,Complex.ofReal_natCast,mul_div_cancel_right₀ _ h,Complex.exp_two_pi_mul_I]
lemma qp_lim (hd : 0 < d) :
    Tendsto (fun z : ℍ ↦ qp d z) atImInfty (𝓝[≠] 0) :=
  (qParam_tendsto (by exact_mod_cast hd)).comp tendsto_coe_atImInfty

namespace Mer

def Growth (f : Mer) :=
  ∃ C : ℝ, ∀ᶠ (z : ℍ) in atImInfty, ‖f z‖ ≤ Real.exp (C * z.im)

/-- Period d. -/
def Period (f : Mer) (d : ℕ) := slash (GQ.upper d) f = f

/-- q-expansion of width d. -/
structure HasQ (f : Mer) (d : ℕ) (s : ℂ⸨X⸩) : Prop where
  pos : 0 < d
  reads : ∀ᶠ (z : ℍ) in atImInfty, Reads s (qp d z) (f z)

variable {f g : Mer} {s t : ℂ⸨X⸩}


lemma around (z : ℍ) : Tendsto ofComplex (𝓝[≠] (z:ℂ)) (𝓝 z) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  rw [isEmbedding_coe.tendsto_nhds_iff]
  exact tendsto_id.congr' (eventuallyEq_coe_comp_ofComplex z.im_pos).symm

lemma high {P : ℍ → Prop} (h : ∀ᶠ z in atImInfty, P z) :
    ∀ᶠ z in atImInfty, ∀ᶠ w in 𝓝 z, P w := by
  obtain ⟨A,hA⟩ := (atImInfty_mem _).mp h
  have t : Tendsto im atImInfty atTop := tendsto_comap
  filter_upwards [t.eventually (eventually_gt_atTop A)] with z hz
  filter_upwards [(continuous_im.tendsto z).eventually (lt_mem_nhds hz)]
    with w (hw : A < w.im) using hA w hw.le

lemma eq_of_high (h : ∀ᶠ z in atImInfty, f z = g z) : f = g := by
  obtain ⟨z,hz⟩ := (high h).exists
  exact eq_of_germ z ((around z).eventually hz)


lemma Growth.reg (h : f.Growth) : ∀ᶠ z in atImInfty, f.Reg z := by
  obtain ⟨C,h⟩ := h
  filter_upwards [high h] with z hz
  rw [reg_iff,expansion_order]
  by_contra! l
  have t := tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg l)
  exact not_tendsto_atTop_of_tendsto_nhds
    ((((continuous_im.tendsto z).const_mul C).rexp).comp (around z))
    (tendsto_atTop_mono' _ ((around z).eventually hz) t)

lemma Growth.qbound (h : f.Growth) (hd : 0 < d) :
    ∃ n : ℕ, ∀ᶠ (z : ℍ) in atImInfty, ‖f z * qp d z ^ n‖ ≤ 1 := by
  have p : 0 < 2 * π / d := by
    have : 0 < (d:ℝ) := by exact_mod_cast hd
    positivity
  obtain ⟨C,h⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (2 * π / d))
  refine ⟨n,?_⟩
  filter_upwards [h] with z hz
  rw [norm_mul,norm_pow,qp,norm_qParam,← Real.exp_nat_mul,coe_im]
  refine le_trans (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  have := mul_lt_mul_of_pos_right ((div_lt_iff₀ p).mp hn) z.im_pos
  linear_combination this.le

private lemma exp_int (x : ℝ) (n : ℤ) : Real.exp (n*x) = Real.exp x ^ n := by
  exact_mod_cast Complex.exp_int_mul x n


lemma growth_of_limit {k : ℤ} {c : ℂ} (hd : 0 < d)
    (h : Tendsto (fun z : ℍ ↦ f z / qp d z ^ k) atImInfty (𝓝 c)) : f.Growth := by
  have t : Tendsto (fun z : ℍ ↦ f z / qp d z ^ (k-1)) atImInfty (𝓝 0) := by
    simpa [zpow_sub₀ (qp_ne _), div_div_eq_mul_div,div_mul_eq_mul_div] using
      h.mul (tendsto_nhdsWithin_iff.mp (qp_lim hd)).1
  refine ⟨((k-1:ℤ):ℝ) * (-2 * π / d),?_⟩
  filter_upwards [t.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))]
    with z (hz : ‖_‖ < 1)
  rw [norm_div,div_lt_one (norm_pos_iff.mpr (zpow_ne_zero _ (qp_ne _))),
    norm_zpow,qp,norm_qParam,coe_im,←exp_int] at hz
  exact le_trans hz.le (le_of_eq (congrArg Real.exp (by ring)))

lemma HasQ.unique (h : f.HasQ d s) (k : f.HasQ d t) : s = t :=
  Reads.unique_germ (qp_lim h.pos) h.reads k.reads

lemma HasQ.ext (h : f.HasQ d s) (k : g.HasQ d s) : f = g :=
  eq_of_high <| (h.reads.and k.reads).mono fun _ hh ↦ hh.1.unique hh.2

lemma HasQ.tendsto (h : f.HasQ d s) :
    Tendsto (fun z : ℍ ↦ f z / qp d z ^ s.order) atImInfty (𝓝 s.leadingCoeff) :=
  Reads.tending (qp_lim h.pos) h.reads

lemma HasQ.growth (h : f.HasQ d s) : f.Growth := growth_of_limit h.pos h.tendsto


lemma tend_high {a : GQ} (ha : a 1 0 = 0) :
    Tendsto (fun z ↦ a.real • z) atImInfty atImInfty :=
  tendsto_smul_atImInfty (by simp [ha])

lemma HasQ.slash (h : f.HasQ d s) {a : GQ} (ha : a 1 0 = 0)
    {e : ℕ} (he : 0 < e) (n : ℕ) [NeZero n] (c : ℂˣ)
    (q : ∀ z : ℍ, qp d (a.real • z : ℍ) = (c:ℂ) * qp e z ^ n) :
    (slash a f).HasQ e (dilate n (scale c s)) := by
  refine ⟨he,?_⟩
  filter_upwards [(tend_high ha).eventually h.reads] with z hz
  rwa [reads_dilate,reads_scale,← q,slash_apply]

lemma HasQ.period (h : f.HasQ d s) : f.Period d := by
  apply eq_of_high
  filter_upwards [h.reads,
    (tend_high (by simp : (GQ.upper d) 1 0 = 0)).eventually h.reads] with z hz k
  rw [slash_apply]
  refine Reads.unique k ?_
  simpa [upper,qp_add,qp_self h.pos] using hz

lemma Period.periodic (h : f.Period d) :
    Function.Periodic (f ∘ ofComplex) (d:ℂ) := by
  intro z
  rcases lt_or_ge 0 z.im with hz|hz
  · let w : ℍ := ⟨z,hz⟩
    have k := congrArg (fun m : Mer ↦ m w) h
    simp [slash_upper] at k
    change (f ∘ ofComplex) ((w:ℂ)+d) = (f ∘ ofComplex) w
    rw [show ((w:ℂ)+d) = ↑((d:ℝ) +ᵥ w) by simp [add_comm]]
    rw [comp_ofComplex,comp_ofComplex]; exact k
  · exact comp_ofComplex_of_im_le_zero _ _ _ (by simpa) hz


private lemma removable {a : ℝ} (ha : 0 < a) {u : ℂ → ℂ}
    (per : Function.Periodic u a)
    (dif : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ u z)
    (bd : BoundedAtFilter (comap Complex.im atTop) u) :
    AnalyticAt ℂ (cuspFunction a u) 0 := by
  have k : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (cuspFunction a u) z := by
    filter_upwards [eventually_nhdsWithin_iff.mp
      (eventually_differentiableAt_cuspFunction_nhds_ne_zero ha per dif)] with z hz
    rcases eq_or_ne z 0 with rfl|h
    · exact differentiableAt_cuspFunction_zero ha per dif bd
    · exact hz h
  exact DifferentiableOn.analyticAt (fun _ h ↦ DifferentiableAt.differentiableWithinAt h) k

lemma Growth.exists_q (h : f.Growth) (hd : 0 < d) (hp : f.Period d) :
    ∃ s, f.HasQ d s := by
  obtain ⟨n,hn⟩ := h.qbound hd
  let u (z : ℂ) := (f ∘ ofComplex) z * qp d z ^ n
  have per : Function.Periodic u (↑(d:ℝ)) := by
    rw [Complex.ofReal_natCast]
    intro z
    unfold u
    rw [hp.periodic z,qp_add,qp_self hd,mul_one]
  have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  have pd : 0 < (d:ℝ) := by exact_mod_cast hd

  have an : AnalyticAt ℂ (cuspFunction (d:ℝ) u) 0 := by
    refine removable pd per ?_ (Asymptotics.isBigO_iff.mpr ⟨1,?_⟩)
    · filter_upwards [pos,tendsto_comap_im_ofComplex.eventually h.reg] with z hz rz
      rw [ofComplex_apply_of_im_pos hz] at rz
      exact (AnalyticAt.differentiableAt rz).mul ((differentiable_qParam z).pow n)
    · filter_upwards [pos,tendsto_comap_im_ofComplex.eventually hn] with z hz rz
      simpa [u,ofComplex_apply_of_im_pos hz] using rz
  obtain ⟨s,hs,-⟩ := LocalSeries.meromorphic an.meromorphicAt
  refine ⟨s * HahnSeries.single (-(n:ℤ)) 1,hd,?_⟩
  filter_upwards [(qp_lim hd).eventually hs] with z hz
  rw [sub_zero,qp,eq_cuspFunction pd.ne' per] at hz
  unfold u at hz
  rw [comp_ofComplex] at hz
  change Reads _ (qp d z) _ at hz
  simpa [pow_ne_zero,qp_ne] using hz.mul (Reads.single (-(n:ℤ)) 1) (qp_ne _)

lemma exists_q_iff (hd : 0 < d) :
    (∃ s, f.HasQ d s) ↔ f.Period d ∧ f.Growth :=
  ⟨fun ⟨_,h⟩ ↦ ⟨h.period,h.growth⟩,fun ⟨hp,h⟩ ↦ h.exists_q hd hp⟩


lemma q_const (hd : 0 < d) (c : ℂ) :
    HasQ (algebraMap ℂ Mer c) d (algebraMap ℂ _ c) := by
  rw [LaurentSeries.algebraMap_apply]
  exact ⟨hd,.of_forall fun _ ↦ by rw [algebraMap_apply]; exact Reads.C c⟩

lemma q_zero (hd : 0 < d) : HasQ 0 d 0 := by simpa using q_const hd 0
lemma q_one (hd : 0 < d) : HasQ 1 d 1 := by simpa using q_const hd 1

namespace HasQ

lemma zero_iff (h : f.HasQ d s) : f = 0 ↔ s = 0 :=
  ⟨fun e ↦ h.unique (e.symm ▸ q_zero h.pos),fun e ↦ h.ext (e.symm ▸ q_zero h.pos)⟩

lemma add (h : f.HasQ d s) (k : g.HasQ d t) : (f+g).HasQ d (s+t) := by
  refine ⟨h.pos,?_⟩
  filter_upwards [h.reads,k.reads,h.growth.reg,k.growth.reg] with z hz kz a b
  rw [a.add_apply b]
  exact hz.add kz

lemma mul (h : f.HasQ d s) (k : g.HasQ d t) : (f*g).HasQ d (s*t) := by
  refine ⟨h.pos,?_⟩
  filter_upwards [h.reads,k.reads,h.growth.reg,k.growth.reg] with z hz kz a b
  rw [a.mul_apply b]
  exact hz.mul kz (qp_ne _)

lemma neg (h : f.HasQ d s) : (-f).HasQ d (-s) := by
  have r := (q_const h.pos (-1)).mul h
  rw [map_neg,map_one,neg_one_mul,map_neg,map_one] at r
  rw [←neg_one_mul s]; exact r


lemma sub (h : f.HasQ d s) (k : g.HasQ d t) : (f-g).HasQ d (s-t) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

lemma nz (h : f.HasQ d s) (hf : f ≠ 0) : ∀ᶠ z in atImInfty, f z ≠ 0 := by
  filter_upwards [h.tendsto.eventually_ne
    (HahnSeries.leadingCoeff_ne_zero.mpr (mt h.zero_iff.mpr hf))]
    with z hz e
  exact hz (by simp [e])

lemma inv (h : f.HasQ d s) : (f⁻¹).HasQ d s⁻¹ := by
  by_cases hf : f = 0
  · rw [hf,h.zero_iff.mp hf,inv_zero,inv_zero]
    exact q_zero h.pos
  have hi : (f⁻¹).Growth := by
    apply growth_of_limit (k := -s.order) (c := s.leadingCoeff⁻¹) h.pos
    simpa only [inv_apply,zpow_neg,← inv_div'] using h.tendsto.inv₀
      (HahnSeries.leadingCoeff_ne_zero.mpr (mt h.zero_iff.mpr hf))
  obtain ⟨t,k⟩ := hi.exists_q h.pos (by rw [Period,map_inv₀,h.period])
  have l := h.mul k
  rw [mul_inv_cancel₀ hf] at l
  rwa [inv_eq_of_mul_eq_one_right (l.unique (q_one h.pos))]


lemma div (h : f.HasQ d s) (k : g.HasQ d t) : (f/g).HasQ d (s/t) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul k.inv

lemma pow (h : f.HasQ d s) (n : ℕ) : (f^n).HasQ d (s^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact q_one h.pos
  | succ _ ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma dilate (h : f.HasQ d s) (n : ℕ) [NeZero n] :
    f.HasQ (d*n) (GF.dilate n s) := by
  have nd : (d:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨Nat.mul_pos h.pos (NeZero.pos _), ?_⟩
  filter_upwards [h.reads] with z hz
  have e : qp (d*n) z ^ n = qp d z := by
    unfold qp qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; field_simp
  rwa [reads_dilate,e]


lemma upper (h : f.HasQ d s) (r : ℚ) :
    (Mer.slash (GQ.upper r) f).HasQ d (scale (Units.mk0 (qp d r) (qp_ne _)) s) := by
  refine ⟨h.pos,?_⟩
  filter_upwards [(tend_high (by simp : (GQ.upper r) 1 0 = 0)).eventually h.reads] with z hz
  rw [reads_scale,slash_apply]
  simpa [Mer.upper,qp_add] using hz

lemma diag (h : f.HasQ d s) (a b : ℚ) (hab : 0 < a*b)
    {e : ℕ} (he : 0 < e) (n : ℕ) [NeZero n] (hn : (e:ℚ)*(a/b) = d*n) :
    (Mer.slash (GQ.diag a b hab) f).HasQ e (GF.dilate n s) := by
  refine ⟨he,?_⟩
  filter_upwards [(tend_high (by simp : (GQ.diag a b hab) 1 0 = 0)).eventually h.reads] with z hz
  rw [reads_dilate,slash_apply]
  convert hz using 1
  unfold qp qParam
  rw [← Complex.exp_nat_mul,Mer.diag]
  congr 1
  push_cast
  have nd : (d:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have ne : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have r : (a:ℂ)/b = d*n/e := by
    rw [eq_div_iff ne,mul_comm]
    exact_mod_cast hn
  rw [r]
  field_simp


open HahnSeries

lemma limit (h : f.HasQ d s) (k : 0 ≤ s.orderTop) :
    Tendsto f atImInfty (𝓝 (s.coeff 0)) := by
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (zero_le_orderTop_iff.mp k)
  have hh := h.tendsto.mul ((tendsto_nhdsWithin_iff.mp (qp_lim h.pos)).1.pow n)
  have ec : s.coeff 0 = s.leadingCoeff * 0^n := by
    rcases eq_or_ne n 0 with rfl|ne
    · simp [leadingCoeff_eq,hn]
    · rw [coeff_eq_zero_of_lt_order (by omega),zero_pow ne,mul_zero]
  rw [ec]
  exact hh.congr' (.of_forall fun z ↦ by
    rw [hn,zpow_natCast,div_mul_cancel₀ _ (pow_ne_zero _ (qp_ne _))])

lemma bounded (h : f.HasQ d s) (k : 0 ≤ s.orderTop) : IsBoundedAtImInfty f := by
  obtain ⟨c,hc⟩ := (h.limit k).norm.isBoundedUnder_le
  change ∀ᶠ z in atImInfty, ‖f z‖ ≤ c at hc
  exact Asymptotics.isBigO_iff.mpr ⟨c, by simpa⟩

end HasQ

lemma Reg.pow {z} (h : f.Reg z) (n : ℕ) : (f^n).Reg z := by
  induction n with
  | zero => rw [pow_zero]; exact hol_one z
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma Reg.pow_apply {z} (h : f.Reg z) (n : ℕ) : (f^n) z = f z ^ n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ,(h.pow _).mul_apply h,ih,pow_succ]


lemma Growth.of_pow {n : ℕ} (hn : 0 < n) (h : (f^n).Growth) : f.Growth := by
  obtain ⟨C,h⟩ := h
  refine ⟨C/n,?_⟩
  filter_upwards [h] with z hz
  by_cases e : f z = 0
  · simp [e, (Real.exp_pos _).le]
  rw [(Reg.of_ne e).pow_apply,norm_pow] at hz
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  exact hz

lemma Growth.slash (h : f.Growth) {a : GQ} (ha : a 1 0 = 0) :
    (slash a f).Growth := by
  obtain ⟨C,h⟩ := h
  refine ⟨C * |(a 0 0 : ℝ) / a 1 1|,?_⟩
  filter_upwards [(tend_high ha).eventually h] with z hz
  rw [slash_apply,mul_assoc]
  have e : (a.real • z).im = |(a 0 0 : ℝ) / a 1 1| * z.im := by
    have hh : a.real 1 0 = 0 := by simp [ha]
    simp only [im_smul,num,denom,hh]
    simp [abs_div,abs_mul,abs_of_pos z.im_pos, mul_div_right_comm]
  rwa [← e]

end Mer
end BSD.Modular.GF


end

/-! Specialization calculus for Mer. -/

@[expose] public noncomputable section

namespace BSD.Modular.GF.Mer
open UpperHalfPlane

/-- Regular at z with given value. -/
def Spec (f : Mer) (z : ℍ) (v : ℂ) := f.Reg z ∧ f z = v

variable {f g : Mer} {z : ℍ} {u v : ℂ}

lemma Reg.spec (h : f.Reg z) : f.Spec z (f z) := ⟨h,rfl⟩

namespace Spec

lemma eq (h : f.Spec z u) : f z = u := h.2
lemma reg (h : f.Spec z u) : f.Reg z := h.1

lemma scalar (v : ℂ) : Spec (algebraMap ℂ Mer v) z v :=
  ⟨hol_const _ _,algebraMap_apply ..⟩

lemma zero : Spec 0 z 0 := ⟨hol_zero _,zero_apply _⟩
lemma one : Spec 1 z 1 := ⟨hol_one _,one_apply _⟩

lemma natCast (n : ℕ) : Spec n z n := by
  have h := scalar (z := z) n
  rwa [map_natCast] at h

lemma ofNat (n : ℕ) [n.AtLeastTwo] : Spec ofNat(n) z ofNat(n) := natCast n


lemma intCast (n : ℤ) : Spec n z n := by
  have h := scalar (z := z) n
  rwa [map_intCast] at h
lemma ratCast (c : ℚ) : Spec c z c := by
  have h := scalar (z := z) c
  rwa [map_ratCast] at h

lemma add (h : f.Spec z u) (k : g.Spec z v) : (f+g).Spec z (u+v) :=
  ⟨h.1.add k.1,by rw [h.1.add_apply k.1,h.2,k.2]⟩
lemma mul (h : f.Spec z u) (k : g.Spec z v) : (f*g).Spec z (u*v) :=
  ⟨h.1.mul k.1,by rw [h.1.mul_apply k.1,h.2,k.2]⟩

lemma neg (h : f.Spec z u) : (-f).Spec z (-u) := by simpa using (intCast (-1)).mul h

lemma sub (h : f.Spec z u) (k : g.Spec z v) : (f-g).Spec z (u-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

lemma inv (h : f.Spec z u) (n : u ≠ 0) : (f⁻¹).Spec z (u⁻¹) :=
  ⟨Reg.inv (h.eq ▸ n),by rw [inv_apply,h.eq]⟩

lemma div (h : f.Spec z u) (k : g.Spec z v) (n : v ≠ 0) : (f/g).Spec z (u/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul (k.inv n)

lemma pow (h : f.Spec z u) (n : ℕ) : (f^n).Spec z (u^n) :=
  ⟨h.reg.pow n,by rw [h.reg.pow_apply,h.eq]⟩


lemma ne_zero (h : f.Spec z u) (n : u ≠ 0) : f ≠ 0 := fun e ↦ n (by rw [← h.eq,e,zero_apply])

end Spec

def regRing (z : ℍ) : Subalgebra ℂ Mer where
  carrier := {f | f.Reg z}
  mul_mem' := Reg.mul
  add_mem' := Reg.add
  algebraMap_mem' _ := hol_const _ _

def evalReg (z : ℍ) : regRing z →ₐ[ℂ] ℂ where
  toFun f := f.val z
  map_zero' := zero_apply _
  map_one' := one_apply _
  map_add' a b := Reg.add_apply a.property b.property
  map_mul' a b := Reg.mul_apply a.property b.property
  commutes' a := (algebraMap_apply a z).trans (Algebra.algebraMap_self_apply _).symm

lemma Spec.aeval (h : f.Spec z v) (p : Polynomial ℂ) :
    (Polynomial.aeval f p).Spec z (Polynomial.aeval v p) := by
  let a : regRing z := ⟨f,h.reg⟩
  let x := Polynomial.aeval a p
  have e : x.val = Polynomial.aeval f p := by
    exact (Polynomial.aeval_algHom_apply (regRing z).val a p).symm
  refine e ▸ (show x.val.Spec _ _ from ⟨x.property,?_⟩)
  change evalReg z (Polynomial.aeval a p) = _
  rw [← Polynomial.aeval_algHom_apply,← h.eq]
  rfl


lemma q_rat {d : ℕ} (hd : 0 < d) (c : ℚ) : HasQ (c : Mer) d c := by
  have h := q_const hd c
  rwa [map_ratCast,map_ratCast] at h

lemma q_ofNat {d : ℕ} (hd : 0 < d) (n : ℕ) [n.AtLeastTwo] : HasQ ofNat(n) d ofNat(n) := by
  have h := q_const hd n
  rw [map_natCast,map_natCast] at h
  exact h

end BSD.Modular.GF.Mer

end
end OAI.NumberTheory.BirchSwinnertonDyer
