module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Compare

/-!
# Theta units over ℂ

Exact logarithm and logarithmic derivative formulas. Norm compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism

open Common Finset Filter Topology
variable [Palette]
variable {u v a : Gauss ℤ} {P Q T : Points}

abbrev thetaC (u : Gauss ℤ) := theta u qbarComplex

lemma intertwine (u v : Gauss ℤ) (P : Points) :
    cmC u (cmC v P) = cmC v (cmC u P) := by
  simp only [← Module.End.mul_apply,← map_mul]; rw [mul_comm]

lemma back (v : Gauss ℤ) (P : Points) :
    gNorm v • P = cmC (star v) (cmC v P) := by
  simpa using (cmEt_pair qbarComplex (star v) P).symm

private lemma kill (hc : (gNorm u).Coprime (gNorm v)) (t : cmC u T = 0)
    (n : cmC v T = 0) : T = 0 := by
  have s : gNorm u • T = 0 := by rw [back,t,map_zero]
  have m : gNorm v • T = 0 := by rw [back,n,map_zero]
  have h := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero s) (addOrderOf_dvd_of_nsmul_eq_zero m)
  simpa [hc.gcd_eq_one] using h

private lemma inj (hu : u ≠ 0) (hc : (gNorm u).Coprime (gNorm v)) (P : Points) :
    Set.InjOn (cmC v) ↑(stack hu P) :=
  fun _ hx _ hy e => sub_eq_zero.mp (kill hc
    (by rw [map_sub,mem_stack.mp hx,mem_stack.mp hy,sub_self])
    (by rw [map_sub,e,sub_self]))

open scoped Classical

private lemma image_stack (hu : u ≠ 0) (hc : (gNorm u).Coprime (gNorm v)) (P : Points) :
    (stack hu P).image (cmC v) = stack hu (cmC v P) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro _ hx
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hx
    rw [mem_stack,intertwine,mem_stack.mp hQ]
  · obtain ⟨R,e⟩ := cmEt_surjective qbarComplex hu (cmC v P - P)
    rw [card_image_of_injOn (inj _ hc _),
      show cmC v P = P + cmC u R by rw [e]; abel, stack_shift,card_map]

lemma prod_stack_map (hu : u ≠ 0) (hc : (gNorm u).Coprime (gNorm v)) (P : Points)
    (f : Points → ℂ) :
    ∏ Q ∈ stack hu P, f (cmC v Q) = ∏ Q ∈ stack hu (cmC v P), f Q := by
  rw [← image_stack hu hc,prod_image (inj _ hc _)]

private def propeller (T P : Points) := if T = 0 then 1 else wing T P

private lemma propeller_ne (h : cmC u P ≠ 0) (t : cmC u T = 0) : propeller T P ≠ 0 := by
  rw [propeller]; split
  · exact one_ne_zero
  · exact wing_ne h t ‹_›

private lemma theta_stack (hu : u ≠ 0) (P : Points) :
    thetaC u P = ∏ T ∈ stack hu 0, propeller T P := by
  have e : (stack hu 0).erase 0 = (feathers u).map
      ⟨refE.mapPts qbarComplex,refE.mapPts_injective qbarComplex⟩ := by
    ext T
    rw [mem_erase,mem_stack,Finset.mem_map]
    constructor
    · rintro ⟨n,t⟩
      obtain ⟨R,rfl⟩ := lift_division (gNorm_eq_zero.not.mpr hu) qbarComplex 0 T
        (by rw [back,t,map_zero,map_zero])
      refine ⟨R,(mem_feathers hu R).mpr ⟨?_,?_⟩,rfl⟩
      · exact fun e => n (by rw [e,map_zero])
      · exact refE.mapPts_injective qbarComplex (by rw [map_cm,t,map_zero])
    · rintro ⟨T,h,rfl⟩
      exact feather hu qbarComplex h
  rw [← mul_prod_erase _ _ (mem_stack.mpr (map_zero _) : (0:Points) ∈ stack hu 0),
    e,prod_map,show propeller 0 P = 1 by simp [propeller],one_mul]
  exact prod_congr rfl fun T h => (_root_.ite_eq_right (feather hu qbarComplex h).1).symm

theorem stack_theta (hu : u ≠ 0) (hv : v ≠ 0) (hc : (gNorm u).Coprime (gNorm v))
    (h : cmC u P ≠ 0) :
    ∏ Q ∈ stack hv P, thetaC u Q = thetaC u P := by
  simp_rw [theta_stack hu]
  have e := prod_stack_map hu hc 0 (fun T => propeller T P)
  rw [map_zero] at e
  rw [Finset.prod_comm,← e]
  refine prod_congr rfl fun T hT => ?_
  rcases eq_or_ne T 0 with rfl|n
  · simp [propeller]
  have t := mem_stack.mp hT
  have k := mt (kill hc t) n
  have s : cmC u (cmC v T) = 0 := by rw [intertwine,t,map_zero]
  simpa [propeller,n,k] using stack_wing hv k (clear_add h s) (clear_two h s)

private lemma propeller_log (h : cmC u P ≠ 0) (t : cmC u T = 0) :
    doubleLog (propeller T P) = mirror.g P - 3 * mirror.g (T + P)
      + 3 * mirror.g (2 • T + P) - mirror.g (3 • T + P) := by
  rcases eq_or_ne T 0 with rfl|n
  · simp [propeller,doubleLog]
  obtain ⟨b,e⟩ := bevel_log n
  rw [propeller,_root_.ite_eq_right n,wing,doubleLog_div ((clear_two h t).ne n) ((clear_add h t).ne n),
    e _ (clear_two h t),e _ (clear_add h t),pass,pass]
  abel_nf
  ring

/-- Exact comparison, with no undetermined additive constant. -/
theorem theta_log (hu : Mild u) (h : cmC u P ≠ 0) :
    doubleLog (thetaC u P) = gNorm u * mirror.g P - mirror.g (cmC u P) := by
  have ⟨c,e⟩ := stack_trace_shift hu.ne 0 P (by simpa)
  rw [zero_add] at e
  have r (k : ℕ) (d : k ∣ 6) :
      ∑ T ∈ stack hu.ne 0, mirror.g (k • T + P) = mirror.g (cmC u P) := by
    have hc : (gNorm u).Coprime (gNorm k) := by simpa using (Nat.Coprime.of_dvd_right d hu)
    have s := sum_image (f := fun T => mirror.g (T+P)) (inj hu.ne hc 0)
    rw [image_stack _ hc,map_zero,e,map_natCast] at s
    simp_rw [Module.End.natCast_apply] at s
    exact s.symm
  rw [theta_stack hu.ne,doubleLog_prod _ _ (fun T t => propeller_ne h (mem_stack.mp t)),
    sum_congr rfl (fun T t => propeller_log h (mem_stack.mp t))]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,c,← mul_sum,e,
    r 2 (by decide),r 3 (by decide)]
  ring

private def Spinning (f : Points → ℂ) (P : Points) (d : ℂ) : Prop :=
  f P ≠ 0 ∧ HasDerivAt (mirror.view f P) (Omega * d * f P) 0

namespace Spinning
variable {f g : Points → ℂ} {d e : ℂ}

private lemma div (h : Spinning f P d) (k : Spinning g P e) :
    Spinning (fun Q => f Q / g Q) P (d-e) := by
  refine ⟨div_ne_zero h.1 k.1,?_⟩
  have n := k.1
  convert! h.2.div k.2 (by simpa [Glass.view]) using 1
  simp only [Glass.view,map_zero,zero_add]
  field_simp

private lemma mul (h : Spinning f P d) (k : Spinning g P e) :
    Spinning (fun Q => f Q * g Q) P (d+e) := by
  refine ⟨mul_ne_zero h.1 k.1,?_⟩
  convert! h.2.mul k.2 using 1
  simp only [Glass.view,map_zero,zero_add]
  ring

private lemma prod {ι : Type} {f : ι → Points → ℂ} {d : ι → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, Spinning (f i) P (d i)) :
    Spinning (fun Q => ∏ i ∈ s, f i Q) P (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Spinning]
    exact hasDerivAt_const ..
  | @insert i s hi ih =>
    simp only [mem_insert,forall_eq_or_imp] at h
    simp only [prod_insert hi,sum_insert hi]
    exact mul h.1 (ih h.2)

private lemma shift (n : T ≠ 0) {R : Points} (h : Clear T (P + R)) :
    Spinning (fun Q => bevel T (Q + R)) P (dbevel T (P + R)) := by
  have ne := h.ne n
  refine ⟨ne,?_⟩
  unfold Glass.view
  simp only [add_assoc]
  convert! d_bevel h.1 T using 1
  rw [dbevel,mul_assoc,div_mul_cancel₀ _ ne]
  ring

end Spinning

lemma theta_deriv (hu : u ≠ 0) (h : cmC u P ≠ 0) :
    HasDerivAt (mirror.view (thetaC u) P)
      (Omega * dtheta u qbarComplex P * thetaC u P) 0 := by
  refine (show Spinning (thetaC u) P (dtheta u qbarComplex P) from ?_).2
  unfold thetaC theta dtheta
  refine Spinning.prod _ fun T hT => ?_
  obtain ⟨n,t⟩ := feather hu qbarComplex hT
  exact (Spinning.shift n (clear_two h t)).div (Spinning.shift n (clear_add h t))

lemma locally (hu : u ≠ 0) (h : cmC u P ≠ 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), cmC u (mirror.p z + P) ≠ 0 := by
  obtain ⟨w,rfl⟩ := mirror.onto P
  have t : Tendsto (fun z => z+w) (𝓝 (0:ℂ)) (𝓝 w) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).add_const w
  simp only [← map_add]
  exact t.eventually ((mirror.open_of_cofinite
    (good := fun Q => cmC u Q ≠ 0) (by simpa using finite_cmEt qbarComplex hu 0)).mem_nhds h)

/-- Wirtinger derivative of the comparison. -/
theorem dtheta_S (hu : Mild u) (h : cmC u P ≠ 0) :
    Omega * dtheta u qbarComplex P =
      gNorm u * (-mirror.S P 1) - gArch u * (-mirror.S (cmC u P) 1) := by
  have ne : thetaC u P ≠ 0 := theta_ne h
  have e := First.log (theta_deriv hu.ne h) (by simpa [Glass.view])
  rw [show mirror.view (thetaC u) P 0 = thetaC u P by simp [Glass.view],mul_div_cancel_right₀ _ ne] at e
  refine e.agree (((mirror.g_first (nz h)).scale (gNorm u)).sub
    ((mirror.g_first h).comp (gArch u))) ?_
  unfold Glass.view
  filter_upwards [locally hu.ne h] with z hz
  rw [theta_log hu hz,map_add,show mirror.p = wave from rfl,cmC_wave]

/-! ## Change of smoothing -/

private def pair (u v : Gauss ℤ) (P : Points) :=
  thetaC u P ^ gNorm v / thetaC u (cmC v P)

private lemma both (h : cmC (u*v) P ≠ 0) :
    cmC u P ≠ 0 ∧ cmC u (cmC v P) ≠ 0 := by
  rw [map_mul,Module.End.mul_apply] at h
  exact ⟨nz (by rwa [intertwine v u]),h⟩

private lemma pair_at (hu : Mild u) (h : cmC (u*v) P ≠ 0) :
    pair u v P ≠ 0 ∧ DifferentiableAt ℂ (mirror.view (pair u v) P) 0 ∧
    doubleLog (pair u v P) =
      gNorm v * (gNorm u * mirror.g P - mirror.g (cmC u P))
      - (gNorm u * mirror.g (cmC v P) - mirror.g (cmC (u*v) P)) := by
  obtain ⟨p,q⟩ := both h
  have n : thetaC u P ^ gNorm v ≠ 0 := pow_ne_zero _ (theta_ne p)
  have m : thetaC u (cmC v P) ≠ 0 := theta_ne q
  refine ⟨div_ne_zero n m,?_,?_⟩
  · unfold Glass.view pair
    simp only [map_add, show mirror.p = wave from rfl,cmC_wave]
    refine ((theta_deriv hu.ne p).differentiableAt.pow _).div ?_ (by simpa using m)
    have d := (theta_deriv hu.ne q).differentiableAt
    rw [← mul_zero (gArch v)] at d
    exact d.comp _ (f := fun z => gArch v * z) (by fun_prop)
  · rw [pair,doubleLog_div n m,← zpow_natCast,doubleLog_zpow, Int.cast_natCast,
      theta_log hu p,theta_log hu q,map_mul,Module.End.mul_apply]

private lemma stack_pair (hu : Mild u) (ha : a ≠ 0)
    (cu : (gNorm u).Coprime (gNorm a)) (cv : (gNorm v).Coprime (gNorm a))
    (h : cmC (u*v) P ≠ 0) :
    ∏ Q ∈ stack ha P, pair u v Q = pair u v P := by
  obtain ⟨p,q⟩ := both h
  unfold pair
  rw [prod_div_distrib,prod_pow,prod_stack_map ha cv.symm,
    stack_theta hu.ne ha cu p,stack_theta hu.ne ha cu q]

theorem change_theta (hu : Mild u) (hv : Mild v) (h : cmC (u*v) P ≠ 0) :
    thetaC u P ^ gNorm v / thetaC u (cmC v P) =
    thetaC v P ^ gNorm u / thetaC v (cmC u P) := by
  let F Q := pair u v Q / pair v u Q
  have n := mul_ne_zero hu.ne hv.ne
  have d R (r : cmC (u*v) R ≠ 0) :
      F R ≠ 0 ∧ DifferentiableAt ℂ (mirror.view F R) 0 ∧ doubleLog (F R) = 0 := by
    obtain ⟨np,dp,lp⟩ := pair_at hu r
    obtain ⟨nq,dq,lq⟩ := pair_at hv (P := R) (v := u) (by rwa [mul_comm])
    refine ⟨div_ne_zero np nq,dp.div dq (by simpa [Glass.view]),?_⟩
    rw [show F R = _ from rfl,doubleLog_div np nq,lp,lq,mul_comm v u]; ring
  have h' : cmC (v*u) P ≠ 0 := by rwa [mul_comm]
  have fix (k : ℕ) (hk : k ≠ 0) (kd : k ∣ 6) : F P ^ (k^2) = F P := by
    have ha : (k : Gauss ℤ) ≠ 0 := by simpa
    have cu : (gNorm u).Coprime (gNorm k) := by simpa using Nat.Coprime.of_dvd_right kd hu
    have cv : (gNorm v).Coprime (gNorm k) := by simpa using Nat.Coprime.of_dvd_right kd hv
    have c Q (q : Q ∈ stack ha P) : F Q = F P := by
      have m : cmC (u*v) Q ≠ 0 :=
        nz (by rwa [intertwine (k : Gauss ℤ),mem_stack.mp q])
      exact mirror.phase (good := fun R => cmC (u*v) R ≠ 0)
        (by simpa using finite_cmEt qbarComplex n 0) d m h
    rw [← gNorm_natCast,← (stack_trace ha (nz h)).1,← prod_const,← prod_congr rfl c]
    unfold F
    rw [prod_div_distrib, stack_pair hu ha cu cv h, stack_pair hv ha cv cu h']
  refine (div_eq_one_iff_eq (pair_at hv h').1).mp (show F P = 1 from ?_)
  have r : F P ^ 4 = F P := fix 2 (by decide) (by decide)
  have s : F P ^ 9 = F P := fix 3 (by decide) (by decide)
  apply mul_right_cancel₀ (d P h).1
  generalize F P = x at *
  linear_combination (x^6+x^3+1) * r - x * s

/-! ## Transport out of ℂ -/

theorem smooth_impl (hu : Mild u) (hv : Mild v)
    {R : refE.pts Qa} (h : Safe (u*v) R) :
    thetaQ u R ^ gNorm v / thetaQ u (cm v R) =
    thetaQ v R ^ gNorm u / thetaQ v (cm u R) := by
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  simp only [map_div₀,map_pow,map_thetaQ,map_cm]
  exact change_theta hu hv (((safe_mapPts _ _).mpr h).cm_ne _)

theorem norm_impl {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (hK : Nonempty (K →ₐ[ℚ] ℂ)) (j : Qa →ₐ[ℚ] K)
    (hu : Mild u) (ha : a ≠ 0) (hc : (gNorm u).Coprime (gNorm a))
    {R : refE.pts K} (h : Safe u R) :
    ∏ᶠ Q : {Q // cmEt j a Q = R}, theta u j Q.val = theta u j R := by
  let : Fintype {Q // cmEt j a Q = R} := (finite_cmEt j ha R).fintype
  obtain ⟨f⟩ := hK

  -- As in OAI.NumberTheory.BirchSwinnertonDyer.BSD.exists_gal_precomp
  obtain ⟨g,e⟩ : ∃ g : GalAbs ℚ, ∀ x, f (j x) = qbarComplex (g x) := by
    let := qbarComplex.toRingHom.toAlgebra
    have : IsScalarTower ℚ Qa ℂ := .of_algebraMap_eq (fun x => (qbarComplex.commutes x).symm)
    exact ⟨(f.comp j).restrictNormal' Qa,fun x => ((f.comp j).restrictNormal_commutes Qa x).symm⟩
  have map := map_cmEt_gal j f qbarComplex g e
  have hu' : skew g u ≠ 0 := by simpa using hu.ne
  have ha' : skew g a ≠ 0 := by simpa
  apply (show Function.Injective f from f.injective)
  rw [finprod_eq_prod_of_fintype,map_prod,theta_gal j f qbarComplex g e u R]
  have safe : Safe (skew g u) (refE.mapPts f R) :=
    (safe_mapPts ..).mpr (by simpa [Safe])
  refine Eq.trans ?_ (stack_theta hu' ha' (by simpa) (safe.cm_ne _))
  refine prod_bij (fun Q _ => refE.mapPts f Q.val)
    (fun Q _ => mem_stack.mpr (by rw [← map,Q.property]))
    (fun _ _ _ _ h => Subtype.ext (refE.mapPts_injective f h)) ?_
    (fun Q _ => theta_gal j f qbarComplex g e u Q.val)
  intro T t
  have y := mem_stack.mp t
  obtain ⟨Q,rfl⟩ := lift_division (gNorm_eq_zero.not.mpr ha') f (cmEt j (star a) R) T
    (by rw [back,y,map,skew_star])
  exact ⟨⟨Q,refE.mapPts_injective f (by rwa [map])⟩,mem_univ _,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
