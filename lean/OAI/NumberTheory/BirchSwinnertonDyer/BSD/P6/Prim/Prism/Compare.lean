module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Clarity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Thetas

/-!
# Comparison

Compare an x-difference with the Green's function by its divisor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism

open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Complex Filter Set
open scoped Topology
scoped instance [Plate] : Weft where
  period := gRoot
  trace := gB
  re_eq := by rw [gRoot_re]; ring
  up := gRoot_im_pos

variable [Palette]

def mirror : Glass (refE.pts ℂ) where
  p := wave
  onto := wave_surjective
  ker z := by
    rw [wave_eq_zero]
    simp only [gArch_apply]
    exact ⟨fun ⟨a,h⟩ => ⟨(a.re,a.im),h⟩, fun ⟨l,h⟩ => ⟨⟨l.1,l.2⟩,h⟩⟩

variable {P T : refE.pts ℂ}

private lemma dx (h : P ≠ 0) :
    HasDerivAt (fun z => x (wave z + P)) (2*y P*Omega) 0 := by
  simp_rw [add_comm _ P,wave_exp]
  simpa [dt_waveVelocity] using! (hasDerivAt_x eqn waveVelocity P h)

private def a := algebraMap ℚ ℂ eqn.a₄

private lemma doubled (hp : P ≠ 0) : P+P = 0 ↔ y P = 0 := by
  simpa using! dup_zero_iff hp

lemma d_bevel (hp : P ≠ 0) (T : refE.pts ℂ) :
    HasDerivAt (mirror.view (bevel T) P) (2*y P*Omega) 0 :=
  (dx hp).sub_const _

private lemma diff (P T : refE.pts ℂ) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ (fun w => bevel T (wave w + P)) z := by
  filter_upwards [mirror.near_zero P] with z h
  refine (mirror.deriv_view (F := fun Q => bevel T (Q+P)) (z := z) (d := 2*y (mirror.p z + P)*Omega) ?_).differentiableAt
  unfold Glass.view
  simp only [add_assoc]
  exact d_bevel h T

local notation "atSpin" => 𝓝[≠] (0:ℂ)

open WeierstrassCurve.Affine in
private lemma double_zero (hp : P ≠ 0) (hy : y P = 0) :
    ∃ c ≠ (0:ℂ), Tendsto (fun z => (x (wave z + P) - x P) / z^2) atSpin (𝓝 c) := by
  let w := 3*x P^2 + a
  have nw : w ≠ 0 := by
    apply Ne.symm
    simpa [hy,w,a] using
      ((nonsingular_iff ..).mp (equation_iff_nonsingular.mp (equation hp))).2
  have dy : HasDerivAt (fun z => y (wave z + P)) (w*Omega) 0 := by
    simp_rw [add_comm _ P,wave_exp]
    simpa [dt_waveVelocity,w,a] using! (hasDerivAt_y eqn waveVelocity P hp)
  let c (z : ℂ) := x (wave z + P)^2 + x (wave z + P)*x P + x P^2 + a
  have cc : Tendsto c atSpin (𝓝 w) := by
    rw [show w = c 0 by simp [c,w]; ring]
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    unfold c
    have := (dx hp).continuousAt
    exact ((((this.pow 2).add (this.mul continuousAt_const)).add
      continuousAt_const).add continuousAt_const)
  have t := hasDerivAt_iff_tendsto_slope.mp dy
  refine ⟨_,div_ne_zero (pow_ne_zero _ (mul_ne_zero nw Omega_ne)) nw,((t.pow 2).div cc nw).congr' ?_⟩
  have eq {Q : refE.pts ℂ} (n : Q ≠ 0) :
      y Q^2 = x Q^3 + a*x Q + algebraMap ℚ ℂ eqn.a₆ := by
    simpa [a] using! (equation_iff ..).mp (equation n)
  filter_upwards [cc.eventually_ne nw,mirror.near_zero P] with z nz hz
  change wave z + P ≠ 0 at hz
  have ey : y (wave z + P)^2 = c z * (x (wave z + P) - x P) := by
    have k := eq hp
    rw [hy] at k
    unfold c
    linear_combination eq hz - k
  rw [Pi.div_apply,slope_def_field, map_zero, zero_add, hy, sub_zero, sub_zero,
       div_pow, ey, mul_div_assoc, mul_div_cancel_left₀ _ nz]

open scoped Classical in
private def spot (P : refE.pts ℂ) : ℂ := if P = 0 then -1 else 0

def pass (F : refE.pts ℂ → ℂ) (T P : refE.pts ℂ) :=
  (F P - F (P+T)) - (F (P-T) - F P)

private lemma bevel_profile (nt : T ≠ 0) (P : refE.pts ℂ) :
    Profile (pass spot T P) 0 (fun z => doubleLog (bevel T (wave z + P))) := by
  rcases eq_or_ne P 0 with rfl|hp
  · rw [show pass spot T 0 = ↑(-2:ℤ) by simp [pass,spot,nt]; norm_num]
    refine profile_of_principal (diff ..) (one_div_ne_zero (pow_ne_zero 2 Omega_ne)) ?_
    have h : Tendsto (fun z : ℂ => z^2 * x (wave z)) atSpin (𝓝 (1 / (Omega:ℂ)^2)) := by
      rw [← dt_waveVelocity]
      simp_rw [wave_exp]
      exact (principal_exp eqn _ (dt_waveVelocity.symm ▸ Omega_ne)).1
    have c := (continuousAt_id (x := (0:ℂ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [bevel, mul_sub,mul_comm] using! h.sub ((c.pow 2).mul_const (x T))
  rcases eq_or_ne (x P) (x T) with e|e
  · have wd : pass spot T P = 1 - spot (P+P) := by
      have sp : spot P = 0 := _root_.ite_eq_right hp
      rcases (x_eq_iff hp nt).mp e with h|h
      · simp [pass, ← h,sp,show spot 0 = -1 by simp [spot]]; ring
      · rw [pass,show T = -P by rw [h,neg_neg],sp]
        simp [show spot 0 = -1 by simp [spot]]
    rcases eq_or_ne (P+P) 0 with d|d
    · rw [show pass spot T P = ↑(2:ℤ) by rw [wd,d]; norm_num [spot]]
      obtain ⟨c,n,h⟩ := double_zero hp ((doubled hp).mp d)
      exact profile_of_principal (diff ..) n (by simpa [bevel,e] using! h)
    · rw [show pass spot T P = ↑(1:ℤ) by rw [wd]; simp [spot,d]]
      have n := mt (doubled hp).mpr d
      refine profile_of_principal (diff ..) (mul_ne_zero (mul_ne_zero two_ne_zero n) Omega_ne) ?_
      exact (hasDerivAt_iff_tendsto_slope.mp (dx hp)).congr fun z => by simp [slope_def_field,bevel,e]
  · have r : ¬(P=T ∨ P= -T) := mt (x_eq_iff hp nt).mpr e
    push Not at r
    rw [show pass spot T P = ↑(0:ℤ) by
      simp [pass,spot,hp,sub_eq_zero,add_eq_zero_iff_eq_neg,r]]
    refine profile_of_principal (diff ..) (sub_ne_zero.mpr e) ?_
    simpa [bevel] using! ((dx hp).sub_const (x T)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))

private lemma pass_profile (T P : refE.pts ℂ) :
    Profile (pass spot T P) 0 (mirror.view (pass mirror.g T) P) := by
  classical
  unfold Glass.view pass
  simp only [add_assoc,add_sub_assoc]
  have p Q : Profile (spot Q) κ (mirror.view mirror.g Q) := mirror.profile Q
  convert! ((p P).sub (p (P+T))).sub ((p (P-T)).sub (p P)) using 1
  simp

private lemma pass_first (h : Clear T P) :
    First (mirror.view (pass mirror.g T) P) (pass (fun Q => -mirror.S Q 1) T P) := by
  unfold Glass.view pass
  simp only [add_assoc,add_sub_assoc]
  have p := mirror.g_first h.1
  exact (p.sub (mirror.g_first h.2.1)).sub ((mirror.g_first h.2.2).sub p)

private lemma bevel_first (n : T ≠ 0) (h : Clear T P) :
    First (fun z => doubleLog (mirror.view (bevel T) P z)) (Omega * dbevel T P) := by
  have e : mirror.view (bevel T) P 0 = bevel T P := by simp [Glass.view]
  convert! First.log (d_bevel h.1 T) (e.symm ▸ h.ne n) using 1
  rw [e,dbevel]; ring

theorem bevel_log (n : T ≠ 0) :
    ∃ c, ∀ P, Clear T P → doubleLog (bevel T P) = pass mirror.g T P + c := by
  let F (P : refE.pts ℂ) := doubleLog (bevel T P) - pass mirror.g T P
  have p P : Profile 0 0 (mirror.view F P) := by
    simpa using! (bevel_profile n P).sub (pass_profile T P)
  obtain ⟨c,e⟩ := mirror.clarity p
  refine ⟨c, fun P h => ?_⟩
  rw [← e P ((bevel_first n h).sub (pass_first h)).continuousAt]
  unfold F
  ring

lemma finite_dirty (T : refE.pts ℂ) : {P | ¬Clear T P}.Finite := by
  refine (((finite_singleton T).insert (-T)).insert 0).subset ?_
  intro P
  simp [Clear,sub_eq_zero,add_eq_zero_iff_eq_neg]; tauto

lemma often_clean (h : Clear T P) :
    ∀ᶠ z in 𝓝 (0:ℂ), Clear T (mirror.p z + P) := by
  obtain ⟨w,rfl⟩ := mirror.onto P
  have t : Tendsto (fun z => z+w) (𝓝 (0:ℂ)) (𝓝 w) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).add_const w
  simp only [← map_add]
  exact t.eventually ((mirror.open_of_cofinite (finite_dirty T)).mem_nhds h)

theorem dbevel_S (n : T ≠ 0) (h : Clear T P) :
    Omega * dbevel T P = pass (fun Q => -mirror.S Q 1) T P := by
  obtain ⟨c,e⟩ := bevel_log n
  exact (bevel_first n h).agree ((pass_first h).add_const c)
    ((often_clean h).mono fun _ => e _)

/-! ## Norm over CM fibers -/

abbrev Points := refE.pts ℂ

variable {v : Gauss ℤ}

def stack (hv : v ≠ 0) (P : Points) : Finset Points :=
  (finite_cmEt qbarComplex hv P).toFinset

lemma mem_stack {Q : Points} {hv : v ≠ 0} :
    Q ∈ stack hv P ↔ cmC v Q = P := by simp [stack]

lemma stack_trace (hv : v ≠ 0) (h : P ≠ 0) :
    (stack hv P).card = gNorm v ∧ ∑ Q ∈ stack hv P, mirror.g Q = mirror.g P := by
  let : Fintype {Q // (cmC v).toAddMonoidHom Q = P} := (finite_cmEt qbarComplex hv P).fintype
  have t := mirror.trace (cmC v).toAddMonoidHom (gArch v) (by simpa) (cmC_wave v) h
  rw [gNorm_arch,Nat.cast_inj] at t
  have sum (f : Points → ℂ) :
      ∑ Q ∈ stack hv P, f Q = ∑ R : {Q // (cmC v).toAddMonoidHom Q = P}, f R.val :=
    Finset.sum_subtype _ (fun _ => mem_stack) _
  refine ⟨?_,(sum _).trans t.2⟩
  have c := sum (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_inj] at c
  exact c.trans t.1

lemma stack_shift (hv : v ≠ 0) (P R : Points) :
    stack hv (P + cmC v R) = (stack hv P).map (Equiv.addRight R).toEmbedding := by
  ext Q
  rw [mem_stack,Finset.mem_map_equiv,mem_stack]
  change _ ↔ cmC v (Q + -R) = P
  rw [← sub_eq_add_neg,map_sub,sub_eq_iff_eq_add]

lemma stack_prod_shift (hv : v ≠ 0) (P R : Points) (f : Points → ℂ) :
    ∏ Q ∈ stack hv P, f (Q+R) = ∏ Q ∈ stack hv (P + cmC v R), f Q := by
  rw [stack_shift,Finset.prod_map]; rfl

lemma stack_trace_shift (hv : v ≠ 0) (P R : Points) (h : P + cmC v R ≠ 0) :
    (stack hv P).card = gNorm v ∧
    ∑ Q ∈ stack hv P, mirror.g (Q+R) = mirror.g (P + cmC v R) := by
  have e := stack_trace hv h
  rw [stack_shift,Finset.sum_map,Finset.card_map] at e
  exact e

omit [Palette] in
lemma doubleLog_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (n : ∀ i ∈ s, f i ≠ 0) :
    doubleLog (∏ i ∈ s, f i) = ∑ i ∈ s, doubleLog (f i) := by
  rw [doubleLog,norm_prod,Real.log_prod (fun i hi => norm_ne_zero_iff.mpr (n i hi)),
    ofReal_sum,Finset.mul_sum]
  rfl

private def spread (hv : v ≠ 0) (T P : Points) :=
  (∏ Q ∈ stack hv P, bevel T Q) / bevel (cmC v T) P

lemma nz {Q : Points} (n : cmC v Q ≠ 0) : Q ≠ 0 :=
  fun e => n (by rw [e,map_zero])

private lemma clear_lift (h : Clear (cmC v T) P) {hv : v ≠ 0} {Q : Points}
    (hQ : Q ∈ stack hv P) : Clear T Q := by
  obtain rfl := mem_stack.mp hQ
  unfold Clear at h
  rw [← map_add, ← map_sub] at h
  exact ⟨nz h.1,nz h.2.1,nz h.2.2⟩

private lemma spread_diff (hv : v ≠ 0) (n : cmC v T ≠ 0) (h : Clear (cmC v T) P) :
    DifferentiableAt ℂ (mirror.view (spread hv T) P) 0 := by
  refine DifferentiableAt.fun_div (c := fun z => ∏ Q ∈ stack hv (wave z + P), bevel T Q) ?_
    (d_bevel h.1 _).differentiableAt (by simpa [Glass.view] using h.ne n)
  have e (z : ℂ) :
      ∏ Q ∈ stack hv (wave z + P), bevel T Q =
      ∏ Q ∈ stack hv P, mirror.view (bevel T) Q (z / gArch v) := by
    have w := stack_prod_shift hv P (wave (z/gArch v)) (bevel T)
    rw [cmC_wave,mul_div_cancel₀ _ (by simpa)] at w
    rw [add_comm,← w]
    exact Finset.prod_congr rfl (fun _ _ => by rw [add_comm]; rfl)
  simp_rw [e]
  refine DifferentiableAt.fun_finsetProd (fun Q hQ => ?_)
  have d := (d_bevel (clear_lift h hQ).1 T).differentiableAt
  rw [← zero_div (gArch v)] at d
  exact d.comp _ (f := fun z => z/gArch v) (by fun_prop)

private lemma spread_num (hv : v ≠ 0) (n : cmC v T ≠ 0) (h : Clear (cmC v T) P) :
    (∏ Q ∈ stack hv P, bevel T Q) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hQ => (clear_lift h hQ).ne (nz n)

private lemma spread_const (hv : v ≠ 0) (n : cmC v T ≠ 0)
    {R : Points} (hp : Clear (cmC v T) P) (hr : Clear (cmC v T) R) :
    spread hv T P = spread hv T R := by
  obtain ⟨b,eb⟩ := bevel_log (nz n)
  obtain ⟨c,ec⟩ := bevel_log n
  refine mirror.phase (c := gNorm v * b - c) (finite_dirty (cmC v T)) (fun P h => ?_) hp hr
  refine ⟨div_ne_zero (spread_num hv n h) (h.ne n), spread_diff hv n h, ?_⟩
  rw [spread,doubleLog_div (spread_num hv n h) (h.ne n),ec _ h,
    doubleLog_prod _ _ (fun _ hQ => (clear_lift h hQ).ne (nz n)),
    Finset.sum_congr rfl (fun _ hQ => eb _ (clear_lift h hQ))]
  simp only [pass,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    (stack_trace hv h.1).1,(stack_trace hv h.1).2,(stack_trace_shift hv P T h.2.1).2]
  have e := (stack_trace_shift hv P (-T) (by rw [map_neg,← sub_eq_add_neg]; exact h.2.2)).2
  rw [map_neg] at e
  simp only [← sub_eq_add_neg] at e
  rw [e]
  ring

lemma stack_wing (hv : v ≠ 0) (n : cmC v T ≠ 0)
    (h : Clear (cmC v T) (P + cmC v T))
    (k : Clear (cmC v T) (P + 2 • cmC v T)) :
    ∏ Q ∈ stack hv P, wing T Q = wing (cmC v T) P := by
  simp only [wing,Finset.prod_div_distrib]
  rw [stack_prod_shift,stack_prod_shift,map_nsmul]
  exact (div_eq_div_iff (spread_num hv n h) (h.ne n)).mpr
    (((div_eq_div_iff (k.ne n) (h.ne n)).mp (spread_const hv n k h)).trans (mul_comm ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
