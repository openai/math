module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Solve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Tools

/-!
# Local density estimate
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Function Filter Module Metric
open Complex (I)
open scoped Topology ComplexConjugate ComplexOrder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Scene X} {D : Scene Y}

namespace Potential

lemma transport
    {V : Set Y} (op : IsOpen V) {y : Y → X}
    (hy : ∀ z ∈ V, D.HolAt C y z)
    (hD : ∀ z ∈ V, Bijective (D.D C y z))
    {inv : X → Y} (hi : C.Smooth D inv) (e : Set.LeftInvOn inv y V)
    {χ : Weight D.toStage} (cut : χ.Cut) (sub : tsupport χ ⊆ V) :
    ∃ w : Weight C.toStage, w.Cut ∧ tsupport w ⊆ y '' V ∧
      ∀ z ∈ V, w (y z) = χ z := by
  have hk := cut.compact.image_of_continuousOn
    (fun z hz ↦ (hy z (sub hz)).continuousAt.continuousWithinAt)
  have nh : ∀ x ∈ y '' tsupport χ, y '' V ∈ 𝓝 x := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨f,hf⟩ := (hy z (sub hz)).smooth.localIso (hD z (sub hz))
    have t : Tendsto f (𝓝 (y z)) (𝓝 z) := by
      simpa [ContinuousAt,show f (y z) = z from hf.left.self_of_nhds] using hf.smooth_inv.continuousAt
    filter_upwards [t (op.mem_nhds (sub hz)),hf.right] with x hx he
    exact ⟨f x,hx,he⟩
  obtain ⟨β,hβ,b,i⟩ := Weight.cutoff C.toStage hk nh
  let χ' : Weight C.toStage := ⟨_,hi.trans χ.smooth⟩
  refine ⟨β * χ',⟨?_,hβ.compact.mul_right⟩,(tsupport_mul_subset_left ..).trans b,?_⟩
  · intro x
    obtain ⟨b₀,b₁⟩ := hβ.small x
    obtain ⟨c₀,c₁⟩ := cut.small (inv x)
    exact ⟨mul_nonneg b₀ c₀,_root_.le_trans (_root_.mul_le_of_le_one_left c₀ b₁) c₁⟩
  · intro z hz
    change β (y z) * χ (inv (y z)) = χ z
    rw [e hz]
    by_cases h : χ z = 0
    · rw [h,mul_zero]
    · rw [(i _ ⟨z,subset_closure h,rfl⟩).self_of_nhds,one_mul]

lemma density_weight (g : Kahler C) (w : Weight C.toStage) (u) :
    g.density (w.c.act u).val = (w*w).val • g.density u.val := by
  funext x
  rw [Stage.weight_apply,Weight.mul_apply,← Complex.coe_smul]
  unfold Kahler.density Kahler.pair
  rw [w.c.act_apply,Herm.pair_smul_left,Herm.pair_smul_right,
    Weight.c_apply,Complex.conj_ofReal,smul_smul,Complex.ofReal_mul]

end Potential

structure Low (C : Scene X) (a : C.Form) (B : ℝ) : Prop where
  test : C.Test a
  le : (C.integral a).re ≤ B

lemma Potential.Bound.local_estimate {p : Potential C} {k u B} (h : p.Bound k u B)
    {V : Set Y} (op : IsOpen V) {y : Y → X}
    (hy : ∀ z ∈ V, D.HolAt C y z)
    (hD : ∀ z ∈ V, Bijective (D.D C y z))
    {inv : X → Y} (hi : C.Smooth D inv) (e : Set.LeftInvOn inv y V)
    {χ : Weight D.toStage} (cut : χ.Cut) (sub : tsupport χ ⊆ V)
    {U : ℝ} (u₀ : 0 ≤ U) (u₁ : ∀ z ∈ V, p.φ.exp (y z) ≤ U) :
    Low D ((χ*χ).val • D.pull C y (p.g.density u.val)) (B * U^k) := by
  obtain ⟨w,hw,b,eq⟩ := transport op hy hD hi e cut sub
  have sub' : tsupport (χ*χ).val ⊆ V := (tsupport_mul_subset_left ..).trans sub
  have t := Stage.test_weight (cut.mul cut).compact (χ*χ).smooth (fun z hz ↦
    (p.g.good_density (C.dR_good u _)).pull (hy z (sub' hz)).smooth)
  refine ⟨t, ?_⟩
  rw [D.integral_change C op e.injOn hy hD t (p.g.test_density (hw.test u).on)
    ((D.supp_weight ..).trans (Set.inter_subset_left.trans sub'))]
  · have l := h w hw U u₀ (fun x hx ↦ by obtain ⟨z,hz,rfl⟩ := b hx; exact u₁ z hz)
    rw [Kahler.L2_sq _ (hw.test u).on] at l
    exact l
  · rw [density_weight]
    exact (C.supp_weight ..).trans (Set.inter_subset_left.trans
      ((tsupport_mul_subset_left ..).trans b))
  · intro z hz
    rw [density_weight,D.pull_weight,Stage.weight_apply,Stage.weight_apply]
    simp [eq z hz]

lemma low_convex (a : C.Form) (B : ℝ) :
    Convex ℝ {g : X → ℝ | Low C (g • a) B} := by
  intro f hf g hg r s hr hs eq
  change Low C _ B at hf hg ⊢
  have e : (r • f + s • g) • a = (r:ℂ) • (f • a) + (s:ℂ) • (g • a) := by
    funext x
    simp [add_smul,mul_smul]
  rw [e]
  refine ⟨(hf.test.smul _).add (hg.test.smul _), ?_⟩
  rw [map_add,map_smul,map_smul _ (s:ℂ),smul_eq_mul,smul_eq_mul,Complex.add_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hf.le hr)
    (mul_le_mul_of_nonneg_left hg.le hs)).trans_eq (by rw [← add_mul,eq,one_mul])

lemma low_le {a : C.Form} (ha : C.Test a)
    (nn : ∀ x, C.orientation.Nonneg x (a x))
    {g : X → ℝ} {B} (h : Low C (g • a) B)
    {r} (hr : ∀ x ∈ C.supp a, r ≤ g x) :
    r * (C.integral a).re ≤ B := by
  have hle := C.orientation.integral_mono (ha.smul (r:ℂ)) h.test (fun x ↦ by
    rw [Stage.weight_apply,Pi.smul_apply,Complex.coe_smul,← sub_smul]
    by_cases hx : x ∈ C.supp a
    · exact (nn x).real_smul (sub_nonneg.mpr (hr x hx))
    · rw [C.eq_zero_of_notMem_supp hx,smul_zero]
      exact Axis.nonneg_zero _)
  rw [map_smul,smul_eq_mul] at hle
  rw [← Complex.re_ofReal_mul]
  exact hle.1.trans h.le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma mean_estimate (Ω : (Salon E).Form)
    (pos : ∀ z, (Salon E).orientation.Pos z (Ω z))
    (good : ∀ z, (Salon E).Good Ω z) :
    ∃ χ : Weight (Room E), χ.Cut ∧ tsupport χ ⊆ ball 0 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (f : E → ℂ) (B : ℝ),
        (∀ z, ‖z‖ < 1 → DifferentiableAt ℂ f z) →
        (∀ α : ℂ, ‖α‖ = 1 →
          Low (Salon E) ((fun z ↦ ‖f (α • z)‖^2) • ((χ*χ).val • Ω)) B) →
        ‖f 0‖^2 ≤ c * B := by
  obtain ⟨χ,cut,sub,one⟩ := Weight.cutoff (Room E)
    (isCompact_singleton (x := 0)) (U := ball 0 1) (by simp [ball_mem_nhds])
  let a := (χ*χ).val • Ω
  have ha : (Salon E).Test a :=
    Stage.test_weight (cut.mul cut).compact (χ*χ).smooth (fun _ _ ↦ good _)
  have nn z : (Salon E).orientation.Nonneg z (a z) :=
    (pos z).nonneg.real_smul (mul_self_nonneg _)
  have h : 0 < ((Salon E).integral a).re :=
    ((Salon E).orientation.integral_pos (x := 0) ha nn (by
      simpa [a,(one 0 rfl).self_of_nhds] using pos 0)).1
  have hs : (Salon E).supp a ⊆ ball 0 1 :=
    ((Salon E).supp_weight ..).trans (Set.inter_subset_left.trans
      ((tsupport_mul_subset_left ..).trans sub))
  refine ⟨χ,cut,sub,_,inv_pos.mpr h, fun f B hf rot ↦ ?_⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  obtain ⟨g,hg,b⟩ := mean_smear f hf ha.compact
    (fun z hz ↦ by simpa using hs hz)
    _ (low_convex a B) rot hr
  rw [← div_eq_inv_mul,le_div_iff₀ h]
  exact low_le ha nn hg (fun z hz ↦ (b z hz).le)

structure Volume (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] where
  dz : Blade E
  type : (Turn.std E).Both (half E) 0 dz
  ne : dz ≠ 0
  coeff : Blade E →ₗ[ℂ] ℂ
  top {a} (ha : (Turn.std E).Both (half E) 0 a) : a = coeff a • dz

lemma exists_volume : Nonempty (Volume E) := by
  obtain ⟨z,h⟩ := (Turn.std E).exists_coframe
  refine ⟨⟨_,Turn.both_wedge h.blue,h.wedge_ne_zero,
    Blade.eval (List.ofFn h.vec),?_⟩⟩
  intro a ha
  have e := h.hol_top ha.right
  rw [Blade.alt_apply] at e
  exact (ha.degree.congr (add_zero _)).eq.symm.trans e

namespace Volume
variable (v : Volume E)

@[expose] def ink := I ^ (half E ^ 2) • (v.dz * Blade.bar v.dz)

lemma pos : (Turn.std E).axis.Pos v.ink :=
  ((Turn.std E).axis_pos_sq v.type.right).mpr
    (mt (fun h ↦ (v.type.degree.congr (add_zero _)).eq.symm.trans h) v.ne)

lemma pull_dz (a : ℂ) :
    Blade.pull ((Turn.std E).act a) v.dz = a^(half E) • v.dz := by
  rw [Turn.pull_act _ a v.type,zpow_natCast,zpow_zero,mul_one]

lemma pull_ink (a : ℂ) :
    Blade.pull ((Turn.std E).act a) v.ink = (‖a‖^(half E))^2 • v.ink := by
  rw [ink,map_smul,map_mul,Blade.pull_bar,v.pull_dz,Blade.bar_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul (a ^ _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_pow,Complex.coe_smul,smul_comm]

lemma density (g : Herm (Turn.std E)) (b : ℂ) :
    g.pair (b • v.dz) (b • v.dz) = (‖b‖ ^ 2) • v.ink := by
  rw [Herm.pair_smul_left,Herm.pair_smul_right,g.pair_top v.type v.type,
    smul_smul b,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.coe_smul,ink]

lemma holo (z) : (Salon E).Holo (fun _ ↦ v.dz) z :=
  Scene.holo_salon_iff.mpr ⟨analyticAt_const, Eventually.of_forall fun _ ↦ v.type.right⟩

variable [T2Space X] [SecondCountableTopology X]
  {x : X → E} (hx : IsLocalHomeomorph x)

lemma holo_lift (z) : ((Salon E).lift hx).Holo (fun _ ↦ v.dz) z := by
  have h := (v.holo (x z)).pull ((Salon E).hol_lift hx z)
  erw [Stage.pull_lift] at h
  exact h

lemma hol_coeff {z : E} {ψ : E → X} (hc : ContinuousAt ψ z)
    (e : x ∘ ψ =ᶠ[𝓝 z] id)
    {u : X → Blade E} (hu : ((Salon E).lift hx).Holo u (ψ z)) :
    DifferentiableAt ℂ (fun y ↦ v.coeff (u (ψ y))) z := by
  have hp := hu.pull ((Scene.holAt_toLift_iff (Salon E) (Salon E) hx).mpr
    ⟨hc,Scene.holAt_salon_iff.mpr (analyticAt_id.congr e.symm)⟩)
  have h : (Salon E).Holo (fun y ↦ u (ψ y)) z := hp.congr (by
    filter_upwards [e.eventuallyEq_nhds] with y hy
    rw [Stage.pull_apply]
    change Blade.pull ((Room E).D (Room E) (x ∘ ψ) y) _ = _
    change x ∘ ψ =ᶠ[𝓝 y] (fun a ↦ a) at hy
    rw [Stage.D_congr _ hy, Stage.D_id]
    exact Blade.pull_id (u (ψ y)))
  exact v.coeff.toContinuousLinearMap.differentiableAt.comp z h.analyticAt.differentiableAt

private lemma D_affine (c : E) (b : ℂ) (z : E) :
    (Room E).D (Room E) (fun t ↦ c + b • t) z = (Turn.std E).act b := by
  have h := (((ContinuousLinearMap.id ℝ E).hasFDerivAt (x := z)).const_smul b).const_add c
  change HasFDerivAt (fun t ↦ c + b • t) _ z at h
  ext t
  rw [Stage.D_room,h.fderiv]
  exact (Turn.act_std b (t : E)).symm

private lemma rotate
    {p : Potential ((Salon E).lift hx)} {k u B}
    {f : X → ℂ}
    (h : p.Bound k u B) (hu : ∀ z, u.val z = f z • v.dz)
    {χ : Weight (Room E)}
    (cut : χ.Cut) (sub : tsupport χ ⊆ ball 0 1)
    {c : E} {b : ℂ} (hb : b ≠ 0) {y : E → X}
    (hc : ∀ z ∈ ball 0 1, ContinuousAt y z)
    (he : ∀ z ∈ ball 0 1, x (y z) = c + b • z)
    {U} (bd : ∀ z ∈ ball 0 1, p.φ.exp (y z) ≤ U) :
    Low (Salon E)
      ((fun z ↦ (‖b‖^(half E) * ‖f (y z)‖)^2) •
        ((χ*χ).val • (fun _ ↦ v.ink))) (B * U^k) := by
  let C := (Salon E).lift hx
  have e z (hz : z ∈ ball 0 1) : x ∘ y =ᶠ[𝓝 z] (fun z ↦ c + b • z) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ he _ hw
  have hol z (hz : z ∈ ball 0 1) : (Salon E).HolAt C y z :=
    (Scene.holAt_toLift_iff _ _ hx).mpr ⟨hc z hz, Scene.holAt_salon_iff.mpr
      ((analyticAt_const.add (analyticAt_id.const_smul (c := b))).congr (e z hz).symm)⟩
  have der z hz : (Salon E).D C y z = (Turn.std E).act b :=
    ((Room E).D_congr (e z hz)).trans (D_affine ..)
  have bij z (hz : z ∈ ball 0 1) : Bijective ((Salon E).D C y z) := by
    rw [der z hz]
    change Bijective (fun t : E ↦ ((Turn.std E).act b) t)
    simp_rw [Turn.act_std]
    exact ⟨smul_right_injective E hb,fun t ↦ ⟨_,smul_inv_smul₀ hb t⟩⟩
  let proj z := b⁻¹ • (x z - c)
  have hp : C.Smooth (Salon E) proj := by
    have hg : (Salon E).Hol (Salon E) (fun t ↦ b⁻¹ • (t-c)) :=
      fun _ ↦ Scene.holAt_salon_iff.mpr ((analyticAt_id.sub analyticAt_const).const_smul (c := b⁻¹))
    exact (((Salon E).hol_lift hx).trans hg).smooth
  have e' : Set.LeftInvOn proj y (ball 0 1) := fun z hz ↦ by
    dsimp only [proj]
    rw [he z hz,add_sub_cancel_left,inv_smul_smul₀ hb]
  have hU : 0 ≤ U := (Real.exp_pos _).le.trans (bd _ (mem_ball_self zero_lt_one))
  have hlow := h.local_estimate isOpen_ball hol bij hp e' cut sub hU bd
  refine (congrArg (Low (Salon E) · _) ?_).mp hlow
  funext z
  simp only [Pi.smul_apply']
  rw [smul_comm ((‖b‖ ^ half E * _)^2)]
  by_cases h0 : χ z = 0
  · simp [h0]
  congr 1
  have hz := sub (subset_closure h0)
  have hi : p.g.density u.val (y z) = ‖f (y z)‖ ^ 2 • v.ink := by
    unfold Kahler.density Kahler.pair
    rw [hu]
    exact v.density (p.g.herm _) _
  rw [Stage.pull_apply,der z hz,hi]
  change Blade.pull ((Turn.std E).act b) (‖f (y z)‖^2 • v.ink) =
    (‖b‖^half E * ‖f (y z)‖)^2 • v.ink
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul,v.pull_ink,smul_smul,mul_comm _ ((‖b‖ ^ _)^2),mul_pow]

@[expose] def Bound (p : Potential ((Salon E).lift hx)) (k : ℕ)
    (f : X → ℂ) (B : ℝ) : Prop :=
  ∃ u, p.Bound k u B ∧ ∀ z, u.val z = f z • v.dz

lemma estimate (p : Potential ((Salon E).lift hx)) :
    ∃ A : ℝ, 0 < A ∧ ∀ k f B, v.Bound hx p k f B →
      ∀ (c : E) (r : ℝ) (ψ : E → X), 0 < r → ContinuousOn ψ (ball c r) →
        (∀ z ∈ ball c r, x (ψ z) = z) →
        DifferentiableOn ℂ (f ∘ ψ) (ball c r) →
        ∀ U, (∀ z ∈ ball c r, p.φ.exp (ψ z) ≤ U) →
          (r ^ half E * ‖f (ψ c)‖)^2 ≤ A * B * U^k := by
  obtain ⟨χ,cut,sub,A,hA,est⟩ := mean_estimate (fun _ ↦ v.ink) (fun _ ↦ v.pos)
    (fun _ ↦ Stage.good_room_iff.mpr (Stage.smoothAt_const ..))
  refine ⟨A,hA,?_⟩
  rintro k f B ⟨u,h,hu⟩ c r ψ hr hc he diff U hU
  have m : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr]
  have small b (hb : ‖(b:ℂ)‖ = r) z (hz : ‖(z:E)‖ < 1) : c + b • z ∈ ball c r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hb]
    exact mul_lt_of_lt_one_right hr hz
  let g z := (r:ℂ)^half E * f (ψ (c + (r:ℂ) • z))
  rw [← show ‖g 0‖ = r ^ half E * ‖f (ψ c)‖ by simp [g,abs_of_pos hr],mul_assoc]
  refine est g _ ?_ ?_
  · intro z hz
    exact ((diff.differentiableAt (isOpen_ball.mem_nhds (small _ m z hz))).comp z
      (f := fun z ↦ c + (r:ℂ) • z) (by fun_prop)).const_mul _
  · intro α hα
    let b := (r:ℂ)*α
    have hb : ‖b‖ = r := by unfold b; rw [norm_mul,hα,m,mul_one]
    have e : (fun z ↦ ‖g (α • z)‖^2) =
        (fun z ↦ (‖b‖^half E * ‖f (ψ (c + b • z))‖)^2) := by
      funext z
      unfold g
      rw [hb,norm_mul,norm_pow,m,smul_smul]
    rw [e]
    have sb z (hz : z ∈ ball 0 1) := small b hb z (by simpa using hz)
    exact v.rotate hx h hu cut sub (norm_pos_iff.mp (hb.symm ▸ hr))
      (y := fun z ↦ ψ (c + b • z))
      (fun z hz ↦ (hc.continuousAt (isOpen_ball.mem_nhds (sb z hz))).comp
        (f := fun z ↦ c + b • z) (by fun_prop))
      (fun z hz ↦ he _ (sb z hz))
      (fun z hz ↦ hU _ (sb z hz))

end Volume
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
