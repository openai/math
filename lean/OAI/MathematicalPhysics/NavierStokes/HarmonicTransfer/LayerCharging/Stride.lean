module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Tempo
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
variable [Scale] [Params] [FarApart]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}

section
omit [Params] [FarApart]

theorem periodic_of_mem {f : TrigonometricField a} {p : X} (hp : ∀ x, x + p ∈ a.dom ↔ x ∈ a.dom)
    (h : ∀ x ∈ a.dom, f (x + p) = f x) : Function.Periodic f p := by
  intro x
  by_cases hx : x ∈ a.dom
  · exact h x hx
  rw [← f.clip_apply (x + p), ← f.clip_apply x]
  simp [Tile.clip, hp, hx]

theorem periodic_pd {f : TrigonometricField a} {p : X} (hp : ∀ x, x + p ∈ a.dom ↔ x ∈ a.dom)
    (hf : Function.Periodic f p) (v : X) : Function.Periodic (TrigonometricField.pd v f) p := by
  apply periodic_of_mem hp
  intro x hx
  rw [TrigonometricField.pd_apply _ _ ((hp _).mpr hx), TrigonometricField.pd_apply _ _ hx,
    dirDerivWithin, dirDerivWithin, fderivWithin_univ, ← fderiv_comp_add_right, funext hf]

theorem isClosed_periodic (p : X) : IsClosed {f : TrigonometricField a | Function.Periodic f p} := by
  unfold Function.Periodic
  rw [ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_eq (TrigonometricField.continuous_apply _)
    (TrigonometricField.continuous_apply _))

end

variable [Frame X] [Screen a]

theorem ez_mem_iff (x : X) : x + Frame.ez ∈ a.dom ↔ x ∈ a.dom := by
  constructor
  · intro hx
    simpa [Frame.setZ] using (Screen.setZ_mem hx (Frame.z x))
  · intro hx
    simpa [Frame.setZ] using (Screen.setZ_mem hx (Frame.z x + 1))

theorem fromSkin_mul (f g : Skin) :
    fromSkin (a := a) (f * g) = fromSkin f * fromSkin g := by
  rw [fromSkin, sealImpl_eq]
  exact TrigonometricField.pull_mul _ f g

theorem fromSkin_const (z : 𝓒) : fromSkin (a := a)
    (TrigonometricField.const z) = TrigonometricField.const z := by
  rw [fromSkin, sealImpl_eq]
  exact TrigonometricField.pull_const _ z

theorem fromSkin_one : fromSkin (a := a) 1 = 1 := by
  rw [fromSkin, sealImpl_eq]
  exact TrigonometricField.pull_one _

theorem fromSkin_star (f : Skin) : fromSkin (a := a) (star f) = star (fromSkin f) := by
  rw [fromSkin, sealImpl_eq]
  exact TrigonometricField.pull_star _ f

theorem pd_fromSkin (f : Skin) (v : X) :
    TrigonometricField.pd v (fromSkin (a := a) f) = fromSkin (TrigonometricField.pd (point v) f) := by
  rw [fromSkin, sealImpl_eq]
  apply TrigonometricField.pd_pull
  intro x _
  change dirDerivWithin univ v (Frame.t.prod Frame.z) x = _
  rw [dirDerivWithin_univ, ContinuousLinearMap.fderiv]
  rfl

theorem dt_fromSkin (f : Skin) : TrigonometricField.dt
    (fromSkin (a := a) f) = fromSkin (TrigonometricField.dt f) := by
  simpa [point] using! pd_fromSkin (a := a) f Frame.et

theorem dz_fromSkin (f : Skin) : TrigonometricField.dz
    (fromSkin (a := a) f) = fromSkin (TrigonometricField.dz f) := by
  simpa [point] using! pd_fromSkin (a := a) f Frame.ez

theorem dqP_castSkin (f : Skin) : dqP (castSkin f) = 0 := by
  rw [dqP, castSkin, pd_fromSkin, show point ((0, 1) : PlainPt) = 0 by rfl,
    TrigonometricField.pd_zero_dir, map_zero]

theorem norm_fromSkin (f : Skin) : ‖fromSkin (a := a) f‖ ≤ ‖f‖ := by
  rw [fromSkin, sealImpl_eq]
  exact TrigonometricField.norm_pull_le _ _

theorem norm_castSkin (f : Skin) : ‖castSkin f‖ = ‖f‖ := by
  refine le_antisymm (norm_fromSkin _) (TrigonometricField.norm_le (fun x hx => ?_))
  have h : ((x, yBand.lo), qBand.lo) ∈ plain.dom := ⟨⟨hx, yBand.lo_mem⟩, qBand.lo_mem⟩
  exact (le_of_eq (congrArg norm (fromSkin_apply f h)).symm).trans
    (TrigonometricField.norm_apply_le ..)

theorem castSkin_apply (f : Skin) {x} (hx : x ∈ plain.dom) :
    castSkin f x = f x.1.1 :=
  fromSkin_apply f hx

theorem build_data {f : X → 𝓡} (hf : RegularOn f a.dom)
    (hp : ∀ x ∈ a.dom, f (x + Frame.ez) = f x)
    {A : ℝ} {P : X → Set X} (hj : ∀ x ∈ a.dom, JetBound (P x) f x A)
    (hP : ∀ x ∈ a.dom, a.cap ⊆ P x) :
    let u := TrigonometricField.build a (fun x => f x)
    a.Fits (fun x => f x) ∧ star u = u ∧ Function.Periodic u Frame.ez ∧
      ∀ x ∈ a.dom, JetBound (P x) u x A := by
  have hu : a.Fits (fun x => f x) :=
    ⟨hf.ofReal, A, fun x hx => (hj x hx).ofReal.mono_set (hP x hx)⟩
  refine ⟨hu, TrigonometricField.ext (fun x hx => ?_), periodic_of_mem ez_mem_iff (fun x hx => ?_),
    fun x hx => ?_⟩
  · rw [TrigonometricField.star_apply, TrigonometricField.build_apply hu hx]; simp
  · rw [TrigonometricField.build_apply hu ((ez_mem_iff _).mpr hx),
      TrigonometricField.build_apply hu hx, hp x hx]
  · exact (hj x hx).ofReal.congr
      (Eventually.mono (a.isOpen.mem_nhds hx) (fun _ hv => TrigonometricField.build_apply hu hv))

variable [MovingLoop] {slow : Bool}

theorem Silk.fromSkin {f : Skin} (hf : Silk slow f) : Silk slow (fromSkin (a := a) f) := by
  constructor
  · refine periodic_of_mem ez_mem_iff (fun x hx => ?_)
    rw [fromSkin_apply _ ((ez_mem_iff _).mpr hx), fromSkin_apply _ hx]
    convert hf.period (point x) using 2
    simp [point, Frame.ez_base]
  · exact hf.time.carry _ dt_fromSkin
      (fun y hy => ⟨point y, Screen.point_mem hy, rfl, fun _ => fromSkin_apply _ hy⟩)
  · exact hf.space.carry _ dz_fromSkin
      (fun y hy => ⟨point y, Screen.point_mem hy, rfl, fun _ => fromSkin_apply _ hy⟩)

theorem Clean.fromSkin {f : Skin} (hf : Clean slow f) : Clean slow (fromSkin (a := a) f) :=
  ⟨hf.toSilk.fromSkin, by rw [← fromSkin_star, hf.real]⟩

theorem Clean.castSkin {r : ℝ} {f : Skin} (hf : Clean slow f) (hr : 1 ≤ r) :
    Clear slow r (castSkin f) :=
  ⟨hf.fromSkin, .of_pd_eq_zero (fun _ _ => zero_le_one.trans hr) (dqP_castSkin _)⟩

theorem horizCap_time {p} (_hp : p ∈ skin.dom) {v : 𝓡}
    (hv : ‖v‖ ≤ (tempo slow p.1)⁻¹) : v • Frame.et ∈ horizCap slow p := by
  rw [Frame.et_base]
  refine ⟨?_, ?_⟩
  · simpa using hv
  · simp

theorem horizCap_space {p} (hp : p ∈ skin.dom) {v : 𝓡}
    (hv : ‖v‖ ≤ ‖MovingLoop.g p‖⁻¹) : v • Frame.ez ∈ horizCap slow p := by
  rw [Frame.ez_base]
  refine ⟨?_, ?_⟩
  · simpa using inv_nonneg.mpr (tempo_pos (slow := slow) hp.1).le
  · simpa using hv

variable {r : ℝ}

omit [Params] [FarApart] in
theorem plainCap_horiz {x : PlainPt} (hr : 1 ≤ r) {d}
    (hd : d ∈ horizCap slow (point x)) :
    ((d, 0), 0) ∈ plainCap slow r x :=
  ⟨⟨hd, norm_zero.trans_le yBand.radius_pos.le⟩,
    norm_zero.trans_le (inv_nonneg.mpr (zero_le_one.trans hr))⟩

theorem plainCap_time {x} (hx : x ∈ plain.dom) (hr : 1 ≤ r)
    {v : 𝓡} (hv : ‖v‖ ≤ (tempo slow (Frame.t x))⁻¹) :
    v • Frame.et ∈ plainCap slow r x := by
  simpa [Frame.et_prod, Prod.smul_mk] using
    plainCap_horiz (x := x) hr (horizCap_time hx.1.1 hv)

theorem plainCap_space {x} (hx : x ∈ plain.dom) (hr : 1 ≤ r)
    {v : 𝓡} (hv : ‖v‖ ≤ ‖MovingLoop.g (point x)‖⁻¹) :
    v • Frame.ez ∈ plainCap slow r x := by
  simpa [Frame.ez_prod, Prod.smul_mk] using
    plainCap_horiz (x := x) (slow := slow) hr (horizCap_space hx.1.1 hv)

variable [MovingLoop.Wind] [MovingLoop.Room]

theorem clean_skin_of_jet {f : Skin} (hs : star f = f)
    (hp : Function.Periodic f (0, 1)) {A : ℝ}
    (hj : ∀ p ∈ skin.dom, JetBound (horizCap slow p) f p A) :
    Clean slow f := by
  refine ⟨⟨hp, ⟨A, fun p hx => ?_⟩, ⟨A, fun p hx => ?_⟩⟩, hs⟩
  · exact TrigonometricField.rateAt_of_jet hx (tempo_pos hx.1)
      (hj p hx) (fun _ hv => horizCap_time hx hv)
  · exact TrigonometricField.rateAt_of_jet hx (space_ok.pos p hx)
      (hj p hx) (fun _ hv => horizCap_space hx hv)

theorem build_skin {f : SkinPt → 𝓡} (hf : RegularOn f skin.dom)
    (hp : ∀ p ∈ skin.dom, f (p + (0, 1)) = f p) {A : ℝ}
    (hj : ∀ p ∈ skin.dom, JetBound (horizCap slow p) f p A) :
    skin.Fits (fun p => f p) ∧ Clean slow (TrigonometricField.build skin (fun p => f p)) := by
  obtain ⟨h, hr, hp, hj⟩ := build_data hf hp hj (fun _ hx => skin_cap_sub hx)
  exact ⟨h, clean_skin_of_jet hr hp hj⟩

theorem plainCap_q {x} (hx : x ∈ plain.dom) {v : 𝓡}
    (hv : ‖v‖ ≤ r⁻¹) : v • ((0, 1) : PlainPt) ∈ plainCap slow r x := by
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ⟨⟨skin_cap_sub hx.1.1 skin.zero_mem_cap, yBand.tile.zero_mem_cap⟩, hv⟩

theorem clear_of_jet {f : Plain} (hr : 1 ≤ r) (hs : star f = f)
    (hp : Function.Periodic f Frame.ez) {A : ℝ}
    (hj : ∀ x ∈ plain.dom, JetBound (plainCap slow r x) f x A) :
    Clear slow r f := by
  refine ⟨⟨⟨hp, ⟨A, fun x hx => ?_⟩, ⟨A, fun x hx => ?_⟩⟩, hs⟩, ⟨A, fun x hx => ?_⟩⟩
  · exact TrigonometricField.rateAt_of_jet hx (tempo_ok.pos x hx)
      (hj x hx) (fun _ hv => plainCap_time hx hr hv)
  · exact TrigonometricField.rateAt_of_jet hx (space_ok.pos x hx)
      (hj x hx) (fun _ hv => plainCap_space hx hr hv)
  · exact TrigonometricField.rateAt_of_jet hx (zero_lt_one.trans_le hr)
      (hj x hx) (fun _ hv => plainCap_q hx hv)

theorem build_plain' {f : PlainPt → 𝓡} (hf : RegularOn f plain.dom)
    (hp : ∀ x ∈ plain.dom, f (x + Frame.ez) = f x) {A : ℝ}
    (hj : ∀ x ∈ plain.dom, JetBound (plainCap slow r x) f x A)
    (hr : 1 ≤ r) (hr' : r ≤ qBand.radius⁻¹) :
    plain.Fits (fun p => f p) ∧ Clear slow r (TrigonometricField.build plain (fun p => f p)) := by
  obtain ⟨h, hs, hp, hj⟩ := build_data hf hp hj (fun _ hx => plain_cap_sub' hx hr hr')
  exact ⟨h, clear_of_jet hr hs hp hj⟩

theorem build_plain {f : PlainPt → 𝓡} (hf : RegularOn f plain.dom)
    (hp : ∀ x ∈ plain.dom, f (x + Frame.ez) = f x) {A : ℝ}
    (hj : ∀ x ∈ plain.dom, JetBound (plainCap slow r x) f x A)
    (hr : 1 ≤ r) (hr' : r ≤ ‖Bc‖) :
    plain.Fits (fun p => f p) ∧ Clear slow r (TrigonometricField.build plain (fun p => f p)) :=
  build_plain' hf hp hj hr (hr'.trans Bc_le_inv_q)

/-! ## Arclength derivative and other geometric fields -/

private def signal (f : SkinPt → 𝓡) : TrigonometricField a :=
  TrigonometricField.build a (fun x => f (point x))

variable (a) in
private def Rule (f : SkinPt → 𝓡) : Prop :=
  ∀ slow, Clean slow (signal f : TrigonometricField a) ∧ fromSkin (signal f) = signal (a := a) f ∧
    ∀ {x}, x ∈ a.dom → signal (a := a) f x = f (point x)

private theorem signal_rule {f : SkinPt → 𝓡} {A : ℝ}
    (hf : Regular f) (hp : Function.Periodic f (0, 1))
    (hj : ∀ p, JetBound (MovingLoop.cap p) f p A) : Rule a f := by
  intro slow
  obtain ⟨fit, good⟩ := build_skin (hf.mono (subset_univ _))
    (fun _ _ => hp _) (fun p h => (hj p).mono_set (horizCap_sub (slow := slow) h))
  have fit' := fit.comp (point_maps (a := a))
  have he : fromSkin (signal f) = signal (a := a) f := by
    apply TrigonometricField.ext
    intro x hx
    rw [fromSkin_apply _ hx]
    exact (TrigonometricField.build_apply fit (Screen.point_mem hx)).trans
      (TrigonometricField.build_apply fit' hx).symm
  refine ⟨?_, he, fun hx => TrigonometricField.build_apply fit' hx⟩
  rw [← he]
  exact good.fromSkin

section
open MovingLoop
variable (a)

private theorem metric_rule : Rule a g :=
  signal_rule regular_g period_g (fun p => (jet_g p).mono (Room.g_upper p))

private theorem radius_rule : Rule a MovingLoop.r :=
  signal_rule regular_r period_r (fun p => (Room.jet_r p).mono (Room.r_upper p))

private theorem invG_rule : Rule a (fun p => (g p)⁻¹) :=
  signal_rule regular_inv_g (fun p => congrArg Inv.inv (period_g p))
    (fun p => (jet_inv_g p).mono (inv_le_one_of_one_le₀ (one_le_g p)))

private theorem invR_rule : Rule a (fun p => (MovingLoop.r p)⁻¹) :=
  signal_rule (regular_r.inv (fun p _ => (Room.r_pos p).ne'))
    (fun p => congrArg Inv.inv (period_r p))
    (fun p => (Room.jet_r p).inv_bounded (norm_pos_iff.mpr Slot.rStar_pos.ne') (Room.r_lower p))

private theorem strain_rule : Rule a m :=
  signal_rule regular_m period_m jet_m

end

theorem metric_apply {x} (hx : x ∈ a.dom) :
    metric (a := a) x = MovingLoop.g (point x) :=
  (metric_rule a false).2.2 hx

theorem fromSkin_metric : fromSkin (a := a) metric = metric :=
  (metric_rule a false).2.1

theorem invG_apply {x} (hx : x ∈ a.dom) :
    invG (a := a) x = cOfReal (MovingLoop.g (point x))⁻¹ :=
  (invG_rule a false).2.2 hx

theorem fromSkin_invG : fromSkin (a := a) invG = invG :=
  (invG_rule a false).2.1

theorem radius_apply {x} (hx : x ∈ a.dom) :
    radius (a := a) x = MovingLoop.r (point x) :=
  (radius_rule a false).2.2 hx

theorem fromSkin_radius : fromSkin (a := a) radius = radius :=
  (radius_rule a false).2.1

theorem invR_apply {x} (hx : x ∈ a.dom) :
    invR (a := a) x = cOfReal (MovingLoop.r (point x))⁻¹ :=
  (invR_rule a false).2.2 hx

theorem fromSkin_invR : fromSkin (a := a) invR = invR :=
  (invR_rule a false).2.1

theorem strain_apply {x} (hx : x ∈ a.dom) :
    strain (a := a) x = MovingLoop.m (point x) :=
  (strain_rule a false).2.2 hx

theorem fromSkin_strain : fromSkin (a := a) strain = strain :=
  (strain_rule a false).2.1

theorem metric_invG : (metric : TrigonometricField a) * invG = 1 := by
  apply TrigonometricField.ext
  intro x hx
  rw [TrigonometricField.mul_apply, metric_apply hx, invG_apply hx, ← map_mul,
    mul_inv_cancel₀ (MovingLoop.g_pos _).ne', map_one, TrigonometricField.one_apply]

theorem dt_metric : TrigonometricField.dt (metric : TrigonometricField a) = strain * metric := by
  rw [← fromSkin_metric (a := a), ← fromSkin_strain (a := a), dt_fromSkin, ← fromSkin_mul]
  apply congrArg (fromSkin (a := a))
  apply TrigonometricField.ext
  intro x hx
  have h : (metric : Skin) =ᶠ[𝓝 x] (fun x => (MovingLoop.g x : 𝓒)) :=
    Eventually.mono (skin.isOpen.mem_nhds hx) (fun _ hu => metric_apply hu)
  rw [TrigonometricField.dt, TrigonometricField.pd_germ hx h,
    TrigonometricField.mul_apply, metric_apply hx, strain_apply hx,
    (MovingLoop.regular_g.regAt univ_mem).cdr.dirDerivWithin_ofReal]
  change cOfReal _ = cOfReal (MovingLoop.m x) * cOfReal (MovingLoop.g x)
  rw [← map_mul, MovingLoop.m, div_mul_cancel₀ _ (MovingLoop.g_pos _).ne']
  rfl

omit [Params] [FarApart] [Screen a] [MovingLoop.Wind] [MovingLoop.Room] in
theorem stride_mul (f g : TrigonometricField a) : stride (f * g) = stride f * g + f * stride g := by
  rw [stride_apply, stride_apply, stride_apply,
    TrigonometricField.dz, TrigonometricField.pd_mul, mul_add,
    ← mul_assoc, mul_left_comm invG f]

theorem stride_fromSkin (f : Skin) : stride (fromSkin (a := a) f) = fromSkin (stride f) := by
  rw [stride_apply, stride_apply, fromSkin_mul, dz_fromSkin, fromSkin_invG]

theorem stride_val (f : TrigonometricField a) {x} (hx : x ∈ a.dom) :
    stride f x = (MovingLoop.g (point x))⁻¹ • TrigonometricField.dz f x := by
  rw [stride_apply, TrigonometricField.mul_apply, invG_apply hx, cOfReal_apply, Algebra.smul_def]

theorem dz_stride (f : TrigonometricField a) {x} (hx : x ∈ a.dom) :
    TrigonometricField.dz f x = MovingLoop.g (point x) • stride f x := by
  rw [stride_val _ hx, smul_inv_smul₀ (MovingLoop.g_pos _).ne']

theorem dqP_invG : dqP invG = 0 := by
  rw [← fromSkin_invG]
  exact dqP_castSkin _

theorem dqP_stride (f : Plain) : dqP (stride f) = stride (dqP f) := by
  rw [stride_apply, stride_apply, dqP, TrigonometricField.pd_mul, ← dqP, dqP_invG, zero_mul, zero_add]
  exact congrArg _ (TrigonometricField.pd_comm ..)

theorem Clean.metric : Clean slow (metric : TrigonometricField a) := (metric_rule a slow).1

theorem Clean.radius : Clean slow (radius : TrigonometricField a) := (radius_rule a slow).1

theorem Clean.invG : Clean slow (invG : TrigonometricField a) := (invG_rule a slow).1

theorem Clean.invR : Clean slow (invR : TrigonometricField a) := (invR_rule a slow).1

theorem Clean.strain : Clean slow (strain : TrigonometricField a) := (strain_rule a slow).1

end

/-!
## Differentiating, integrating in time, taking limits
-/

section
-- Work throughout with the full geometric hypotheses.

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}
variable [Screen a] {slow : Bool} {r : ℝ}
variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

section
variable {f g : TrigonometricField a}

theorem Silk.const (c : 𝓒) : Silk slow (TrigonometricField.const c : TrigonometricField a) :=
  ⟨fun _ => rfl, .const (fun x hx => (tempo_ok.pos x hx).le) c,
    .const (fun x hx => (space_ok.pos x hx).le) c⟩

theorem Silk.zero : Silk slow (0 : TrigonometricField a) := Silk.const 0

theorem Silk.one : Silk slow (1 : TrigonometricField a) := Silk.const 1

section

omit [Params] [FarApart] [Screen a] [MovingLoop.Wind] [MovingLoop.Room]

theorem Silk.neg (hf : Silk slow f) : Silk slow (-f) :=
  ⟨fun x => congrArg Neg.neg (hf.period x), hf.time.neg, hf.space.neg⟩

theorem Silk.add (hf : Silk slow f) (hg : Silk slow g) : Silk slow (f + g) :=
  ⟨hf.period.add hg.period, hf.time.add hg.time, hf.space.add hg.space⟩

theorem Silk.sub (hf : Silk slow f) (hg : Silk slow g) : Silk slow (f - g) :=
  ⟨hf.period.sub hg.period, hf.time.sub hg.time, hf.space.sub hg.space⟩

theorem Silk.mul (hf : Silk slow f) (hg : Silk slow g) : Silk slow (f * g) :=
  ⟨hf.period.mul hg.period, hf.time.mul hg.time, hf.space.mul hg.space⟩

end

theorem Silk.pow (hf : Silk slow f) (n : ℕ) : Silk slow (f ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Silk.one (slow := slow) (a := a))
  | succ n ih => rw [pow_succ]; exact ih.mul hf

omit [Params] [FarApart] [Screen a] [MovingLoop.Wind] [MovingLoop.Room] in
theorem Silk.smul (hf : Silk slow f) (c : 𝓒) : Silk slow (c • f) :=
  ⟨fun x =>
    by simp only [TrigonometricField.smul_apply, hf.period x], hf.time.smul _, hf.space.smul _⟩

theorem Silk.pd (hf : Silk slow f) (v : X) : Silk slow (TrigonometricField.pd v f) :=
  ⟨periodic_pd ez_mem_iff hf.period _, hf.time.pd tempo_ok _, hf.space.pd space_ok _⟩

theorem Silk.dt (hf : Silk slow f) : Silk slow (TrigonometricField.dt f) := hf.pd _

theorem Silk.dz (hf : Silk slow f) : Silk slow (TrigonometricField.dz f) := hf.pd _

theorem Silk.stride (hf : Silk slow f) : Silk slow (stride f) :=
  Clean.invG.toSilk.mul hf.dz

/-- Integrate in time starting at the join. For the spatial rate
we pay with the worst metric on that segment; "expansion" precisely
says we may pay this with the metric at the final point. -/
theorem Silk.since (hf : Silk slow f) : Silk slow (since f) := by
  constructor
  · refine periodic_of_mem ez_mem_iff (fun x hx => ?_)
    rw [since_apply f ((ez_mem_iff _).mpr hx), since_apply f hx, map_add, Frame.t_ez, add_zero]
    refine intervalIntegral_congr (fun t _ => ?_)
    show f _ = f _
    rw [Frame.setT, map_add Frame.t, Frame.t_ez, add_zero, add_right_comm, hf.period]
    rfl
  · refine ⟨‖f‖, fun x hx n => ?_⟩
    cases n with
    | zero =>
      rw [TrigonometricField.pdn_zero, pow_zero, mul_one]
      exact (TrigonometricField.norm_apply_le ..).trans (norm_since f)
    | succ n =>
      rw [TrigonometricField.pdn_succ, ← TrigonometricField.dt, dt_since]
      exact (hf.time.rateAt tempo_ok hx n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (tempo_one_le (Screen.point_mem hx).1) (Nat.le_succ _))
        (norm_nonneg _))
  · refine ⟨‖f‖, fun x hx n => ?_⟩
    rw [TrigonometricField.pdn_map dz_since, since_apply _ hx]
    refine (norm_intervalIntegral_le ((ni_setT _ hx).mono (hours_interval hx)) (fun t ht => ?_)).trans
      (mul_le_of_le_one_left (by positivity) (hours_dist (Screen.point_mem hx).1 join_mem))
    have ho : MovingLoop.Outward t (Frame.t x) :=
      (mem_uIcc.mp ht).symm
    have hg : ‖MovingLoop.g (point (Frame.setT x t))‖ ≤ ‖MovingLoop.g (point x)‖ := by
      simpa [point] using MovingLoop.Room.expand ho (Frame.z x)
    have hm := Screen.setT_mem hx (hours_interval hx ht)
    exact (hf.space.rateAt space_ok hm n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hg n) (norm_nonneg _))

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Silk.relax (hf : Silk slow f) : Silk false f :=
  ⟨hf.period, hf.time.mono (fun x hx => (tempo_ok.pos x hx).le)
    (fun _ hx => tempo_relax (Screen.point_mem hx).1), hf.space⟩

theorem isClosed_silk : IsClosed {f : TrigonometricField a | Silk slow f} := by
  have h := (isClosed_periodic (a := a) Frame.ez).inter
    ((TrigonometricField.isClosed_rate (tempo_ok (a := a) (slow := slow))).inter
      (TrigonometricField.isClosed_rate (space_ok (a := a))))
  convert h using 1
  symm
  ext
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.period, h.time, h.space⟩⟩

end

section
variable {f g : TrigonometricField a}

theorem Clean.zero : Clean slow (0 : TrigonometricField a) :=
  ⟨.zero, star_zero _⟩

theorem Clean.one : Clean slow (1 : TrigonometricField a) :=
  ⟨.one, star_one _⟩

section

omit [Params] [FarApart] [Screen a] [MovingLoop.Wind] [MovingLoop.Room]

theorem Clean.neg (hf : Clean slow f) : Clean slow (-f) :=
  ⟨hf.toSilk.neg, by rw [star_neg, hf.real]⟩

theorem Clean.add (hf : Clean slow f) (hg : Clean slow g) : Clean slow (f + g) :=
  ⟨hf.toSilk.add hg.toSilk, by rw [star_add, hf.real, hg.real]⟩

theorem Clean.sub (hf : Clean slow f) (hg : Clean slow g) : Clean slow (f - g) :=
  ⟨hf.toSilk.sub hg.toSilk, by rw [star_sub, hf.real, hg.real]⟩

theorem Clean.mul (hf : Clean slow f) (hg : Clean slow g) : Clean slow (f * g) :=
  ⟨hf.toSilk.mul hg.toSilk, by rw [star_mul', hf.real, hg.real]⟩

end

theorem Clean.pow (hf : Clean slow f) (n : ℕ) : Clean slow (f ^ n) :=
  ⟨hf.toSilk.pow n, by rw [star_pow, hf.real]⟩

omit [Params] [FarApart] [Screen a] [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clean.smul (hf : Clean slow f) (c : 𝓡) : Clean slow (c • f) :=
  ⟨by simpa using hf.toSilk.smul c, by simp [hf.real]⟩

theorem Clean.const (c : 𝓡) : Clean slow (TrigonometricField.const c : TrigonometricField a) :=
  ⟨.const _, TrigonometricField.ext (fun _ _ => by simp)⟩

theorem Clean.pd (hf : Clean slow f) (v : X) : Clean slow (TrigonometricField.pd v f) :=
  ⟨hf.toSilk.pd _, by rw [← TrigonometricField.pd_star, hf.real]⟩

theorem Clean.dt (hf : Clean slow f) : Clean slow (TrigonometricField.dt f) := hf.pd _

theorem Clean.dz (hf : Clean slow f) : Clean slow (TrigonometricField.dz f) := hf.pd _

theorem Clean.stride (hf : Clean slow f) : Clean slow (stride f) :=
  Clean.invG.mul hf.dz

theorem Clean.since (hf : Clean slow f) : Clean slow (since f) :=
  ⟨hf.toSilk.since, by rw [← since_star, hf.real]⟩

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clean.relax (hf : Clean slow f) : Clean false f :=
  ⟨hf.toSilk.relax, hf.real⟩

theorem isClosed_clean : IsClosed {f : TrigonometricField a | Clean slow f} := by
  convert (isClosed_silk (a := a) (slow := slow)).inter
    (isClosed_eq continuous_star continuous_id) using 1
  ext
  exact ⟨fun h => ⟨h.toSilk, h.real⟩, fun h => ⟨h.1, h.2⟩⟩

end

section
variable {f g : Plain}

theorem Clear.zero : Clear slow r (0 : Plain) := ⟨.zero, .zero⟩

theorem Clear.one (hr : 1 ≤ r) : Clear slow r (1 : Plain) :=
  ⟨.one, .one (fun _ _ => zero_le_one.trans hr)⟩

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem Clear.neg (hf : Clear slow r f) : Clear slow r (-f) :=
  ⟨hf.toClean.neg, hf.q.neg⟩

theorem Clear.add (hf : Clear slow r f) (hg : Clear slow r g) : Clear slow r (f + g) :=
  ⟨hf.toClean.add hg.toClean, hf.q.add hg.q⟩

theorem Clear.sub (hf : Clear slow r f) (hg : Clear slow r g) : Clear slow r (f - g) :=
  ⟨hf.toClean.sub hg.toClean, hf.q.sub hg.q⟩

theorem Clear.mul (hf : Clear slow r f) (hg : Clear slow r g) : Clear slow r (f * g) :=
  ⟨hf.toClean.mul hg.toClean, hf.q.mul hg.q⟩

end

theorem Clear.pow (hf : Clear slow r f) (hr : 1 ≤ r) (n : ℕ) : Clear slow r (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one hr
  | succ n ih => rw [pow_succ]; exact ih.mul hf

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clear.smul (hf : Clear slow r f) (c : 𝓡) : Clear slow r (c • f) :=
  ⟨hf.toClean.smul _, by simpa using hf.q.smul c⟩

theorem Clear.const (hr : 1 ≤ r) (c : 𝓡) : Clear slow r (TrigonometricField.const c : Plain) :=
  ⟨.const c, .const (fun _ _ => zero_le_one.trans hr) _⟩

theorem Clear.pd (hf : Clear slow r f) (hr : 1 ≤ r) (v : PlainPt) :
    Clear slow r (TrigonometricField.pd v f) :=
  ⟨hf.toClean.pd _, hf.q.pd (q_ok hr) _⟩

theorem Clear.dt (hf : Clear slow r f) (hr : 1 ≤ r) :
    Clear slow r (TrigonometricField.dt f) := hf.pd hr _

theorem Clear.dz (hf : Clear slow r f) (hr : 1 ≤ r) :
    Clear slow r (TrigonometricField.dz f) := hf.pd hr _

theorem Clear.dqP (hf : Clear slow r f) (hr : 1 ≤ r) : Clear slow r (dqP f) := hf.pd hr _

theorem Clear.since (hf : Clear slow r f) : Clear slow r (since f) :=
  ⟨hf.toClean.since, hf.q.map_const _ _ dqP_since⟩

theorem Clear.metric (hr : 1 ≤ r) : Clear slow r (metric : Plain) := by
  rw [← fromSkin_metric]
  exact Clean.metric.castSkin hr

theorem Clear.radius (hr : 1 ≤ r) : Clear slow r (radius : Plain) := by
  rw [← fromSkin_radius]
  exact Clean.radius.castSkin hr

theorem Clear.invG (hr : 1 ≤ r) : Clear slow r (invG : Plain) := by
  rw [← fromSkin_invG]
  exact Clean.invG.castSkin hr

theorem Clear.invR (hr : 1 ≤ r) : Clear slow r (invR : Plain) := by
  rw [← fromSkin_invR]
  exact Clean.invR.castSkin hr

theorem Clear.strain (hr : 1 ≤ r) : Clear slow r (strain : Plain) := by
  rw [← fromSkin_strain]
  exact Clean.strain.castSkin hr

theorem Clear.stride (hf : Clear slow r f) (hr : 1 ≤ r) : Clear slow r (stride f) :=
  (Clear.invG hr).mul (hf.dz hr)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clear.relax (hf : Clear slow r f) : Clear false r f :=
  ⟨hf.toClean.relax, hf.q⟩

theorem isClosed_clear (hr : 1 ≤ r) : IsClosed {f : Plain | Clear slow r f} := by
  convert (isClosed_clean (a := plain) (slow := slow)).inter
    (TrigonometricField.isClosed_rate (q_ok hr)) using 1
  ext
  exact ⟨fun h => ⟨h.toClean, h.q⟩, fun h => ⟨h.1, h.2⟩⟩

end

/-! ## Costs at a point by looking in one direction -/

omit [Frame X] [Screen a] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Params] [FarApart] in
theorem pd_promote {v} {ρ : X → ℝ} {A : ℝ} {x} (ok : a.RateOK v ρ)
    {f : TrigonometricField a} (hf : TrigonometricField.Rate v ρ f) (hx : x ∈ a.dom)
    (h : ∀ t : 𝓡, ‖t‖ < (ρ x)⁻¹ → x + t • v ∈ a.dom → ‖f (x + t • v)‖ ≤ A) :
    ‖TrigonometricField.pd v f x‖ ≤ A * ρ x :=
  (hf.promote ok hx h).pd.val

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clear.mono {f} (hf : Clear slow r f) (hr : 1 ≤ r) {s : ℝ} (h : r ≤ s) :
    Clear slow s f :=
  ⟨hf.toClean, hf.q.mono (fun _ _ => zero_le_one.trans hr) (fun _ _ => h)⟩

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Silk.dt_bound {f : TrigonometricField a} (hf : Silk slow f)
    {x} (hx : x ∈ a.dom) {A : ℝ}
    (h : ∀ t ∈ hours.dom, ‖t - Frame.t x‖ < (tempo slow (Frame.t x))⁻¹ →
      ‖f (Frame.setT x t)‖ ≤ A) :
    ‖TrigonometricField.dt f x‖ ≤ A * tempo slow (Frame.t x) := by
  apply pd_promote tempo_ok hf.time hx
  intro t ht hm
  have h' := h _ (Screen.point_mem hm).1
  simpa [point, Frame.setT] using h' (by simpa [point] using ht)

theorem Silk.stride_bound {f : TrigonometricField a} (hf : Silk slow f)
    {x} (hx : x ∈ a.dom) {A : ℝ}
    (h : ∀ z, ‖z - Frame.z x‖ < ‖MovingLoop.g (point x)‖⁻¹ →
      ‖f (Frame.setZ x z)‖ ≤ A) :
    ‖LayerCharging.stride f x‖ ≤ A := by
  rw [stride_val _ hx, norm_smul, norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (MovingLoop.g_pos _).ne'), mul_comm]
  apply pd_promote space_ok hf.space hx
  intro t ht _
  simpa [Frame.setZ] using h (Frame.z x + t) (by simpa using ht)

theorem Silk.norm_stride {f : TrigonometricField a}
    (hf : Silk slow f) : ‖LayerCharging.stride f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le
    (fun _ hx => hf.stride_bound hx (fun _ _ => TrigonometricField.norm_apply_le ..))

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clear.q_bound {f} (hf : Clear slow r f) (hr : 1 ≤ r)
    {x} (hx : x ∈ plain.dom) {A : ℝ}
    (h : ∀ q ∈ qBand.dom, ‖q - x.2‖ < r⁻¹ → ‖f (x.1, q)‖ ≤ A) :
    TrigonometricField.RateAt (0, 1) r f x A := by
  apply hf.q.promote (q_ok hr) hx
  intro t ht hm
  rw [show x + t • (0, 1) = (x.1, x.2 + t) by apply Prod.ext <;> simp] at hm ⊢
  exact h _ hm.2 (by simpa using ht)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clear.dqP_bound {f} (hf : Clear slow r f) (hr : 1 ≤ r)
    {x} (hx : x ∈ plain.dom) {A : ℝ}
    (h : ∀ q ∈ qBand.dom, ‖q - x.2‖ < r⁻¹ → ‖f (x.1, q)‖ ≤ A) :
    ‖LayerCharging.dqP f x‖ ≤ A * r :=
  (hf.q_bound hr hx h).pd.val

end

/-!
## Mixed jet bounds at symbol rates

Once value bounds are known near a point, apply one-dimensional interpolation
in each direction separately to transfer them to all derivatives. No full-sized
domain cube is needed, and the amplitude bound need not be built into the classes.

Use Pack's `TrigonometricField.SafeDir` mechanism. Safety on all directions in
horizontal box; extend to larger box by combining safety on slices
(required even on directional derivatives: this works as each rate
is preserved) with vertical interpolation. We get the plain-tile
result here; for angular symbols, extend once more on the envelope.
-/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {b : Tile Y}
variable {A r : ℝ}

section
omit [Params] [FarApart]

/-- These directions are all safe on this region: a value bound suffices
for a mixed jet bound (even after arbitrary differentiation). -/
def SafeBox (f : TrigonometricField a) (S P : Set X) : Prop :=
  ∀ v ∈ P, TrigonometricField.SafeDir (a.dom ∩ S) f v

variable {S P : Set X}

theorem SafeBox.jet {f : TrigonometricField a} (hf : SafeBox f S P)
    (h : ∀ x ∈ a.dom, x ∈ S → ‖f x‖ ≤ A)
    {x} (hx : x ∈ a.dom) (hs : x ∈ S) :
    JetBound P f x A :=
  TrigonometricField.SafeDir.jet hf (fun _ hi => h _ hi.1 hi.2) hx ⟨hx, hs⟩

private theorem safe_prod {f : TrigonometricField (a.prod b)} {T Q : Set Y}
    (hl : ∀ vs y, y ∈ b.dom → SafeBox (TrigonometricField.slice y (TrigonometricField.pds vs f)) S P)
    (hr : ∀ v ∈ Q, TrigonometricField.SafeDir ((a.prod b).dom ∩ (S ×ˢ T)) f (0, v)) :
    SafeBox f (S ×ˢ T) (P ×ˢ Q) := by
  rintro ⟨u, v⟩ huv
  rw [show (u, v) = (u, 0) + (0, v) by simp]
  refine .add ?_ (hr v huv.2)
  intro vs A h x hx
  have hy := hx.1.2
  rw [← TrigonometricField.slice_apply _ hy hx.1.1, ← TrigonometricField.pd_slice]
  apply hl vs _ hy u huv.1 [] A _ _ ⟨hx.1.1, hx.2.1⟩
  intro z hz
  change ‖TrigonometricField.slice _ _ z‖ ≤ A
  rw [TrigonometricField.slice_apply _ hy hz.1]
  exact h _ ⟨⟨hz.1, hy⟩, hz.2, hx.2.2⟩

theorem safe_rate {c : Tile 𝓡} {f : TrigonometricField (a.prod c)} {y : 𝓡} {ρ : X × 𝓡 → ℝ}
    (ok : (a.prod c).RateOK (0, 1) ρ) (hf : TrigonometricField.Rate (0, 1) ρ f)
    (he : ∀ z, z.1 ∈ S → ‖z.2 - y‖ < r⁻¹ → ρ z = r)
    (hl : ∀ vs y, y ∈ c.dom → SafeBox
      (TrigonometricField.slice y (TrigonometricField.pds vs f)) S P) :
    SafeBox f (S ×ˢ {z | ‖z - y‖ < r⁻¹}) (P ×ˢ {v | ‖v‖ ≤ r⁻¹}) := by
  apply safe_prod hl
  intro v hv
  rw [show ((0, v) : X × 𝓡) = v • (0, 1) by simp]
  apply TrigonometricField.SafeDir.rate ok hf inter_subset_left
    (fun x h => (he x h.2.1 h.2.2).symm ▸ hv)
  intro x hx t ht h
  rw [he x hx.2.1 hx.2.2] at ht
  refine ⟨h, by simpa using hx.2.1, ?_⟩
  simpa [add_sub_right_comm x.2] using um_add_lt hx.2.2 ht

end

variable [MovingLoop] {slow : Bool}

theorem Silk.slice [Frame X] [Screen a] {f : TrigonometricField (a.prod b)} (hf : Silk slow f)
    {y} (hy : y ∈ b.dom) : Silk slow (TrigonometricField.slice y f) where
  period := periodic_of_mem ez_mem_iff (fun x hx => by
    rw [TrigonometricField.slice_apply _ hy ((ez_mem_iff _).mpr hx),
      TrigonometricField.slice_apply _ hy hx]
    simpa [Frame.ez_prod] using hf.period (x, y))
  time := hf.time.slice hy
  space := hf.space.slice hy

variable [MovingLoop.Wind] [MovingLoop.Room]

theorem Silk.pds [Frame X] [Screen a] {f : TrigonometricField a} (hf : Silk slow f) (vs) :
    Silk slow (TrigonometricField.pds vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact ih.pd v

private theorem safe_skin {f : Skin} (hf : Silk slow f) {p} (hp : p ∈ skin.dom) :
    SafeBox f {q | horizNear slow p q} (horizCap slow p) := by
  have ok : skin.SquareOK (fun p => tempo slow p.1) (fun p => ‖MovingLoop.g p‖) :=
    ⟨tempo_ok, space_ok, fun _ hx _ _ ht hz =>
      ⟨tempo_eq ht, horizNear.norm_g (slow := slow) ⟨ht, hz⟩ hx⟩⟩
  intro v hv
  refine TrigonometricField.SafeDir.square ok hp hf.time hf.space ?_
  rw [Tile.square_base]
  exact hv

theorem Silk.jet_skin {f : Skin} (hf : Silk slow f)
    {p} (hp : p ∈ skin.dom) {A : ℝ}
    (h : ∀ p' ∈ skin.dom, horizNear slow p p' → ‖f p'‖ ≤ A) :
    JetBound (horizCap slow p) f p A :=
  (safe_skin hf hp).jet h hp (horizNear_self hp)

theorem Silk.norm_jet_skin {f : Skin} (hf : Silk slow f) {p} (hp : p ∈ skin.dom) :
    JetBound (horizCap slow p) f p ‖f‖ :=
  hf.jet_skin hp (fun _ _ _ => TrigonometricField.norm_apply_le ..)

theorem Silk.safe_plain {f : Plain} (hf : Silk slow f) (hr : 1 ≤ r)
    (hq : TrigonometricField.Rate (0, 1) (fun _ => r) f) {x} (hx : x ∈ plain.dom) :
    SafeBox f {y | plainNear slow r x y} (plainCap slow r x) := by
  change SafeBox f (({p | horizNear slow x.1.1 p} ×ˢ {y | ‖y - x.1.2‖ < yBand.radius}) ×ˢ
    {q | ‖q - x.2‖ < r⁻¹}) _
  refine safe_rate (q_ok hr) hq (fun _ _ _ => rfl) (fun vs q h => ?_)
  -- Now the virtual cell axis (just the ambient tile cap).
  apply safe_prod
  · intro ws y hy
    exact safe_skin ((((hf.pds vs).slice h).pds ws).slice hy) hx.1.1
  · intro v hv
    refine TrigonometricField.SafeDir.cap inter_subset_left ⟨skin.zero_mem_cap, hv⟩ ?_
    intro z hz t ht h
    have htv : ‖t * v‖ < yBand.radius := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left yBand.radius_pos ht)
    refine ⟨h, by simpa using hz.2.1, ?_⟩
    simpa [add_sub_right_comm z.2] using um_add_lt hz.2.2 htv

theorem Clear.jet {f} (hf : Clear slow r f) (hr : 1 ≤ r)
    {x} (hx : x ∈ plain.dom) {A : ℝ}
    (h : ∀ x' ∈ plain.dom, plainNear slow r x x' → ‖f x'‖ ≤ A) :
    JetBound (plainCap slow r x) f x A :=
  (hf.toSilk.safe_plain hr hf.q hx).jet h hx (plainNear_self hx hr)

theorem Clear.norm_jet {f} (hf : Clear slow r f) (hr : 1 ≤ r)
    {x} (hx : x ∈ plain.dom) :
    JetBound (plainCap slow r x) f x ‖f‖ :=
  hf.jet hr hx (fun _ _ _ => TrigonometricField.norm_apply_le ..)

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
