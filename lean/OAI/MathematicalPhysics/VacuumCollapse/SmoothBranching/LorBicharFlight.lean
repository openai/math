module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Ray flight in Darboux coordinates

Basic calculus of the maps in cut coordinates, including contact,
the twist criterion, and smooth convergence. Also leg persistence.

Includes equality of jets of ray flow (and of ODEs in general) from
equality of jets along a ray.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

noncomputable section
open SmoothBranching.Extensions
set_option autoImplicit false

open _root_.Set _root_.Filter Function
open scoped _root_.ContDiff Topology _root_.Matrix FastInstances FastInstances.Normed

section
namespace Bichar.Cut

variable {g : Met} {s t u : ℝ} {a b c : Cut} {e : Phase} {d : Hb.Phase}

/-! ## Differential of a cut chart -/

lemma Valid.origin (h : a.Valid e) : a.There (a.chart e).1 := h.here.there

lemma Valid.recover (h : a.Valid e) :
    rescale (a.omega e) (a.ofChart (a.chart e)) = e := by
  rw [h.ofChart, ← rescale_mul, mul_inv_cancel₀ h.pos.ne', rescale_one]

lemma Valid.chartD (h : a.Valid e) :
    HasFDerivAt a.chart (fderiv ℝ a.chart e) e :=
  (h.cd_chart.differentiableAt (by simp)).hasFDerivAt

lemma There.ofChartD (h : a.There d.1) :
    HasFDerivAt a.ofChart (fderiv ℝ a.ofChart d) d :=
  (h.cd_ofChart.differentiableAt (by simp)).hasFDerivAt

lemma Valid.fst (h : a.Valid e) (v : Phase) :
    (fderiv ℝ a.chart e v).1 = fderiv ℝ a.coord e.1 v.1 := by
  have he := (h.chartD.fst.unique
    ((h.here.coord.differentiableAt (by decide)).hasFDerivAt.comp e (hasFDerivAt_id e).fst))
  exact DFunLike.congr_fun he v

lemma There.fst (h : a.There d.1) (w : Hb.Phase) :
    (fderiv ℝ a.ofChart d w).1 = fderiv ℝ a.space d.1 w.1 := by
  have he := (h.ofChartD.fst.unique
    ((h.space.differentiableAt (by decide)).hasFDerivAt.comp d (hasFDerivAt_id d).fst))
  exact DFunLike.congr_fun he w

lemma Valid.vertical (h : a.Valid e) (v : Phase) :
    (fderiv ℝ a.chart e v).1 = 0 ↔ v.1 = 0 := by
  rw [h.fst]
  refine ⟨fun hv => ?_, fun hv => by rw [hv, map_zero]⟩
  rw [← h.here.d_left v.1, hv, map_zero]

lemma Valid.radial (h : a.Valid e) : fderiv ℝ a.chart e (radial e) = 0 := by
  have hd : HasFDerivAt a.chart (fderiv ℝ a.chart e) (rescale 1 e) := by
    rw [rescale_one]
    exact h.chartD
  have he := hd.comp_hasDerivAt 1 (deriv_rescale e 1)
  exact he.unique
    ((hasDerivAt_const _ (a.chart e)).congr_of_eventuallyEq
      ((eventually_ne_nhds one_ne_zero).mono fun _ hr => chart_rescale a hr e))

lemma Valid.ker (h : a.Valid e) (v : Phase) :
    fderiv ℝ a.chart e v = 0 ↔ ∃ r : ℝ, v = r • Bichar.radial e := by
  constructor
  · intro hv
    have hx := (h.vertical v).mp (congrArg Prod.fst hv)
    have hd := (h.here.cd_omega.differentiableAt (by simp)).hasFDerivAt.smul
      (h.origin.ofChartD.comp e h.chartD).snd
    have he := hd.unique ((hasFDerivAt_id e).snd.congr_of_eventuallyEq
      (h.eventually.mono fun _ hz => congrArg Prod.snd hz.recover))
    have hd' : a.omega e • (fderiv ℝ a.ofChart (a.chart e) (fderiv ℝ a.chart e v)).2 +
        fderiv ℝ a.omega e v • (a.ofChart (a.chart e)).2 = v.2 := DFunLike.congr_fun he v
    rw [hv, map_zero, Prod.snd_zero, smul_zero, zero_add, h.ofChart,
      rescale_snd, smul_smul] at hd'
    exact ⟨_, Prod.ext (by simp [hx, Bichar.radial]) hd'.symm⟩
  · rintro ⟨r, rfl⟩
    rw [map_smul, h.radial, smul_zero]

lemma There.right (h : a.There d.1) (v : Hb.Phase) :
    fderiv ℝ a.chart (a.ofChart d) (fderiv ℝ a.ofChart d v) = v :=
  DFunLike.congr_fun ((h.valid.chartD.comp d h.ofChartD).unique
    ((hasFDerivAt_id d).congr_of_eventuallyEq
      (((continuous_fst.tendsto d).eventually h.eventually).mono fun _ hy => hy.chart))) v

lemma Valid.surj (h : a.Valid e) : Surjective (fderiv ℝ a.chart e) := by
  have hd := (rescaleL (a.omega e)).hasFDerivAt.comp _ h.origin.ofChartD
  have hd' : HasFDerivAt a.chart (fderiv ℝ a.chart e)
      (rescale (a.omega e) (a.ofChart (a.chart e))) := by rw [h.recover]; exact h.chartD
  have hd'' := hd'.comp (a.chart e) (f := (rescaleL _ : Phase → Phase) ∘ _) hd
  have he := hd''.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
    (((continuous_fst.tendsto (a.chart e)).eventually h.origin.eventually).mono
      fun _ hy => (chart_rescale a h.pos.ne' _).trans hy.chart))
  exact fun w => ⟨_, DFunLike.congr_fun he w⟩

/-! ## Flight -/

lemma Valid.flies_iff (h : a.Valid e) :
    Flies g s t a b (a.chart e) ↔ Lives g s e t ∧ b.Valid (ray g s e t) := by
  have hp := inv_pos.mpr h.pos
  rw [← valid_rescale hp, ← ray_rescale hp, ← lives_rescale hp, ← h.ofChart]
  exact ⟨fun hf => ⟨hf.lives, hf.finish⟩, fun ⟨hl, hb⟩ => ⟨h.origin, hl, hb⟩⟩

lemma Valid.flight_eq (h : a.Valid e) :
    flight g s t a b (a.chart e) = b.chart (ray g s e t) := by
  have hp := inv_pos.mpr h.pos
  rw [flight, h.ofChart, ray_rescale hp, chart_rescale b hp.ne']

lemma There.flight_self (h : a.There d.1) : flight g s s a a d = d := by
  rw [flight, ray_self, h.chart]

namespace Flies

variable (h : Flies g s t a b d)
include h

lemma there : b.There (flight g s t a b d).1 := h.finish.origin

lemma rev : Flies g t s b a (flight g s t a b d) :=
  h.finish.flies_iff.mpr ⟨h.lives.rev, by rw [h.lives.back]; exact h.start.valid⟩

lemma back : flight g t s b a (flight g s t a b d) = d := by
  nth_rw 2 [flight]
  rw [h.finish.flight_eq, h.lives.back, h.start.chart]

lemma trans_iff :
    Flies g t u b c (flight g s t a b d) ↔ Flies g s u a c d := by
  rw [flight, h.finish.flies_iff]
  constructor
  · rintro ⟨hl, hc⟩
    have h' := h.lives.trans hl
    exact ⟨h.start, h', by rwa [← h.lives.comp h']⟩
  · intro hu
    exact ⟨h.lives.changeStart hu.lives, by rw [h.lives.comp hu.lives]; exact hu.finish⟩

lemma comp (hu : Flies g s u a c d) :
    flight g t u b c (flight g s t a b d) = flight g s u a c d := by
  nth_rw 2 [flight]
  rw [h.finish.flight_eq, h.lives.comp hu.lives]
  rfl

lemma eventually : ∀ᶠ z in 𝓝 d, Flies g s t a b z := by
  have hd := h.start.cd_ofChart.continuousAt.tendsto
  have hr := (cdComp h.start.cd_ofChart (cd_phase h.lives.cd1)).continuousAt.tendsto
  filter_upwards [(continuous_fst.tendsto d).eventually h.start.eventually,
    hd.eventually h.lives.eventually_phase, hr.eventually h.finish.eventually]
    with z hs hl hf
  exact ⟨hs, hl, hf⟩

lemma cd1 : ContDiffAt ℝ 1 (flight g s t a b) d :=
  cdComp (cdComp h.start.cd_ofChart (cd_phase h.lives.cd1)) h.finish.cd_chart

lemma diff : DifferentiableAt ℝ (flight g s t a b) d :=
  h.cd1.differentiableAt (by simp)

lemma back_germ :
    ∀ᶠ z in 𝓝 d, flight g t s b a (flight g s t a b z) = z :=
  h.eventually.mono fun _ hz => hz.back

lemma comp_germ (hu : Flies g s u a c d) :
    flight g t u b c ∘ flight g s t a b =ᶠ[𝓝 d] flight g s u a c :=
  (h.eventually.and hu.eventually).mono fun _ hz => hz.1.comp hz.2

lemma d_back (v : Hb.Phase) :
    fderiv ℝ (flight g t s b a) (flight g s t a b d)
      (fderiv ℝ (flight g s t a b) d v) = v :=
  DFunLike.congr_fun ((h.rev.diff.hasFDerivAt.comp d h.diff.hasFDerivAt).unique
    ((hasFDerivAt_id d).congr_of_eventuallyEq h.back_germ)) v

lemma injective : Injective (fderiv ℝ (flight g s t a b) d) :=
  LeftInverse.injective h.d_back

lemma d_comp (hu : Flies g s u a c d) (v : Hb.Phase) :
    fderiv ℝ (flight g t u b c) (flight g s t a b d)
      (fderiv ℝ (flight g s t a b) d v) = fderiv ℝ (flight g s u a c) d v :=
  DFunLike.congr_fun (((h.trans_iff.mpr hu).diff.hasFDerivAt.comp d h.diff.hasFDerivAt).unique
    (hu.diff.hasFDerivAt.congr_of_eventuallyEq (h.comp_germ hu))) v

lemma flightD (v : Hb.Phase) :
    fderiv ℝ (flight g s t a b) d v =
      fderiv ℝ b.chart (ray g s (a.ofChart d) t)
        (phaseD (ray g) s (a.ofChart d) t (fderiv ℝ a.ofChart d v)) := by
  have hd := h.finish.chartD.comp _ (f := fun x => ray g s x t) (phaseD_deriv h.lives.cd1)
  exact DFunLike.congr_fun (hd.comp d h.start.ofChartD).fderiv v

lemma freq (v : Hb.Phase) :
    b.omega (ray g s (a.ofChart d) t) *
      Hb.pair (flight g s t a b d) (fderiv ℝ (flight g s t a b) d v) =
    Hb.pair d v := by
  rw [h.flightD, flight, h.finish.contact, h.lives.taut_ray, h.start.contact]

lemma pair (v : Hb.Phase) :
    Hb.pair (flight g s t a b d) (fderiv ℝ (flight g s t a b) d v) =
    (b.omega (ray g s (a.ofChart d) t))⁻¹ * Hb.pair d v := by
  rw [← h.freq, inv_mul_cancel_left₀ h.finish.pos.ne']

lemma contactAt : Hb.ContactAt (flight g s t a b) d :=
  ⟨h.diff, _, inv_pos.mpr h.finish.pos, h.pair⟩

lemma leg_freq {L : Hb.Ends → ℝ} {q : Hb.Ends}
    (hL : Hb.LegAt (flight g s t a b) L q) (hd : Hb.launch L q = d) :
    Hb.lu L q = (b.omega (ray g s (a.ofChart d) t))⁻¹ := by
  subst d
  have he := (hL.pair Hb.along).symm.trans (h.pair _)
  simpa [Hb.pair, Hb.along] using he

lemma leg (ht : Hb.Twist (flight g s t a b) d) :
    ∃ L, Hb.LegAt (flight g s t a b) L (Hb.joint (flight g s t a b) d) ∧
      Hb.launch L (Hb.joint (flight g s t a b) d) = d :=
  ht.exists_leg h.cd1 (h.eventually.mono fun _ hz => hz.contactAt)

end Flies

lemma Valid.flightD (ha : a.Valid e)
    (hl : Lives g s e t) (hb : b.Valid (ray g s e t)) (v : Phase) :
    fderiv ℝ (flight g s t a b) (a.chart e) (fderiv ℝ a.chart e v) =
      fderiv ℝ b.chart (ray g s e t) (phaseD (ray g) s e t v) :=
  square ha.chartD (ha.flies_iff.mpr ⟨hl, hb⟩).diff.hasFDerivAt
    (phaseD_deriv hl.cd1) hb.chartD (ha.eventually.mono fun _ hz => hz.flight_eq) v

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ContactAt.twist_iff {f : Hb.Phase → Hb.Phase} (h : Hb.ContactAt f d) :
    Hb.Twist f d ↔ ∀ v : Hb.Phase, v.1 = 0 → (fderiv ℝ f d v).1 = 0 → v = 0 := by
  rw [Hb.Twist, injective_iff_map_eq_zero]
  constructor
  · rintro ht ⟨x, y⟩ hx hv
    change x = 0 at hx
    subst x
    exact Prod.ext rfl (ht y (congrArg Prod.snd hv))
  · intro h' y hy
    suffices he : (fderiv ℝ f d (0, y)).1 = 0 from
      congrArg Prod.snd (h' _ rfl he)
    rw [Hb.transverse_apply] at hy
    obtain ⟨-, _, -, hp⟩ := h
    have he := hp (0, y)
    simp [Hb.pair, hy] at he
    exact Prod.ext he hy

/-- Twist iff no nonradial vertical maps to vertical. The RHS is equivalent
to `Geometry.Lens`, by `Lives.lens_radial` in the Caustic file. -/
lemma Valid.twist_iff (ha : a.Valid e) (hl : Lives g s e t)
    (hb : b.Valid (ray g s e t)) :
    Hb.Twist (flight g s t a b) (a.chart e) ↔
      ∀ v, (phaseD (ray g) s e t (0, v)).1 = 0 → ∃ r : ℝ, v = r • e.2 := by
  rw [(ha.flies_iff.mpr ⟨hl, hb⟩).contactAt.twist_iff]
  constructor
  · intro ht v hv
    have hw := ht _ ((ha.vertical (0, v)).mpr rfl)
      (by rw [ha.flightD hl hb]; exact (hb.vertical _).mpr hv)
    obtain ⟨r, hr⟩ := (ha.ker _).mp hw
    exact ⟨r, congrArg Prod.snd hr⟩
  · intro hr w
    obtain ⟨⟨x, v⟩, rfl⟩ := ha.surj w
    rw [ha.flightD hl hb, ha.vertical, hb.vertical, ha.ker]
    intro hx hv
    change x = 0 at hx
    subst x
    obtain ⟨r, rfl⟩ := hr v hv
    exact ⟨r, Prod.ext (by simp [Bichar.radial]) rfl⟩

lemma Flies.twist_iff (h : Flies g s t a b d) :
    Hb.Twist (flight g s t a b) d ↔
      ∀ v, (phaseD (ray g) s (a.ofChart d) t (0, v)).1 = 0 →
        ∃ r : ℝ, v = r • (a.ofChart d).2 := by
  simpa only [h.start.chart] using h.start.valid.twist_iff h.lives h.finish

/-! ## Convergence with external parameters

For a family of flights: here the parameter specifies everything (one can
include any inputs as components of the parameter).
-/

namespace Flies

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {l : Filter ι} {k : ℕ∞ω} {x : E}
  {Gi : ι → E → Met} {G : E → Met}
  {Ai Bi : ι → E → Cut} {A B : E → Cut}
  {Di : ι → E → Hb.Phase} {D : E → Hb.Phase}
  {Si Ti : ι → E → ℝ} {S T : E → ℝ}
  (h : Flies (G x) (S x) (T x) (A x) (B x) (D x)) (hk : 1 ≤ k) (hk' : k ≠ ω)
  (hg : Along (G x) (S x) ((A x).ofChart (D x)) (T x)
    (fun z => PlotAt (k+1) l Gi G (x, z)))
  (hs : TendsCAt k l Si S x) (ht : TendsCAt k l Ti T x)
  (hd : TendsCAt k l Di D x)
  (ha : Tends (k+1) l Ai A x ((A x).space (D x).1))
  (hb : Tends (k+1) l Bi B x (ray (G x) (S x) ((A x).ofChart (D x)) (T x)).1)
include h hk hk' hg hs ht hd ha

lemma tends_launch :
    let ei := fun i y => (Ai i y).ofChart (Di i y)
    let e := fun y => (A y).ofChart (D y)
    TendsCAt k l (fun i y => ray (Gi i y) (Si i y) (ei i y) (Ti i y))
      (fun y => ray (G y) (S y) (e y) (T y)) x ∧
    (∀ᶠ z in l ×ˢ 𝓝 x, Lives (Gi z.1 z.2) (Si z.1 z.2) (ei z.1 z.2) (Ti z.1 z.2)) ∧
    (∀ᶠ y in 𝓝 x, Lives (G y) (S y) (e y) (T y)) := by
  obtain ⟨hr, h₁, h₂⟩ := h.lives.tends_param hk hk' hg
  have he := (tendsCAt_id.prodMk hd).andThen (ha.ofChart h.start)
  have hu := tendsCAt_id.prodMk (hs.prodMk (he.prodMk ht))
  exact ⟨hu.andThen hr, (tendsto_fst.prodMk hu.tendsto).eventually h₁,
    hu.contDiffAt.continuousAt.eventually h₂⟩

include hb

lemma tends_param :
    TendsCAt k l
      (fun i y => flight (Gi i y) (Si i y) (Ti i y) (Ai i y) (Bi i y) (Di i y))
      (fun y => flight (G y) (S y) (T y) (A y) (B y) (D y)) x :=
  (tendsCAt_id.prodMk (h.tends_launch hk hk' hg hs ht hd ha).1).andThen
    (hb.chart h.finish.pos.ne')

lemma tends_freq :
    TendsCAt k l
      (fun i y => (Bi i y).omega (ray (Gi i y) (Si i y) ((Ai i y).ofChart (Di i y)) (Ti i y)))
      (fun y => (B y).omega (ray (G y) (S y) ((A y).ofChart (D y)) (T y))) x :=
  (tendsCAt_id.prodMk (h.tends_launch hk hk' hg hs ht hd ha).1).andThen hb.omega

/-- Validity follows locally where both cuts are charts. -/
lemma eventually_param :
    let P := fun (g : Met) (s t : ℝ) (a b : Cut) (d : Hb.Phase) =>
      a.There d.1 → b.Here (ray g s (a.ofChart d) t).1 → Flies g s t a b d
    (∀ᶠ z in l ×ˢ 𝓝 x,
      P (Gi z.1 z.2) (Si z.1 z.2) (Ti z.1 z.2) (Ai z.1 z.2) (Bi z.1 z.2) (Di z.1 z.2)) ∧
    (∀ᶠ y in 𝓝 x, P (G y) (S y) (T y) (A y) (B y) (D y)) := by
  obtain ⟨-, hl, hl'⟩ := h.tends_launch hk hk' hg hs ht hd ha
  have hw := h.tends_freq hk hk' hg hs ht hd ha hb
  have hp := eventually_gt_nhds h.finish.pos
  constructor
  · filter_upwards [hl, hw.tendsto.eventually hp] with z hlz hpz
    exact fun h₁ h₂ => ⟨h₁, hlz, h₂, hpz⟩
  · filter_upwards [hl', hw.contDiffAt.continuousAt.eventually hp] with y hly hpy
    exact fun h₁ h₂ => ⟨h₁, hly, h₂, hpy⟩

end Flies

end Bichar.Cut
end

section
namespace Hb

/-! ## Leg persistence -/

variable {ι : Type*} {l : Filter ι} {k : ℕ∞ω}
    {F : ι → Phase → Phase} {f : Phase → Phase}
    {L : Ends → ℝ} {q : Ends} {D : ι → Phase} {d : Phase}

lemma tends_joint (hf : TendsCAt k l F f d) :
    TendsCAt k l (fun i => joint (F i)) (joint f) d :=
  tendsCAt_id.fst.prodMk hf.fst.snd

lemma Twist.stable (h : Twist f d) (hf : TendsCAt 1 l F f d) :
    ∀ᶠ z in l ×ˢ 𝓝 d, Twist (F z.1) z.2 := by
  have hd := (twist_iff (hf.contDiffAt.differentiableAt (by simp))).mp h
  filter_upwards [(tends_joint hf).eventually_invertible le_rfl hd,
    hf.eventually_contDiffAt le_rfl (by simp)] with z hm hc
  exact (twist_iff (hc.differentiableAt (by simp))).mpr hm

lemma LegAt.exists_persist (h : LegAt f L q) (hk : 1 ≤ k)
    (hf : TendsCAt k l F f (launch L q)) :
    ∃ Li, TendsCAt k l Li L q ∧
      ∀ᶠ z in l ×ˢ 𝓝 (launch L q), (∀ᶠ y in 𝓝 z.2, ContactAt (F z.1) y) →
        LegAt (F z.1) (Li z.1) (joint (F z.1) z.2) ∧
        launch (Li z.1) (joint (F z.1) z.2) = z.2 := by
  have hj := tends_joint hf
  obtain ⟨s, _, _, hl, _, hr, -⟩ := hj.exists_inverse hk h.invertible
  have hs := hj.inverse hk h.invertible hl h.left
  have ht := hj.tendsto
  rw [h.joint_eq] at hr hs ht
  let Li := fun i y => (F i (s i y)).1.1
  refine ⟨Li, (hs.andThen hf).fst.fst.congr (Eventually.of_forall fun _ => rfl)
    (h.germ.mono fun _ hz => congrArg (fun p => p.1.1) hz), ?_⟩
  have ht' := tendsto_fst.prodMk ht
  filter_upwards [hl, hf.eventually_contDiffAt hk (by simp),
    ht'.eventually (hs.eventually_contDiffAt hk (by simp)), ht'.eventually hr.eventually_snd]
    with ⟨i, x⟩ h₁ h₂ h₃ h₄
  intro hc
  dsimp only at h₁ h₂ h₃ h₄ hc
  have H := legAt_of_section (f := F i) (L := Li i) h₃ (by rwa [h₁])
    (h₃.continuousAt.eventually (by rwa [h₁]))
    (h₄.mono fun _ hz => (Prod.ext_iff.mp hz).1)
    (h₄.mono fun _ hz => Prod.ext rfl (Prod.ext_iff.mp hz).2)
  exact ⟨H.1, H.2.self_of_nhds.trans h₁⟩

lemma LegAt.persist (h : LegAt f L q) (hd : launch L q = d) (hk : 1 ≤ k)
    (hf : TendsCAt k l F f d)
    (hc : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (D i), ContactAt (F i) z)
    (hD : Tendsto D l (𝓝 d)) :
    ∃ Li, TendsCAt k l Li L q ∧
      ∀ᶠ i in l, LegAt (F i) (Li i) (joint (F i) (D i)) ∧
        launch (Li i) (joint (F i) (D i)) = D i := by
  subst d
  obtain ⟨Li, ht, hp⟩ := h.exists_persist hk hf
  exact ⟨Li, ht, hc.mp ((tendsto_id.prodMk hD).eventually hp)⟩

/-- At converging contact maps, a leg persists; positions and both
directions converge in the same regularity as the maps. -/
lemma LegAt.persists (h : LegAt f L q) (hk : 1 ≤ k)
    (hf : TendsCAt k l F f (launch L q))
    (hc : ∀ᶠ z in l ×ˢ 𝓝 (launch L q), ContactAt (F z.1) z.2) :
    ∃ Li, TendsCAt k l Li L q ∧
      TendsCAt k l (fun i => launch (Li i)) (launch L) q ∧
      TendsCAt k l (fun i => land (Li i)) (land L) q ∧
      (∀ᶠ z in l ×ˢ 𝓝 (launch L q), launch (Li z.1) (joint (F z.1) z.2) = z.2) ∧
      (∀ᶠ z in l ×ˢ 𝓝 q, LegAt (F z.1) (Li z.1) z.2) := by
  obtain ⟨Li, ht, hp⟩ := h.exists_persist hk hf
  have hp' := hc.eventually_snd.mp hp
  have hl := hp'.mono fun _ hz => hz.2
  have hj := tends_joint hf
  have hs := hj.inverse hk h.invertible (g := fun i => launch (Li i)) hl h.left
  have hm := hj.map_eq hk h.invertible
  rw [h.joint_eq] at hs hm
  have hv : ∀ᶠ z in l ×ˢ 𝓝 q, LegAt (F z.1) (Li z.1) z.2 := by
    rw [← hm, eventually_map]
    exact hp'.mono fun _ hz => hz.1
  exact ⟨Li, ht, hs, (hs.andThen hf).congr (hv.mono fun _ hz => hz.eq) h.germ, hl, hv⟩

end Hb
end

/-! ## Equality of flow jets

If the vector fields of two ODEs have equal jets along a trajectory,
then the flows have the same jets, including all inputs. Using the path-space
implicit function theorem approach, compare integral-equation residuals
for the trajectory. Their jets agree, by testing the integrand pointwise.
Thus the implicit solutions have equal jets too.
-/

open scoped unitInterval

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {n : ℕ}

namespace FlowJet

lemma slice {f g : E × F → G} {p : E × F} (h : EqJet (n + 1) f g p) :
    EqJet n (fun z => fderiv ℝ (fun y => f (z.1, y)) z.2)
      (fun z => fderiv ℝ (fun y => g (z.1, y)) z.2) p :=
  (h.fderiv.clm_comp (EqJet.const (ContinuousLinearMap.inr ℝ E F))).congr
    ((h.left.eventually (by simp)).mono fun _ hz => fderiv_slice2 (hz.differentiableAt (by simp)))
    ((h.right.eventually (by simp)).mono fun _ hz => fderiv_slice2 (hz.differentiableAt (by simp)))

/-- Equality of jets for two implicit solutions from the same for the
residuals. We take regularity separately (also an IFT consequence). -/
lemma implicit [CompleteSpace E] [CompleteSpace F]
    {f g : E → F} {R S : E × F → G} (hn : 1 ≤ (n : ℕ∞ω))
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (he : g x = f x)
    (hr : EqJet n R S (x, f x))
    (hd : (fderiv ℝ (fun y => R (x, y)) (f x)).IsInvertible)
    (hz : ∀ᶠ y in 𝓝 x, R (y, f y) = S (y, g y)) :
    EqJet n f g x := by
  let lift := fun p => (p.1, R p)
  have hl : ContDiffAt ℝ n lift (x, f x) := contDiffAt_fst.prodMk hr.left
  have hm : (fderiv ℝ lift (x, f x)).IsInvertible := by
    have hc := (hr.left.of_le hn).differentiableAt_one
    rw [fderiv_slice2 hc] at hd
    unfold lift
    rw [differentiableAt_fst.fderiv_prodMk hc, fderiv_fst]
    exact invertible_triangular hd
  obtain ⟨_, i, hi, _, hi', -⟩ :=
    (hl.tendsCAt (l := pure ())).exists_inverse hn hm
  have hrg := hr.symm.comp_of_eq (EqJet.id.prodMk (EqJet.refl hg)) (Prod.ext rfl he)
  have hj : EqJet n (fun y => lift (y, f y)) (fun y => lift (y, g y)) x :=
    EqJet.id.prodMk (hrg.congr_left hz)
  have hf' := (continuousAt_id.prodMk hf.continuousAt).tendsto
  have hg' : Tendsto (fun y => (y, g y)) (𝓝 x) (𝓝 (x, f x)) :=
    he ▸ (continuousAt_id.prodMk hg.continuousAt).tendsto
  have hfg : EqJet n (fun y => (y, f y)) (fun y => (y, g y)) x :=
    (hj.post hi.contDiffAt).congr
      ((hf'.eventually hi').mono fun _ h => h.symm)
      ((hg'.eventually hi').mono fun _ h => h.symm)
  exact hfg.snd

private lemma nem_eqJet {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {γ : C(K, E)} {f g : E → F}
    (h : ∀ t, EqJet n f g (γ t)) : EqJet n (nem f) (nem g) γ := by
  have hl := fun t => (h t).left
  have hr := fun t => (h t).right
  refine EqJet.of_separating (K := fun _ : K => F)
    (contDiffAt_nem hl (by simp)) (contDiffAt_nem hr (by simp))
    (fun t => ContinuousMap.evalCLM ℝ t) (by intro _ _ he; exact DFunLike.ext _ _ he) fun t => ?_
  have ht := EqJet.id (x := γ) (n := n) |>.clm (ContinuousMap.evalCLM ℝ t)
  exact ((h t).comp_of_eq ht rfl).congr
    ((eventually_nem_apply₀ hl).mono fun _ hz => hz t)
    ((eventually_nem_apply₀ hr).mono fun _ hz => hz t)

end FlowJet

namespace Evolution.Good

variable [CompleteSpace E] {s t : ℝ}
    {D D' : Set (ℝ × E)} {v w : ℝ × E → E}

attribute [local irreducible] pathTrack pathPrimitive

private lemma residual_jet {p : (ℝ × E × ℝ) × C(I, E)}
    (hv : ∀ u, EqJet n v w (pathTrack p u)) :
    EqJet n (pathResidual v) (pathResidual w) p := by
  have i := EqJet.id (x := p) (n := n)
  have hn := (FlowJet.nem_eqJet hv).comp (i.clm pathTrack)
  have hr := (((i.fst.snd.snd.sub i.fst.fst).smul hn).clm pathPrimitive)
  exact (i.snd.sub hr).sub (i.fst.snd.fst.clm (pathConstL I))

attribute [local irreducible] pathResidual Evolution.flowPath

/-- Equality of flow jets at a trajectory, from equality of field jets
along the trajectory. -/
lemma eqJet_flowMap (h : (ode D v).Good) (h' : (ode D' w).Good)
    (hl : (ode D v).Lives s x t)
    (hd : ∀ u ∈ uIcc s t, (u, (ode D v).flow s x u) ∈ D')
    (hj : ∀ u ∈ uIcc s t, EqJet n v w (u, (ode D v).flow s x u)) :
    (ode D' w).Lives s x t ∧ EqJet n (ode D v).flowMap (ode D' w).flowMap (s, x, t) := by
  have hs : (ode D' w).Sol ((ode D v).flow s x) (uIcc s t) := by
    intro u hu
    refine ⟨hd u hu, ?_⟩
    rw [← (hj u hu).value]
    exact (h.hasDerivAt (h.uIcc_life hl hu)).hasDerivWithinAt
  have hl' : (ode D' w).Lives s x t := ⟨_, hs, flow_self ..⟩
  have he (u) (hu : u ∈ uIcc s t) : (ode D' w).flow s x u = (ode D v).flow s x u := by
    simpa only [flow_self] using h'.eq_of_sol isPreconnected_uIcc hs left_mem_uIcc hu
  refine ⟨hl', ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact EqJet.of_zero
      ((contDiffOn_zero.mpr h.continuousOn_flowMap).contDiffAt (h.isOpen_flowSet.mem_nhds hl))
      ((contDiffOn_zero.mpr h'.continuousOn_flowMap).contDiffAt (h'.isOpen_flowSet.mem_nhds hl'))
      (he t right_mem_uIcc).symm
  have hk : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast hn
  have hv := fun u hu => (hj u hu).left
  have hw (u) (hu : u ∈ uIcc s t) :
      ContDiffAt ℝ n w (u, (ode D' w).flow s x u) := by rw [he u hu]; exact (hj u hu).right
  have hp : EqJet n (ode D v).flowPath (ode D' w).flowPath (s, x, t) := by
    refine FlowJet.implicit hk (h.contDiffAt_flowPath hl hk (by simp) hv)
      (h'.contDiffAt_flowPath hl' hk (by simp) hw) ?_
      (residual_jet (h.along_pathTrack hl hj))
      (isInvertible_pathResidual (h.along_pathTrack hl (fun u hu => (hv u hu).of_le hk))) ?_
    · exact DFunLike.ext _ _ fun u => by
        rw [h'.flowPath_apply hl', h.flowPath_apply hl, he _ (pathTime_mem ..)]
    · exact ((h.eventually_pathResidual_flowPath hl hv).and
        (h'.eventually_pathResidual_flowPath hl' hw)).mono fun _ hz => hz.1.trans hz.2.symm
  refine (hp.clm (ContinuousMap.evalCLM ℝ 1)).congr ?_ ?_
  · filter_upwards [h.isOpen_flowSet.mem_nhds hl] with p hp using (h.flowPath_one hp).symm
  · filter_upwards [h'.isOpen_flowSet.mem_nhds hl'] with p hp using (h'.flowPath_one hp).symm

end Evolution.Good

namespace Bichar

open scoped Matrix.Norms.Elementwise

variable {g g' : Met} {s t : ℝ} {e : Phase}

lemma eqJet_force {z : V 4} {p : V 3} (hs : Sliced (g z)) (hp : p ≠ 0)
    (hj : EqJet (n+1) g g' z) :
    EqJet n (fun y => force g y.2 y.1) (fun y => force g' y.2 y.1) (p, z) := by
  have i := EqJet.id (x := (p, z)) (n := n+1)
  have hh := ((hj.comp i.snd).prodMk i.fst).post (cd_ham hs hp)
  let L := fun f : V 4 →L[ℝ] ℝ => -(fun j : Fin 3 => f (Pi.single j.succ 1))
  have hc : ContDiff ℝ n L :=
    (contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const).neg
  exact (FlowJet.slice hh).post hc.contDiffAt

lemma eqJet_field (hs : Sliced (g (tx s e.1))) (hp : e.2 ≠ 0)
    (hj : EqJet (n+1) g g' (tx s e.1)) :
    EqJet n (field g) (field g') (s, e) := by
  have i := EqJet.id (x := (s, e)) (n := n)
  have hz := (i.fst.prodMk i.snd.fst).post (txCLE 3).contDiff.contDiffAt
  have hm := (hj.of_le (Nat.le_succ _)).comp_of_eq hz rfl
  have hv := (hm.prodMk i.snd.snd).post (cd_vel hs hp)
  have hf := (eqJet_force hs hp hj).comp_of_eq (i.snd.snd.prodMk hz) rfl
  have H := hv.prodMk hf
  exact H

lemma Lives.eqJet (h : Lives g s e t)
    (hr : Along g s e t (Regular g'))
    (hj : Along g s e t (EqJet (n+1) g g')) :
    Lives g' s e t ∧ EqJet n (inputs (ray g)) (inputs (ray g')) (s, e, t) :=
  (good g).eqJet_flowMap (good g') h
    (fun _ hu => ⟨hr _ hu, (h.sub hu).finish.2⟩)
    (fun _ hu => eqJet_field (h.sub hu).finish.1.sliced (h.sub hu).finish.2 (hj _ hu))

namespace Cut

variable {a b : Cut} {d : Hb.Phase}

lemma Flies.eqJet (h : Flies g s t a b d)
    (hr : Along g s (a.ofChart d) t (Regular g'))
    (hj : Along g s (a.ofChart d) t (EqJet (n+1) g g'))
    (ha : ContDiffAt ℝ n a.ofChart d)
    (hb : ContDiffAt ℝ n b.chart (ray g s (a.ofChart d) t)) :
    Flies g' s t a b d ∧ EqJet n (flight g s t a b) (flight g' s t a b) d := by
  obtain ⟨hl, he⟩ := h.lives.eqJet hr hj
  have he' : ray g s (a.ofChart d) t = ray g' s (a.ofChart d) t := he.value
  have hv := he.comp_of_eq
    ((EqJet.const s).prodMk ((EqJet.refl ha).prodMk (EqJet.const t))) rfl
  exact ⟨⟨h.start, hl, he' ▸ h.finish⟩, hv.post hb⟩

end Cut

end Bichar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
