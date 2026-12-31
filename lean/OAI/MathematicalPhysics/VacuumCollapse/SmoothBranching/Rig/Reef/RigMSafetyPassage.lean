module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Reef.RigMSafetyLanding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMSafetyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDAGPrivacy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Passages for rank probes

Md2 + Xg3. Turning a successful scout ray into a band of apertures
for rank tests; selecting such rays under a lens condition; the rank clearance result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Reef

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions

section
open scoped FilterAll
open _root_.Set _root_.Filter Cal Bichar Cyl Geometry Flight Ultra
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Local test -/

section

variable {r α : ℝ} {s : Shell} {ν B : ℝ} {x : V 4} {p v : V 3}

def Dome (x : V 4) (p : V 3) (B : ℝ) (v : V 3) : Prop :=
  dist (dir v) (dir p) < B⁻¹ ∧ rad v * rad x = 1

def weight (t u : ℝ) (i : ℤ) :=
  if i = 0 then min 1 (dist t u) else 1

def Safe (r : ℝ) (s : Shell) (ν : ℝ) (x : V 4) (p : V 3) (B : ℝ)
    (w : ℤ → ℝ) : Set (V 4) :=
  {z | z ∈ X ∧ ∀ v, Dome x p B v → ∀ y, Hit r s x v y → ∀ i,
    w i * rad y ≤ cost B ν x (y 0) * dist y (repeatAt s i z)}

lemma safe_mono {w w' : ℤ → ℝ} (h : w ≤ w') :
    Safe r s ν x p B w' ⊆ Safe r s ν x p B w := by
  intro z hz
  exact ⟨hz.1, fun v hv y hy i =>
    le_trans (mul_le_mul_of_nonneg_right (h i) (rad_nonneg _)) (hz.2 v hv y hy i)⟩

def Service (r α : ℝ) (s : Shell) (ν : ℝ) (x : V 4) (p : V 3) (B : ℝ) :=
  x ∈ X ∧ lat x < α ∧ ∀ v, Dome x p B v → ∀ b ≥ B, ∀ h,
  Flight.Good (cut r) b ν (met s.g) h x v

lemma Service.bounds (h : Service r α s ν x p B) (hr : α < cut r)
    (hv : Dome x p B v) {b} (hb : B ≤ b) :
    let f := pos (met s.g) x v
    ∃ Q, x 0 < Q ∧ α < lat (f Q) ∧ ∀ q ≤ Q,
      Hit r s x v (f q) ∧ Bounds b ν (met s.g) x v q := by
  intro f
  have good := h.2.2 v hv b hb
  obtain ⟨Q, hQ, -, hlat⟩ := (good .future).future rfl
  have ht : x 0 ≤ Q := by simpa using hQ.1
  have hl : α < lat (f Q) := calc
    _ < cut r := hr
    _ = _ := by simpa [lat, f, pos] using hlat.symm
  refine ⟨Q, ht.lt_of_ne ?_, hl, fun q hq => ?_⟩
  · rintro rfl
    exact h.2.1.not_gt (by simpa [f, pos] using hl)
  have : ∃ i, Segment (cut r) (met s.g) i x v q := by
    rcases le_total q (x 0) with ha | ha
    · exact ⟨.past, (good .past).past rfl q ha⟩
    · exact ⟨.future, by simpa, hQ.2.sub (mem_uIcc_of_le ha hq)⟩
  obtain ⟨i, hi⟩ := this
  refine ⟨⟨?_, ?_⟩, (good i).bounds q hi⟩
  · dsimp only [f, pos]; rw [tx_zero]; exact hi.2
  · simp [f, pos]

lemma Service.aperture {I : Set ℝ} {γ : ℝ → V 4} {t : ℝ}
    (h : Service r α s ν (γ t) p B)
    (hr : α < cut r) (hp : p ≠ 0) (hb : 0 < B)
    (ho : ∀ u ∈ I, γ u ∈ Safe r s ν (γ t) p B (weight t u))
    {d} (hd : d ∈ Ioc 0 1) :
    Probe.Aperture α s.p s.g ν (γ t) (γ '' I)
      (Safe r s ν (γ t) p B (fun _ => d)) := by
  have hx := rad_pos_iff.mpr h.1
  let v₀ := (rad (γ t))⁻¹ • dir p
  have hu : rad v₀ * rad (γ t) = 1 := by simp [v₀, rad_smul, hx.ne', rad_dir hp, abs_of_pos hx]
  refine ⟨h.2.1, fun hz => hz.1 rfl, v₀, hu, ?_⟩
  have : ∀ᶠ v in 𝓝 v₀, dist (dir v) (dir p) < B⁻¹ := by
    have hv : v₀ ≠ 0 := by intro he; simp [he] at hu
    have hh := (contDiffAt_dir (k := 1) hv).continuousAt
    rw [ContinuousAt, show dir v₀ = dir p by rw [dir_smul (inv_pos.mpr hx), dir_dir]] at hh
    exact hh (Metric.ball_mem_nhds _ (inv_pos.mpr hb))
  filter_upwards [this] with v hv' hvu
  have hv : Dome (γ t) p B v := ⟨hv', hvu⟩
  have bc : B ≤ B / d := (le_div_iff₀ hd.1).mpr (mul_le_of_le_one_right hb.le hd.2)
  obtain ⟨Q, hQ, hl, hf⟩ := h.bounds hr hv bc
  refine ⟨_, Q, hb.trans_le bc, hQ, hl, fun q hq => ?_⟩
  let y := pos (met s.g) (γ t) v q
  have ht : y 0 = q := tx_zero ..
  obtain ⟨hy, hq'⟩ := hf q hq
  change Hit _ _ _ _ y at hy
  have thr := hy.through.mono Sector.stage_subset
  rw [ht] at thr
  refine ⟨thr, hq', ?_, fun i z he => ?_⟩
  · rintro ⟨u, hu, huy⟩
    change _ = y at huy
    have hue := (ho u hu).2 v hv y hy 0
    rw [again_zero, huy, dist_self, mul_zero] at hue
    have := nonpos_of_mul_nonpos_left hue (rad_pos_iff.mpr hy.mem.1)
    norm_num [weight] at this
    subst u
    exact (congrArg (fun z : V 4 => z 0) huy).trans ht |>.symm
  · suffices d * rad y ≤ cost B ν (γ t) (y 0) * dist y (repeatAt s i z) by
      rw [ht] at this
      rw [cost, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd.1, mul_comm _ d]
      exact this
    rcases he with hz | ⟨⟨u, hu, rfl⟩, hi⟩
    · exact hz.2 v hv y hy i
    · exact le_trans (mul_le_mul_of_nonneg_right
        (by simpa [weight, hi] using hd.2) (rad_nonneg _)) ((ho u hu).2 v hv y hy i)

end

/-! ## Immersion effects -/

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma split_left {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ g : F → E, ContDiffAt ℝ 1 g (f x) ∧ ∀ᶠ z in 𝓝 x, g (f z) = z := by
  obtain ⟨L, hL⟩ := (fderiv ℝ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  have e : P.comp (fderiv ℝ f x) = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v
  have hd := P.hasFDerivAt.comp x (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [e] at hd
  have hc := P.contDiff.contDiffAt.comp x hf
  have hg := hc.to_localInverse hd one_ne_zero
  exact ⟨_, hg.comp (f x) P.contDiff.contDiffAt,
    (hc.hasStrictFDerivAt' hd one_ne_zero).eventually_left_inverse⟩

lemma null_pre {f : E → F} {A : Set E} {d : ℕ} (hn : HNull d (f '' A))
    (hf : ∀ x ∈ A, ContDiffAt ℝ 1 f x ∧ Function.Injective (fderiv ℝ f x)) :
    HNull d A := by
  suffices HNull d (id '' A) by simpa
  refine HNull.image_local fun x hx => ?_
  obtain ⟨hc, hi⟩ := hf x hx
  obtain ⟨g, hg, he⟩ := split_left hc hi
  let U := {y | ContDiffAt ℝ 1 g y}
  have hu : U ∈ 𝓝 (f x) := hg.eventually (by simp)
  have ha : HNull d (g '' ((f '' A) ∩ U)) :=
    (hn.mono inter_subset_left).image fun _ hy =>
      ((show ContDiffAt ℝ 1 g _ from hy.2).differentiableAt one_ne_zero).differentiableWithinAt
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (inter_mem (hc.continuousAt hu) he)), ha.mono ?_⟩
  rintro _ ⟨z, ⟨hz, hU, he⟩, rfl⟩
  exact ⟨f z, ⟨⟨_, hz, rfl⟩, hU⟩, he⟩

lemma dist_pre {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hi : Function.Injective (fderiv ℝ f x)) {u v : Hy E}
    (hu : Near (𝓝 x) u) (hv : Near (𝓝 x) v) :
    dist u v ≲ dist (f u) (f v) := by
  obtain ⟨g, hg, he⟩ := split_left hf hi
  refine (lip hg (hu.map hf.continuousAt) (hv.map hf.continuousAt)).congr
    ?_ (.of_forall rfl)
  have hu' : Ev (g (f u) = u) := hu he
  have hv' : Ev (g (f v) = v) := hv he
  exact filter_all _ => by rw [¡hu', ¡hv']

end

lemma inj_split {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {x : E} {y : F} (hd : DifferentiableAt ℝ f (x, y))
    (hi : Function.Injective (fderiv ℝ (fun u => f (x, u)) y)) :
    Function.Injective (fderiv ℝ (fun z => (z.1, f z)) (x, y)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨v, w⟩ he
  rw [(hasFDerivAt_fst.prodMk hd.hasFDerivAt).fderiv] at he
  have : v = 0 := congrArg Prod.fst he
  subst v
  have hh : fderiv ℝ f (x, y) (0, w) = 0 := congrArg Prod.snd he
  rw [prod_right hd] at hh
  rw [(injective_iff_map_eq_zero _).mp hi _ hh]
  rfl

lemma inj_cross {f γ : ℝ → V 4} {v w : V 4} {a b : ℝ} (hf : HasDerivAt f v a)
    (hγ : HasDerivAt γ w b) (hv : v 0 = 1) (hw : w ≠ w 0 • v) :
    Function.Injective (fderiv ℝ (fun z : ℝ × ℝ => f z.1 - γ z.2) (a, b)) := by
  change Function.Injective (fderiv ℝ (f ∘ Prod.fst - γ ∘ Prod.snd) (a, b))
  rw [((hf.hasFDerivAt.comp (a, b) hasFDerivAt_fst).sub
    (hγ.hasFDerivAt.comp (a, b) hasFDerivAt_snd)).fderiv]
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨c, d⟩ he
  have e : c • v = d • w := sub_eq_zero.mp he
  have ec : c = d * w 0 := by simpa [hv] using congrFun e 0
  rw [ec, mul_smul] at e
  have ed : d = 0 := by
    by_contra hd
    exact hw (smul_right_injective _ hd e.symm)
  rw [ec, ed, zero_mul]
  rfl

def Transverse (g : Met) (γ : ℝ → V 4) (a : ℝ) (p : V 3) :=
  deriv γ a ≠ deriv γ a 0 • tang (g (γ a)) p

lemma cross {g : Met} {γ : ℝ → V 4} {a : ℝ} {p : V 3}
    (hc : ContDiffAt ℝ 1 γ a) (hl : Lives g (γ a 0) (sp (γ a), p) (γ a 0))
    (hw : Transverse g γ a p)
    {t u q : Hy ℝ} {v : Hy (V 3)}
    (ht : Near (𝓝 a) t) (hu : Near (𝓝 a) u) (hv : Near (𝓝 p) v)
    (hq : Near (𝓝 (γ a 0)) q) :
    dist t u ≲ dist (pos g (γ t) v q) (γ u) := by
  let F (z : (ℝ × Phase) × ℝ × ℝ) :=
    event g z.1.1 z.1.2 z.2.1 - γ z.2.2
  let x := (γ a 0, (sp (γ a), p))
  have hf : ContDiffAt ℝ 1 F (x, γ a 0, a) := by
    refine (cdComp (x := (x, γ a 0, a)) (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.prodMk contDiffAt_snd.fst)) hl.cd1_event).sub ?_
    exact hc.comp _ contDiffAt_snd.snd
  have he : HasDerivAt (event g (γ a 0) (sp (γ a), p)) (tang (g (γ a)) p) (γ a 0) := by
    have e := (hasDerivAt_id' _).tx hl.deriv.fst
    simp only [ray_self, field, tx_sp] at e
    exact e
  have hi := inj_split (hf.differentiableAt one_ne_zero)
    (inj_cross he (hc.differentiableAt one_ne_zero).hasDerivAt (tx_zero ..) hw)
  have ha := ht.map hc.continuousAt
  have hx := (ha.apply 0).prodMk ((near_sp ha).prodMk hv)
  have hd := dist_pre (contDiffAt_fst.prodMk hf) hi
    (hx.prodMk ((ha.apply 0).prodMk ht)) (hx.prodMk (hq.prodMk hu))
  apply (smaller (.of_forall dist_nonneg) ?_).trans
    (hd.congr (.of_forall rfl) ?_)
  · exact .of_forall (by simp [Prod.dist_eq])
  · exact .of_forall (by simp [Prod.dist_eq, F, pos, event]; exact dist_comm ..)

/-! ## Clearance routing -/

def Apart (s : Shell) (x z : V 4) :=
  ∀ i, x ≠ repeatAt s i z

/-- An obstacle recovering a limit up to echoes, a rock apart from
the probe start. -/
def Black (s : Shell) (R : Prop) (U : Set (V 4)) (x : V 4) (w : Hy (V 4)) :=
  ∃ z ∈ U, Apart s x z ∧ ∃ k : Hy ℤ, Rock s R z (repeatAt s k w)

/-- The tested orbit too is such an obstacle, except for the direct encounter. -/
def Dusk (s : Shell) (R : Prop) (U : Set (V 4)) (x : V 4)
    (γ : ℝ → V 4) (I : Set ℝ) :=
  ∀ u : Hy ℝ, Ev (u ∈ I) → Black s R U x (γ u) ∨
    ∃ b ∈ I, Near (𝓝 b) u ∧ γ b ∈ U ∧ Rock s R (γ b) (γ u)

structure Dancer (r : ℝ) (s : Shell) (R : Prop) (U : Set (V 4))
    (γ : ℝ → V 4) (a : ℝ) (p : V 3) : Prop where
  scout : Scout r s (γ a) p R
  transverse : Transverse (met s.g) γ a p
  meets : ∀ z ∈ U, ∀ i, Hit r s (γ a) p (repeatAt s i z) → γ a = repeatAt s i z

structure Plan (r : ℝ) (s : Shell) (R : Prop) (U : Set (V 4))
    (γ : ℝ → V 4) (I : Set ℝ) (a : ℝ) : Prop where
  cd : ContDiffAt ℝ 1 γ a
  dusk : Dusk s R U (γ a) γ I
  solo : ∀ b ∈ I, ∀ i, γ a = repeatAt s i (γ b) → b = a ∧ i = 0
  choice : ∃ p, Dancer r s R U γ a p

variable {φ : Farm} {r : ℝ} {s : Shell} {R : Prop} {U : Set (V 4)}
    {γ : ℝ → V 4} {I : Set ℝ} {a : ℝ} {p : V 3} {x z : V 4} {w : Hy (V 4)}

lemma black (hz : z ∈ U) (ha : Apart s x z) (hw : Rock s R z w) : Black s R U x w := by
  refine ⟨z, hz, ha, 0, ?_⟩
  simpa only [again_zero]

lemma Dusk.black (hd : Dusk s R U x γ I)
    (ha : ∀ b ∈ I, Apart s x (γ b)) {u : Hy ℝ} (hu : Ev (u ∈ I)) :
    Black s R U x (γ u) := by
  rcases hd u hu with h | ⟨b, hb, -, hz, hr⟩
  · exact h
  · exact Reef.black hz (ha b hb) hr

lemma dusk_compact (hc : IsCompact I) (hz : MapsTo γ I U)
    (hr : ∀ b ∈ I, ∀ u : Hy ℝ, Ev (u ∈ I) → Near (𝓝 b) u → Rock s R (γ b) (γ u)) :
    Dusk s R U x γ I := by
  intro u hu
  obtain ⟨b, hb, hn⟩ := hc.exists_near hu
  exact .inr ⟨b, hb, hn, hz hb, hr b hb u hu hn⟩

lemma Rock.mem (h : Rock s R z w) : Ev (w ∈ X) :=
  h.near (isOpen_X.mem_nhds (domI_subset_X h.dom))

lemma Black.mem (h : Black s R U x w) : Ev (w ∈ X) := by
  obtain ⟨z, -, -, k, hk⟩ := h
  exact filter_all _ => fun (he : w = 0) => (¡hk.mem) (by simp [he, repeatAt, dy])

lemma Dusk.mem (h : Dusk s R U x γ I) {u : Hy ℝ} (hu : Ev (u ∈ I)) :
    Ev (γ u ∈ X) := by
  rcases h _ hu with hb | ⟨_, -, -, -, hr⟩
  · exact hb.mem
  · exact hr.mem

section

variable [SiteCore] {t u : Hy ℝ} {v : Hy (V 3)} {y : Hy (V 4)} {j : Hy ℤ}
  {ν : ℝ} (h : Drift φ r s (γ a) p R s (γ t) y v ν) (hp : Dancer r s R U γ a p)

variable [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]
include h hp

lemma black_margin (hw : Black s R U (γ a) w) :
    rad y ≲ toll ν (γ t) (y 0) * dist y (repeatAt s j w) := by
  obtain ⟨z, hz, ha, k, hr⟩ := hw
  by_contra hh
  obtain ⟨i, -, hi, -⟩ := h.impact (j := j - k) hr
    (by simpa only [again, sub_add_cancel] using
      dist_switch (.of_forall (one_le_toll h.nonneg ..)) hh)
  exact ha i (hp.meets z hz i hi)

lemma own_margin (plan : Plan r s R U γ I a) (ht : Near (𝓝 a) t) (hu : Ev (u ∈ I)) :
    weight t u j * rad y ≲ toll ν (γ t) (y 0) * dist y (repeatAt s j (γ u)) := by
  by_cases hh : rad y ≲ toll ν (γ t) (y 0) * dist y (repeatAt s j (γ u))
  · have hw : weight t u j ≲ 1 := by
      apply smaller
      · exact .of_forall (by intro; unfold weight; split <;> positivity)
      · exact .of_forall (by intro; unfold weight; split <;> simp)
    simpa using hw.mul hh
  rcases plan.dusk u hu with hb | ⟨b, hb, hn, hz, hr⟩
  · exact (hh (black_margin h hp hb)).elim
  have hf : Ev (1 ≤ toll ν (γ t) (y 0)) := .of_forall (one_le_toll h.nonneg ..)
  obtain ⟨i, hj, hi, hy⟩ := h.impact hr (dist_switch hf hh)
  obtain ⟨rfl, rfl⟩ := plan.solo b hb i (hp.meets _ hz i hi)
  rw [again_zero] at hy
  have hl := (hp.scout.past h.head le_rfl).lives
  have ey : Ev (pos (met s.g) (γ t) v (y 0) = y) :=
    h.hit.mono fun e => by rw [pos, e.pos, tx_sp]
  have hd : dist t u ≲ dist y (repeatAt s j (γ u)) :=
    (cross plan.cd hl hp.transverse ht hn h.dir (hy.apply 0)).congr
      (.of_forall rfl) (filter_all _ => by rw [¡ey, ¡hj, again_zero])
  have hw : weight t u j ≲ dist t u := by
    apply smaller
    · exact .of_forall (by intro; unfold weight; split <;> positivity)
    · exact filter_all _ => by simp [¡hj, weight]
  have hm := (bounded (near_rad hy)).trans (smaller (.of_forall zero_le_one) hf)
  exact ((hw.trans hd).mul hm).congr (.of_forall rfl) (.of_forall (mul_comm ..))

end

lemma near_dome {B : Hy ℝ} (hb : Near atTop B) {v : Hy (V 3)} {y : Hy (V 4)}
    (hv : Ev (Dome y p B v)) : Near (𝓝 (dir p)) (dir v) :=
  near_nhds_iff.mpr ((smaller (.of_forall dist_nonneg) (hv.mono fun h => h.1.le)).trans_strict
    (near_zero_iff.mp (hb.map tendsto_inv_atTop_zero)))

/-- Working latitude between required scout-start and porch. -/
structure Span [SiteCore] (φ : Farm) (r α : ℝ) (s : Shell) : Prop where
  head : Header φ r s
  low : cut 0.182 ≤ α
  high : α < cut r

lemma span [SiteCore] {c : ℝ} (hs : Header φ r s) (hl : 0.182 ≤ c) (hr : c < r) :
    Span φ r (cut c) s := by
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) hl
  exact ⟨hs, cut_strictMonoOn.monotoneOn (by norm_num) hc hl,
    cut_strictMonoOn hc (hc.trans hr) hr⟩

def Covers (s : Shell) (R : Prop) (U : Set (V 4)) (x : V 4) (Z : Hy (Set (V 4))) :=
  ∀ w : Hy (V 4), Black s R U x w → Ev (w ∈ Z)

namespace Plan

variable [SiteCore] {α : ℝ} {B t : Hy ℝ} (plan : Plan r s R U γ I a)
  (hs : Span φ r α s) (hp : Dancer r s R U γ a p)
  (hb : Near atTop B) (ht : Near (𝓝 a) t)
include plan hs

section
include hp hb ht

lemma service [EnvelopeAPI] :
    Ev (Service r α s (rate φ.θ.S) (γ t) p B) := by
  have hx := ht.map plan.cd.continuousAt
  have he : Ev (γ t ∈ Sector.before 0.182) :=
    hx (Sector.isOpen_before.mem_nhds hp.scout.early)
  unfold Service
  refine ev_and.mpr ⟨he.mono fun h => h.1, ev_and.mpr ⟨he.mono fun h => h.2.trans_le hs.low, ?_⟩⟩
  pull_ev [v hv]
  exact (good hs.head hp.scout hs.head.coated.strong_const hx (near_dome hb hv)
    (hv.mono fun h => h.2) hb).mono fun h => h _ (cap_ok hs.head)

lemma safe [BeamAPI] (hw : Ev (w ∈ X)) {d : Hy (ℤ → ℝ)}
    (hm : ∀ (y : Hy (V 4)) (q : Hy (V 3)),
      Drift φ r s (γ a) p R s (γ t) y q (rate φ.θ.S) → ∀ j : Hy ℤ,
      d j * rad y ≲ toll (rate φ.θ.S) (γ t) (y 0) * dist y (repeatAt s j w)) :
    Ev (w ∈ Safe r s (rate φ.θ.S) (γ t) p B d) := by
  simp only [Safe, mem_ofPred_eq]
  refine ev_and.mpr ⟨hw, ?_⟩
  pull_ev [v hv y hy j]
  obtain ⟨q, hq, he⟩ := same_dir hp.scout.ne (near_dome hb hv) hy
  apply pay hb (.of_forall dist_nonneg)
  exact hm y q ⟨hs.head, hp.scout, hs.head.coated.strong_const, ht.map plan.cd.continuousAt,
    hq, he, rate_nn _, fun _ => rfl⟩ j

end

variable [BeamAPI] [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]

include ht in
lemma aperture {O : Hy (Set ℝ)} (hO : Ev (O ∈ 𝓝 t)) :
    ∃ Z : Hy (Set (V 4)), Covers s R U (γ a) Z ∧
      Ev (Probe.Aperture α s.p s.g (rate φ.θ.S) (γ t) (γ '' I) Z ∧
        ∀ u ∈ I, u ∉ O → γ u ∈ Z) := by
  obtain ⟨B, hb⟩ := exists_near (α := ℝ) atTop
  obtain ⟨p, hp⟩ := plan.choice
  have ho : Ev (∀ u ∈ I, γ u ∈ Safe r s (rate φ.θ.S) (γ t) p B (weight t u)) := by
    pull_ev [u hu]
    apply plan.safe hs hp hb ht (plan.dusk.mem hu)
    exact fun _ _ h _ => own_margin h hp plan ht hu
  have : Ev (∃ d ∈ Ioc 0 1, Metric.ball t d ⊆ O) := by
    refine hO.mono fun h => ?_
    obtain ⟨d, hd, hu⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨min d 1, ⟨lt_min hd zero_lt_one, min_le_right ..⟩,
      (Metric.ball_subset_ball (min_le_left ..)).trans hu⟩
  obtain ⟨d, hd⟩ := ev_exists.mp this
  refine ⟨Safe r s (rate φ.θ.S) (γ t) p B (fun _ => d), ?_, ?_⟩
  · intro w hw
    have : Ev (w ∈ Safe r s (rate φ.θ.S) (γ t) p B (fun _ => 1)) := by
      apply plan.safe hs hp hb ht hw.mem
      intro y q h j
      simpa using black_margin (j := j) h hp hw
    exact filter_all _ => safe_mono (fun _ => (¡hd).1.2) (¡this)
  · have hb' : Ev (0 < B) := hb (eventually_gt_atTop 0)
    have he := plan.service hs hp hb ht
    exact filter_all _ => by
      refine ⟨(¡he).aperture hs.high hp.scout.ne (¡hb') (¡ho) (¡hd).1, fun u hu hn =>
        safe_mono ?_ ((¡ho) u hu)⟩
      have : d ≤ dist t u := le_of_not_gt fun h => hn ((¡hd).2 (by
        simpa only [Metric.mem_ball, dist_comm u] using h))
      intro i
      dsimp only [weight]
      split
      · exact le_min (¡hd).1.2 this
      · exact (¡hd).1.2

lemma band {χ : Ch} {f : ℝ → V 4} (hf : place χ ∘ f = γ) (ha : I ∈ 𝓝 a)
    {protect : Hy (Set (V 4) → Prop)}
    (hz : ∀ Z : Hy (Set (V 4)), Covers s R U (γ a) Z → Ev (protect Z)) :
    Ev (Rank.Band α s.p s.g (rate φ.θ.S) χ I f protect) := by
  obtain ⟨b, hb⟩ := exists_near (𝓝[>] a)
  have hb' : Near (𝓝 a) b := hb.mono nhdsWithin_le_nhds
  have hn {t : Hy ℝ} (ht : Ev (t ∈ Ioo a b)) : Near (𝓝 a) t :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb'
      (ht.mono fun h => h.1.le) (ht.mono fun h => h.2.le)
  have hi : Ev (Ioo a b ⊆ I) := by
    change Ev (∀ t ∈ Ioo a b, t ∈ I)
    pull_ev [t ht]
    exact hn ht ha
  unfold Rank.Band
  refine ev_exists.mpr ⟨a, ev_exists.mpr ⟨b, ev_and.mpr ⟨hb self_mem_nhdsWithin,
    ev_and.mpr ⟨hi, ?_⟩⟩⟩⟩
  pull_ev [l t u ht hu]
  have ht' := hn (t := t) (filter_all _ => (¡hu) (uIoo_subset_uIcc_self (¡ht)))
  obtain ⟨Z, hc, he⟩ := plan.aperture hs ht' (O := uIoo l u)
    (ht.mono fun h => isOpen_Ioo.mem_nhds h)
  subst γ
  exact filter_all _ => ⟨Z, (¡he).1.mono (image_mono ((¡hu).trans (¡hi))) subset_rfl,
    (¡he).2, ¡(hz Z hc)⟩

end Plan

/-! ## Thin directions -/

section
variable {g : Met} {q : ℝ}

def roll (g : Met) (x : V 4) (y : ℝ × V 3) :=
  ((ray g (x 0) (sp x, y.2) y.1).1, rad y.2)

lemma roll_cd (h : Lives g (x 0) (sp x, p) q) :
    ContDiffAt ℝ 1 (roll g x) (q, p) := by
  have hf := cdComp (x := (q, p)) (contDiffAt_const.prodMk
    ((contDiffAt_const.prodMk contDiffAt_snd).prodMk contDiffAt_fst)) h.cd1
  have hp : p ≠ 0 := h.start.2
  have hd := cdComp (x := (q, p)) contDiffAt_snd (contDiffAt_rad (k := 1) hp)
  exact hf.fst.prodMk hd

lemma roll_inj (h : Lives g (x 0) (sp x, p) q)
    (hl : Geometry.Lens g (x 0) (sp x, p) q) :
    Function.Injective (fderiv ℝ (fun p => roll g x (q, p)) p) := by
  have hp : p ≠ 0 := h.start.2
  have hr : DifferentiableAt ℝ (fun e => ray g (x 0) e q) (sp x, p) :=
    (cdComp (x := (sp x, p)) (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
      h.cd1).differentiableAt one_ne_zero
  have hd := (hr.hasFDerivAt.comp p ((hasFDerivAt_const (sp x) p).prodMk
    (hasFDerivAt_id p))).fst.prodMk
      (((contDiffAt_rad (k := 1) hp).differentiableAt one_ne_zero).hasFDerivAt)
  change HasFDerivAt (fun p => roll g x (q, p)) _ _ at hd
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  refine hl v ?_ (congrArg Prod.fst hv)
  have he : fderiv ℝ rad p v = 0 := congrArg Prod.snd hv
  simpa [fderiv_rad hp, dir, smul_dotProduct, (rad_pos_iff.mpr hp).ne'] using he

lemma thin_roll (hu : HNull 2 U) (g : Met) (x : V 4) :
    HNull 3 {p | ∃ q, Lives g (x 0) (sp x, p) q ∧ Geometry.Lens g (x 0) (sp x, p) q ∧
      pos g x p q ∈ U} := by
  let A := {y : ℝ × V 3 | Lives g (x 0) (sp x, y.2) y.1 ∧
    Geometry.Lens g (x 0) (sp x, y.2) y.1 ∧ pos g x y.2 y.1 ∈ U}
  let D (z : V 4 × ℝ) := (z.1 0, sp z.1, z.2)
  have hd : Differentiable ℝ D := by unfold D sp; fun_prop
  have hi : HNull 3 ((fun y => (y.1, roll g x y)) '' A) := by
    apply (hu.prod_real.image hd.differentiableOn).mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(pos g x y.2 y.1, rad y.2), ⟨hy.2.2, trivial⟩, by simp [D, roll, pos]⟩
  have ha := null_pre hi fun y hy => ⟨contDiffAt_fst.prodMk (roll_cd hy.1),
    inj_split ((roll_cd hy.1).differentiableAt one_ne_zero) (roll_inj hy.1 hy.2.1)⟩
  apply (ha.image differentiable_snd.differentiableOn).mono
  rintro p ⟨q, h⟩
  exact ⟨(q, p), h, rfl⟩

end

lemma thin_parallel (r : ℝ) (s : Shell) (R : Prop) (hd : deriv γ a ≠ 0) :
    HNull 3 {p | Scout r s (γ a) p R ∧ ¬ Transverse (met s.g) γ a p} := by
  apply thin_single_dir
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩
  obtain ⟨_, -, ht, -⟩ := hp.exit
  have hs : Sliced (met s.g (γ a)) := by simpa using ht.lives.start.1.sliced
  apply (vel_eq_iff hs hp.ne hq.ne).mp
  simp only [Transverse, not_not] at hp' hq'
  have hn : deriv γ a 0 ≠ 0 := by intro he; rw [he, zero_smul] at hp'; exact hd hp'
  simpa [tang] using congrArg sp (smul_right_injective _ hn (hp'.symm.trans hq'))

lemma thin_repeat (hu : HNull 2 U) (s : Shell) :
    HNull 2 (⋃ i, repeatAt s i '' U) := by
  refine .iUnion fun i => hu.image ?_
  unfold repeatAt dy
  apply Differentiable.differentiableOn; fun_prop

def ClearLens (r : ℝ) (s : Shell) (x : V 4) (p : V 3) :=
  ∀ t, Through (met s.g) (Sector.stage r) (x 0) (sp x, p) t → t ≠ x 0 →
  Geometry.Lens (met s.g) (x 0) (sp x, p) t

lemma dance (hu : HNull 2 U) (hd : deriv γ a ≠ 0)
    (hp : ∀ᶠ q in 𝓝 p, Scout r s (γ a) q R ∧ ClearLens r s (γ a) q) :
    ∃ q, Dancer r s R U γ a q := by
  have hn := (thin_parallel r s R hd).union
    (thin_roll (thin_repeat hu s) (met s.g) (γ a))
  obtain ⟨q, hq, hs, hl⟩ := ((avoid_thin hn p).and_eventually hp).exists
  refine ⟨q, hs, by_contra fun he => hq (.inl ⟨hs, he⟩), fun z hz i hi => ?_⟩
  have hy := hi.pos
  have he : repeatAt s i z 0 = γ a 0 := by
    by_contra ht
    apply hq
    right
    have ht' : pos (met s.g) (γ a) q (repeatAt s i z 0) = repeatAt s i z := by
      rw [pos, hy, tx_sp]
    exact ⟨_, hi.through.lives, hl _ hi.through ht,
      mem_iUnion.mpr ⟨i, z, hz, ht'.symm⟩⟩
  rw [he, ray_self] at hy
  change sp (γ a) = _ at hy
  exact (tx_sp _).symm.trans (by rw [hy, ← he, tx_sp])

lemma port_dance [SiteCore] [BeamAPI] [Sheet.LabelAPI]
    (hs : Header φ r s) (hu : HNull 2 U) (hd : deriv γ a ≠ 0)
    (hx : γ a = ofI z) (hz : Port φ s z) :
    ∃ p, Dancer r s True U γ a p := by
  obtain ⟨p, hp⟩ := hs.beams.port_beam hz
  have hb : ∀ᶠ q in 𝓝 p, Cal.Beam φ s z q :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hs.beams.beam_nhds hp)).mono
      fun _ h => h hz.1.le
  apply dance (p := p) hu hd
  rw [hx]
  exact hb.mono fun _ h => ⟨beam_scout hs h, fun _ => (hs.beams.visionX h.sight).lens⟩

lemma pin_dance [SiteCore] [HeaderFace] [Sector.API] [EnvelopeAPI]
    (hs : Header φ r s) (hu : HNull 2 U) (hd : deriv γ a ≠ 0)
    (hx : γ a ∈ Sector.zone φ.locus) :
    ∃ p, Dancer r s False U γ a p := by
  have he : γ a ∈ Sector.before 0.182 :=
    Sector.tube_before (rho := 0.171) (by norm_num) (by norm_num)
      ⟨hx.1, (hs.farm.sector.band _ hx.2).2⟩
  obtain ⟨t, p, hp⟩ := hs.front.pin_f _ hx
  apply dance (p := p) hu hd
  have ha : Sector.AboveTube s.sheet := fun b v =>
    le_trans (by norm_num) (hs.front.band b v).1.le
  have hq : ∀ᶠ q in 𝓝 p, Sector.Probe φ.rho r s.f s.sheet s.fi t (γ a 0) (sp (γ a), q) := by
    have ho := Sector.probe_open hs.farm.rho_lt hs.porch_gate_f hs.base_f hs.arena_f ha
    exact (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id)))
      (ho.mem_nhds (x := (t, γ a 0, sp (γ a), p)) hp)
  filter_upwards [hq] with q h
  have hl := (Sector.API.probe_congr h hs.porch_gate_f hs.base_f hs.arena_f
    hs.porch_gate hs.porch_stage_eq).1
  exact ⟨scout_sails he (by simpa using EnvelopeAPI.sails_probe hs hl), fun _ ht hn => hl.lens hn ht⟩

/-! ## Basic bands -/

structure Swift (γ : ℝ → V 4) (a : ℝ) : Prop where
  cd : ContDiffAt ℝ 1 γ a
  speed : deriv γ a ≠ 0

lemma thin_image (h : ∀ b ∈ I, Swift γ b) : HNull 2 (γ '' I) :=
  (thin_line I).image fun b hb =>
    ((h b hb).cd.differentiableAt one_ne_zero).differentiableWithinAt

lemma swift_place (χ : Ch) (hc : ContDiffAt ℝ 1 γ a) (ht : ∀ t, γ t 0 = t) :
    Swift (place χ ∘ γ) a := by
  have hd := ((contDiff_place χ).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).contDiffAt.comp a hc
  refine ⟨hd, fun he => ?_⟩
  have hj : DifferentiableAt ℝ (fun y => coords χ y 0) ((place χ ∘ γ) a) :=
    (differentiableAt_pi.mp ((contDiffAt_coords (place_mem χ (γ a))).differentiableAt
      (by simp))) 0
  have hp := (hd.differentiableAt one_ne_zero).hasDerivAt
  rw [he] at hp
  have hz := hj.hasFDerivAt.comp_hasDerivAt a hp
  simp only [Function.comp_def, coords_place, ht, map_zero] at hz
  exact one_ne_zero ((hasDerivAt_id' a).unique hz)

lemma cd_event {g : Met} {b : ℝ} {e : Phase} (hl : Lives g b e a) :
    ContDiffAt ℝ 1 (event g b e) a :=
  cdComp (x := a) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    hl.cd1_event

lemma period_solo {P a b : ℝ} (ha : a ∈ Ioo 0 P) (hb : b ∈ Icc 0 P)
    (i : ℤ) (he : a = b - i * P) : b = a ∧ i = 0 := by
  have hp := ha.1.trans ha.2
  have il : (-1 : ℝ) < i := (mul_lt_mul_iff_left₀ hp).mp (by linarith [ha.2, hb.1])
  have ir : (i : ℝ) < 1 := (mul_lt_mul_iff_left₀ hp).mp (by linarith [ha.1, hb.2])
  norm_cast at il ir
  have : i = 0 := by omega
  subst i
  exact ⟨by simpa using he.symm, rfl⟩

lemma inside_period {P : ℝ} (hp : 0 < P) : ∃ a ∈ Ioo 0 P, Icc 0 P ∈ 𝓝 a := by
  obtain ⟨a, ha, hb⟩ := exists_between hp
  exact ⟨a, ⟨ha, hb⟩, Icc_mem_nhds ha hb⟩

def post (s : Shell) (e : Phase) := ofE ∘ event s.e 0 e

structure Posture (φ : Farm) (s : Shell) (e : Phase) : Prop where
  live : Lives s.e 0 e s.P
  locus : ∀ b ∈ Icc 0 s.P, (ray s.e 0 e b).1 ∈ φ.locus

namespace Posture
variable {e : Phase} (h : Posture φ s e)
include h

lemma swift (ha : a ∈ Icc 0 s.P) : Swift (post s e) a :=
  swift_place .e (cd_event (h.live.sub (mem_uIcc_of_le ha.1 ha.2))) (fun _ => tx_zero ..)

lemma thin : HNull 2 (post s e '' Icc 0 s.P) :=
  thin_image fun _ => h.swift

lemma zone (ha : a ∈ Icc 0 s.P) (i : ℤ) :
    repeatAt s i (post s e a) ∈ Sector.zone φ.locus := by
  unfold post
  rw [Function.comp_apply, event, again_E]
  refine ⟨ofE_mem _, ?_⟩
  rw [mem_ofPred, ofE, toI_ofI, World.switch_tx, sp_tx]
  exact h.locus a ha

lemma zone_here (ha : a ∈ Icc 0 s.P) : post s e a ∈ Sector.zone φ.locus := by
  simpa only [again_zero] using h.zone ha 0

lemma apart (hx : x ∉ Sector.zone φ.locus) (ha : a ∈ Icc 0 s.P) :
    Apart s x (post s e a) := fun i he => hx (he.symm ▸ h.zone ha i)

variable [SiteCore] [HeaderFace]

lemma dusk (hs : Header φ r s) (hu : post s e '' Icc 0 s.P ⊆ U) :
    Dusk s R U x (post s e) (Icc 0 s.P) := by
  apply dusk_compact isCompact_Icc (image_subset_iff.mp hu)
  intro a ha _ _ hn
  have hz := h.zone_here ha
  refine band_rock (.of_forall hs) (hn.map (h.swift ha).cd.continuousAt) hz.1 ?_
  exact fun hi => (not_le_of_gt (by norm_num)) ((hs.farm.sector.band _ hz.2).1.trans hi.2)

lemma cover (hs : Header φ r s) (hu : post s e '' Icc 0 s.P ⊆ U)
    (hx : x ∉ Sector.zone φ.locus) {Z : Hy (Set (V 4))} (hz : Covers s R U x Z) :
    Ev (∀ t ∈ Icc 0 s.P, post s e t ∈ Z) := by
  pull_ev [t ht]
  exact hz _ ((h.dusk hs hu).black (fun _ => h.apart hx) ht)

lemma plan [Sector.API] [EnvelopeAPI] (hs : Header φ r s) (ha : a ∈ Ioo 0 s.P) :
    Plan r s False (post s e '' Icc 0 s.P) (post s e) (Icc 0 s.P) a := by
  have ha' := Ioo_subset_Icc_self ha
  refine ⟨(h.swift ha').cd, h.dusk hs subset_rfl, ?_,
    pin_dance hs h.thin (h.swift ha').speed (h.zone_here ha')⟩
  intro b hb i he
  have he' : a = b - ((-i : ℤ) : ℝ) * s.P := by
    simpa [post, event, again_E] using congrArg (fun y => toE y 0) he
  simpa using period_solo ha hb (-i) he'

end Posture

/-- Patch to protect in pin mode only. -/
def pinPatch (P : Prop) (s : Shell) (e : Phase) :=
  {x | P ∧ x ∈ post s e '' Icc 0 s.P}

lemma pinPatch_thin {P : Prop} {e : Phase} (h : P → Posture φ s e) :
    HNull 2 (pinPatch P s e) := by
  by_cases hp : P
  · rw [show pinPatch P s e = post s e '' Icc 0 s.P by ext; simp [pinPatch, hp]]
    exact (h hp).thin
  · simpa [pinPatch, hp] using (HNull.empty : HNull 2 (∅ : Set (V 4)))

lemma pinPatch_cover [SiteCore] [HeaderFace] {P : Prop} {e : Phase} (h : P → Posture φ s e)
    (hs : Header φ r s) (hu : pinPatch P s e ⊆ U)
    (hx : x ∉ Sector.zone φ.locus) {Z : Hy (Set (V 4))} (hz : Covers s R U x Z) :
    Ev (P → ∀ t ∈ Icc 0 s.P, post s e t ∈ Z) := by
  refine ev_imp.mpr fun hp => ?_
  exact (h (ev_const.mp hp)).cover hs (fun _ hz => hu ⟨ev_const.mp hp, hz⟩) hx hz

section
variable [SiteCore] [BeamAPI] [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]

lemma pin {α : ℝ} (hs : Span φ r α s) {e : Phase} (h : Posture φ s e) :
    Rank.PinClear α s.p s.g (rate φ.θ.S) s.P e := by
  obtain ⟨a, ha, hi⟩ := inside_period hs.head.P_pos
  apply ev_const.mp
  unfold Rank.PinClear
  exact (h.plan hs.head ha).band hs rfl hi (fun _ _ => .of_forall trivial)

end

section
variable [SiteCore] [HeaderFace] (hs : Header φ r s)
include hs

lemma redAt_eq : Frame.point s.i (s.red 0) = redAt s := by
  ext t
  simp [Frame.point, red_ray hs, redAt]

lemma beacon_swift (a : ℝ) : Swift (beacon s) a := by
  have hc : ContDiffAt ℝ 1 (redAt s) a := by
    rw [← redAt_eq hs]
    exact cd_event (hs.lives_red 0 a)
  exact swift_place .i hc (fun _ => tx_zero ..)

lemma off_zone (hz : rad (sp z) < 0.169) : ofI z ∉ Sector.zone φ.locus := by
  intro h
  have hh := (hs.farm.sector.band _ h.2).1
  rw [toI_ofI] at hh
  exact hz.not_ge hh

lemma beacon_zone (a : ℝ) : beacon s a ∉ Sector.zone φ.locus := by
  apply off_zone hs
  rw [redAt, sp_tx]
  exact (band_red hs a).2.trans (by norm_num)

lemma beacon_apart (hz : s.sheet.gap z ≠ 0) (a : ℝ) : Apart s (ofI z) (beacon s a) := by
  intro i he
  rw [beacon_shift hs, beacon] at he
  replace he := congrArg toI he
  rw [toI_ofI, toI_ofI] at he
  exact hz (by rw [he]; exact red_gap hs _)

variable [HeaderStrong]

omit [HeaderFace] in
lemma beacon_dusk (hu : beacon s '' Icc 0 s.P ⊆ U) :
    Dusk s True U x (beacon s) (Icc 0 s.P) :=
  dusk_compact isCompact_Icc (image_subset_iff.mp hu) (fun _ _ _ _ =>
    red_rock hs hs.coated.strong_const)

lemma beacon_cover (hu : beacon s '' Icc 0 s.P ⊆ U) (hz : s.sheet.gap z ≠ 0)
    {Z : Hy (Set (V 4))} (hc : Covers s True U (ofI z) Z) :
    Ev (∀ t ∈ Icc 0 s.P, beacon s t ∈ Z) := by
  pull_ev [t ht]
  exact hc _ ((beacon_dusk hs hu).black (fun a _ => beacon_apart hs hz a) ht)

variable [BeamAPI] [DiskPastAPI] [ChangeAPI] [Sheet.LabelAPI] [EnvelopeAPI]

lemma beacon_plan {e : Phase} {P : Prop} (h : P → Posture φ s e) {S : Safety} (hv : S.Valid φ s)
    (ha : a ∈ Ioo 0 s.P) :
    Plan r s True (beacon s '' Icc 0 s.P ∪ pinPatch P s e)
      (beacon s) (Icc 0 s.P) a := by
  refine ⟨(beacon_swift hs a).cd, beacon_dusk hs subset_union_left, ?_, ?_⟩
  · intro b hb i he
    rw [beacon_shift hs] at he
    exact period_solo ha hb i (by simpa [beacon, redAt] using congrArg (fun x => toI x 0) he)
  · obtain ⟨p, hp, hs', -, hb, hz⟩ :=
      red_scout hs hv a (thin_parallel r s True (beacon_swift hs a).speed)
    refine ⟨p, hs', by_contra fun he => hp ⟨hs', he⟩, ?_⟩
    rintro _ (⟨b, -, rfl⟩|⟨hP, b, he, rfl⟩) i hi
    · rw [beacon_shift hs] at hi ⊢
      rw [hb _ hi]
    · exact (hz _ ((h hP).zone he i) hi).elim

end

lemma beacon_band [SiteCore] [BeamAPI] [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]
    {α : ℝ} (hs : Span φ r α s) {e : Phase} {P : Prop} (h : P → Posture φ s e)
    {S : Safety} (hv : S.Valid φ s) :
    Rank.Band α s.p s.g (rate φ.θ.S) .i (Icc 0 s.P) (redAt s)
      (fun Z => P → ∀ t ∈ Icc 0 s.P, post s e t ∈ Z) := by
  obtain ⟨a, ha, hi⟩ := inside_period hs.head.P_pos
  apply ev_const.mp
  apply (beacon_plan hs.head h hv ha).band hs rfl hi
  exact fun _ => pinPatch_cover h hs.head subset_union_right (beacon_zone hs.head a)

lemma echo_data {b : ℝ} {v w : V 3} {i : ℤ}
    (h : ofI (tx a v) = repeatAt s i (ofI (tx b w))) :
    b = a + i * s.P ∧ v = w := by
  rw [again_I] at h
  replace h := congrArg toI h
  rw [toI_ofI, toI_ofI] at h
  have e : a = b - i * s.P := by simpa using congrFun h 0
  exact ⟨by rw [e, sub_add_cancel], by simpa using congrArg sp h⟩

section
variable [SiteCore] [HeaderFace] (hs : Header φ r s)
include hs

lemma port_far (hp : Port φ s z) : rad (sp z) < 0.0995 :=
  hp.1.trans (hs.farm.sector.small.trans (by norm_num))

lemma port_zone (hp : Port φ s z) : ofI z ∉ Sector.zone φ.locus :=
  off_zone hs ((port_far hs hp).trans (by norm_num))

lemma port_gap (hp : Port φ s z) : s.sheet.gap z ≠ 0 :=
  fun he => (port_far hs hp).not_gt (band_gap hs he).1

lemma port_rock (hp : Port φ s z) (hw : Near (𝓝 (ofI z)) w) :
    Rock s True (ofI z) w := by
  apply band_rock (.of_forall hs) hw (ofI_mem _)
  rw [toI_ofI]
  exact fun h => (port_far hs hp).not_ge h.1

end

lemma port_aperture [SiteCore] [BeamAPI] [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]
    {α : ℝ} (hs : Span φ r α s)
    (hu : HNull 2 U) (hz : ofI z ∈ U) (hp : Port φ s z) :
    ∃ Z : Hy (Set (V 4)), Covers s True U (ofI z) Z ∧
      Ev (Probe.Aperture α s.p s.g (rate φ.θ.S) (ofI z) {ofI z} Z) := by
  let γ t := ofI (tx t (sp z))
  have hv : Swift γ (z 0) :=
    swift_place .i (contDiffAt_id.tx contDiffAt_const) (fun _ => tx_zero ..)
  have he : γ (z 0) = ofI z := by simp [γ]
  have plan : Plan r s True U γ {z 0} (z 0) := by
    refine ⟨hv.cd, dusk_compact isCompact_singleton ?_ ?_, ?_,
      port_dance hs.head hu hv.speed he hp⟩
    · rintro _ rfl
      rwa [he]
    · rintro _ rfl u - hn
      have hw := hn.map hv.cd.continuousAt
      rw [he] at hw ⊢
      exact port_rock hs.head hp hw
    · rintro _ rfl i hi
      exact ⟨rfl, by simpa [hs.head.P_pos.ne'] using (echo_data hi).1⟩
  obtain ⟨Z, hc, ha⟩ := plan.aperture hs (Near.const _) (O := univ) (.of_forall univ_mem)
  rw [← he]
  refine ⟨Z, hc, ha.mono fun h => ?_⟩
  simpa using h.1

end

section
open _root_.Set _root_.Filter Cal Bichar Cyl Geometry Flight Ultra Hb Code
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Applying to DAG clearances -/

section
variable {q : Hb.Program} {x y : Socket} {a : ℝ}

lemma mem_half :
    a ∈ q.half x ↔ signed x.side (q.time x.cord) ≤ signed x.side a := by
  simp only [Hb.Program.half, mem_ofPred]
  cases x.side <;> simp [signed]

lemma close_half : IsClosed (q.half x) := by
  simp only [Hb.Program.half]
  apply isClosed_le continuous_const
  cases x.side <;> unfold signed <;> dsimp <;> fun_prop

lemma limit_half : ∀ᶠ a in x.side.limit, q.half x ∈ 𝓝 a := by
  filter_upwards [show ∀ᶠ a in x.side.limit, signed x.side (q.time x.cord) < signed x.side a by
    cases x.side
    · exact eventually_gt_atTop _
    · exact (eventually_lt_atBot _).mono fun _ ha => neg_lt_neg ha] with a ha
  have hc : Continuous (signed x.side) := by cases x.side <;> exact (by unfold signed; dsimp; fun_prop)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ha)] with b hb
  exact mem_half.mpr hb.le

lemma socket_unique (hx : a ∈ q.half x) (hy : a ∈ q.half y)
    (hne : a ≠ q.time x.cord) (he : x.cord = y.cord) : x = y := by
  rw [mem_half] at hx hy
  rw [← he] at hy
  have hs : x.side = y.side := by
    revert hx hy
    cases x.side <;> cases y.side <;> try exact fun _ _ => rfl
    · exact fun h h' => (hne ((neg_le_neg_iff.mp h').antisymm h)).elim
    · exact fun h h' => (hne ((neg_le_neg_iff.mp h).antisymm h')).elim
  clear hx hy hne
  cases x <;> cases y <;> simp_all

end

lemma logic_eq [MarkAPI] {j : Job} {q : Program} {g : Met}
    (hm : IsMarked j g q) (k) (hk : k ∈ j.c.emitters) :
    logicEvent q.knob k = q.event (outCord k) := by
  obtain ⟨z, r, hr, he⟩ := hm.realized
  obtain ⟨hg, hn⟩ := j.c.mem_emitters.mp hk
  have hw : outCord k ∈ j.c.cords := by simpa [outCord]
  rw [← MarkAPI.event hr.toValid.basic he hw]
  change _ = gateAt _ _ _ k
  rw [gateAt, ite_eq_right hn]
  symm
  exact congrArg₂ tx (he.compatible _ (j.mem_keys.mpr (.inr hg)) not_false)
    (funext fun i => he.compatible _ (j.mem_keys.mpr (.inr hk)) not_false)

structure Pool [SiteCore] where
  φ : Farm
  r : ℝ
  α : ℝ
  s : Shell
  e : Bichar.Phase
  j : Job
  q : Program
  hp : j.P = s.P
  span : Span φ r α s
  pst : j.pinned = true → Posture φ s e
  geo : MarkedGeo j.c s.P Sector.R s.i s.sheet s.src s.sink q
  gate : ∀ k ∈ j.c.emitters, logicEvent q.knob k = q.event (outCord k)
  port : ∀ n ∈ j.c.nodes, ∃ a, Port φ s (q.bridgePoint s.i n a)
  logic : j.tier = .top → ∀ k ∈ j.c.emitters, Port φ s (q.event (outCord k))
  safety : j.tier = .top → ∃ S : Safety, S.Valid φ s

namespace Pool
variable [SiteCore] (d : Pool) {x y : Socket} {n m : Node} {k l : Gate} {a b : ℝ}

def lap := Icc 0 d.s.P
def bar (n : Node) := d.q.bridgePoint d.s.i n
def truss (n : Node) := ofI ∘ d.bar n
def spur (x : Socket) := d.q.point d.s.i x.cord
def flank (x : Socket) := ofI ∘ d.spur x
def valve (k : Gate) := logicEvent d.q.knob k

lemma cord (hx : x ∈ d.j.c.sockets) : x.cord ∈ d.j.c.cords :=
  d.j.c.mem_sockets.mp hx

lemma node (hx : x ∈ d.j.c.sockets) : x.bridge d.j.c ∈ d.j.c.nodes :=
  d.geo.valid.socket_bridge hx

lemma cd_bar [EndAPI] (hn : n ∈ d.j.c.nodes) (a) : ContDiffAt ℝ 1 (d.bar n) a :=
  cd_event ((d.geo.dag.closedRay hn).complete a)

lemma truss_swift [EndAPI] (hn : n ∈ d.j.c.nodes) (a) : Swift (d.truss n) a :=
  swift_place .i (d.cd_bar hn a) fun _ => by rfl

lemma live (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x) :
    d.q.followsTo d.s.i x.cord a :=
  (d.geo.marks.socket _ hx).lives a (mem_half.mp ha)

lemma cd_spur (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x) :
    ContDiffAt ℝ 1 (d.spur x) a := cd_event (d.live hx ha)

lemma flank_swift (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x) : Swift (d.flank x) a :=
  swift_place .i (d.cd_spur hx ha) fun _ => by rfl

/-- Calendar of physical points occurring in the DAG probe
requirements (before echoes and bridge thickening). Truss = bridge;
flank = socket half. Valve = logic metric point, on a flank. -/
def U :=
  (pinPatch (d.j.pinned = true) d.s d.e ∪ beacon d.s '' d.lap) ∪
    ((⋃ n : ↥d.j.c.nodes, d.truss n '' d.lap) ∪
      ⋃ x : ↥d.j.c.sockets, d.flank x '' d.q.half x)

lemma thin [EndAPI] [HeaderFace] : HNull 2 d.U := by
  refine HNull.union ((pinPatch_thin d.pst).union (thin_image (fun a _ => beacon_swift d.span.head a)))
    (HNull.union (.iUnion fun n => ?_) (.iUnion fun x => ?_))
  · exact thin_image fun a _ => d.truss_swift n.2 a
  · exact thin_image fun _ => d.flank_swift x.2

lemma mem_truss (hn : n ∈ d.j.c.nodes) (ha : a ∈ d.lap) : d.truss n a ∈ d.U :=
  .inr (.inl (mem_iUnion.mpr ⟨⟨n, hn⟩, a, ha, rfl⟩))

lemma mem_flank (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x) : d.flank x a ∈ d.U :=
  .inr (.inr (mem_iUnion.mpr ⟨⟨x, hx⟩, a, ha, rfl⟩))

/-! ### Privacy consequences -/

def bx (n : Node) (a : ℝ) := (pRay d.s.i 0 (d.q.bridge n) a).1

lemma bar_eq (n a) : d.bar n a = tx a (d.bx n a) := rfl

lemma spur_eq (x a) : d.spur x a = tx a (d.q.along d.s.i x.cord a).1 := rfl

lemma truss_eq (n a) : d.truss n a = ofI (tx a (d.bx n a)) := rfl

lemma flank_eq (x a) : d.flank x a = ofI (tx a (d.q.along d.s.i x.cord a).1) := rfl

lemma bx_per [EndAPI] (hn : n ∈ d.j.c.nodes) (a) (i : ℤ) :
    d.bx n (a + i*d.s.P) = d.bx n a :=
  congrArg Prod.fst (((d.geo.dag.closedRay hn).periodic_pRay.int_mul i) a)

abbrev Private (a : ℝ) := d.q.Private d.j.c d.s.P d.s.i a

lemma truss_meet (hn : n ∈ d.j.c.nodes) (ha : a ∈ Ioo 0 d.s.P) (hp : d.Private a)
    (hm : m ∈ d.j.c.nodes) (hb : b ∈ d.lap) {i}
    (he : d.truss n a = repeatAt d.s i (d.truss m b)) :
    m = n ∧ b = a ∧ i = 0 := by
  rw [truss_eq, truss_eq] at he
  obtain ⟨ht, hx⟩ := echo_data he
  obtain ⟨rfl, rfl⟩ := period_solo ha hb i (eq_sub_of_add_eq ht.symm)
  exact ⟨hp.bridge hm hn hx.symm, rfl, rfl⟩

lemma flank_meet (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x) (hp : d.Private a)
    (hy : y ∈ d.j.c.sockets) (hb : b ∈ d.q.half y) {i}
    (he : d.flank x a = repeatAt d.s i (d.flank y b)) :
    y = x ∧ b = a ∧ i = 0 := by
  rw [flank_eq, flank_eq] at he
  obtain ⟨rfl, hv⟩ := echo_data he
  obtain ⟨hw, rfl⟩ := hp.cord (d.cord hx) (d.cord hy) (d.live hx ha) (d.live hy hb) hv
  simp only [Int.cast_zero, zero_mul, add_zero] at hb ⊢
  exact ⟨(socket_unique ha hb (by simpa using hp.time (d.cord hx) 0) hw).symm, trivial, trivial⟩

lemma flank_truss [EndAPI] (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x) (hp : d.Private a)
    (hn : n ∈ d.j.c.nodes) (b) : Apart d.s (d.flank x a) (d.truss n b) := by
  intro i he
  rw [flank_eq, truss_eq] at he
  obtain ⟨rfl, hv⟩ := echo_data he
  rw [d.bx_per hn] at hv
  exact hp.cord_bridge (d.cord hx) hn (d.live hx ha) hv

def outlet (k : Gate) := Socket.arm (.away k)

lemma out (hk : k ∈ d.j.c.emitters) : outlet k ∈ d.j.c.sockets := by simpa [outlet]

lemma zero (x : Socket) : d.q.time x.cord ∈ d.q.half x := mem_half.mpr le_rfl

lemma valve_private (hp : d.Private a) (v) (hk : k ∈ d.j.c.emitters) :
    Apart d.s (ofI (tx a v)) (ofI (d.valve k)) := by
  intro i he
  rw [valve, d.gate k hk, Program.event] at he
  exact hp.time (d.cord (d.out hk)) i (echo_data he).1.symm

lemma initial [DAGAPI] (hx : x ∈ d.j.c.sockets) :
    d.spur x (d.q.time x.cord) = d.q.event x.cord := by
  rw [spur_eq, (d.geo.cord (d.cord hx)).self]; rfl

lemma valve_eq [DAGAPI] (hk : k ∈ d.j.c.emitters) :
    ofI (d.valve k) = d.flank (outlet k) (d.q.time (outlet k).cord) :=
  congrArg _ ((d.gate k hk).trans (d.initial (d.out hk)).symm)

lemma valve_meet [DAGAPI] (hk : k ∈ d.j.c.emitters) (hl : l ∈ d.j.c.emitters)
    (hn : k ≠ l) : Apart d.s (ofI (d.valve k)) (ofI (d.valve l)) := by
  intro i he
  let t : Terminal := ⟨k, 0⟩
  have ht : t ∈ d.j.c.terms := d.j.c.mem_terms.mpr (d.j.c.mem_emitters.mp hk).1
  have hi := d.j.c.into_mem_arms.mpr ht
  have hx : Socket.arm (.into t) ∈ d.j.c.sockets := d.j.c.arm_mem_sockets.mpr hi
  have eq : ofI (d.valve k) = d.flank (.arm (.into t)) (d.q.time (inCord t)) :=
    congrArg _ (by
      rw [valve, d.gate k hk]
      exact (d.geo.marks.gate _ (d.j.c.away_mem_arms.mpr hk) _ hi rfl).trans (d.initial hx).symm)
  rw [eq, d.valve_eq hl, flank_eq, flank_eq] at he
  obtain ⟨he, hv⟩ := echo_data he
  rw [he] at hv
  exact hn (d.geo.isolated_gate t ht l hl i (d.q.time (inCord t)) (d.live hx (d.zero _))
    (by rw [← he]; exact d.live (d.out hl) (d.zero _)) hv).1

/-! ### Finding private events in port -/

lemma time_shift (e : End) (a : ℝ) :
    Tendsto (fun i : ℤ => a + i*d.s.P) e.towards e.limit := by
  have hb : Tendsto ((↑) : ℤ → ℝ) atBot atBot := by
    rw [← tendsto_neg_atTop_iff]
    simpa only [Function.comp_def, Int.cast_neg] using
      (tendsto_intCast_atTop_atTop (R := ℝ)).comp tendsto_neg_atBot_atTop
  have hp := d.geo.dag.pos
  cases e
  · exact tendsto_atTop_add_const_left _ _ (tendsto_intCast_atTop_atTop.atTop_mul_const hp)
  · exact tendsto_atBot_add_const_left _ _ (hb.atBot_mul_const hp)

lemma reduced (a) : ∃ i : ℤ, a + i*d.s.P ∈ d.lap := by
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico d.geo.dag.pos a 0).exists
  rw [zsmul_eq_mul, zero_add] at hi
  exact ⟨i, Ico_subset_Icc_self hi⟩

lemma shift [BeamAPI] {v} (h : Port d.φ d.s (tx a v)) (i : ℤ) :
    Port d.φ d.s (tx (a + i*d.s.P) v) := by
  simpa only [← tx_add, add_zero] using (d.span.head.beams.port_shift i).mpr h

lemma choose [BeamAPI] [DAGAPI] [EndAPI] {U : Set ℝ} (ho : IsOpen U)
    (ha : a ∈ closure U) {f : ℝ → V 4}
    (hc : ContDiffAt ℝ 1 f a) (hp : Port d.φ d.s (f a)) :
    ∃ b ∈ U, d.Private b ∧ Port d.φ d.s (f b) := by
  obtain ⟨W, hsub, hW, hwa⟩ :=
    mem_nhds_iff.mp (hc.continuousAt.eventually (d.span.head.beams.port_nhds hp))
  obtain ⟨b, hb, hbw, hbu⟩ := d.geo.dense_private.exists_mem_open (hW.inter ho)
    (mem_closure_iff_nhds.mp ha W (hW.mem_nhds hwa))
  exact ⟨b, hbu, hb, hsub hbw⟩

lemma choose_truss [BeamAPI] [DAGAPI] [EndAPI] (hn : n ∈ d.j.c.nodes) :
    ∃ a ∈ Ioo 0 d.s.P, d.Private a ∧ Port d.φ d.s (d.bar n a) := by
  obtain ⟨a, ha⟩ := d.port n hn
  obtain ⟨i, hi⟩ := d.reduced a
  refine d.choose isOpen_Ioo (a := a+i*d.s.P) ?_ (d.cd_bar hn _) ?_
  · rw [closure_Ioo d.geo.dag.pos.ne]
    exact hi
  · rw [bar_eq, d.bx_per hn]
    exact d.shift ha i

lemma choose_flank [BeamAPI] [DAGAPI] [EndAPI] (hx : x ∈ d.j.c.sockets) :
    ∃ a ∈ interior (d.q.half x), d.Private a ∧ Port d.φ d.s (d.spur x a) := by
  have hn := d.node hx
  obtain ⟨a, ha⟩ := d.port _ hn
  let v t := (d.q.along d.s.i x.cord t).1
  have hv : Tendsto (fun i : ℤ => v (a+i*d.s.P)) x.side.towards
      (𝓝 (d.bx (x.bridge d.j.c) a)) :=
    (((d.geo.dag.closedRay hn).endsAt_sample a).mp (d.geo.marks.socket _ hx).toEndsAt).2.fst_nhds
  have he : ∀ᶠ i : ℤ in x.side.towards, Port d.φ d.s (tx a (v (a+i*d.s.P))) := by
    have ht : Continuous (tx a : V 3 → V 4) := continuous_const.tx continuous_id
    exact ((ht.tendsto _).comp hv).eventually (d.span.head.beams.port_nhds ha)
  have : x.side.towards.NeBot := by cases x.side <;> unfold End.towards <;> infer_instance
  obtain ⟨i, hi, hh⟩ := (he.and ((d.time_shift x.side a).eventually
    (limit_half (q := d.q) (x := x)))).exists
  have hit := mem_interior_iff_mem_nhds.mpr hh
  refine d.choose isOpen_interior (subset_closure hit)
    (d.cd_spur hx (interior_subset hit)) ?_
  rw [spur_eq]
  exact d.shift hi i

/-! ### Late clearance of obstacles

An obstacle off the sheet needs only convergence. At an input to a
write gate, the positive derivative of gap gives the needed estimate
since the event is on red. These are the only cases along tested halves.
-/

variable {u : Hy ℝ} {w : Hy (V 4)} {z : V 4}

lemma sheet_at [HeaderFace] (hw : Near (𝓝 z) w) (hg : Ev (d.s.sheet.gap w = 0)) :
    ContDiffAt ℝ 1 d.s.sheet.gap z ∧ d.s.sheet.gap z = 0 := by
  have hr : 0.0995 ≤ rad (sp z) := (near_rad (near_sp hw)).closed isClosed_Ici
    (hg.mono fun h => (band_gap d.span.head h).1.le)
  have hn : sp z ≠ 0 := by
    intro h
    rw [h, rad_zero] at hr
    norm_num at hr
  have hc : ContDiffAt ℝ 1 d.s.sheet.gap z :=
    (d.geo.dag.setting.valid.radGraph_reg.cd_gap (mem_univ _) hn).of_le (by decide)
  exact ⟨hc, (hw.map_nhds hc.continuousAt).closed (s := {0}) isClosed_singleton hg⟩

lemma truss_rock [HeaderFace] (hn : n ∈ d.j.c.nodes)
    (hw : Near (𝓝 (d.truss n a)) w) : Rock d.s True (d.truss n a) w := by
  refine dom_rock hw (ofI_mem _) fun u hu hg => ?_
  rw [truss_eq, toI_ofI] at hu
  exact (d.geo.dag.inside n hn a).ne (d.sheet_at hu hg).2

lemma flank_sheet [DAGAPI] (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x)
    (hg : d.s.sheet.gap (d.spur x a) = 0) :
    d.spur x a = redAt d.s a ∧ 0 < deriv (d.s.sheet.gap ∘ d.spur x) a := by
  rw [spur_eq] at hg
  obtain ⟨rfl, i, rfl, hi⟩ := (d.geo.socket hx).write_only (mem_half.mp ha) hg
  have ht : i ∈ d.j.c.terms := by simpa using hx
  constructor
  · rw [d.initial hx]
    change tx (d.q.gateTime i.gate) (d.q.ray (inCord i)).1 = _
    rw [d.geo.marks.write i ht hi, (d.geo.red_all _).2]
    rfl
  · have h := (d.geo.behavior ht).transverse
    rw [(d.geo.behavior ht).write hi] at h
    exact h

lemma flank_rock [HeaderFace] [HeaderStrong] [DAGAPI]
    (hx : x ∈ d.j.c.sockets) (ha : a ∈ d.q.half x) (hu : Near (𝓝 a) u) :
    Rock d.s True (d.flank x a) (d.flank x u) := by
  have hc := d.cd_spur hx ha
  have huv := hu.map_nhds hc.continuousAt
  simp only [flank, Function.comp_apply]
  refine ⟨ofI_mem _, near_I huv, ?_⟩
  intro w hw hg
  rw [toI_ofI] at hw
  refine ⟨trivial, ?_⟩
  simp only [toI_ofI]
  obtain ⟨hr, hz⟩ := d.sheet_at hw hg
  obtain ⟨he, hp⟩ := d.flank_sheet hx ha hz
  have hi : Function.Injective (fderiv ℝ (d.s.sheet.gap ∘ d.spur x) a) := by
    intro v w h
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at h
    exact mul_right_cancel₀ hp.ne' h
  have haa : Near (𝓝 a) a := tendsto_const_nhds
  have hd : dist a u ≲ dist w (d.spur x u) := by
    refine (dist_pre (hr.comp _ hc) hi haa hu).trans ?_
    refine (lip hr hw huv).congr ?_ (.of_forall rfl)
    simp only [Function.comp_apply, hz]
    filter_upwards [hg] with _ h
    rw [h]
  refine (red_dist d.span.head d.span.head.coated.strong_const haa (he ▸ hw)).trans ?_
  rw [← he]
  exact tri (.refl _) (flip ((lip hc haa hu).trans hd))

lemma half_limit (hu : Ev (u ∈ d.q.half x)) :
    (∃ a ∈ d.q.half x, Near (𝓝 a) u) ∨ Near x.side.limit u := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have he (a) : Ev (u ∉ uIcc a (d.q.time x.cord)) := by
    apply ev_not.mpr
    intro hf
    obtain ⟨b, _, hb⟩ := isCompact_uIcc.exists_near hf
    exact h ⟨b, hb.closed close_half hu, hb⟩
  cases hs : x.side
  · refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hu, he a] with i hm hn
    rw [mem_half, hs] at hm
    exact le_of_not_gt fun h => hn (mem_uIcc_of_ge hm h.le)
  · refine tendsto_atBot.mpr fun a => ?_
    filter_upwards [hu, he a] with i hm hn
    rw [mem_half, hs] at hm
    exact le_of_not_gt fun h => hn (mem_uIcc_of_le h.le (neg_le_neg_iff.mp hm))

lemma flank_tail [EndAPI] (hx : x ∈ d.j.c.sockets) (hu : Near x.side.limit u) :
    ∃ a ∈ d.lap, ∃ k : Hy ℤ, Near (𝓝 (d.truss (x.bridge d.j.c) a))
      (repeatAt d.s k (d.flank x u)) := by
  have hn := d.node hx
  have he : Ev (∃ i : ℤ, u + i * d.s.P ∈ d.lap) := .of_forall (d.reduced _)
  obtain ⟨i, hi⟩ := ev_exists.mp he
  obtain ⟨a, ha, hb⟩ := isCompact_Icc.exists_near hi
  have hb' := near_sp (hb.map_nhds (d.cd_bar hn _).continuousAt)
  simp only [bar_eq, sp_tx, d.bx_per hn] at hb'
  have hv : Near (𝓝 (d.bx (x.bridge d.j.c) a)) (d.q.along d.s.i x.cord u).1 := by
    refine hb'.trans_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (hu.map (d.geo.marks.socket _ hx).tends)
    intro j
    rw [Prod.dist_eq]
    exact (dist_comm ..).trans_le (le_max_left ..)
  refine ⟨a, ha, -i, ?_⟩
  simpa only [truss_eq, flank_eq, again_I, Int.cast_neg, neg_mul, sub_neg_eq_add] using
    near_I (near_tx hb hv)

lemma truss_dusk [EndAPI] [HeaderFace] (hn : n ∈ d.j.c.nodes) :
    Dusk d.s True d.U z (d.truss n) d.lap :=
  dusk_compact isCompact_Icc (fun _ => d.mem_truss hn) fun a _ _ _ hu =>
    d.truss_rock hn (hu.map_nhds (d.truss_swift hn a).cd.continuousAt)

lemma flank_dusk [EndAPI] [DAGAPI] [HeaderFace] [HeaderStrong]
    (hx : x ∈ d.j.c.sockets)
    (hz : ∀ n ∈ d.j.c.nodes, ∀ a, Apart d.s z (d.truss n a)) :
    Dusk d.s True d.U z (d.flank x) (d.q.half x) := by
  intro u hu
  rcases d.half_limit hu with ⟨a, ha, hb⟩ | ht
  · exact .inr ⟨a, ha, hb, d.mem_flank hx ha, d.flank_rock hx ha hb⟩
  · obtain ⟨a, ha, i, hi⟩ := d.flank_tail hx ht
    have hn := d.node hx
    exact .inl ⟨_, d.mem_truss hn ha, hz _ hn _, i, d.truss_rock hn hi⟩

lemma valve_mem [DAGAPI] (hk : k ∈ d.j.c.emitters) : ofI (d.valve k) ∈ d.U := by
  rw [d.valve_eq hk]
  exact d.mem_flank (d.out hk) (d.zero _)

lemma valve_rock [DAGAPI] [HeaderFace] [HeaderStrong] (hk : k ∈ d.j.c.emitters) :
    Rock d.s True (ofI (d.valve k)) (ofI (d.valve k)) := by
  rw [d.valve_eq hk]
  exact d.flank_rock (d.out hk) (d.zero _) tendsto_const_nhds

/-! ### Deploying covers -/

variable {δ : Hy ℝ} {Z : Hy (Set (V 4))}

def tube (δ : ℝ) (n : Node) := Metric.thickening δ (d.bar n '' d.lap)

lemma around {δ : ℝ} (hδ : 0 < δ) (ha : a ∈ d.lap) : d.bar n a ∈ interior (d.tube δ n) := by
  rw [tube, Metric.isOpen_thickening.interior_eq]
  exact Metric.self_subset_thickening hδ _ ⟨a, ha, rfl⟩

lemma tube_cover [EndAPI] [HeaderFace]
    (hn : n ∈ d.j.c.nodes) (hδ : Near (𝓝 0) δ)
    (ha : ∀ a ∈ d.lap, Apart d.s z (d.truss n a))
    (hc : Covers d.s True d.U z Z) : Ev (∀ w ∈ d.tube δ n, ofI w ∈ Z) := by
  pull_ev [w hw]
  have he : Ev (∃ u ∈ d.lap, dist (d.bar n u) w < δ) := by
    filter_upwards [hw] with _ hw
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := Metric.mem_thickening_iff.mp hw
    exact ⟨u, hu, (dist_comm ..).trans_lt h⟩
  obtain ⟨u, hu⟩ := ev_exists.mp he
  obtain ⟨hu, hd⟩ := ev_and.mp hu
  obtain ⟨b, hb, hv⟩ := isCompact_Icc.exists_near hu
  refine hc _ (black (d.mem_truss hn hb) (ha _ hb) (d.truss_rock hn (near_I ?_)))
  exact (hv.map_nhds (d.cd_bar hn _).continuousAt).trans_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (hd.mono fun h => h.le) hδ)

def Tail (Z : Set (V 4)) :=
  (∀ a ∈ d.lap, beacon d.s a ∈ Z) ∧ (d.j.pinned = true → ∀ a ∈ d.lap, post d.s d.e a ∈ Z)

lemma tail [HeaderFace] [HeaderStrong] (hp : Port d.φ d.s z)
    (hc : Covers d.s True d.U (ofI z) Z) : Ev (d.Tail Z) :=
  ev_and.mpr ⟨beacon_cover d.span.head (fun _ h => .inl (.inr h)) (port_gap d.span.head hp) hc,
    pinPatch_cover d.pst d.span.head (fun _ h => .inl (.inl h)) (port_zone d.span.head hp) hc⟩

def Tail' (Z : Set (V 4)) :=
  (∀ k ∈ d.j.c.emitters, ofI (d.valve k) ∈ Z) ∧ d.Tail Z

lemma tail' [HeaderFace] [HeaderStrong] [DAGAPI] {v}
    (ha : d.Private a) (hp : Port d.φ d.s (tx a v))
    (hc : Covers d.s True d.U (ofI (tx a v)) Z) : Ev (d.Tail' Z) := by
  refine ev_and.mpr ⟨(Finset.eventually_all _).mpr fun k hk => ?_, d.tail hp hc⟩
  exact hc _ (black (d.valve_mem hk) (d.valve_private ha v hk) (d.valve_rock hk))

def Arms (δ : ℝ) :=
  ∀ x ∈ d.j.c.sockets, Rank.Band d.α d.s.p d.s.g (rate d.φ.θ.S) .i
    (d.q.half x) (d.spur x) fun Z =>
      (∀ y ∈ d.j.c.sockets, y ≠ x → ∀ a ∈ d.q.half y, d.flank y a ∈ Z) ∧
      (∀ n ∈ d.j.c.nodes, ∀ w ∈ d.tube δ n, ofI w ∈ Z) ∧ d.Tail' Z

def Bridges (δ : ℝ) :=
  ∀ n ∈ d.j.c.nodes, Rank.Band d.α d.s.p d.s.g (rate d.φ.θ.S) .i d.lap (d.bar n) fun Z =>
    (∀ m ∈ d.j.c.nodes, m ≠ n → ∀ w ∈ d.tube δ m, ofI w ∈ Z) ∧ d.Tail' Z

variable [BeamAPI] [DAGAPI] [EndAPI]
  [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]

lemma arms (hδ : Near (𝓝 0) δ) : Ev (d.Arms δ) := by
  refine (Finset.eventually_all _).mpr fun x hx => ?_
  obtain ⟨a, ha, hp, hz⟩ := d.choose_flank hx
  have ht := interior_subset ha
  have hs := d.flank_swift hx ht
  have hb := fun n hn => d.flank_truss hx ht hp (n := n) hn
  have plan : Plan d.r d.s True d.U (d.flank x) (d.q.half x) a :=
    ⟨hs.cd, d.flank_dusk hx hb, fun _ hv _ he => (d.flank_meet hx ht hp hx hv he).2,
      port_dance d.span.head d.thin hs.speed rfl hz⟩
  refine plan.band d.span rfl (mem_interior_iff_mem_nhds.mp ha) fun Z hc => ?_
  refine ev_and.mpr ⟨(Finset.eventually_all _).mpr fun y hy => ?_, ev_and.mpr
    ⟨(Finset.eventually_all _).mpr fun n hn =>
      d.tube_cover hn hδ (fun a _ => hb n hn a) hc, ?_⟩⟩
  · refine ev_imp.mpr fun hn => ?_
    pull_ev [u hu]
    exact hc _ ((d.flank_dusk hy hb).black
      (fun _ hv _ he => ev_const.mp hn (d.flank_meet hx ht hp hy hv he).1) hu)
  · rw [spur_eq] at hz
    exact d.tail' hp hz hc

lemma bridges (hδ : Near (𝓝 0) δ) : Ev (d.Bridges δ) := by
  refine (Finset.eventually_all _).mpr fun n hn => ?_
  obtain ⟨a, ha, hp, hz⟩ := d.choose_truss hn
  have hs := d.truss_swift hn a
  have plan : Plan d.r d.s True d.U (d.truss n) d.lap a :=
    ⟨hs.cd, d.truss_dusk hn, fun _ hv _ he => (d.truss_meet hn ha hp hn hv he).2,
      port_dance d.span.head d.thin hs.speed rfl hz⟩
  refine plan.band d.span rfl (Icc_mem_nhds ha.1 ha.2) fun Z hc => ?_
  rw [bar_eq] at hz
  refine ev_and.mpr ⟨(Finset.eventually_all _).mpr fun m hm => ?_, d.tail' hp hz hc⟩
  exact ev_imp.mpr fun hne => d.tube_cover hm hδ
    (fun _ hv _ he => ev_const.mp hne (d.truss_meet hn ha hp hm hv he).1) hc

lemma gates (ht : d.j.tier = .top) (hk : k ∈ d.j.c.emitters) :
    ∃ Z, Probe.Aperture d.α d.s.p d.s.g (rate d.φ.θ.S)
        (ofI (d.valve k)) {ofI (d.valve k)} Z ∧
      (∀ l ∈ d.j.c.emitters, l ≠ k → ofI (d.valve l) ∈ Z) ∧ d.Tail Z := by
  have hp : Port d.φ d.s (d.valve k) := by
    rw [valve, d.gate k hk]
    exact d.logic ht k hk
  obtain ⟨Z, hc, ha⟩ := port_aperture d.span d.thin (d.valve_mem hk) hp
  refine ev_const.mp (ev_exists.mpr ⟨Z, ev_and.mpr ⟨ha, ev_and.mpr ⟨?_, d.tail hp hc⟩⟩⟩)
  exact (Finset.eventually_all _).mpr fun l hl => ev_imp.mpr fun hne =>
    hc _ (black (d.valve_mem hl) (d.valve_meet hk hl (ev_const.mp hne).symm) (d.valve_rock hl))

lemma clearance :
    Rank.Clearance d.α d.s.p d.s.g (rate d.φ.θ.S) d.j d.q d.e := by
  obtain ⟨δ, hδ⟩ := exists_near (𝓝[>] (0:ℝ))
  have hd : Near (𝓝 0) δ := Tendsto.mono_right hδ nhdsWithin_le_nhds
  have hp : Ev (0 < δ) := hδ self_mem_nhdsWithin
  have hex : ∃ t, 0 < t ∧ d.Arms t ∧ d.Bridges t :=
    ev_const.mp (ev_exists.mpr ⟨δ, ev_and.mpr ⟨hp, ev_and.mpr ⟨d.arms hd, d.bridges hd⟩⟩⟩)
  obtain ⟨t, ht, ha, hb⟩ := hex
  have hred : Frame.point (gi d.s.g) d.q.source = redAt d.s := by
    rw [show d.q.source = d.s.red 0 from d.geo.source]
    exact redAt_eq d.span.head
  refine ⟨d.tube t, ?_⟩
  constructor
  · rw [d.hp]
    exact fun _ _ _ hv => d.around ht hv
  · simp only [d.hp, hred]
    exact ha
  · simp only [d.hp, hred]
    exact hb
  · simp only [d.hp, hred]
    exact fun h _ hk => d.gates h hk
  · intro h
    obtain ⟨S, hS⟩ := d.safety h
    simp only [d.hp, hred]
    exact beacon_band d.span d.pst hS
  · rw [d.hp]
    exact fun hj => pin d.span (d.pst hj)

end Pool

lemma makeClearance [SiteCore] [MarkAPI] [BeamAPI] [DAGAPI] [EndAPI]
    [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
    [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API] : ClearanceAPI := by
  constructor
  · intro φ s r c hs hl hr e he hz
    exact pin (span hs hl hr) ⟨he, hz⟩
  · intro φ s r c hs hl hr j e he hz hp q hm hg hb ha hv
    exact Pool.clearance ⟨φ, r, cut c, s, e, j, q, hp, span hs hl hr,
      fun hj => ⟨he hj, hz hj⟩, hg,
      logic_eq hm, hb, ha, hv⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Reef.makeClearance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Reef
