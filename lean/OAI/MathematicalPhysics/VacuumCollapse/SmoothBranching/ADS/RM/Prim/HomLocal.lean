module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim.HomPoleTime
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.HomWrap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# From cylinder identities to histories

For ADS `xlocal`.

Here we return from cylinder identities for the homotopy to identities on
history fields. Two issues are that the fields are only piecewise smooth,
and that the wall conditions may only hold over a short time interval.

* `Line` is the property needed of each term in an identity: short
  memory and a rule for Fourier coefficients, possibly under a
  trace-matching condition. We know the rule for exterior derivatives:
  trace matching kills the weak boundary term. When the derivative falls
  on an output of the homotopy, trace matching holds by continuity.
* Thus we can transfer identities back for periodic piecewise fields.
* Thanks to short memory, this is enough: replay periodically on a
  shortened time interval. We only replay within the interval
  of the wall condition. We can thus handle any time slightly below
  the top. The identity at the top time follows by continuity (we
  only need the identity off the wall).

In particular this applies to homotopy exactness in degrees 0 and 1
restricted to stabilizer-valued, wall-odd fields. Here we need the
replay operation to preserve these two conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim

set_option autoImplicit false

@[expose] public section

noncomputable section

open Action Reflection CEFE MeasureTheory Set Filter
open Micro
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E F G I J K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Cutting and periodizing -/

private theorem follow {s : ESU → E} {g : ESU → ESU} (hg : Cd ESU ESU ∞ g)
    {p} (hs : ∀ᶠ x in 𝓝 (g p), CmAt ESU ∞ s x) :
    ∀ᶠ y in 𝓝 p, CmAt ESU ∞ (s ∘ g) y :=
  ((hg.continuous.tendsto p).eventually hs).mono fun y hy => hy.comp y (hg y)

set_option genSizeOf false in
set_option genInjectivity false in
/-- A periodic time change replaying data confined to the given time set. -/
structure Reel [Period] (j : Set ℝ) where
  clock : ℝ → ℝ
  within (t) : clock t ∈ j
  smooth : Cm ESU ∞ (fun p => clock p.1)
  repeat_clock : Per (fun p => clock p.1)

namespace Reel

variable [Period] {j : Set ℝ} (c : Reel j)

def point (p : ESU) : ESU := (c.clock p.1, p.2)

def cut {X : Type} (f : ESU → X) := f ∘ c.point

theorem point_smooth : Cd ESU ESU ∞ c.point :=
  (c.smooth.cd line).prodMk (cd_snd S3.reg)

theorem per {X : Type} (f : ESU → X) : Per (c.cut f) :=
  fun p => congrArg f (Prod.ext (c.repeat_clock p) rfl)

theorem eq_cut {a b : ℝ} (h : ∀ u ∈ Ioo a b, c.clock u = u)
    {X : Type} (f : ESU → X) : EqOn f (c.cut f) (Slab (Ioo a b)) :=
  fun _ hp => congrArg f (Prod.ext (h _ hp).symm rfl)

theorem twin {f g h : ESU → E} (hf : Twin univ f g h) :
    Twin univ (c.cut f) (c.cut g) (c.cut h) where
  plus := fun _ hp => hf.plus ⟨trivial, hp.2⟩
  minus := fun _ hp => hf.minus ⟨trivial, hp.2⟩
  plus_smooth := fun _ hp => follow c.point_smooth (hf.plus_smooth _ ⟨trivial, hp.2⟩)
  minus_smooth := fun _ hp => follow c.point_smooth (hf.minus_smooth _ ⟨trivial, hp.2⟩)

theorem pw {f : ESU → E} (hf : PW univ f) : PW univ (c.cut f) := by
  obtain ⟨_, _, ht⟩ := hf
  exact (c.twin ht).pw

theorem mends {tr : ESU → E → E} {f} (hm : Mends tr j f)
    (ht : ∀ p, tr p = tr (c.point p)) :
    Mends tr univ (c.cut f) := by
  obtain ⟨u, v, huv, he⟩ := hm
  refine ⟨_, _, c.twin huv, fun p _ hp => ?_⟩
  rw [ht p]
  exact he _ (c.within p.1) hp

/-- Replay the last half-unit before `s`, even on an open interval. -/
theorem exists_clock {t s : ℝ} (hl : t - 1/2 < s) (hu : s < t) :
    ∃ c : Reel (Icc (t - 1) t), ∃ a b, s ∈ Ioo (a + 1/2) b ∧
      ∀ u ∈ Ioo a b, c.clock u = u := by
  let m := t - 1/2
  obtain ⟨r, hr, hr'⟩ := exists_between (show max (t - s) (s - m) < 1/2 from
    max_lt (by linarith only [hl]) (by unfold m; linarith only [hu]))
  obtain ⟨hs, hs'⟩ := max_lt_iff.mp hr
  let b : ContDiffBump m := ⟨r, _, (sub_pos.mpr hu).trans hs, hr'⟩
  let f (u : ℝ) := b u * (u - m)
  have bs {u} (h : f u ≠ 0) : |u - m| < 1/2 := by
    by_contra! hn
    exact h (by unfold f; rw [b.zero_of_le_dist (by rwa [Real.dist_eq]), zero_mul])
  have fb (u) : |f u| ≤ 1/2 := by
    by_cases hz : f u = 0
    · rw [hz, abs_zero]; norm_num
    unfold f; rw [abs_mul, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (bs hz).le
  have len : 2 ≤ Period.len :=
    (le_mul_of_one_le_right (by norm_num) (by linarith only [Real.two_le_pi] : 1 ≤ Real.pi)).trans
      (le_mul_of_one_le_right (by positivity) Period.valid)
  have hw : Wraps (m-1) (fun p => f p.1) := by
    refine Wraps.of_supp (a := m-1/2) (b := m+1/2)
      (by linarith only) (by linarith only [len]) ?_
    intro p hp
    constructor <;> linarith only [abs_lt.mp (bs hp)]
  have fc : ContDiff ℝ ∞ f := b.contDiff.mul (contDiff_id.sub contDiff_const)
  let g (u) := f (toIocMod Period.len_pos (m-1) u) + m
  have gc : Cm ESU ∞ (fun p => g p.1) :=
    (hw.cm (ESU.cm_fst.postcomp fc)).add cm_const
  have gp : Per (fun p => g p.1) :=
    (per_wrap (m-1) (fun p => f p.1)).map (· + m)
  refine ⟨⟨g, ?_, gc, gp⟩, m-r, m+r, ⟨?_, ?_⟩, ?_⟩
  · intro u
    obtain ⟨h,k⟩ := abs_le.mp (fb (toIocMod Period.len_pos (m-1) u))
    unfold g
    constructor <;> linarith only [h, k, show m = t - 1/2 from rfl]
  · unfold m; linarith only [hs]
  · linarith only [hs']
  · rintro u ⟨u₁, u₂⟩
    change g u = u
    unfold g f
    rw [(toIocMod_eq_self _).mpr, b.one_of_mem_closedBall, one_mul, sub_add_cancel]
    · rw [Metric.mem_closedBall, Real.dist_eq]
      change |u - m| ≤ r
      apply abs_le.mpr
      constructor <;> linarith only [u₁, u₂]
    · constructor <;> linarith only [u₁, u₂, hr', len]

end Reel

/-! ## Short-memory operators respecting piecewise fields -/

variable [Period]

/-- One term of a history identity. The input may need to satisfy
`μ` (trace matching) to identify Fourier coefficients. -/
structure Line
    (l : ℝ) (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (μ : (ESU → E) → Prop) (U : Raw E F) (T : COp I J) : Prop where
  rigid : Rigid T
  memory {a b f g} : EqOn f g (Slab (Ioo a b)) →
    EqOn (U f) (U g) (Slab (Ioo (a + l) b))
  pw {f} : PW univ f → PW univ (U f)
  per {f} : Per f → PW univ f → Per (U f)
  cf {f} : Per f → PW univ f → μ f → T (Pack.cf d f) = Pack.cf e (U f)

theorem pw_mild [BaseAPI] [LocalPWAPI] [Fintype I]
    (d : E ≃ₗ[ℝ] (I → ℝ)) {f} (hf : PW univ f) :
    MildC (Pack.cf d f) :=
  .of_one (Pack.fits_cf d hf.memLp_cyl)

namespace Line

variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}
  {g : G ≃ₗ[ℝ] (K → ℝ)} {U V : Raw E F} {T S : COp I J} {l : ℝ}
  {μ : (ESU → E) → Prop}

theorem weaken (h : Line l d e (fun _ => True) U T) : Line l d e μ U T :=
  ⟨h.rigid, h.memory, h.pw, h.per, fun hp hf _ => h.cf hp hf trivial⟩

theorem one : Line (1 / 2) d d μ id 1 where
  rigid := .one
  memory he _ hp := he ⟨lt_trans (lt_add_of_pos_right _ (by norm_num)) hp.1, hp.2⟩
  pw hf := hf
  per hp _ := hp
  cf _ _ _ := MatOp.one_ap _

variable [LocalPWAPI]

theorem add (h : Line l d e μ U T) (k : Line l d e μ V S) :
    Line l d e μ (U + V) (T + S) where
  rigid := h.rigid.add k.rigid
  memory he _ hp := congrArg₂ (· + ·) (h.memory he hp) (k.memory he hp)
  pw hf := (h.pw hf).add (k.pw hf)
  per hp hf := (h.per hp hf).add (k.per hp hf)
  cf hp hf hm := by rw [MatOp.add_ap, h.cf hp hf hm, k.cf hp hf hm, Pi.add_apply, map_add]

variable [BaseAPI]

theorem comp [Fintype I] {A : Raw F G} {B} {ν m n}
    (k : Line m e g ν A B) (h : Line l d e μ U T)
    (hl : l + m = n) (hμ : ∀ {f}, PW univ f → μ f → ν (U f)) :
    Line n d g μ (A ∘ U) (B ⊚ T) where
  rigid := k.rigid.mul h.rigid
  memory he := by rw [← hl, ← add_assoc]; exact k.memory (h.memory he)
  pw hf := k.pw (h.pw hf)
  per hp hf := k.per (h.per hp hf) (h.pw hf)
  cf hp hf hm := by
    rw [k.rigid.mul_ap_mild h.rigid (pw_mild d hf), h.cf hp hf hm]
    exact k.cf (h.per hp hf) (h.pw hf) (hμ hf hm)

/-! ### Localizing cylinder identities -/

variable [Fintype J]

theorem periodic (h : Line l d e μ U T) (k : Line l d e μ V S)
    {f} (hp : Per f) (hf : PW univ f) (hm : μ f)
    (he : T (Pack.cf d f) = S (Pack.cf d f))
    {p} (hu : ContinuousAt (U f) p) (hv : ContinuousAt (V f) p) :
    U f p = V f p := by
  apply Pack.enc_injective e
  rw [← Pack.toFn_cf_at e (h.per hp hf) (h.pw hf).memLp_cyl hu,
    ← Pack.toFn_cf_at e (k.per hp hf) (k.pw hf).memLp_cyl hv,
    ← h.cf hp hf hm, ← k.cf hp hf hm, he]

theorem clip (h : Line (1/2) d e μ U T) (k : Line (1/2) d e μ V S)
    {t f} (hf : PW univ f)
    (test : ∀ c : Reel (Icc (t - 1) t), μ (c.cut f) ∧
      T (Pack.cf d (c.cut f)) = S (Pack.cf d (c.cut f)))
    {p : ESU} (hp : t - 1/2 < p.1) (hp' : p.1 < t)
    (hu : ContinuousAt (U f) p) (hv : ContinuousAt (V f) p) :
    U f p = V f p := by
  obtain ⟨c, a, b, hs, e⟩ := Reel.exists_clock hp hp'
  have hn : Slab (Ioo (a + 1/2) b) ∈ 𝓝 p :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds hs
  have eu := h.memory (c.eq_cut e f)
  have ev := k.memory (c.eq_cut e f)
  obtain ⟨hm, ht⟩ := test c
  have hsl : p ∈ Slab (Ioo (a + 1/2) b) := hs
  rw [eu hsl, ev hsl]
  exact h.periodic k (c.per _) (c.pw hf) hm ht
    (hu.congr (mem_of_superset hn eu)) (hv.congr (mem_of_superset hn ev))

theorem localize (h : Line (1/2) d e μ U T) (k : Line (1/2) d e μ V S)
    {p : ESU} (hp : ESU.z p ≠ 0)
    {f} (hf : PW univ f)
    (test : ∀ c : Reel (lagPast p), μ (c.cut f) ∧
      T (Pack.cf d (c.cut f)) = S (Pack.cf d (c.cut f))) :
    U f p = V f p := by
  let q (s) : ESU := (s, p.2)
  have hq (s) : q s ∈ splitSlab (interior univ) :=
    ⟨by rw [interior_univ]; exact trivial, hp⟩
  have cu (s) := ((h.pw hf).cmAt (hq s)).continuousAt
  have cv (s) := ((k.pw hf).cmAt (hq s)).continuousAt
  have ht : Tendsto q (𝓝[<] p.1) (𝓝 p) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq ((cu _).tendsto.comp ht) ((cv _).tendsto.comp ht)
  filter_upwards [Ioo_mem_nhdsLT (show p.1 - 1 / 2 < p.1 from sub_lt_self _ (by norm_num))]
    with s hs
  exact h.clip k hf test hs.1 hs.2 (cu s) (cv s)

theorem transfer (h : Line (1/2) d e μ U T) (k : Line (1/2) d e μ V S)
    (eq : T = S) {p : ESU} (hp : ESU.z p ≠ 0)
    {f} (hf : PW univ f) (hm : ∀ c : Reel (lagPast p), μ (c.cut f)) :
    U f p = V f p :=
  h.localize k hp hf fun c => ⟨hm c, by rw [eq]⟩

/-- Also at the wall if continuous. No input trace condition needed here. -/
theorem full (h : Line (1/2) d e (fun _ => True) U T)
    (k : Line (1/2) d e (fun _ => True) V S)
    (eq : T = S) {f} (hf : PW univ f)
    (hu : Continuous (U f)) (hv : Continuous (V f)) :
    U f = V f := by
  funext p
  exact h.clip k (t := p.1 + 1/4) hf (fun _ => ⟨trivial, by rw [eq]⟩)
    (by linarith only) (by linarith only) hu.continuousAt hv.continuousAt

end Line

omit [Period] in
theorem mends_continuous (tr : ESU → E → E) {f} (hf : PW univ f) (hc : Continuous f) :
    Mends tr univ f := by
  obtain ⟨u, v, h⟩ := hf
  refine ⟨u, v, h, fun p _ hp => ?_⟩
  have hcl : p ∈ closure ESU.phys := by rw [SlabLaw.closure_phys]; exact hp.ge
  have : (𝓝[ESU.phys] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have q : Tendsto ESU.mirror (𝓝[ESU.phys] p) (𝓝 p) := by
    have t := (ESU.cd_mirror (k := ∞)).continuous.tendsto p
    rw [ESU.mirror_eq_self_iff.mpr hp] at t
    exact t.mono_left nhdsWithin_le_nhds
  have hu : f p = u p := by
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[ESU.phys] p)
      ((hc.tendsto p).mono_left nhdsWithin_le_nhds)
      ((h.plus_cm p ⟨trivial, hp.ge⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h.plus ⟨trivial, hx⟩
  have hv : f p = v p := by
    apply tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto p).comp q)
      ((h.minus_cm p ⟨trivial, hp.le⟩).continuousAt.tendsto.comp q)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h.minus ⟨trivial, show ESU.z (ESU.mirror x) < 0 by
      rw [ESU.z_mirror]; exact neg_neg_of_pos hx⟩
  rw [← hu, ← hv]

/-! ## Fiber operations -/

section
omit [Period]

variable {L : ESU → E →ₗ[ℝ] F} [FiniteDimensional ℝ E]

theorem Silk.continuous (h : Silk L) {f} (hc : Continuous f) : Continuous (onField L f) :=
  cm_zero.mp fun p => h.cmAt (by simp) (cm_zero.mpr hc p)

theorem Silk.pw (h : Silk L) {f} (hf : PW univ f) : PW univ (onField L f) := by
  obtain ⟨u, v, t⟩ := hf
  exact ⟨onField L u, onField L v, {
    plus := fun {p} hp => congrArg (L p) (t.plus hp)
    minus := fun {p} hp => congrArg (L p) (t.minus hp)
    plus_smooth := fun p hp => (t.plus_smooth _ hp).mono (fun _ => h.cmAt le_rfl)
    minus_smooth := fun p hp => (t.minus_smooth _ hp).mono (fun _ => h.cmAt le_rfl)
  }⟩

omit [FiniteDimensional ℝ E] in
theorem pw_reflect (r : Reflection) {f : ESU → E} (hf : PW univ f) :
    PW univ (f ∘ r.map) := by
  obtain ⟨u, v, t⟩ := hf
  cases r
  · have hg := ESU.cd_mirror (k := ∞)
    have e := ESU.z_mirror
    refine ⟨v ∘ ESU.mirror, u ∘ ESU.mirror, ?_⟩
    constructor
    · exact fun p hp => t.minus ⟨trivial, (e p).trans_lt (neg_neg_of_pos hp.2)⟩
    · exact fun p hp => t.plus ⟨trivial, lt_of_lt_of_eq (neg_pos.mpr hp.2) (e p).symm⟩
    · exact fun p hp => follow hg (t.minus_smooth _
        ⟨trivial, (e p).trans_le (neg_nonpos.mpr hp.2)⟩)
    · exact fun p hp => follow hg (t.plus_smooth _
        ⟨trivial, le_trans (neg_nonneg.mpr hp.2) (e p).ge⟩)
  · have hg := ESU.cd_inversion (k := ∞)
    have e := ESU.z_inversion
    refine ⟨u ∘ ESU.inversion, v ∘ ESU.inversion, ?_⟩
    constructor
    · exact fun p hp => t.plus ⟨trivial, lt_of_lt_of_eq hp.2 (e p).symm⟩
    · exact fun p hp => t.minus ⟨trivial, (e p).trans_lt hp.2⟩
    · exact fun p hp => follow hg (t.plus_smooth _ ⟨trivial, le_trans hp.2 (e p).ge⟩)
    · exact fun p hp => follow hg (t.minus_smooth _ ⟨trivial, (e p).trans_le hp.2⟩)

variable {A : S3 → E → E} {m : ℕ}

omit [FiniteDimensional ℝ E] in
theorem silk_turn (ha : Turns A m) : Silk (fun p => (ha.lin p.2).mk') :=
  fun x => (ha.smooth x).comp (cd_snd S3.reg)

theorem pw_pull (ha : Turns A m) (r : Reflection) {f} (hf : PW univ f) :
    PW univ (r.pull A f) :=
  (silk_turn ha).pw (pw_reflect r hf)

theorem continuous_pull (ha : Turns A m) (r : Reflection) {f} (hc : Continuous f) :
    Continuous (r.pull A f) :=
  (silk_turn ha).continuous (hc.comp (show Continuous r.map from by
    cases r
    · exact (ESU.cd_mirror (k := ∞)).continuous
    · exact (ESU.cd_inversion (k := ∞)).continuous))

end

variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {k : G ≃ₗ[ℝ] (K → ℝ)}

section

variable [BaseAPI] [LocalPWAPI] [Fintype I] [FiniteDimensional ℝ E]

theorem line_pull (d : E ≃ₗ[ℝ] (I → ℝ)) {A m} (ha : Turns A m) (r : Reflection) :
    Line 0 d d (fun _ => True) (r.pull A) (turnOp d A r) where
  rigid := (Enacts.turnOp d ha r).rigid
  memory he := by
    rw [add_zero]
    exact fun p hp => congrArg (A p.2) (he (x := r.map p) hp)
  pw := pw_pull ha r
  per hp _ p := congrArg (A p.2) (hp (r.map p))
  cf _ hf _ := ha.pullOp_cf d hf.memLp_cyl r

open scoped Matrix.Norms.Elementwise in
theorem Silk.line [Fintype J] (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    {L} (h : Silk L) (hl : Per L) :
    Line 0 d e (fun _ => True) (onField L) (matrixOp fun p => Pack.matrix d e (L p)) where
  rigid := (h.enacts d e hl).rigid
  memory he := by
    rw [add_zero]
    exact fun p hp => congrArg (L p) (he hp)
  pw := h.pw
  per hp _ p := by rw [onField, onField, hl, hp]
  cf _ hf _ := Pack.matrixOp_cf d e (fun p => (L p).isLinear)
    (memLp_cylVol (Pack.cm_matrix d e h).continuous) hf.memLp_cyl

end

section
variable [BaseAPI] [LocalPWAPI] [GeoExterior] [StabilizerAPI]

theorem line_pr₀ :
    Line 0 Pack.alg Pack.alg (fun _ => True) (onField pr₀) project₀Op :=
  silk_pr₀.line _ _ (fun _ => rfl)

theorem line_pr₁ :
    Line 0 (Pack.one Pack.alg) (Pack.one Pack.alg)
      (fun _ => True) (onField pr₁) project₁Op :=
  silk_pr₁.line _ _ (fun _ => rfl)

end

/-! ## Differentials and homotopies -/

theorem line_first [Fintype I] [Fintype J] [StationAPI]
    {A B μ w z U} {D : PerOp I J} (h : FirstOp d e A B μ w z U D) :
    Line 0 d e μ U D where
  rigid := h.enacts.rigid
  memory {a b _ _} he := by
    rw [add_zero]
    intro p hp
    have hn : Slab (Ioo a b) ∈ 𝓝 p := (isOpen_Ioo.preimage continuous_fst).mem_nhds hp
    exact h.congr (mem_of_superset hn he)
  pw := h.pw
  per hp _ := h.per hp
  cf hp _ := h.cf hp

/-- A short-memory line, also resolving jumps. -/
structure Band
    (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (U : Raw E F) (T : COp I J) : Prop where
  line : Line (1/2) d e (fun _ => True) U T
  continuous {f} : PW univ f → Continuous (U f)

namespace Band

theorem retarded {U : PhysicalOp E F} {T : COp I J} (h : Retarded U) (hr : Rigid T)
    (hc : ∀ {f}, Per f → PW univ f → T (Pack.cf d f) = Pack.cf e (U f)) :
    Band d e U T where
  line := {
    rigid := hr
    memory := by
      intro a b f g he p hp
      obtain ⟨hl, hu⟩ := hp
      exact h.memory_half fun _ hx => he ⟨(lt_sub_iff_add_lt.mpr hl).trans_le hx.1.1,
        hx.1.2.trans_lt hu⟩
    pw := h.pw
    per hp hf := h.per hf hp
    cf hp hf _ := hc hp hf
  }
  continuous := h.continuous

variable [BaseAPI] [LocalPWAPI] [Fintype I]

/-- Differential before the homotopy. -/
theorem pre {V S} (h : Band e k V S) {μ U T} (hl : Line 0 d e μ U T) :
    Line (1/2) d k μ (V ∘ U) (S ⊚ T) :=
  h.line.comp hl (zero_add _) (fun _ _ => trivial)

variable {U : Raw E F} {T : COp I J}

/-- Differential after the homotopy. -/
theorem post {μ} (h : Band d e U T) {tr V S}
    (hl : Line 0 e k (Mends tr univ) V S) :
    Line (1/2) d k μ (V ∘ U) (S ⊚ T) :=
  hl.comp h.line.weaken (add_zero _) (fun hf _ =>
    mends_continuous tr (h.line.pw hf) (h.continuous hf))

variable [Fintype J] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem pull (h : Band d e U T) {m n A B} (ha : Turns A m) (hb : Turns B n)
    (r : Reflection)
    (he : T ⊚ turnOp d A r = turnOp e B r ⊚ T) {f} (hf : PW univ f) :
    U (r.pull A f) = r.pull B (U f) :=
  (h.pre (line_pull d ha r)).full
    ((line_pull e hb r).comp h.line (add_zero _) (fun _ _ => trivial)) he hf
    (h.continuous (pw_pull ha r hf)) (continuous_pull hb r (h.continuous hf))

end Band

/-! ## Stabilizer and wall-odd data -/

section
variable [StabilizerAPI]
omit [Period]

theorem fixes₀_iff {p x} : fixes₀ p x ↔ pr₀ p x = x :=
  ⟨fun h => StabilizerAPI.projectAlg_eq h,
    fun h => h ▸ StabilizerAPI.projectAlg_act p x⟩

theorem fixes₁_iff {p x} : fixes₁ p x ↔ pr₁ p x = x :=
  ⟨fun h => funext fun i => fixes₀_iff.mp (h i),
    fun h i => fixes₀_iff.mpr (congrFun h i)⟩

end

theorem Band.fixes [GeoExterior] [StabilizerAPI] [BaseAPI] [LocalPWAPI]
    {U : PhysicalOp (Frm TAlg) TAlg} {T}
    (h : Band (Pack.one Pack.alg) Pack.alg U T)
    (hr : Retarded U)
    (he : T ⊚ project₁Op = project₀Op ⊚ T) {f} (hf : PW univ f) (p)
    (fix : ∀ q ∈ splitSlab (lagPast p), fixes₁ q (f q)) :
    fixes₀ p (U f p) := by
  have eq := (h.pre line_pr₁).full
    (line_pr₀.comp h.line (add_zero _) (fun _ _ => trivial)) he hf
    (h.continuous (line_pr₁.pw hf)) (silk_pr₀.continuous (h.continuous hf))
  exact fixes₀_iff.mpr ((congrFun eq.symm p).trans
    (hr.memory (fun q hq => fixes₁_iff.mp (fix q hq))))

variable [BaseAPI] [LocalPWAPI]

section
variable {j : Set ℝ}

theorem cut_odd [Fintype I] (d : E ≃ₗ[ℝ] (I → ℝ))
    (c : Reel j) {m A} (ha : Turns A m)
    {f} (hf : PW univ f) (ho : EqOn (wall.pull A f) (-f) (splitSlab j)) :
    turnOp d A .wall (Pack.cf d (c.cut f)) = -Pack.cf d (c.cut f) := by
  rw [ha.pullOp_cf d (c.pw hf).memLp_cyl, ← map_neg]
  apply Pack.cf_congr
  filter_upwards [ae_offwall] with p hp
  exact ho (x := c.point p) ⟨c.within _, hp⟩

omit [LocalPWAPI] in
theorem cut_fixed (c : Reel j) {L : ESU → E →ₗ[ℝ] E} {T}
    (hl : Line 0 d d (fun _ => True) (onField L) T)
    (hs : ∀ (p : ESU) t, L p = L (t, p.2))
    {f} (hf : PW univ f) (hx : ∀ p ∈ splitSlab j, L p (f p) = f p) :
    T (Pack.cf d (c.cut f)) = Pack.cf d (c.cut f) := by
  rw [hl.cf (c.per f) (c.pw hf) trivial]
  apply Pack.cf_congr
  filter_upwards [ae_offwall] with p hp
  rw [onField, hs p (c.clock p.1)]
  exact hx (c.point p) ⟨c.within _, hp⟩

end

/-! ## Transferring each identity -/

variable [StationAPI] [ExtOpAPI]

namespace Pictures

variable [GeoCart] [StabilizerAPI]
  {a : Kit} {φ b} {H : PerOp Ix.a Ix.Alg} {G : PerOp Ix.b Ix.a} {F : PerOp Ix.a Ix.b}
  (h : Pictures a φ b H G F)
  {U : Raw (Frm TAlg) TAlg} {V : Raw (Two TAlg) (Frm TAlg)} {W : Raw (Tri TAlg) (Two TAlg)}
  {p : ESU}
include h

theorem local₂
    (k : Band (Pack.two Pack.alg) (Pack.one Pack.alg) V G)
    (l : Band (Pack.one Pack.alg) (Pack.two Pack.alg) W F)
    (hp : ESU.z p ≠ 0) {x} (hm : Mends₂ (lagPast p) x) :
    connDiff (V x) p + W (connDiff₂ x) p = x p :=
  ((k.post (line_first first_connDiff)).add
    (l.pre (line_first first_connDiff₂))).transfer .one h.exact₂ hp hm.pw
      (fun hc => hc.mends hm (fun _ => rfl))

variable [GeoExterior] [ReflectionAPI]

theorem local₀ (k : Band (Pack.one Pack.alg) Pack.alg U H)
    (hp : ESU.z p ≠ 0) {x} (hm : Mends₀ (lagPast p) x)
    (hf : ∀ q ∈ splitSlab (lagPast p), fixes₀ q (x q))
    (ho : EqOn (pull .wall turnAlg x) (-x) (splitSlab (lagPast p))) :
    U (connDiff₀ x) p = x p := by
  refine (k.pre (line_first first_connDiff₀)).localize .one hp hm.pw
    (fun hc => ⟨hc.mends hm (fun _ => rfl), ?_⟩)
  have hd := h.defect₀_zero (pw_mild Pack.alg (hc.pw hm.pw))
    (cut_fixed hc line_pr₀ (fun _ _ => rfl) hm.pw (fun q hq => fixes₀_iff.mp (hf q hq)))
    (cut_odd _ hc turns_A₀ hm.pw ho)
  rw [defect₀, MatOp.sub_ap, sub_eq_zero] at hd
  exact hd.symm

theorem local₁ (k : Band (Pack.one Pack.alg) Pack.alg U H)
    (l : Band (Pack.two Pack.alg) (Pack.one Pack.alg) V G)
    (hp : ESU.z p ≠ 0) {x} (hm : Mends₁ (lagPast p) x)
    (hf : ∀ q ∈ splitSlab (lagPast p), fixes₁ q (x q))
    (ho : EqOn (pull .wall (turnOne turnAlg) x) (-x) (splitSlab (lagPast p))) :
    connDiff₀ (U x) p + V (connDiff x) p = x p := by
  refine ((k.post (line_first first_connDiff₀)).add
    (l.pre (line_first first_connDiff))).localize .one hp hm.pw
      (fun hc => ⟨hc.mends hm (fun _ => rfl), ?_⟩)
  have hd := h.defect₁_zero (pw_mild (Pack.one Pack.alg) (hc.pw hm.pw))
    (cut_fixed hc line_pr₁ (fun _ _ => rfl) hm.pw (fun q hq => fixes₁_iff.mp (hf q hq)))
    (cut_odd _ hc turns_A₁ hm.pw ho)
  rw [defect₁, MatOp.sub_ap, sub_eq_zero] at hd
  exact hd.symm

end Pictures

theorem local_high₁
    {U V R H G S}
    (k : Band (Pack.one Pack.lor) Pack.lor U H)
    (l : Band (Pack.two Pack.lor) (Pack.one Pack.lor) V G)
    (m : Band (Pack.one Pack.lor) (Pack.one Pack.lor) R S)
    (eq : highDiff₀Op ⊚ H + G ⊚ highDiffOp = 1 + S)
    {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₁ (lagPast p) x) :
    highDiff₀ (U x) p + V (highDiff x) p = x p + R x p :=
  ((k.post (line_first first_highDiff₀)).add
    (l.pre (line_first first_highDiff))).transfer (.add .one m.line.weaken) eq hp hm.pw
      (fun hc => hc.mends hm (fun _ => rfl))

theorem local_high₂
    {U V R H G S}
    (k : Band (Pack.two Pack.lor) (Pack.one Pack.lor) U H)
    (l : Band (Pack.one Pack.lor) (Pack.two Pack.lor) V G)
    (m : Band (Pack.two Pack.lor) (Pack.two Pack.lor) R S)
    (eq : highDiffOp ⊚ H + G ⊚ highDiff₂Op = 1 + S)
    {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₂ (lagPast p) x) :
    highDiff (U x) p + V (highDiff₂ x) p = x p + R x p :=
  ((k.post (line_first first_highDiff)).add
    (l.pre (line_first first_highDiff₂))).transfer (.add .one m.line.weaken) eq hp hm.pw
      (fun hc => hc.mends hm (fun _ => rfl))

theorem local_lr
    {U V A B}
    (k : Band (Pack.one (Pack.one Pack.alg)) (Pack.one Pack.alg) U A)
    (l : Band (Pack.one Pack.alg) (Pack.one Pack.alg) V B)
    (eq : A ⊚ connGradOp + B = 1)
    {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₀ (lagPast p) x) :
    U (connGrad x) p + V x p = x p :=
  ((k.pre (line_first first_connGrad)).add l.line.weaken).transfer .one eq hp hm.pw
    (fun hc => hc.mends hm (fun _ => rfl))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim
