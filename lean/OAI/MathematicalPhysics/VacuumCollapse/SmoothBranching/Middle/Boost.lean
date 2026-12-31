module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Horn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.AttachChosen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Strong comparison; middle and far propagation from the deck

For wide launches, direct comparison with the reference worked (see
`Middle.Solve`, `Middle.GateJets`). For strong launches, we also need to
account for mass change and boost, without asking for any specific rate
at which these parameters converge.

Take a copy of the reference with the new mass by constant metric
scaling, and change coordinates on its static tail, interpolating
between the old coordinates at the gate and the desired boost in
isotropic coordinates at the bottom. This gives a `Comparison`. The
copy need not be in the new data coordinates globally, or quantifiably
close to the new data away from the tail. But the strong weight works
on the tail: indeed the bottom data of the copy there are the **exact**
comparison model used in specifying the launches.

The second part (Canvas and Helm) returns to the wide case with
the aim of getting improved estimates on the data that are additionally
Model AF.

We finish by assembling instances used downstream, as specified in
`Middle.DeckAPI` and `Middle.Model.Chord`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

section
open Static.API

/-! ## Tools for vacuum comparisons -/

variable {ι : Type} {l : Filter ι} {k : ℕ∞ω} {p : V 4}

lemma Background.mkVac {g : ι → Met} {g₀ : Met} (ht : TendsCAt k l g g₀ p)
    (hs : Sliced (g₀ p)) (hv : ∀ᶠ j in l ×ˢ 𝓝 p, VacAt 3 (g j.1) j.2) :
    Background k l g g₀ p := by
  exact ⟨ht, hs, hv.eventually_snd.mono fun _ hv => vac_reg le_rfl hv⟩

lemma Background.congr {g g' : ι → Met} {g₀ g₀' : Met} (h : Background k l g g₀ p)
    (e : ∀ᶠ j in l ×ˢ 𝓝 p, g j.1 j.2 = g' j.1 j.2)
    (e₀ : g₀ =ᶠ[𝓝 p] g₀') :
    Background k l g' g₀' p := by
  refine .mkVac (h.tends.congr e e₀) (e₀.self_of_nhds ▸ h.sliced) ?_
  filter_upwards [h.ev, e.eventually_snd] with j hv he
  exact VacAt.congr ⟨hv.1.cd, hv.1.sliced, hv.2⟩ (EventuallyEq.symm he)

variable {m G : ℝ}

lemma Background.iso [Static.API] [CurvatureAPI] {μ : ι → ℝ} (hμ : Tendsto μ l (𝓝 m))
    {f : ι → V 4 → V 4} {f₀ : V 4 → V 4}
    (hf : TendsCAt ∞ l f f₀ p)
    (hr : |m| / 2 < rad (sp (f₀ p)))
    (hs : Sliced (Coord.pullback f₀ (Static.iso m) p)) :
    Background ∞ l (fun i => Coord.pullback (f i) (Static.iso (μ i)))
      (Coord.pullback f₀ (Static.iso m)) p := by
  have t := (iso_tends hμ hr).pullMetric hf
  refine .mkVac t hs ?_
  have er := (hμ.comp (tendsto_fst (g := 𝓝 p))).abs.div_const 2 |>.eventually_lt
    (((continuous_rad.comp continuous_sp).tendsto _).comp hf.tendsto) hr
  filter_upwards [er, t.tendsto.eventually hs.eventually_symm,
    t.eventually_contDiffAt (k := 3) (by decide) (by decide),
    hf.eventually_contDiffAt (k := 3) (by decide) (by decide)] with j er es cd fd
  simp only [Function.comp_apply] at er
  have iso := isoFacts er
  have s := es (iso.sliced.isSymm.pull _)
  refine ⟨cd, s, ?_⟩
  have d := s.det_ne
  rw [Coord.pullback, det_pull] at d
  have df := (pow_ne_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (left_ne_zero_of_mul d)
  rw [CurvatureAPI.ricci_pullback (iso.metric.of_le (by decide)) fd df,
    Coord.pullback, iso.ricci, zero_pull]

namespace Slide
open Strong

/-- Slide the static coordinates of the ramp. (χ = 0: dilation,
χ = 1: boost.) -/
def map (m G : ℝ) (c : ℝ) (b : V 3) (χ : V 4 → ℝ) (p : V 4) : V 4 :=
  c • coord m G p + χ p • (boost b (coord m G p) - c • coord m G p)

def met (m G c : ℝ) (b : V 3) (χ : V 4 → ℝ) : Met :=
  Coord.pullback (map m G c b χ) (Static.iso (c * m))

variable {χ : V 4 → ℝ}

lemma boost_tends {b : ι → V 3} (hb : Tendsto b l (𝓝 0)) (p : V 4) :
    TendsCAt ∞ l (fun i => boost (b i)) id p := by
  rw [show (id : V 4 → V 4) = boost 0 from (funext boost_zero).symm]
  exact ((tendsCAt_const hb).prodMk tendsCAt_id).post contDiff_boost.contDiffAt

lemma met_bg [Static.API] [CurvatureAPI] {c u : ι → ℝ} {b : ι → V 3}
    (hu : Tendsto u l (𝓝 m)) (hc : Tendsto c l (𝓝 1)) (hb : Tendsto b l (𝓝 0))
    (hχ : ContDiffAt ℝ ∞ χ p) (r : OnRamp m G p) :
    Background ∞ l (fun i => met (u i) G (c i) (b i) χ) (rampMet m G) p := by
  have co := r.coord_tends.reindex hu
  have k := (tendsCAt_const hc).smul co
  have t : TendsCAt ∞ l (fun i => map (u i) G (c i) (b i) χ) (coord m G) p := by
    simpa only [one_smul, id_eq, sub_self, smul_zero, add_zero] using!
      k.add (hχ.tendsCAt.smul ((co.andThen (boost_tends hb _)).sub k))
  have hcu := hc.mul hu
  rw [one_mul] at hcu
  exact (Background.iso hcu t r.coord_rad (r.coord_metric.symm ▸ r.sliced)).congr
    (.of_forall fun _ => rfl) (r.eventually.mono fun _ s => s.coord_metric)

variable [Static.API] {c : ℝ} {b : V 3}

lemma met_zero (r : OnRamp m G p) (hc : 0 < c) (hχ : ∀ᶠ x in 𝓝 p, χ x = 0) :
    met m G c b χ p = c ^ 2 • rampMet m G p := by
  have e : map m G c b χ =ᶠ[𝓝 p] c • coord m G := hχ.mono fun _ h => by
    rw [map, h, zero_smul, add_zero]; rfl
  rw [met, (Coord.pullback_congr e _).self_of_nhds, iso_smul_metric r.coord_diff hc, r.coord_metric]

def fresh (m : ℝ) (b : V 3) : Met :=
  Coord.pullback (boost b) (Static.iso m)

omit [Static.API] in
lemma boost_diff (b : V 3) (p : V 4) : DifferentiableAt ℝ (boost b) p :=
  (contDiff_boost.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) p

lemma met_one (r : OnRamp m G p) (hχ : ∀ᶠ x in 𝓝 p, χ x = 1) :
    met m G c b χ p = Coord.pullback (coord m G) (fresh (c*m) b) p := by
  have e : map m G c b χ =ᶠ[𝓝 p] boost b ∘ coord m G := hχ.mono fun _ h => by
    rw [map, h, one_smul, add_sub_cancel]; rfl
  rw [met, (Coord.pullback_congr e _).self_of_nhds, Coord.pullback_comp (boost_diff ..) r.coord_diff]
  rfl

omit [Static.API] in
lemma fresh_zero (m : ℝ) : fresh m 0 = Static.iso m := by
  rw [fresh, show boost 0 = id from funext boost_zero, Coord.pullback_id]

lemma fresh_scale {R : ℝ} (hR : 0 < R) (m : ℝ) (b : V 3) (p : V 4) :
    fresh (R*m) b (R • p) = fresh m b p := by
  have e := (boost_diff b (R • p)).hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul R)
  have he : boost b ∘ (fun p => R • p) = R • boost b := funext (boost_smul b R)
  have d : jacmat (boost b) (R • p) = jacmat (boost b) p := by
    change HasFDerivAt (boost b ∘ (fun p => R • p)) _ p at e
    rw [he] at e
    have eq := e.unique ((boost_diff b p).hasFDerivAt.const_smul R)
    ext i j
    have ev : fderiv ℝ (boost b) (R • p) (R • Pi.single j 1)
        = R • fderiv ℝ (boost b) p (Pi.single j 1) :=
      DFunLike.congr_fun eq (Pi.single j 1)
    rw [map_smul, smul_right_inj hR.ne'] at ev
    exact congrFun ev i
  rw [fresh, fresh, Coord.pullback, d, boost_smul, iso_smul _ _ hR]
  rfl

lemma fresh_reg_scale {R : ℝ} (hR : 0 < R) (h : Reg k (fresh m b) p) :
    Reg k (fresh (R*m) b) (R • p) := by
  have cd : ContDiff ℝ k (fun x : V 4 => R⁻¹ • x) := contDiff_const.fun_smul contDiff_id
  have e : fresh (R*m) b = fresh m b ∘ (fun x => R⁻¹ • x) :=
    funext fun x => by simpa only [smul_inv_smul₀ hR.ne'] using! fresh_scale hR m b (R⁻¹ • x)
  have h' : Reg k (fresh m b) (R⁻¹ • R • p) := by rwa [inv_smul_smul₀ hR.ne']
  rw [e]
  exact ⟨h'.cd.comp _ cd.contDiffAt, cd.continuous.continuousAt.eventually h'.ev⟩

lemma fresh_ev [CurvatureAPI] {a : ℕ → ℝ} {b : ℕ → V 3} (ha : Tendsto a atTop (𝓝 m))
    (hb : Tendsto b atTop (𝓝 0)) (hp : sp p ≠ 0) :
    ∀ᶠ j in both ×ˢ 𝓝 p, Reg 1 (fresh (a j.1.1) (b j.1.1)) (j.1.2 • j.2) := by
  have t : Tendsto (fun i => a i.1 / i.2) both (𝓝 0) :=
    (ha.comp tendsto_fst).div_atTop tendsto_snd
  have hr : |(0 : ℝ)| / 2 < rad (sp p) := by simpa using (rad_pos_iff.mpr hp)
  have bg := Background.iso t (boost_tends (hb.comp tendsto_fst) p) hr
    (by rw [Coord.pullback_id]; exact (isoFacts hr).sliced)
  filter_upwards [bg.ev, tendsto_fst.eventually both_pos] with j hj rj
  rw [← mul_div_cancel₀ (a j.1.1) rj.ne']
  exact fresh_reg_scale rj (hj.1.of_le (by decide))

def gateMask (p : V 4) := Real.smoothTransition (2 - 3 * p 0)

omit [Static.API] in
lemma gm_cd : ContDiff ℝ ∞ gateMask :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_apply _ _ _)))

lemma map_diff (r : OnRamp m G p) :
    DifferentiableAt ℝ (map m G c b gateMask) p :=
  (r.coord_diff.const_smul c).add ((gm_cd.differentiable (by decide) p).smul
    (((boost_diff ..).comp _ r.coord_diff).sub (r.coord_diff.const_smul c)))

lemma met_scale (r : OnRamp m G p) {R : ℝ} (hR : 0 < R) :
    scale R (met (R*m) G c b gateMask) p = met m G c b gateMask p := by
  rw [met, met, show c * (R*m) = R * (c*m) by ring]
  refine scale_iso hR (map_diff r) (map_diff (r.dil hR)) (r.eventually.mono ?_) _
  intro x s
  rw [Function.comp_apply, Pi.smul_apply, map, map, s.coord_dil hR, boost_smul,
    smul_add, smul_comm R (gateMask x), smul_sub R, smul_comm R c]; rfl

end Slide

/-! ## Strong comparison -/

namespace Slide

structure Cut (B : Base) (m d : ℝ) : Prop where
  pos : 0 < B.G
  gate : B.G ≤ 1
  mass : 0 < m
  far : 20000 * m ≤ d
  ref {p : V 4} : d < rad (sp p) → B.gm p = rampMet m B.G p

/-- Outside a fixed radius we can use `met`, turning on the boost
beyond a second fixed radius. -/
def mask (d : ℝ) (p : V 4) : ℝ :=
  gateMask p * Real.smoothTransition (rad (sp p) - (d + 2))

def splice (B : Base) (m d c : ℝ) (b : V 3) (p : V 4) : Mat 4 4 :=
  if d < rad (sp p) then met m B.G c b (mask d) p else c ^ 2 • B.gm p

variable {B : Base} {d : ℝ}

lemma Cut.ramp (h : Cut B m d) (hp : p 0 ∈ period 1 (B.G/32)) (hr : d < rad (sp p)) :
    OnRamp m B.G p :=
  ⟨h.pos, h.gate, ⟨h.mass.le, h.far.trans_lt hr⟩, hp⟩

lemma mask_cd (d : ℝ) (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ (mask d) p :=
  gm_cd.contDiffAt.mul (Real.smoothTransition.contDiff.contDiffAt.comp _
    (((contDiffAt_rad hp).comp _ contDiff_sp.contDiffAt).sub contDiffAt_const))

lemma open_rad (d : ℝ) : IsOpen {p : V 4 | d < rad (sp p)} :=
  isOpen_lt continuous_const (continuous_rad.comp continuous_sp)

lemma splice_far {c : ℝ} {b : V 3} (hp : d + 3 < rad (sp p)) :
    splice B m d c b p = met m B.G c b gateMask p := by
  rw [splice, ite_eq_left (by rarith [hp]), met, met]
  apply (Coord.pullback_congr _ _).self_of_nhds
  filter_upwards [(open_rad _).eventually_mem hp] with x hx
  change d + 3 < _ at hx
  rw [map, map, mask, Real.smoothTransition.one_of_one_le (by rarith [hx]), mul_one]

def field (B : Base) (m d : ℝ) (c : ℕ → ℝ) (b : ℕ → V 3) (n : ℕ) : Met :=
  splice B m d (c n) (b n)

lemma bg_mul {K : ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) (hk : 3 ≤ K)
    (hv : ∀ᶠ x in 𝓝 p, VacAt K B.gm x) :
    Background K atTop (multiple B c) B.gm p := by
  have t := hv.self_of_nhds
  refine .mkVac ?_ t.sliced ?_
  · simpa only [one_pow, one_smul] using!
      (tendsCAt_const (hc.pow 2)).smul t.cd.tendsCAt
  · filter_upwards [tendsto_fst.eventually (hc.eventually (lt_mem_nhds zero_lt_one)),
      tendsto_snd.eventually hv] with j hp hj
    exact (hj.of_le hk).smul (pow_pos hp _)

namespace Cut

variable [Static.API] (h : Cut B m d)
include h

lemma splice_near {c : ℝ} {b : V 3} (hc : 0 < c)
    (hp : p 0 ∈ period 1 (B.G/32)) (hn : rad (sp p) < d + 2) :
    splice B m d c b p = c ^ 2 • B.gm p := by
  rw [splice]
  split_ifs with hr; swap; · rfl
  rw [h.ref hr]
  apply met_zero (h.ramp hp hr) hc
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds hn)] with x hx
  change rad (sp x) < d + 2 at hx
  rw [mask, Real.smoothTransition.zero_of_nonpos (by rarith [hx]), mul_zero]

variable {K : ℕ} {c : ℕ → ℝ} {b : ℕ → V 3}
    (hc : Tendsto c atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
include hc hb

lemma core [CurvatureAPI] (hk : 3 ≤ K)
    (hp : p 0 ∈ period 1 (B.G/32)) (hv : ∀ᶠ x in 𝓝 p, VacAt K B.gm x) :
    Background K atTop (field B m d c b) B.gm p := by
  rcases le_or_gt (rad (sp p)) d with hi | hr
  · refine (bg_mul hc hk hv).congr ?_ .rfl
    have hn : rad (sp p) < d + 2 := by rarith [hi]
    filter_upwards [tendsto_fst.eventually (hc.eventually (lt_mem_nhds zero_lt_one)),
      tendsto_snd.eventually ((continuous_apply _).continuousAt.eventually
        (isOpen_Ioo.eventually_mem hp)),
      tendsto_snd.eventually ((continuous_rad.comp continuous_sp).continuousAt.eventually
        (gt_mem_nhds hn))] with j hj jp jn
    exact (h.splice_near hj jp jn).symm
  · have r := h.ramp hp hr
    refine ((met_bg tendsto_const_nhds hc hb (mask_cd d r.outer.ne_zero) r).congr ?_
      ((open_rad _).eventually_mem hr |>.mono fun _ hx => (h.ref hx).symm)).of_le ?_
    · filter_upwards [tendsto_snd.eventually ((open_rad _).eventually_mem hr)] with j hj
      exact (ite_eq_left hj).symm
    exact WithTop.coe_le_coe.mpr le_top

lemma tail [CurvatureAPI] (hp : p ∈ coneSlab 1 (B.G/32)) :
    Background ∞ both (distant (field B m d c b)) (rampMet 0 B.G) p := by
  have r := ramp_flat h.pos h.gate hp
  have t : Tendsto (fun i => m / i.2) both (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_snd
  refine (met_bg t (hc.comp tendsto_fst) (hb.comp tendsto_fst) gm_cd.contDiffAt r).congr ?_ .rfl
  filter_upwards [r.at_scale h.mass.le tendsto_snd, tendsto_fst.eventually both_pos,
    (rad_dil tendsto_snd hp.2).eventually (eventually_gt_atTop (d + 3))] with j rj hj hn
  rw [← met_scale rj hj, mul_div_cancel₀ _ hj.ne']
  exact scale_eq (splice_far hn).symm

omit hb in
lemma gate_track (hp : p ∈ nearGate 1 (B.G/32)) :
    ∀ᶠ j in both ×ˢ 𝓝 p, distant (field B m d c b) j.1 j.2 = distant (multiple B c) j.1 j.2 := by
  filter_upwards [tendsto_fst.eventually (tendsto_fst.eventually (hc.eventually
    (lt_mem_nhds zero_lt_one))), tendsto_snd.eventually ((nearGate_open ..).eventually_mem hp),
    (rad_dil tendsto_snd hp.2).eventually (eventually_gt_atTop (d + 3))] with j hj jp jn
  let q := Static.dil j.1.2 j.2
  have qr : d < rad (sp q) := (lt_add_of_pos_right _ (by positivity : (0:ℝ)<3)).trans jn
  have qp : q 0 ∈ period 1 (B.G/32) := (nearGate_coneSlab zero_le_one jp).1
  apply scale_eq
  change splice _ _ _ _ _ q = (_:ℝ) • B.gm q
  rw [splice_far jn, h.ref qr]
  apply met_zero (h.ramp qp qr) hj
  have hi : (2:ℝ)/3 < q 0 := by
    change _ < j.2 0
    rarith [h.gate, (abs_lt.mp jp.1).1]
  filter_upwards [(continuous_apply _).continuousAt (lt_mem_nhds hi)] with y hy
  change 2/3 < y 0 at hy
  exact Real.smoothTransition.zero_of_nonpos (by rarith [hy])

variable {x : V 3}

omit hc hb in
lemma slice_eq [SecondAPI] {m' : ℝ} (hm : 0 < m') (b' : V 3)
    (hr : d < rad x) (hs : 3*m' ≤ rad x)
    (hf : Reg 1 (fresh m' b') (tx 0 x))
    {g : Met} (hg : g =ᶠ[𝓝 (tx 0 x)] Coord.pullback (coord m B.G) (fresh m' b')) :
    Coord.sliceData g 0 x = Strong.model m' b' x := by
  have r : OnRamp m B.G (tx 0 x) :=
    h.ramp (period_subset (div_pos h.pos (by positivity)) ⟨le_rfl, zero_le_one⟩) hr
  rw [Strong.model_far hm _ hs, Coord.sliceData_congr hg]
  exact Coord.sliceData_pullback hf.metric hf.sliced (r.coord_cd.of_le (by decide))
    (r.outer.eventually.mono fun _ hx => coord_bottom _ hx) r.coord_pos

omit hc hb in
lemma ref_data [SecondAPI] (hr : d < rad x) :
    Coord.sliceData B.gm 0 x = Strong.model m 0 x := by
  apply h.slice_eq h.mass _ hr (by rarith [hr, h.mass, h.far])
  · rw [fresh_zero]
    have hp : |m| / 2 < rad (sp (tx 0 x)) := by
      rw [abs_of_pos h.mass, sp_tx]
      rarith [h.mass, h.far, hr]
    exact ⟨(isoFacts hp).metric.contDiffAt.of_le (by decide),
      ((open_rad _).eventually_mem hp).mono fun _ h => (isoFacts h).sliced⟩
  · rw [fresh_zero]
    have hp : d < rad (sp (tx 0 x)) := hr
    have r := h.ramp (period_subset (div_pos h.pos (by positivity)) ⟨le_rfl, zero_le_one⟩) hp
    filter_upwards [(open_rad _).eventually_mem hp, r.eventually] with p hp r
    rw [r.coord_metric, h.ref hp]

/-- The comparison induces the correct model data on the end. -/
lemma data [CurvatureAPI] [SecondAPI] (hx : x ≠ 0) :
    ∀ᶠ j in both ×ˢ 𝓝 x,
      Coord.sliceData (field B m d c b j.1.1) 0 (j.1.2 • j.2) =
        Strong.model (c j.1.1 * m) (b j.1.1) (j.1.2 • j.2) := by
  have ev := fresh_ev (hc.mul_const m) hb (p := tx 0 x) hx
  filter_upwards [(tendsto_fst.prodMk ((continuousAt_const.tx continuousAt_id).tendsto.comp
    tendsto_snd)).eventually ev,
    tendsto_fst.eventually (tendsto_fst.eventually (hc.eventually (Ioo_mem_nhds zero_lt_one
      (by rarith : (1:ℝ) < 2)))),
    (rad_scaled (tendsto_snd.comp tendsto_fst) tendsto_snd hx).eventually
      (eventually_gt_atTop (d + 3))] with j hj cj rj
  let p := tx 0 (j.1.2 • j.2)
  change d + 3 < rad (j.1.2 • j.2) at rj
  change c j.1.1 ∈ Ioo 0 2 at cj
  have hr : d < rad (j.1.2 • j.2) := by rarith [rj]
  refine h.slice_eq (mul_pos cj.1 h.mass) _ hr (by rarith [hr, h.far, h.mass, cj.2 * h.mass]) ?_ ?_
  · simpa only [Function.comp_apply, id_eq, ← tx_smul, mul_zero] using hj
  · have r : OnRamp m B.G p :=
      h.ramp (period_subset (div_pos h.pos (by positivity)) ⟨le_rfl, zero_le_one⟩) hr
    have gm : ∀ᶠ q in 𝓝 p, gateMask q = 1 := by
      have hp : p 0 < 1 / 3 := by unfold p; rw [tx_zero]; positivity
      filter_upwards [(continuous_apply _).continuousAt (gt_mem_nhds hp)] with q hq
      change q 0 < 1 / 3 at hq
      exact Real.smoothTransition.one_of_one_le (by rarith [hq])
    change d + 3 < rad (sp p) at rj
    filter_upwards [r.eventually, gm.eventually_nhds, (open_rad _).eventually_mem rj]
      with q rq gq hq
    exact (splice_far hq).trans (met_one rq gq)

end Cut
end Slide

/-! ## Data from the deck -/

open scoped Assembly.Target
variable [Run]

namespace Voyage

abbrev K := Run.r + 5000

abbrev order := Launch.order Run.r

private lemma gap : K + 4 ≤ order :=
  Nat.add_le_add_left (by decide : 5004 ≤ 11000) Run.r

/-- From launch convergence to data comparison on the scaled end. -/
lemma zoom_tail {s : Bool} {g : ℕ → Met} {d e : ℕ → Data}
    (hd : ∀ᶠ n in atTop, ContDiff ℝ order (e n))
    (ht : Tendsto (fun n => if s then strongSq order (e n) else wideSq order (e n)) atTop (𝓝 0))
    (he : ∀ z, z ≠ 0 → ∀ᶠ j in both ×ˢ 𝓝 z,
      e j.1.1 (j.1.2 • j.2) = (d j.1.1 - Coord.sliceData (g j.1.1) 0) (j.1.2 • j.2)) :
    DataTail K s g d := by
  have t := Data.tendsCOn_zoom K (if s then 3 else 1) _ gap hd (by cases s <;> exact ht)
  intro z hz
  refine (t _ hz).congr ?_ .rfl
  filter_upwards [he z hz, tendsto_fst.eventually both_pos] with j ej rj
  have p : √j.1.2 ^ (if s then 3 else 1 : ℕ) = weight s j.1 := by
    cases s
    · exact pow_one _
    · exact (pow_succ _ 2).trans (by rw [Real.sq_sqrt rj.le]; rfl)
  rw [p, Pi.smul_apply, Data.zoom, Data.h, Data.k, ej]

variable [Deck]

section
variable [DeckOK] [BaseStation] [ECore] [LaunchBase] [DeckMatch] [Folds] [FoldsOK]

lemma starts : Starts Deck.ref K Folds.data := by
  refine ⟨FoldsOK.vac.mono fun _ hv _ hz => (hv _ (DeckMatch.region hz)).2, ?_⟩
  intro z hz
  have kk : K ≤ Run.foldOrder := Nat.add_le_add_left (by decide : 5000 ≤ 9900) _
  exact ((FoldsOK.tends _ (DeckMatch.region hz)).of_le (Nat.cast_le.mpr kk)).congr
    (.of_forall fun _ => rfl)
    (((DeckOK.geom.region_open _).eventually_mem hz).mono fun _ hx => (DeckMatch.data hx).symm)

open World in
lemma far {z : V 3} (hz : z ≠ 0) :
    ∀ᶠ j in both ×ˢ 𝓝 z,
      Folds.data j.1.1 (j.1.2 • j.2) = Run.d j.1.1 (j.1.2 • j.2) ∧
      Coord.sliceData Deck.ref.gm 0 (j.1.2 • j.2) = LaunchBase.ref (j.1.2 • j.2) := by
  have r : Tendsto (fun j => rad (j.1.2 • j.2)) (both ×ˢ 𝓝 z) atTop :=
    rad_scaled (tendsto_snd.comp tendsto_fst) tendsto_snd hz
  filter_upwards [tendsto_fst.eventually (tendsto_fst.eventually FoldsOK.leg),
    DeckOK.geom.tail_lt r Deck.ref.hi, r.eventually (eventually_gt_atTop (radiusAt (1/4)))]
    with j leg hj rj
  have hx := (not_iff_not.mpr (radClock_le_iff (by rarith : (-75:ℝ) ≤ 1/4))).mpr rj.not_ge
  exact ⟨leg _ (not_le.mp hx), (DeckMatch.data hj).trans (Panel.foldData_leg (not_le.mp hx))⟩

end

omit [Deck] in
lemma launch_cd [LaunchBase] [LaunchConvergence] :
    ContDiff ℝ order LaunchBase.ref ∧ ∀ᶠ n in atTop, ContDiff ℝ order (Run.d n) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x => (LaunchConvergence.tendsC x).contDiffAt,
    LaunchConvergence.wide.mono fun _ h => h.cd.of_le (WithTop.coe_le_coe.mpr le_top)⟩

variable [DeckOK] [RestMass] [DeckStatic]

open RestMass

omit [Run] [DeckOK] in
private lemma mass_pos : 0 < μ := DeckStatic.pos

lemma exists_cut : ∃ d, Slide.Cut Deck.ref μ d := by
  obtain ⟨d, hd⟩ := DeckStatic.tail.metric
  exact ⟨max (20000 * μ) d, DeckOK.geom.pos, DeckStatic.tail.gate, mass_pos,
    le_max_left .., fun hp => hd _ (lt_of_le_of_lt (le_max_right ..) hp)⟩

omit [RestMass] [DeckStatic] in
lemma ok : Deck.ref.Ok 1 K := DeckOK.geom

abbrev limit := rampMet 0 Deck.ref.G

lemma high_end [Static.API] [CurvatureAPI] :
    Deck.ref.End 1 K limit :=
  end_static ok DeckStatic.tail

section

variable [BaseStation] [ECore] [LaunchBase] [DeckMatch] [Folds] [FoldsOK] [LaunchConvergence]
  [LaunchMode] [StrongConvergence]

omit [RestMass] [DeckStatic] [LaunchMode] [StrongConvergence] in
lemma wide : WideTail Deck.ref K Folds.data := by
  apply zoom_tail (s := false) (g := fun _ => Deck.ref.gm)
    (launch_cd.2.mono fun _ cd => cd.sub launch_cd.1) LaunchConvergence.tends
  exact fun _ hz => (far hz).mono fun _ hj => congrArg₂ (· - ·) hj.1.symm hj.2.symm

open LaunchMode

def factor (n : ℕ) := LaunchMode.m n / μ

variable [Static.API] [CurvatureAPI] [SecondAPI] [Launch.StrongLift]

lemma strong_tail (hs : strong = true) (hc : Tendsto factor atTop (𝓝 1))
    {d : ℝ} (h : Slide.Cut Deck.ref μ d) :
    DataTail K true (Slide.field Deck.ref μ d factor b) Folds.data := by
  refine zoom_tail ?_ (StrongConvergence.tends hs) ?_
  · filter_upwards [launch_cd.2, (StrongConvergence.mass hs).eventually (lt_mem_nhds mass_pos)]
      with n hd hp
    have lo : (order:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact (hd.sub ((Launch.StrongLift.contDiff_model hp _).of_le lo)).sub
      (launch_cd.1.sub ((Launch.StrongLift.contDiff_model mass_pos _).of_le lo))
  · intro z hz
    filter_upwards [far hz, h.data hc (StrongConvergence.boost hs) hz,
      (rad_scaled (tendsto_snd.comp tendsto_fst) tendsto_snd hz).eventually (eventually_gt_atTop d)]
      with j hj ej rj
    have cm : factor j.1.1 * μ = LaunchMode.m j.1.1 := div_mul_cancel₀ _ mass_pos.ne'
    change d < rad (j.1.2 • j.2) at rj
    simp only [Pi.sub_apply, ej, cm, ← hj.1, ← hj.2, h.ref_data rj, sub_self, sub_zero]

lemma comparison (hs : strong = true) :
    ∃ c, Tendsto c atTop (𝓝 1) ∧
      ∃ g, Comparison Deck.ref 1 K strong c g limit Folds.data := by
  have hk : 3 ≤ K := (by decide : 3 ≤ 5000).trans (Nat.le_add_left _ _)
  rw [hs]
  have hc : Tendsto factor atTop (𝓝 1) := by
    simpa only [div_self mass_pos.ne'] using! (StrongConvergence.mass hs).div_const μ
  have hb := StrongConvergence.boost hs
  obtain ⟨d, h⟩ := exists_cut
  obtain ⟨ε, he, v⟩ := high_end.vac
  have hg : 0 < Deck.ref.G / 32 := div_pos h.pos (by positivity)
  refine ⟨factor, hc, Slide.field Deck.ref μ d factor b, ⟨_, lt_min he hg, ?_⟩,
    ⟨_, hg, fun _ hp => (h.tail hc hb hp).of_le (WithTop.coe_le_coe.mpr le_top)⟩,
    strong_tail hs hc h, _, hg, fun _ => h.gate_track hc⟩
  intro p hp
  exact h.core hc hb hk (period_mono (min_le_right ..) hp.1)
    (((ok.slab_open _ ε).eventually_mem ⟨period_mono (min_le_left ..) hp.1, hp.2⟩).mono
      fun _ => v _)

end
end Voyage

end

/-!
# Canvas: diagonal choice of comparison metrics

To fit datum-specific models through low orders while retaining the full
high-order end control provided by the wide argument, we change comparison
metrics far enough out (hence also the gauge for solving the middle).

* First we show the input conditions are stable under changes small
  even after applying the weight.
* For each datum the proposed change need only be suitably small at the
  very end, with no uniform estimates. We cut these changes off in such a
  way that they are also jointly small (w.r.t. index and scale of zoom).
-/

/-! ## Stability under changing comparison -/

section
variable {ι : Type} {l : Filter ι} {w : ι → ℝ} {k : ℕ∞ω}
    {g h : ι → Met} {g₀ : Met} {p : V 4}

lemma stable_reg (hp : TendsCAt k l g g₀ p) (hk : 3 ≤ k) (hs : Sliced (g₀ p))
    (hy : ∀ᶠ j in l ×ˢ 𝓝 p, (g j.1 j.2).IsSymm) :
    ∀ᶠ j in l ×ˢ 𝓝 p, Reg 3 (g j.1) j.2 := by
  have ev := hp.tendsto.eventually_sliced hs hy
  exact ((hp.eventually_contDiffAt hk (by decide)).and ev.eventually_snd).mono
    fun _ hi => ⟨hi.1, hi.2⟩

/-- A small, eventually symmetric perturbation. -/
structure Gap (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ) (g h : ι → Met) (p : V 4) : Prop where
  track : Tracks k l w g h p
  symm : ∀ᶠ j in l ×ˢ 𝓝 p, (h j.1 j.2 - g j.1 j.2).IsSymm

lemma Gap.of_le (hp : Gap k l w g h p) {m : ℕ∞ω} (hm : m ≤ k) : Gap m l w g h p :=
  ⟨hp.track.of_le hm, hp.symm⟩

lemma Gap.of_eq (he : ∀ᶠ j in l ×ˢ 𝓝 p, h j.1 j.2 = g j.1 j.2) : Gap k l w g h p :=
  ⟨tendsCAt_fixed.congr (he.mono fun _ hi => by rw [hi, sub_self, smul_zero]; rfl) .rfl,
    he.mono fun _ hi => by rw [hi, sub_self]; exact Matrix.isSymm_zero⟩

lemma Input.shift [SecondAPI] {d : ι → Data}
    (hp : Input k l w g g₀ d p) (hw : Weight l w) (h3 : 3 ≤ k+1) (hk : k ≤ ∞)
    (hg : Gap (k+1) l w g h p) : Input k l w h g₀ d p := by
  have pair : Pair (k+1) l w g h g₀ p :=
    ⟨hp.bg.tends, hg.track.tends hw hp.bg.tends, hg.track⟩
  have hs := hp.bg.sliced
  refine ⟨⟨pair.right, hs, stable_reg pair.right h3 hs ?_, ?_⟩, ?_⟩
  · filter_upwards [hp.bg.ev, hg.symm] with i old diff
    simpa using diff.add old.sliced.isSymm
  · intro m hm
    have hm' : m ≤ ∞ :=
      le_self_add.trans (le_self_add.trans (hm.trans (add_le_add_left hk 1)))
    have t := ((pair.of_le hm).ricci hs hm').track
    exact (TendsCAt.add t (hp.bg.error m hm)).congr (.of_forall fun _ => by
      rw [← smul_add, sub_add_cancel]) (.of_forall fun _ => add_zero _)
  · intro ht
    rw [← tx_sp p, ht] at pair hs
    exact ⟨(pair.sliceData hs hk).track.symm.trans (hp.data ht).track, (hp.data ht).valid⟩

lemma Ready.shift [SecondAPI] {d : ι → Data} {B : Base} {b δ : ℝ} {K : ℕ} {R : ι → ℝ}
    (hp : Ready B b δ K l R w g d g₀ p) (hw : Weight l w)
    (hg : Gap ((K:ℕ∞ω)+10+1+1) l w (rescale R g) (rescale R h) p) :
    Ready B b δ K l R w h d g₀ p := by
  have h3 : (3:ℕ∞ω) ≤ (K:ℕ∞ω)+10 :=
    le_trans (by decide : (3:ℕ∞ω) ≤ 10) le_add_self
  have fin : (K:ℕ∞ω)+10+1 < ∞ := WithTop.coe_lt_coe.mpr (by simp; decide)
  exact ⟨hp.input.shift hw (h3.trans (le_self_add.trans le_self_add)) fin.le hg,
    hp.constrained, hp.guard⟩

end

lemma Loaded.shift [SecondAPI] {d : ℕ → Data} {B : Base} {b δ : ℝ} {K : ℕ}
    {s : Bool} {g h : ℕ → Met} {g₀ : Met} {r : ℝ}
    (hp : Loaded B b δ K s g g₀ d)
    (he : ∀ p, ∀ᶠ j in atTop ×ˢ 𝓝 p, h j.1 j.2 = g j.1 j.2)
    (hr : 0 < r) (hg : ∀ p ∈ coneSlab b r,
      Gap ((K:ℕ∞ω)+10+1+1) both (weight s) (distant g) (distant h) p) :
    Loaded B b δ K s h g₀ d := by
  obtain ⟨ε, hε, core⟩ := hp.core
  obtain ⟨η, hη, tail⟩ := hp.tail
  refine ⟨hp.pos, ⟨ε, hε, fun p hx => (core p hx).shift weight_one ?_⟩,
    min η r, lt_min hη hr, fun p hx => ?_⟩
  · rw [rescale_one, rescale_one]
    exact .of_eq (he p)
  · exact (tail p (coneSlab_mono (min_le_left ..) hx)).shift (weight_ok _)
      (hg p (coneSlab_mono (min_le_right ..) hx))

/-! ## Cutting to the proposed comparison -/

namespace Canvas

def mask (s : ℝ) (p : V 4) : ℝ :=
  Real.smoothTransition (6 * rad (sp p) / (s + rad (sp p)) - 3)

def mix (g h : Met) (s : ℝ) : Met := fun p =>
  mask s p • (h p - g p) + g p

variable {p : V 4} {s R : ℝ}

lemma mix_in (g h : Met) (hp : rad (sp p) < s) : mix g h s p = g p := by
  have hs : 0 < s + rad (sp p) := by rarith [hp, rad_nonneg (sp p)]
  rw [mix, mask, Real.smoothTransition.zero_of_nonpos, zero_smul, zero_add]
  rw [sub_nonpos, div_le_iff₀ hs]
  rarith [hp]

lemma mix_out (g h : Met) (hs : 0 < s) (hp : 2 * s < rad (sp p)) : mix g h s p = h p := by
  rw [mix, mask, Real.smoothTransition.one_of_one_le, one_smul, sub_add_cancel]
  rw [le_sub_iff_add_le, le_div_iff₀ (show 0 < s + rad (sp p) by rarith [hp, hs])]
  rarith [hp]

lemma scale_mix (g h : Met) (hR : 0 < R) :
    scale R (mix g h s) = mix (scale R g) (scale R h) (s/R) := by
  funext p
  have e : mask s (Static.dil R p) = mask (s/R) p := by
    rw [mask, mask, Static.sp_dil, rad_smul, abs_of_pos hR,
      ← mul_div_mul_left (6 * rad (sp p)) _ hR.ne', mul_add, mul_div_cancel₀ _ hR.ne',
      mul_left_comm 6]
  simp only [scale_eq_comp, Function.comp_apply, mix, map_add, map_smul, map_sub, e]

lemma mask_cd (hs : 0 ≤ s) (hp : sp p ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => mask x.1 x.2) (s, p) := by
  have h : ContDiffAt ℝ ∞ (fun x => rad (sp x.2)) (s, p) :=
    (contDiffAt_rad hp).comp (f := sp ∘ Prod.snd) (s, p) (contDiff_sp.comp contDiff_snd).contDiffAt
  exact Real.smoothTransition.contDiff.contDiffAt.comp _
    (((contDiffAt_const.mul h).div (contDiffAt_fst.add h)
      (add_pos_of_nonneg_of_pos hs (rad_pos_iff.mpr hp)).ne').sub contDiffAt_const)

/-- The smallness certificate used on compacta. -/
structure Small (k : ℕ) (ε c : ℝ) (g h : Met) (p : V 4) : Prop where
  cd : ContDiffAt ℝ k (c • (h - g)) p
  bound : jnorm k (c • (h - g)) p ≤ ε
  symm : (h p - g p).IsSymm

variable {k : ℕ} {g h : Met} {ε : ℝ}

lemma small_eq {c : ℝ} (he : 0 ≤ ε) (eq : h =ᶠ[𝓝 p] g) : Small k ε c g h p := by
  have eq' : c • (h - g) =ᶠ[𝓝 p] (0 : Met) :=
    eq.mono fun _ hy => by simp [hy]
  exact ⟨contDiffAt_const.congr_of_eventuallyEq eq',
    by rw [jnorm_congr eq', jnorm_zero_fun]; exact he,
    by rw [eq.self_of_nhds, sub_self]; exact Matrix.isSymm_zero⟩

lemma small_of_gap {ι : Type} {l : Filter ι} {g h : ι → Met} {w : ι → ℝ}
    (he : 0 < ε) (hp : Gap k l w g h p) :
    ∀ᶠ j in l ×ˢ 𝓝 p, Small k ε (w j.1) (g j.1) (h j.1) j.2 := by
  have t := TendsCAt.tendsto_jnorm hp.track le_rfl
  rw [jnorm_zero_fun] at t
  filter_upwards [t.eventually (ge_mem_nhds he),
    TendsCAt.eventually_contDiffAt hp.track le_rfl (by simp), hp.symm] with i hi hc hs
  exact ⟨hc, hi, hs⟩

/-- Uniform smallness, including the auxiliary cutoff parameter on a compact interval. -/
lemma uniform {g h : ℝ → Met} {w : ℝ → ℝ} {K : Set (V 4)}
    (he : 0 < ε) (hK : IsCompact K)
    (hp : ∀ p ∈ K, sp p ≠ 0) (hg : ∀ p ∈ K, Gap k atTop w g h p) (C : ℝ) :
    ∀ᶠ R in atTop, ∀ s ∈ Icc (0:ℝ) C, ∀ p ∈ K,
      Small k ε (w R) (g R) (mix (g R) (h R) s) p := by
  apply isCompact_Icc.eventually_all
  intro s hs
  apply hK.eventually_all
  intro p hx
  let l : Filter (ℝ × ℝ) := atTop ×ˢ 𝓝 s
  suffices t : Gap k l (w ∘ Prod.fst) (g ∘ Prod.fst)
      (fun x => mix (g x.1) (h x.1) x.2) p from small_of_gap he t
  have tm : TendsCAt k l (fun x => mask x.2) (mask s) p :=
    ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).post
      ((mask_cd hs.1 (hp p hx)).of_le (WithTop.coe_le_coe.mpr le_top))
  refine ⟨(tm.smul (TendsCAt.reindex (hg p hx).track tendsto_fst)).congr
    (.of_forall fun _ => ?_) (.of_forall fun _ => smul_zero _), ?_⟩
  · simp only [mix, Function.comp_apply, add_sub_cancel_right]
    exact smul_comm ..
  · filter_upwards [((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd).eventually
      (hg p hx).symm] with i hi
    rw [mix, Function.comp_apply, add_sub_cancel_right]
    exact hi.smul _

variable {w : ℝ → ℝ}

/-- Negligible error on a given compact region at *all* scales:
at smaller scales just be sure the change is cut out entirely. -/
lemma choose_scale {K : Set (V 4)} (he : 0 < ε) (hK : IsCompact K)
    (hp : ∀ p ∈ K, sp p ≠ 0)
    (hg : ∀ p ∈ K, Gap k atTop w (fun R => scale R g) (fun R => scale R h) p)
    {m : ℝ} (hm : 0 < m) :
    ∃ s ≥ m, ∀ R > (0:ℝ), ∀ p ∈ K,
      Small k ε (w R) (scale R g) (scale R (mix g h s)) p := by
  have cont := (continuous_rad (n := 3)).comp continuous_sp
  obtain ⟨c, hc⟩ := hK.bddAbove_image cont.continuousOn
  obtain ⟨C, hCC⟩ := exists_gt (max 0 c)
  obtain ⟨hC, hC'⟩ := max_lt_iff.mp hCC
  obtain ⟨r, hr⟩ := eventually_atTop.1 (uniform he hK hp hg C)
  let s := max m (C*r)
  have hs := hm.trans_le (le_max_left m (C*r))
  refine ⟨s, le_max_left .., fun R hR p hx => ?_⟩
  rw [scale_mix _ _ hR]
  rcases le_or_gt (s/R) C with hsmall|hlarge
  · have hr' : r ≤ R := (mul_le_mul_iff_right₀ hC).mp
      ((le_max_right ..).trans ((div_le_iff₀ hR).mp hsmall))
    exact hr R hr' _ ⟨(div_pos hs hR).le, hsmall⟩ p hx
  · apply small_eq he.le
    have hpx : rad (sp p) < s/R :=
      (hc (mem_image_of_mem _ hx)).trans_lt (hC'.trans hlarge)
    exact (cont.continuousAt.eventually (gt_mem_nhds hpx)).mono fun _ h => mix_in _ _ h

/-- Jointly small comparison, eventually agreeing with the proposed one
on the far end for each datum separately (no uniformity required). -/
theorem diagonal {U : Set (V 4)} (hU : IsOpen U) (hne : ∀ p ∈ U, sp p ≠ 0)
    {g h : ℕ → Met} (hg : ∀ n p, p ∈ U →
      Gap k atTop w (fun R => scale R (g n)) (fun R => scale R (h n)) p) :
    ∃ a : ℕ → Met,
      (∀ p, ∀ᶠ j in atTop ×ˢ 𝓝 p, a j.1 j.2 = g j.1 j.2) ∧
      (∀ p ∈ U, Gap k both (w ∘ Prod.snd) (distant g) (distant a) p) ∧
      (∀ n, ∃ r, ∀ p, r < rad (sp p) → a n p = h n p) := by
  let := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K n := Subtype.val '' (E n)
  have hK n : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have sub n : K n ⊆ U := by rintro _ ⟨p, _, rfl⟩; exact p.2
  let d (n : ℕ) : ℝ := (n:ℝ)+1
  have hd n : 0 < d n := by unfold d; positivity
  have td : Tendsto d atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  choose s hs cut using fun n => choose_scale (inv_pos.mpr (hd n)) (hK n)
    (fun p hp => hne p (sub n hp)) (fun p hp => hg n p (sub n hp)) (hd n)
  let a n := mix (g n) (h n) (s n)
  refine ⟨a, fun p => ?_, fun p hp => ?_, fun n =>
    ⟨2*s n, fun _ hp => mix_out _ _ ((hd n).trans_le (hs n)) hp⟩⟩
  · obtain ⟨c, hc⟩ := exists_gt (rad (sp p))
    filter_upwards [(td.comp tendsto_fst).eventually (eventually_gt_atTop c),
      tendsto_snd.eventually ((continuous_rad.comp continuous_sp).continuousAt.eventually
        (gt_mem_nhds hc))] with i hi hi'
    exact mix_in _ _ (hi'.trans (hi.trans_le (hs _)))
  · obtain ⟨m, hm⟩ := E.exists_mem_nhds (⟨p, hp⟩ : U)
    have hn : K m ∈ 𝓝 p := hU.isOpenMap_subtype_val.image_mem_nhds hm
    have ev : ∀ᶠ i in both ×ˢ 𝓝 p,
        Small k (d i.1.1)⁻¹ (w i.1.2) (distant g i.1) (distant a i.1) i.2 := by
      filter_upwards [(tendsto_fst.comp tendsto_fst).eventually (eventually_ge_atTop m),
        tendsto_fst.eventually both_pos, tendsto_snd.eventually hn] with i hi hr hx
      exact cut _ _ hr _ (image_mono (E.subset hi) hx)
    exact ⟨TendsCAt.of_tendsto_jnorm (ev.mono fun _ h => h.cd)
      (squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) (ev.mono fun _ h => h.bound)
        (td.inv_tendsto_atTop.comp (tendsto_fst.comp tendsto_fst))),
      ev.mono fun _ h => h.symm⟩

end Canvas

/-! ## Flat ramp buffer for patch solves through an arbitrary gate -/

lemma slow_flat [Static.API] [CurvatureAPI] {G : ℝ} (hg : 0 < G) (hG : G ≤ 1) :
    ∃ δ > 0, ∃ ε > 0, ∀ p ∈ coneSlab 1 ε, Slow δ L (rampMet 0 G p) p := by
  obtain ⟨ε, he, he'⟩ := exists_between (by positivity : 0 < G/32)
  let K := {p : V 4 | p 0 ∈ Icc (-ε) (1+ε) ∧ rad (sp p) = 1}
  have hK : IsCompact K := compact_tx isCompact_Icc (isCompact_rad_eq 1)
  have ev : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ p ∈ K, Slow δ L (rampMet 0 G p) p := by
    apply hK.eventually_all
    intro p hp
    have hn := rad_pos_iff.mp (zero_lt_one.trans_eq hp.2.symm)
    have r := ramp_flat hg hG (p := p) ⟨smaller he' hp.1, hn⟩
    have t := (r.vac 2).cd.continuousAt.tendsto.cone_ofSlice r.sliced
      (r.eventually.mono fun _ s => s.sliced.isSymm)
    exact (slow_zero r.sliced).ev (L_cd hn) (t.comp tendsto_snd) tendsto_snd tendsto_fst
  obtain ⟨δ, hδ, h⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, ε, he, fun p hp => ?_⟩
  let q := tx (p 0) (dir (sp p))
  have hR := rad_pos_iff.mpr hp.2
  have eq : Static.dil (rad (sp p)) q = p := by rw [Static.dil_tx, rad_smul_dir, tx_sp]
  have hq : q ∈ K := ⟨⟨hp.1.1.le, hp.1.2.le⟩, by simpa [q] using rad_dir hp.2⟩
  have hn := rad_pos_iff.mp (zero_lt_one.trans_eq hq.2.symm)
  have r := ramp_flat hg hG (p := q) ⟨smaller he' hq.1, hn⟩
  have e := r.scale_ramp hR
  rw [mul_zero] at e
  rw [← eq, ← slow_scale hR hn, e]
  exact h q hq

/-! ## Tracking gate germs for individual ends -/

namespace Gate

variable {G : ℝ} {z : V 3} {D h u : ℝ → Met}

/-- A family of middle solutions admits a comparison with far model D,
witnessed by another family of metrics admitting D as a fit. -/
def Port (G : ℝ) (D u : ℝ → Met) (z : V 3) : Prop :=
  ∃ (M : ℝ → Met) (g₀ : Met),
    Close 104 atTop (massWeight true) 1 G M u g₀ (fun _ => id) (fun _ => id) id z ∧
    (∀ᶠ j in atTop ×ˢ 𝓝 (tx 1 z), VacAt 104 (u j.1) j.2) ∧
    (∀ᶠ j in atTop ×ˢ 𝓝 z, Fits 1 G (M j.1) id (D j.1) j.2)

lemma tx_tendsto (z : V 3) :
    Tendsto (fun j => (j.1, tx 1 j.2)) ((atTop : Filter ℝ) ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (tx 1 z)) :=
  tendsto_fst.prodMk ((continuousAt_const.tx continuousAt_id).tendsto.comp tendsto_snd)

lemma port_weight : Weight atTop (massWeight true) :=
  ⟨(massWeight_tendsto _).eventually (eventually_ne_atTop 0), 0,
    (massWeight_tendsto _).inv_tendsto_atTop⟩

/-- Tracking on far side in case we have fits for both middle metric
families. Add the discrepancy of the two representatives to D, preserving
agreement of germs at nearby gate points. -/
lemma Port.tracks [Eikonal.API] (hp : Port G D u z)
    (hf : ∀ᶠ j in atTop ×ˢ 𝓝 z, Fits 1 G (u j.1) id (h j.1) j.2) :
    ∃ w, Tracks 100 atTop (massWeight true) D w (tx G z) ∧
      LocEq atTop G w h (tx G z) := by
  obtain ⟨M, g₀, hc, _, hd⟩ := hp
  obtain ⟨a, b, _, pair, ea, eb⟩ :=
    Close.rep (k := 100) hc port_weight (by decide) hd hf
  refine ⟨fun R q => b R q - a R q + D R q, ?_, ?_⟩
  · exact TendsCAt.congr pair.track (.of_forall fun _ => by rw [add_sub_cancel_right]) .rfl
  · exact (ea.and eb).mono fun _ hj he =>
      ((hj.1 he).and (hj.2 he)).mono fun _ e => by simp only [e.1, e.2, sub_add_cancel]

lemma seed_id {g : Met} (hg : 0 < G) (hz : z ≠ 0)
    (hv : ∀ᶠ p in 𝓝 (tx 1 z), VacAt 104 g p) :
    Seed 104 1 G g id z :=
  ⟨hg, ⟨hv.self_of_nhds.cd, hv.mono fun _ h => h.sliced⟩,
    contDiffAt_id, hz, by simp [jacmat_id]⟩

lemma select_fit [Eikonal.API] [CurvatureAPI] (hg : 0 < G) (g : Met) :
    ∃ h : Met, ∀ z ≠ 0, (∀ᶠ p in 𝓝 (tx 1 z), VacAt 104 g p) →
      Fits 1 G g id h z ∧ Far.StripVac 100 h (tx G z) := by
  let S := {z | z ≠ 0 ∧ tx 1 z ∈ interior {p | VacAt 104 g p}}
  have hS : IsOpen S :=
    isOpen_ne_fun continuous_id continuous_const |>.inter
      (isOpen_interior.preimage (continuous_const.tx continuous_id))
  have ev z (hz : z ∈ S) : ∀ᶠ p in 𝓝 (tx 1 z), VacAt 104 g p := mem_interior_iff_mem_nhds.mp hz.2
  obtain ⟨h, F, o⟩ := collar hS (injOn_id _) (show 2 ≤ 100 by decide)
    (fun z hz => (seed_id hg hz.1 (ev z hz)).lower (by decide))
    (fun z hz => (ev z hz).mono fun _ hx => hx.ricci)
  refine ⟨h, fun z hz hv => ?_⟩
  obtain ⟨_, b, s⟩ := o z ⟨hz, mem_interior_iff_mem_nhds.mpr hv⟩
  exact ⟨⟨⟨_, b.of_le (by decide)⟩, s.dn⟩, s⟩

lemma strip_congr {k : ℕ} {a b : Met} {p : V 4}
    (ha : Far.StripVac k a p) (eq : b =ᶠ[𝓝 p] a) : Far.StripVac k b p := by
  refine ⟨ha.cd.congr_of_eventuallyEq eq, ?_, ?_⟩
  · filter_upwards [ha.dn, eq] with q h e using e.symm ▸ h
  · have eq' : Far.phys b =ᶠ[𝓝 p] Far.phys a :=
      eq.mono fun _ e => by rw [Far.phys, Far.phys, e]
    filter_upwards [ha.vacuum, eq'.eventuallyEq_nhds] with q h e
    rw [Coord.ricci_congr e]
    exact h

lemma Port.test [Eikonal.API] [CurvatureAPI] (hp : Port G D u z) :
    ∃ w, Tracks 100 atTop (massWeight true) D w (tx G z) ∧
      ∀ᶠ R in atTop, Far.StripVac 100 (w R) (tx G z) := by
  obtain ⟨_, _, hc, hv, _⟩ := id hp
  choose h select using fun R => select_fit hc.seed.gate (u R)
  have ev : ∀ᶠ j in atTop ×ˢ 𝓝 z,
      Fits 1 G (u j.1) id (h j.1) j.2 ∧ Far.StripVac 100 (h j.1) (tx G j.2) := by
    filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hc.seed.ne),
      (tx_tendsto z).eventually hv.eventually_snd]
      with j hn hj using select j.1 j.2 hn hj
  obtain ⟨w, t, e⟩ := hp.tracks (ev.mono fun _ h => h.1)
  refine ⟨w, t, ?_⟩
  filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually ev,
    (tendsto_id.prodMk tendsto_const_nhds).eventually e] with R h e using
    strip_congr h.2 (e rfl)

end Gate

/-!
# Helm: steering Wide propagation to respect models at infinity

* For a single datum with profile we realize a vacuum witness tracking
  the profile locally. This applies also for gate levels arbitrarily close
  to scri, so provides the test property required by Far.
* In a Wide launch, use the diagonal comparison: get both the high-order
  wide controls and (for individual data with model) low-order tracking
  of the profile in the strong weights on gate germs.
* We supply the assembly stage and pass through Far to get the strong
  regularity estimate.
-/

namespace Model

open Far.Model PDE PDE.Ein Gate

variable {B : Base} {G δ : ℝ} {j k : ℕ} {d : Data} {F : Form} {p : V 4} {z : V 3}
  {r : ℝ → Map4} {g : Met}

def zooms (g : Met) : ℝ → Met := fun R => scale R g

lemma zooms_eq {h : Met} (he : ∃ c, ∀ p, c < rad (sp p) → g p = h p) (hp : sp p ≠ 0) :
    ∀ᶠ i in atTop ×ˢ 𝓝 p, zooms g i.1 i.2 = zooms h i.1 i.2 := by
  obtain ⟨c, he⟩ := he
  exact ((rad_dil tendsto_id hp).eventually (eventually_gt_atTop c)).mono fun _ hi =>
    scale_eq (he _ hi)

lemma Reprise.change (h : Reprise j d F G r g)
    {g' : Met} (he : ∃ c, ∀ p, c < rad (sp p) → g' p = g p) :
    Reprise j d F G r g' :=
  { h with
    symmetry := fun hp => ((zooms_eq he hp.2).and (h.symmetry hp)).mono fun _ ⟨e, hy⟩ => by
      unfold zooms at e
      exact e.symm ▸ hy
    high := fun hp => (h.high hp).congr (.of_forall fun _ => rfl)
      ((zooms_eq he hp.2).mono fun _ => Eq.symm)
    low := fun hp => (h.low hp).congr (.of_forall fun _ => rfl)
      ((zooms_eq he hp.2).mono fun _ => Eq.symm) }

lemma Signal.congr (h : Signal j d F) {c : ℝ} {d' : Data}
    (he : ∀ z, c < rad z → d' z = d z) :
    Signal j d' F := by
  refine { h with reprise := ?_ }
  intro G hg
  obtain ⟨r, g, hr⟩ := h.reprise hg
  refine ⟨r, g, { hr with
    trace := fun hz => (hr.trace hz).congr (.of_forall fun _ => rfl) ?_ }⟩
  filter_upwards [(rad_scaled tendsto_fst tendsto_snd hz).eventually (eventually_gt_atTop c)]
    with i hi
  simp only [Data.zoom, Data.h, Data.k, he _ hi]

/-! ## Single-datum realization -/

namespace Reprise

variable (h : Reprise j d F G r g)
include h

lemma symmetric (hp : p ∈ tube G) :
    ∀ᶠ i in atTop ×ˢ 𝓝 p, (target F r i.1 i.2).IsSymm :=
  (h.gauge hp).mono fun _ hd => (hd.toLorentz.isSymm.smul _).pull _

variable [Static.API] (hg : G ∈ Ioo 0 1)
include hg

lemma reg (hp : p ∈ tube G) :
    ∀ᶠ i in atTop ×ˢ 𝓝 p, Reg 3 (target F r i.1) i.2 :=
  stable_reg (h.met hp) (by decide) (ramp_flat hg.1 hg.2.le hp).sliced (h.symmetric hp)

lemma approx (hp : p ∈ tube G) :
    Approx 116 atTop w3 (target F r) (rampMet 0 G) p := by
  refine ⟨(h.met hp).of_le (by decide), (ramp_flat hg.1 hg.2.le hp).sliced, h.reg hg hp, ?_⟩
  intro m hm
  have l : m ≤ 298 :=
    le_self_add.trans (le_self_add.trans (hm.trans (by decide)))
  exact TendsCAt.congr ((h.ricci hp).of_le l)
    (.of_forall fun _ => by simp only [Pi.zero_apply, sub_zero]) .rfl

/-- The comparison target fits `F` (change variables by the ramp map). -/
lemma fit (hp : tx 1 z ∈ tube G) :
    ∀ᶠ i in atTop ×ˢ 𝓝 z, Fits 1 G (target F r i.1) id (F (par i.1)) i.2 := by
  have t := h.ramp_map hp
  have m := (t.JM (r := 0) (by decide)).tendsto
  have outer := (ramp_flat hg.1 hg.2.le hp).outer
  have det := (continuous_id.matrix_det.continuousAt.tendsto.comp m).eventually
    (eventually_ne_nhds (ramp_det hg.2.le outer))
  have hs : jacmat (ramp 0 G) (tx 1 z) 0 0 < 0 := by
    have e := congrFun (d_ramp_t G outer) 0
    simp at e
    rw [e]
    exact sub_neg.mpr (sub_pos.mp (ramp_gap hg.2.le outer))
  have sign := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp m 0) 0).eventually (gt_mem_nhds hs)
  have cd := t.eventually_contDiffAt (show (2:ℕ∞ω) ≤ 300 by decide) (by decide)
  filter_upwards [(tx_tendsto z).eventually
    (cd.and (det.and (sign.and (h.gauge hp).eventually_snd)))]
    with i hi
  obtain ⟨c, d, s, g⟩ := hi
  refine ⟨⟨_, c, d, s, .of_forall fun _ => h.ramp_trace _ _, .rfl⟩, ?_⟩
  have germ : Germ 2 (r i.1) (tx 1 i.2) := ⟨c, d, by decide⟩
  rw [id_eq, ← h.ramp_trace i.1, ← germ.map]
  exact g

variable [SecondAPI] (hB : B.Ok 1 k)
  (hd : ∀ z ∈ B.region B.hi, ∀ᶠ x in 𝓝 z, d.VacAt x)
include hB hd

/-- All the inputs after scaling (first with target, then with proxy). -/
lemma ready (hp : p ∈ tube G) (hs : Slow δ L (rampMet 0 G p) p) :
    Ready B 1 δ 104 atTop id w3 (fun _ => g) (fun _ => d) (rampMet 0 G) p := by
  refine tail_ready hB tendsto_id (.of_forall fun _ => hd) hp.2 ?_ hs
  refine Input.shift (g := target F r) ?_ port_weight (by decide) (by decide)
    ⟨(h.low hp).of_le (by decide), ?_⟩
  · refine ⟨h.approx hg hp, fun _ => ⟨(h.trace hp.2).of_le (by decide), ?_⟩⟩
    filter_upwards [hB.tail_lt (rad_scaled tendsto_fst tendsto_snd hp.2) B.hi] with i hi
    exact (hd _ hi).self_of_nhds.toValidAt.zoom
  · exact ((h.symmetry hp).and (h.symmetric hp)).mono fun _ hi => hi.1.sub hi.2

/-- Strong-weight comparison of canonical solution with target through gate,
in the gauge set by the proxy. -/
lemma port [PDE.Ein.Evolution] [Reduction] [CauchyAPI] [CurvatureAPI]
    (hδ : 0 < δ) (hs : ∃ ε > 0, ∀ p ∈ coneSlab 1 ε, Slow δ L (rampMet 0 G p) p)
    (hz : z ≠ 0) :
    Port G (fun R => F (par R)) (zooms (canonical B 1 δ g d)) z := by
  have slab {η : ℝ} (he : 0 < η) : tx 1 z ∈ coneSlab 1 η :=
    ⟨period_subset he (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩), by simpa⟩
  have hg' : 0 < G/32 := div_pos hg.1 (by positivity)
  obtain ⟨_, he, hs⟩ := hs
  have pass : Pass B 1 δ 104 atTop id w3 (fun _ => g) (fun _ => d)
      (rampMet 0 G) (tx 1 z) :=
    pass_tail zero_le_one hδ (by decide) port_weight (eventually_gt_atTop 0)
      (lt_min hg' he) (fun p hp => h.ready hg hB hd
        (coneSlab_mono (min_le_left ..) hp) (hs _ (coneSlab_mono (min_le_right ..) hp)))
      (slab (half_pos (lt_min hg' he)))
  have vac : ∀ᶠ i in atTop ×ˢ 𝓝 (tx 1 z), VacAt 104 (zooms (canonical B 1 δ g d) i.1) i.2 := by
    filter_upwards [pass.ev.eventually_snd, tendsto_fst.eventually (eventually_gt_atTop 0),
      pass.pair.right.eventually_contDiffAt le_rfl (by decide)] with i hv hR hc
    have hv' : ∀ᶠ x in 𝓝 (Static.dil i.1 i.2), VacAt 104 (canonical B 1 δ g d) x :=
      eventually_of_mem (dil_nhds hR hv) (by rintro _ ⟨_, hx, rfl⟩; exact hx.vac)
    obtain ⟨reg, zero⟩ := vac_reg (by decide) hv'
    exact ⟨hc, sliced_scale hR reg.sliced, reg.ricci_scale hR zero⟩
  have hp := slab hg'
  have r := ramp_flat hg.1 hg.2.le hp
  refine ⟨_, _, ⟨seed_id hg.1 hz (r.eventually.mono fun _ s => s.vac _),
    ⟨(h.met hp).of_le (by decide), pass.pair.right,
      ((h.low hp).of_le (by decide)).trans pass.pair.track⟩,
    Pair.refl tendsCAt_id, ?_⟩, vac, h.fit hg hp⟩
  exact ((h.reg hg hp).and vac).mono fun _ hi => ⟨hi.1.sliced, hi.2.sliced⟩

end Reprise

/-- Try each gate separately; get vacuum witnesses at interior points.
No uniformity as gate level decreases is required. -/
theorem Signal.tests [PDE.Ein.Evolution] [Reduction] [CauchyAPI] [CurvatureAPI] [SecondAPI]
    [Static.API] [Eikonal.API] (h : Signal j d F) (hB : B.Ok 1 k)
    (hd : ∀ z ∈ B.region B.hi, ∀ᶠ x in 𝓝 z, d.VacAt x) :
    Tests F := by
  intro x hx hg
  obtain ⟨_, _, hr⟩ := h.reprise hg
  obtain ⟨_, hδ, hs⟩ := slow_flat hg.1 hg.2.le
  have t := (hr.port hg hB hd hδ hs hx).test
  rw [tx_sp] at t
  exact t

/-! ## Joint wide propagation -/

/-- Individual solution carrying the strengthened gate comparison. -/
def Tuned (G : ℝ) (g : Met) : Prop :=
  ∃ F : Form, Regular F ∧ Tests F ∧
    ∀ z ≠ 0, Port G (fun R => F (par R)) (zooms g) z

/-- Profile available, with suitable gate value and static scaling. -/
def Qualified (G : ℝ) (j : ℕ) (d : Data) : Prop :=
  G ∈ Ioo 0 1 ∧ Unison ∧ ∃ F, Signal j d F

section
variable [Static.API] {m : ℝ} (hm : 0 < m) (ht : B.StaticTail m)
include hm ht

lemma Reprise.gap [Unison] (hg : B.G ∈ Ioo 0 1) (h : Reprise j d F B.G r g) (hp : p ∈ tube B.G) :
    Gap j atTop w1 (zooms B.gm) (zooms g) p := by
  have e := zooms_eq ht.metric hp.2
  refine ⟨((Unison.high hm hg hp j).symm.congr (e.mono fun _ => Eq.symm)
    (.of_forall fun _ => rfl)).trans (h.high hp), ?_⟩
  have r := ramp_flat hg.1 hg.2.le hp
  filter_upwards [h.symmetry hp, e, r.at_scale hm.le tendsto_id,
    tendsto_fst.eventually (eventually_gt_atTop 0)] with i hy ei ri hR
  have eq := ri.scale_ramp hR
  rw [id_eq, mul_div_cancel₀ _ hR.ne'] at eq
  rw [ei, zooms, zooms, eq]
  exact hy.sub ri.sliced.isSymm

lemma propose (j : ℕ) (d : Data) :
    ∃ g, (∀ p ∈ tube B.G, Gap j atTop w1 (zooms B.gm) (zooms g) p) ∧
      (Qualified B.G j d → ∃ F r, Signal j d F ∧ Reprise j d F B.G r g) := by
  by_cases h : Qualified B.G j d
  · obtain ⟨hg, _u, F, hs⟩ := h
    obtain ⟨r, g, hr⟩ := hs.reprise hg
    exact ⟨g, fun _ hp => hr.gap hm ht hg hp, fun _ => ⟨F, r, hs, hr⟩⟩
  exact ⟨B.gm, fun _ _ => .of_eq (.of_forall fun _ => rfl), fun e => (h e).elim⟩

/-- The wide solve with individual enhancements. Use the diagonal
comparison for the joint assertions. Then use the chosen profile (when available)
to get a second estimate on the **same** solution, by the low-order
strong-weight argument. -/
theorem wide [PDE.Ein.Evolution] [Reduction] [CauchyAPI] [CurvatureAPI] [SecondAPI] [Eikonal.API]
    {s : ℕ} {d : ℕ → Data}
    (hk : 10 ≤ k) (hs : k + 12 ≤ s) (hj : k + 12 ≤ j)
    (hB : B.Ok 1 s) (hd : Starts B s d) (hw : WideTail B s d) :
    ∃ u : ℕ → Met, Runs B 1 k u ∧ Traces B u d ∧
      GateTrack B 1 k false (fun _ => 1) u ∧
      ∀ᶠ n in atTop, Qualified B.G j (d n) → Tuned B.G (u n) := by
  choose g₀ gap works using fun n => propose hm ht j (d n)
  obtain ⟨g, e, t, far⟩ := Canvas.diagonal (coneSlab_open ..) (fun _ hp => hp.2) gap
  have he := end_static hB ht
  obtain ⟨δ, load, slow⟩ := (wide_comparison (by omega) hB he hw).ready hs hB he hd
  have hG : 0 < B.G/32 := div_pos hB.pos (by positivity)
  have hj' : (k:ℕ∞ω)+10+1+1 ≤ j := by exact_mod_cast hj
  obtain ⟨runs, tr, ε, he, track⟩ :=
    (load.shift e hG (fun p hp => (t p hp).of_le hj')).solve hk hB
  refine ⟨_, runs, tr, ⟨_, lt_min hG he, ?_⟩, ?_⟩
  · intro p hp
    have eq : multiple B (fun _ => 1) = fun _ => B.gm := by funext n; simp [multiple]
    rw [eq]
    have l : (k:ℕ∞ω) ≤ j := by exact_mod_cast (by omega : k ≤ j)
    exact ((t p (coneSlab_mono (min_le_left ..) (nearGate_coneSlab zero_le_one hp))).track.of_le l).trans
      (track p (nearGate_mono (min_le_right ..) hp))
  · filter_upwards [hd.ev hB] with n hv sig
    obtain ⟨F, _, hs, hr⟩ := works n sig
    exact ⟨F, hs.toRegular, hs.tests hB hv,
      fun _ hz => (hr.change (far n)).port sig.1 hB hv load.pos slow hz⟩

end

/-! ## Upgrade along any actual gate -/

section
variable {h : Met} {Z : V 3 → V 3} {b : Transition} {ε C : ℝ}
  (hB : B.Ok 1 j) (hz : ∃ c, ∀ z, c < rad z → Z z = z)
  (hk : 2 ≤ k)
  (join : Joins B 1 k B.low g Z b (Far.phys h))
  (far : Far.FarOutput k false B.h h h B.G B.low ε C)
include hB hz hk join far

lemma fits_actual (hx : z ≠ 0) :
    ∀ᶠ i in atTop ×ˢ 𝓝 z, Fits 1 B.G (zooms g i.1) id (cloth i.1 h) i.2 := by
  obtain ⟨c, hz⟩ := hz
  have t : Tendsto (fun i => rad (i.1 • i.2)) ((atTop : Filter ℝ) ×ˢ 𝓝 z) atTop :=
    rad_scaled tendsto_fst tendsto_snd hx
  filter_upwards [t.eventually (eventually_gt_atTop c), hB.tail_lt t B.mid,
    t.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp t).eventually (eventually_gt_atTop (-B.low)),
    tendsto_fst.eventually (eventually_gt_atTop 0)] with i hc hm hp hl hR
  let x := i.1 • i.2
  have low : L x < B.low := neg_lt.mp hl
  have bf := (join x hm (by rw [hz x hc]; exact low)).2.of_le hk
  have unscaled : Fits 1 B.G g id h x := by
    refine ⟨⟨_, { bf with gate := ?_ }⟩, (far.vac (tx B.G x)
      (by rw [sp_tx]; exact rad_pos_iff.mp hp) ⟨hB.pos, le_rfl⟩ low).dn⟩
    filter_upwards [bf.gate, continuous_rad.continuousAt.eventually (lt_mem_nhds hc)] with y e h
    rwa [hz _ h] at e
  have f := unscaled.scale (z := i.2) hR
  rwa [show relabel i.1 id = id from funext fun _ => inv_smul_smul₀ hR.ne' _] at f

lemma Tuned.gate [Eikonal.API] (hg : Tuned B.G g) :
    ∃ F, Regular F ∧ Tests F ∧ Far.Model.Gate F B.G h := by
  obtain ⟨F, hr, ht, hp⟩ := hg
  refine ⟨F, hr, ht, fun x hx he => ?_⟩
  have t := (hp _ hx).tracks (h := fun R => cloth R h) (fits_actual hB hz hk join far hx)
  rwa [show tx B.G (sp x) = x by nth_rw 1 [← he]; exact tx_sp x] at t

end

end Model

/-! ## Assembly -/

open scoped Assembly.Target
variable [Run]

namespace Model

abbrev pitch := Run.r + 10500

lemma launch [Tune] [Composer] {d : Data} (h : Wide (Launch.order Run.r) d) (hm : d.ModelAF) :
    ∃ F, Signal pitch d F := by
  have hj : 5000 ≤ pitch := by unfold pitch; omega
  obtain ⟨b, hd, he⟩ := Tune.ready hj h hm
  rw [← hd, ← he]
  exact Composer.song b

open World in
/-- The launch profiles work on the fold since data there are the same far out. -/
lemma songs [Tune] [Composer] [BaseStation] [ECore] [LaunchBase] [LaunchConvergence]
    [Folds] [FoldsOK] :
    ∀ᶠ n in atTop, (Run.d n).ModelAF → ∃ F, Signal pitch (Folds.data n) F := by
  filter_upwards [LaunchConvergence.wide, FoldsOK.leg] with n hw leg model
  obtain ⟨F, h⟩ := launch hw model
  refine ⟨F, h.congr (c := radiusAt (1/4)) fun z hz => ?_⟩
  exact leg _ (not_le.mp (mt (radClock_le_iff (by norm_num : (-75:ℝ) ≤ 1/4)).mp hz.not_ge))

end Model

namespace Voyage

open PDE.Ein

variable [Deck] [LaunchMode]

section
variable [Folds]

/-- Intermediate stage; extra invariants for far propagation
and for upgrading the wide estimate for individual data. -/
class Stage [Mids] : Prop where
  propagation : MidsOK
  matching : TraceOK
  track : GateTrack Deck.ref 1 (Run.r + 4000) LaunchMode.strong Mids.c Mids.gm
  tuned : LaunchMode.strong = false → ∀ᶠ n in atTop,
    Model.Qualified Deck.ref.G Model.pitch (Folds.data n) →
      Mids.c n = 1 ∧ Model.Tuned Deck.ref.G (Mids.gm n)

@[instance_reducible] def middle : Mids :=
  letI : Nonempty Mids := ⟨⟨0, 0⟩⟩
  Classical.epsilon (@Stage _ _ _ _)

theorem middleOK [DeckOK] [RestMass] [DeckStatic]
    [BaseStation] [ECore] [LaunchBase] [DeckMatch] [FoldsOK]
    [LaunchConvergence] [StrongConvergence]
    [Static.API] [CurvatureAPI] [SecondAPI] [Launch.StrongLift]
    [PDE.Ein.Evolution] [CauchyAPI] [Reduction] [Eikonal.API] :
    @Stage _ _ _ _ middle := by
  let : Nonempty Mids := ⟨⟨0, 0⟩⟩
  apply Classical.epsilon_spec (p := @Stage _ _ _ _)
  cases hs : LaunchMode.strong
  · obtain ⟨u, run, tr, track, tuned⟩ := Model.wide (k := Run.r + 4000) (j := Model.pitch)
      DeckStatic.pos DeckStatic.tail
      (by omega) (by unfold K; omega) (by unfold Model.pitch; omega) ok starts wide
    rw [← hs] at track
    let : Mids := ⟨u, fun _ => 1⟩
    exact ⟨inferInstance, ⟨run, tendsto_const_nhds⟩, ⟨tr⟩, track,
      fun _ => tuned.mono fun _ h q => ⟨rfl, h q⟩⟩
  · obtain ⟨c, hc, _, hg⟩ := comparison hs
    obtain ⟨u, run, tr, track⟩ := hg.solve (k := Run.r + 4000) (by omega) (by unfold K; omega)
      ok high_end starts
    let : Mids := ⟨u, c⟩
    exact ⟨inferInstance, ⟨run, hc⟩, ⟨tr⟩, track, by simp [hs]⟩

theorem midsOK [Mids] [Stage] : MidsOK := Stage.propagation

theorem traceOK [Mids] [Stage] : TraceOK := Stage.matching

end
variable [Mids] [Labels]

class FinalStage [Fars] : Prop where
  propagation : FarsOK
  matching : BridgesOK

@[instance_reducible] def final : Fars :=
  letI : Nonempty Fars := ⟨⟨fun _ => .refl _, 0⟩⟩
  Classical.epsilon (@FinalStage _ _ _ _ _)

theorem finalOK [DeckOK] [RestMass] [DeckStatic] [DeckFar]
    [Folds] [Stage] [LabelsOK] [Static.API] [CurvatureAPI] [Eikonal.API] :
    @FinalStage _ _ _ _ _ final := by
  have ht : Run.r + 3000 ≤ Run.r + 4000 := by omega
  have hk : Run.r + 3000 ≤ K := by unfold K; omega
  let := midsOK
  obtain ⟨h, F, hr, hj⟩ := reach (j := Run.r + 1000 + 100) (o := Run.r + 1000)
    (N := Run.r + 3000) (by omega) (by omega)
    (ok.of_le hk (by omega)) (high_end.of_le hk) DeckFar.accepts
    (MidsOK.runs.of_le ht) MidsOK.unit (Stage.track.of_le ht) LabelsOK.valid
  let : Fars := ⟨F, h⟩
  exact Classical.epsilon_spec (p := @FinalStage _ _ _ _ _) ⟨inferInstance, ⟨hr⟩, ⟨hj⟩⟩

theorem farsOK [Fars] [FinalStage] : FarsOK := FinalStage.propagation

theorem bridgesOK [Fars] [FinalStage] : BridgesOK := FinalStage.matching

end Voyage

namespace Model

open Voyage
variable [LaunchMode] [Deck] [Folds] [DeckOK] [RestMass] [DeckStatic]

/-- From gate comparison through the upgrade of actual far solutions. -/
theorem chord [BaseStation] [ECore] [LaunchBase] [LaunchConvergence] [FoldsOK]
    [Mids] [Stage] [Labels] [LabelsOK] [Fars] [FarsOK] [BridgesOK]
    [Chosen] [Tune] [Composer] [Unison] [Eikonal.API] :
    Chord := by
  constructor
  intro hs
  have reaches := FarsOK.reaches
  rw [hs] at reaches
  obtain ⟨_, _, ε, he, far⟩ := reaches
  obtain ⟨r, hz⟩ := LabelsOK.valid.tail
  obtain ⟨c, mark⟩ := DeckStatic.tail.mark
  obtain ⟨_, hg, ref⟩ := Chosen.ref
  have small : ∀ᶠ n in atTop, ε n * Far.wt false Deck.ref.low ≤ 1/20 :=
    (he.mul_const _).eventually (ge_mem_nhds (by rw [zero_mul]; positivity))
  filter_upwards [Stage.tuned hs, BridgesOK.joins, far, hz, small, songs]
    with n t join f z s song model
  obtain ⟨unit, tg⟩ := t ⟨⟨ok.pos, Chosen.hlt⟩, inferInstance, song model⟩
  rw [unit, one_pow, one_smul] at join
  have label x (hx : max r c < rad x) : Labels.Z n x = x :=
    (z x (max_lt_iff.mp hx).1).trans (mark x (max_lt_iff.mp hx).2)
  obtain ⟨_, hr, ht, gate⟩ := tg.gate ok ⟨_, label⟩ (by omega) join f.2
  exact Chosen.win hr ht gate (by decide) (by omega) hg (ok.low_mid.trans ok.mid_hi).le ref f.1.le s f.2

end Model

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Middle.Voyage.middle SmoothBranching.Middle.Voyage.middleOK
  SmoothBranching.Middle.Voyage.midsOK SmoothBranching.Middle.Voyage.traceOK
  SmoothBranching.Middle.Voyage.final SmoothBranching.Middle.Voyage.finalOK
  SmoothBranching.Middle.Voyage.farsOK SmoothBranching.Middle.Voyage.bridgesOK
  SmoothBranching.Middle.Model.chord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle
