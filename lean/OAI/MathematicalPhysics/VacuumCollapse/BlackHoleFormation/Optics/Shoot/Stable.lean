module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot.Route
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Perturbations and secant interpolation

We prove smooth stability of the routes of `Route`, then use this
to interpolate shooting outputs (hit label).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot

set_option autoImplicit false

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr SmoothBranching.Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Stability of routes

With a metric jet converging jointly in an external parameter near 0
(after power projection), we have smooth convergence of routes locally
at a limit route: the domain condition persists, and the view at and
near y=0 converges in the same joint sense. This uses the ODE stability
theorem for Banach flows (twice). No cylinder axioms for the
approximating configurations are needed here.
-/

section StableSection

variable {ι : Type} {k M : ℕ} {l : Filter ι} {D : ι → ℝ → Config}
  {D₀ : ℝ → Config} {c : Cyl}

section

/-- Smooth joint convergence. -/
abbrev Joint {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (l : Filter ι) (D : ι → ℝ → Config) (D₀ : ℝ → Config)
    (f : Config → X → Y) (z : X) : Prop :=
  TendsCAt k l (fun i p ↦ f (D i p.1) p.2) (fun p ↦ f (D₀ p.1) p.2) (0, z)

/-- Eventually near. -/
abbrev Near {X : Type} [TopologicalSpace X] (l : Filter ι) (D : ι → ℝ → Config)
    (P : Config → X → Prop) (z : X) : Prop :=
  ∀ᶠ p in l ×ˢ 𝓝 ((0 : ℝ), z), P (D p.1 p.2.1) p.2.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Config → E → F} {z : E}

lemma Joint.curry (h : Joint k l D D₀ f z) (hk : (1 : ℕ∞ω) ≤ k) :
    Near l D (fun d u ↦ ContDiffAt ℝ 1 (f d) u) z :=
  (h.eventually_contDiffAt hk (by simp)).mono fun p hp ↦
    hp.comp (f := fun y ↦ (p.2.1, y)) _ (contDiffAt_const.prodMk contDiffAt_id)

variable [CompleteSpace E] (U : Config → ℝ × E → Prop) (v : Config → ℝ × E → E)
local notation "ev" d:arg => ode (Set.ofPred (U d)) (v d)

/-- Packaging ODE stability. -/
private lemma flow_joint {d₀ : Config} (hd : D₀ 0 = d₀) (hk : (1 : ℕ∞ω) ≤ k)
    (hg : ∀ d, (ev d).Good)
    {s t} (hl : (ev d₀).Lives s z t)
    (h : ∀ r ∈ uIcc s t,
      (Joint k l D D₀ v (r, (ev d₀).flow s z r) ∧ Near l D U (r, (ev d₀).flow s z r)) ∧
      Near (pure ()) (fun _ ↦ D₀) U (r, (ev d₀).flow s z r)) :
    Joint k l D D₀ (fun d ↦ (ev d).flowMap) (s, z, t) ∧
    Near l D (fun d p ↦ p ∈ (ev d).flowSet) (s, z, t) := by
  subst d₀
  have H := tendsCAt_flowMap_param
    (D := fun a ↦ Set.ofPred (U (D₀ a))) (D' := fun i a ↦ Set.ofPred (U (D i a)))
    (v := fun a ↦ v (D₀ a)) (w := fun i a ↦ v (D i a)) (a := 0)
    hl (.of_forall fun _ ↦ hg _) (.of_forall fun _ ↦ hg _) hk (by simp)
    (fun r hr ↦ (tendsto_const_pure.prodMk tendsto_id).eventually (h r hr).2)
    (fun r hr ↦ (h r hr).1.2) (fun r hr ↦ (h r hr).1.1)
  exact ⟨H.1, H.2.1⟩

end

/-- Families D i a approach the model cylinder at a=0, smoothly in a
and space after projecting, on the domain of the model cylinder. Since only
the model must have suitable properties everywhere, stability arguments
track persistence of domain conditions explicitly. -/
structure Perturb (k M : ℕ) (l : Filter ι) (D : ι → ℝ → Config) (D₀ : ℝ → Config)
    (c : Cyl) : Prop where
  base : D₀ 0 = cfg c
  width₀ : Tendsto (fun s ↦ (D₀ s).w) (𝓝 0) (𝓝 c.w)
  good : c.Good k M
  width : Tendsto (fun p ↦ (D p.1 p.2).w) (l ×ˢ 𝓝 0) (𝓝 c.w)
  jet : ∀ a, Scri.OK M a → Scri.projects M a ∈ c.dom →
    Joint k l D D₀ (fun d ↦ d.jet ∘ Scri.projects M) a

namespace Perturb
open SmoothBranching.Extensions

variable (h : Perturb k M l D D₀ c)
include h

lemma model : Perturb k M (pure ()) (fun _ ↦ D₀) D₀ c :=
  ⟨h.base, h.width₀, h.good, h.width₀.comp tendsto_snd, fun _ ho hm ↦
    (h.jet _ ho hm).contDiffAt.tendsCAt⟩

lemma width_joint {X : Type} [TopologicalSpace X] (z : X) :
    Tendsto (fun p ↦ (D p.1 p.2.1).w) (l ×ˢ 𝓝 (0, z)) (𝓝 c.w) :=
  h.width.comp (tendsto_fst.prodMk tendsto_snd.fst_nhds)

/-- Removing the power projection at positive depth. -/
lemma interior {z} (hm : z ∈ c.dom) (hx : 0 < x z) :
    Joint k l D D₀ Config.jet z := by
  have p := h.good.depth_lt hm
  have he := Scri.projects_raises h.good.pos hx.le p
  have hj := h.jet _ (Scri.ok_raises h.good.pos hx.le p) (he.symm ▸ hm)
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), z))
  have t := (continuous_x.comp continuous_snd).tendsto ((0 : ℝ), z)
  have ev : ∀ᶠ q in 𝓝 ((0 : ℝ), z), Scri.projects M (Scri.raises M q.2) = q.2 :=
    (t.eventually (Ioo_mem_nhds hx p)).mono
      fun q hq ↦ Scri.projects_raises h.good.pos hq.1.le hq.2
  exact ((i.fst.prodMk (i.snd.post (Scri.contDiffAt_raises M hx p))).andThen hj).congr
    ((tendsto_snd.eventually ev).mono fun a e ↦ congrArg (D a.1 a.2.1).jet e)
    (ev.mono fun a e ↦ congrArg (D₀ a.1).jet e)

variable {a : State4} {u : Aug}

lemma interior_ode (hm : place a ∈ c.dom) (ha : LegAt (cfg c) a) :
    Joint k l D D₀ legField a ∧ Near l D LegAt a := by
  have hj := h.interior hm ha.depth
  have hs : Sliced ((cfg c).jet (place a)).1 := h.good.sliced hm
  rw [← h.base] at hs
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), a))
  have harg := ((i.fst.prodMk (i.snd.clm place)).andThen hj).prodMk i.snd.snd.snd
  have hf : Joint k l D D₀ legField a := harg.post (cd_jetField hs ha.mom)
  exact ⟨hf, ha.stable (h.width_joint a) tendsto_snd.snd_nhds (hf.curry (one_le_k h.good))⟩

lemma raw (hx : x (place u.2) = u.1 ^ M) (hm : place u.2 ∈ c.dom)
    (ha : RadialAt (cfg c) M u) :
    Joint k l D D₀ (fun d ↦ radialRaw d M) u := by
  have eq := polar_eq u hx
  have hj := h.jet _ (polar_OK u hx ha.depth) (eq.symm ▸ hm)
  have hs : Sliced ((cfg c).jet (Scri.projects M (polarIn u))).1 :=
    eq.symm ▸ h.good.sliced hm
  rw [← h.base] at hs
  have hp : ContDiffAt ℝ k polarIn u := contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.fst.prodMk contDiffAt_fst)
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), u))
  have harg := ((i.fst.prodMk (i.snd.post hp)).andThen hj).prodMk i.snd.snd.snd.snd
  exact tendsCAt_fixed.prodMk (harg.post (cd_jetField hs ha.mom))

lemma radial_ode (ha : RadialAt (cfg c) M u) (hx : x (place u.2) = u.1 ^ M)
    (hm : place u.2 ∈ c.dom) :
    Joint k l D D₀ (fun d ↦ radialField d M) u ∧ Near l D (fun d ↦ RadialAt d M) u := by
  have hv := h.raw hx hm ha
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), u))
  have sp : Joint k l D D₀ (fun d ↦ speed d M) u :=
    (i.snd.snd.prodMk hv).post (dxRate_cd ha.depth _)
  have jac := i.snd.fst.post (powJac_cd M).contDiffAt
  have neg : speed (D₀ 0) M u ≠ 0 := by rw [h.base]; exact ha.neg.ne
  have st : Tendsto _ _ (𝓝 (speed (D₀ 0) M u)) := sp.tendsto
  rw [h.base] at st
  exact ⟨jac.smul ((sp.inv neg).smul hv),
    ha.stable (h.width_joint u) tendsto_snd.snd_nhds st (hv.curry (one_le_k h.good))⟩

variable {τ : ℝ} {e : Phase} (hz : 0 ∈ c.times) (hr : Route (cfg c) M τ e)
include hz hr

lemma stage :
    Joint k l D D₀ (fun d p ↦ stageAt d p τ) e ∧
    Near l D (fun d p ↦ Stays d p τ) e := by
  obtain ⟨hf, he⟩ := flow_joint LegAt legField h.base (one_le_k h.good) leg_good hr.stays (by
    intro t ht
    rw [uIcc_of_le hr.nonneg] at ht
    have hl := hr.stays.sub ht
    have hm := hl.mem h.good hz ht.1
    exact ⟨h.interior_ode hm hl.at_end, (h.model.interior_ode hm hl.at_end).2⟩)
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), e))
  have j := i.fst.prodMk ((tendsCAt_fixed (c := (0 : ℝ))).prodMk
    (i.snd.prodMk (tendsCAt_fixed (c := τ))))
  exact ⟨tendsCAt_fixed.prodMk (j.andThen hf), (tendsto_fst.prodMk j.tendsto).eventually he⟩

lemma opening : Joint k l D D₀ (fun d ↦ aperture d M τ) e :=
  (h.stage hz hr).1.post (by
    rw [h.base]
    exact liftY_cd M hr.stays.at_end.depth (hr.stays.at_end.width.trans h.good.w_lt))

lemma trace :
    Joint k l D D₀ (fun d (p : ℝ × Phase) ↦ view d M τ p.2 p.1) (0, e) ∧
    Near l D (fun d ↦ Route d M τ) e := by
  obtain ⟨hf, he⟩ := flow_joint (fun d ↦ RadialAt d M) (fun d ↦ radialField d M)
    h.base (one_le_k h.good) (fun d ↦ radial_good d M) hr.runs (by
      intro s hs
      have hl := hr.runs.sub hs
      rw [uIcc_of_ge hr.pos.le] at hs
      have hx := hl.constraint (hr.lift h.good.pos)
      have hm := (hr.pass h.good hz).mem hs
      exact ⟨h.radial_ode hl.at_end hx hm, (h.model.radial_ode hl.at_end hx hm).2⟩)
  rw [← h.base] at hf he
  obtain ⟨ha, hstay⟩ := h.stage hz hr
  have hy := h.opening hz hr
  constructor
  · have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), (0 : ℝ), e))
    have j := i.fst.prodMk i.snd.snd
    exact (i.fst.prodMk ((j.andThen hy).prodMk ((j.andThen ha).prodMk i.snd.fst))).andThen hf
  · have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), e))
    have j := i.fst.prodMk (hy.prodMk (ha.prodMk (tendsCAt_fixed (c := (0 : ℝ)))))
    filter_upwards [hstay, (tendsto_fst.prodMk j.tendsto).eventually he] with p hs hl
    exact ⟨hr.nonneg, hs, hl⟩

lemma terminal :
    Joint k l D D₀ (fun d p ↦ view d M τ p 0) e := by
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), e))
  exact (i.fst.prodMk ((tendsCAt_fixed (c := (0 : ℝ))).prodMk i.snd)).andThen
    (h.trace hz hr).1

end Perturb

/-! ### Cylinder consequences -/

variable {ci : ι → Cyl} {τ : ℝ} {e : Phase}

lemma perturb (h : Cyl.Tends k M l ci c) :
    Perturb k M l (fun i _ ↦ cfg (ci i)) (fun _ ↦ cfg c) c :=
  ⟨rfl, tendsto_const_nhds, h.limit, h.width.comp tendsto_fst,
    fun a ho hm ↦ (h.metric a ho hm).snd'⟩

lemma Route.regular (hr : Route (cfg c) M τ e) (hc : c.Good k M) (hz : 0 ∈ c.times) :
    (∀ᶠ p in 𝓝 e, Route (cfg c) M τ p) ∧ ContinuousAt (aperture (cfg c) M τ) e ∧
    ContDiffAt ℝ 1 (fun p ↦ view (cfg c) M τ p.2 p.1) (0, e) := by
  have h := perturb (Cyl.Tends.const (l := pure ()) hc)
  obtain ⟨hf, he⟩ := h.trace hz hr
  have hp : Tendsto (fun p ↦ ((), 0, p)) (𝓝 e) (pure () ×ˢ 𝓝 ((0 : ℝ), e)) :=
    tendsto_const_pure.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact ⟨hp.eventually he,
    (h.opening hz hr).contDiffAt.continuousAt.comp (f := fun p ↦ (0, p))
      (continuousAt_const.prodMk continuousAt_id),
    (hf.contDiffAt.of_le (one_le_k hc)).comp (f := fun p ↦ (0, p)) _
      (contDiffAt_const.prodMk contDiffAt_id)⟩

lemma stable [Cyl.API] (h : Cyl.Tends k M l ci c)
    (ho : c.Outflow) (hh : c.Hit e) :
    (∀ᶠ p in 𝓝 e, c.Hit p) ∧ (∀ᶠ p in l ×ˢ 𝓝 e, (ci p.1).Hit p.2) ∧
    TendsCAt k l (fun i ↦ result (ci i)) (result c) e := by
  have hz := slice_zero hh
  obtain ⟨τ, hr⟩ := route h.limit ho hh
  have hev := ((hr.regular h.limit hz).1).mono fun _ r ↦ (r.pass h.limit hz).hit h.limit
  have hp := perturb h
  have j := (tendsCAt_fixed (c := (0 : ℝ))).prodMk
    (tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := e))
  have hi : ∀ᶠ p in l ×ˢ 𝓝 e, (ci p.1).Hit p.2 ∧
      result (ci p.1) p.2 = view (cfg (ci p.1)) M τ p.2 0 := by
    filter_upwards [tendsto_fst.eventually h.eventually, tendsto_fst.eventually (h.times _ hz),
      (tendsto_fst.prodMk j.tendsto).eventually (hp.trace hz hr).2] with p g z r
    exact (r.pass g z).hit g
  exact ⟨hev.mono fun _ a ↦ a.1, hi.mono fun _ a ↦ a.1,
    (j.andThen (hp.terminal hz hr)).congr (hi.mono fun _ a ↦ a.2.symm)
      (hev.mono fun _ a ↦ a.2.symm)⟩

end StableSection

/-!
## Secant interpolation for hit labels

We interpolate the metric first jet affinely to obtain interpolation
of hit labels with smooth convergence. The interpolation may not retain
a null face, but the ODEs (including the generator ODE defining the label
chart) do not need this for their stability.
-/

section InterpSection

/-- Recover a sky label from the terminal position. -/
def readLabel (d : Config) (z : V 4) : V 3 :=
  Scri.fly (fun p ↦ (d.jet p).1) (z 0) 0 (ang z)

variable {ι : Type} {k M : ℕ} {l : Filter ι} {D : ι → ℝ → Config}
  {D₀ : ℝ → Config} {c : Cyl}
  {ci di : ι → Cyl} {τ : ℝ} {e : Phase}

lemma Perturb.label (h : Perturb k M l D D₀ c) (hz : 0 ∈ c.times)
    {z} (hm : z ∈ c.dom) :
    Joint k l D D₀ readLabel z := by
  have hp := h.good.depth_lt hm
  let g₀ s p := ((D₀ s).jet p).1
  have air : Scri.Air k M (g₀ 0) c.times := by
    dsimp [g₀]; rw [h.base]; exact h.good.air
  have fly := air.fly_tends_param (l := l)
    (f := fun i s p ↦ ((D i s).jet p).1)
    (fun a ho ht hx ↦ (h.jet _ ho (h.good.mem_dom ht hx)).fst)
    hm.1 hz (Scri.ne_of_unit (rad_ang hp))
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := ((0 : ℝ), z))
  have j := ((tendsCAt_fixed (c := (0 : ℝ))).prodMk (i.snd.post (contDiffAt_ang hp)))
  exact (i.fst.prodMk ((i.snd.apply 0).prodMk j)).andThen fly

lemma label (h : Cyl.Tends k M l ci c) (hz : 0 ∈ c.times)
    {z} (hm : z ∈ c.dom) :
    TendsCAt k l (fun i ↦ (ci i).label 0) (c.label 0) z := by
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := z)
  exact ((tendsCAt_fixed (c := (0 : ℝ))).prodMk i).andThen ((perturb h).label hz hm)

/-- Read the label to which a route leads. -/
def report (M : ℕ) (τ : ℝ) (d : Config) (p : Phase) : V 3 :=
  readLabel d (place (view d M τ p 0))

lemma report_eq [Cyl.API] (hc : c.Good k M) (hz : 0 ∈ c.times)
    (hr : Route (cfg c) M τ e) :
    report M τ (cfg c) e = c.hit e := by
  rw [report, ← ((hr.pass hc hz).hit hc).2]; rfl

lemma Perturb.report_tends (h : Perturb k M l D D₀ c) (hz : 0 ∈ c.times)
    (hr : Route (cfg c) M τ e) :
    Joint k l D D₀ (report M τ) e := by
  have hm := (hr.pass h.good hz).mem (left_mem_Icc.mpr hr.pos.le)
  rw [← h.base] at hm
  have hv := (h.terminal hz hr).clm place
  exact ((tendsCAt_fst (p := ((0 : ℝ), e))).prodMk hv).andThen (h.label hz hm)

-- At the ends of the interpolation use stability of actual cylinders.

lemma report_seq [Cyl.API] (h : Cyl.Tends k M l ci c) (hz : 0 ∈ c.times)
    (hr : Route (cfg c) M τ e) :
    ∀ᶠ p in l ×ˢ 𝓝 e, report M τ (cfg (ci p.1)) p.2 = (ci p.1).hit p.2 := by
  filter_upwards [tendsto_fst.eventually h.eventually, tendsto_fst.eventually (h.times _ hz),
    (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)).eventually
      ((perturb h).trace hz hr).2] with p g z r
  exact report_eq g z r

def blend (c d : Cyl) (s t : ℝ) : Config where
  jet z := Scri.gw c.g z + t • (s⁻¹ • (Scri.gw d.g z - Scri.gw c.g z))
  w := if t = 0 then c.w else d.w

lemma blend_zero (c d : Cyl) (s) : blend c d s 0 = cfg c := by
  simp [blend, cfg]

lemma blend_self (c d : Cyl) {s} (hs : s ≠ 0) : blend c d s s = cfg d := by
  simp [blend, cfg, hs, smul_smul]

variable {δ : ι → ℝ}

def drift (c : Cyl) (v : V 4 → Jet) (t : ℝ) : Config where
  jet z := Scri.gw c.g z + t • v z
  w := c.w

lemma drift_zero (c : Cyl) (v : V 4 → Jet) : drift c v 0 = cfg c := by simp [drift, cfg]

lemma blend_perturb (h : Cyl.Tends k M l ci c) (h' : Cyl.Tends k M l di c)
    (v : V 4 → Jet)
    (hs : ∀ a, Scri.OK M a → Scri.projects M a ∈ c.dom →
      TendsCAt k l (fun i y ↦ (δ i)⁻¹ • (Scri.gw (di i).g (Scri.projects M y) -
        Scri.gw (ci i).g (Scri.projects M y))) (v ∘ Scri.projects M) a) :
    Perturb k M l (fun i ↦ blend (ci i) (di i) (δ i)) (drift c v) c where
  base := drift_zero c v
  width₀ := tendsto_const_nhds
  good := h.limit
  width := by
    intro s hmem
    rw [mem_map]
    filter_upwards [tendsto_fst.eventually (h.width.eventually hmem),
      tendsto_fst.eventually (h'.width.eventually hmem)] with p hc hd
    change (if p.2 = 0 then _ else _) ∈ s
    split
    · exact hc
    · exact hd
  jet a ho hm := by
    have base := (h.metric a ho hm).snd' (y := (0 : ℝ))
    have quot := (hs a ho hm).snd' (y := (0 : ℝ))
    exact base.add (tendsCAt_fst.smul quot)

end InterpSection

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot
