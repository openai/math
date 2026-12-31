module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway

open scoped Names

open_stabilization_methods

/-!
# Entry proof and tools on the expanding rim

* `Cooling`: application of the general chamber cooling law given
  chamber conditions. Damping gives transport rates; the zephyr hypothesis pays
  for frequency powers over our range of orders.
* Expanding chamber E. `Arena`: active sites inside the chamber;
  identities in the actuator-free collar. `Core`: add a ready
  field for the clips. `East`: data for posing the guarded problem.
  `East.hub`, `East.cold`: a hub; and cooling given guard.
* Radial uniqueness. In E we have the option of imposing homogeneous
  inner conditions through any radius in a range. To apply stability
  from the guard (imposed at just one radius), we can first use finite
  speed in the collar, radius acting as a time coordinate there.
  `East.working`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.RealLinear
open SmoothBranching SmoothBranching.Ha

open _root_.Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

open Reactor Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Gear SmoothBranching.Gear
open scoped FastGround

variable {γ k : ℕ} {θ : Turf} {P r a : ℝ} {e : Setup} {ξ : Slots ℝ} {u : U}

structure Cooling (γ : ℕ) (P : ℝ) (x : Cell) (K : Set (V 3)) (ν : ℝ) : Prop where
  core : (closure x.shop.out \ x.shop.inner 0) ∩ cube ⊆ K
  compact : IsCompact K
  ready : Ready γ K x.u
  clip : MatchClip γ x.scene x.u
  damp : x.scene.Damped P x.u K
  zephyr : ∃ v < ν, Zephyr P v (met x.u) K

theorem season {x : Cell} {K} (w : Hub γ P x k) (hi : 3 ≤ k) (cp : IsCompact K) :
    Season x.scene P x.u K :=
  ⟨w.shape.of_le (by exact_mod_cast (show 2 ≤ k by omega)), w.period.scene,
    iso_cd w.iso hi, w.period.u, cp⟩

theorem Cooling.machine_cold [LabelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI]
    {x : Cell} {K q} (h : Cooling γ P x K q)
    (w : Hub γ P x k) (hi : 600000 ≤ k) (hq : q ∈ Icc (0 : ℝ) 1)
    {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hp : x.scene.paint = Paint.basic (-a))
    {j β : ℝ} (hj : 1 ≤ j) (le : a + q*j ≤ β) :
    (machine γ x).Cold x.shop P j β := by
  obtain ⟨v,b,z⟩ := h.zephyr
  have e := w.established (show Top k from (le_trans (by decide) hi))
  have hz : Realizes P K (x.scene.lc x.u) (machine γ x).w :=
    Machine.realizes ⟨e.region, e.w_periodic⟩ fun _ _ hx =>
      h.clip.lc (h.ready _ _ hx)
  have hz₁ := b.le.trans hq.2
  have r := ((season w (by omega) h.compact).rates h.damp.dry hp z hz₁ ha.1 ha.2).1
  refine w.equipped.good.cold_panel h.core (z.cold r hz ?_)
  apply lt_of_lt_of_le _ le
  apply add_lt_add_right
  exact (mul_lt_mul_of_pos_right b (by rlinear [hj])).trans_le
    (mul_le_mul_of_nonneg_left (by rlinear [hj]) hq.1)

theorem Cooling.cold [LabelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI]
    {x : Cell} {K q m} (h : Cooling γ P x K (q/m))
    (w : Hub γ P x k) (hi : 600000 ≤ k) (hq : 0 < q)
    (hp : x.scene.paint = Paint.basic 1)
    {j : ℕ} (hj : 1 ≤ j) (le : q*j < m) : Cold γ P x j := by
  have ja : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have qm := (le_mul_of_one_le_right hq.le ja).trans_lt le
  have hm := hq.trans qm
  have b : q/m * j < 1 := by rwa [div_mul_eq_mul_div, div_lt_one hm]
  exact h.machine_cold w hi ⟨by positivity, (div_le_one hm).mpr qm.le⟩
    (left_mem_Icc.mpr (by rlinear)) (by rw [neg_neg,hp]) ja (by rlinear [b])

theorem optic_periodic (h : u.Per univ) (γ) (t) :
    TPer (fun x => optic γ u (tx t x)) := by
  intro x k
  simp only [optic, uncurry_tx,h _ trivial x k]

theorem empty_send (e : Setup) (ξ) {z}
    (h : z ∈ footprint (e.expand ξ).paint.send) : False := by
  have hw : z ∈ tsupport (fun _ : V 4 => (0 : Vec ℝ)) := h.1
  simp at hw

theorem ct {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Ground F} (h : u.Class k univ) : Continuous u.uncurry :=
  continuous_iff_continuousAt.mpr fun _ => (h.at trivial).continuousAt

abbrev Radius (r : ℝ) := r ∈ Icc (0.193 : ℝ) 0.202
abbrev Rim (a : ℝ) := a ∈ Icc (0.123 : ℝ) 0.130

/-- Abbreviate rlinear for checking the chamber intervals. -/
scoped macro &"rail" " [" h:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [Radius,Rim,ke,ki]) [$h,*])

namespace Radius

variable (h : Radius r)
include h

theorem pos : 0 < r := by rail [h]
theorem half : r < 1/2 := by rail [h]
theorem project : r ∈ Icc 0.18 0.25 := by rail [h]
omit h

theorem accept [PanelAPI] (r : ℝ) (ha : Rim a) : (shopEAt r a).Accepts outerStencil where
  out := Shop.inward_univ _
  inner _ := by
    change outerStencil.Inward (ballE a)
    rw [ballE_eq_outer (by rail [ha]) (by rail [ha])]
    exact PanelAPI.forOuter.2 _ (rflip_mem (by rail [ha]) (by rail [ha]))
theorem good [PanelAPI] (r : ℝ) (ha : Rim a) : (shopEAt r a).Good :=
  ⟨Shop.inward_univ _, fun t => ⟨_,(accept r ha).inner t⟩,
    fun _ => subset_univ _⟩

include h

theorem core (ha : Rim a) :
    (closure (shopEAt r a).out \ (shopEAt r a).inner 0) ∩ cube ⊆ ke r := by
  rintro x ⟨⟨hy,hz⟩,hc⟩
  have : a ≤ torRadF x := not_lt.mp hz
  rail [this,torRadF_eq hc,ha,h,radF_lt x]

end Radius

structure Arena (r : ℝ) (s : Scene) : Prop where
  radius : Radius r
  sensors : ∀ z ∈ s.sensors, sp z ∈ ke r
  send : ∀ z ∈ s.senders, 0.138 < torRadF (sp z)

/-- Core chamber with its clipped equation. -/
structure Core (γ : ℕ) (r : ℝ) (s : Scene) (u : U) : Prop extends Arena r s where
  ready : Ready γ (ke r) u

variable {s : Scene}

theorem Core.matchClip [ClipAPI] (h : Core γ r s u) : MatchClip γ s u :=
  ClipAPI.match_ready h.ready fun _ hz => h.sensors _ (.inl hz)

theorem Core.quiet (h : Core γ r s u) (ha : Rim a) : Quiet (shopEAt r a) s :=
  fun z hz h0 => (not_lt_of_ge (by rail [ha,h.send z hz] : a ≤ torRadF (sp z)))
    (mem_ballE.mp h0)

open scoped ENat

theorem arena {m : ℕ∞} (h : e.RightE m P) (hr : Radius r) : Arena r (e.expand ξ) where
  radius := hr
  sensors z hz := by
    rcases hz with hz|hz
    · have g : radF (sp z) ∈ Ioo 0.138 0.184 := h.supp (.inl hz)
      rail [g,hr]
    · have : z ∈ tsupport (fun _ : V 4 => (0 : G)) := hz.1
      simp at this
  send z hz := by
    rcases hz with hz|hz
    · have g : radF (sp z) ∈ Ioo 0.138 0.184 := h.supp (.inr hz)
      exact g.1.trans_le (le_torRadF _)
    · exact (empty_send _ _ hz).elim

theorem core {m : ℕ∞} (h : StudioE e ξ r u m P) (ready : Ready γ (ke r) u) :
    Core γ r (e.expand ξ) u :=
  ⟨arena h.setup h.radius, ready⟩

section
variable [ClipAPI]

theorem Core.efflux (h : Core γ r s u) {J} (sub : J ⊆ Icc 0.123 r)
    (out : OutflowE (met u) J) : EffluxE (met u) 1 J where
  sliced z hz := (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (h.ready _ _ (sub hz)))
  temporal z hz := by rw [one_smul]; exact out z hz

variable [PanelAPI]

theorem Core.equipped (h : Core γ r s u) (per : u.Per univ)
    (out : OutflowE (met u) (Icc 0.123 0.140)) (ha : Rim a) :
    Equipped γ ⟨shopEAt r a, s, u⟩ where
  good := Radius.good r ha
  quiet := h.quiet ha
  inner := by
    have sub : {a} ⊆ Icc 0.123 r := singleton_subset_iff.mpr (by rail [ha,h.radius])
    exact PanelAPI.past_ballE (by rail [ha]) (by rail [ha]) (optic_periodic per γ)
      (PanelAPI.efflux_panelE (fun _ _ hz => h.ready _ _ (sub hz))
        (h.efflux sub fun z hz => out z (by rail [ha,mem_singleton_iff.mp hz])))

theorem Core.robustInner (h : Core γ r s u)
    (out : OutflowE (met u) (Icc 0.123 0.140)) (ha : Rim a)
    (cu : Continuous u.uncurry) (hp : 0 < P) (hu : Function.Periodic u P) :
    ∃ ε > 0, ∀ v : U, v.Per univ → (∀ t y, ‖v t y - u t y‖ < ε) →
      Shop.Past (optic γ v) univ (shopEAt r a).inner := by
  obtain ⟨ε,he,f⟩ := ClipAPI.ready_open (isCompact_ke _) cu hp hu h.ready
  have sub : {a} ⊆ Icc 0.123 r := singleton_subset_iff.mpr (by rail [h.radius,ha])
  obtain ⟨δ,hd,g⟩ := PanelAPI.efflux_openE isCompact_singleton
    (singleton_subset_iff.mpr (by rail [ha])) cu hp hu
    (h.efflux sub fun z hz => out z (by rail [ha,mem_singleton_iff.mp hz]))
  refine ⟨min ε δ, lt_min he hd, fun v hv b => ?_⟩
  have ready := f v fun _ _ _ => (lt_min_iff.mp (b _ _)).1
  exact PanelAPI.past_ballE (by rail [ha]) (by rail [ha]) (optic_periodic hv γ)
    (PanelAPI.efflux_panelE (fun _ _ hz => ready _ _ (sub hz))
      (g v fun _ _ _ => (lt_min_iff.mp (b _ _)).2))

end

structure East (γ : ℕ) (r P : ℝ) (e : Setup) (ξ : Slots ℝ) (u : U) (k : ℕ) : Prop where
  studio : StudioE e ξ r u k P
  ready : Ready γ (ke r) u
  level : 20 ≤ k
  iso : (Iso k univ).mem u
  per : u.Per univ
  periodic : Function.Periodic u P

namespace East

variable (h : East γ r P e ξ u k)
include h

local notation "X" => Setup.expand e ξ

theorem core : Core γ r X u := Archway.core h.studio h.ready

theorem shape : Shape k X := h.studio.setup.shape _

theorem pos : 0 < P := h.studio.setup.periodic.pos

theorem cd : u.Class 2 univ := iso_cd h.iso (le_trans (by decide) h.level)

theorem hub [ClipAPI] [PanelAPI] (hp : 1 ≤ P) (ha : Rim a) :
    Hub γ P ⟨shopEAt r a, X, u⟩ k where
  one := hp
  period := ⟨fun _ => rfl, h.studio.setup.periodic.expand h.studio.valid, h.periodic⟩
  shape := h.shape
  iso := h.iso
  per := h.per
  equipped := h.core.equipped h.per h.studio.rim ha
  robust := ⟨1,one_pos,fun _ _ _ => Shop.past_univ⟩

variable (g : Guard θ e ξ r u P)
include g

omit h in
theorem one : 1 ≤ P := let ⟨_,_,z⟩ := g.zephyr; z.one

variable [ClipAPI]

theorem cooling (ha : Rim a) :
    Cooling γ P ⟨shopEAt r a, X, u⟩ (ke r) (1.001/θ.S) where
  core := h.core.radius.core ha
  compact := isCompact_ke _
  ready := h.ready
  clip := h.core.matchClip
  damp := g.damped
  zephyr := g.zephyr

theorem cold [PanelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI] [LabelAPI]
    (hi : 600000 ≤ k) (ha : Rim a) {j} (lo : 1 ≤ j) (le : 200*j ≤ 199*θ.S) :
    Cold γ P ⟨shopEAt r a, X, u⟩ j := by
  have x : (1 : ℝ) ≤ j := by exact_mod_cast lo
  have y : 200*(j:ℝ) ≤ 199*θ.S := by exact_mod_cast le
  exact (h.cooling g ha).cold (h.hub (one g) ha) hi (by rail []) rfl lo (by rail [x,y])

end East

/-! ## Radial uniqueness -/

theorem lc_ineq {I : Type} [Fintype I] (l : LC I ℝ) (f : V 4 → I → ℝ)
    (z : V 4) (h : l.resid (WJ.j2 f z) = 0) :
    ‖wavePrincipal l.a f z‖ ≤ ‖LC.residL I ℝ l‖ * ‖(f z, grad f z)‖ := by
  have e : wavePrincipal l.a f z = l.resid (WJ.j1 f z, 0) := by
    simp [LC.resid, boxJet]
    exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h)
  rw [e]
  have g := (LC.residL I ℝ l).le_opNorm (WJ.j1 f z,0)
  rwa [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at g

theorem optic_cd [ClipAPI] (γ) (h : u.Class 2 univ) (z) :
    ContDiffAt ℝ 1 (optic γ u) z := by
  have d : ContDiffAt ℝ 1 (fun z => (clip γ).form.a (0,u.uncurry z)) z :=
    ((ClipAPI.a_cd γ).of_le (by decide)).contDiffAt.comp z
      (contDiffAt_const.prodMk ((h.at trivial).of_le (by decide)))
  exact d.matrix_inv (ClipAPI.good _ _).1.det_ne

def lip : Set (V 3) := {y | radF y ∈ Icc 0.123 0.133}

structure Wind (γ : ℕ) (u : U) : Prop where
  cd : u.Class 2 univ
  periodic : ∃ P > 0, Function.Periodic u P
  efflux : EffluxE (optic γ u) 1 (Icc 0.123 0.133)

abbrev verge (T : Set ℝ) : Set (V 4) := {z | z 0 ∈ T ∧ sp z ∈ lip}

section
variable [ClipAPI] [PanelAPI]

theorem Core.wind (h : Core γ r s u) (cd : u.Class 2 univ)
    (hp : 0 < P) (hu : Function.Periodic u P)
    (out : OutflowE (met u) (Icc 0.123 0.140)) :
    Wind γ u := by
  have sub : Icc 0.123 0.133 ⊆ Icc 0.123 r := fun _ hz => by rail [h.radius,hz]
  exact ⟨cd, ⟨_,hp,hu⟩, PanelAPI.efflux_panelE (fun _ _ hz => h.ready _ _ (sub hz))
    (h.efflux sub fun z hz => out z (by rail [hz]))⟩

theorem East.wind (h : East γ r P e ξ u k) : Wind γ u :=
  h.core.wind h.cd h.pos h.periodic h.studio.rim

variable {T : Set ℝ}

theorem Wind.depends (h : Wind γ u) (ht : IsLowerSet T) :
    PDE.Depends (optic γ u) (verge T) {z | radF (sp z) = 0.123} := by
  obtain ⟨P,hp,hu⟩ := h.periodic
  have ph : Function.Periodic (optic γ u) (tx P 0) := by
    intro z
    rw [← tx_sp z, ← tx_add]
    simp only [optic,uncurry_tx,hu (z 0),add_zero]
  simpa only [radialZoneE,one_mul] using! PanelAPI.depends_radialE (a := 0.123) (b := 0.133)
    ht hp ph one_ne_zero (by rail [])
    (fun _ _ => (optic_cd _ h.cd _).continuousAt.continuousWithinAt)
    (by simpa only [one_mul] using! h.efflux)

theorem Wind.zero [PDE.FinitePropagation] (h : Wind γ u) (ht : IsLowerSet T)
    (w : V 4 → G) (cw : ∀ z ∈ verge T, ContDiffAt ℝ 2 w z)
    (l : V 4 → LC SymIx ℝ) (cl : ContinuousOn l (verge T))
    (a : ∀ z ∈ verge T, (l z).a = (optic γ u z)⁻¹)
    (sol : ∀ z ∈ verge T, (l z).resid (WJ.j2 w z) = 0)
    (init : ∀ z : V 4, z 0 ∈ T → radF (sp z) = 0.123 → WJ.j1 w z = 0) :
    EqOn w 0 (verge T) := fun z hz =>
  ((h.depends ht).zero (fun _ _ => optic_cd _ h.cd _) (fun _ _ => optic_sliced ..) cw
    (((LC.residL SymIx ℝ).continuous.comp_continuousOn cl).norm)
    (fun y hy => by rw [← a y hy]; exact lc_ineq _ _ _ (sol y hy))
    (fun y hy => Prod.mk.inj (init y hy.1.1 hy.2)) z hz).1

end

namespace Arena

variable (h : Arena r s) (D : Doctrine) (u w : U) (δ : Slots ℝ)
  (t : ℝ) {x : V 3} (hc : x ∈ cube) (hx : radF x ≤ 0.138)
include h hc hx

theorem away : tx t x ∉ s.senders :=
  fun hs => (h.send _ hs).not_ge (by simpa using (torRadF_eq hc).le.trans hx)

theorem local_env : D.env s u t x = s.envBase t x := by
  simpa only [uncurry_tx] using
    (D.env_outside u (by simpa using hc) (h.away t hc hx)).eq_of_nhds

theorem local_denv : D.denvξ s u w δ t x = 0 := by
  by_contra ne
  apply h.away t hc hx
  apply D.denvξ_subset s u w δ
  exact ⟨subset_closure (by rwa [Function.mem_support,uncurry_tx]),
    by simpa using hc⟩

theorem local_eval : D.eval s u t x = D.form.resid (s.envBase t x, u.j2 t x) := by
  rw [← h.local_env D u t hc hx]
  rfl

theorem local_deval :
    D.devalξ s u w δ t x =
      fderiv ℝ D.form.resid (s.envBase t x, u.j2 t x) (0, w.j2 t x) := by
  rw [← h.local_env D u t hc hx, ← h.local_denv D u w δ t hc hx]
  rfl

end Arena

variable {T : Set ℝ}

theorem Wind.resid_zero [ClipAPI] [PanelAPI] [PDE.FinitePropagation]
    (h : Wind γ u) (shape : Shape 1 s)
    (ht : IsLowerSet T) (w : U)
    (cw : ∀ z ∈ verge T, ContDiffAt ℝ 2 w.uncurry z)
    (init : ∀ t ∈ T, ∀ x, radF x = 0.123 → w.j1 t x = 0)
    (sol : ∀ t ∈ T, ∀ x ∈ lip,
      fderiv ℝ (clip γ).form.resid (s.envBase t x,u.j2 t x) (0,w.j2 t x) = 0) :
    ∀ t ∈ T, ∀ x ∈ lip, w t x = 0 := by
  let l := fun z => (clip γ).form.lin (s.envBase.uncurry z,u.j2.uncurry z)
  have c := (ClipAPI.lin_cd γ).continuous.comp
    ((shape.smooth.envBase (k := 0)).cd.continuous.prodMk (ct (h.cd.j2 (k := 0))))
  have hw : EqOn w.uncurry 0 (verge T) := by
    refine h.zero ht _ cw l c.continuousOn (fun z _ => ?_) (fun z hz => ?_)
      (fun z hz he => by rw [← uncurry_j1]; exact init _ hz _ he)
    · exact (ClipAPI.good _ _).1.inv_inv.symm
    · rw [← uncurry_j2, (ClipAPI.regular _).lin_resid]
      exact sol _ hz.1 _ hz.2
  intro t ht x hx
  rw [← uncurry_tx w t x]
  exact hw (by simpa [verge, ht] using hx)

/-! ## Working with inner chambers -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v w : Ground E}

theorem slice_ct (h : v.Class k T) {t} (ht : t ∈ T) : Continuous (v t) := by
  have c : Continuous (tx t : V 3 → V 4) :=
    (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
  have e : v t = v.uncurry ∘ tx t := funext fun _ => (uncurry_tx ..).symm
  rw [e]
  exact continuous_iff_continuousAt.mpr fun _ =>
    (h _ ht _).continuousAt.comp c.continuousAt

theorem same_jet (span : Span T) (cv : v.Class 2 T) (cw : w.Class 2 T)
    {K} (hk : UniqueDiffOn ℝ K) (e : ∀ t ∈ T, EqOn (v t) (w t) K) :
    ∀ t ∈ T, EqOn (v.j2 t) (w.j2 t) K := by
  intro t ht x hx
  rw [← uncurry_tx v.j2 t x, ← uncurry_tx w.j2 t x, uncurry_j2, uncurry_j2]
  exact same_j2 (uniqueDiffOn_tx span.uniqueDiffOn hk)
    (fun _ hz => cv.at hz.1) (fun _ hz => cw.at hz.1) (fun _ hz => e _ hz.1 hz.2)
    (by simp [ht,hx])

theorem zero_jet : (0 : Ground E).j2 = 0 := by
  simpa only [zero_smul] using j2_smul (0 : ℝ) (0 : Ground E)

structure Screen (v : Ground E) (T : Set ℝ) : Prop where
  span : Span T
  cd : v.Class 2 T
  per : v.Per T

theorem screen_of_wave {m : ℝ} (span : Span T) (h : (Wave m T).mem v)
    (cd : v.Class 2 T) : Screen v T :=
  ⟨span, cd, fun _ ht => (WaveBall.pair h.choose_spec _ ht).1.per⟩

/-- Vanishing in the closed inflow region. -/
def Clear (a : ℝ) (v : Ground E) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x, torRadF x ≤ a → v t x = 0

theorem clear_of_safe (cd : v.Class k T) (ha : a ∈ Icc 0.1 0.175)
    (hw : ∀ t ∈ T, ∀ x ∈ ballE a, v t x = 0) : Clear a v T := by
  intro t ht
  have e : EqOn (v t) 0 (ballE a) := fun _ => hw _ ht _
  have f := e.closure (slice_ct cd ht) continuous_const
  exact fun _ hx => f ((mem_closure_ballE ha.1 ha.2).mpr hx)

theorem Screen.clear_j2 (h : Screen v T) (ha : a ∈ Icc 0.1 0.175)
    (hw : Clear a v T) : Clear a v.j2 T := by
  apply clear_of_safe (h.cd.j2 (k := 0)) ha
  have op : IsOpen (ballE a) := isOpen_lt continuous_torRadF continuous_const
  have f := same_jet h.span h.cd .zero op.uniqueDiffOn
    (fun _ ht _ hx => hw _ ht _ (le_of_lt hx))
  rw [zero_jet] at f
  exact fun _ ht _ hx => f _ ht hx

omit [NormedSpace ℝ E] in
theorem Clear.safe (h : Clear a v T) :
    ∀ t ∈ T, ∀ x ∈ ballE a, v t x = 0 :=
  fun t ht x hx => h t ht x (le_of_lt hx)

theorem Screen.safe_dt (h : Screen v T) (ha : a ∈ Icc 0.1 0.175) (hw : Clear a v T) :
    ∀ t ∈ T, ∀ x ∈ ballE a, v.dt t x = 0 := by
  intro t ht y hy
  have q := (h.clear_j2 ha hw).safe _ ht y hy
  rw [show v.dt t y = (v.j2 t y).1.2 0 from ((h.cd.of_le (by decide)).grad ht y 0).symm, q]
  rfl

end

theorem Radius.eq_of_ke {E : Type} {v w : V 3 → E} (hr : Radius r)
    (h : TPer v) (p : TPer w)
    (f : ∀ x ∈ cube, radF x ≤ 0.123 → v x = w x) (e : EqOn v w (ke r)) :
    EqOn v w univ := by
  intro x _
  obtain ⟨k,hk,-⟩ := torRadF_cube x
  rw [← h x k, ← p x k]
  obtain hx|hx := le_total (radF (x+grid k)) 0.123
  · exact f _ hk hx
  · exact e ⟨hx,(radF_lt _).le.trans (by rail [hr])⟩

variable {t : ℝ}

theorem Screen.state (h : Screen u T) (shape : Shape 1 s) (ht : t ∈ T) :
    TPer ((clip γ).state s u t) :=
  ((shape.env (k := 0) _ _).per t).map₂ (h.per.j2 h.cd h.span t ht) Prod.mk

theorem Screen.eval (h : Screen u T) (shape : Shape 1 s) (ht : t ∈ T) :
    TPer ((clip γ).eval s u t) :=
  (h.state shape ht).map _

theorem Screen.deval (h : Screen u univ) (shape : Shape 1 s)
    {w : U} (hw : Screen w T) (ht : t ∈ T) (δ) :
    TPer ((clip γ).devalξ s u w δ t) :=
  (h.state shape (mem_univ t)).map₂
    (((shape.denvξ (k := 0) (clip γ) _ _ δ).per t).map₂ (hw.per.j2 hw.cd hw.span t ht) Prod.mk)
    (fun a b => fderiv ℝ (clip γ).form.resid a b)

theorem past_span : Span (Iic 0) :=
  ⟨convex_Iic _, ⟨-1,by rail [],0,by rail [],by rail []⟩⟩

namespace East

variable (h : East γ r P e ξ u k)
include h

theorem screen : Screen u univ := ⟨.univ, h.cd, h.per⟩

local notation "X" => Setup.expand e ξ

theorem shape1 : Shape 1 X :=
  h.shape.of_le (by exact_mod_cast le_trans (by decide : 1 ≤ 20) h.level)

variable {w : U} [ClipAPI]

omit [ClipAPI] in
theorem deval {t} (hw : Screen w T) (ht : t ∈ T) :
    TPer ((clip γ).deval X u w t) :=
  h.screen.deval h.shape1 hw ht 0

theorem zero_iff (hw : Screen w T) (inner : Clear 0.123 w T) :
    (∀ t ∈ T, ∀ y ∈ univ, (clip γ).deval X u w t y = 0) ↔
    (∀ t ∈ T, ∀ y ∈ ke r, (e.expand ξ).dF u w t y = 0) := by
  have e (t y) (hy : y ∈ ke r) : (clip γ).deval X u w t y = (e.expand ξ).dF u w t y :=
    h.core.matchClip.deval (h.ready _ _ hy)
  constructor
  · intro f t ht y hy
    rw [← e _ _ hy]
    exact f _ ht _ trivial
  · intro f t ht y hy
    refine h.core.radius.eq_of_ke (w := 0) (h.deval hw ht) (fun _ _ => rfl)
      ?_ (fun _ hy => (e _ _ hy).trans (f _ ht _ hy)) hy
    intro z hc hz
    change (clip γ).devalξ _ _ _ _ _ _ = 0
    rw [h.core.local_deval _ _ _ _ _ hc (by rail [hz]),
      hw.clear_j2 (by rail []) inner _ ht z ((torRadF_eq hc).le.trans hz), ← Prod.zero_eq_mk, map_zero]

variable [PanelAPI] [PDE.FinitePropagation]

theorem blow (ht : IsLowerSet T) (hw : Screen w T) (inner : Clear 0.123 w T)
    (wave : ∀ t ∈ T, ∀ y ∈ lip, (clip γ).deval X u w t y = 0) :
    Clear 0.133 w T := by
  intro t ht' y hy
  obtain z|z := le_total (torRadF y) 0.123
  · exact inner _ ht' _ z
  obtain ⟨k,-,ek⟩ := torRadF_cube y
  rw [← hw.per _ ht' y k]
  rw [ek] at z hy
  refine h.wind.resid_zero h.shape1 ht w (fun _ hz => hw.cd.at hz.1)
    ?_ ?_ _ ht' _ ⟨z,hy⟩
  · intro v hv x hx
    exact congrArg Prod.fst (hw.clear_j2 (by rail []) inner _ hv _
      ((torRadF_eq (mem_cube_of_radF (by rail [hx]))).trans hx).le)
  · intro v hv x hx
    rw [← h.core.local_deval _ _ _ 0 _
      (mem_cube_of_radF (le_trans (by rail []) hx.1)) (hx.2.trans (by rail []))]
    exact wave _ hv _ hx

theorem stable (ha : Rim a) (g : Guard θ e ξ r u P) {m} (hm : 32 ≤ m) :
    Stable γ ⟨shopEAt r a,X,u⟩ m := by
  intro w hw cd fit sol
  have scr := screen_of_wave past_span hw cd
  have f : Clear 0.123 w (Iic 0) := clear_of_safe cd (by rail [])
    fun _ ht _ hx => (fit _ ht).1.2 _ (ballE_mono ha.1 hx)
  have f' := h.blow (isLowerSet_Iic 0) scr f fun _ ht _ _ => sol _ ht _ trivial
  have f'' : Clear 0.130 w (Iic 0) :=
    fun _ ht _ hx => f' _ ht _ (hx.trans (by rail []))
  exact g.zero w (hw.imp fun _ b => Wave_of_le b (by exact_mod_cast hm)) cd
    (fun _ ht => ⟨⟨(fit _ ht).1.1,f''.safe _ ht⟩,
      (fit _ ht).2.1,scr.safe_dt (by rail []) f'' _ ht⟩)
    ((h.zero_iff scr f).mp sol)

theorem working [ThermostatAPI] [ThermalLaw] [TurnAPI] [LabelAPI]
    (g : Guard θ e ξ r u P) (hi : 600000 ≤ k) (le : 200*k ≤ 199*θ.S)
    (ha : Rim a) : Working γ P ⟨shopEAt r a, X, u⟩ k where
  level := hi
  hub := h.hub (one g) ha
  cold j hj :=
    let ⟨_,_⟩ := hj
    h.cold g hi ha (by omega) (by omega)
  stable := h.stable ha g (by omega)

end East

theorem mkEntry [ThermostatAPI] [TurnAPI] [ThermalLaw] [RegAPI] [LabelAPI]
    [ClipAPI] [PanelAPI] [PDE.FinitePropagation] : Entry where
  east hi le studio g iso per periodic ready :=
    East.working ⟨studio,ready,le_trans (by decide) hi,iso,per,periodic⟩ g hi le

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Archway.mkEntry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway
