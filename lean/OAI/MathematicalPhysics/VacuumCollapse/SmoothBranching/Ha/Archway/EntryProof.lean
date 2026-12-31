module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Reactor.Voltage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Entry proof and tools on the expanding rim

* `Cooling`: application of the general chamber cooling law to either
  problem. Damping gives transport rates; the zephyr hypothesis pays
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
* Reversed shrinking chamber I. We also bootstrap an ancient wave
  solution in time, to use the guard condition. `West.working`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Archway

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealLinear

open _root_.Set Ground WJ EAlg
open EAlg.Reduced (Param)
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

open Reactor Ultra Micro Gear
open scoped FastGround

variable {γ k : ℕ} {θ : Turf} {P r a : ℝ} {e : Setup} {ξ : Slots ℝ} {u : U}

structure Cooling (γ : ℕ) (P : ℝ) (x : Cell) (K : Set (V 3)) (ν : ℝ) : Prop where
  core : (closure x.shop.out \ x.shop.inner 0) ∩ cube ⊆ K
  compact : IsCompact K
  ready : Ready γ K x.u
  clip : MatchClip γ x.scene x.u
  paint : x.scene.paint = Paint.basic 1
  damp : x.scene.Damped P x.u K
  zephyr : ∃ v < ν, Zephyr P v (met x.u) K

theorem season {x : Cell} {K} (w : Hub γ P x k) (hi : 3 ≤ k) (cp : IsCompact K) :
    Season x.scene P x.u K :=
  ⟨w.shape.of_le (by exact_mod_cast (show 2 ≤ k by omega)), w.period.scene,
    iso_cd w.iso hi, w.period.u, cp⟩

theorem Cooling.cold [LabelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI]
    {x : Cell} {K q m} (h : Cooling γ P x K (q/m))
    (w : Hub γ P x k) (hi : 600000 ≤ k) (hq : 0 < q)
    {j : ℕ} (hj : 1 ≤ j) (le : q*j < m) : Cold γ P x j := by
  obtain ⟨v,b,z⟩ := h.zephyr
  have e := w.established (show Top k from (le_trans (by decide) hi))
  have hz : Realizes P K (x.scene.lc x.u) (machine γ x).w :=
    Machine.realizes ⟨e.region, e.w_periodic⟩ fun _ _ hx =>
      h.clip.lc (h.ready _ _ hx)
  have hp : x.scene.paint = Paint.basic (- -1) := by simpa using h.paint
  have ja : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have qm := (le_mul_of_one_le_right hq.le ja).trans_lt le
  have hm := hq.trans qm
  have hz₁ := b.le.trans ((div_le_one hm).mpr qm.le)
  have r := ((season w (by omega) h.compact).rates h.damp.dry hp z hz₁ le_rfl (by rlinear)).1
  refine w.equipped.good.cold_panel h.core (z.cold r hz ?_)
  have b' : v * |(j:ℝ) - 1/2| < 1 :=
    calc
      _ ≤ (q/m) * j := mul_le_mul b.le (by rlinear [ja]) (abs_nonneg _) (by positivity)
      _ < 1 := by rwa [div_mul_eq_mul_div, div_lt_one hm]
  exact (add_lt_add_right b' _).trans_eq (neg_add_cancel 1)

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
theorem accept [PanelAPI] (ha : Rim a) : (shopEAt r a).Accepts ballStencil :=
  ⟨PanelAPI.forBall.2 r (by rail [h]), fun _ => PanelAPI.forBall.2 a (by rail [ha])⟩
theorem good [PanelAPI] (ha : Rim a) : (shopEAt r a).Good :=
  ⟨(h.accept ha).out, fun t => ⟨_,(h.accept ha).inner t⟩,
    fun _ => ball_mono (by rail [ha,h])⟩

theorem core (ha : Rim a) :
    (closure (shopEAt r a).out \ (shopEAt r a).inner 0) ∩ cube ⊆ ke r := by
  rintro x ⟨⟨hy,hz⟩,hc⟩
  rail [(mem_closure_ball h.pos h.half).mp hy,
    not_mem_ball hz, torRad_eq hc, ha]
where
  not_mem_ball {x} (h : x ∉ ball a) : ¬ torRad x < a := mt mem_ball.mpr h

theorem closed : ke r ⊆ closure (ball r) :=
  fun _ hx => (mem_closure_ball h.pos h.half).mpr ((torRad_le _).trans hx.2)

theorem central {x} (hx : x ∈ ke r) : torRad x = rad x :=
  torRad_eq (ke_cube h.half.le hx)

end Radius

structure Arena (r : ℝ) (s : Scene) : Prop where
  radius : Radius r
  sensors : ∀ z ∈ s.sensors, sp z ∈ ke r
  send : ∀ z ∈ s.senders, 0.138 < torRad (sp z)

/-- Core chamber with its clipped equation. -/
structure Core (γ : ℕ) (r : ℝ) (s : Scene) (u : U) : Prop extends Arena r s where
  ready : Ready γ (ke r) u

variable {s : Scene}

theorem Core.matchClip [ClipAPI] (h : Core γ r s u) : MatchClip γ s u :=
  ClipAPI.match_ready h.ready fun _ hz => h.sensors _ (.inl hz)

theorem Core.quiet (h : Core γ r s u) (ha : Rim a) : Quiet (shopEAt r a) s :=
  fun z hz h0 => (not_lt_of_ge (by rail [ha,h.send z hz] : a ≤ torRad (sp z)))
    (mem_ball.mp h0)

open scoped ENat

theorem arena {m : ℕ∞} (h : e.RightE m P) (hr : Radius r) : Arena r (e.expand ξ) where
  radius := hr
  sensors z hz := by
    rcases hz with hz|hz
    · have g : rad (sp z) ∈ Ioo 0.138 0.184 := h.supp (.inl hz)
      rail [g,hr]
    · have : z ∈ tsupport (fun _ : V 4 => (0 : G)) := hz.1
      simp at this
  send z hz := by
    rcases hz with hz|hz
    · have g : rad (sp z) ∈ Ioo 0.138 0.184 := h.supp (.inr hz)
      rw [torRad_eq (mem_cube_of_rad (by rail [g]))]
      exact g.1
    · exact (empty_send _ _ hz).elim

theorem core {m : ℕ∞} (h : StudioE e ξ r u m P) (ready : Ready γ (ke r) u) :
    Core γ r (e.expand ξ) u :=
  ⟨arena h.setup h.radius, ready⟩

section
variable [ClipAPI]

theorem Core.efflux (h : Core γ r s u) {J} (sub : J ⊆ Icc 0.123 r)
    (out : Outflow (met u) J) : Efflux (met u) 1 J where
  sliced z hz := (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (h.ready _ _ (sub hz)))
  temporal z hz := by rw [one_smul]; exact out z hz

variable [PanelAPI]

theorem Core.equipped (h : Core γ r s u) (per : u.Per univ)
    (out : Outflow (met u) (Icc 0.123 0.140)) (ha : Rim a) :
    Equipped γ ⟨shopEAt r a, s, u⟩ where
  good := h.radius.good ha
  quiet := h.quiet ha
  inner := by
    have sub : {a} ⊆ Icc 0.123 r := singleton_subset_iff.mpr (by rail [ha,h.radius])
    exact PanelAPI.past_ball (by rail [ha]) (by rail [ha]) (optic_periodic per γ)
      (PanelAPI.efflux_panel (fun _ _ hz => h.ready _ _ (sub hz))
        (h.efflux sub fun z hz => out z (by rail [ha,mem_singleton_iff.mp hz])))

theorem Core.robust (h : Core γ r s u)
    (out : Outflow (met u) (Icc 0.182 r))
    (cu : Continuous u.uncurry) (hp : 0 < P) (hu : Function.Periodic u P) :
    Robust γ (shopEAt r a) u := by
  obtain ⟨ε,he,f⟩ := ClipAPI.ready_open (isCompact_ke _) cu hp hu h.ready
  have sub : {r} ⊆ Icc 0.123 r := singleton_subset_iff.mpr (by rail [h.radius])
  obtain ⟨δ,hd,g⟩ := PanelAPI.efflux_open isCompact_singleton
    (singleton_subset_iff.mpr h.radius.pos) cu hp hu
    (h.efflux sub fun z hz => out z (by rail [h.radius,mem_singleton_iff.mp hz]))
  refine ⟨min ε δ, lt_min he hd, fun v hv b => ?_⟩
  have ready := f v fun _ _ _ => (lt_min_iff.mp (b _ _)).1
  exact PanelAPI.past_ball h.radius.pos h.radius.half (optic_periodic hv γ)
    (PanelAPI.efflux_panel (fun _ _ hz => ready _ _ (sub hz))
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
  robust := h.core.robust h.studio.edge (ct h.cd) h.pos h.periodic

variable (g : Guard θ e ξ r u P)
include g

omit h in
theorem one : 1 ≤ P := let ⟨_,_,z⟩ := g.zephyr; z.one

variable [ClipAPI]

theorem cooling (ha : Rim a) :
    Cooling γ P ⟨shopEAt r a, X, u⟩ (ke r) (0.9/θ.S) where
  core := h.core.radius.core ha
  compact := isCompact_ke _
  ready := h.ready
  clip := h.core.matchClip
  paint := rfl
  damp := g.damped
  zephyr := g.zephyr

theorem cold [PanelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI] [LabelAPI]
    (hi : 600000 ≤ k) (ha : Rim a) {j} (lo : 1 ≤ j) (le : 50*j ≤ 51*θ.S) :
    Cold γ P ⟨shopEAt r a, X, u⟩ j := by
  have x : (1 : ℝ) ≤ j := by exact_mod_cast lo
  have y : 50*(j:ℝ) ≤ 51*θ.S := by exact_mod_cast le
  exact (h.cooling g ha).cold (h.hub (one g) ha) hi (by rail []) lo (by rail [x,y])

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

def lip : Set (V 3) := {y | rad y ∈ Icc 0.123 0.133}

structure Wind (γ : ℕ) (u : U) : Prop where
  cd : u.Class 2 univ
  periodic : ∃ P > 0, Function.Periodic u P
  efflux : Efflux (optic γ u) 1 (Icc 0.123 0.133)

abbrev verge (T : Set ℝ) : Set (V 4) := {z | z 0 ∈ T ∧ sp z ∈ lip}

section
variable [ClipAPI] [PanelAPI]

theorem Core.wind (h : Core γ r s u) (cd : u.Class 2 univ)
    (hp : 0 < P) (hu : Function.Periodic u P)
    (out : Outflow (met u) (Icc 0.123 0.140)) :
    Wind γ u := by
  have sub : Icc 0.123 0.133 ⊆ Icc 0.123 r := fun _ hz => by rail [h.radius,hz]
  exact ⟨cd, ⟨_,hp,hu⟩, PanelAPI.efflux_panel (fun _ _ hz => h.ready _ _ (sub hz))
    (h.efflux sub fun z hz => out z (by rail [hz]))⟩

theorem East.wind (h : East γ r P e ξ u k) : Wind γ u :=
  h.core.wind h.cd h.pos h.periodic h.studio.rim

variable {T : Set ℝ}

theorem Wind.depends (h : Wind γ u) (ht : IsLowerSet T) :
    PDE.Depends (optic γ u) (verge T) {z | rad (sp z) = 0.123} := by
  obtain ⟨P,hp,hu⟩ := h.periodic
  have ph : Function.Periodic (optic γ u) (tx P 0) := by
    intro z
    rw [← tx_sp z, ← tx_add]
    simp only [optic,uncurry_tx,hu (z 0),add_zero]
  simpa only [radialZone,one_mul] using! PanelAPI.depends_radial (a := 0.123) (b := 0.133)
    ht hp ph one_ne_zero (by rail [])
    (fun _ _ => (optic_cd _ h.cd _).continuousAt.continuousWithinAt)
    (by simpa only [one_mul] using! h.efflux)

theorem Wind.zero [PDE.FinitePropagation] (h : Wind γ u) (ht : IsLowerSet T)
    (w : V 4 → G) (cw : ∀ z ∈ verge T, ContDiffAt ℝ 2 w z)
    (l : V 4 → LC SymIx ℝ) (cl : ContinuousOn l (verge T))
    (a : ∀ z ∈ verge T, (l z).a = (optic γ u z)⁻¹)
    (sol : ∀ z ∈ verge T, (l z).resid (WJ.j2 w z) = 0)
    (init : ∀ z : V 4, z 0 ∈ T → rad (sp z) = 0.123 → WJ.j1 w z = 0) :
    EqOn w 0 (verge T) := fun z hz =>
  ((h.depends ht).zero (fun _ _ => optic_cd _ h.cd _) (fun _ _ => optic_sliced ..) cw
    (((LC.residL SymIx ℝ).continuous.comp_continuousOn cl).norm)
    (fun y hy => by rw [← a y hy]; exact lc_ineq _ _ _ (sol y hy))
    (fun y hy => Prod.mk.inj (init y hy.1.1 hy.2)) z hz).1

end

namespace Arena

variable (h : Arena r s) (D : Doctrine) (u w : U) (δ : Slots ℝ)
  (t : ℝ) {x : V 3} (hx : rad x ≤ 0.138)
include h hx

theorem away : tx t x ∉ s.senders :=
  fun hs => (h.send _ hs).not_ge (by simpa using (torRad_le _).trans hx)

theorem local_env : D.env s u t x = s.envBase t x := by
  simpa only [uncurry_tx] using
    (D.env_outside u (by simpa using mem_cube_of_rad (hx.trans (by rail []))) (h.away t hx)).eq_of_nhds

theorem local_denv : D.denvξ s u w δ t x = 0 := by
  by_contra ne
  apply h.away t hx
  apply D.denvξ_subset s u w δ
  exact ⟨subset_closure (by rwa [Function.mem_support,uncurry_tx]),
    by simpa using mem_cube_of_rad (hx.trans (by rail []))⟩

theorem local_eval : D.eval s u t x = D.form.resid (s.envBase t x, u.j2 t x) := by
  rw [← h.local_env D u t hx]
  rfl

theorem local_deval :
    D.devalξ s u w δ t x =
      fderiv ℝ D.form.resid (s.envBase t x, u.j2 t x) (0, w.j2 t x) := by
  rw [← h.local_env D u t hx, ← h.local_denv D u w δ t hx]
  rfl

end Arena

variable {T : Set ℝ}

theorem Wind.resid_zero [ClipAPI] [PanelAPI] [PDE.FinitePropagation]
    (h : Wind γ u) (shape : Shape 1 s)
    (ht : IsLowerSet T) (w : U)
    (cw : ∀ z ∈ verge T, ContDiffAt ℝ 2 w.uncurry z)
    (init : ∀ t ∈ T, ∀ x, rad x = 0.123 → w.j1 t x = 0)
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

/-- Vanishing in the central closed ball. -/
def Clear (a : ℝ) (v : Ground E) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x, rad x ≤ a → v t x = 0

theorem clear_of_safe (cd : v.Class k T) (ha : 0 < a)
    (hw : ∀ t ∈ T, ∀ x ∈ ball a, v t x = 0) : Clear a v T := by
  intro t ht
  have e : EqOn (v t) 0 {x | rad x < a} :=
    fun _ hx => hw _ ht _ (subset_copies _ hx)
  have f := e.closure (slice_ct cd ht) continuous_const
  rw [closure_rad_lt ha] at f
  exact fun _ hx => f hx

theorem Screen.clear_j2 (h : Screen v T) (ha : 0 < a)
    (hw : Clear a v T) : Clear a v.j2 T := by
  have f := same_jet h.span h.cd .zero (uniqueDiffOn_rad_le ha)
    (fun _ ht _ hx => hw _ ht _ hx)
  rw [zero_jet] at f
  exact fun _ ht _ hx => f _ ht hx

omit [NormedSpace ℝ E] in
theorem Clear.safe (h : Clear a v T) (hp : v.Per T) :
    ∀ t ∈ T, ∀ x ∈ ball a, v t x = 0 := by
  rintro _ ht x ⟨k,hk⟩
  rw [← hp _ ht x k, h _ ht _ (le_of_lt hk)]

theorem Screen.safe_dt (h : Screen v T) (ha : 0 < a) (hw : Clear a v T) :
    ∀ t ∈ T, ∀ x ∈ ball a, v.dt t x = 0 := by
  intro t ht y hy
  have q := (h.clear_j2 ha hw).safe (h.per.j2 h.cd h.span) _ ht y hy
  rw [show v.dt t y = (v.j2 t y).1.2 0 from ((h.cd.of_le (by decide)).grad ht y 0).symm, q]
  rfl

end

structure Print {E : Type} [TopologicalSpace E] (v : V 3 → E) : Prop where
  ct : Continuous v
  per : TPer v

namespace Print

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {v w : V 3 → E}

theorem comp (h : Print v) {f : E → F} (c : Continuous f) :
    Print (f ∘ v) :=
  ⟨c.comp h.ct, fun _ _ => congrArg f (h.per ..)⟩

theorem prod (h : Print v) {u : V 3 → F} (p : Print u) :
    Print (fun x => (v x, u x)) :=
  ⟨h.ct.prodMk p.ct, fun _ _ => Prod.ext (h.per ..) (p.per ..)⟩

theorem zero [Zero E] : Print (0 : V 3 → E) :=
  ⟨continuous_const, fun _ _ => rfl⟩

theorem ke_of_ball [T2Space E] (h : Print v) (p : Print w) (hr : Radius r)
    (e : EqOn v w (ball r)) :
    EqOn v w (ke r) :=
  (e.closure h.ct p.ct).mono hr.closed

theorem ball_of_ke (h : Print v) (p : Print w)
    (f : ∀ x, rad x ≤ 0.123 → v x = w x) (e : EqOn v w (ke r)) : EqOn v w (ball r) := by
  rintro x ⟨k,hk⟩
  rw [← h.per x k, ← p.per x k]
  obtain hx|hx := le_total (rad (x+grid k)) 0.123
  · exact f _ hx
  · exact e ⟨hx,le_of_lt hk⟩

end Print

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Ground E} {t : ℝ}

theorem profile_print {m} (h : Profile m v) (t) : Print (v t) :=
  let q : v.Class 0 univ :=
    fun _ _ _ => (h.cd.of_le (by simp)).contDiffAt
  ⟨slice_ct q (mem_univ t), h.per _⟩

theorem Screen.print (h : Screen v T) (ht : t ∈ T) : Print (v t) :=
  ⟨slice_ct h.cd ht, h.per _ ht⟩

theorem Screen.print_j2 (h : Screen v T) (ht : t ∈ T) : Print (v.j2 t) :=
  ⟨slice_ct (h.cd.j2 (k := 0)) ht, h.per.j2 h.cd h.span _ ht⟩

end

section

variable {t : ℝ}

theorem Screen.state (h : Screen u T) (shape : Shape 1 s) (ht : t ∈ T) :
    Print ((clip γ).state s u t) :=
  (profile_print (shape.env (k := 0) _ _) t).prod (h.print_j2 ht)

variable [ClipAPI]

theorem Screen.eval (h : Screen u T) (shape : Shape 1 s) (ht : t ∈ T) :
    Print ((clip γ).eval s u t) :=
  (h.state shape ht).comp (ClipAPI.resid_cd γ).continuous

theorem Screen.deval (h : Screen u univ) (shape : Shape 1 s)
    {w : U} (hw : Screen w T) (ht : t ∈ T) (δ) :
    Print ((clip γ).devalξ s u w δ t) :=
  let f := ((ClipAPI.resid_cd γ).fderiv_right (m := 0) (by decide)).continuous
  ((h.state shape (mem_univ t)).prod
    ((profile_print (shape.denvξ (k := 0) (clip γ) _ _ δ) t).prod (hw.print_j2 ht))).comp
    ((f.comp continuous_fst).clm_apply continuous_snd)

end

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

theorem deval {t} (hw : Screen w T) (ht : t ∈ T) :
    Print ((clip γ).deval X u w t) :=
  h.screen.deval h.shape1 hw ht 0

theorem zero_iff (hw : Screen w T) (inner : Clear 0.123 w T) :
    (∀ t ∈ T, ∀ y ∈ ball r, (clip γ).deval X u w t y = 0) ↔
    (∀ t ∈ T, ∀ y ∈ ke r, (e.expand ξ).dF u w t y = 0) := by
  have e (t y) (hy : y ∈ ke r) : (clip γ).deval X u w t y = (e.expand ξ).dF u w t y :=
    h.core.matchClip.deval (h.ready _ _ hy)
  constructor
  · intro f t ht y hy
    rw [← e _ _ hy]
    exact (h.deval hw ht).ke_of_ball .zero h.core.radius (fun _ hy => f _ ht _ hy) hy
  · intro f t ht y hy
    refine (h.deval hw ht).ball_of_ke .zero ?_ (fun _ hy => (e _ _ hy).trans (f _ ht _ hy)) hy
    intro z hz
    change (clip γ).devalξ _ _ _ _ _ _ = 0
    rw [h.core.local_deval _ _ _ _ _ (by rail [hz]),
      hw.clear_j2 (by rail []) inner _ ht z hz, ← Prod.zero_eq_mk, map_zero]

variable [PanelAPI] [PDE.FinitePropagation]

theorem blow (ht : IsLowerSet T) (hw : Screen w T) (inner : Clear 0.123 w T)
    (wave : ∀ t ∈ T, ∀ y ∈ lip, (clip γ).deval X u w t y = 0) :
    Clear 0.133 w T := by
  intro t ht' y hy
  obtain z|z := le_total (rad y) 0.123
  · exact inner _ ht' _ z
  refine h.wind.resid_zero h.shape1 ht w (fun _ hz => hw.cd.at hz.1)
    ?_ ?_ _ ht' _ ⟨z,hy⟩
  · exact fun _ hv _ hx => congrArg Prod.fst (hw.clear_j2 (by rail []) inner _ hv _ hx.le)
  · intro v hv x hx
    rw [← h.core.local_deval _ _ _ 0 _ (hx.2.trans (by rail []))]
    exact wave _ hv _ hx

theorem stable (ha : Rim a) (g : Guard θ e ξ r u P) {m} (hm : 32 ≤ m) :
    Stable γ ⟨shopEAt r a,X,u⟩ m := by
  intro w hw cd fit sol
  have scr := screen_of_wave past_span hw cd
  have f : Clear 0.123 w (Iic 0) := clear_of_safe cd (by rail [])
    fun _ ht _ hx => (fit _ ht).1.2 _ (ball_mono ha.1 hx)
  have f' := h.blow (isLowerSet_Iic 0) scr f fun _ ht _ hx =>
    sol _ ht _ (mem_ball.mpr ((torRad_le _).trans_lt
      (hx.2.trans_lt (by rail [h.core.radius]))))
  have f'' : Clear 0.130 w (Iic 0) :=
    fun _ ht _ hx => f' _ ht _ (hx.trans (by rail []))
  exact g.zero w (hw.imp fun _ b => Wave_of_le b (by exact_mod_cast hm)) cd
    (fun _ ht => ⟨⟨(fit _ ht).1.1,f''.safe scr.per _ ht⟩,
      (fit _ ht).2.1,scr.safe_dt (by rail []) f'' _ ht⟩)
    ((h.zero_iff scr f).mp sol)

theorem working [ThermostatAPI] [ThermalLaw] [TurnAPI] [LabelAPI]
    (g : Guard θ e ξ r u P) (hi : 600000 ≤ k) (le : 50*k ≤ 51*θ.S)
    (ha : Rim a) : Working γ P ⟨shopEAt r a, X, u⟩ k where
  level := hi
  hub := h.hub (one g) ha
  cold j hj :=
    let ⟨_,_⟩ := hj
    h.cold g hi ha (by omega) (by omega)
  stable := h.stable ha g (by omega)

end East

/-! ## Reversed shrinking chamber -/

section

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r s : ℝ}
  {w : Ground (I → ℝ)}

theorem past_finish [RunAPI] (hp : l.Periodic P) (pos : 0 < P)
    (hr : l.Ready c r univ)
    (hw : l.Sol c 20 (Iic 0) 0 w)
    (tail : ∃ b ≤ 0, EqOn w 0 (Iic b)) :
    EqOn w 0 (Iic 0) := by
  obtain ⟨b,hb,t⟩ := tail
  let n := ⌊(b-1)/P⌋
  let a := n * P
  have ha : a < b := ((le_div_iff₀ pos).mp (Int.floor_le _)).trans_lt (by rail [])
  have sp : Span (Iic b) := ⟨convex_Iic _,a,ha.le,b,le_refl b,ha.ne⟩
  have d := ((hw.mono (Iic_subset_Iic.mpr hb)).smooth.of_le
    (by decide : 1 ≤ 2)).dt_congr .zero sp t
  have runs := ((hr.mono (subset_univ _)).runs (ha.trans_le hb)
    (hp.int_mul n).delay.aligned)
  have f := runs.unique (hw.mono Icc_subset_Iic_self) .zero
    (Prod.ext (t ha.le) (d ha.le))
  intro y hy
  obtain h|h := le_total y a
  · exact t (h.trans ha.le)
  · exact f ⟨h,hy⟩

variable [RegAPI]

private theorem paste {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : Ground E} (h : (Cake r).mem v) :
    (Tri (120000-2) 100000 (Iic 0)).mem v :=
  let ⟨_,_,f⟩ := Iso_tri (E := E) 120000
  let ⟨_,h⟩ := h
  let g := f (Iso_of_le h.1 (by decide)) (WS_per h.2)
  ⟨_,Tri_mono (Tri_of_le g (by norm_num) (by decide)) (subset_univ _)⟩

theorem past_boot [ThermAPI] (hp : l.Established P r)
    (hb : l.Bare) (hr : l.Ready c r univ)
    (hw : l.Sol c s (Iic 0) 0 w) (hs : 120000 ≤ s) :
    (Iso 100000 (Iic 0)).mem w :=
  let ⟨_,_,f⟩ := Tri_iso (E := I → ℝ) 100000
  let ⟨_,h⟩ := ThermAPI.boot past_span hr.choose_spec.delay.window_Iic
    (by rail []) (by norm_num)
    (hr.mono (subset_univ _)) hb.1 hb.2 (hw.of_le hs)
    (paste hp.lc) (fun _ hi => paste (hp.sender _ hi)) Tri_valid.zero_mem
  ⟨_,f (Tri_of_le h (by norm_num) (by decide))⟩

end

abbrev Hem (a : ℝ) := a ∈ Icc (0.120 : ℝ) 0.127

structure West (γ : ℕ) (a : ℝ) (θ : Turf) (P : ℝ) (i : Setup) (u : U) (k : ℕ) : Prop where
  high : 600000 ≤ k
  le : 2*k ≤ θ.S
  studio : StudioR i u k P
  guard : GuardR θ i u P
  iso : (Iso k univ).mem u
  per : u.Per univ
  periodic : Function.Periodic u P
  ready : Ready γ ki u
  place : Hem a

namespace West

variable {i : Setup} (h : West γ a θ P i u k)
include h
local notation "X" => Setup.expand i 0
local notation "c" => Cell.mk (shopR a) X u

theorem core :
    (closure (shopR a).out \ (shopR a).inner 0) ∩ cube ⊆ ki := by
  rintro x ⟨⟨-,hy⟩,hx⟩
  have le : torRad x ≤ a := not_lt.mp (mt mem_outer.mpr hy)
  rail [le,h.place.2,torRad_eq hx]

theorem quiet : Quiet (shopR a) X := by
  rintro z (hz|hz) hz'
  · have lt : rad (sp z) < 0.120 := h.studio.setup.supp (.inr hz)
    rail [lt,mem_outer.mp hz',torRad_le (sp z),h.place.1]
  · exact empty_send _ _ hz

variable [ClipAPI]

theorem cooling : Cooling γ P c ki (1.1/θ.S) where
  core := h.core
  compact := isCompact_ki
  ready := h.ready
  clip := ClipAPI.match_ready h.ready fun _ hz =>
    le_trans (le_of_lt (show rad _ < 0.120 from h.studio.setup.supp (.inl hz))) (by rail [])
  paint := rfl
  damp := h.guard.damped
  zephyr := h.guard.zephyr

variable [PanelAPI]

theorem hub : Hub γ P c k where
  one := let ⟨_,_,z⟩ := h.guard.zephyr; z.one
  period := ⟨fun _ => rfl, h.studio.setup.periodic.expand Setup.valid_zero, h.periodic⟩
  shape :=
    let ⟨_,hp,ht⟩ := h.studio.setup.timed
    ⟨h.studio.setup.smooth.expand, ⟨_,hp,ht.expand⟩, h.studio.setup.periodic.span_pos⟩
  iso := h.iso
  per := h.per
  robust := ⟨1,one_pos,fun _ _ _ => Shop.past_univ⟩
  equipped := by
    have ha : a ∈ Icc 0.120 0.127 := h.place
    refine ⟨⟨Shop.inward_univ _, fun _ => ⟨_,PanelAPI.forOuter.2 _ (by rail [ha])⟩,
      fun _ => subset_univ _⟩, ?_, h.quiet⟩
    have ready : Ready γ {x | rad x ∈ ({a} : Set ℝ)} u :=
      fun _ _ hx => h.ready _ _ (by rail [ha,mem_singleton_iff.mp hx])
    refine PanelAPI.past_outer (by rail [ha]) (by rail [ha])
      (optic_periodic h.per γ) (PanelAPI.efflux_panel ready ⟨fun _ hz => ?_,fun z hz => ?_⟩)
    · exact (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (ready _ _ hz))
    · rw [neg_one_smul]
      exact h.studio.rim z (by rail [ha,mem_singleton_iff.mp hz])

variable [RegAPI] [ThermAPI] [LabelAPI] [RunAPI]

attribute [local irreducible] Nat.sub

theorem stable {m} (hi : 120000 ≤ m) : Stable γ c m := by
  have top : Top k := (by decide : 500100 ≤ 600000).trans h.high
  have post := h.hub.established top
  have ready := h.hub.regular top
  intro w hw cd fit wave
  have sol : (machine γ c).Sol (shopR a) m (Iic 0) 0 w := by
    refine ⟨hw, fit, cd, fun t ht x hx => ?_⟩
    have g := ready.choose_spec
    rw [((g.mono (subset_univ _)).ready.op_eq g.delay.window_Iic cd) ht, machine_raw]
    exact wave _ ht _ hx
  have hi' : (120000 : ℝ) ≤ m := by exact_mod_cast hi
  have iso := past_boot post ⟨rfl,rfl⟩ ready sol hi'
  have tail := h.guard.zero w (screen_of_wave past_span hw cd).per iso cd
    (fun _ ht _ hx => (fit _ ht).1.2 _ (outer_anti h.place.2 hx))
    (fun _ ht _ hx => (h.cooling.clip.deval (h.ready _ _ hx)).symm.trans (wave _ ht _ trivial))
  have z := past_finish post.period (zero_lt_one.trans_le post.one) ready
    (sol.of_le (by rail [hi'])) (let ⟨b,b0,f⟩ := tail; ⟨b,b0,fun _ ht => f _ ht⟩)
  exact fun _ ht => z ht

theorem working [ThermostatAPI] [TurnAPI] [ThermalLaw] : Working γ P c k where
  level := h.high
  hub := h.hub
  stable := h.stable (by have := h.high; omega)
  cold j hj := by
    obtain ⟨lo,le⟩ := hj
    have jp : 1 ≤ j := by have := h.high; omega
    have jp' : (1 : ℝ) ≤ j := by exact_mod_cast jp
    have bound : (2 : ℝ)*j ≤ θ.S := by
      exact_mod_cast ((Nat.mul_le_mul_left 2 le).trans h.le)
    exact h.cooling.cold h.hub h.high (by rail []) jp (by rail [jp',bound])

end West

theorem mkEntry [ThermostatAPI] [TurnAPI] [ThermalLaw] [RegAPI] [LabelAPI] [ThermAPI]
    [ClipAPI] [PanelAPI] [RunAPI] [PDE.FinitePropagation] : Entry where
  east hi le studio g iso per periodic ready :=
    East.working ⟨studio,ready,le_trans (by decide) hi,iso,per,periodic⟩ g hi le
  west hi le studio g iso per periodic ready a :=
    West.working ⟨hi,le,studio,g,iso,per,periodic,ready,a⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Archway.mkEntry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Archway
