module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Header facts for transferring marked geometry in the strong regime

Hb5, Hc3. We combine persistence of the header with graph
persistence, given calibration of the program. Spin persists as well
if metric convergence covers the finite-order loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header

set_option autoImplicit false
public section
open scoped Ultra.UPar

open Geometry Hb Bichar Cyl Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable [SiteCore] [HeaderFace]
variable {φ : Farm} {r : ℝ} {s₀ : Shell} (h : Header φ r s₀)
include h

theorem graphSetup : GraphSetup s₀.P Sector.R s₀.i s₀.sheet :=
  ⟨h.setting, _, h.gentle⟩

theorem twoPoles : TwoPoles s₀.P s₀.i s₀.sheet s₀.src s₀.sink :=
  ⟨h.ns, h.periodic_src, h.periodic_sink⟩

theorem protected_lt [GraphPersistenceAPI] {c : Code.Circuit} {P : ℝ} {p : Program}
    (hg : MarkedGeo c P Sector.R s₀.i s₀.sheet s₀.src s₀.sink p) :
    protectedRays c s₀.i p ⊆ {z | rad (sp z) < 0.104} :=
  fun _ hz => (sub_nonpos.mp (hg.protected_gap hz)).trans_lt (h.front.band ..).2

variable [HeaderStrong] {ι : Type} {l : Filter ι} {s : ι → Shell} (ht : StrongShell φ l s s₀)
include ht

theorem graphStrong :
    GraphStrong s₀.P Sector.R s₀.i s₀.sheet l (fun i => (s i).i) (fun i => (s i).sheet) where
  setup := by
    filter_upwards [ht.same_P, h.strong' ht] with i hP hi
    exact hP ▸ hi.graphSetup
  metric _ _ := (ht.chamber_i _ trivial).of_le (by
    exact_mod_cast (show 65 ≤ φ.j by upar at h.farm.turf.tower))
  sheet x hx := ((h.faceConvergence' ht).sheet x hx).of_le (by
    exact_mod_cast (show 1 ≤ φ.θ.G by upar at h.farm.turf.tower))

theorem movesPoles :
    MovesPoles s₀.P s₀.src s₀.sink l (fun i => (s i).i) (fun i => (s i).sheet)
      (fun i => (s i).src) (fun i => (s i).sink) where
  poles := by
    filter_upwards [ht.same_P, h.strong' ht] with i hP hi
    exact hP ▸ hi.twoPoles
  src_zero := ((h.faceConvergence' ht).src 0 trivial).tendsto_apply tendsto_const_nhds
  sink_zero := ((h.faceConvergence' ht).sink 0 trivial).tendsto_apply tendsto_const_nhds

variable {j : Job} (hp : j.P = s₀.P)
include hp

theorem tendsMetric {n : ℕ} {U : Set (V 4)}
    (hU : U ⊆ {x | rad (sp x) < Sector.R})
    (hh : TendsCOn n l (fun i => (s i).g) s₀.g X) :
    TendsMetric j n U l (fun i => (s i).i) s₀.i where
  tends y _ := tendsCOn_back (WithTop.coe_le_coe.mpr le_top) hh .i y trivial
  base y hy := h.setting.setup.reg y ⟨trivial, rad_nonneg _, le_of_lt (hU hy)⟩
  sliced y hy := by
    have hy' : ∀ᶠ x in 𝓝 y, rad (sp x) < Sector.R :=
      (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds (hU hy))
    filter_upwards [tendsto_fst.eventually (h.strong' ht), tendsto_snd.eventually hy']
      with v hi hx
    exact (hi.setting.setup.reg v.2 ⟨trivial, rad_nonneg _, hx.le⟩).sliced
  periodic := by rw [hp]; exact h.echo.back .i
  eventuallyPeriodic := by
    filter_upwards [h.strong' ht, ht.same_P] with i hi hP
    rw [hp, ← hP]
    exact hi.echo.back .i

variable [GraphPersistenceAPI]
  {p₀ : Program} {p : ι → Program}
  (hm : IsMarked j s₀.i p₀)
  (hg : MarkedGeo j.c j.P Sector.R s₀.i s₀.sheet s₀.src s₀.sink p₀)
  (hπ : Tendsto p l (𝓝 p₀))
  (he : ∀ᶠ i in l, IsMarked j (s i).i (p i))
include hm hg hπ he

theorem marked_strong :
    GeoContinues j.c j.P Sector.R s₀.i s₀.sheet p₀ l
      (fun i => (s i).i) (fun i => (s i).sheet)
      (fun i => (s i).src) (fun i => (s i).sink) p ∧
    (ClearCrossing j.c j.P s₀.i s₀.sheet p₀ →
      ∀ᶠ i in l, ClearCrossing j.c j.P (s i).i (s i).sheet (p i)) :=
  hg.move_strong hm.boxed
    (by rw [hp]; exact h.graphStrong ht)
    (by rw [hp]; exact h.movesPoles ht)
    (.of_marked hπ he)

theorem spin_strong [MarkAPI] (hh : TendsCOn j.loss l (fun i => (s i).g) s₀.g X)
    (hs : SpinOK j s₀.i p₀) :
    ∀ᶠ i in l, SpinOK j (s i).i (p i) := by
  have ho : IsOpen {x : V 4 | rad (sp x) < Sector.R} :=
    isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
  refine MarkAPI.spin_open hm hs ?_ (h.tendsMetric ht hp (Subset.refl _) hh)
    hπ he (h.marked_strong ht hp hm hg hπ he).1.programBundle
  rw [ho.interior_eq]
  intro x hx
  have hx' : rad (sp x) < 0.104 := h.protected_lt hg hx
  exact hx'.trans (show (0.104 : ℝ) < Sector.R by norm_num [Sector.R])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header
