module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

open scoped Names

open_stabilization_methods

/-!
# Background station data for Ward identities

Preparation: use the undamped, constrained west chamber equations
on its open physical core (radius strictly below 0.133). We also note
some geometry useful with the Ward identities in the scope argument.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology Branching.EAlg SmoothBranching.EAlg SmoothBranching.Distr
open scoped ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

open Branching.Ha SmoothBranching.Ha

def kernel : Set M := {x | rad (sp x) < 0.133}

structure Stock [Cal.SiteCore] (b : Scope e n) : Prop where
  zones : b.Zones
  hut : b.Hut
  shrink : b.τ.scene = b.τ.setup.shrink
  hall : HallI b.τ.setup b.τ.u (e.θ.S * 90 / 100 : ℕ) b.P
  armor : ArmorI e.θ b.τ.setup b.τ.u b.P
  eqn : ∀ t x, x ∈ ki → b.τ.setup.shrink.F b.τ.u t x = 0

theorem stock
    [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Tracks] [Stage]
    [StoryAPI] [LatchAPI] [PaletteAPI] [Port.GeometryAPI] [HutAPI]
    (h : b.OK) : Stock b :=
  let o := h.render.bare.deck.outline
  ⟨h.geom, h.hut, o.live.shrink, o.fort.hallI, o.fort.armorI, o.fort.west_eq⟩

variable {x : M}

lemma kernel_open : IsOpen kernel :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma kern (h : rad (sp x) < 0.12) : x ∈ kernel :=
  lt_trans h (by norm_num)

lemma warm_kernel (h : x ∈ b.warm) : x ∈ kernel :=
  kern h.2.1

lemma kern_ki (h : x ∈ kernel) : sp x ∈ ki := show rad (sp x) ≤ 0.133 from le_of_lt h

lemma seam_i (x : M) : seam .i x = -2 * x 0 := by
  change 2 * (-1 * x 0) = _
  ring

/-- Conversion between a song's decoded port variation (scaled physically)
and the Ha convention for physical variations. -/
lemma scaled_portVary {θ : Turf} (s : Show θ) (a : Song θ) :
    Beat.scaled (s.portVary a).1 = dGland .i s.u a.u := by
  funext x
  conv_rhs => rw [← ten_mat (dGland _ _ _ _), mat_dGland, map_smul, seam_i]
  rfl

namespace Stock
open scoped SmoothBranching.Ultra.UPar

variable [Cal.SiteCore] (h : Stock b)
include h

lemma kernel (hx : x ∈ b.closedInside) : x ∈ Adj.kernel :=
  kern (h.hut.radius hx)

lemma valid : e.θ.Valid := h.hut.valid

lemma high : (1000000 : ℕ∞) ≤ (e.θ.S * 90 / 100 : ℕ) := by
  exact_mod_cast show 1000000 ≤ e.θ.S * 90 / 100 by upar at h.valid.tower

lemma locus : b.τ.setup.locus ⊆ b.heart :=
  fun x hx => h.zones.inside_heart (h.hut.hem.laid.inside x hx)

lemma sensors : b.τ.setup.sensors ⊆ b.closedInside :=
  fun _ hx => (h.locus (.inl hx)).1

lemma good (hx : x ∈ Adj.kernel) : Reduced.Good (b.τ.u.uncurry x) :=
  h.hall.good _ _ (kern_ki hx)

lemma cd : ContDiff ℝ 3 b.τ.u.uncurry :=
  h.hall.profile.cd.of_le (WithTop.coe_le_coe.mpr (le_trans (by decide) h.high))

lemma phys (hx : x ∈ Adj.kernel) : Beat.phys b.g x = gland .i b.τ.u x := by
  simp only [Beat.phys, Beat.scaled]
  rw [h.hut.west (kern_ki hx)]
  conv_rhs => rw [← ten_mat (gland _ _ _), mat_gland, map_smul, seam_i]
  rfl

lemma phys_ev (hx : x ∈ Adj.kernel) :
    Beat.phys b.g =ᶠ[𝓝 x] gland .i b.τ.u :=
  (kernel_open.eventually_mem hx).mono fun _ hy => h.phys hy

lemma desk (hx : x ∈ Adj.kernel) : b.τ.scene.Desk .i b.τ.u x := by
  rw [h.shrink]
  exact ⟨h.hut.right.shape.of_le le_top, rfl, h.cd.contDiffAt, h.good hx⟩

variable [BarrierAPI]

lemma constraint_ev (hx : x ∈ Adj.kernel) :
    (b.τ.scene.C b.τ.u).uncurry =ᶠ[𝓝 x] 0 := by
  rw [h.shrink]
  exact (kernel_open.eventually_mem hx).mono fun _ hy =>
    (h.hall.clear h.high h.armor.stable h.eqn).1 _ _ (kern_ki hy)

lemma vacuum (hx : x ∈ Adj.kernel) :
    ein 0 (WJ.j2 (Beat.phys b.g) x) = 0 := by
  rw [WJ.j2_congr (h.phys_ev hx), ← weft]
  exact (h.hall.clear h.high h.armor.stable h.eqn).2 x (kern_ki hx)

lemma ward [WardAPI] (hx : x ∈ Adj.kernel)
    {v : Ground G} (hv : ContDiffAt ℝ 2 v.uncurry x) :
    (NE b.τ.u (b.τ.scene.dF b.τ.u v)).uncurry x =
      dWeft .i b.τ.u v x + (b.τ.scene.B b.τ.u (b.τ.scene.dC b.τ.u v)).uncurry x := by
  have hc : (b.τ.scene.C b.τ.u).j1.uncurry x = 0 := by
    rw [Ground.uncurry_j1, WJ.j1_congr (h.constraint_ev hx)]
    refine Prod.ext rfl (funext fun i => ?_)
    simp [WJ.j1, grad, pd]
  have hf : (b.τ.scene.F b.τ.u).uncurry x = 0 := by
    rw [h.shrink]; exact h.eqn _ _ (kern_ki hx)
  have e := (h.desk hx).dward hv 0 hc hf
    (fun _ hz => (h.constraint_ev (h.kernel (h.sensors hz))).eq_of_nhds)
  rw [Scene.alloc_eq_zero h.hut.right.no_alloc] at e
  exact e.trans (sub_zero _)

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj
