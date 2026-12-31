module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareHub
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGlueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# The support condition at a square hub

Without an outer boundary, spatial support off the inner chamber
is preserved by the residual variations. The delayed readings need
not vanish at all: their actuators vanish throughout the inner chamber.

Also bridges from hubs to machines (in particular `deval_eq_op`).

## From isotropic estimates to chamber waves and forces

The path from a periodic tube or smooth field estimate to wave-machine estimates
occurs often in the return analyses. These conversions also apply on slabs. On
closed slabs we check the first derivative against actual exterior values;
thus while `Iso` on a slab is a restriction-only property, for `Wave` we ask in
addition for the qualitative `Class 1` property.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Ha

open SmoothBranching.Micro Stabilization.Branching.Micro SmoothBranching.WJ Stabilization.Branching.WJ Stabilization SmoothBranching.EAlg Stabilization.Branching.EAlg

local notation "U" => Ground (Ten ℝ)

namespace Shop.Torus
open Stabilization.Branching.Ha.Shop

variable {c : Shop}

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Ground E}
  {T : Set ℝ} {t : ℝ} {x : V 3}

omit [NormedSpace ℝ E] in
theorem blank (h : c.Torus) (hc : c.Good) (hu : ∀ t, c.Safe t (u t)) (hx : x ∈ c.inner t) :
    u.uncurry =ᶠ[𝓝 (tx t x)] 0 := by
  have m : Continuous (sp (n := 3)) := by unfold sp; fun_prop
  filter_upwards [((hc.inner t).choose_spec.torOpen.isOpen.preimage m).mem_nhds
    (show tx t x ∈ sp ⁻¹' c.inner t by simpa)] with z hz
  exact hu _ _ ((h.inner t).trans (h.inner (z 0)).symm ▸ show sp z ∈ c.inner t from hz)

theorem j2_eq (h : c.Torus) (hc : c.Good) (hu : ∀ t, c.Safe t (u t - v t)) (hx : x ∈ c.inner t) :
    u.j2 t x = v.j2 t x := by
  rw [← uncurry_tx u.j2, ← uncurry_tx v.j2, uncurry_j2, uncurry_j2]
  exact j2_congr ((h.blank hc (u := u - v) hu hx).mono fun _ hz => sub_eq_zero.mp hz)

theorem j2_of_blank (hz : u.uncurry =ᶠ[𝓝 (tx t x)] 0) :
    u.j2 t x = 0 := by
  rw [← uncurry_tx u.j2, uncurry_j2, j2_congr hz]
  exact Prod.ext (Prod.ext rfl (funext fun _ => pd_zero))
    (funext fun i => funext fun j => pds_zero (l := [i, j]))

theorem j2_zero (h : c.Torus) (hc : c.Good) (hu : ∀ t, c.Safe t (u t)) (hx : x ∈ c.inner t) :
    u.j2 t x = 0 :=
  j2_of_blank (h.blank hc hu hx)

theorem dt_safe (h : c.Torus) (hT : Span T) (hc : u.Class 1 T)
    (hu : ∀ t ∈ T, c.Safe t (u t)) (ht : t ∈ T) : c.Safe t (u.dt t) :=
  fun x hx => UniqueDiffWithinAt.eq_deriv T (hT.uniqueDiffOn _ ht)
    (hc.hasDerivAt ht x).hasDerivWithinAt
    ((hasDerivAt_const t (0:E)).hasDerivWithinAt.congr_of_mem
      (fun t' ht' => hu t' ht' x ((h.inner t).trans (h.inner t').symm ▸ hx)) ht)

theorem fits [ParaPhysAPI] [FiniteDimensional ℝ E]
    (h : c.Torus) (hT : Span T) (hw : (Wave 20 T).mem u)
    (hu : ∀ t ∈ T, c.Safe t (u t)) : c.FitsOn T u := by
  obtain ⟨_, hw : WaveBall ..⟩ := hw
  have o : c.st.Inward c.out := h.out.symm ▸ inward_univ _
  intro t ht
  obtain ⟨hb, hc⟩ := hw.pair t ht
  refine ⟨⟨?_, hu t ht⟩, ⟨?_, h.dt_safe hT hw.smooth hu ht⟩⟩
  · exact funext fun _ => o.eqOn_extendPhys (by norm_num) ⟨_, hb⟩ (by rw [h.out]; trivial)
  · exact funext fun _ => o.eqOn_extendPhys (by norm_num) ⟨_, hc⟩ (by rw [h.out]; trivial)

end Shop.Torus

namespace Reactor
open Stabilization.Branching.Ha.Reactor

variable {γ k : ℕ} {P : ℝ} {r : Cell}

theorem Quiet.off {c : Shop} {s : Scene} {t : ℝ} {x : V 3}
    (h : Quiet c s) (hc : c.Good) (hs : Shape 1 s) (hx : x ∈ c.inner t) :
    Taylor.Off s t x := by
  intro m
  obtain ⟨_, hi⟩ := hc.inner t
  obtain ⟨n, hn⟩ := exists_norm_add_grid_le x
  rw [← (hs.act (k := 0) m).per t x n, ← uncurry_tx (s.act m)]
  by_contra f
  refine h _ (s.footprint_act m ⟨subset_tsupport _ f, ?_⟩) ?_
  · rw [mem_preimage, sp_tx]
    exact mem_closedBall_zero_iff.mpr hn
  · rw [tx_zero, sp_tx]
    exact (hi.torOpen.shift ..).mpr hx

namespace Firm

variable (h : Firm γ P r k)
include h

theorem shape1 : Shape 1 r.scene :=
  h.hub.shape.of_le (by exact_mod_cast le_trans (by decide : 1 ≤ 500100) h.level)

theorem off {t : ℝ} {x : V 3} (hx : x ∈ r.shop.inner t) :
    Taylor.Off r.scene t x :=
  h.hub.equipped.quiet.off h.hub.equipped.good h.shape1 hx

theorem based : Taylor.Based univ univ r.scene r.u :=
  ⟨h.shape1, .univ,
   Iso_class (Iso_of_le h.hub.iso.choose_spec (le_trans (by decide) h.level)) isOpen_univ,
   fun _ _ _ => trivial⟩

theorem stationary [LabelAPI] : (machine γ r).Stationary r.shop P :=
  ⟨zero_lt_one.trans_le h.hub.one, (h.hub.established h.level).period, h.hub.period.shop,
   Machine.Ready.of_le (h.hub.regular h.level) le_rfl (h.hub.established h.level).level⟩

theorem deval_eq_on [LabelAPI] [RunAPI] [ClipAPI] {T} {v : U}
    (hw : (machine γ r).Window T) (hc : v.Class 2 T) :
    EqOn ((clip γ).deval r.scene r.u v) ((machine γ r).op v) T := by
  rw [← machine_raw]
  exact ((h.stationary.basic.mono (subset_univ _)).op_eq hw hc).symm

theorem deval_eq_op [LabelAPI] [RunAPI] [ClipAPI] {v : U} (hc : v.Class 2 univ) :
    (clip γ).deval r.scene r.u v = (machine γ r).op v :=
  funext fun t => h.deval_eq_on h.stationary.basic.window_univ hc (mem_univ t)

variable [Taylor.API] {u v : U}

theorem eval_safe (hs : ∀ t, r.shop.Safe t (u t - v t)) (t) :
    r.shop.Safe t ((clip γ).eval r.scene u t - (clip γ).eval r.scene v t) :=
  fun _ hx => sub_eq_zero.mpr ((Taylor.API.wave γ).off (h.off hx)
    (h.torus.j2_eq h.hub.equipped.good hs hx))

theorem deval_safe (u) (hs : ∀ t, r.shop.Safe t (v t)) (t) :
    r.shop.Safe t ((clip γ).deval r.scene u v t) :=
  fun _ hx => (Taylor.API.wave γ).off1 (h.off hx) u
    (h.torus.j2_zero h.hub.equipped.good hs hx)

theorem op_safe [LabelAPI] [RunAPI] [ClipAPI] (hc : v.Class 2 univ)
    (hs : ∀ t, r.shop.Safe t (v t)) (t) :
    r.shop.Safe t ((machine γ r).op v t) := by
  rw [← h.deval_eq_op hc]
  exact h.deval_safe _ hs t

theorem d2eval_safe (u) (hs : ∀ t, r.shop.Safe t (v t)) (w) (t) :
    r.shop.Safe t ((clip γ).d2eval r.scene u v w t) :=
  fun _ hx => (Taylor.API.wave γ).off2 (h.off hx) u
    (.inl (h.torus.j2_zero h.hub.equipped.good hs hx))

end Firm
end Reactor

end Ha

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Ground

theorem Wave_force {T : Set ℝ} {u : Ground E} {s b r : ℝ}
    (h : Wave s T u b) {c : Shop} (hs : ∀ t ∈ T, c.Safe t (u t))
    (hr : r - 1 ≤ s) :
    c.force r T u b := by
  obtain ⟨hc, h, _⟩ := Wave_iff.mp h
  exact ⟨hs, continuousOn_pi.mpr (fun x _ ht =>
    (hc.hasDerivAt ht x).continuousAt.continuousWithinAt), WS_of_le h hr le_rfl⟩

variable [FiniteDimensional ℝ E] [RegAPI]

theorem Iso_wave {k : ℕ} (lo : 2 ≤ k) :
    ∃ C > (0 : ℝ), ∀ {T} {u : Ground E} {b},
      Iso k T u b → Span T → u.Per T → u.Class 1 T →
      Wave ((k:ℝ) - 1) T u (C * b) := by
  obtain _|k := k
  · omega
  rw [Nat.cast_succ, add_sub_cancel_right]
  obtain ⟨C, hC, h⟩ := Iso_tri (E := E) k
  refine ⟨C, hC, ?_⟩
  intro _ _ _ hi hT hp hc
  have t := h hi hp
  exact Wave_iff.mpr ⟨hc, Tri_ws_zero t, Tri_ws_zero
    (Tri_dt (j := 0) (Tri_of_le t le_rfl (by omega)) hc hT)⟩

theorem Iso_wave_mem {k : ℕ} {T : Set ℝ} {u : Ground E}
    (hi : (Iso k T).mem u) (hT : Span T) (hp : u.Per T) (hc : u.Class 1 T)
    (lo : 2 ≤ k) {s : ℝ} (hs : s + 1 ≤ k) :
    (Wave s T).mem u :=
  let ⟨_, _, h⟩ := Iso_wave (E := E) lo
  ⟨_, Wave_of_le (h hi.choose_spec hT hp hc) (le_sub_iff_add_le.mpr hs)⟩

end Ground

namespace Ha.Shop.Tube
open Stabilization.Branching.Ha.Shop

variable {c : Shop} {k : ℕ} {P : ℝ} {u : Ground E} {s : ℝ}

theorem cd [CompleteSpace E] (h : c.Tube P k u) {j : ℕ} (hl : j < k) :
    u.Class j univ :=
  Iso_class (Iso_of_le h.iso.choose_spec hl) isOpen_univ

variable [FiniteDimensional ℝ E] [RegAPI]

theorem wave (h : c.Tube P k u) (lo : 2 ≤ k) (hs : s + 1 ≤ k) :
    (Wave s univ).mem u :=
  Iso_wave_mem h.iso .univ h.per (h.cd lo) lo hs

theorem force (h : c.Tube P k u) (lo : 2 ≤ k) (hs : s ≤ k) :
    (c.force s univ).mem u :=
  (h.wave lo ((sub_add_cancel s 1).le.trans hs)).imp fun _ hw =>
    Wave_force hw (fun t _ => h.safe t) le_rfl

end Ha.Shop.Tube

namespace Ultra.GBound
open Stabilization.Branching.Ultra.GBound

variable {R : Hy ℝ → Hy ℝ → Prop} {a : Hy ℝ}
  {T : Hy (Set ℝ)} {u : Hy (Ground E)} {k : ℕ} {r s : ℝ} {c : Hy Shop}

theorem wave_force (h : GBound R (Wave s T) u a)
    (hs : Ev (∀ t ∈ T, c.Safe t (u t))) (hr : r - 1 ≤ s) :
    GBound R (c.force r T) u a :=
  h.map (hs.mono fun hs _ hw => Wave_force hw hs hr)

variable [FiniteDimensional ℝ E] [RegAPI] {b : Budget} [g : GRel R b]
include g

theorem iso_wave (h : GBound R (Iso k T) u a)
    (hT : Ev (Span T)) (hp : Ev (u.Per T)) (hc : Ev (u.Class 1 T))
    (lo : 2 ≤ k) (hs : s + 1 ≤ k) :
    GBound R (Wave s T) u a := by
  obtain ⟨C, _, hC⟩ := Iso_wave (E := E) lo
  apply h.map_constant C
  filter_upwards [hT, hp, hc] with _ hT hp hc _ hi using
    Wave_of_le (hC hi hT hp hc) (le_sub_iff_add_le.mpr hs)

theorem iso_wave_univ (h : GBound R (Iso k univ) u a)
    (hp : Ev (u.Per univ)) (lo : 2 ≤ k) (hs : s + 1 ≤ k) :
    GBound R (Wave s univ) u a :=
  h.iso_wave (.of_forall .univ) hp
    (h.mem.mono fun hi => Iso_class (Iso_of_le hi.choose_spec lo) isOpen_univ) lo hs

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
