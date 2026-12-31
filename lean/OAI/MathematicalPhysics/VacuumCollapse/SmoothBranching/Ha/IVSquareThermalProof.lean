module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareThermal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacCrate
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Shiny regularity: acquisition and use

In the fixed-shop neighborhood, including periodicity, we can use
the almanac's ordinary-budget crate estimates simultaneously in all
directions. This gives Shiny estimates (isotropic instead of Cake).
We record also the simple edge-continuity principle.

Then use shiny machines (not necessarily from a hub).
Convert shiny bounds to Cake using periodicity and the isotropic
bound. Likewise in boxes. This supplies all the coefficient
conditions in the wave box-boot theorem.
-/

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

/-! ## Hubs -/

section
namespace Reactor
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open scoped ENat

-- The scene sheet is a large product.

set_option synthInstance.maxSize 2048

variable {γ k j : ℕ} {P : ℝ} {h : Cell} {v : Hy Cell} {B : Hy Box} {x : HC Cell}

theorem self_near (w : Hub γ P h k) (hk : HubLevel k) : HubNear γ P h k h :=
  ⟨hk, w, w.lit, .of_forall rfl, .of_forall w.period⟩

theorem self_box (w : Hub γ P h k) (hk : HubLevel k)
    {n : ℕ} (hd : Ev (B.dim ≤ n)) :
    HubBox γ P h k B h where
  dim := ⟨n, hd⟩
  vertex _ _ := self_near w hk
  iso := (Iso_valid.bound_const w.iso).const_box Iso_valid.evValid B
  sheet := (Score_valid.bound_const (w.shape.score w.period.scene)).const_box
    Score_valid.evValid B

def close (u w : U) (ε : ℝ) := ∀ t x, ‖u t x - w t x‖ < ε

theorem close.tri {u v w : U} {ε : ℝ}
    (h₁ : close u v (ε/2)) (h₂ : close v w (ε/2)) :
    close u w ε := by
  intro t x
  rw [← sub_add_sub_cancel (u t x) (v t x)]
  exact (norm_add_le ..).trans_lt (by simpa only [add_halves] using add_lt_add (h₁ t x) (h₂ t x))

theorem ev_close {u : U} {w : Hy U} (hu : w - u ≺₀g[Iso k univ] 1)
    {ε : ℝ} (he : 0 < ε) : Ev (close w u ε) :=
  (Iso_evValid.little_one.mp hu _ (half_pos he)).mono fun h t x =>
    (Iso_eval h (mem_univ t) x).trans_lt (half_lt_self he)

public theorem HubNear.persist (hv : HubNear γ P h k v) : Ev (Hub γ P v k) := by
  obtain ⟨ε, he, he'⟩ := hv.hub.robust
  have c := hv.lit.calm
  filter_upwards [hv.shop, hv.period, hv.lit.equipped, c.shape, c.per, c.u.mem,
    ev_close c.u (half_pos he)] with _ hs hP eq sh p i d
  refine ⟨hv.hub.one, hP, sh, ?_, p, eq, ?_⟩
  · simpa only [sub_add_cancel] using Iso_valid.add_mem i hv.hub.iso
  rw [hs]
  exact ⟨_, half_pos he, fun u hu hc => he' _ hu (close.tri hc d)⟩

theorem profile {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Ground E}
    (hi : (Iso k univ).mem f) (hp : f.Per univ) (lo : j+1 ≤ k) : Profile j f :=
  let ⟨_, hi⟩ := hi
  ⟨contDiff_iff_contDiffAt.mpr (fun z =>
    (Iso_class (Iso_of_le hi lo) isOpen_univ).at (mem_univ (z 0))),
    fun t => hp t trivial⟩

public theorem Firm.persists_firm [ClipAPI] (w : Firm γ P h k) (hv : HubNear γ P h k v) :
    Ev (Firm γ P v k) := by
  obtain ⟨ε, he, he'⟩ := ClipAPI.ready_open (γ := γ) isCompact_cube
    (profile (j := 0) w.hub.iso w.hub.per (le_trans (by decide) w.level)).cd.continuous
    (zero_lt_one.trans_le w.hub.one) w.hub.period.u (fun t x _ => w.ready t x trivial)
  filter_upwards [hv.persist, hv.shop, ev_close hv.lit.calm.u he] with _ p hs d
  refine ⟨w.level, p, hs ▸ w.torus, fun t x _ => ?_⟩
  obtain ⟨n, hn⟩ := Micro.exists_norm_add_grid_le x
  rw [← p.per t trivial x n]
  exact he' _ (fun t x _ => d t x) t _ (by simpa [cube] using hn)

/-! ## Lines detect continuity -/

theorem near_congr (hv : HubNear γ P h k v) {y : Hy Cell} (he : Ev (v = y)) :
    HubNear γ P h k y := by
  refine ⟨hv.level, hv.hub, ⟨?_, ?_⟩, ?_, ?_⟩
  · have c := hv.lit.calm
    exact {
      bend := {
        erase := by filter_upwards [c.bend.erase, he] with _ h e using e ▸ h
        inside x hx z hz n := by
          filter_upwards [c.bend.inside x hx z hz n, he] with _ h e using e ▸ h }
      shape := by filter_upwards [c.shape, he] with _ h e using e ▸ h
      keys := by filter_upwards [c.keys, he] with _ h e using e ▸ h
      per := by filter_upwards [c.per, he] with _ h e using e ▸ h
      sheet := c.sheet.congr (he.mono fun e => by rw [e])
      u := c.u.congr (he.mono fun e => by rw [e]) }
  · filter_upwards [hv.lit.equipped, he] with _ h e using e ▸ h
  · filter_upwards [hv.shop, he] with _ h e using e ▸ h
  · filter_upwards [hv.period, he] with _ h e using e ▸ h

open Stabilization.Branching.Ha.Bench Stabilization.Branching.Ha.Bench.Edge

public theorem HubNear.continuous (hv : HubNear γ P h k v)
    {E : Type} [AddCommGroup E] [Module ℝ E] (f : Cell → E)
    {q : Gauge E} (hq : q.Valid)
    (hf : ∀ ⦃B : Hy Box⦄ ⦃x : HC Cell⦄, HubBox γ P h k B x → Ev (B.dim ≤ 1) → f x ≲g[q.box B] 1) :
    f v - f h ≺₀g[q] 1 := by
  have c := hv.lit.calm
  obtain ⟨d, hi, hs⟩ := ((pack (y := v) Iso_valid Cell.u hv.hub.iso c.u).and
    (pack (x := h) (y := v) Score_valid (fun x => x.scene.sheet)
      (hv.hub.shape.score hv.hub.period.scene) c.sheet)).exists
  have hd : Ev (d.box.dim ≤ 1) := .of_forall (le_of_eq (Box.dim_raise _ _))
  refine unpack d hq f (hf (B := d.box) (x := Edge.link h v) ⟨⟨1, hd⟩, ?_, hi, hs⟩ hd)
  intro a ha
  have e : Ev (d.box.At (h = Edge.link h v ∨ v = Edge.link h v)) :=
    by
      refine .of_forall ?_
      intro _
      exact ((Box.unit ∅).at_join d.width h v (fun z => h = z ∨ v = z)).mpr
        ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inr rfl⟩
  have ea : Ev (h = vertex a (Edge.link h v) ∨ v = vertex a (Edge.link h v)) := ev_at.mp e a ha
  rcases ev_or.mp ea with g|g
  · exact near_congr (self_near hv.hub hv.level) g
  · exact near_congr hv g

/-! ## Edits -/

local notation "S" => PDE.Ein.Settings
local notation "Knob" => U × Ground S

def inl : S →ₗ[ℝ] Setup.Wire := LinearMap.inl ..

def bump : Ground S →ₗ[ℝ] Sheet where
  toFun u := (fun _ t x => inl (u t x), 0)
  map_add' u v := Prod.ext
    (funext fun _ => funext fun t => funext fun x => map_add inl (u t x) (v t x))
    (add_zero _).symm
  map_smul' a u := Prod.ext
    (funext fun _ => funext fun t => funext fun x => map_smul inl a (u t x))
    (smul_zero a).symm

theorem bump_eq (q : Knob) :
    (h.edit q).scene.sheet - h.scene.sheet = bump (q.2 - h.dial.2) := by
  refine Prod.ext (funext fun i => funext fun t => funext fun x => Prod.ext rfl ?_) ?_
  · exact sub_self ((h.scene.setup.wires i t x).2)
  · exact sub_self h.scene.sheet.2

theorem iso_pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Ground E} {A}
    (hu : Iso k univ u A) : Iso k univ (fun t x => (u t x, (0:F))) A := by
  have hop : (Gauge.ofNorm.op .ofNorm) (LinearMap.inl ℝ E F) 1 := by
    refine ⟨zero_le_one, fun x r hx => ?_⟩
    change max ‖x‖ ‖(0:F)‖ ≤ 1 * r
    rw [norm_zero, one_mul]
    exact max_le hx ((norm_nonneg _).trans hx)
  rw [← one_mul A]
  exact Gauge.cube_map (p := Gauge.ofNorm) (q := Gauge.ofNorm)
    (f := u.uncurry) (k := k) (LinearMap.inl ℝ E F) hop hu

theorem bump_score {u} {A} (hu : Iso k univ u A) : Score k (bump u) A := by
  have hz : Score k 0 A := Score_valid.zero_of_nonneg (Iso_valid.nonneg hu)
  exact ⟨⟨Iso_valid.nonneg hu, fun _ => iso_pair hu⟩, hz.2⟩

theorem edit_station (w : Hub γ P h j) (q : Knob) (hq : (dialGauge P k).mem q)
    (hi : j+1 ≤ k) :
    Period P (h.edit q) ∧ Shape j (h.edit q).scene ∧ (h.edit q).u.Per univ := by
  obtain ⟨_, hu, hs⟩ := hq
  have a := w.period.scene.setup
  have b := w.shape.smooth.setup
  obtain ⟨_, e, p⟩ := w.shape.timed
  exact ⟨
    ⟨w.period.shop,
      { w.period.scene with setup := { a with localS := hs.1.2 } }, hu.1.2⟩,
    ⟨⟨{ b with localS := profile ⟨_, hs.2⟩ hs.1.1 hi }, w.shape.smooth.paint⟩,
      ⟨_, e, ⟨{ p.setup with }, p.recv, p.send⟩⟩, w.shape.span_pos⟩,
    hu.1.1⟩

public theorem Strong.edit_near (w : Strong γ P h k) (lo : HubLevel (k-1)) {q : Hy Knob}
    (hq : q - h.dial ≺₀g[dialGauge P k] 1) :
    HubNear γ P h (k-1) (h.edit q) := by
  have hi := Nat.sub_le k 1
  have w' := w.hub.lower hi
  have hx : Ev ((dialGauge P k).mem q) := hq.mem.mono fun g =>
    sub_add_cancel q h.dial ▸ dial_valid.add_mem g w.hub.dial_mem
  have st := hx.mono (fun g => edit_station w' q g (by unfold HubLevel at lo; omega))
  have du : (h.edit q).u - h.u ≺₀g[Iso (k-1) univ] 1 :=
    hq.map (.of_forall fun _ g => Iso_of_le g.1.2 hi)
  refine ⟨lo, w', ⟨?_, ?_⟩, .of_forall rfl, st.mono (·.1)⟩
  · refine ⟨w'.lit.calm.bend, st.mono (·.2.1), .of_forall ⟨rfl, rfl, rfl, rfl⟩,
      st.mono (·.2.2), hq.map (.of_forall fun _ g => ?_), du⟩
    rw [bump_eq]
    exact bump_score (Iso_of_le g.2.2 hi)
  · obtain ⟨_, he, hp⟩ := w.robust
    filter_upwards [st, ev_close du he] with _ s d
    exact ⟨w.hub.equipped.good, hp _ s.2.2 d, w.hub.equipped.quiet⟩

public theorem Strong.edit_box (w : Strong γ P h k) (lo : HubLevel (k-1))
    {n : ℕ} (hd : Ev (B.dim ≤ n)) {q : HC Knob}
    (hv : ∀ a : Hy (Finset ℕ), Ev (a ⊆ B.axes) → vertex a q - h.dial ≺₀g[dialGauge P k] 1)
    (hq : q ≲g[(dialGauge P k).box B] 1) :
    HubBox γ P h (k-1) B (h.edit q) := by
  have hi := Nat.sub_le k 1
  refine ⟨⟨_, hd⟩, fun a ha => w.edit_near lo (q := vertex a q) (hv a ha), ?_, ?_⟩
  · exact hq.box_map Iso_evValid (LinearMap.fst ..)
      (fun _ g => g.map (.of_forall fun _ h => Iso_of_le h.1.2 hi))
  · have dq := (dial_valid.evValid.box B).sub hq
      ((dial_valid.bound_const w.hub.dial_mem).const_box dial_valid.evValid B)
    have b : bump (q.2 - h.dial.2) ≲g[(Score (k-1)).box B] 1 :=
      dq.box_map Score_valid.evValid (bump.comp (LinearMap.snd ..))
        (fun _ g => g.map (.of_forall fun _ h => bump_score (Iso_of_le h.2.2 hi)))
    exact ((Score_valid.evValid.box B).add b
      (self_box (w.hub.lower hi) lo hd).sheet).congr
        (.of_forall (funext fun _ => (sub_eq_iff_eq_add.mp (bump_eq (h := h) q)).symm))

/-! ## Shiny via crate bounds -/

theorem low (bx : HubBox γ P h k B x) : 500100 ≤ k :=
  (bx.vertex B.axes (.of_forall fun z => z)).level

public theorem HubBox.mix (bx : HubBox γ P h k B x) :
    Wiring.Mix .base B (k-1) h.scene.setup x.scene := by
  obtain ⟨_, hd⟩ := bx.dim
  exact build_mix (le_trans (by decide) (low bx)) (Std.of_le (.const _) hd)
    (ev_at.mpr fun a ha => (bx.vertex a ha).lit.calm.keys)
    (ev_at.mpr fun a ha => (bx.vertex a ha).lit.calm.shape)
    bx.sheet

theorem crate (bx : HubBox γ P h k B x) :
    Crate .base B k k h.scene.setup x.scene x.u :=
  crate_base bx.mix bx.iso
    (ev_at.mpr fun a ha => (bx.vertex a ha).lit.calm.per)
    (le_trans (by decide) (low bx)) le_rfl

section Coeff
variable [RegAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def Coeff (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) (f : Cell → Ground E) :=
  ∀ ⦃B : Hy Box⦄ ⦃x : HC Cell⦄, HubBox γ P h k B x → Through .base B k (f x)

variable {f : Cell → Ground E}

theorem Coeff.box (hf : Coeff γ P h k f)
    (bx : HubBox γ P h k B x) (hj : j + 13 ≤ k) :
    f x ≲g[(Iso j univ).box B] 1 := by
  apply GBound.box_tri_iso
  refine GBound.box_tri_of_ws fun i hi => ?_
  have hij : (i:ℝ) ≤ j := by exact_mod_cast hi
  have hj' : (j:ℝ) + 13 ≤ k := by exact_mod_cast hj
  exact (hf bx (j + 8 - (i:ℝ)) i (by linarith only [hij])
    (by linarith only [hj'])).box_ws_of_le (by linarith only) le_rfl

theorem Coeff.prof (hf : Coeff γ P h k f)
    (w : Hub γ P h k) (lo : HubLevel k) (hp : (f h).Per univ) :
    Profile (k-14 : ℕ) (f h) := by
  have bx := self_box w lo (B := .unit ∅) (.of_forall le_rfl)
  unfold HubLevel at lo
  exact profile (ev_const.mp (hf.box bx (j := k-13) (by omega)).of_const_box.mem)
    hp (by omega)

theorem Coeff.near (hf : Coeff γ P h k f) (hv : HubNear γ P h k v) :
    f v - f h ≺₀g[Iso (k-14) univ] 1 := by
  exact hv.continuous f Iso_valid fun _ _ bx _ => hf.box bx (by have := low bx; omega)

end Coeff

variable [RegAPI] [Wiring.API] [ClipAPI] [Micro.MoserAPI]

theorem coeff_lc :
    Coeff γ P h k (fun x => (machine γ x).lc) :=
  fun _ _ bx => ((crate bx).stored γ).lc

theorem coeff_sensor (i : ℕ) :
    Coeff γ P h k (fun x => (machine γ x).delay.sensor i) :=
  fun _ _ bx => ((crate bx).stored γ).sensor i

theorem coeff_sender (i : ℕ) :
    Coeff γ P h k (fun x => (machine γ x).delay.sender i) :=
  fun _ _ bx => ((crate bx).stored γ).sender i

variable [LabelAPI]

theorem shiny (w : Hub γ P h k) (lo : HubLevel k) :
    (machine γ h).Shiny P (k-14) := by
  have he := w.established lo
  exact {
    one := w.one
    layout := he.layout
    period := he.period
    lc := coeff_lc.prof w lo (Cake_mem_per he.lc)
    sensor i hi := (coeff_sensor i).prof w lo (Cake_mem_per (he.sensor i hi))
    sender i hi := (coeff_sender i).prof w lo (Cake_mem_per (he.sender i hi)) }

theorem shiny_near (hv : HubNear γ P h k v) :
    (machine γ h).ShinyNear P (k-14) (machine γ v) where
  base := shiny hv.hub hv.level
  moving := (hv.persist).mono fun w => shiny w hv.level
  count := hv.lit.calm.keys.mono fun e => (channels_key e).symm
  span := hv.lit.calm.keys.mono fun e => e.span.symm
  lc := coeff_lc.near hv
  sensor i _ := (coeff_sensor i).near hv
  sender i _ := (coeff_sender i).near hv

theorem shiny_box (bx : HubBox γ P h k B x) :
    (machine γ h).ShinyBox P (k-14) B (machine γ x) := by
  have lo : k-14+13 ≤ k := by have := low bx; omega
  exact {
    vertex a ha := shiny_near (bx.vertex a ha)
    lc := coeff_lc.box bx lo
    sensor i _ := (coeff_sensor i).box bx lo
    sender i _ := (coeff_sender i).box bx lo }

end Reactor
end

/-! ## Machine estimates -/

section
namespace Machine
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace ThermalProof

variable {I : Type} [Fintype I]
  {m : Machine I} {P r : ℝ} {k : ℕ} [RegAPI]

theorem established (h : m.Shiny P k) (hk : Hot k)
    (lo : threshold ≤ r) (hi : r+1 ≤ k) : m.Established P r := by
  have hp := zero_lt_one.trans_le h.one
  refine ⟨h.one, lo, h.layout, h.period, ?_, ?_, ?_⟩
  · exact Iso_mem_cake (h.lc.iso h.period.lc hp) (fun t _ => h.lc.per t) hk hi
  · intro i hi'
    have p := h.sensor i hi'
    exact Iso_mem_cake (p.iso (h.period.delay.sensor i hi') hp) (fun t _ => p.per t) hk hi
  · intro i hi'
    have p := h.sender i hi'
    exact Iso_mem_cake (p.iso (h.period.delay.sender i hi') hp) (fun t _ => p.per t) hk hi

theorem similar {v : Hy (Machine I)}
    (h : m.ShinyNear P k v) (hk : Hot k) (hi : r+1 ≤ k) : m.Similar r v where
  layout := h.moving.mono (·.layout)
  count := h.count
  span := h.span
  lc := h.lc.iso_cake
    (h.moving.mono fun e t _ => (e.lc.per t).sub (h.base.lc.per t)) hk hi
  sensor i hi' := by
    refine (h.sensor i hi').iso_cake ?_ hk hi
    filter_upwards [h.moving, h.count] with _ e ec t _
    exact ((e.sensor i (ec.symm ▸ hi')).per t).sub ((h.base.sensor i hi').per t)
  sender i hi' := by
    refine (h.sender i hi').iso_cake ?_ hk hi
    filter_upwards [h.moving, h.count] with _ e ec t _
    exact ((e.sender i (ec.symm ▸ hi')).per t).sub ((h.base.sender i hi').per t)

variable {B : Hy Box} {v : HC (Machine I)}

theorem spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : HC (Ground E)}
    (hf : f ≲g[(Iso k univ).box B] 1)
    (hp : Ev (B.At (f.Per univ))) {j : ℕ} (hj : j < k) (hi : r + j + 1 ≤ k)
    (T : Hy (Set ℝ)) :
    f ≲g[(WS r j T).box B] 1 := by
  cases k with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ] at hi
    exact (((hf.box_iso_tri hp).box_tri_ws (by linarith only [hi]) (by omega))).box_ws_mono
      (.of_forall fun _ => trivial)

theorem wave (h : m.ShinyBox P k B v)
    {j : ℕ} (hj : j < k) (hi : r + j + 1 ≤ k) (T : Hy (Set ℝ)) :
    v.lc ≲g[(WS r j T).box B] 1 :=
  spatial h.lc (ev_at.mpr fun s hs => (h.vertex s hs).moving.mono
    (fun e t _ => e.lc.per t)) hj hi T

theorem slot (h : m.ShinyBox P k B v)
    {j : ℕ} (hj : j < k) (hi : r + j + 1 ≤ k) (T : Hy (Set ℝ))
    (i : Hy ℕ) (hi' : Ev (i < m.delay.count)) :
    v.delay.sensor i ≲g[(WS 0 0 T).box B] 1 ∧ v.delay.sender i ≲g[(WS r j T).box B] 1 := by
  obtain ⟨a, ha⟩ := std_zero_iff.mp (Std.of_le (.const _) (hi'.mono (·.le)))
  have hai : a < m.delay.count := ev_const.mp (by
    filter_upwards [ha, hi'] with _ ha hi'
    exact ha ▸ hi')
  constructor
  · have hj' : 0 < k := by omega
    have hi0 : (0:ℝ) + ↑(0:ℕ) + 1 ≤ k := by simpa using (show (1:ℝ) ≤ k by exact_mod_cast hj')
    refine (spatial (h.sensor a hai) (ev_at.mpr fun s hs => ?_) hj' hi0 T).congr ?_
    · have e := h.vertex s hs
      filter_upwards [e.moving, e.count] with _ hv hc t _
      exact (hv.sensor a (hc.symm ▸ hai)).per t
    · filter_upwards [ha] with _ ha using by rw [ha]
  · refine (spatial (h.sender a hai) (ev_at.mpr fun s hs => ?_) hj hi T).congr ?_
    · have e := h.vertex s hs
      filter_upwards [e.moving, e.count] with _ hv hc t _
      exact (hv.sender a (hc.symm ▸ hai)).per t
    · filter_upwards [ha] with _ ha using by rw [ha]

theorem sync (h : m.ShinyBox P k B v) (hk : Hot k)
    (hi : r+1 ≤ k) (c : Shop) (T : Hy (Set ℝ)) :
    SyncActual .base B v c r T := by
  have k0 : 0 < k := lt_of_lt_of_le (by decide) hk
  have hi0 : r + ↑(0:ℕ) + 1 ≤ k := by simpa using hi
  exact {
    st := ⟨_, .of_forall rfl⟩
    damp := ⟨0, ev_at.mpr fun s hs => (h.vertex s hs).moving.mono (·.layout.damp)⟩
    knobs := .inl ((show Ev (B.At (v.k = 0)) from ev_at.mpr fun s hs =>
      (h.vertex s hs).moving.mono (·.layout.k)).mono fun e => ⟨_, e⟩)
    actual := ev_at.mpr fun s hs => (h.vertex s hs).moving.mono (·.layout.choice)
    lc := wave h k0 hi0 T
    delay := ⟨m.delay.count, m.delay.span, ev_at.mpr (fun s hs => by
      have e := h.vertex s hs
      filter_upwards [e.count, e.span] with _ hc hp
      exact ⟨hc, fun _ => hp⟩), .const _, .const _, slot h k0 hi0 T⟩
  }

theorem turns (h : m.ShinyBox P k B v) (hk : Hot k)
    {j : ℕ} (hj : j < k) (hi : r + j + 1 ≤ k) (c : Shop) (T : Hy (Set ℝ)) :
    Turns .base B v c r j T := by
  refine .inr ⟨sync h hk (by linarith only [hi, j.cast_nonneg (α := ℝ)]) c T,
    wave h hj hi T, fun i hi' => (slot h hj hi T i ?_).2⟩
  have he : Ev (B.axes ⊆ B.axes) := .of_forall fun z => z
  filter_upwards [ev_at.mp hi' B.axes he, (h.vertex B.axes he).count] with _ hi hc
  exact hc ▸ hi

variable [LabelAPI] [BoxAPI]

theorem box_boot (h : m.ShinyBox P k B v) (hk : Hot k)
    {c : Shop} {T : Hy (Set ℝ)}
    (hc : Ev (B.At (v.Fit c))) (ht : Ev (Span T)) (hw : Ev (B.At (v.Window T)))
    {n : ℕ} (hn : Ev (B.dim ≤ n)) :
    BoxBoot k B v c T := by
  have hcut : threshold+1 ≤ k := by
    have : (200010:ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (by norm_num [threshold]) this
  have hfleet : Fleet B v c T := by
    refine ⟨ev_at.mpr fun s hs => ?_, hw⟩
    filter_upwards [(h.vertex s hs).moving, ev_at.mp hc s hs] with _ hv hc
    obtain ⟨_, e⟩ := (established hv hk le_rfl hcut).regular hc
    exact e.ready.mono (subset_univ _)
  have tri {s : ℝ} {j : ℕ} (lo : j + 20 ≤ s) (hi : s ≤ k)
      {f u : HC (Ground (I → ℝ))} {A : Hy ℝ} (hu : Ev (B.At (v.Sol c 20 T f u)))
      (hw : u ≲g[(Wave s T).box B] A) (hf : f ≲g[(Tri (s-2) j T).box B] A) :
      u ≲g[(Tri s (j+2) T).box B] A := by
    refine BoxAPI.boot (fun i hij => turns h hk ?_ ?_ c T) hfleet lo ht hn hu hw hf
    · exact lt_of_le_of_lt hij (by exact_mod_cast (show (j:ℝ) < k by linarith only [lo, hi]))
    · linarith only [hi]
  refine ⟨tri, ?_⟩
  intro j hi f u A hu hw hp hf
  have z := tri (j := j) le_rfl (by exact_mod_cast hi) hu hw
    ((hf.box_iso_tri (k := j+19) hp).box_tri_of_le (by push_cast; linarith only) (by omega))
  exact (z.box_tri_of_le (by linarith only) (by omega)).box_tri_iso

omit [RegAPI] [LabelAPI] [BoxAPI] in
theorem box {z : Hy (Machine I)} (h : m.ShinyNear P k z)
    (B : Hy Box) : m.ShinyBox P k B z := by
  have iso {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Ground E} {g : Hy (Ground E)}
      (hf : Profile k f) (hp : Function.Periodic f P)
      (hg : g - f ≺₀g[Iso k univ] 1) : g ≲g[(Iso k univ).box B] 1 :=
    ((Iso_valid.evValid.add hg.bound
      (Iso_valid.bound_const (hf.iso hp (zero_lt_one.trans_le h.base.one)))).congr
        (.of_forall (sub_add_cancel ..))).const_box Iso_valid.evValid B
  exact ⟨fun _ _ => h,
    iso h.base.lc h.base.period.lc h.lc,
    fun i hi => iso (h.base.sensor i hi) (h.base.period.delay.sensor i hi) (h.sensor i hi),
    fun i hi => iso (h.base.sender i hi) (h.base.period.delay.sender i hi) (h.sender i hi)⟩

theorem near_boot {z : Hy (Machine I)} (h : m.ShinyNear P k z) (hk : Hot k)
    {c : Shop} {T : Hy (Set ℝ)} (hc : Ev (z.Fit c)) (ht : Ev (Span T)) (hw : Ev (z.Window T)) :
    NearbyBoot k z c T := by
  have hb := box_boot (box h (.unit ∅)) hk
    (ev_at.mpr fun _ _ => hc) ht (ev_at.mpr fun _ _ => hw) (.of_forall le_rfl)
  exact {
    tri lo hi f u _ hu hw hf :=
      (hb.tri lo hi (f := f) (u := u) (ev_at.mpr fun _ _ => hu)
        (hw.const_box (.of_forall Wave_valid) _) (hf.const_box Tri_evValid _)).of_const_box
    iso hi f u _ hu hw hp hf :=
      (hb.iso hi (f := f) (u := u) (ev_at.mpr fun _ _ => hu)
        (hw.const_box (.of_forall Wave_valid) _) (ev_at.mpr fun _ _ => hp)
        (hf.const_box Iso_evValid _)).of_const_box
  }

theorem iso (h : m.Shiny P k) (hk : Hot k)
    {c T} (hc : m.Fit c) (ht : Span T) (hw : m.Window T) {j : ℕ} (hi : j+20 ≤ k)
    {f u} (hu : m.Sol c (j+20 : ℝ) T f u)
    (hp : f.Per T) (hf : (Iso (j+20) T).mem f) : (Iso j T).mem u :=
  have b := near_boot h.near_self hk (.of_forall hc) (.of_forall ht) (.of_forall hw)
  ev_const.mp (b.iso hi (.of_forall (hu.of_le (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    (Wave_valid.bound_const hu.wave) (.of_forall hp) (Iso_valid.bound_const hf)).mem

public theorem make [Wiring.API] [ClipAPI] [Micro.MoserAPI] : ThermalAPI where
  established h hk _ lo hi := established h hk lo hi
  similar h hk _ hi := similar h hk hi
  sync h hk _ hi := sync h hk hi
  box_boot := box_boot
  near_boot := near_boot
  iso := iso
  shiny := Reactor.shiny
  shiny_near := Reactor.shiny_near
  shiny_box := Reactor.shiny_box

end ThermalProof
end Machine
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Machine.ThermalProof.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
