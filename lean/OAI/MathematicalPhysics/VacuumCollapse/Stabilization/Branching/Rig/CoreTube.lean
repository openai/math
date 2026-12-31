module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Eye
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# The working tubes

Open sets used for the pulse coordinates around each vertex.
See Mj, Mk and Xh. The coordinates are attached to a lift:
everything can be copied by dilation.

The domains, in flat coordinates, are nested as the parameter
`t` goes from 1 to 4. `Bench.Ω` is the largest of them. There is
a macroscopic neighborhood of a smaller tube still in the larger
one, even at the very long end.

`Prism` collects the main chart and frame properties used for pulse
construction. Time axis of all the frames is the pole field.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.RealArith
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Rig.Pulse SmoothBranching.Ultra SmoothBranching.Rig.Zoom
open Filter Set Matrix
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

/-- In this half, tube depth is set by a finite latitude stop. -/
abbrev Clipped (roof : ℝ) (h : Half) : Prop := roof < 1 ∧ h = .future

namespace Beam

def sector (w : Beam) (ε : ℝ) : Set (V 3) :=
  {n | min (rad (n - w.c1)) (rad (n - w.c2)) < w.aperture + ε}

def both : Beam := ⟨axis, -axis, 0.004⟩

lemma sector_open (w : Beam) (ε : ℝ) : IsOpen (w.sector ε) :=
  isOpen_lt ((continuous_rad.comp (continuous_id.sub continuous_const)).min
    (continuous_rad.comp (continuous_id.sub continuous_const))) continuous_const

lemma area_subset_sector (w : Beam) {ε : ℝ} (h : 0 < ε) : w.area ⊆ w.sector ε :=
  fun _ hx => lt_of_le_of_lt hx (lt_add_of_pos_right _ h)

lemma sector_mono (w : Beam) {ε ε' : ℝ} (h : ε ≤ ε') : w.sector ε ⊆ w.sector ε' :=
  fun _ hx => lt_of_lt_of_le hx (add_le_add_right h _)

lemma sector_of_near {w : Beam} {ε ε' : ℝ} {x y : V 3} (hx : x ∈ w.sector ε)
    (h : rad (y - x) ≤ ε' - ε) : y ∈ w.sector ε' := by
  have est {c : V 3} (g : rad (x - c) < w.aperture + ε) : rad (y - c) < w.aperture + ε' := by
    rw [show y - c = y - x + (x - c) by abel]
    rarith [g, h, rad_add_le (y-x) (x-c)]
  exact min_lt_iff.mpr ((min_lt_iff.mp hx).imp est est)

def wing (w : Beam) (weak : Bool) (ε : ℝ) : Half → Set (V 3) :=
  if weak then fun _ => w.sector ε
  else fun
    | .past => univ
    | .future => both.sector ε

def tube (w : Beam) (weak : Bool) (roof δ T t : ℝ) : Tube where
  core := t * δ
  width := t * δ / 32
  depth h := if Clipped roof h then 1 + (t - 4) * δ else t * T
  sector := w.wing weak (t * δ)

lemma wing_open (w : Beam) (weak : Bool) (ε : ℝ) (h : Half) :
    IsOpen (w.wing weak ε h) := by
  cases weak <;> cases h <;> first | exact sector_open .. | exact isOpen_univ

lemma wing_of_near {w : Beam} {weak : Bool} {h : Half} {ε ε' : ℝ} {x y : V 3}
    (hx : x ∈ w.wing weak ε h) (g : rad (y - x) ≤ ε' - ε) :
    y ∈ w.wing weak ε' h := by
  cases weak <;> cases h
  · trivial
  all_goals exact sector_of_near hx g

variable {weak : Bool} {w : Beam} {roof δ T t u : ℝ}

lemma tube_good (hd : 0 < δ) (hd' : δ < 0.00001) (hT : 0 < T) (ht : 0 < t) :
    (w.tube weak roof δ T t).Good where
  core := mul_pos ht hd
  width := div_pos (mul_pos ht hd) (by norm_num)
  depth h := by
    dsimp only [tube]
    split_ifs
    · have g := hd'.trans (by norm_num : (0.00001:ℝ) < 1/4)
      rarith [g, ht * hd]
    · exact mul_pos ht hT
  sector h := wing_open ..

lemma rho_sub (y x : V 4) : |ρ y - ρ x| ≤ rad (y - x) :=
  (abs_rad_sub_rad_le (sp y) (sp x)).trans (by rw [← sp_sub]; exact ρ_le_rad _)

lemma s_sub (h : Half) (y x : V 4) : |s h y - s h x| ≤ 2 * rad (y - x) := by
  rw [s, s, sub_sub_sub_comm, ← mul_sub]
  apply (abs_sub ..).trans
  rw [abs_mul, sign_abs]
  have g : |y 0 - x 0| ≤ rad (y - x) := time_le_rad (y - x)
  rarith [g, rho_sub y x]

lemma bearing_sub (h : Half) (y x : V 4) (hx : 0 < ρ x) :
    ρ y * rad (bearing h y - bearing h x) ≤ 2 * rad (y - x) := by
  have e : ρ y • (dir (sp y) - dir (sp x)) =
      sp (y-x) - (ρ y - ρ x) • dir (sp x) := by
    rw [smul_sub, sub_smul, ρ, ρ, rad_smul_dir, rad_smul_dir, sp_sub]
    abel
  rw [bearing, bearing, ← smul_sub, rad_smul, sign_abs, one_mul]
  nth_rw 1 [← abs_of_nonneg (ρ_nonneg y)]
  rw [← rad_smul, e]
  apply (rad_sub_le ..).trans
  rw [rad_smul, rad_dir (ρ_pos.mp hx), mul_one]
  have g : rad (sp (y-x)) ≤ rad (y-x) := ρ_le_rad _
  rarith [g, rho_sub y x]

lemma tube_margin (hd : 0 < δ) (hd' : δ ≤ 1) (hT : δ ≤ T)
    (htu : t ≤ u) (hu : 1 ≤ u) {x y : V 4}
    (hx : x ∈ (w.tube weak roof δ T t).region)
    (h : rad (y - x) ≤ (u-t) * δ^2 / 100) :
    y ∈ (w.tube weak roof δ T u).region := by
  have g : 0 ≤ u*δ - t*δ := by rarith [htu * hd]
  have hdif : rad (y-x) ≤ (u*δ - t*δ) / 100 := by rarith [h, g * hd']
  have hy : ρ y ≤ ρ x + (u*δ-t*δ) := by
    rarith [hdif, g, (abs_le.mp (rho_sub y x)).2]
  rcases hx with ⟨ht, hr⟩ | ⟨k, hx⟩
  · change _ < 2 * (t*δ) at ht
    change _ < t*δ at hr
    have e : |y 0 - x 0| ≤ rad (y - x) := time_le_rad (y-x)
    have f : |y 0| ≤ |y 0 - x 0| + |x 0| := by simpa using abs_add_le (y 0 - x 0) (x 0)
    left
    change _ < 2 * (u*δ) ∧ _ < u*δ
    constructor
    · rarith [ht, e, f, hdif, g]
    · rarith [hy, hr]
  have hw : |s k y| < u*δ/32 := by
    have hx' : |s k x| < t*δ/32 := hx.2.1
    rarith [abs_sub_abs_le_abs_sub (s k y) (s k x), hx', hdif, g, s_sub k y x]
  have ud : δ ≤ u*δ := by rarith [hu * hd]
  rcases lt_or_ge (ρ y) (u*δ) with hr | hr
  · left
    have : |y 0| < 2 * (u*δ) := by rarith [hw, hr, hd, ud, time_le_s k y]
    exact ⟨this, hr⟩
  refine Or.inr ⟨k, ?_, hw, ?_, wing_of_near hx.2.2.2 ?_⟩
  · rarith [hr, hw, hd, ud]
  · apply lt_of_le_of_lt hy
    have hx := hx.2.2.1
    dsimp only [tube] at hx ⊢
    split_ifs at hx ⊢
    · rarith [hx]
    · rarith [hx, htu * hT]
  · have hl := ud.trans hr
    apply le_of_mul_le_mul_left _ (hd.trans_le hl)
    rarith [hl * g, bearing_sub k y x (Tube.side_pos hx), h, rad_nonneg (y-x)]

end Beam

namespace Bench
open scoped SmoothBranching.Ultra.Grow

variable [Zoom] [Depth] [Bench]

/-- Safety for latitudes. All coordinate domains are farther back
than this. -/
def roof : Hy ℝ := cap + (cap0 - cap) * (5/12)

/-- Flat-coordinate domain. Use at widths 1 to 4. -/
def tube : Hy (Kit → Lift → ℝ → Tube) :=
  fun d i => (d.beam i.1).tube weak roof δ T

def Ω : Hy (Kit → Lift → Set (V 4)) := fun d i => (tube d i 4).region

def back : Hy (Kit → Lift → V 4 → V 4) :=
  fun d i => Function.invFunOn (chart d i).ψ (Ω d i)

omit [Zoom] [Depth] in
lemma δ_tick [Brief] :
    Ev (0 < δ ∧ δ < 0.00001) ∧ δ ≐[mac] 1 := by
  ugrow [δ_pos, δ_lt, δ_std.level_bound, (δ_std.map (·⁻¹)).level_bound]

variable [Early] [Slow] [Brief]

private lemma hdT : Ev (δ ≤ 1 ∧ δ ≤ T) := by ugrow [δ_tick, T_tick]

lemma tube_good : Ev (∀ d i t, 0 < t → (tube d i t).Good) :=
  ((δ_pos.and δ_lt).and T_tick.1).mono fun h _ _ _ ht =>
    Beam.tube_good h.1.1 h.1.2 h.2 ht

lemma Ω_open : Ev (∀ d i, IsOpen (Ω d i)) :=
  tube_good.mono fun h _ _ => (h _ _ 4 (by norm_num)).isOpen

lemma Ω_zero : Ev (∀ d i, (0 : V 4) ∈ Ω d i) :=
  tube_good.mono fun h _ _ => (h _ _ 4 (by norm_num)).zero

lemma tube_margin :
    Ev (∀ d i t u, t ≤ u → 1 ≤ u → ∀ x ∈ (tube d i t).region,
      ∀ y, rad (y-x) ≤ (u-t)*δ^2/100 → y ∈ (tube d i u).region) := by
  filter_upwards [δ_pos, hdT] with _ hd g _ _ _ _ htu hu _ hx _ h
  exact Beam.tube_margin hd g.1 g.2 htu hu hx h

lemma tube_nest :
    Ev (∀ d i t u, t ≤ u → 1 ≤ u → (tube d i t).region ⊆ (tube d i u).region) := by
  filter_upwards [tube_margin] with _ h _ _ _ _ htu hu _ hx
  exact h _ _ _ _ htu hu _ hx _ (by
    rw [sub_self, rad_zero]
    have := sub_nonneg.mpr htu
    positivity)

lemma in_Ω : Ev (∀ d i t, t ≤ 4 → (tube d i t).region ⊆ Ω d i) :=
  tube_nest.mono fun h _ _ _ ht => h _ _ _ _ ht (by norm_num)

variable {d : Hy Kit} {i : Hy Lift} {t u : Hy ℝ} {z z' : Hy (V 4)}

lemma flat_margin (ht : Ev (t < u)) (hu : Ev (1 ≤ u))
    (hz : Ev (z ∈ (tube d i t).region)) (h : ‖z' - z‖ ≺[mac] u - t) :
    Ev (z' ∈ (tube d i u).region) := by
  have g : Ev (rad (z' - z) ≤ √(4:ℝ) * ‖z' - z‖) :=
    .of_forall (by exact_mod_cast rad_le _)
  have e : Ev (rad (z' - z) ≤ (u - t)*δ^2/100) := by
    ugrow [g, h, δ_tick, ht]
  filter_upwards [tube_margin, ht, hu, hz, e] with _ m ht hu hz e using
    m _ _ _ _ ht.le hu _ hz _ e

omit [Early] [Slow] [Brief] in
lemma Ω_ball : Ev (∀ d i z, rad z < 4*δ → z ∈ Ω d i) :=
  .of_forall (by
    intro _ d i z hz
    exact Or.inl (Tube.center_of_rad hz))

lemma Ω_far :
    Ev (∀ d i z, z ∈ Ω d i → 12*δ ≤ rad z → ∃ h,
      z ∈ (tube d i 4).side h ∧ OnCone h r z) := by
  have hr : Ev (|r| < δ/100) := by tempoR [δ_tick]
  filter_upwards [δ_pos, hr] with _ hd hr d i z hz g
  rcases hz with hz | ⟨h,hz⟩
  · have : rad z < 3*(4*δ) := Tube.rad_center hz
    exfalso; rarith [this, g]
  refine ⟨_, hz, ?_⟩
  have hx : |s h z| < 4*δ/32 := hz.2.1
  unfold OnCone
  rarith [g, hd, hx, hr, soft_le r (s h z), rad_le' z, time_le_s h z]

lemma Ω_bound :
    Ev (∀ d i z, z ∈ Ω d i → R r z ≤ 13*T) := by
  have g : Ev (1 ≤ T ∧ |r| ≤ T) := by tempoR [T_tick]
  filter_upwards [g, hdT] with _ g hd d i z hz
  suffices rad z ≤ 12*T by rarith [R_le r z, this, g]
  rcases hz with hz | ⟨h,hz⟩
  · have : rad z < 3*(4*δ) := Tube.rad_center hz
    rarith [this, hd]
  · have u := Tube.rad_side hz
    dsimp only [tube, Beam.tube] at u
    split_ifs at u <;> rarith [u, g]

lemma Ω_R (hz : Ev (z ∈ Ω d i)) : R r z ≲[subp] 1 := by
  have g : Ev (R r z ≤ 13*T) := Ω_bound.mp (hz.mono fun hz h => h _ _ _ hz)
  ugrow [positive_R r_pos z, g, T_tick]

omit [Early] [Slow] in
lemma Ω_label :
    Ev (∀ d i z, z ∈ Ω d i → ∀ h, OnCone h r z → |s h z| < δ) := by
  filter_upwards [δ_pos] with _ hd d i z hz h hc
  rcases hz with hz | ⟨k,hz⟩
  · have : ρ z < 4*δ := hz.2
    rarith [this, hc.narrow, hd]
  · obtain rfl := time_unique hc.time (Tube.side_time hz).le
    have : |s h z| < 4*δ/32 := hz.2.1
    rarith [this, hd]

end Bench

open Bench
open SmoothBranching.Cyl

namespace Bench

variable [Bench]

def protectMargin : Hy ℝ := cap + (cap0 - cap) / 3

/-- Error scale: R strong, R² weak. -/
def recoil : ℝ → ℝ := fun x => if weak then x^2 else x

def bearings : Set (V 3) := {n | rad n ∈ Ioo (1/2) 2}

def nook : Hy (Set (V 4)) := {z | rad z < 48*δ}

def center [Zoom] [Depth] : Hy (Kit → Lift → Set (V 4)) :=
  fun d i => {z ∈ Ω d i | rad z < 20*δ}

/-- Coordinates relative to plane charts. -/
def into : Hy (Kit → Lift → V 3 → V 4 → V 4) :=
  fun d i n => Function.invFunOn ((chart d i).plane n) nook ∘ (chart d i).ψ

end Bench

namespace Prism

/-- The frame comparison for a chart and a fixed length scale. -/
def compare (L : ℝ) (M : Mat 4 4) (J : Mat 4 4) : Mat 4 4 :=
  L⁻¹ • (M⁻¹ * J)

/-- Ray direction and wave covector are preserved up to positive multiples. -/
structure Aligned (S : Mat 4 4) (w : V 3) : Prop where
  ray : ∃ a : ℝ, 0 < a ∧ S *ᵥ tx 1 w = a • tx 1 w
  cov : ∃ a : ℝ, 0 < a ∧ Sᵀ *ᵥ tx 1 (-w) = a • tx 1 (-w)

variable [Zoom] [Depth] [Bench]

/-- Frame comparison for ψ. -/
def tensor : Hy (Kit → Lift → V 4 → Mat 4 4) :=
  fun d i z => compare (d.vertex i).L ((chart d i).M z) (jacmat (chart d i).ψ z)

def planeTensor : Hy (Kit → Lift → V 3 → V 4 → Mat 4 4) :=
  fun d i n z => compare (d.vertex i).L ((chart d i).planeM n z) (jacmat ((chart d i).plane n) z)

/-- Requirements common to ψ and planes at a point. -/
structure Frame (d : Hy Kit) (x : Hy (V 4)) (M J : Hy (Mat 4 4)) (scale : Hy ℝ) : Prop where
  loc : Ev (x ∈ X)
  lat_le : Ev (lat x ≤ roof)
  agree : Ev (d.f x = d.g x)
  axis : Ev (M *ᵥ e₀ = pole d x)
  pull : Ev (pull (met d.g x) M = eta 4)
  jdet : Ev (J.det ≠ 0)
  mdet : Ev (M.det ≠ 0)
  jinv : ‖J⁻¹‖ ≲[subp] scale⁻¹
  minv : ‖M⁻¹‖ ≲[mac] 1
  scale_rad : rad x ≐[mac] scale

/- Requirements near the vertex. -/

structure Close (d : Hy Kit) (i : Hy Lift) (z : Hy (V 4)) : Prop where
  compare : Pulse.Reg mac r (recoil (R r z)) (fun y => tensor d i y - 1) z
  quadratic : Pulse.Reg mac r ((d.vertex i).L * R r z ^ 2)
    (fun y => (chart d i).ψ y - (d.vertex i).z y) z

/-- Pointwise estimates everywhere on Ω. -/
structure At (d : Hy Kit) (i : Hy Lift) (z : Hy (V 4)) : Prop
    extends Frame d ((chart d i).ψ z) ((chart d i).M z)
      (jacmat (chart d i).ψ z) ((d.vertex i).L * tail r z) where
  displacement :
    ‖(chart d i).ψ z - (d.vertex i).x‖ ≐[mac]
      (d.vertex i).L * tail r z * min 1 (rad z)
  ψ : Pulse.Reg subp r ((d.vertex i).L * tail r z * R r z)
    (fun y => (chart d i).ψ y - (d.vertex i).x) z
  jac : Pulse.Reg subp r ((d.vertex i).L * tail r z) (jacmat (chart d i).ψ) z
  M : Pulse.Reg subp r 1 (chart d i).M z
  align : Ev (∀ h, OnCone h r z → Aligned (tensor d i z) (bearing h z))
  high : Ev (cap ≤ lat ((chart d i).ψ z) → 100 * δ ≤ rad z)
  deep : Ev (roof < 1 → 0 ≤ z 0 → 1 - 4 * δ ≤ ρ z → protectMargin < lat ((chart d i).ψ z))
  clear : weak = true → Ev (∀ j, d.has j → j ≠ i →
    ¬Around δ (d.vertex j).x ((chart d i).ψ z))

structure PlaneAt (d : Hy Kit) (i : Hy Lift) (n : Hy (V 3)) (z : Hy (V 4)) : Prop
    extends Frame d ((chart d i).plane n z) ((chart d i).planeM n z)
      (jacmat ((chart d i).plane n) z) (d.vertex i).L where
  plane : AllJetAt mac (d.vertex i).L
    (fun p : V 3 × V 4 => (chart d i).plane p.1 p.2) (n,z)
  planeM : AllJetAt mac 1 (fun p : V 3 × V 4 => (chart d i).planeM p.1 p.2) (n,z)
  align : Ev (Aligned (planeTensor d i n z) (dir n))
  compare : AllJetAt mac (recoil (R r z))
    (fun p : V 3 × V 4 => planeTensor d i p.1 (z + R r z • p.2) - 1) (n,0)

structure Through (d : Hy Kit) (i : Hy Lift) (n : Hy (V 3)) (z : Hy (V 4)) : Prop where
  mem : Ev (into d i n z ∈ nook)
  maps : Ev ((chart d i).plane n (into d i n z) = (chart d i).ψ z)
  near : Ev (rad (into d i n z - z) ≤ rad z / 100)
  err : AllJetAt mac (R r z ^ 3) (fun p : V 3 × V 4 =>
    into d i p.1 (z + R r z • p.2) - (z + R r z • p.2)) (n,0)
  station : Ev (∀ h, OnCone h r z → dir n = bearing h z →
    into d i n z = z ∧
      (jacmat (into d i n) z)ᵀ *ᵥ tx 1 (-dir n) = tx 1 (-dir n))

end Prism

variable [Zoom] [Depth] [Bench]

/-- Forward chart properties. -/
structure Prism (d : Hy Kit) (i : Hy Lift) : Prop where
  zero : Ev ((chart d i).ψ 0 = (d.vertex i).x)
  jac_zero : Ev (jacmat (chart d i).ψ 0 = (d.vertex i).L • (d.vertex i).E)
  M_zero : Ev ((chart d i).M 0 = (d.vertex i).E)
  inj : Ev (InjOn (chart d i).ψ (Ω d i))
  here {z : Hy (V 4)} : Ev (z ∈ Ω d i) → Prism.At d i z
  close {z : Hy (V 4)} : Ev (z ∈ center d i) → Prism.Close d i z
  plane_zero : Ev (∀ n ∈ bearings,
    (chart d i).plane n 0 = (d.vertex i).x ∧
    jacmat ((chart d i).plane n) 0 = (d.vertex i).L • (d.vertex i).E ∧
    (chart d i).planeM n 0 = (d.vertex i).E)
  plane_inj : Ev (∀ n ∈ bearings, InjOn ((chart d i).plane n) nook)
  same_plane : Ev (∀ n n', dir n = dir n' →
    (chart d i).plane n = (chart d i).plane n' ∧
      (chart d i).planeM n = (chart d i).planeM n')
  plane {n : Hy (V 3)} {z : Hy (V 4)} :
    Ev (n ∈ bearings) → Ev (z ∈ nook) → Prism.PlaneAt d i n z
  through {n : Hy (V 3)} {z : Hy (V 4)} :
    Ev (n ∈ bearings) → Ev (z ∈ center d i) → Prism.Through d i n z
  echo : Ev (∀ k : ℤ,
    let j : Lift := (i.1, i.2 + k)
    (chart d j).ψ = dy (k * period) ∘ (chart d i).ψ ∧
    (chart d j).M = (chart d i).M ∧
    (∀ n, (chart d j).plane n = dy (k * period) ∘ (chart d i).plane n) ∧
    (chart d j).planeM = (chart d i).planeM)

/-- Chart continuity on a family. -/
structure Prism.Thread (a : Hy Lot) : Prop where
  ψ (n : ℕ) : Ev (∀ t ∈ a.K, ∀ i, (a.d t).has i →
    TendsCOn n (𝓝[a.K] t) (fun u => (chart (a.d u) i).ψ) (chart (a.d t) i).ψ (Ω (a.d t) i))
  M (n : ℕ) : Ev (∀ t ∈ a.K, ∀ i, (a.d t).has i →
    TendsCOn n (𝓝[a.K] t) (fun u => (chart (a.d u) i).M) (chart (a.d t) i).M (Ω (a.d t) i))
  back (n : ℕ) : Ev (∀ t ∈ a.K, ∀ i, (a.d t).has i →
    TendsCOn n (𝓝[a.K] t) (fun u => back (a.d u) i) (back (a.d t) i)
      ((chart (a.d t) i).ψ '' Ω (a.d t) i))
  plane (n : ℕ) : Ev (∀ t ∈ a.K, ∀ i, (a.d t).has i →
    TendsCOn n (𝓝[a.K] t)
      (fun u p => (chart (a.d u) i).plane p.1 p.2)
      (fun p => (chart (a.d t) i).plane p.1 p.2)
      (bearings ×ˢ nook))
  planeM (n : ℕ) : Ev (∀ t ∈ a.K, ∀ i, (a.d t).has i →
    TendsCOn n (𝓝[a.K] t)
      (fun u p => (chart (a.d u) i).planeM p.1 p.2)
      (fun p => (chart (a.d t) i).planeM p.1 p.2)
      (bearings ×ˢ nook))
  into (n : ℕ) : Ev (∀ t ∈ a.K, ∀ i, (a.d t).has i →
    TendsCOn n (𝓝[a.K] t)
      (fun u p => into (a.d u) i p.1 p.2)
      (fun p => into (a.d t) i p.1 p.2)
      (bearings ×ˢ center (a.d t) i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
