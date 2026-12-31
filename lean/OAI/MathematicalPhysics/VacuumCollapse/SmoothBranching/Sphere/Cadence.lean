module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Back
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SwimSheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Defs

/-!
# Cycled I sheets and pole conditions

As in Xe2 and [V] C8. A loop of stationary seeds has a matching
continuous loop of sheets with the angular markings set in the
steering. Under the tempo conditions it stays gentle throughout.
We apply the sheet continuation, exclusion and pole cycle theorems
in turn; we keep the tracking conclusion with each phase for later
geometric transfer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cadence

set_option autoImplicit false
@[expose] public section
noncomputable section

open Geometry Ultra Cyl Bichar SmoothBranching.Frame Ultra.Frame Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

def area : Set (V 4) := {z | rad (sp z) < 0.14}

/-- Location band (as in `Cal.IBand` when importing site hypotheses). -/
abbrev IBand (h : Sheet) : Prop := ∀ t x, h.r t x ∈ Ioo 0.0995 0.104

lemma sub : shell 0 Sector.R ⊆ area :=
  fun _ hz => hz.2.trans_lt (by unfold Sector.R; norm_num)

/-- I sheet geometry, without rate or period controls. -/
structure Held (g : Met) (h : Sheet) : Prop where
  valid : h.Valid g
  facing : ∀ s x, 0 < h.facing s x
  band : IBand h
  only : h.Only g (shell 0 Sector.R)

private theorem mem_band {x : ℝ} (hx : x ∈ Ioo 0.0995 0.104) : x ∈ Ioo 0 Sector.R :=
  ⟨lt_trans (by norm_num) hx.1, hx.2.trans (by unfold Sector.R; norm_num)⟩

section
variable {g : Fabric} {h : Sheet}

private theorem mk_setting (hb : Base g) (hc : ContDiffOn ℝ 3 g X) (hv : h.Valid (gi g))
    (hf : ∀ s x, 0 < h.facing s x) (hr : IBand h)
    {P : ℝ} (hp : h.Periodic (gi g) P) : h.Setting (gi g) P 0 Sector.R :=
  ⟨hv, hp, hf, fun s x => mem_band (hr s x),
    hb.setup_i (hc.of_le (by decide)) (by unfold Sector.R; constructor <;> norm_num),
    fun _ _ => (contDiff_back (by decide) hc .i).contDiffAt⟩

theorem Held.arena (hh : Held (gi g) h) (hb : Base g) (hc : ContDiffOn ℝ 3 g X)
    {P ξ : ℝ} (hp : h.Periodic (gi g) P) (hg : h.Gentle (gi g) (-1) ξ) :
    h.Arena (gi g) P Sector.R ξ :=
  ⟨mk_setting hb hc hh.valid hh.facing hh.band hp, hg, hh.only⟩

theorem Held.inRegion {G : Met} (hh : Held G h) : h.InRegion area := by
  intro s x _
  change rad (sp (h.pt s x)) < _
  rw [Sheet.sp_pt, hh.valid.rad_phase]
  exact (hh.band s x).2.trans (by norm_num)

end

/-- Both ordinary and corrected tracking in a chamber window. -/
structure Seen (g : Hy Fabric) (c : Hy Corr) (h : Hy Sheet) (τ : Hy ℝ)
    (g₀ : Fabric) (h₀ : Sheet) : Prop where
  window : Sheet.Window (gi g) c τ (gi g₀) h₀ area
  tracks : Sheet.Tracks 1 (h.corrected c) τ h₀
  ordinary : Sheet.Tracks 0 h τ h₀

section
variable {g : Hy Fabric} {c : Hy Corr} {h : Hy Sheet} {τ : Hy ℝ} {g₀ : Fabric} {h₀ : Sheet}

theorem Seen.shellWindow (hw : Seen g c h τ g₀ h₀) :
    Sheet.ShellWindow 0 Sector.R h (gi g) c τ h₀ (gi g₀) :=
  ⟨⟨_, sub, hw.window⟩, hw.tracks⟩

theorem Seen.arenaWindow (hw : Seen g c h τ g₀ h₀)
    {P ξ : ℝ} (ha : h₀.Arena (gi g₀) P Sector.R ξ) :
    Sheet.ArenaWindow Sector.R h (gi g) c τ h₀ (gi g₀) :=
  ⟨hw.shellWindow, P, ξ, ha⟩

private theorem track_band (hv : Ev (h.Valid (gi g)))
    (hf : ∀ τ : Hy ℝ, ∃ G : Met, ∃ h₀, Held G h₀ ∧ Sheet.Tracks 0 h τ h₀) :
    Ev ((∀ s x, 0 < h.facing s x) ∧ IBand h) := by
  suffices hgood : Ev (∀ s x, 0 < h.facing s x ∧ h.r s x ∈ Ioo 0.0995 0.104) from
    hgood.mono (fun h => ⟨fun s x => (h s x).1, fun s x => (h s x).2⟩)
  refine ev_forall.mpr fun s => ev_forall.mpr fun x => ?_
  obtain ⟨_, sheet, held, track⟩ := hf s
  have hu : Ev (angle x ∈ {x : V 3 | rad x = 1}) := Ev.of_forall (rad_angle _)
  obtain ⟨y, hy, near⟩ := (isCompact_rad_eq 1).ultrafilter_le_nhds'
      (ultra.map (fun _ : UIdx => angle x)) hu
  have ny : Tendsto (fun _ : UIdx => angle x) uf (𝓝 y) := near
  have state : Tendsto (fun _ : UIdx => h.state (s, x)) uf (𝓝 (sheet.state (0, y))) := by
    refine ((track (0, y) hy).tendsto.comp
      (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds ny))).congr' ?_
    filter_upwards [hv] with i hi
    change h.state (0+s, angle x) = _
    rw [zero_add, hi.canonical]

  rw [nhds_prod_eq] at state
  have face : Tendsto (fun _ : UIdx => h.facing s x) uf (𝓝 (sheet.facing 0 y)) := by
    rw [Sheet.facing, angle_eq hy]
    have hc : Continuous (fun p : V 3 × V 3 => p.1 ⬝ᵥ p.2) := by
      unfold dotProduct
      fun_prop
    exact (hc.tendsto _).comp (state.snd.prodMk_nhds ny)
  exact (face.eventually (eventually_gt_nhds (held.facing 0 y))).and
    (state.fst.eventually (Ioo_mem_nhds (held.band 0 y).1 (held.band 0 y).2))

/-- Transfer of the exclusion and band conditions, given continuing sheets. -/
theorem transfer_held [Sheet.GentleTransferAPI] {P : Hy ℝ}
    (hb : Ev (Base g)) (hc : Ev (ContDiffOn ℝ 3 g X)) (hv : Ev (h.Valid (gi g)))
    (hp : Ev (h.Periodic (gi g) P))
    (hf : ∀ τ : Hy ℝ, ∃ g₀ h₀ P₀, Seen g c h τ g₀ h₀ ∧ Held (gi g₀) h₀ ∧
      h₀.Setting (gi g₀) P₀ 0 Sector.R ∧ h₀.Strict (gi g₀) (-1) 1) :
    Ev (Held (gi g) h) := by
  have band := track_band hv (fun τ => by
    obtain ⟨_, _, _, hw, hh, -⟩ := hf τ
    exact ⟨_, _, hh, hw.ordinary⟩)
  have setting : Ev (∃ P, h.Setting (gi g) P 0 Sector.R) := by
    filter_upwards [hb, hc, hv, hp, band] with i hb hc hv hp hh
    exact ⟨_, mk_setting hb hc hv hh.1 hh.2 hp⟩

  have only := Sheet.transfer_only c (.inl rfl) setting (fun τ => by
    obtain ⟨_, _, _, hw, hh, st, sr⟩ := hf τ
    exact ⟨_, _, _, hw.shellWindow, st, sr, hh.only⟩)
  filter_upwards [hv, band, only] with i hv hh ho
  exact ⟨hv, hh.1, hh.2, ho⟩

end

/-! ## Cycles -/

/-- I data for a stationary loop in the crossing regime. -/
structure Stave (j a S : ℕ) (g : ℝ → Fabric) (h : ℝ → Sheet)
    (B : Tempo.Band) : Prop where
  order : 2 ≤ j
  years : 100 ≤ S
  small : common a ≤ 0.0001
  age : ((j + 3 : ℕ) : ℝ) * common a ≤ 0.01
  cycle : Tempo.Cycle a S B
  base (u) : Base (g u)
  cd (u) : ContDiffOn ℝ 3 (g u) X
  held (u) : Held (gi (g u)) (h u)
  star (u) : (h u).Star (gi (g u)) (B.κ u) (B.b u) (B.k u) (B.μ u)
  cont (u) : TendsCOn 1 (𝓝 u) (fun v => (h v).state) (h u).state {y | rad y.2 = 1}
  per : Function.Periodic h 1

/-- I data for an actual station in the crossing regime. -/
structure Voice (j a S p : ℕ) (g : Fabric) (h : Sheet)
    (src sink : ℝ → V 3) (κ : ℝ) (b : V 2) (k : ℝ) : Prop where
  pole : h.Pole (gi g) (Cyl.shift p) a src sink κ b k
  planned : |κ⁻¹ + 1/2 - (S - 0.2)| < (S : ℝ)⁻¹
  band : IBand h
  arena : h.Arena (gi g) (Cyl.shift p) Sector.R κ
  reg : h.Reg j

/-- These tracking properties will be used for transferring further geometry.
`c` here is the chamber correction. -/
def Tracks (p : Hy ℕ) (g : Hy Fabric) (c : Hy Corr) (h : Hy Sheet)
    (seed : ℝ → Fabric) (h₀ : ℝ → Sheet) : Prop :=
  ∀ (τ : Hy ℝ) (u : ℝ), Tick (Cyl.shift p) τ u →
    Seen g c h τ (seed u) (h₀ u)

namespace Stave

variable [Sheet.PoleAPI]
variable {j a S : ℕ} {seed : ℝ → Fabric} {h₀ : ℝ → Sheet} {B : Tempo.Band}
  (staff : Stave j a S seed h₀ B)
include staff

private theorem rates (u : ℝ) :
    (h₀ u).Gentle (gi (seed u)) (-1) (B.κ u) ∧ (h₀ u).Strict (gi (seed u)) (-1) (j+3) := by
  have t := staff.cycle
  obtain ⟨hg, hs⟩ := (staff.star u).laws.rates (common_pos _) staff.small
    (t.κ_pos u) (t.k_mem u) (fun i => ⟨t.b_pos u i, t.b_small u i⟩) (t.μ_mem u)
  exact ⟨hg, hs _ staff.age⟩

theorem arena (u : ℝ) :
    (h₀ u).Arena (gi (seed u)) 1 Sector.R (B.κ u) :=
  (staff.held u).arena (staff.base u) (staff.cd u)
    ((staff.star u).css.periodic one_pos) (staff.rates u).1

variable [Sheet.TransferAPI] [Sheet.GentleTransferAPI] [ChangeAPI]
variable {n : ℕ} {p q : Hy ℕ} {g gb : Hy Fabric} {d : Hy Corr}

/-- Construct the I sheet and poles on a vacuum representative and
transfer its planned rate and arena geometry. -/
theorem transfer (ride : Ride n p g gb d seed q) (hn : j + 3 ≤ n) :
    ∃ (h : Hy Sheet) (src sink : Hy (ℝ → V 3)) (κ : Hy ℝ) (b : Hy (V 2)) (k : Hy ℝ),
      Ev (Voice j a S p g h src sink κ b k) ∧ Tracks q g (backCorr .i gb g d) h seed h₀ := by
  let c : Hy Corr := backCorr .i gb g d
  have swim : Swim n (Cyl.shift p) (gi g) c (fun u => gi (seed u)) area (Cyl.shift q) :=
    ride.swim_i (by omega)
  obtain ⟨_, guideRep, models⟩ := swim.models hn
    (fun u => (staff.held u).valid)
    (fun u => ⟨_, (staff.arena u).setting.periodic⟩)
    (fun u => (staff.star u).css.static)
    staff.cont (fun u => (staff.held u).inRegion) staff.per

  -- Snapshot strictness along the cycle implies continuing sheet.
  obtain ⟨h, cont, -⟩ := Sheet.TransferAPI.strict (σ := -1) False staff.order
    (by norm_num) guideRep (fun τ => by
      obtain ⟨u, hu⟩ := exists_tick _ τ
      exact ⟨_, _, _, models τ u hu, (staff.rates u).2⟩)
  have tracks : Tracks q g c h seed h₀ := by
    intro τ u hu
    have m := models τ u hu
    have can := m.valid.canonical
    exact ⟨m.toWindow, cont.tracks can m.locates, cont.ordinary can m.locates⟩

  -- Exclusion and band.
  have hcd : Ev (ContDiffOn ℝ 3 g X) := by
    have h3 : 3 ≤ n := by omega
    have h3' : (3 : ℕ∞ω) ≤ n := by exact_mod_cast h3
    filter_upwards [ride.cd] with i hh
    exact hh.1.of_le h3'
  have held := transfer_held (c := c) ride.base hcd cont.valid cont.periodic (fun τ => by
    obtain ⟨u, hu⟩ := exists_tick _ τ
    exact ⟨_, _, _, tracks τ u hu, staff.held u, (staff.arena u).setting,
      fun i hi => (staff.rates u).2 i (by omega)⟩)

  -- Cycled angular markers.
  have t := staff.cycle
  obtain ⟨src, sink, κ, b, k, pole, -, -, nk, -⟩ := Sheet.PoleAPI.cycle c
    t.κ_continuous t.b_continuous t.k_continuous t.μ_continuous
    t.κ_periodic t.b_periodic t.k_periodic t.μ_periodic
    (fun u => t.b_pos u _) t.b_split (fun u => (t.μ_mem u).1)
    (κa := Tempo.avg _) (ba := fun i => Tempo.avg fun u => B.b u i)
    (ka := Tempo.avg _) (μa := Tempo.avg _)
    rfl (fun _ => rfl) rfl rfl t.sharp.pole t.sharp.scale
    ride.toLooping cont.valid cont.periodic (fun τ u hu => by
      have seen := tracks τ u hu
      exact ⟨_, _, _, staff.star u, seen.window, seen.tracks, seen.ordinary⟩)
  refine ⟨h, src, sink, κ, b, k, ?_, tracks⟩

  -- Stay within the open planning margin.
  have kp : 0 < Tempo.avg B.κ := t.sharp.pole.valid.κ_pos
  have kl : Tempo.avg B.κ < 1 := by
    have hS : (100 : ℝ) ≤ S := by exact_mod_cast staff.years
    have r := t.sharp.ma.trans_le (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hS)
    linarith only [r]
  have plan : Ev (|κ⁻¹ + 1/2 - (S - 0.2)| < (S : ℝ)⁻¹) :=
    (((nk.tendsto.inv₀ kp.ne').add_const (1/2)).sub_const (S - 0.2)).abs.eventually
      (eventually_lt_nhds t.sharp.plan)
  filter_upwards [ride.base, hcd, held, cont.reg, pole, nk.ev (ge_mem_nhds kl), plan]
    with i hb hc hh hr hp hk hplan
  exact ⟨hp, hplan, hh.band, hh.arena hb hc hp.periodic (hp.laws.gentle staff.small hk), hr⟩

end Stave

/-! ## Sharp frequency damping -/

open Damping

theorem damping [ChangeAPI] [CycleAPI]
    {n a S : ℕ} {seed : ℝ → Fabric} {B : Tempo.Band} (t : Tempo.Cycle a S B)
    (hi : ∀ u, Freq (1.004 * B.κ u) (gi (seed u)) coreI)
    (hd : ∀ u, Freq (0.0008 * B.κ u) (gd (seed u)) coreD)
    {p q : Hy ℕ} {g gb : Hy Fabric} {d : Hy Corr}
    (ride : Ride n p g gb d seed q) (hn : 2 ≤ n) :
    Ev (Ma (1.01 / S) g ∧ Freq (0.001 / S) (gd g) coreD) := by
  have c := t.κ_continuous
  have hp (r : ℝ) : Function.Periodic (fun u => r * B.κ u) 1 :=
    fun u => congrArg (r * ·) (t.κ_periodic u)
  have i := ride.freq_i hn (continuous_const.mul c) (hp _) hi
  have e := ride.freq_d hn (continuous_const.mul c) (hp _) hd
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at i e
  filter_upwards [ride.base, i, e] with j hb h k
  have rear := k.mono t.sharp.rear.le
  exact ⟨⟨hb, h.mono t.sharp.ma.le, rear.mono
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩, rear⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cadence
