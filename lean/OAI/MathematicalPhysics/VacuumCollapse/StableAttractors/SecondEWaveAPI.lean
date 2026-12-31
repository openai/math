module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPrelude -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Compilation and stability wrappers (V E3–4)

At the level of one cylinder, `Piece` packages hypotheses for compiling all
three systems into the Wave framework. `Compiled`: stability equivalence under transport decay via V E2. Here we give the X and C instances in parallel.

For backgrounds we have:
* `piece` (and even `cycle` since the equation holds);
* `bounds`: optics inputs, giving high-frequency decay `c_decay` etc.;
* `c_stable` etc.: level-one stability for the systems with the `Dies` assumption.

`red_of`, `blue_of` construct the optics inputs more generally (before
assuming stability or even solutionhood).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Cyl ER

namespace ER.Piece

variable {k l : ℕ∞} {bc : Wave.Boundary} {R a b P : ℝ} {p : Settings} {g : TenF}
variable (h : Piece k bc R a b P p g)
include h

/-- Compiled X-wave (gauge). Compare `Piece.e`; again `h.single` matches the
repeated and single prescriptions through this block. -/
theorem x (hl : l + 2 ≤ k) :
    Wave.Compiled l bc R a b (p.xBlock g)
      (((p.repeated a P).freeze g).xWave g) ((p.repeated a P).xF g) := /-impl-/ by
  obtain rfl := h.end_eq
  have hk : 2 ≤ k := le_add_self.trans hl
  obtain ⟨hr, hp, he⟩ := h.block.x_periodic hl h.pos h.periodic h.ends h.periodic_g
  refine {
    valid := h.valid (h.block.x_valid hl) (p.xBlock_prin g) (fun _ => h.block.x_internal hk)
    seam := h.block.x_seam hl h.pos h.periodic h.ends h.periodic_g
    eqn := he
    periodic := h.diff.symm ▸ hp
    reg := hr
    resid := fun hu => (h.block.x_resid hk hu).trans
      ((h.single.xF (.refl _) (.refl _)).eqOn.mono (fun _ hx => hx.1)).symm
    comm := fun m u => ?_
  }
  rw [h.diff]
  exact ((h.periodic.move a h.pos m).xF (h.move_g m) (.shifted u)).shift_eq

/-- Compiled C-wave (constraint). -/
theorem c (hl : l + 2 ≤ k) :
    Wave.Compiled l bc R a b (p.cBlock g)
      (((p.repeated a P).freeze g).cWave g) ((p.repeated a P).cF g) := /-impl-/ by
  obtain rfl := h.end_eq
  have hk : 2 ≤ k := le_add_self.trans hl
  obtain ⟨hr, hp, he⟩ := h.block.c_periodic hl h.pos h.periodic h.ends h.periodic_g
  refine {
    valid := h.valid (h.block.c_valid hl) (p.cBlock_prin g) (fun _ => h.block.c_internal hk)
    seam := h.block.c_seam hl h.pos h.periodic h.ends h.periodic_g
    eqn := he
    periodic := h.diff.symm ▸ hp
    reg := hr
    resid := fun hu => (h.block.c_resid hk hu).trans
      ((h.single.cF (.refl _) (.refl _)).eqOn.mono (fun _ hx => hx.1)).symm
    comm := fun m u => ?_
  }
  rw [h.diff]
  exact ((h.periodic.move a h.pos m).cF (h.move_g m) (.shifted u)).shift_eq

end ER.Piece

section Cylinder
variable {j k l : ℕ∞} {s : Side} {a b L : ℝ} {γ : GField} {H : Horizon} {p : Settings} {g : TenF}

theorem Cyl.tailRoom_subset (hh : IsHorizon j s γ univ H) (hb : a + L = b) :
    tailRoom a L H ⊆ interior (Wave.cyl (ball 1) a b) := /-impl-/ by
  rintro x ⟨ht, hx⟩
  have hr := hh.rad_lt_of_gap hx.le
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds (hb ▸ ht)),
    continuous_rad.continuousAt (gt_mem_nhds hr)] with y hy hz
  exact ⟨Ioo_subset_Icc_self hy, show rad y ≤ 1 from le_of_lt hz⟩

theorem Cyl.room_subset_tailRoom : room a L H ⊆ tailRoom a L H :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

namespace ER.Piece

theorem of_param (hb : a + L = b) (hL : 0 < L)
    (hp : p.Periodic L) (hs : p.scale = [])
    (hc : ∃ d > 0, p.Channels ⊤ (interior (Wave.cyl (ball 1) a b)) d)
    (hg : GoodSide l s (tensor g)) (hpg : Periodic g L)
    (hr : COn k g (tube 1)) (hbase : p.RegBase k (tube 1)) :
    Piece k s.boundary 1 a b L p g := /-impl-/
  ⟨hb, hL, hp, by simp [Settings.ScaleEnds, hs], hbase, hc,
    ⟨zero_lt_one, one_lt_two.trans_le Real.two_le_pi⟩, hg.rim_clock, fun _ => hs, hr,
    fun x hx => (hg.good x hx).eventually_temporal.self_of_nhds, hpg⟩

end ER.Piece

namespace ER.Settings

theorem Inner.piece (hp : p.Inner a L H) (hb : a + L = b) (hL : 0 < L)
    (hh : IsHorizon j .inner γ univ H)
    (hg : GoodSide l .inner (tensor g)) (hpg : Cyl.Periodic g L)
    (hr : COn k g (tube 1)) (hbase : p.RegBase k (tube 1)) :
    Piece k .out 1 a b L p g := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := hp.channels
  exact Piece.of_param hb hL hp.periodic hp.scale
    ⟨d, hd, hc.enlarge (room_subset_tailRoom.trans (tailRoom_subset hh hb))⟩
    hg hpg hr hbase

theorem Cap.piece (hp : p.Cap a L H) (hb : a + L = b) (hL : 0 < L)
    (hh : IsHorizon j .outer γ univ H)
    (hg : GoodSide l .outer (tensor g)) (hpg : Cyl.Periodic g L)
    (hr : COn k g (tube 1)) (hbase : p.RegBase k (tube 1)) :
    Piece k .supp 1 a b L p g := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := hp.channels
  exact Piece.of_param hb hL hp.periodic hp.scale
    ⟨d, hd, hc.enlarge (tailRoom_subset hh hb)⟩ hg hpg hr hbase

theorem Cap.only (hp : p.Cap a L H) : E5.CapOnly p :=
  ⟨hp.gauge, hp.constraint, hp.scale⟩

end ER.Settings
end Cylinder

namespace Background.Good

variable {b : Background} {c : Source.Config}
variable (h : b.Good c)
include h

theorem piece_of_reg {k : ℕ∞} (s : Side)
    (hg : COn k (b.g s) (tube 1)) (hp : (b.par s).RegBase k (tube 1)) :
    Piece k s.boundary 1 0 b.L b.L (b.par s) (b.g s) := /-impl-/ by
  have pos := h.geometry.geo.pos
  have hor := h.geometry.geo.horizon s
  have good := h.geometry.geo.good.side s
  have per := h.geometry.periodic s
  cases s
  · exact h.setup.inner.piece (zero_add _) pos hor good per hg hp
  · exact h.setup.cap.piece (zero_add _) pos hor good per hg hp

theorem piece (s : Side) :
    Piece (4*c.M) s.boundary 1 0 b.L b.L (b.par s) (b.g s) :=
  h.piece_of_reg s (h.geometry.metric s) (h.reg s)

theorem cycle_of_reg {k : ℕ∞} (s : Side)
    (hg : COn k (b.g s) (tube 1)) (hp : (b.par s).RegBase k (tube 1)) :
    E5.Cycle k s.boundary 1 0 b.L (b.par s) (b.g s) :=
  (h.piece_of_reg s hg hp).cycle
    (by cases s; exact nofun; exact fun _ => h.setup.cap.only) (h.solved s)

theorem cycle (s : Side) :
    E5.Cycle (4*c.M) s.boundary 1 0 b.L (b.par s) (b.g s) :=
  h.cycle_of_reg s (h.geometry.metric s) (h.reg s)

end Background.Good

namespace Background
open scoped Price

variable {b : Background} {c : Source.Config} [c.EReady] {k : ℕ∞}

theorem size_200 : (200 : ℕ∞)+2 ≤ 4*c.M := by
  have := Source.Config.EReady.large (c := c)
  exact_mod_cast show 200+2 ≤ 4*c.M by omega

private theorem size_4 : (4 : ℕ∞) ≤ 4*c.M := le_trans (by decide) size_200

theorem size_10 : (10 : ℝ) ≤ 2*c.r := by
  have := Source.Config.EReady.large (c := c)
  have : c.M < c.r :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide) _) (Source.Config.EReady.M_lt c)
  exact_mod_cast show 10 ≤ 2*c.r by omega

theorem red_of (h : StationOpt c.M c.α b.L b.G b.H b.mark)
    (hr : |b.s - (c.r + 1/2)| < 1/10)
    (hk : 4 ≤ k)
    (hp : Piece k .out 1 0 b.L b.L (b.par .inner) (b.g .inner))
    (hℓ : (b.par .inner).ell = ell .inner) (hs : (b.par .inner).scale = [])
    (hd : ∃ n, COn ⊤ n (tube 1) ∧ Periodic n b.L ∧
      ∀ x ∈ tube 1, (b.frozen .inner).Damped (b.g .inner) n x) :
    (b.frozen .inner).Red (b.g .inner) b.L b.v.κ c.r := /-impl-/ by
  have pos : 0 < b.v.κ := h.rates.pos
  have sm : b.v.κ < 0.001 := h.rates.small
  have hm : 100 ≤ c.M := le_trans (by decide) Source.Config.EReady.large
  have sq : b.v.κ^2 ≤ 1 := pow_le_one₀ pos.le (by price only [sm])
  refine ⟨hp.optic hk ((h.good.of_le size_4).good _) hs ?_ hd (h.freq hm ?_)
      (by price only [sm, sq]) (by price only [pos, sq]), pos, sm, CoreModel.window hr⟩
  · rw [hℓ]
    exact fun x _ => ell_shift .inner b.L x
  · exact lt_add_of_pos_right _ (mul_pos (by norm_num) (pow_pos pos 2))

theorem blue_of (h : StationOpt c.M c.α b.L b.G b.H b.mark)
    (hr : |b.s - (c.r + 1/2)| < 1/10)
    (hk : 4 ≤ k)
    (hp : Piece k .supp 1 0 b.L b.L (b.par .outer) (b.g .outer))
    (hℓ : (b.par .outer).ell = ell .outer)
    (hd : ∃ n, COn ⊤ n (tube 1) ∧ Periodic n b.L ∧
      ∀ x ∈ tube 1, (b.frozen .outer).Damped (b.g .outer) n x) :
    (b.frozen .outer).Blue (b.g .outer) b.L b.v.κ c.r := /-impl-/ by
  have pos : 0 < b.v.κ := h.rates.pos
  have sm : b.v.κ < 0.001 := h.rates.small
  refine ⟨hp.optic hk ((h.good.of_le size_4).good _) (hp.exterior rfl) ?_ hd h.extFreq
      (by price only [pos]) (by price only [sm]), pos, sm, CoreModel.window hr⟩
  rw [hℓ]
  exact fun x _ => ell_shift .outer b.L x

namespace Good
variable (h : b.Good c)
include h

theorem bounds :
    (b.frozen .inner).Red (b.g .inner) b.L b.v.κ c.r ∧
    (b.frozen .outer).Blue (b.g .outer) b.L b.v.κ c.r :=
  ⟨red_of h.geometry.geo.toStationOpt h.geometry.rates size_4 (h.piece .inner)
      (h.setup.ell _) h.setup.inner.scale (h.damp _),
    blue_of h.geometry.geo.toStationOpt h.geometry.rates size_4 (h.piece .outer)
      (h.setup.ell _) (h.damp _)⟩

variable {j : ℝ}

theorem c_decay (hj : 1/2 < j) :
    ((b.par .inner).cBlock (b.g .inner)).CylDecay 100 (ball 1) 0 b.L j := /-impl-/
  ((h.piece .inner).c size_200).decay (by norm_num)
    ((h.bounds.1.constraint h.bounds.1.c_like hj).mono (by norm_num))

theorem x_decay (hj : 1/2 < j) :
    ((b.par .inner).xBlock (b.g .inner)).CylDecay 100 (ball 1) 0 b.L j := /-impl-/
  ((h.piece .inner).x size_200).decay (by norm_num)
    ((h.bounds.1.gauge h.bounds.1.x_like hj).mono (by norm_num))

theorem inner_decay (hj : c.r+1 ≤ j) :
    ((b.par .inner).eBlock (b.g .inner)).CylDecay 100 (ball 1) 0 b.L j := /-impl-/
  ((h.piece .inner).e size_200).decay (by norm_num)
    ((h.bounds.1.reduced h.bounds.1.e_like hj).mono (by price only [h.bounds.1.pos]))

theorem outer_decay (hj : 1/2 < j) (hj' : j ≤ 2*c.r) :
    ((b.par .outer).eBlock (b.g .outer)).CylDecay 100 (ball 1) 0 b.L j := /-impl-/
  ((h.piece .outer).e size_200).decay (by norm_num)
    ((h.bounds.2.reduced h.bounds.2.e_like hj hj').mono (by norm_num))

theorem c_stable :
    ((b.par .inner).cBlock (b.g .inner)).Stable 1 .out (ball 1) 0 b.L := /-impl-/
  (((h.piece .inner).c size_200).stable_iff (k := 200) le_rfl
    (h.c_decay (by norm_num)) (h.c_decay (by norm_num))).mpr h.inner

theorem x_stable (he : b.Enhanced) :
    ((b.par .inner).xBlock (b.g .inner)).Stable 1 .out (ball 1) 0 b.L := /-impl-/
  (((h.piece .inner).x size_200).stable_iff (k := 200) le_rfl
    (h.x_decay (by norm_num)) (h.x_decay (by norm_num))).mpr he.gauge

theorem outer_stable :
    ((b.par .outer).eBlock (b.g .outer)).Stable 1 .supp (ball 1) 0 b.L := /-impl-/
  (((h.piece .outer).e size_200).stable_iff (k := 200) le_rfl
    (h.outer_decay (by norm_num) (le_trans (by norm_num) size_10))
    (h.outer_decay (by norm_num) size_10)).mpr h.outer

end Good
end Background

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
