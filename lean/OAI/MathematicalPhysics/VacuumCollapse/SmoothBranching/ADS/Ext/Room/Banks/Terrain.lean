module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Banks.Banks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Ticks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Muffle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight

/-!
# Terrain for the station

We combine masks and routing. First, a general channel lemma builds
masks when a basin has the requisite buffer. Then the dawn and renewal
constructions. Finally the valve for a polar reservation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Banks

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

section

open Ultra ZoomCalc Ell Canals Station Stage

/-! ## Channel masks -/

section
variable [Zoom]

theorem disc_cube [GenericTheory] {w : ℝ} {x : KV 4} : disc w x ⊆ cube x (mon w) :=
  fun _ hy => (le_abs_self _).trans (Cart.high_size.mpr hy).abs_lt_mon.le

theorem probe_arc [ArcTheory] {h r a p V} (e : Extension h r a p V) :
    Arc (fun t => (a t).2) ∧ ∀ t ∈ delta, (a t).2 ∈ disc p (a 0).2 := by
  have v := e.hol (Arc.id.pair (.const (a 0).2)) (fun _ ht => ⟨ht, mem_disc_self⟩)
  refine ⟨((Arc.const _).add v).congr (fun t ht => (e.center t ht).symm), ?_⟩
  intro t ht
  have g := v.high_sub (fun s hs => e.price s hs _ mem_disc_self) ht zero_mem_delta
  change High _ (V _ _ - V _ _) at g
  rw [e.zero _ mem_disc_self, sub_zero] at g
  change High _ (_ - _)
  rwa [e.center t ht, add_sub_cancel_left]

namespace Lamp

open Muffle

open Classical in
private def indicator (S : Set (V 4)) (u : View) : ℝ := if u.2 ∈ S then 1 else 0

private def cover (w : ℝ) (S : Hy (Set (V 4))) (x : KV 4) : K :=
  veil (rep (mon w)) (indicator S) (0, x)

variable [FilterTheory] [TransferTheory]
variable {S : Hy (Set (V 4))} {x y : KV 4} {w : ℝ}

private theorem uniform : UniformZ w (cover w S) := by
  have p := veil_uniform (mon_pos w) (.rep _) (ExactPrice.mon w).low (indicator S)
  refine ⟨p.lifts.comp ((LiftsOn.const 0).pair .id) (Set.mapsTo_univ ..), ?_⟩

  intro x a ha hm
  refine p.hol (0, x) ((Arc.const 0).pair ha) ?_
  intro t ht
  exact High.pair (by rw [sub_self]; exact High.zero) (hm ht)

private theorem bound : Price 0 (cover w S) := by
  intro x
  have p := veil_range (mon_pos w) (.rep _) (indicator S) (0, x)
  exact Price.one.of_le p.1 p.2

private theorem spin (h : Ev (Symm S)) {X : Hy (V 4)}
    (a : Hy Spin) (rx : Reads x X) (ry : Reads y (a.fn X)) :
    cover w S y = cover w S x := by
  symm
  refine veil_eq (Q := (LinearEquiv.refl ℝ ℝ).prodCongr a.lin) (mon_pos w) (.rep _) (.rep _)
    (Reads.zero.pair rx) (Reads.zero.pair ry) (.of_forall (fun [_] => ?_)) ?_
  · intro u
    have eq (v : View) : weight v = v.1^2 + rad v.2 ^ 2 := by
      rw [rad_sq]
      simp [weight, dotProduct, sq]
    rw [eq, eq]
    exact congrArg (fun z => u.1^2 + z^2) (a.rad u.2)
  · intro u _
    refine Reads.zero.congr (h.mono fun p => ?_)
    symm
    rw [sub_eq_zero]
    simp only [indicator, Prod.snd_add, Prod.smul_snd]
    classical
    change _ = if a.fn X + rep (mon w) • a.lin _ ∈ S then 1 else 0
    simp only [← map_smul, ← a.add, a.mem p]

variable [GenericTheory]

private theorem constant {c : ℝ} (p : c ∈ Set.Icc 0 1)
    (h : ∀ y ∈ cube x (mon w), ∀ Y : Hy (V 4), Reads y Y →
      Ev (∀ t, indicator S (t, Y) = c)) :
    cover w S x = K.real c := by
  refine Eq.trans ?_ (veil_const (mon_pos w) (.rep _) (.real c) (.of_forall p) (0, x))
  refine veil_eq (mon_pos w) (.rep _) (.rep _) (Reads.zero.pair (.rep _)) (.rep _)
    (Q := LinearEquiv.refl ..) (.of_forall (fun _ => rfl)) ?_
  intro u hu
  obtain ⟨v, rv, l⟩ := read_in_ball (mon_pos w) hu
  have b : x + v.2 ∈ cube x (mon w) := by
    change Cart.size _ ≤ _
    rw [add_sub_cancel_left]
    rw [Cart.size_le_iff] at l ⊢
    exact ⟨l.1, fun i => l.2 (.inr i)⟩
  exact Reads.zero.congr ((h _ b _ ((Reads.rep x).add (rv (.rep _)).snd)).mono
    fun g => (sub_eq_zero.mpr (g _)).symm)

variable {R : K}

private def withBuffer (w : ℝ) (S : Hy (Set (V 4))) (R : K) : KV 4 → K :=
  cover w (swell (rep R) S)

private theorem full {d : K} (hy : y ∈ hull S) (e : x ∈ cube y d)
    (l : 2 * (mon w + d) < R) :
    withBuffer w S R x = 1 := by
  rw [← map_one K.real]
  refine constant ⟨zero_le_one, le_rfl⟩ ?_
  intro z hz Z rz
  obtain ⟨Y, ry, m⟩ := hy
  have b : Cart.size (y-z) ≤ mon w + d := cube_symm (cube_trans hz e le_rfl)
  have v := ((Reads.ofNat 2).mul (ry.sub rz).size).ev_lt (.rep R)
    ((mul_le_mul_of_nonneg_left b (by norm_num)).trans_lt l)
  exact (m.and v).mono fun g _ => ite_eq_left ⟨_, g.1, (rad_le_norm _).trans_lt g.2⟩

private theorem support (p : withBuffer w S R x ≠ 0) :
    ∃ y ∈ hull S, x ∈ cube y (R + mon w) := by
  by_contra h
  apply p
  rw [← map_zero K.real]
  refine constant ⟨le_rfl, zero_le_one⟩ ?_
  intro z hz Z rz
  have g : Ev (Z ∉ swell (rep R) S) := ev_not.mpr fun m => by
    obtain ⟨y, hy, e⟩ := swell_hull (.rep R) ⟨Z, rz, m⟩
    exact h ⟨y, hy, cube_symm (cube_trans e hz le_rfl)⟩
  exact g.mono fun n _ => ite_eq_right n

variable [AxK.Theory] [ArcTheory]

private def Safe (h : K) (r : Probes) (w : ℝ) (W : Hy (Set (V 4))) : Prop :=
  ∀ a ∈ r, ∃ p V, Extension h r a p V ∧ (Disjoint (disc p (a 0).2) (hull W) ∨ w ≤ p)

private theorem mask {W : Hy (Set (V 4))} {h : K} {r : Probes} {u : ℝ}
    (s : Ev (Symm W)) (wu : w ≤ u) (b : 2 * mon w < R) (a : Safe h r w W) :
    Mask u r (withBuffer w Wᶜ R) := by
  have reg : UniformZ w (withBuffer w Wᶜ R) := uniform
  have sy := s.mono fun g => g.compl.swell (rep R)
  refine ⟨⟨⟨reg.lifts, fun z => (reg.hol z).mono (disc_anti wu)⟩, ?_⟩, bound, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨p, V, e, q⟩ := a f hf
    obtain ⟨k, d⟩ := probe_arc e
    rcases q with dis | l
    · refine (Arc.const 1).congr ?_
      intro t ht
      have m : (f t).2 ∈ hull Wᶜ := by
        rw [hull_compl]
        exact fun h => Set.disjoint_left.mp dis (d t ht) (kernel_subset_hull h)
      exact (full m (cube_center (le_refl 0)) (by rwa [add_zero])).symm
    · exact reg.hol _ k (fun t ht => disc_anti l (d t ht))
  · intro t x
    exact spin sy (Spin.time (rep t)) (.rep x)
      (AxK.model_shiftT (Set.mem_univ _) ((Reads.rep t).pair (.rep x)))

  · intro t x
    exact spin sy (Spin.axial (rep t)) (.rep x)
      (AxK.model_rot (Set.mem_univ _) ((Reads.rep t).pair (.rep x)))
  · intro x
    exact spin sy Spin.turn (.rep x) (AxK.model_rev (Set.mem_univ _) (.rep x))

variable [Request] [Design] [Forecast]

private theorem channel {d : Dial} {A : Arena} {h : K} {ground : Hy (Ground ℝ)}
    {θ : Hy ℝ} {e : ℝ} {i : ℕ} {W D : Hy (Set (V 4))}
    (wu : w ≤ d.width (i+1))
    (basin : Ev (Basin ground.h θ W D))
    (compact : Ev (W ⊆ rawShell 0.34))
    (disk : Ev (Function.support ground.SD ⊆ D))
    (disjoint : Disjoint (hull W) (A.deep (i+1)))
    (buffer : ∀ x ∈ hull Wᶜ, cube x (100 * mon w) ⊆ A.deep i)
    (track : TrackBasin h (A.probe (i+1)) (tieLoss * e) (hull W) (hull D))
    (safe : Safe h (A.probe (i+1)) w W) :
    Nonempty (Channel d A h ground θ e i) := by
  have s := basin.mono fun g => region_symm g.toRegion
  have m := mon_pos w
  have f := mask s wu (R:=8 * mon w) (by linarith only [m]) safe
  have g := mask s wu (R:=32 * mon w) (by linarith only [m]) safe
  refine ⟨W, D, _, _, basin, compact, disk, disjoint, g, f, ?_, ?_, ?_, track⟩
  · intro x hx
    obtain ⟨y, hy, p⟩ := support hx
    exact buffer y hy (cube_mono (by linarith only [m]) p)

  · intro x hx
    obtain ⟨y, hy, p⟩ := support hx
    exact full hy p (by linarith only [m])
  · intro x hx y p
    exact full hx (disc_cube (disc_anti wu p)) (by linarith only [m])

end Lamp
end

/-! ## Dawn

At each index we form a basin, with voxel sizes increasing with the
index. Also the underlying reservoir increases (possibly jumping as
we pass to a new rung of the ladder). We use today's basin to define
the deep set, and tomorrow's for the channel.
-/

namespace Dawn

variable [Request] [Design] [Forecast] [Block]

private theorem width (i : ℕ) : clearanceFee ≤ opening.width i := by
  refine le_trans ?_ (opening.first_le_width i)
  dsimp [opening, openingYear, Dial.dawn, clearanceFee, Lane.startWt]
  eprice []

private def q (i : ℕ) : ℝ := 0.7 + opening.progress i / 20

private theorem slot {i} (hi : i ≤ opening.N) :
    q i ∈ Set.Icc 0.7 0.8 ∧ q i < 0.8 := by
  have l : q i < 0.8 := by unfold q; linarith only [opening.progress_le_one hi]
  exact ⟨⟨le_add_of_nonneg_right (div_nonneg (opening.progress_nonneg i) (by norm_num)), l.le⟩, l⟩

private def pit (d : Dawn) (i : ℕ) : Hy (Set (V 4)) :=
  Grid.cut h clearance (d.S (opening.stage i)) d.B (q i)

private def field (d : Dawn) (i : ℕ) : Set (KV 4) :=
  {x | disc clearanceFee x ⊆ (hull (pit d i))ᶜ}

omit [Forecast] in
private theorem gap_le :
    101 * mon clearanceFee ≤ Grid.gap (mon clearanceFee) := by
  have v := (ExactPrice.mon clearanceFee).sqrt (mon_pos _).le
  have l := (v.mul (v.sqrt (K.sqrt_nonneg _))).low
  have g := (((Price.ofNat 101).mul (Price.mon clearanceFee)).high ?_).abs_lt l
  rw [abs_of_nonneg (mul_nonneg (K.sqrt_nonneg _) (K.sqrt_nonneg _))] at g
  exact (le_abs_self _).trans g.le
  linarith only [fee_pos]

variable {d : Dawn}
variable [AxK.Theory] [FilterTheory] [TransferTheory]

private theorem catch_route {i} (hi : i ≤ opening.N) :
    d.route (opening.stage i) ⊆ kernel (pit d i) := by
  intro x hx
  change RouteOK _ _ _ _ _ at hx
  rw [dawn.reads_h.of_eq, dawn.reads_θ.of_eq] at hx
  exact Grid.cut_capture dawn (slot hi).1 hx
    (cube_center (mul_nonneg (K.sqrt_nonneg _) (K.sqrt_nonneg _)))

variable [Backdrop] [Silo.Vista]
variable [GenericTheory] [ArcTheory] [Canals.Theory]

private theorem ticket {p} (s : d.Sound p) : d.Ticket ⟨p, field d⟩ := by
  have rg i := s.region _ (opening.stage_le i)
  refine ⟨⟨s.probes, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi a ha
    obtain ⟨_, _, e, _⟩ := s.track i hi a ha
    exact ⟨_, _, e⟩
  · intro i _ x hx y hy
    exact (disc_subset (disc_anti (width i) hy)).trans hx

  · intro i hi
    let j := i+1
    have hj : j ≤ opening.N := hi
    let W : Hy (Set (V 4)) := pit d j
    let D : Hy (Set (V 4)) := terminus (W ∩ d.B)
    obtain ⟨basin, sub⟩ := Grid.properties dawn (slot hj).1 (rg j) s.terminal
    have l := opening.stage_le j
    have tr : TrackBasin dawnGroundK.h (p j) (tieLoss * clearanceFee) (hull W) (hull D) := by
      intro a ha
      obtain ⟨_, _, e, g⟩ := s.track j (Nat.le_succ_of_le hj) a ha
      refine ⟨_, _, e, g.imp ?_ ?_⟩
      · exact fun r => r.mono_right
          ((hull_mono sub).trans (hull_mono (s.grows l le_rfl)))
      · exact fun r => ⟨r.1, r.2.1.mono_right (hull_mono (.of_forall
          (fun [_] _ hx => (terminus_subset (W ∩ d.B) hx).2))), r.2.2⟩
    refine Lamp.channel (width j) basin
      ((sub.and (s.shell _ l)).mono fun h => h.1.trans h.2) ?_ ?_ ?_ tr ?_
    · refine at_terminus s.diskRegion
        ((basin.and s.terminal).mono fun g => (region_symm g.1.toRegion).inter g.2) ?_
      intro x hx
      obtain ⟨b, c⟩ := s.disk x hx
      refine ⟨b, ?_⟩
      intro y hy Y ry
      obtain ⟨t, o⟩ := c hy
      exact (catch_route hj (RouteOK.mono o (s.grows (Fin.zero_le _) l)) ry).and (t ry)
    · exact Set.disjoint_left.mpr fun _ a b => b mem_disc_self a

    · rw [hull_compl]
      intro x hx y hy z hz m
      have ij : i < j := Nat.lt_succ_self i
      have inc : q i < q j := add_lt_add_right
        (div_lt_div_of_pos_right (opening.progress_mono ij) (by norm_num)) _
      exact hx (Grid.cut_gap dawn inc (s.grows (opening.stage_mono ij.le) l) m
        (cube_symm (cube_trans (disc_cube hz) hy
          (le_trans (by linear_combination) gap_le))))
    · intro a ha
      obtain ⟨_, _, e, g⟩ := tr a ha
      exact ⟨_, _, e, g.imp_right fun r => le_trans
        (le_mul_of_one_le_left fee_pos.le (by norm_num [tieLoss])) r.1⟩
  · intro i hi x hx y hy m
    have g := Grid.cut_gap dawn (slot hi).2 (.of_forall (fun [_] => Set.Subset.refl _)) m
    have sub := (Grid.properties dawn (q:=0.8) ⟨by norm_num, le_rfl⟩ (rg i) s.terminal).2
    have c := cube_symm (disc_cube hy)
    exact hx (hull_mono sub (kernel_subset_hull (g (cube_mono
      ((le_mul_of_one_le_left (mon_pos _).le (by norm_num)).trans gap_le) c))))
  · intro i hi x hx r
    exact hx mem_disc_self (kernel_subset_hull (catch_route hi r))

theorem result {p} (s : d.Sound p) : d.Ticket (d.arena p) := by
  let P (z : ℕ → Set (KV 4)) := ∀ [Backdrop] [Silo.Vista] (p), d.Sound p → d.Ticket ⟨p, z⟩
  exact Classical.epsilon_spec (p := P)
    ⟨field d, by intro _ _ _ u; exact ticket u⟩ p s

end Dawn

/-! ## Renewal

Swell at each next level by a tiny amount. Unlike voxelization,
this can work even when the bands are extremely close to each other
relative to the required routing clearance.
-/

namespace Bands

open Stage.Scenario
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block] [Backdrop] [Silo.Vista]
  [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

private theorem tiny_world [UIdx] : Tiny point.ground.h worldClearance := by
  let : UIdx := Scenario.world
  exact tiny_all

private theorem scales : Scales ground.h (K.of worldClearance) point.ground.h worldClearance where
  h_pos := (Calendar.read_power T.hVal).2.pos
  θ_pos := (Calendar.read_power clearanceFee).2.pos
  reads_h := (Calendar.read_power T.hVal).1
  reads_θ := (Calendar.read_power clearanceFee).1
  small := .of_forall tiny_world.small
  tiny := .of_forall tiny_world.log

variable [Bell] [AlmanacTables]
variable {d : Bands} {p : ℕ → Probes} (s : d.Sound p)
include s

private theorem valid {i} (hi : i ≤ renewal.N) :
    d.level i ∈ Set.Ioo d.lo d.hi := by
  have a := sub_pos.mpr s.interval
  have b : 0 < 0.75 - renewal.progress i / 2 := by
    linarith only [renewal.progress_le_one hi]
  have c : 0.75 - renewal.progress i / 2 < 1 := by
    linarith only [renewal.progress_nonneg i]
  exact ⟨lt_add_of_pos_right _ (mul_pos a b),
    (add_lt_add_right (mul_lt_of_lt_one_right a c) _).trans_eq (add_sub_cancel ..)⟩

private theorem deep_in {i} (hi : i ≤ renewal.N) : d.X d.lo ⊆ d.deep i :=
  Set.subset_biUnion_of_mem (show d.lo ∈ Set.Ico _ _ from ⟨le_rfl, (valid s hi).1⟩)

private theorem deep_out {i} (hi : i ≤ renewal.N) :
    d.deep i ⊆ d.X d.hi ∩ (hull (d.S (d.level i)))ᶜ := by
  apply Set.iUnion₂_subset
  intro a ha x hx
  have l := (valid s hi).2.le
  exact ⟨(s.gap _ _ ha.1 (ha.2.trans_le l) le_rfl).2.2 x hx mem_disc_self,
    (s.gap _ _ ha.1 ha.2 l).1 hx⟩

private theorem stable {i} (hi : i ≤ renewal.N) : Stable renewal.first (d.deep i) := by
  intro x hx
  obtain ⟨a, ha, m⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨b, ab, bi⟩ := exists_between ha.2
  have hb : b ∈ Set.Ico d.lo (d.level i) := ⟨ha.1.trans ab.le, bi⟩
  exact ((s.gap _ _ ha.1 ab (bi.trans (valid s hi).2).le).2.2 x m).trans
    (Set.subset_biUnion_of_mem hb)

private theorem reaches {i j} (ij : i < j) (hj : j ≤ renewal.N) :
    (kernel (d.S (d.level j)))ᶜ ⊆ d.deep i := by
  have l : d.level j < d.level i := add_lt_add_right
    (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (div_lt_div_of_pos_right (renewal.progress_mono ij) (by norm_num)) _) (sub_pos.mpr s.interval)) _
  obtain ⟨a, ja, ai⟩ := exists_between l
  have lo := (valid s hj).1.le
  have m : a ∈ Set.Ico d.lo (d.level i) := ⟨lo.trans ja.le, ai⟩

  exact (s.gap _ _ lo ja (ai.trans (valid s (ij.le.trans hj)).2).le).2.1.trans
    (Set.subset_biUnion_of_mem m)

variable [GenericTheory] [ArcTheory] [AxK.Theory]
variable [FilterTheory] [TransferTheory] [Canals.Theory]

theorem result : d.Ticket (d.arena p) := by
  refine ⟨⟨s.probes, ?_, ?_, ?_⟩, fun _ => deep_in s,
    fun _ hi => (deep_out s hi).trans Set.inter_subset_left⟩
  · intro i hi a ha
    obtain ⟨_, _, e, _⟩ := s.track i hi a ha
    exact ⟨_, _, e⟩
  · exact fun i hi x hx => (disc_anti (renewal.first_le_width i)).trans (stable s hi x hx)
  intro i hi
  let j := i + 1
  have hj : j ≤ renewal.N := hi
  have ij : i < j := Nat.lt_succ_self i
  have l : renewal.first < renewal.width j := by
    rw [← renewal.width_zero]
    exact renewal.width_mono ((Nat.zero_le _).trans_lt ij)
  let r := mon (renewal.width j)
  have c {x} : cube x (100 * r) ⊆ disc renewal.first x :=
    fun _ m => (price_cube ((Price.ofNat 100).mul (Price.mon _)) m).high (by rwa [zero_add])
  let ε := min (K.of worldClearance) r
  have e : 0 < ε := lt_min scales.θ_pos (mon_pos _)

  let er : Hy ℝ := min worldClearance (rep r)
  have re : Reads ε er := scales.reads_θ.min (.rep r)
  let W : Hy (Set (V 4)) := swell er (d.S (d.level j))
  have v := Set.Ioo_subset_Icc_self (valid s hj)
  have shell : Ev (W ⊆ rawShell 0.34) := by
    refine (s.shell _ v).mono ?_
    rintro _ u x ⟨y, m, b⟩
    have a : er ≤ 1/10^100 :=
      (min_le_left ..).trans (tiny_world.le_h.trans tiny_world.hsmall)
    have g := (abs_srad_sub y x).trans (b.le.trans a)
    rw [abs_sub_comm] at g
    exact (abs_sub_le _ _ _).trans ((add_le_add g (show |Ax.srad y - 3| ≤ 0.335 from u m)).trans
      (by norm_num))
  have sy : Ev (Symm W) := (s.region _ v).mono fun g => (region_symm g).swell er
  have rg : Ev (Region W) := by
    refine (sy.and shell).mono fun g => g.1.region ?_
    intro x hx
    have a := abs_le.mp (show |Ax.srad x - 3| ≤ 0.34 from g.2 hx)
    constructor <;> linarith only [a]
  have dis : Disjoint (hull W) (d.deep j) := by
    refine Set.disjoint_left.mpr fun x hx m => ?_
    obtain ⟨y, hy, k⟩ := swell_hull re hx
    have a : ε ≤ 100*r := (min_le_right ..).trans (le_mul_of_one_le_left
      (mon_pos _).le (by norm_num))
    exact (deep_out s hj (stable s hj x m (c (cube_mono a k)))).2 hy

  have buffer : hull Wᶜ ⊆ d.deep i := by
    rw [hull_compl]
    exact fun _ hx => reaches s ij hj (fun m => hx (hull_swell re e (kernel_subset_hull m)))
  have univ : Symm Set.univ := symm_of_spin fun _ => Set.mapsTo_univ ..
  have basin := Mouth.swell_basin scales re e (min_le_left ..) rg (.of_forall univ) (s.cone _ v)
  simp only [Set.inter_univ] at basin
  have tr (a) (ha : a ∈ p j) : ∃ w g, Extension ground.h (p j) a w g ∧
      Disjoint (disc w (a 0).2) (hull W) := by
    obtain ⟨_, _, ext, m⟩ := s.track _ (Nat.le_succ_of_le hj) a ha
    exact ⟨_, _, ext, dis.symm.mono_left (m.trans (deep_in s hj))⟩
  refine Lamp.channel le_rfl basin shell (at_terminus s.diskRegion sy ?_) dis
    (fun x hx => c.trans (stable s hi.le _ (buffer hx))) ?_ ?_
  · intro x hx
    obtain ⟨l, z⟩ := s.disk x hx
    refine ⟨l, ?_⟩
    intro y hy
    by_contra n
    exact z hy (deep_out s hi.le (buffer (by rwa [hull_compl]))).1
  · intro a ha
    obtain ⟨_, _, ext, m⟩ := tr a ha
    exact ⟨_, _, ext, .inl m⟩
  · intro a ha
    obtain ⟨_, _, ext, m⟩ := tr a ha
    exact ⟨_, _, ext, .inl m⟩

end Bands

/-! ## Polar pipe -/

namespace Pipe
open AxK

section Cutoff
variable [Zoom] {a b : ℝ} {x : K}

private def fade (a b : ℝ) (t : K) : K :=
  K.smoothTransition ((K.real b ^ 2 - t) * K.real ((b^2 - a^2)⁻¹))

private theorem cast_le {a b : ℝ} (p : a ≤ b) : K.real a ≤ K.real b :=
  K.real_strictMono.monotone p
private theorem cast_nonneg {a : ℝ} (p : 0 ≤ a) : 0 ≤ K.real a :=
  map_zero K.real ▸ cast_le p

private theorem den (p : 0 ≤ a) (l : a < b) :
    0 < K.real b ^ 2 - K.real a ^ 2 :=
  sub_pos.mpr (pow_lt_pow_left₀ (K.real_strictMono l) (cast_nonneg p) (by decide))

private theorem on_fade (p : 0 ≤ a) (l : a < b)
    (m : |x| ≤ K.real a) : fade a b (x^2) = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [map_inv₀, map_sub, map_pow, map_pow, ← div_eq_mul_inv, le_div_iff₀ (den p l),
    one_mul, sub_le_sub_iff_left]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) m _

private theorem fade_support (p : 0 ≤ a) (l : a < b)
    (m : fade a b (x^2) ≠ 0) : |x| ≤ K.real b := by
  by_contra! n
  apply m
  apply K.smoothTransition.zero_of_nonpos
  rw [map_inv₀, map_sub, map_pow, map_pow, ← sq_abs x]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (cast_nonneg (p.trans l.le)) n.le _))
    (inv_nonneg.mpr (den p l).le)

private theorem arc_fade [ElemTheory] {f : K → K} (e : Arc f)
    (g : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => fade a b (f t)) := by

  refine (((Arc.const _).sub e).mul (.const _)).smoothTransition ?_
  intro t ht
  rw [← sub_mul, sub_sub_sub_cancel_left, ← neg_sub (f t)]
  simpa only [add_zero] using (g t ht).neg.mul (.real _)

private theorem fade_hol [ElemTheory] : HolAt (fade a b) x := by
  refine ⟨0, ?_⟩
  intro f e m
  exact arc_fade e fun t ht =>
    High.price (show _ ∈ disc _ (f 0) from (disc_eq (m zero_mem_delta)).symm ▸ m ht)

/-- Increments much smaller than unit scale send closed intervals
to slightly larger ones, for real thresholds. -/
private theorem pad {y : K} (l : a < b) (m : |x| ≤ K.real a)
    (p : High 0 (y-x)) : |y| ≤ K.real b := by
  have g := (abs_lt_real p _ (sub_pos.mpr l)).le
  rw [map_sub, le_sub_iff_add_le] at g
  simpa only [sub_add_cancel] using (abs_add_le (y-x) x).trans ((add_le_add le_rfl m).trans g)

end Cutoff

private theorem decimal [Zoom] (m : ℕ) (s : Bool) (e : ℕ) :
    K.real (OfScientific.ofScientific m s e) = OfScientific.ofScientific m s e := by
  rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific]

variable [Request] [Design] [Forecast] [Block]

private def coord (d : Pipe) (t : K) := ((t - 3)/d.s - 0.116) / d.ep
private def R (d : Pipe) (x : KV 4) := coord d (srad x)
private def C (d : Pipe) (x : KV 4) := cylrad x / d.p

private def a (i : ℕ) := 0.220 + opening.progress i / 2000
private def b (i : ℕ) := 0.660 + opening.progress i / 2000
private def band (d : Pipe) (i : ℕ) := d.rect (K.real (a i)) (K.real (b i))

private theorem ribbon_eq (d : Pipe) (i : ℕ) :
    d.ribbon i = ⋃ x ∈ band d i, disc opening.first x := by
  simp only [band, a, b, map_add, decimal, map_div₀, map_ofNat, ribbon]

private theorem inside (d : Pipe) (i) : band d i ⊆ d.ribbon i := by
  rw [ribbon_eq]
  exact fun x m => Set.mem_iUnion₂.mpr ⟨x, m, mem_disc_self⟩

private theorem widths {i} (hi : i ≤ opening.N) :
    a i ∈ Set.Icc 0.220 0.2205 ∧ b i ∈ Set.Icc 0.660 0.6605 := by
  unfold a b
  have := opening.progress_nonneg i
  have := opening.progress_le_one hi
  constructor <;> constructor <;> linarith

private theorem grows {i j : ℕ} (l : i < j) : a i < a j ∧ b i < b j :=
  have g := div_lt_div_of_pos_right (opening.progress_mono l) (show (0:ℝ) < 2000 by norm_num)
  ⟨add_lt_add_right g _, add_lt_add_right g _⟩

variable {d : Pipe} {x y : KV 4} {i : ℕ}
variable (s : d.Sound)
include s

private theorem rectangle {u v : K} :
    x ∈ d.rect u v ↔ |R d x| ≤ u ∧ C d x ≤ v * srad x := by
  rw [R, coord, abs_div, abs_of_pos s.ep_pos, div_le_iff₀ s.ep_pos,
    C, div_le_iff₀ s.p_pos, mul_right_comm]
  rfl

private theorem box (p : |R d x| ≤ 1) : srad x ∈ Set.Icc 3 3.001 := by
  rw [R, coord, abs_div, abs_of_pos s.ep_pos, div_le_iff₀ s.ep_pos, one_mul] at p
  have k := abs_le.mp (p.trans s.ep_le)
  have l : 0 ≤ (srad x - 3)/d.s := by linarith only [k]
  have u : (srad x - 3)/d.s ≤ 1 := by linarith only [k]
  rw [le_div_iff₀ s.s_pos] at l
  rw [div_le_iff₀ s.s_pos] at u
  constructor <;> linarith only [l, u, s.s_le]

variable [AxK.Theory]

private theorem c_nn : 0 ≤ C d x := div_nonneg (cylrad_nonneg _) s.p_pos.le

private theorem rect_mono {u v u' v' : K} (p : u ≤ u') (q : v ≤ v') :
    d.rect u v ⊆ d.rect u' v' := by
  intro x m
  rw [rectangle s] at m ⊢

  exact ⟨m.1.trans p, m.2.trans (mul_le_mul_of_nonneg_right q (srad_nonneg x))⟩

omit s [AxK.Theory] in
private theorem base_low (hi : i ≤ opening.N) :
    0.220 ≤ K.real (a i) ∧ 0.660 ≤ K.real (b i) := by
  exact ⟨by rw [← decimal]; exact cast_le (widths hi).1.1,
    by rw [← decimal]; exact cast_le (widths hi).2.1⟩

private theorem small (p : x ∈ d.rect 0.221 0.662) :
    |R d x| ≤ 1 ∧ |C d x| ≤ 2 := by
  rw [rectangle s] at p
  have u := p.1.trans (by norm_num : (0.221:K) ≤ 1)
  rw [abs_of_nonneg (c_nn s)]
  exact ⟨u, p.2.trans ((mul_le_mul_of_nonneg_left (box s u).2 (by norm_num)).trans (by norm_num))⟩

private theorem cap (p : x ∈ d.rect 0.221 0.662) :
    2 ≤ |x 3| := by
  obtain ⟨l, r⟩ := small s p
  have c : cylrad x ≤ 1 :=
    ((div_le_iff₀ s.p_pos).mp (abs_le.mp r).2).trans
      ((mul_le_mul_of_nonneg_left s.p_le (by norm_num)).trans (by norm_num))
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith only [srad_sq' x, pow_le_pow_left₀ (cylrad_nonneg _) c 2,
    pow_le_pow_left₀ (by norm_num) (box s l).1 2]

/-! ### Small motion in the rectangle coordinates -/

private def bundle (d : Pipe) (x : KV 4) := ((R d x, C d x), x)
private def close (d : Pipe) (x y : KV 4) := bundle d y ∈ disc 0 (bundle d x)

omit s [Forecast] [AxK.Theory] in
private theorem switch {z} (p : close d x y) (q : close d x z) : close d y z := by
  rw [close, disc_eq p]
  exact q

omit s [Forecast] [AxK.Theory] in
private theorem read_close (p : close d x y) :
    High 0 (R d y - R d x) ∧ High 0 (C d y - C d x) ∧ y ∈ disc 0 x :=
  have g : High 0 (bundle d y - bundle d x) := p
  ⟨g.fst.fst, g.fst.snd, g.snd⟩

private theorem c_scaled (x) :
    C d x = cylrad (d.p⁻¹ • x) := by
  rw [← sq_eq_sq₀ (c_nn s) (cylrad_nonneg _), C, div_pow, cylrad_sq, cylrad_sq]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem near
    (l : High 0 ((srad y - srad x)/(d.s*d.ep)))
    (p : High 0 (d.p⁻¹ • (y-x))) : close d x y := by
  have k : Price 0 d.p := Price.one.of_le s.p_pos.le (s.p_le.trans (by norm_num))
  have u : High 0 (y-x) := by
    simpa only [add_zero, smul_smul, mul_inv_cancel₀ s.p_pos.ne', one_smul] using k.smul_high p

  have v : High 0 (C d y - C d x) := by
    rw [smul_sub] at p
    obtain ⟨_, t, g⟩ := p
    rw [c_scaled s, c_scaled s]
    exact (price_cylrad_sub g).high t
  have r : High 0 (R d y - R d x) := by
    rw [show R d y - R d x = (srad y - srad x)/(d.s*d.ep) by unfold R coord; ring]
    exact l
  exact (r.pair v).pair u

private theorem close_disc (p : y ∈ disc opening.first x) : close d x y := by
  change High _ (_ - _) at p
  exact near s (by simpa only [sub_self] using (high_srad_sub p).div s.radial)
    (by simpa only [neg_add_cancel] using s.angular.inv.smul_high p)

private theorem radial (p : y ∈ d.ribbon i) {c : ℝ} (l : a i < c) :
    |R d y| ≤ K.real c := by
  rw [ribbon_eq] at p
  obtain ⟨x, m, k⟩ := Set.mem_iUnion₂.mp p
  exact pad l ((rectangle s).mp m).1 (read_close (close_disc s k)).1

private theorem outer (hi : i ≤ opening.N) :
    d.ribbon i ⊆ d.rect 0.221 0.662 := by
  intro y hy
  have l := (widths hi).1.2.trans_lt (by norm_num : (0.2205:ℝ)<0.221)
  have ry := radial s hy l
  rw [decimal] at ry
  rw [rectangle s]
  refine ⟨ry, ?_⟩
  rw [ribbon_eq] at hy
  obtain ⟨x, m, k⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨rx, cx⟩ := (rectangle s).mp m

  have r1 := rx.trans (cast_le l.le)
  have b1 := cast_le (widths hi).2.2
  rw [decimal] at r1 b1
  have u := box s (r1.trans (by norm_num))
  have v := box s (ry.trans (by norm_num))
  have h : |C d x| ≤ K.real 1.983 := by
    rw [decimal, abs_of_nonneg (c_nn s)]
    exact cx.trans ((mul_le_mul b1 u.2 (srad_nonneg _) (by norm_num)).trans (by norm_num))
  have g := pad (b:=1.984) (by norm_num) h (read_close (close_disc s k)).2.1
  rw [decimal, abs_of_nonneg (c_nn s)] at g
  exact g.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left v.1 (by norm_num)))

omit s [AxK.Theory] in
private theorem stable_disc (x) (m : x ∈ d.ribbon i) : disc opening.first x ⊆ d.ribbon i := by
  rw [ribbon_eq] at m ⊢
  obtain ⟨y, h, p⟩ := Set.mem_iUnion₂.mp m
  exact (disc_subset p).trans (Set.subset_biUnion_of_mem h)

/-! ### Mask -/

private def mid (i : ℕ) := (a i + a (i+1)) / 2
private def ramp (d : Pipe) (i : ℕ) (t : K) :=
  fade (mid i) (a (i+1)) (coord d t ^ 2)
private def roof (d : Pipe) (x : KV 4) := fade 1.94 1.97 (C d x ^ 2)
private def mask (d : Pipe) (i : ℕ) (x : KV 4) :=
  ramp d i (srad x) * roof d x

variable (hi : i < opening.N)
include hi

omit s [AxK.Theory] in
private theorem mid_ok : a i < mid i ∧ 0 ≤ mid i ∧ mid i < a (i+1) := by
  have l := (widths hi.le).1.1
  have g := (grows (Nat.lt_succ_self i)).1
  unfold mid
  exact ⟨by linarith, by linarith, by linarith⟩

omit [AxK.Theory] in
private theorem support (p : mask d i x ≠ 0) : x ∈ d.ribbon (i+1) := by
  obtain ⟨u, v⟩ := mul_ne_zero_iff.mp p
  have r : |R d x| ≤ K.real (a (i+1)) :=
    fade_support (mid_ok hi).2.1 (mid_ok hi).2.2 u

  have c := fade_support (by norm_num) (by norm_num) v
  have hj : i+1 ≤ opening.N := hi
  have r1 := r.trans (cast_le (widths hj).1.2)
  rw [decimal] at c r1
  have g := mul_le_mul (base_low hj).2 (box s (r1.trans (by norm_num))).1
    (by norm_num) (le_trans (by norm_num) (base_low hj).2)
  exact inside d _ ((rectangle s).mpr ⟨r, (abs_le.mp c).2.trans (le_trans (by norm_num) g)⟩)

private theorem hits (p : mask d i x ≠ 0) : x ∈ d.rect 0.221 0.662 :=
  outer s (i:=i+1) hi (support s hi p)

variable {deep : Set (KV 4)}

omit hi in
private theorem plateau (e : d.Exit deep) (dx : x ∈ deep) (p : x ∈ d.rect 0.221 0.662)
    (k : y ∈ disc opening.first x) :
    roof d y = 1 := by
  have m := ((rectangle s).mp (e ⟨dx, p⟩)).2
  have g := box s (small s p).1
  have l : |C d x| ≤ K.real 1.933 := by
    rw [decimal, abs_of_nonneg (c_nn s)]
    exact m.trans ((mul_le_mul_of_nonneg_left g.2 (by norm_num)).trans (by norm_num))
  exact on_fade (by norm_num) (by norm_num)
    (pad (by norm_num) l (read_close (close_disc s k)).2.1)

private theorem full (e : d.Exit deep) (dx : x ∈ deep) (p : x ∈ d.ribbon i) :
    mask d i x = 1 := by
  rw [mask, plateau s e dx (outer s hi.le p) mem_disc_self, mul_one]
  obtain ⟨l, u, v⟩ := mid_ok hi
  exact on_fade u v (radial s p l)

/-! ### Regularity and derivatives -/

omit s hi in
private theorem lifts : Lifts (mask d i) := by
  have fade_lifts (a b : ℝ) {f : KV 4 → K} (p : Lifts f) :
      Lifts (fun x => fade a b (f x ^ 2)) :=
    (((LiftsOn.const _).sub (p.pow _)).mul (.const _)).smoothTransition
  refine (fade_lifts _ _ (f:=R d) ?_).mul (fade_lifts _ _ (f:=C d) ?_)
  · unfold R coord
    simp only [div_eq_mul_inv]
    exact (((model_srad.lifts.sub (.const _)).mul (.const _)).sub (.const _)).mul (.const _)
  · unfold C
    simp only [div_eq_mul_inv]
    exact model_cylrad.lifts.mul (.const _)

omit hi in
private theorem low_r (p : x ∈ d.rect 0.221 0.662) : Low 0 (srad x) :=
  low_zero_of_one (le_trans (by norm_num) (box s (small s p).1).1)

variable [ElemTheory]

private theorem part {f : K → KV 4}
    (h : ∀ t ∈ delta, f t ∈ d.rect 0.221 0.662 →
      Arc f ∧ ∀ u ∈ delta, close d (f t) (f u)) :
    Arc (fun t => mask d i (f t)) := by
  by_cases p : ∀ t ∈ delta, mask d i (f t) = 0
  · exact (Arc.const _).congr fun t ht => (p t ht).symm
  push Not at p
  obtain ⟨t, ht, m⟩ := p
  have r := hits s hi m
  obtain ⟨l, c⟩ := small s r
  obtain ⟨g, n⟩ := h t ht r

  have use_fade (a b : ℝ) {j : KV 4 → K} (e : Arc (fun u => j (f u) ^ 2))
      (v : Price 0 (j (f t))) (k : ∀ u ∈ delta, High 0 (j (f u)-j (f t))) :
      Arc (fun u => fade a b (j (f u) ^ 2)) := by
    have all u (hu : u ∈ delta) : Price 0 (j (f u) ^ 2) := by
      simpa only [sub_add_cancel, mul_zero] using ((k u hu).price.add v).pow 2
    exact arc_fade e fun u hu => (all u hu).sub (all _ zero_mem_delta)
  refine (use_fade _ _ ?_ (Price.one.of_abs_le (l.trans (le_abs_self _)))
    (fun u hu => (read_close (n u hu)).1)).mul (use_fade _ _ ?_
      ((Price.ofNat 2).of_abs_le (c.trans (le_abs_self _)))
      (fun u hu => (read_close (n u hu)).2.1))
  · have a := hol_srad (low_r s r) g (fun u hu => (read_close (n u hu)).2.2)
    simp only [R, coord, div_eq_mul_inv]
    exact ((((a.sub (.const _)).mul (.const _)).sub (.const _)).mul (.const _)).pow 2
  · simp only [C, mul_pow, cylrad_sq, div_eq_mul_inv]
    exact (((g.apply _).pow _).add ((g.apply _).pow _)).mul (.const _)

variable {r : Probes}

private theorem uniform (t : d.Track r) :
    Mask (opening.width (i+1)) r (mask d i) where
  lifts := lifts
  hol x := by
    intro f g m
    refine part s hi fun t ht _ => ⟨g, ?_⟩
    have p u hu := close_disc s (disc_anti (opening.first_le_width _) (m (show u ∈ delta from hu)))
    exact fun u hu => switch (p _ ht) (p _ hu)
  watches a ha := by
    refine part s hi ?_
    intro u hu m
    obtain ⟨g, k, _⟩ := t a ha ⟨u, hu, m⟩
    have p v hv := near s (k v hv).1 (k v hv).2
    exact ⟨g, fun v hv => switch (p _ hu) (p _ hv)⟩
  bound := by
    intro x
    have p : Price 0 (ramp d i (srad x)) := Price.smoothTransition _
    have q : Price 0 (roof d x) := Price.smoothTransition _
    simpa only [mask, add_zero] using p.mul q
  time t x := by simp only [mask, roof, C, srad_shiftT, cylrad_shiftT]
  axial z x := by simp only [mask, roof, C, srad_rot, cylrad_rot]
  rev x := by simp only [mask, roof, C, srad_rev, cylrad_rev]

variable [ArcTheory]

open Filter in
private theorem derivative (e : d.Exit deep) (dx : x ∈ deep) :
    ∃ z, ∀ j : Fin 3, Cal.D j.succ (mask d i) x = z * x j.succ := by
  by_cases n : ∀ y ∈ disc opening.first x, mask d i y = 0
  · have g : mask d i =ᶠ[nhdsZ x] fun _ => 0 := mem_of_superset (disc_mem_nhdsZ _) n
    refine ⟨0, ?_⟩
    intro j
    change difZ _ _ _ = _
    rw [difZ_congr g, difZ_const, zero_mul]
  push Not at n
  obtain ⟨y, hy, m⟩ := n
  have r := outer s (i:=i+1) hi (stable_disc y (support s hi m)
    (show x ∈ _ by rw [disc_eq hy]; exact mem_disc_self))
  have g : mask d i =ᶠ[nhdsZ x] fun v => ramp d i (srad v) :=
    mem_of_superset (disc_mem_nhdsZ opening.first) (fun v hv => show mask d i v = _ from
      by rw [mask, plateau s e dx r hv, mul_one])
  have h : HolAt (ramp d i) (srad x) := by
    have u : HolAt (fun t => coord d t ^2) (srad x) := by
      simp only [coord, div_eq_mul_inv]
      exact ((((HolAt.id.sub (.const _)).mul (.const _)).sub (.const _)).mul (.const _)).pow _
    exact fade_hol.comp u
  have v : HolAt srad x := ⟨0, hol_srad (low_r s r)⟩
  refine ⟨(srad x)⁻¹ * difZ (ramp d i) (srad x) 1, ?_⟩
  intro j

  have pos : 0 < srad x := lt_of_lt_of_le (by norm_num) (box s (small s r).1).1
  have dj : difZ srad x (Pi.single j.succ 1) = dr x j.succ := D_srad pos _
  change difZ _ _ _ = _
  rw [difZ_congr g, h.difZ_comp v, h.difZ_eq_smul, dj, dr, ktx_succ]
  exact mul_right_comm _ (x j.succ) _

omit hi in
theorem result : d.Ticket where
  stable i _ x hx := (disc_anti (opening.first_le_width i)).trans (stable_disc x hx)
  shell i hi := by
    intro x m
    have g := box s (small s (outer s hi m)).1
    exact abs_le.mpr ⟨by linarith only [g.1], by linarith only [g.2]⟩
  expands i _ := by
    intro x hx
    rw [ribbon_eq] at hx ⊢
    obtain ⟨y, m, n⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨l, u⟩ := grows (Nat.lt_succ_self i)
    exact Set.mem_iUnion₂.mpr ⟨y, rect_mono s (cast_le l.le) (cast_le u.le) m, n⟩
  inner i hi := (rect_mono s (base_low hi).1 (base_low hi).2).trans (inside d i)
  outer _ := outer s
  valve i hi _ _ e t := by
    refine ⟨mask d i, uniform s hi t, (fun _ => support s hi),
      (fun _ p => cap s (hits s hi p)), (fun _ => full s hi e), (fun _ => derivative s hi e), ?_⟩
    rintro f hf ⟨u, hu, p⟩
    exact (t f hf ⟨u, hu, hits s hi p⟩).2.2

end Pipe

theorem theory [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory]
    [FilterTheory] [TransferTheory] [Canals.Theory] : Theory where
  at_dawn := Dawn.result
  on_bands h := Bands.result h
  at_pipe h := Pipe.result h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Banks.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Banks
