module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRChain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.MeasureTheory.Group.Integral

-- end internal

/-!
# Repeating backgrounds: the block calculation (V E3)

* Shift channels in time to the new block; preserve strict support.
* Tiling channels preserves the repeated law on arbitrary fields.
* Pointwise decay on chains persists under repeated periods.

Also handles scale channels for at-scale use.
Scale actuators needn't be compactly supported — it's their gradients
we stitch into the tiled law.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Cyl

namespace ER

variable {ι E : Type} {cs : List (Channel ι E)} {n : ℕ} {L d : ℝ} {k : ℕ∞} {U W : Set (X 4)}

/-! ## Tiling channels -/

theorem tileChannels_nil :
    tileChannels ([] : List (Channel ι E)) L n = [] := /-impl-/ by
  simp [tileChannels]

theorem on_tiles {P : Channel ι E → Prop}
    (h : ∀ i : ℕ, i < n → ∀ c ∈ cs, P (c.delayBy (i * L))) :
    ∀ c ∈ tileChannels cs L n, P c := /-impl-/ by
  intro c hc
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  exact h i (List.mem_range.mp hi) c hc'

variable [Fintype ι]

open MeasureTheory

theorem Channel.read_delayBy (c : Channel ι E) (τ : ℝ) (u) :
    (c.delayBy τ).read u = c.read (shift τ u) := /-impl-/ by
  rw [read_def, read_def, ← integral_add_right_eq_self ((c.delayBy τ).test u) (X.cons τ 0)]
  simp only [test, delayBy, shift, tick_neg, add_neg_cancel_right]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

-- begin internal

private theorem response_delayBy (cs : List (Channel ι E)) (τ : ℝ) (u) (x) :
    response (cs.map (·.delayBy τ)) u x =
      response cs (shift τ u) (x + X.cons (-τ) 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, response_cons, response_cons, Pi.add_apply, Pi.add_apply, ih,
      c.read_delayBy]
    rfl

-- end internal

theorem response_tile (cs : List (Channel ι E)) (u) (x) :
    response (tileChannels cs L n) u x =
      ∑ i ∈ Finset.range n, response cs (shift (i * L) u) (x + X.cons (-(i * L)) 0) := /-impl-/ by
  unfold tileChannels
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, response_append,
      Pi.add_apply, ih, response_delayBy, Finset.sum_range_succ]

-- begin internal

private theorem digit (hn : 0 < n) (j : ℤ) :
    ∃ i : ℕ, i < n ∧ j / n * (n : ℤ) + i = j := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h := Int.emod_nonneg j hn'.ne'
  refine ⟨_, (Int.toNat_lt h).mpr (Int.emod_lt_of_pos _ hn'), ?_⟩
  rw [Int.toNat_of_nonneg h, mul_comm, add_comm, Int.emod_add_mul_ediv]

private theorem shift_response (cs : List (Channel ι E)) (u) (x) (τ σ : ℝ) :
    response cs (shift σ (shift τ u)) (x + X.cons (-τ) 0 + X.cons (-σ) 0) =
      response cs (shift (τ + σ) u) (x + X.cons (-(τ + σ)) 0) := by
  rw [add_assoc, ← tick_add, shift_shift, neg_add, add_comm σ τ]

private theorem floor_slot {t : ℝ} {x : X 4} {k : ℤ} (hL : 0 < L)
    (h : (x + X.cons (-(k * L)) 0 : X 4) 0 ∈ Ioo t (t + L)) :
    ⌊(x 0 - t) / L⌋ = k := by
  obtain ⟨h, h'⟩ := h
  rw [tick_time] at h h'
  rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> linarith only [h, h']

-- end internal

/-- Smaller block = quotient-remainder within the larger one. Since actuators
are quiet across seams, in the tiled response only the summand at that
remainder contributes. -/
theorem responseRep_tile {t : ℝ} (hn : 0 < n) (hL : 0 < L)
    (h : ∀ c ∈ cs, tsupport c.act ⊆ {x | x 0 ∈ Ioo t (t + L)}) :
    responseRep t (n * L) (tileChannels cs L n) = responseRep t L cs := /-impl-/ by
  funext u x
  let j := ⌊(x 0 - t) / L⌋
  let k (i : ℕ) := j / n * n + i
  have hk (i : ℕ) : shiftBlock t (n * L) x + i * L = k i * L := by
    have he : ⌊(x 0 - t) / (n * L)⌋ = j / n := by
      rw [div_mul_eq_div_div_swap, Int.floor_div_natCast]
    rw [shiftBlock, he]
    dsimp only [k]
    push_cast
    ring
  unfold responseRep
  simp only [shift, response_tile, shift_response, hk]
  obtain ⟨a, ha, ha' : k a = j⟩ := digit hn j
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha), ha']
  · rfl
  · intro i _ hia
    refine (response_zero_near _ ?_).self_of_nhds
    intro c hc hx
    have hi : j = k i := floor_slot hL (h c hc hx)
    exact hia (Int.ofNat_inj.mp (add_left_cancel (hi.symm.trans ha'.symm)))

/-! ## Support and seams -/

-- begin internal

private theorem mem_shift {E : Type} [Zero E] {f : X 4 → E} {x : X 4} {τ : ℝ}
    (hx : x ∈ tsupport (shift τ f)) : x + X.cons τ 0 ∈ tsupport f :=
  tsupport_comp_subset_preimage f (continuous_id.add continuous_const) hx

omit [Fintype ι] [NormedSpace ℝ E] in
private theorem delay_shift (c : Channel ι E) {τ : ℝ}
    (h : ∀ x ∈ tsupport c.sensor, ∀ y ∈ tsupport c.act, x 0 + d ≤ y 0) :
    let c' := c.delayBy τ
    ∀ x ∈ tsupport c'.sensor, ∀ y ∈ tsupport c'.act, x 0 + d ≤ y 0 := by
  intro _ x hx y hy
  have e := h _ (mem_shift hx) _ (mem_shift hy)
  rw [tick_time, tick_time, add_right_comm] at e
  exact le_of_add_le_add_right e

private theorem delay_scale {c : Channel IdS ℝ} {τ : ℝ} (h : c.GoodScale k U d)
    (hw : ∀ x, x + X.cons (-τ) 0 ∈ U → x ∈ W) :
    (c.delayBy τ).GoodScale k W d :=
  ⟨h.sensorCD.comp (contDiff_id.add contDiff_const), h.actCD.comp (contDiff_id.add contDiff_const),
    h.sensorCompact.comp_homeomorph (.addRight _),
    fun _ hx => hw _ (h.sensorSupp (mem_shift hx)), delay_shift _ h.delay⟩

-- end internal

theorem Channel.Good.delayBy {c : Channel ι E} {τ : ℝ} (h : c.Good k U d)
    (hw : ∀ x, x + X.cons (-τ) 0 ∈ U → x ∈ W) :
    (c.delayBy τ).Good k W d := /-impl-/
  ⟨h.sensorCD.comp (contDiff_id.add contDiff_const), h.actCD.comp (contDiff_id.add contDiff_const),
    h.sensorCompact.comp_homeomorph (.addRight _), h.actCompact.comp_homeomorph (.addRight _),
    fun _ hx => hw _ (h.sensorSupp (mem_shift hx)),
    fun _ hx => hw _ (h.actSupp (mem_shift hx)), delay_shift _ h.delay⟩

-- begin internal

private theorem slot_bounds (hL : 0 < L) {i : ℕ} (hi : i < n) :
    0 ≤ i * L ∧ i * L + L ≤ n * L := by
  rw [← add_one_mul]
  exact ⟨mul_nonneg (Nat.cast_nonneg i) hL.le, mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hL.le⟩

-- end internal

theorem slot_open (hL : 0 < L) {i : ℕ} (hi : i < n) {t : ℝ} {x : X 4}
    (hx : (x + X.cons (-(i * L)) 0 : X 4) 0 ∈ Ioo t (t + L)) :
    x 0 ∈ Ioo t (t + n * L) := /-impl-/ by
  rw [tick_time] at hx
  have h := slot_bounds hL hi
  constructor
  · linarith only [h.1, hx.1]
  · linarith only [h.2, hx.2]

namespace Settings
variable {s : Settings} {t : ℝ}

theorem RegBase.tile (h : s.RegBase k U) : (s.tile L n).RegBase k U := /-impl-/
  ⟨h.ell, h.conn, h.T, h.b, h.f⟩

theorem Channels.tiled (h : s.Channels k U d)
    (hw : ∀ i : ℕ, i < n → ∀ x, x + X.cons (-(i * L)) 0 ∈ U → x ∈ W) :
    (s.tile L n).Channels k W d := /-impl-/
  ⟨on_tiles (fun i hi c hc => (h.gauge c hc).delayBy (hw i hi)),
    on_tiles (fun i hi c hc => (h.constraint c hc).delayBy (hw i hi)),
    on_tiles (fun i hi c hc => (h.cap c hc).delayBy (hw i hi)),
    on_tiles (fun i hi c hc => delay_scale (h.scale c hc) (hw i hi))⟩

theorem Seamed.tile (h : s.Seamed k U d t L) (hn : 0 < n)
    (hw : ∀ i : ℕ, i < n → ∀ x, x + X.cons (-(i * L)) 0 ∈ U → x ∈ W)
    (win : ∀ x ∈ W, x 0 ∈ Ioo t (t + n * L)) :
    (s.tile L n).Seamed k W d t (n * L) := /-impl-/ by
  refine ⟨mul_pos (by exact_mod_cast hn) h.pos, win, h.channels.tiled hw, on_tiles ?_⟩
  intro i hi c hc
  obtain ⟨δ, p, a, r, b⟩ := h.ends c hc
  have v := slot_bounds h.pos hi
  refine ⟨δ, p, fun x le => a _ ?_, r, fun x le => b _ ?_⟩
  · rw [tick_time]
    linarith only [le, v.1]
  · rw [tick_time]
    linarith only [le, v.2]

/-! ## Tiled law -/

-- begin internal
-- Auxiliary channels concatenate gauge and (differentiated) scale
-- channels. Stitching the tiles separately on each list gives a shuffle,
-- harmless since we sum all contributions.

private theorem tile_append (cs ds : List (Channel ι E)) :
    responseRep t (n * L) (tileChannels cs L n ++ tileChannels ds L n) =
      responseRep t (n * L) (tileChannels (cs ++ ds) L n) := by
  funext g x
  simp only [responseRep, shift, response_append, Pi.add_apply, response_tile, Finset.sum_add_distrib]

private theorem gauge_tile :
    (s.tile L n).gauge.map (Channel.onAct gaugeAct) =
      tileChannels (s.gauge.map (Channel.onAct gaugeAct)) L n := by
  simp only [tile, tileChannels, List.map_flatMap, List.map_map]
  rfl

private theorem scale_comm (c : Channel IdS ℝ) (τ : ℝ) :
    (c.delayBy τ).onAct scaleAct = (c.onAct scaleAct).delayBy τ := by
  simp only [Channel.delayBy, Channel.onAct]
  congr 1
  funext x
  rw [scaleAct, grad4_shift]
  rfl

private theorem scale_tile :
    (s.tile L n).scale.map (Channel.onAct scaleAct) =
      tileChannels (s.scale.map (Channel.onAct scaleAct)) L n := by
  simp only [tile, tileChannels, List.map_flatMap, List.map_map, Function.comp_def, scale_comm]

private theorem tile_rep (h : RepeatOn k U d t L cs) (hn : 0 < n) :
    responseRep t (n * L) (tileChannels cs L n) = responseRep t L cs :=
  responseRep_tile hn h.pos (fun c m _ => h.active c m _)

-- end internal

theorem Seamed.repeated_tile (h : s.Seamed k U d t L) (hn : 0 < n) :
    (s.tile L n).repeated t (n * L) = s.repeated t L := /-impl-/ by
  rw [repeated, repeated, Law.mk.injEq]
  refine ⟨rfl, ?_, rfl, tile_rep h.constraint hn, tile_rep h.cap hn⟩
  rw [auxCh_def, gauge_tile, scale_tile, tile_append, ← auxCh_def, tile_rep h.aux hn]

theorem Channels.repeated_tile {t : ℝ} (h : s.Channels k U d) (hs : s.scale = [])
    (ht : U ⊆ {x | x 0 ∈ Ioo t (t + L)}) (hn : 0 < n) (hL : 0 < L) :
    (s.tile L n).repeated t (n * L) = s.repeated t L := /-impl-/
  Seamed.repeated_tile ⟨hL, fun _ hx => ht hx, h, fun _ m =>
    (List.not_mem_nil (hs ▸ m)).elim⟩ hn

end Settings

end ER

/-! ## Tiled background -/

namespace ER.Settings

variable {s : Settings} {t L : ℝ} {H : Horizon}

-- begin internal

private theorem shift_tile {E : Type} {f : X 4 → E} (h : shift L f = f) {n : ℕ} :
    shift (n * L) f = f :=
  funext (Cyl.Periodic.nat_mul (fun x => congrFun h x) n)

-- end internal

theorem Periodic.tile (h : s.Periodic L) (n : ℕ) : (s.tile L n).Periodic (n * L) := /-impl-/ {
  Lambda := h.Lambda
  conn := shift_tile h.conn
  T := shift_tile h.T
  b := shift_tile h.b
  f := shift_tile h.f
  ell := by
    obtain ⟨d, hd⟩ := h.ell
    unfold shift at hd
    refine ⟨n * d, fun x => ?_⟩
    change s.ell (x + X.cons (n * L) 0) = s.ell x + n * d
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, tick_add, ← add_assoc, hd, ih, add_assoc, add_mul,
        one_mul] }

-- begin internal

private theorem tail_shift (hL : 0 < L) (hH : Cyl.Periodic H L) {n i : ℕ} (hi : i < n)
    {x : X 4} (hx : x + X.cons (-(i * L)) 0 ∈ tailRoom t L H) :
    x ∈ tailRoom t (n * L) H :=
  ⟨slot_open hL hi hx.1, lt_of_eq_of_lt (((gap_periodic hH).nat_mul i).neg x).symm hx.2⟩

-- end internal

theorem Inner.tile (h : s.Inner t L H) (hL : 0 < L) (hH : Cyl.Periodic H L) (n : ℕ) :
    (s.tile L n).Inner t (n * L) H := /-impl-/ {
  periodic := h.periodic.tile n
  scale := by simp only [Settings.tile, h.scale, tileChannels_nil]
  cap := by simp only [Settings.tile, h.cap, tileChannels_nil]
  f := h.f
  channels := by
    obtain ⟨d, hd, hch⟩ := h.channels
    refine ⟨d, hd, hch.tiled ?_⟩
    rintro i hi x ⟨hx, hg, hr⟩
    rw [periodic_rad_add] at hr
    obtain ⟨hx', hg'⟩ := tail_shift hL hH hi ⟨hx, hg⟩
    exact ⟨hx', hg', hr⟩ }

theorem Cap.tile (h : s.Cap t L H) (hL : 0 < L) (hH : Cyl.Periodic H L) (n : ℕ) :
    (s.tile L n).Cap t (n * L) H := /-impl-/ {
  periodic := h.periodic.tile n
  scale := by simp only [Settings.tile, h.scale, tileChannels_nil]
  gauge := by simp only [Settings.tile, h.gauge, tileChannels_nil]
  constraint := by simp only [Settings.tile, h.constraint, tileChannels_nil]
  supported := h.supported
  channels := by
    obtain ⟨d, hd, hch⟩ := h.channels
    exact ⟨d, hd, hch.tiled fun _ hi _ => tail_shift hL hH hi⟩ }

end ER.Settings

theorem Cyl.Setup.tile {L : ℝ} {H : Side → Horizon} {p : Side → ER.Settings}
    (h : Setup L H p) (hL : 0 < L) (hH : ∀ s, Periodic (H s) L) (n : ℕ) :
    Setup (n * L) H (fun s => (p s).tile L n) := /-impl-/ {
  inner := h.inner.tile hL (hH _) n
  cap := h.cap.tile hL (hH _) n
  compatible := ⟨h.compatible.conn, h.compatible.T, h.compatible.b⟩
  ell := h.ell
  conn := h.conn
  smooth := h.smooth }

theorem Background.tiled_law {b : Background} (h : Setup b.L b.H b.par) (hL : 0 < b.L)
    {n : ℕ} (hn : 0 < n) : (b.tile n).law = b.law := /-impl-/ by
  funext s
  cases s with
  | inner =>
    obtain ⟨_, _, hc⟩ := h.inner.channels
    exact hc.repeated_tile h.inner.scale (fun _ hx => hx.1) hn hL
  | outer =>
    obtain ⟨_, _, hc⟩ := h.cap.channels
    exact hc.repeated_tile h.cap.scale (fun _ hx => hx.1) hn hL

/-! ## Splitting classical chains

Suppose we have a solution chain for the tiled block, with matching data
at the seams between consecutive blocks. Subdivide it into the original
blocks, translating each piece back to a common interval. This gives
a solution chain again: for a new seam that simply uses equality to one
field on both sides. Evaluate the decay assertion on the subsequence
corresponding to any one tile.
-/

namespace Wave
open ER Filter

variable {E : Type} {D : Set (X 3)} {L : ℝ} {n : ℕ}

-- begin internal

private theorem slot_time (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc 0 (n * L)) :
    ∃ i : ℕ, i < n ∧ u - i * L ∈ Icc 0 L := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    rcases lt_or_ge u (n * L) with h | h
    · have hn' : 0 < n := by
        by_contra! h'
        rw [Nat.eq_zero_of_le_zero h', Nat.cast_zero, zero_mul] at h
        exact h.not_ge hu.1
      obtain ⟨i, hi, hi'⟩ := ih hn' ⟨hu.1, h.le⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
    · refine ⟨n, Nat.lt_succ_self _, sub_nonneg.mpr h, ?_⟩
      rw [sub_le_iff_le_add', ← add_one_mul, ← Nat.cast_succ]
      exact hu.2

private theorem slot_mem (hL : 0 < L) {i : ℕ} (hi : i < n) {x : X 4}
    (hx : x ∈ cyl D 0 L) :
    x + X.cons (i * L) 0 ∈ cyl D 0 (n * L) := by
  refine ⟨?_, ?_⟩
  · rw [tick_time, add_comm]
    exact ⟨add_nonneg (slot_bounds hL hi).1 hx.1.1,
      le_trans (add_le_add le_rfl hx.1.2) (slot_bounds hL hi).2⟩
  · rw [X.tail_add, X.tail_cons, add_zero]
    exact hx.2

private def split (n : ℕ) (L : ℝ) (h : ℕ → X 4 → E) (j : ℕ) : X 4 → E :=
  shift (↑(j % n : ℕ) * L) (h (j / n))

private theorem split_slot (hn : 0 < n) (h : ℕ → X 4 → E) (q : ℕ) {i : ℕ} (hi : i < n) :
    split n L h (n * q + i) = shift (i * L) (h q) := by
  rw [split, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi]

private theorem split_seam {h : ℕ → X 4 → E} {x : X 3} (hn : 0 < n)
    (hs : ∀ q, h q (X.cons (n * L) x) = h (q + 1) (X.cons 0 x)) (j : ℕ) :
    split n L h j (X.cons L x) = split n L h (j + 1) (X.cons 0 x) := by
  obtain ⟨q, i, hi, rfl⟩ : ∃ q i : ℕ, i < n ∧ n * q + i = j :=
    ⟨_, _, Nat.mod_lt j hn, Nat.div_add_mod j n⟩
  rw [split_slot hn h q hi, shift, ← X.cons_add, add_zero, add_comm L, ← add_one_mul,
    ← Nat.cast_succ, add_assoc]
  rcases lt_or_eq_of_le (show i + 1 ≤ n from hi) with h' | h'
  · rw [split_slot hn h q h', shift, ← X.cons_add, zero_add, add_zero]
  · have eq : n * q + n = n * (q + 1) + 0 := by rw [mul_add, mul_one, add_zero]
    rw [Nat.succ_eq_add_one, h', eq, split_slot hn _ _ hn, shift, Nat.cast_zero, zero_mul,
      X.cons_zero_zero, add_zero, hs]

-- end internal

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞} {bc : Boundary}
variable {P : (X 4 → E) → X 4 → E}

-- begin internal

variable {h : ℕ → X 4 → E}

private theorem split_chain (hc : ClassicalChain P k bc D 0 (n * L) h)
    (hn : 0 < n) (hL : 0 < L)
    (hp : ∀ (i : ℕ) f, P (shift (i * L) f) = shift (i * L) (P f)) :
    ClassicalChain P k bc D 0 L (split n L h) where
  sol j := by
    have hs := hc.sol (j / n)
    have hi := Nat.mod_lt j hn
    constructor
    · intro x hx
      exact (shift_cAt_iff ..).mpr (hs.reg _ (slot_mem hL hi hx))
    · intro hbc x hx
      exact hs.supported hbc _ (slot_mem hL hi hx)
    · intro x hx
      rw [split, hp]
      exact hs.solves _ (slot_mem hL hi hx)
  seam j x hx := split_seam hn (fun q => hc.seam q x hx) j
  seam_vel j x hx := by
    have hh (j : ℕ) (y : X 4) :
        pd 0 (split n L h j) y = split n L (fun q => pd 0 (h q)) j y :=
      congrFun (pd_shift ..) y
    rw [hh, hh]
    exact split_seam hn (fun q => hc.seam_vel q x hx) j

-- end internal

theorem Dies.tile (hd : Dies P k bc D 0 L) (hn : 0 < n) (hL : 0 < L)
    (hp : ∀ (i : ℕ) f, P (shift (i * L) f) = shift (i * L) (P f)) :
    Dies P k bc D 0 (n * L) := /-impl-/ by
  intro h hc x hx
  obtain ⟨i, hi, hs⟩ := slot_time hn hx.1
  have hy : x + X.cons (-(i * L)) 0 ∈ cyl D 0 L := by
    constructor
    · exact hs
    · rw [X.tail_add, X.tail_cons, add_zero]
      exact hx.2
  have ht : Tendsto (fun q => n * q + i) atTop atTop :=
    tendsto_atTop_mono (fun q => (Nat.le_mul_of_pos_left q hn).trans (Nat.le_add_right _ i))
      tendsto_id
  refine Tendsto.congr' ?_ ((hd _ (split_chain hc hn hL hp) _ hy).comp ht)
  filter_upwards with q
  rw [Function.comp_apply, split_slot hn _ _ hi, shift, tick_neg, neg_add_cancel_right]

end Wave

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
