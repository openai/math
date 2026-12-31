module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.Analysis.VectorCalculus.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.Geometry
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Linear
import OAI.Analysis.MetricEntropy.Volumetric
import OAI.Tactic.TinyLinarith.SmallLinearGoals


open OAI.Analysis.MetricEntropy OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Gate
open Set Function

open scoped Gate.Pay

section

variable {p : Cell} {ι κ L M : Type}

@[scoped trop_rule] theorem Pay.P (p : Cell) : p.P = 128 * p.N := rfl

@[scoped trop_rule] theorem Pay.site_pitch (p : Cell) :
    p.pitch = p.h * p.E ^ (30 : ℝ) := rfl

/-! ## Lane layouts -/

/-- A layout for local routing. -/
structure Layout (p : Cell) (u : L → R3) : Prop where
  edge (l) : ‖u l‖ ≤ 0.39 * p.P ^ 2
  apart (i j) (hne : i ≠ j) : p.N / 10 ≤ dist (u i) (u j)

/-- A layout on active sinks. -/
structure Dry (p : Cell) (u : L → R3) : Prop extends Layout p u where
  sink (l) : WashSink p.N (u l)

/-- Room around each lane to expand a small docking pattern there. -/
structure Spacious (p : Cell) (u : L → R3) : Prop where
  grid (l i) : Wash.Grid p.P (u l i)
  edge (l) : ‖u l‖ ≤ p.P ^ 2 / 10
  inj : Injective u

theorem sink_of_grid {x : R3} (h : ∀ i, Wash.Grid p.P (x i)) : WashSink p.N x where
  grid i := by
    obtain ⟨n, hn⟩ := h i
    exact ⟨128 * n, by rw [hn, Cell.P]; push_cast; ring⟩
  transverse i _ := by
    obtain ⟨n, hn⟩ := h i
    exact ⟨32 * n, by rw [hn, Cell.P]; push_cast; ring⟩

theorem sink_add {x y : R3} {N} (hx : WashSink N x) (hy : WashSink N y) :
    WashSink N (x + y) where
  grid i := Wash.Grid.add (hx.grid i) (hy.grid i)
  transverse i hi := Wash.Grid.add (hx.transverse i hi) (hy.transverse i hi)

variable {u : L → R3}

theorem Spacious.reindex (h : Spacious p u) {f : M → L} (hf : Injective f) :
    Spacious p (u ∘ f) := ⟨fun _ => h.grid _, fun _ => h.edge _, h.inj.comp hf⟩

theorem grid_gap {P} {x y : R3} (hx : ∀ i, Wash.Grid P (x i)) (hy : ∀ i, Wash.Grid P (y i))
    (hne : x ≠ y) : P ≤ dist x y := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (fun he => hne (by ext; apply he))
  exact ((hx i).gap (hy i) hi).trans (PiLp.dist_apply_le x y i)

theorem Spacious.apart (h : Spacious p u) {i j} (hne : i ≠ j) :
    p.P ≤ dist (u i) (u j) :=
  grid_gap (h.grid i) (h.grid j) (h.inj.ne hne)

theorem Layout.box [Cash p] (h : Layout p u) : LaneBox p (p.P ^ 2) u where
  edge i j := (PiLp.norm_apply_le _ j).trans (h.edge i)
  apart i j hij := le_trans (by pay) (h.apart i j hij)

theorem Spacious.dry [Cash p] (h : Spacious p u) : Dry p u where
  edge l := (h.edge l).trans (by pay)
  apart _ _ hij := le_trans (by unfold Cell.P; pay) (h.apart hij)
  sink l := sink_of_grid (h.grid l)

/-- Make room near each wide anchor for a cluster of lanes. -/
theorem Spacious.expand [Cash p] (h : Spacious p u) {key : M → L} {z : M → R3}
    (small : ∀ i, ‖z i‖ ≤ p.N)
    (gap : ∀ i j, i ≠ j → key i = key j → p.N / 10 ≤ dist (z i) (z j)) :
    Layout p (fun i => u (key i) + z i) where
  edge i := (norm_add_le ..).trans <| (add_le_add (h.edge _) (small i)).trans (by pay)
  apart i j hij := by
    by_cases he : key i = key j
    · rw [he, dist_add_left]
      exact gap i j hij he
    have hd := (h.apart he).trans
      (dist_triangle4 _ (u (key i) + z i) (u (key j) + z j) _)
    rw [dist_self_add_right, dist_self_add_left, Cell.P] at hd
    tiny_linarith only [hd, small i, small j, norm_nonneg (z i)]

/-! ## Diagonal lanes -/

def stripe (p : Cell) (n : ℕ) : R3 := WithLp.toLp 2 fun _ => p.P * n

theorem stripe_apply (n : ℕ) (i) : stripe p n i = p.P * n := rfl

theorem stripe_grid (n : ℕ) (i) : Wash.Grid p.P (stripe p n i) :=
  ⟨n, by simp [stripe_apply]⟩

section
variable [Cash p]

theorem stripe_dist {n m : ℕ} (hne : n ≠ m) (i) :
    p.P ≤ dist (stripe p n i) (stripe p m i) :=
  (stripe_grid n i).gap (stripe_grid m i) <| by
    rw [stripe_apply, stripe_apply]
    exact mt (mul_left_cancel₀ (by pay)) (by exact_mod_cast hne)

theorem stripe_box {x : R3} {f : Fin 3 → ℕ} (hx : ∀ i, x i = stripe p (f i) i)
    (h : ∀ i, (f i : ℝ) ≤ p.N) : ‖x‖ ≤ p.P ^ 2 / 10 := by
  have hi i : |x i| ≤ p.P * p.N := by rw [hx, stripe_apply]; pay [h i]
  exact (norm_le_three_mul _ hi).trans (by pay)

theorem stripe_mix {f : L → Fin 3 → ℕ} (hf : Injective f) (h : ∀ l i, (f l i : ℝ) ≤ p.N) :
    Spacious p (fun l => WithLp.toLp 2 fun i => stripe p (f l i) i) where
  grid _ i := stripe_grid _ i
  edge l := stripe_box (fun _ => rfl) (h l)
  inj i j he := hf <| funext fun a => by
    have hh := congrArg (fun x : R3 => x a) he
    exact (Nat.cast_inj (R := ℝ)).mp <| mul_left_cancel₀ (by pay) hh

theorem stripe_wide {f : L → ℕ} (hf : Injective f) (h : ∀ l, (f l : ℝ) ≤ p.N) :
    Spacious p (stripe p ∘ f) :=
  stripe_mix (f := fun l _ => f l) (fun _ _ e => hf (congrFun e 0)) (fun _ _ => h _)

end

/-- Number of available lanes fits slide charts. -/
def Few (p : Cell) (L : Type) [Fintype L] : Prop :=
  (Fintype.card L : ℝ) ≤ p.N ^ (0.01 : ℝ)

variable (p L) in
def diagonal [Fintype L] : L → R3 :=
  stripe p ∘ Fin.val ∘ Fintype.equivFin L

theorem diagonal_dist [Fintype L] [Cash p] {i j : L} (hne : i ≠ j) (a) :
    p.P ≤ dist (diagonal p L i a) (diagonal p L j a) :=
  stripe_dist ((Fin.val_injective.comp (Fintype.equivFin L).injective).ne hne) _

theorem Few.diagonal_wide [Fintype L] [Cash p] (h : Few p L) :
    Spacious p (diagonal p L) :=
  stripe_wide (Fin.val_injective.comp (Fintype.equivFin L).injective) fun i =>
    (Nat.cast_le.mpr ((Fintype.equivFin L i).isLt.le)).trans
      (le_trans h (by pay))

/-! ## Sites, vacancies and physical positions -/

/-- Where each slot goes in physical space, for a given layout. -/
def atLane (p : Cell) (s : ι → R3) (l : ι → L) (u : L → R3) (i : ι) : R3 :=
  s i + p.h • u (l i)

/-- The pair of labels identifies the item; e.g., site & lane identify a slot. -/
def OnePer {X : Type} (s : ι → X) (l : ι → L) : Prop :=
  ∀ ⦃i j⦄, s i = s j → l i = l j → i = j

def Gap (s : ι → R3) (d : ℝ) : Prop :=
  ∀ i j, s i ≠ s j → d ≤ dist (s i) (s j)

structure SiteGrid (p : Cell) (s : ι → R3) : Prop where
  int : ∃ m : ℕ, p.P = m
  grid (i j) : Wash.Grid (p.P ^ 2 * p.h) (s i j)
  gap : Gap s (p.h * p.E ^ 23)
  lean : p.lean = true → Gap s p.pitch

/-- Conditions on **sites**, stable under arbitrary reindexing. -/
structure Grounds (p : Cell) (R : ℝ) (s : ι → R3) : Prop extends SiteGrid p s where
  lo : 1 ≤ R
  hi : R ≤ p.E
  lean_hi : p.lean = true → R ≤ p.L
  bound (i) : ‖s i‖ ≤ R / 2

/-- A layout-independent slot selection. -/
structure Tray (p : Cell) (R : ℝ) [Fintype L] (s : ι → R3) (l : ι → L)
    : Prop extends Grounds p R s where
  one : OnePer s l
  few : Few p L

variable {s : ι → R3} {l : ι → L} {R : ℝ}

theorem Grounds.reindex (h : Grounds p R s) (f : κ → ι) : Grounds p R (s ∘ f) where
  int := h.int
  grid i := h.grid (f i)
  gap _ _ := h.gap _ _
  lean z _ _ := h.lean z _ _
  lo := h.lo
  hi := h.hi
  lean_hi := h.lean_hi
  bound i := h.bound (f i)

theorem SiteGrid.snapped (h : SiteGrid p s) (i) : Snapped p.h p.N (s i) := by
  intro j
  obtain ⟨m, hm⟩ := h.int
  obtain ⟨k, hk⟩ := h.grid i j
  exact ⟨m * k, by rw [hk]; push_cast; rw [← hm, Cell.P]; ring⟩

theorem sink_snapped [Cash p] {x} (h : Snapped p.h p.N x) :
    WashSink p.N (p.h⁻¹ • x) :=
  sink_of_grid fun j => by
    obtain ⟨m, hm⟩ := h j
    have hh : p.h ≠ 0 := by pay
    exact ⟨m, by simp [hm, Cell.P]; field_simp⟩

variable [Cash p]

theorem Layout.locality (hu : Layout p u) (i) :
    dist (atLane p s l u i) (s i) ≤ p.h * p.E ^ 22 := by
  rw [atLane, dist_self_add_left, norm_smul]
  pay [hu.edge (l i)]

theorem Grounds.inside (h : Grounds p R s) (hu : Layout p u) (i) :
    ‖atLane p s l u i‖ ≤ R := by
  refine (norm_add_le ..).trans ?_
  rw [norm_smul]
  pay [hu.edge (l i), h.lo, h.bound i]

theorem SiteGrid.same (h : SiteGrid p s) (hu : Layout p u) {i j}
    (hd : dist (atLane p s l u i) (atLane p s l u j) ≤ 2 * (p.h * p.E ^ 22)) :
    s i = s j := by
  by_contra he
  have g := (h.gap _ _ he).trans (dist_triangle4 _ (atLane p s l u i) (atLane p s l u j) _)
  rw [dist_comm (s i)] at g
  have small : 4 * (p.h * p.E ^ 22) < p.h * p.E ^ 23 := by pay
  tiny_linarith (α := ℝ) only [g, hd, small, hu.locality (s := s) (l := l) i,
    hu.locality (s := s) (l := l) j]

variable [Fintype ι] [Fintype L]

theorem OnePer.pack (hone : OnePer s l) {d r} (hd : 0 < d) (hr : d ≤ r)
    (hg : Gap s d) (hs : ∀ i, ‖s i‖ ≤ r) :
    (Fintype.card ι : ℝ) ≤ (2 * r / (d / 2)) ^ 3 * Fintype.card L := by
  classical
  have hpack := ball_packing (Subtype.val : range s → R3)
    (mul_pos (by norm_num : (0 : ℝ) < 2) (hd.trans_le hr)) (half_pos hd)
    (by rintro ⟨_, i, rfl⟩; exact show _ + ‖s i‖ ≤ _ by tiny_linarith only [hs i, hd, hr])
    (by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ he
      rw [add_halves]
      exact hg i j (fun e => he (Subtype.ext e)))
  let f : ι → range s × L := fun i => (⟨s i, mem_range_self i⟩, l i)
  have hf : Injective f := fun _ _ he =>
    hone (congrArg (fun x => x.1.val) he) (congrArg Prod.snd he)
  refine (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hf)).trans ?_
  rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card]
  rw [finrank_euclideanSpace_fin] at hpack
  exact mul_le_mul_of_nonneg_right hpack (by positivity)

/-- Layout-independent bound on cardinality; a tighter mass charge for lean grids. -/
theorem SiteGrid.seated (h : SiteGrid p s) (hone : OnePer s l) (hu : Layout p u)
    (hc : (Fintype.card L : ℝ) ≤ p.N) (hi : R ≤ p.E) (hl : p.lean = true → R ≤ p.L)
    (hb : ∀ i, ‖atLane p s l u i‖ ≤ R) : Seated p R (atLane p s l u) := by
  have radius {B} (hr : R ≤ B) (hB : p.h * p.E ^ 22 ≤ B) (i) : ‖s i‖ ≤ 2 * B := by
    rw [two_mul]
    refine (norm_le_insert (atLane p s l u i) _).trans (add_le_add ((hb i).trans hr) ?_)
    exact (hu.locality i).trans hB
  constructor
  · intro i
    tiny_linarith only [hb i, norm_nonneg (atLane p s l u i)]
  · intro i j hne
    by_contra! hd
    have he := h.same hu (hd.le.trans (by pay))
    have hu' := hu.apart (l i) (l j) (fun e => hne (hone he e))
    rw [atLane, atLane, he, dist_add_left, dist_smul₀] at hd
    exact hd.not_ge (by pay [hu'])
  · intro x
    refine le_trans (b := (Fintype.card L : ℝ)) (Nat.cast_le.mpr ?_) (by pay [hc])
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn l (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j hj he
    refine hone (h.same (l := l) hu ((dist_triangle _ x _).trans ?_)) he
    rw [dist_comm x]
    rw [two_mul]
    exact add_le_add (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  · pay [hone.pack (by pay) (by pay) h.gap (radius hi (by pay)), hc]
  · intro z
    pay [hone.pack (by pay) (by pay) (h.lean z) (radius (hl z) (by pay)), hc]

theorem Tray.seated (h : Tray p R s l) (hu : Layout p u) : Seated p R (atLane p s l u) :=
  h.toSiteGrid.seated h.one hu (le_trans h.few (by pay)) h.hi h.lean_hi (h.inside hu)

theorem Tray.ready (h : Tray p R s l) (hu : Dry p u) : Ready p R (atLane p s l u) where
  toSeated := h.seated hu.toLayout
  sink i := by
    rw [atLane, smul_add, inv_smul_smul₀ (by pay)]
    exact sink_add (sink_snapped (h.snapped i)) (hu.sink _)

omit [Fintype ι] in
theorem Tray.route (h : Tray p R s l) {v : L → R3} (hu : Layout p u) (hv : Layout p v)
    {z : L → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    Routed p (atLane p s l u) (atLane p s l v) (z ∘ l) :=
  ⟨p.P ^ 2, u, v, z, l, s, h.few, ⟨by pay, by pay⟩, hu.box, hv.box,
    hz, h.grid, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [Fintype ι] in
theorem Tray.routes (h : Tray p R s l) {v : L → R3} (hu : Layout p u) (hv : Layout p v)
    (f g : L → ℝ) :
    Routes p (atLane p s l u) (atLane p s l v) (f ∘ l) (g ∘ l) :=
  fun z hz => h.route hu hv (z := fun i => z (f i) (g i)) (fun _ => hz ..)

end

/-!
## Fork and join stencils

Geometry and construction of two low-level wash operations:

* Fork: each lane has one or two children.
* Join: erase selected lanes and send other lanes, with gains, to output lanes.
  We allow two lanes feeding one lane.

These are per-lane in that slots at different sites have to do the
same thing if in the same lane, even if there are vacancies elsewhere.
The properties of the **slot assignment** needed for each stencil
are combinatorial, independent of the choice of layouts.

See Paper I, "Arithmetic with scalar packets" (splitting, merging,
erasing); here the geometry follows our choice of wash.
-/

open Lens
variable {p : Cell} {r : Rig} {R : ℝ} {k : WashKit}
variable {ι κ L M : Type}
variable {s : ι → R3} {l : ι → L} {u : L → R3}
  {t : κ → R3} {m : κ → M} {v : M → R3}

private theorem dock_small [Cash p] (d : Dock) : ‖d.offset p.N‖ ≤ p.N := by
  have hp : 0 ≤ p.N := by pay
  cases d <;> simp [Dock.offset, norm_smul, abs_of_nonneg hp] <;> tiny_linarith only [hp]

private theorem anchor [Cash p] (h : SiteGrid p s) (hu : ∀ a, WashSink p.N (u a)) (i : ι)
    (off : L → R3) :
    WashSink p.N (p.h⁻¹ • atLane p s l (fun a => u a + off a) i - off (l i)) := by
  rw [atLane, smul_add, inv_smul_smul₀ (by pay), ← add_assoc, add_sub_cancel_right]
  exact sink_add (sink_snapped (h.snapped i)) (hu _)

def east (p : Cell) (b : Bool) : R3 := if b then p.N • unitVec 0 else 0

theorem east_sink (b) : WashSink p.N (east p b) := by
  cases b
  · exact Wash.sink_zero _
  · exact {
      grid i := by
        by_cases he : i = 0
        · exact ⟨1, by simp [east, he]⟩
        · exact ⟨0, by simp [east, he]⟩
      transverse i hi := ⟨0, by simp [east, hi]⟩ }

/-- Two slots per anchor: at it and to the east (axis 0). -/
theorem Spacious.pair [Cash p] (h : Spacious p u) {key : M → L} {bit : M → Bool}
    (ht : OnePer key bit) :
    Dry p (fun a => u (key a) + east p (bit a)) := by
  have hp : 0 ≤ p.N := by pay
  refine ⟨h.expand ?_ ?_, fun _ => sink_add (h.dry.sink _) (east_sink _)⟩
  · intro i
    cases bit i <;> simp [east, hp, norm_smul, abs_of_nonneg hp]
  · intro i j hij he
    have ne := mt (ht he) hij
    revert ne
    cases bit i <;> cases bit j <;>
      simp [east, norm_smul, abs_of_nonneg hp] <;> tiny_linarith only [hp]

/-- Fork occupancy rule, used with the separate condition that children
stay at their parent's site. Each output lane has an input lane
(`key`) and a bit specifying which child. Each occupied input slot gets
both children (or just the first, if the lane isn't splitting). -/
structure Fork (l : ι → L) (m : κ → M) (par : κ → ι) where
  key : M → L
  bit : M → Bool
  two : L → Bool
  tags : OnePer key bit
  lane j : key (m j) = l (par j)
  full i b : (∃ j, par j = i ∧ bit (m j) = b) ↔ (b = false ∨ two (l i) = true)

/-- Join occupancy rule. `κ` labels the individual surviving wires
(edges); they each have one parent, and can land in colocated pairs.
Each input lane has an assigned output lane and a tag (unique per
assigned output lane); none-tagged lanes are erased. Used again with same-site. -/
structure Join (l : ι → L) (m : κ → M) (par : κ → ι) where
  key : L → M
  tag : L → Option Bool
  tags : OnePer key tag
  lane j : key (l (par j)) = m j
  inj : Function.Injective par
  live i : i ∈ range par ↔ tag (l i) ≠ none

variable {par : κ → ι}

def Fork.reverse (F : Fork l m par) : Join m (l ∘ par) id where
  key := F.key
  tag := some ∘ F.bit
  tags _ _ e f := F.tags e (Option.some.inj f)
  lane := F.lane
  inj := Function.injective_id
  live _ := by simp

namespace Join

def side : Option Bool → Dock
  | some false => .left
  | some true => .right
  | none => .erase

private theorem keeps (a : Option Bool) (d : Dock) :
    d ∈ (side a).keeps ↔ a ≠ none ∧ d = side a := by
  rcases a with _ | (_ | _) <;> simp [side, Dock.keeps]

private theorem gap [Cash p] {a b : Option Bool} (hne : a ≠ b) :
    p.N / 10 ≤ dist ((side a).offset p.N) ((side b).offset p.N) := by
  have hp : 0 ≤ p.N := by pay
  refine le_trans ?_ (PiLp.dist_apply_le _ _ 0)
  rw [Real.dist_eq, le_abs]
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    simp [side, Dock.offset] at hne ⊢ <;>
    first | left; tiny_linarith only [hp] | right; tiny_linarith only [hp]

/-- Sending along join edges with gains. Erasures use the same chart. -/
theorem build [Fintype ι] [Fintype κ] [Fintype L]
    [Cash p] (J : Join l m par)
    (D : Parts p r R k) (h : Tray p R s l)
    (hs : ∀ j, s (par j) = t j)
    (hu : Dry p u) (hv : Spacious p v)
    {f : L → ℝ} (hf : ∀ i, |f i| ≤ 8) (T : Clock p r) :
    Build p r T 3 (atLane p s l u) (atLane p t m v)
      (broadcast p k par (f ∘ l ∘ par)) := by
  -- Each output lane anchors up to three donor docks.
  let d := side ∘ J.tag
  let donor a := v (J.key a) + (d a).offset p.N
  have hd : Layout p donor :=
    hv.expand (fun _ => dock_small _) (fun _ _ hab he => gap (mt (J.tags he) hab))

  have ports : WashPorts p p.N (atLane p s l donor) (atLane p t m v) (d ∘ l)
      par (d ∘ l ∘ par) := {
    anchor i := anchor h.toSiteGrid (fun a => hv.dry.sink (J.key a)) i _
    keep j := (keeps ..).mpr ⟨(J.live _).mp (mem_range_self j), rfl⟩
    unique i w hw := by
      obtain ⟨ha, rfl⟩ := (keeps ..).mp hw
      obtain ⟨j, rfl⟩ := (J.live i).mpr ha
      exact ⟨j, ⟨rfl, rfl⟩, fun _ hj => J.inj hj.1⟩
    output j := by
      simp [atLane, hs, donor, J.lane, smul_add, ← add_assoc] }

  choose z hz hg using fun i => D.tunable.covers (d i) _ (hf i)
  exact D.send (h.ready hu) (h.seated hd)
    (h.route hu.toLayout hd (fun i => abs_le.mpr (hz i)))
    ports (fun _ => hg _) T

end Join

namespace Fork

private def baseDock (two : Bool) : Dock :=
  if two then .rightFace else .center

private def arm (two bit : Bool) : Dock :=
  if bit then .leftFace else baseDock two

private theorem keep (two bit) :
    arm two bit ∈ (baseDock two).keeps ↔ bit = false ∨ two = true := by
  revert two bit; decide

private theorem covers (two) {d} (hd : d ∈ (baseDock two).keeps) : ∃ bit, arm two bit = d := by
  revert hd
  cases d <;> revert two <;> decide

private theorem arm_inj (two) : Function.Injective (arm two) := by
  intro a b
  revert two a b; decide

private theorem east_offset (two bit) (h : bit = false ∨ two = true) :
    (baseDock two).offset p.N - (arm two bit).offset p.N = east p bit := by
  cases bit
  · exact sub_self _
  obtain rfl := h.resolve_left (by decide)
  change (p.N / 2) • _ - (-p.N / 2) • _ = p.N • _
  rw [← sub_smul, neg_div, sub_neg_eq_add, add_halves]

variable (F : Fork l m par)

/-- Anchor donors at spacious lanes, get one or two branches at that
anchor / east neighbor. -/
private def branch (a : M) := arm (F.two (F.key a)) (F.bit a)

private def land (p : Cell) (u : L → R3) (a : M) :=
  u (F.key a) + east p (F.bit a)

private def give (p : Cell) (u : L → R3) (a : L) :=
  u a + (baseDock (F.two a)).offset p.N

private theorem ports [Cash p] {w : L → R3} (hw : Spacious p w)
    (h : SiteGrid p s) (hs : ∀ j, s (par j) = t j) (hone : OnePer t m) :
    WashPorts p p.N (atLane p s l (F.give p w)) (atLane p t m (F.land p w))
      (fun i => baseDock (F.two (l i))) par (F.branch ∘ m) := by
  have ok j := (F.full _ _).mp ⟨j, rfl, rfl⟩
  have br j : (F.branch ∘ m) j = arm (F.two (l (par j))) (F.bit (m j)) := by
    simp [branch, F.lane]
  exact {
    anchor i := anchor h hw.dry.sink i _
    keep j := by rw [br, keep]; exact ok j
    unique i d hd := by
      obtain ⟨bit, rfl⟩ := covers _ hd
      obtain ⟨j, rfl, rfl⟩ := (F.full i bit).mpr ((keep ..).mp hd)
      refine ⟨j, ⟨rfl, br j⟩, ?_⟩
      rintro k ⟨he, hb⟩
      rw [br, he] at hb
      exact hone (by rw [← hs, ← hs, he]) (F.tags (by rw [F.lane, F.lane, he]) (arm_inj _ hb))
    output j := by
      rw [atLane, atLane, land, give, hs, br, F.lane, add_sub_assoc, ← smul_sub,
        add_sub_assoc, east_offset _ _ (ok j)] }

end Fork

/-- Copy from parent with no change in the inks. -/
def duplicator (p : Cell) (k : WashKit) (par : κ → ι) : WireSpec ι κ where
  pre := Valid p (p.E ^ (1e-10 : ℝ))
  post x y := Effect p k.toRegister y (fun b j => x.ink b (par j))
    (fun j => x.read k.toRegister (par j)) (p.E ^ (-2.918 : ℝ))

private theorem duplicate [Cash p] (hr : k.toRegister.Good p.N) {g : κ → ℝ}
    (hg : ∀ i, g i ∈ Icc (1 / 2) 2) :
    ((broadcast p k par g).seq (broadcast p k id (fun i => (g i)⁻¹))).Refines
      (duplicator p k par) := by
  intro x hx
  change Valid .. at hx
  refine Contract.step (hx.mono (by pay) le_rfl (by pay)) fun y hy => ?_
  change Effect .. at hy
  refine ⟨hy.valid hr (by pay) ?_ ?_, fun _ hz => ?_⟩
  · intro i
    pay [(hg i).1, (hg i).2, hx.bound hr (par i)]
  · intro b i
    pay [hx.coeff b (par i)]
  · change Effect .. at hz
    refine hz.change hr hy.ink (fun i => ?_)
    have hg' : (g i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by pay [(hg i).1])
    rw [id_eq, Complex.ofReal_inv,
      ← inv_mul_cancel_left₀ hg' (x.read _ _), ← mul_sub]
    pay [(hg i).1, hy.read hr i]

/-- Fork to a pair pattern, then compensate both gains (this also allows
arbitrary final layout). -/
theorem Fork.build [Fintype ι] [Fintype κ] [Fintype L] [Fintype M]
    [Cash p] (F : Fork l m par)
    (D : Parts p r R k) (h : Tray p R s l) (h' : Tray p R t m)
    (hs : ∀ j, s (par j) = t j)
    (hu : Dry p u) (hv : Dry p v) (T : Clock p r) :
    Build p r T 6 (atLane p s l u) (atLane p t m v) (duplicator p k par) := by
  have wide := h.few.diagonal_wide
  have give : Layout p (F.give p (diagonal p L)) :=
    wide.expand (key := id) (fun _ => dock_small _) (fun _ _ hn he => (hn he).elim)
  have land := wide.pair F.tags

  let g a := k.boost (F.branch a) 0
  have hg a : g a ∈ Icc (1 / 2) 2 := D.tunable.zero _
  have first := D.send (h.ready hu) (h.seated give)
    (h.route hu.toLayout give (z := fun _ => 0) (by simp))
    (F.ports wide h.toSiteGrid hs h'.one) (g := g ∘ m) (fun _ => rfl) T
  refine (first.seq (D.tune (h'.ready land) (h'.ready hv) ?_ ?_ _)).verify
    (duplicate D.reg (fun j => hg (m j)))
  · intro j
    change |(g (m j))⁻¹| ≤ _
    pay [(hg (m j)).1]
  · intro f hf
    exact h'.route land.toLayout hv.toLayout (z := fun a => f (g a)⁻¹) (fun _ => hf _)

end VorticityPreparation.LocalizedVorticity.Gate

end

end OAI.MathematicalPhysics.NavierStokes
