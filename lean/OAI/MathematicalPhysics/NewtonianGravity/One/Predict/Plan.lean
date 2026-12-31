module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Spec
import OAI.MathematicalPhysics.NewtonianGravity.NC.List

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Predict

open Set Filter NC
open Three (Dim Knobs Header Setting)

/-! ## Design and clock -/

/-- Fixed design for prediction with model `M`. -/
structure Design (D : Dim) (r : ℕ) where
  M : Model D r
  m : Mass D.Body
  t : Theme r
  J : ℕ
  k : Knobs
  m_pos : m.Pos
  m_total : m.total = 1
  step : 0 < t.l
  slow : k.A ≤ 1 / 100
  valid : M.Valid m t J k
  δ : ℝ
  δ_pos : 0 < δ
  playable : M.Playable m t J δ
  C : ℝ
  ρ : ℝ
  C₀ : ℝ
  ρ₀ : ℝ
  C_pos : 0 < C
  ρ_mem : ρ ∈ Ioo 0 1
  C₀_pos : 0 < C₀
  ρ₀_mem : ρ₀ ∈ Ioo 0 1
  bounds : ∀ᶠ w in songs t J, M.Bounds w m k δ C ρ C₀ ρ₀

variable {D : Dim} {r : ℕ} (d : Design D r)

abbrev Design.A : ℝ := d.k.A

lemma Design.A_pos : 0 < d.A := d.k.lo_pos _

namespace Design

structure Enough (H : ℕ) : Prop where
  pos : 0 < H
  tiny : (H : ℝ)⁻¹ ≤ d.A / 10 ^ 6
  decay : d.ρ ≤ 2 ^ (-100 * (H : ℝ)⁻¹ * d.t.l)
  center : d.ρ₀ ≤ 2 ^ (-100 * (H : ℝ)⁻¹ * d.t.l)

lemma clock_exists : ∃ H, d.Enough H := by
  have lim : Tendsto (fun H : ℕ => (H : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have tiny := lim.eventually (ge_mem_nhds (div_pos d.A_pos
    (show 0 < (10 : ℝ) ^ 6 from by positivity)))
  have dec : Tendsto (fun H : ℕ => (2 : ℝ) ^ (-100 * (H : ℝ)⁻¹ * d.t.l)) atTop (nhds 1) := by
    simpa only [Real.rpow_def_of_pos zero_lt_two, mul_zero, zero_mul, Real.exp_zero] using
      (((lim.const_mul (-100)).mul_const (d.t.l : ℝ)).const_mul (Real.log 2)).rexp
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_gt_atTop 0, tiny,
    dec.eventually (le_mem_nhds d.ρ_mem.2), dec.eventually (le_mem_nhds d.ρ₀_mem.2)] with H h t f g
  exact ⟨h, t, f, g⟩

/-- Iteration and truncation budget factor, fixed at this design. -/
def H : ℕ := d.clock_exists.choose

lemma enough : d.Enough d.H := d.clock_exists.choose_spec

end Design

/-- Physical instance plus dither. -/
structure World (d : Design D r) where
  song : Song r
  prog : ℕ
  ζ : ℝ

def Design.worlds : Filter (World d) :=
  (songs d.t d.J).bind fun w =>
    (principal {p : ℕ × ℝ | p.1 ≤ w.c}).map fun p => ⟨w, p.1, p.2⟩

lemma Design.eventually_worlds (F : World d → Prop) :
    (∀ᶠ x in d.worlds, F x) ↔
    ∀ᶠ w in songs d.t d.J, ∀ g ≤ w.c, ∀ ζ, F ⟨w, g, ζ⟩ := by
  constructor
  · intro h; filter_upwards [show ∀ᶠ w in songs d.t d.J,
      ∀ p : ℕ × ℝ, p.1 ≤ w.c → F ⟨w, p.1, p.2⟩ from h]
    exact fun _ h g le ζ => h (g, ζ) le
  · intro h
    exact h.mono (q := fun w => ∀ p : ℕ × ℝ, p.1 ≤ w.c → F ⟨w, p.1, p.2⟩)
      fun _ h p hp => h p.1 hp p.2

attribute [irreducible] Design.worlds

lemma Design.tendsto_song : Tendsto World.song d.worlds (songs d.t d.J) :=
  fun _ hs => (d.eventually_worlds _).mpr (mem_of_superset hs fun _ h _ _ _ => h)

lemma Design.eventually_prog : ∀ᶠ x in d.worlds, x.prog ≤ x.song.c :=
  (d.eventually_worlds _).mpr (Eventually.of_forall fun _ _ h _ => h)

lemma Design.tendsto_worlds {α : Type} {l : Filter α} {x : α → World d}
    (s : Tendsto (fun a => (x a).song) l (songs d.t d.J))
    (p : ∀ᶠ a in l, (x a).prog ≤ (x a).song.c) :
    Tendsto x l d.worlds := by
  intro U h
  change ∀ᶠ a in l, x a ∈ U
  exact ((s.eventually ((d.eventually_worlds _).mp h)).and p).mono fun a h =>
    h.1 (x a).prog h.2 (x a).ζ

/-! ## Floors, seed and data access -/

variable {d}

namespace World
variable (x : World d)

abbrev n₀ := x.song.n 0

/-- Floor budgets through here are merged into a single floor vector,
independent of the dither. -/
def vault := 10 ^ 9 * x.n₀

/-- Bits of precision for masses at floor budget `s`. -/
def bits (s : ℕ) := 200 * max x.vault s

def raw (s : ℕ) (i : D.Body) : ℝ := 2 ^ x.bits s * d.m i

/-- Select shift (0 or 1/2) keeping at least 1/4 away from integer thresholds. -/
def seedBit (t : ℝ) : Bool :=
  decide (Int.fract t < 1 / 4 ∨ 3 / 4 < Int.fract t)

def mask (i : D.Body) : Bool := seedBit (x.raw 0 i)

/-- Put in headers. -/
def seed : ℕ := code (List.ofFn x.mask)

def halfShift (b : Bool) : ℝ := bif b then 1 / 2 else 0

/-- Threshold for dithering one floor entry. -/
def line (s : ℕ) (i : D.Body) : ℝ := 80 * (1 / 2 - Int.fract (x.raw s i))

def floors (s : ℕ) (i : D.Body) : ℤ :=
  if s ≤ x.vault then ⌊x.raw 0 i + halfShift (x.mask i)⌋
  else ⌊x.raw s i⌋ + if x.line s i ≤ x.ζ then 1 else 0

def mass (s : ℕ) : Mass D.Body :=
  fun i => (x.floors s i : ℝ) / 2 ^ x.bits s

/-- Dither thresholds needed for the whole neighborhood. -/
def cuts (i : ℤ) : Finset ℝ :=
  ((Finset.Ioc x.vault (10 ^ 8 * x.song.n i)) ×ˢ Finset.univ).image fun p => x.line p.1 p.2

/-- Prefix of floor data. -/
def store (s : ℕ) : List (List ℤ) :=
  (List.range (s + 1)).map fun q => List.ofFn (x.floors q)

/-- Discrete data needed with funds `s`. -/
def bundle (s : ℕ) :=
  (x.prog, x.song.c, x.seed, x.song.take (8 * d.H * s), x.store (5000 * s))

end World

/-- Computation context paying all data through the given funds. -/
structure Stock {α : Type} (m : Mode) (C : Ctx α) (x : α → World d) (s : α → ℕ) : Prop where
  late : Tendsto x C.l d.worlds
  poly : C.Poly s
  funds : Runs m C s
  data : Runs m C (fun a => (x a).bundle (s a))
  rich : ∀ᶠ a in C.l, (x a).n₀ ≤ s a

/-! ## Oracles -/

/-- A trial array of yaw commands (reduced modulo yaw modulus in use). -/
abbrev Trial := ℤ → ℕ

namespace World
variable (x : World d)

def header (i : ℤ) := d.M.header x.song i x.prog x.seed

/-- Low budget at an encounter. -/
def low (i : ℤ) := d.k.yawBits (x.song.n i)

def setting (i : ℤ) (yaw : ℕ) : Setting D :=
  let m := d.M.ratios x.song i (x.mass (x.low i))
  let bits := d.k.massBits (x.song.n i)
  { head := x.header i
    m0 := ⌊2 ^ bits * m.1⌋₊
    m1 := ⌊2 ^ bits * m.2⌋₊
    yaw := yaw % 2 ^ x.low i }

/-- Native placements at trial `y`. -/
def full (y : Trial) (i : ℤ) : Wide D :=
  d.M.place x.song i (x.setting i (y i))

/-- Placements at a budget-limited call. -/
def wide (s : ℕ) (y : Trial) (i : ℤ) : Wide D :=
  if x.low i ≤ 1000 * s then x.full y i
  else (d.M.rule (d.M.site x.song i)).coarse (x.song.n i) (x.header i)

/-- Basic half oracle at budget `s`: use `H*s` steps and `H` iterations. -/
def basic (s : ℕ) (y : Trial) (p : Duo) (a : Side) : ℕ → Duo :=
  Green.approx (d.M.U x.song a)
    (d.M.increments x.song (x.mass s) (x.wide s y) p a) (d.H * s) d.H

def ask (s : ℕ) (y : Trial) (p : Duo) (e : Edge) : Duo :=
  x.basic s y p e.side (e.i + 1)

def discrepancy (y : Trial) (p : Duo) : Duo :=
  d.M.center x.song (x.mass x.n₀, p, fun a => x.basic x.n₀ y p a 0)

/-- Pose oracle. -/
def pose (y : Trial) : Duo :=
  Tri.approx (x.discrepancy y) d.H

def yawBudget (i : ℤ) := max x.n₀ (x.low i)

/-- Yaw oracle. -/
def yaw (y : Trial) (p : Duo) (i : ℤ) : ℝ :=
  let s := x.yawBudget i
  d.M.yaw x.song (x.mass s) (x.wide s y) p (x.ask s y p) i

end World

/-! ## Instructions for using the oracles -/

/-- Number of early stages. -/
def Design.stages (d : Design D r) := ⌈300 / d.A⌉₊

namespace World
variable (x : World d)

def stage (i : ℤ) : ℕ := (100 * x.song.n i) / x.n₀

/-- Command `z` approximates yaw `θ`. -/
def Points (i : ℤ) (z : ℕ) (θ : ℝ) : Prop :=
  ∃ j : ℤ, |θ - 2 * Real.pi * ((x.setting i z).turns d.k (x.song.n i) + j)| ≤
    16 / 2 ^ x.low i

def Agrees (j : ℕ) (y y' : Trial) : Prop :=
  ∀ i, x.stage i < j → y i = y' i

/-- Early-stage invariant: through the finished stages, the commands
approximate the oracle at some trial array (respecting strictly earlier
stages). -/
def Early (j : ℕ) (y : Trial) : Prop :=
  ∀ i, x.stage i < j → ∃ y',
    x.Agrees (x.stage i) y y' ∧ x.Points i (y i) (x.yaw y' (x.pose y') i)

def high (e : Edge) : ℕ := x.song.n e.near

/-- Instructions obeyed by a final pose, yaw command array and flight states. -/
structure Follows (p : Duo) (y : Trial) (far : Edge → Duo) : Prop where
  early : x.Early d.stages y
  box : ‖p‖ ≤ 1
  freeze : ∃ y', x.Agrees d.stages y y' ∧
    ‖p - x.pose y'‖ ≤ ((2 : ℝ) ^ (10 * x.n₀))⁻¹
  tail (i) : d.stages ≤ x.stage i → ∃ y', x.Points i (y i) (x.yaw y' p i)
  far (e) : ‖far e - x.ask (x.high e) y p e‖ ≤ ((2 : ℝ) ^ (10 * x.high e))⁻¹

/-- Funds needed for an encounter. -/
def cost (i : ℤ) := 1000 * x.song.n i

end World

/-- Specific choices (by some algorithms). -/
structure Plan (d : Design D r) where
  pose : World d → RWord
  yaw : World d → Trial
  far : World d → Edge → RWord

namespace Plan
variable (P : Plan d)

/-- Stamp for one encounter. -/
def stamp (x : World d) (i : ℤ) : Stamp D :=
  (x.setting i (P.yaw x i), P.far x (edge i))

def cast : Predictor D r := fun w g =>
  let x₀ : World d := ⟨w, g, 0⟩
  { poseWord := P.pose x₀
    seed := x₀.seed
    cuts := x₀.cuts
    stamp := fun i ζ => P.stamp ⟨w, g, ζ⟩ i }

/-- We will first build a plan satisfying just this, then derive the final
predictor specification. -/
structure Feasible : Prop where
  follows : ∀ᶠ x in d.worlds, x.Follows (unpose (P.pose x)) (P.yaw x)
    (fun e => unword Duo (P.far x e))
  pose {α : Type} {C : Ctx α} {x : α → World d} :
    Stock .nc C x (fun a => (x a).n₀) → Runs .nc C (fun a => P.pose (x a))
  stamp {α : Type} {C : Ctx α} {x : α → World d} {i : α → ℤ} :
    Stock .nc C x (fun a => (x a).cost (i a)) → Runs .nc C i →
    Runs .nc C (fun a => P.stamp (x a) (i a))

end Plan

/-! ## Elementary properties of plan components -/

namespace World
variable (x : World d)

lemma zero : x.n₀ = x.song.l * x.song.c := rfl

lemma depth_mono {i j : ℤ} (h : i.natAbs ≤ j.natAbs) : x.song.n i ≤ x.song.n j :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)

lemma n₀_le (i : ℤ) : x.n₀ ≤ x.song.n i := x.depth_mono (Nat.zero_le _)

/-- True when the theme is correct (and throughout actual uses). -/
lemma fit_depth (step : 1 ≤ x.song.l) (i : ℤ) : x.song.c + i.natAbs ≤ x.song.n i :=
  Nat.le_mul_of_pos_left _ step

lemma high_le {e : Edge} (s : Side) : x.high e ≤ x.song.n (e.enc s) :=
  x.depth_mono (e.natAbs_near.le.trans (e.le_natAbs_enc s))

end World

namespace Design
variable (d)

lemma theme : ∀ᶠ x in d.worlds, x.song.toTheme = d.t :=
  d.tendsto_song.eventually
    ((eventually_songs ..).mpr (Eventually.of_forall fun _ _ h => h.1))

lemma step_eq : ∀ᶠ x in d.worlds, x.song.l = d.t.l :=
  d.theme.mono fun _ h => congrArg Theme.l h

lemma step_pos : ∀ᶠ x in d.worlds, 1 ≤ x.song.l :=
  d.step_eq.mono fun _ h => h.symm ▸ d.step

lemma tends_c : Tendsto (fun x => x.song.c) d.worlds atTop := by
  intro U h
  exact d.tendsto_song.eventually
    ((eventually_songs _ _ (fun w => w.c ∈ U)).mpr
      ((show ∀ᶠ c in atTop, c ∈ U from h).mono fun _ h _ h' => h'.2.2.symm ▸ h))

lemma tends_n₀ : Tendsto World.n₀ d.worlds atTop := by
  refine tendsto_atTop_mono' _ ?_ d.tends_c
  exact d.step_pos.mono fun x h => x.fit_depth h 0

private lemma index_size {L n : ℕ} {i : ℤ} (hi : i.natAbs ≤ n)
    (h : n.size ≤ L) : (code i).size ≤ L + 1 := by
  have lt := Nat.size_le.mp h
  rw [Nat.size_le, Nat.pow_succ']
  have : code i ≤ 2 * i.natAbs := by
    cases i with
    | ofNat => exact le_rfl
    | negSucc a => exact Nat.le_succ _
  exact this.trans_lt (Nat.mul_lt_mul_of_pos_left (hi.trans_lt lt) (by decide))

private lemma tag_size {α : Type} [Encode α] {c L : ℕ} {i : ℤ} {x : α} {m : List Bool}
    (big : 48 ≤ L) (hc : c.size ≤ L) (hi : (code i).size ≤ L + 1)
    (hx : (code x).size ≤ L) (hm : m.length ≤ 6 * L) :
    (code (m, c, i, x)).size ≤ L ^ 2 := by
  have ms : (code m).size ≤ 2 * (m.length * (1 + 1)) :=
    size_code_list_le (by rintro (_|_) _ <;> decide)
  have h (x y : ℕ) : (weave x y).size ≤ 2 * max x.size y.size := size_weave ..
  have hi' := h (code i) (code x)
  have hc' := h c (weave (code i) (code x))
  rw [sq]
  refine le_trans ?_ (Nat.mul_le_mul_right _ big)
  refine (h (code m) (weave c (weave (code i) (code x)))).trans ?_
  omega

lemma headers : ∀ᶠ x in d.worlds, ∀ i, (x.header i).Fits (x.song.n i) := by
  obtain ⟨hops, hints⟩ := d.valid.hint
  have tail : ∀ᶠ x in d.worlds, ∀ (s : Option D.Ext) (m : D.Body → Bool) (h : Fin (hops + 1)),
      (code (code (List.ofFn m), s, h.val)) ≤ x.song.c ∧ d.M.microcode s ≤ x.song.c :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      (tendsto_atTop.mp d.tends_c _).and (tendsto_atTop.mp d.tends_c _)
  filter_upwards [d.step_pos, d.eventually_prog, d.tendsto_song.eventually hints,
    tendsto_atTop.mp d.tends_c (2 ^ 48), tail] with x step prog hint big tail
  intro i
  let L := (x.song.n i + 2).size
  have fit := (x.fit_depth step i).trans (Nat.le_add_right _ 2)
  have hc : x.song.c.size ≤ L := Nat.size_le_size ((Nat.le_add_right ..).trans fit)
  have lo := (Nat.lt_size.mpr big).trans_le hc
  have enough : x.song.c.size ≤ Header.width (x.song.n i) := hc.trans <| by
    change L ≤ L ^ 2
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_le _ |>.trans_lt lo)
  obtain ⟨tag, micro⟩ := tail (d.M.site x.song i) x.mask
    ⟨_, Nat.lt_succ_iff.mpr (hint i)⟩
  exact {
    prog := (Nat.size_le_size prog).trans enough
    microcode := (Nat.size_le_size micro).trans enough
    tag := tag_size lo.le hc (index_size ((Nat.le_add_left ..).trans fit) le_rfl)
      ((Nat.size_le_size tag).trans hc) <| by
        refine (List.length_take_le ..).trans (Nat.mul_le_mul_left 6 (Nat.size_le_size ?_))
        exact (Nat.add_le_add (Nat.le_add_left ..) (by decide : 1 ≤ 2)).trans
          (Nat.add_le_add_right (x.fit_depth step i) _)
  }

lemma counts : ∀ᶠ x in d.worlds, ∀ i, (x.cuts i).card ≤ (x.song.n i) ^ 2 := by
  filter_upwards [tendsto_atTop.mp d.tends_n₀ (10 ^ 8 * Fintype.card D.Body)] with x h
  intro i
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Nat.card_Ioc, Finset.card_univ, sq]
  apply (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (h.trans (x.n₀_le i))

end Design

namespace World
variable (x : World d)

lemma cuts_zero : x.cuts 0 = ∅ := by
  have le : 10 ^ 8 * x.song.n 0 ≤ x.vault := Nat.mul_le_mul_right _ (by decide)
  rw [cuts, Finset.Ioc_eq_empty_of_le le, Finset.empty_product, Finset.image_empty]

lemma line_mem {i : ℤ} {s : ℕ} {j : D.Body}
    (hs : x.vault < s) (le : s ≤ 10 ^ 8 * x.song.n i) :
    x.line s j ∈ x.cuts i :=
  Finset.mem_image.mpr ⟨(s, j), Finset.mem_product.mpr
    ⟨Finset.mem_Ioc.mpr ⟨hs, le⟩, Finset.mem_univ _⟩, rfl⟩

def reset (ζ' : ℝ) : World d := { x with ζ := ζ' }

lemma floors_reset {i : ℤ} {s : ℕ} {ζ' : ℝ}
    (le : s ≤ 10 ^ 8 * x.song.n i)
    (cellEq : cell (x.cuts i) x.ζ = cell (x.cuts i) ζ') :
    x.floors s = (x.reset ζ').floors s := by
  funext j
  rw [floors, floors]
  refine if_ctx_congr Iff.rfl (fun _ => rfl) (fun hs => congrArg₂ _ rfl ?_)
  exact if_congr (cell_eq_iff.mp cellEq _ (x.line_mem (lt_of_not_ge hs) le)) rfl rfl

lemma bundle_reset {i : ℤ} {s : ℕ} {ζ' : ℝ}
    (le : 5000 * s ≤ 10 ^ 8 * x.song.n i)
    (cellEq : cell (x.cuts i) x.ζ = cell (x.cuts i) ζ') :
    x.bundle s = (x.reset ζ').bundle s := by
  have store : x.store (5000 * s) = (x.reset ζ').store (5000 * s) :=
    List.map_congr_left fun q h => congrArg List.ofFn
      (x.floors_reset ((Nat.lt_succ_iff.mp (List.mem_range.mp h)).trans le) cellEq)
  rw [bundle, bundle, store]
  rfl

lemma bundle_center (ζ' : ℝ) : x.bundle x.n₀ = (x.reset ζ').bundle x.n₀ :=
  x.bundle_reset (i := 0) (Nat.mul_le_mul_right _ (by decide)) (by rw [cuts_zero]; rfl)

lemma n_neighbor (h : 8 ≤ x.song.c) {i j : ℤ} (near : (i - j).natAbs ≤ 8) :
    x.song.n j ≤ 2 * x.song.n i := by
  rw [two_mul, Song.n, Song.n, ← Nat.mul_add]
  refine Nat.mul_le_mul_left _ ?_
  rw [Song.h, Song.h]; omega

lemma paid_neighbor (h : 8 ≤ x.song.c) {i j : ℤ} (near : (i - j).natAbs ≤ 8) :
    5000 * x.cost j ≤ 10 ^ 8 * x.song.n i := by
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (x.n_neighbor h near))).trans ?_
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

lemma raw_zero {s : ℕ} (hs : s ≤ x.vault) (j : D.Body) :
    x.raw s j = x.raw 0 j := by
  rw [raw, raw, bits, bits, max_eq_left hs, max_eq_left (Nat.zero_le _)]

private lemma halfShift_range (b : Bool) : 0 ≤ halfShift b ∧ halfShift b ≤ 1 := by
  cases b
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(half_pos one_pos).le, (half_lt_self one_pos).le⟩

lemma floor_error (s : ℕ) (j : D.Body) :
    |(x.floors s j : ℝ) - x.raw s j| ≤ 1 := by
  rw [floors, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  split
  · rename_i hs
    obtain ⟨a, b⟩ := halfShift_range (x.mask j)
    rw [x.raw_zero hs]
    exact ⟨(Int.floor_le _).trans (add_le_add_right b _),
      (le_add_of_nonneg_right a).trans (Int.lt_floor_add_one _).le⟩
  · split
    · rw [Int.cast_add, Int.cast_one]
      exact ⟨add_le_add_left (Int.floor_le _) _,
        (Int.lt_floor_add_one _).le.trans (le_add_of_nonneg_right zero_le_one)⟩
    · rw [add_zero]
      exact ⟨(Int.floor_le _).trans (le_add_of_nonneg_right zero_le_one),
        (Int.lt_floor_add_one _).le⟩

lemma mass_error (s : ℕ) :
    ‖x.mass s - d.m‖ ≤ ((2 : ℝ) ^ x.bits s)⁻¹ := by
  have p := pow_pos (zero_lt_two' ℝ) (x.bits s)
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr p.le)).mpr fun j => ?_
  rw [Pi.sub_apply, mass, Real.norm_eq_abs, div_sub' p.ne', abs_div, abs_of_pos p, ← one_div]
  exact div_le_div_of_nonneg_right (x.floor_error ..) p.le

end World

/-! ## Constructing roundings -/

lemma unpose_box (a : RWord) : ‖unpose a‖ ≤ 1 :=
  max_le (Tri.abs_clamp _) (Tri.abs_clamp _)

lemma unpose_error (a : RWord) {x : Duo} (hx : ‖x‖ ≤ 1) :
    ‖unpose a - x‖ ≤ dist x (unword Duo a) := by
  rw [dist_comm, dist_eq_norm]
  obtain ⟨p, q⟩ := max_le_iff.mp hx
  have cl (u v : ℝ) (hv : |v| ≤ 1) : |Tri.clamp u - v| ≤ |u - v| := by
    have := Tri.clamp_lip u v
    rwa [Tri.clamp_eq hv] at this
  exact max_le_max (cl _ _ p) (cl _ _ q)

namespace World

private lemma code_mod (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (((z % (n : ℤ)).toNat % n : ℕ) : ℝ) + n * (↑(z / (n : ℤ)) : ℝ) = z := by
  have p : 0 < (n : ℤ) := Int.natCast_pos.mpr hn
  have h := Int.emod_nonneg z p.ne'
  rw [Nat.mod_eq_of_lt ((Int.toNat_lt h).mpr (Int.emod_lt_of_pos _ p))]
  have e : ((z % (n : ℤ)).toNat : ℤ) + n * (z / (n : ℤ)) = z := by
    rw [Int.toNat_of_nonneg h, Int.emod_add_mul_ediv]
  exact_mod_cast e

open Real in
lemma round_yaw (x : World d) (i : ℤ) (θ : ℝ) (z : ℤ)
    (h : |θ * 2 ^ x.low i / (2 * π) - z| ≤ 2) :
    x.Points i (z % ((2 ^ x.low i : ℕ) : ℤ)).toNat θ := by
  let k := 2 ^ x.low i
  let j := z / (k : ℤ)
  refine ⟨j, ?_⟩
  let K : ℝ := 2 ^ x.low i
  have p : 0 < K := pow_pos zero_lt_two _
  change |θ - 2 * π * (↑((z % (k : ℤ)).toNat % k) / K + j)| ≤ 16 / K
  have eq := code_mod z k (Nat.two_pow_pos _)
  have cast : (k : ℝ) = K := by simp only [k, K, Nat.cast_pow, Nat.cast_ofNat]
  rw [cast] at eq
  rw [div_add' _ _ _ p.ne', mul_comm (j : ℝ), eq]
  have pp := mul_pos zero_lt_two pi_pos
  rw [← mul_div_assoc, sub_div' p.ne', abs_div, abs_of_pos p]
  refine div_le_div_of_nonneg_right ?_ p.le
  rw [div_sub' pp.ne', abs_div, abs_of_pos pp, div_le_iff₀ pp] at h
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pi_le_four zero_le_two)
    zero_le_two).trans (by norm_num)

variable {x : World d} {y : Trial} {j : ℕ}

lemma Early.of_agrees (h : x.Early j y) {z} (eq : x.Agrees j z y) :
    x.Early j z := by
  intro i hi
  obtain ⟨y', a, h⟩ := h i hi
  refine ⟨y', fun k hk => (eq k (hk.trans hi)).trans (a k hk), ?_⟩
  rwa [eq i hi]

lemma Early.succ (h : x.Early j y) {z} (eq : x.Agrees j z y)
    (next : ∀ i, x.stage i = j → x.Points i (z i) (x.yaw y (x.pose y) i)) :
    x.Early (j + 1) z := by
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e | e
  · exact ⟨y, e.symm ▸ eq, next _ e⟩
  · exact h.of_agrees eq _ e

end World
end OAI.MathematicalPhysics.NewtonianGravity.One.Predict
