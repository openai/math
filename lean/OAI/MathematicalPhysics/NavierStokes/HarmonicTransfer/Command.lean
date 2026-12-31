module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Sail
public import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active

/-!
# The command during the turn stretches

Use slot time, only reparameterizing the programs chosen sector by
sector. This gives the Tip stage's contribution to the command in
Paper II (A17, A5). Its amplitudes, rates and variation are read
directly at each time; the pulse gluing lemma takes care of seams and
regularity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Placing command pulses on consecutive intervals -/

namespace HarmonicTransfer.TwoRegionControl

open Analysis.AsymptoticField Set Metric Filter Program
open scoped Topology FastCol

variable [Scale] {d : ℕ} {L : ℝ} {x y : 𝓡}

/-- A placed family of pulses. -/
structure Placed (T : Timeline) {d : ℕ} (f : Hyper ℕ → Wave d) (L : ℝ) : Prop where
  pos : 0 < L
  each : ∀ ⦃i⦄, i < T.n → Active (T.t i) (T.t (i + 1)) (f i) L
  ni : NearlyInternalOn (fun p : Hyper ℕ × 𝓡 => f p.1 p.2) (Iio T.n ×ˢ univ)

variable {T : Timeline} {i j : Hyper ℕ} {f : Hyper ℕ → Wave d}

private theorem unique (hi : i < T.n) (hj : j < T.n)
    (hx : x ∈ T.row i) (hy : x ∈ Ioo (T.t j) (T.t (j + 1))) : i = j := by
  have h := T.seg_row (Ioo_subset_Icc_self hy)
  rcases lt_trichotomy i j with g | g | g
  · exact False.elim (hy.1.ne' (T.seam g hj hx h).2)
  · exact g
  · obtain ⟨e, hx⟩ := T.seam g hi h hx
    exact False.elim (hy.2.ne (e ▸ hx))

namespace Placed

variable (h : Placed T f L)
include h

/-- Agreement on a whole ball despite neighboring segments: `supp_ball`
gives clearance for the individual pulses. -/
theorem agrees (hi : i < T.n) (hx : x ∈ T.row i) :
    EqOn (T.glue f) (f i) (ball x L⁻¹) := by
  intro y hy
  by_cases e : T.idx y = i
  · exact congrArg (fun j => f j y) e
  rw [(h.each hi).eq_zero (fun g => e (unique (T.idx_lt y) hi (T.row_idx y) g))]
  by_contra ne
  exact e (unique hi (T.idx_lt y) hx
    ((h.each (T.idx_lt y)).supp_ball ne (mem_ball_comm.mp hy))).symm

theorem near_seg (hi : i < T.n) (hy : y ∈ thicken L⁻¹ (T.seg i)) :
    T.glue f y = f i y := by
  obtain ⟨x, hx, hy⟩ := hy
  exact h.agrees hi (T.seg_row hx) (by rwa [mem_ball, dist_eq_norm])

theorem active : Active T.start T.stop (T.glue f) L where
  reg := by
    apply regular_of_rigOn_ball (inv_pos.mpr h.pos)
    · apply T.niOn_idx_row NearlyInternalOn.id (h.ni.mono (fun _ hp => ⟨hp.1, trivial⟩))
      rintro i hi _ _ rfl
      have g := Hyper.hsucc_le_iff.mp hi.le
      exact ((h.each g).after le_rfl).trans ((h.each hi).before le_rfl).symm
    intro x
    refine RigOn.congr ?_ (h.agrees (T.idx_lt x) (T.row_idx x)).symm
    have u := h.each (T.idx_lt x)
    exact rigOn_ball_of_cjet (inv_pos.mpr h.pos) (u.reg.mono (subset_univ _))
      (fun t _ => (u.jet t).mono_set (fun _ hv => mem_closedBall_zero_iff.mpr hv))
  jet x :=
    ((h.each (T.idx_lt x)).jet x).congr
      (mem_of_superset (ball_mem_nhds x (inv_pos.mpr h.pos))
        (h.agrees (T.idx_lt x) (T.row_idx x)))
  supp {x} hx := by
    have m := T.idx_lt x
    exact ((h.each m).widen (T.seg_subset m (T.left_mem m)).1
      (T.seg_subset m (T.right_mem m)).2).supp hx

end Placed

end HarmonicTransfer.TwoRegionControl

namespace HarmonicTransfer.Tip.SlotAssembly

open Analysis.AsymptoticField Set Program
open scoped FastCol

/-!
## Concatenating arrays for the tip stage

Traversal order is horizontal stretch, trim, vertical stretch, the
opposite of increasing slot time. Each has its own block of steps:
hyperfinite (positive), standard finite (positive), hyperfinite (positive).
Here are some elementary facts for putting these arrays on a single
indexing. `arrange` places them in *slot time* order.
-/

section Array

variable {α : Type} {m n i : Hyper ℕ}

def append (m : Hyper ℕ) (f g : Hyper ℕ → α) (i : Hyper ℕ) : α :=
  if i < m then f i else g (i - m)

def reverse (n : Hyper ℕ) (f : Hyper ℕ → α) (i : Hyper ℕ) : α :=
  f (n - (i + 1))

section
variable {k : ℕ} [NeZero k]

/-- Reading a standard index (junk beyond the end of the block). -/
def stdIndex (k : ℕ) [NeZero k] (i : Hyper ℕ) : Fin k :=
  Classical.epsilon fun j => i = Hyper.std j.val

def expand (f : Fin k → α) (i : Hyper ℕ) : α :=
  f (stdIndex k i)

theorem stdIndex_spec (h : i < Hyper.std k) : Hyper.std (stdIndex k i).val = i := by
  symm
  apply Classical.epsilon_spec (p := fun j : Fin k => i = Hyper.std j.val)
  obtain ⟨j, rfl⟩ := Hyper.std_of_le_std h.le
  exact ⟨⟨j, Hyper.std_nat_strictMono.lt_iff_lt.mp h⟩, rfl⟩

theorem expand_std (f : Fin k → α) (i : Fin k) :
    expand f (Hyper.std i.val) = f i :=
  congrArg f (Fin.ext (Hyper.std_nat_strictMono.injective
    (stdIndex_spec (Hyper.std_nat_strictMono i.isLt))))

end

/-- Total count. -/
def length (m : Hyper ℕ) (k : ℕ) (n : Hyper ℕ) := m + (Hyper.std k + n)

/-- Three blocks, reversed: the order of increasing slot time. -/
def arrange {k : ℕ} [NeZero k] (m n : Hyper ℕ)
    (a : Hyper ℕ → α) (b : Fin k → α) (c : Hyper ℕ → α) : Hyper ℕ → α :=
  reverse (length m k n)
    (append m a (append (Hyper.std k) (expand b) c))

theorem rev_lt (h : i < n) : n - (i + 1) < n :=
  tsub_lt_self (zero_le.trans_lt h) (Hyper.hsucc_pos _)

theorem rev_succ (h : i < n) : n - i = n - (i + 1) + 1 := by
  rw [← tsub_tsub, Hyper.hsucc_hpred (tsub_pos_of_lt h)]

variable {k : ℕ} [NeZero k]

theorem tail_lt (hi : i < m + n) (h : ¬ i < m) : i - m < n :=
  (tsub_lt_iff_left (not_lt.mp h)).mpr hi

/-- A read always chooses the same index, across layers of data and
across trials. -/
theorem arrange_cases (h : i < length m k n) :
    (∃ j < m, ∀ {β : Type} (a : Hyper ℕ → β) (b : Fin k → β) (c : Hyper ℕ → β),
      arrange m n a b c i = a j) ∨
    (∃ j, ∀ {β : Type} (a : Hyper ℕ → β) (b : Fin k → β) (c : Hyper ℕ → β),
      arrange m n a b c i = b j) ∨
    (∃ j < n, ∀ {β : Type} (a : Hyper ℕ → β) (b : Fin k → β) (c : Hyper ℕ → β),
      arrange m n a b c i = c j) := by
  let j := length m k n - (i + 1)
  by_cases h₁ : j < m
  · exact .inl ⟨_, h₁, fun _ _ _ => ite_eq_left h₁⟩
  right
  by_cases h₂ : j - m < Hyper.std k
  · left
    refine ⟨stdIndex k (j - m), fun _ _ _ => ?_⟩
    rw [arrange, reverse, append, ite_eq_right h₁, append, ite_eq_left h₂]
    rfl
  · right
    refine ⟨j - m - Hyper.std k, tail_lt (tail_lt (rev_lt h) h₁) h₂, fun _ _ _ => ?_⟩
    rw [arrange, reverse, append, ite_eq_right h₁, append, ite_eq_right h₂]

section NI

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- A nearly internal field read from an array. -/
def NIReads (n : Hyper ℕ) (a : Hyper ℕ → α) (S : Set X) (F : α → X → Y) :=
  NearlyInternalOn (fun p : Hyper ℕ × X => F (a p.1) p.2) (Iio n ×ˢ S)

variable {F : α → X → Y} {S : Set X} {a c : Hyper ℕ → α} {b : Fin k → α}

theorem niReads_append (h : Model.Germ Y)
    (ha : NIReads m a S F) (hc : NIReads n c S F) :
    NIReads (m + n) (append m a c) S F := by
  unfold NIReads at *
  apply (NearlyInternalOn.cut_lt NearlyInternalOn.id.fst (.const m)).split h
  · exact (ha.mono (fun _ hx => ⟨hx.2, hx.1.2⟩)).congr
      fun p hx => by rw [append, ite_eq_left hx.2]
  · have g : NearlyInternalOn (fun i => i - m) {i | i < m + n ∧ ¬ i < m} := by ni_hyper
    have f := hc.compLeft g (fun _ hi => tail_lt hi.1 hi.2)
    exact (f.mono (fun _ hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩)).congr
      fun p hx => by rw [append, ite_eq_right hx.2]

theorem niReads_reverse (ha : NIReads m a S F) :
    NIReads m (reverse m a) S F := by
  unfold NIReads at *
  refine ha.compLeft (g := fun i => m - (i + 1)) ?_ (fun _ hi => rev_lt hi)
  ni_hyper

theorem ni_stdIndex :
    letI := Model.discrete (Fin k)
    NearlyInternalOn (stdIndex k) (Iio (Hyper.std k)) := by
  let := Model.discrete (Fin k)
  refine ⟨fun _ j => Fin.ofNat k j, fun j i hi r => ?_⟩
  have he : Ev t, j t = (stdIndex k i).val :=
    Hyper.mk_eq.mp ((show Hyper.mk j = i from r).trans (stdIndex_spec hi).symm)
  exact he.mono fun t ht => by simp [ht]

theorem niReads_expand (h : Model.Germ Y) (hb : ∀ j, NearlyInternalOn (F (b j)) S) :
    NIReads (Hyper.std k) (expand b) S F := by
  let := Model.discrete (Fin k)
  refine NearlyInternalOn.discrete_cases (d := fun p => stdIndex k p.1) h
    ni_stdIndex.liftLeft (fun j => ?_)
  refine ((hb j).comp NearlyInternalOn.id.snd (fun _ hp => hp.1.2)).congr ?_
  intro p hp
  beta_reduce
  rw [expand, hp.2]

theorem niReads_arrange (h : Model.Germ Y)
    (ha : NIReads m a S F) (hb : ∀ j, NearlyInternalOn (F (b j)) S) (hc : NIReads n c S F) :
    NIReads (length m k n) (arrange m n a b c) S F :=
  niReads_reverse (niReads_append h ha (niReads_append h (niReads_expand h hb) hc))

end NI

section Chain

/-- Each step reads left and right data, consistent across seams.
Used for `n > 0`. -/
structure Chains {Z : Type} (n : Hyper ℕ) (a : Hyper ℕ → α)
    (L R : α → Z) (x y : Z) : Prop where
  start : L (a 0) = x
  stop : R (a (n - 1)) = y
  seam ⦃i : Hyper ℕ⦄ : i + 1 < n → R (a i) = L (a (i + 1))

variable {Z : Type} {L R : α → Z} {a c : Hyper ℕ → α} {x y z : Z}

theorem chains_reverse (h : Chains m a L R x y) :
    Chains m (reverse m a) R L y x where
  start := by rw [reverse, zero_add, h.stop]
  stop := by rw [reverse, tsub_eq_zero_of_le le_tsub_add, h.start]
  seam i hi := by
    have p := rev_lt ((Hyper.lt_hsucc i).trans hi)
    rw [reverse, reverse]
    rw [rev_succ hi] at p ⊢
    exact (h.seam p).symm

theorem chains_append (hm : 0 < m) (hn : 0 < n)
    (ha : Chains m a L R x y) (hc : Chains n c L R y z) :
    Chains (m + n) (append m a c) L R x z where
  start := by rw [append, ite_eq_left hm]; exact ha.start
  stop := by
    rw [append, add_tsub_assoc_of_le (Hyper.pos_one_le hn), ite_eq_right le_self_add.not_gt,
      add_tsub_cancel_left]
    exact hc.stop
  seam i hi := by
    rw [append, append]
    rcases lt_trichotomy (i + 1) m with h | h | h
    · rw [ite_eq_left h, ite_eq_left (Hyper.hsucc_le_iff.mp h.le)]
      exact ha.seam h
    · have e : i = m - 1 := by rw [← h, add_tsub_cancel_right]
      rw [ite_eq_left (Hyper.hsucc_le_iff.mp h.le), ite_eq_right h.ge.not_gt, h, tsub_self,
        e, ha.stop, hc.start]
    · have g := Hyper.lt_hsucc_iff.mp h
      have p := tail_lt hi h.not_gt
      rw [ite_eq_right g.not_gt, ite_eq_right h.not_gt]
      rw [← tsub_add_eq_add_tsub g] at p ⊢
      exact hc.seam p

end Chain

end Array

/-! ## Setting dates -/

scoped instance : NeZero numTiers := ⟨by norm_num [numTiers]⟩

section
variable [Scale]

/-- Slot-time calendar (increasing). -/
class Calendar where
  dates : Timeline

export Calendar (dates)

export Times (d norm_d)

def count [Layout] := length Layout.geo.h.n numTiers Layout.geo.v.n

/-- Each traversal has signed duration d. -/
class DatesOK [Params] [Calendar] [Layout] [Times] : Prop where
  n : dates.n = count
  start : dates.start = BufferedCylinder.tEnd
  stop : dates.stop = Slot.flip
  dur : ∀ ⦃i⦄, i < dates.n → dates.dur i = -d

theorem count_small [Params] [TurnPlan] [Layout] [LayoutOK] : count.Small :=
  LayoutOK.good.horizontal.small.add
    ((Hyper.small_std _).add LayoutOK.good.vertical.small)

theorem count_pos [Layout] : 0 < count := by
  have k := Hyper.std_nat_strictMono (NeZero.pos numTiers)
  exact k.trans_le (le_add_left le_self_add)

end

theorem chooseDates : WStep (LayoutOK) (Calendar Times : DatesOK) := by
  filter_upwards with p
  intros
  let g : Timeline.Grid :=
    ⟨count, count_small.poly, count_pos, BufferedCylinder.tEnd, Slot.flip, Slot.flip_gap.1⟩
  let cal : Calendar := ⟨g.line⟩
  have h : ‖-g.dur‖ = 1 := by
    change ‖-((Slot.flip - BufferedCylinder.tEnd) / count.colNat)‖ = _
    rw [norm_neg, norm_div, Slot.flip_gap.2, count_small.norm_colNat count_pos, div_one]
  let times : Times := ⟨-g.dur, h⟩
  exact ⟨cal, times, {
    n := rfl
    start := g.start
    stop := g.stop
    dur := fun _ hi => (g.duration hi).trans (neg_neg _).symm
  }⟩

section
variable [Scale] [Calendar]

/-- Normalized time within a traversal (increasing as slot time decreases). -/
def phase (i : Hyper ℕ) (t : 𝓡) := 1 - dates.phase i t

variable {i : Hyper ℕ}

theorem regular_phase (i : Hyper ℕ) : Regular (phase i) := by
  unfold phase Timeline.phase
  simp only [div_eq_mul_inv]
  fun_prop

theorem phase_left (i : Hyper ℕ) : phase i (dates.t i) = 1 := by
  rw [phase, dates.phase_left, sub_zero]

theorem phase_right (hi : i < dates.n) : phase i (dates.t (i + 1)) = 0 := by
  rw [phase, dates.phase_right hi, sub_self]

theorem phase_anti (hi : i < dates.n) : StrictAnti (phase i) :=
  fun _ _ h => sub_lt_sub_left
    (div_lt_div_of_pos_right (sub_lt_sub_right h _) (dates.dur_pos hi)) _

variable [Params] [Layout] [Times] [DatesOK]

theorem phase_affine (hi : i < dates.n) (t : 𝓡) :
    phase i t = phase i 0 + d⁻¹ * t := by
  unfold phase Timeline.phase
  rw [DatesOK.dur hi]
  ring

end

section
variable [Scale] [Times]

theorem norm_inv_d : ‖d⁻¹‖ = 1 := by rw [norm_inv, norm_d, inv_one]

theorem d_ne : d ≠ 0 := norm_pos_iff.mp (by rw [norm_d]; exact zero_lt_one)

end

section

variable [Scale] [Params] [Layout] [Times] [Calendar] [DatesOK] {i : Hyper ℕ}

theorem norm_dur (hi : i < dates.n) : ‖dates.dur i‖ = 1 := by
  rw [DatesOK.dur hi, norm_neg, norm_d]

theorem fits : dates.Fits Slot.tiny :=
  ⟨Real.exp_pos _, fun _ hi => by
    rw [norm_dur hi]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Params.B_pos _ _).le)⟩

private theorem jet_phase (hi : i < dates.n) (t : 𝓡) {r : ℝ} (hr : 0 ≤ r) :
    PositiveOrderJetBound {v | ‖v‖ ≤ r} (phase i) t {v | ‖v‖ ≤ r} := by
  rw [show phase i = fun u => d⁻¹ * u + phase i 0 from
    funext fun u => (phase_affine hi u).trans (add_comm ..)]
  refine PositiveOrderJetBound.scalar_affine _ _ (by simp [hr]) ?_
  intro v hv
  rwa [mem_ofPred, norm_mul, norm_inv_d, one_mul]

theorem thick_phase (hi : i < dates.n) (r : ℝ) :
    MapsTo (phase i) (thicken r (dates.seg i)) (thicken r (Icc 0 1)) := by
  intro x hx
  have e := dates.phase_thicken hi hx
  rw [norm_dur hi, div_one] at e
  obtain ⟨y, hy, w⟩ := e
  refine ⟨1 - y, ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩, ?_⟩
  rwa [phase, sub_sub_sub_cancel_left, norm_sub_rev]

end

section
variable [Scale] [Calendar]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

theorem ni_phase {S : Set X} {i : X → Hyper ℕ} {t : X → 𝓡}
    (hi : NearlyInternalOn i S) (ht : NearlyInternalOn t S) (h : ∀ x ∈ S, i x < dates.n) :
    NearlyInternalOn (fun x => phase (i x) (t x)) S :=
  (NearlyInternalOn.const 1).sub (dates.niOn_phase hi ht fun x => h x)

end

/-! ## Constructing the command -/

section
variable [Scale] [Params] [Layout]

def rate : Hyper ℕ → ℝ :=
  arrange Layout.geo.h.n Layout.geo.v.n
    (fun _ => 1) (fun i : Tier => PrescribedStep.trimRate (freq i)) (fun _ => 1)

variable [Routes]

/-- Trek for each traversal; the trim group consults the control. -/
def row (u : Ctrl) :=
  arrange Layout.geo.h.n Layout.geo.v.n Routes.horizontal u.trek Routes.vertical

variable [Calendar] [Times]

/-- The command on a single traversal, in instantaneous slot units. -/
def pulse (u : Ctrl) (i : Hyper ℕ) : Wave 2 :=
  fun t => d⁻¹ • (row u i).cmd (phase i t)

/-- Exact prescription for the Tip portion. -/
class Routed [Cmd] : Prop where
  wave (u : Ctrl) : Cmd.wave u = dates.glue (pulse u)

variable [DatesOK] [RoutesOK] {u v : Ctrl} {i : Hyper ℕ}

theorem suits (hi : i < dates.n) (hu : u.Good) :
    PrescribedStep.Suits (rate i) (row u i) := by
  rw [DatesOK.n] at hi
  rcases arrange_cases hi with ⟨j, hj, e⟩ | ⟨j, e⟩ | ⟨j, hj, e⟩ <;>
    rw [row, rate, e, e]
  · exact RoutesOK.horizontal.suits hj
  · exact (hu.trek j).toSuits
  · exact RoutesOK.vertical.suits hj

theorem tracks (hu : u.Good) : PrescribedStep.NITracks (Iio dates.n) (row u) := by
  rw [DatesOK.n]
  constructor
  · exact niReads_arrange (F := fun f : PrescribedStep => Function.uncurry f.p)
      .mv RoutesOK.horizontal.ni.ni_p
      (fun j => (hu.trek j).reg.ni) RoutesOK.vertical.ni.ni_p
  · exact niReads_arrange (F := PrescribedStep.cmd)
      .mv RoutesOK.horizontal.ni.ni_cmd
      (fun j => (hu.trek j).regular_cmd.ni) RoutesOK.vertical.ni.ni_cmd

theorem rig_pulse (hi : i < dates.n) (t : 𝓡) : RigOn (fun u => pulse u i t) {u | u.Good} := by
  intro u hd hu
  apply (Disc.const d⁻¹).smul
  rw [DatesOK.n] at hi
  rcases arrange_cases hi with ⟨j, _, e⟩ | ⟨j, e⟩ | ⟨j, _, e⟩ <;> simp only [row, e]
  · exact Disc.const _
  · exact (Ctrl.variation hu hd j).cmd _
  · exact Disc.const _

theorem variation (hi : i < dates.n) (hu : u.Good) (hv : v.Good) (t : 𝓡) :
    ‖pulse u i t - pulse v i t‖ ≤ de (-0.75) := by
  rw [pulse, pulse, ← smul_sub, norm_smul, norm_inv_d, one_mul]
  rw [DatesOK.n] at hi
  rcases arrange_cases hi with ⟨j, _, e⟩ | ⟨j, e⟩ | ⟨j, _, e⟩ <;>
    simp only [row, e, sub_self, norm_zero]
  · exact Real.exp_nonneg _
  · exact um_trans' ((hu.trek j).wave_small _) ((hv.trek j).wave_small _)
  · exact Real.exp_nonneg _

theorem placed (hu : u.Good) : TwoRegionControl.Placed dates (pulse u) (TwoRegionControl.e 212) where
  pos := Real.exp_pos _
  ni := (NearlyInternalOn.const d⁻¹).smul ((tracks hu).cmd NearlyInternalOn.id.fst
    (ni_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd (fun _ hx => hx.1)) (fun _ hx => hx.1))
  each i hi := {
    reg := (RegularOn.const d⁻¹).smul ((suits hi hu).regular_cmd.after (regular_phase i))
    supp := by
      intro t ht
      have hs : phase i t ∈ Ioo (0 : 𝓡) 1 := by
        by_contra g
        exact ht (by rw [pulse, (suits hi hu).quiet g, smul_zero])
      rw [← phase_right hi, ← phase_left i] at hs
      exact ⟨(phase_anti hi).lt_iff_gt.mp hs.2, (phase_anti hi).lt_iff_gt.mp hs.1⟩
    jet t := by
      have hj := (JetBound.const d⁻¹).smul
        (((suits hi hu).rate_cmd (phase i t)).comp (jet_phase hi t (Real.exp_nonneg _)))
      convert hj using 1
      · ext; simp [te, Ex.trim, TwoRegionControl.e, Real.exp_neg]
      · rfl
      · simp [norm_d, te, Ex.trim, TwoRegionControl.e]
  }

variable [Cmd] [Routed]

theorem wave_near [FarApart] (hu : u.Good) (hi : i < dates.n) {t : 𝓡}
    (ht : t ∈ thicken Slot.tiny (dates.seg i)) :
    Cmd.wave u t = pulse u i t := by
  rw [Routed.wave]
  refine (placed hu).near_seg hi (thicken_radius_mono ?_ ht)
  rw [Slot.tiny, TwoRegionControl.e, ← Real.exp_neg, Real.exp_le_exp]
  separate

end

theorem command [CtrlAPI] :
    WStep (FarApart DatesOK RoutesOK) (Cmd Routed : CmdLaw) := by
  filter_upwards with p
  intros
  let c : Cmd := ⟨fun u => dates.glue (pulse u)⟩
  exact ⟨c, ⟨fun _ => rfl⟩, {
    active := by
      intro u hu
      rw [show (0.37 : 𝓡) = BufferedCylinder.tEnd from rfl, ← DatesOK.start, ← DatesOK.stop]
      exact (placed hu).active
    near := by
      intro u hu t
      have hz : Ctrl.Good 0 := CtrlAPI.box.zero
      refine (variation (dates.idx_lt t) hu hz t).trans ?_
      rw [de, tolerance, ← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      separate
    rig t := rig_pulse (dates.idx_lt t) t
  }⟩

end HarmonicTransfer.Tip.SlotAssembly

end

end OAI.MathematicalPhysics.NavierStokes
