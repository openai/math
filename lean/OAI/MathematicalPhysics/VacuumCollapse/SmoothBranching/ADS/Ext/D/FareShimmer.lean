module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DFareBirth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Graph comparisons and exact propagation for a purse

The effective vacuum and Hamiltonian calculations are charged together,
though they may use different geometry. Here we show how the charges
of `Purse` and the width checks of the chamber will pay for reading and
comparing the two Hamiltonian reports as graphs. And we develop
the Hamiltonian side of the exact propagation check.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

namespace Shimmer

abbrev bed (g : MF) : Prize.BedFn K := fun x => (g x).map KC.re
abbrev raw (H : OH) : Plate.FullFn K := fun z => (H z).re
abbrev read (g : MF) (H : OH) : Plate.Fn K := Prize.read (bed g) (raw H)

theorem real_of_conj {z : KC} (h : conj z = z) : (z.re : KC) = z := by
  have e : -z.im = z.im := by simpa only [KC.conj_im] using congrArg KC.im h
  exact KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans (neg_eq_self.mp e).symm)

/-- Switching conventions for a quadratic. -/
theorem quad (g : MF) (x) (h : Healthy (bed g x))
    (real : ∀ i j, conj (g x i j) = g x i j) (p : K4) :
    Score.Q g (x,p) = (quadForm (bed g x) p : KC) := by
  let A := algebraMap K KC
  have e : A.mapMatrix (bed g x) = g x := Matrix.ext fun i j => real_of_conj (real i j)
  have inv : (g x)⁻¹ = A.mapMatrix (bed g x)⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [← e, ← map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_neg.ne), map_one])
  change Score.form ((g x)⁻¹) p = A (quadForm (bed g x) p)
  rw [inv]
  simp only [Score.form, quadForm, Matrix.mulVec, dotProduct, Finset.mul_sum,
    map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ _ => by
    rw [← mul_assoc, mul_comm _ (p j : KC)]
    rfl

theorem uniform_bed [RawTheory] {g : MF} {w} (h : UniformZ w g) : UniformZ w (bed g) := by
  refine RawTheory.uniform_matrix.mpr fun i j => ?_
  have e := RawTheory.uniform_matrix.mp h i j
  exact ⟨e.lifts.re, fun x _ hu hd => (e.hol x hu hd).re⟩

theorem healthy [Silo.Warden.LowTheory]
    {g v : MF} {x} (h : Healthy (bed v x)) (s : (g x).IsSymm)
    (e : High 0 (g x - v x)) : Healthy (bed g x) :=
  h.transfer (s.map _) (high_matrix_iff.mpr fun i j => by
    change High 0 ((g x i j).re - (v x i j).re)
    rw [← KC.sub_re]
    exact (high_matrix_iff.mp e i j).re)

/-- Preparing a Frame from complex data. -/
theorem frame [RawTheory] {u w r : ℝ} {g : MF} {H : OH}
    (pos : 0 < w) (pay : 100 * w ≤ r)
    (hg : ∀ x, Healthy (bed g x))
    (real : ∀ x i j, conj (g x i j) = g x i j)
    (body : UniformZ w g)
    (hol : ∀ z ∈ Plate.fullBand, Hol H (disc u z)) (uw : u ≤ w)
    (lifts : LiftsOn H Plate.fullBand)
    (price : ∀ z ∈ Plate.fullBand, Price r (H z - Score.Q g z)) :
    Prize.Frame w r (bed g) (raw H) where
  width_pos := pos
  pay := pay
  healthy := hg
  body := uniform_bed body
  hol z hz _ ha hd := (hol z hz ha (fun _ ht => disc_anti uw (hd ht))).re
  lifts := lifts.re
  price z hz := by
    rcases z with ⟨x,p⟩
    simpa only [raw, KC.sub_re, quad g x (hg x) (real x), KC.ofK_re] using
      (price (x,p) hz).re

section
variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
  {w r w' r' : ℝ} {g g' : MF} {H H' : OH} {z : Plate.Pt K}

theorem compare
    (h : Prize.Frame w r (bed g) (raw H))
    (h' : Prize.Frame w' r' (bed g') (raw H'))
    (hz : z ∈ Plate.band) (e : g' z.1 = g z.1)
    {p} (hp : ∀ t ∈ Plate.fullBand, t.1 = z.1 → Price p (H' t - H t)) :
    Price p (read g' H' z - read g H z) := by
  have eq : bed g' z.1 = bed g z.1 := congrArg (fun B : KM => B.map KC.re) e
  apply h.compare h' hz (by rw [eq, sub_self]; exact High.zero)
  let t := Plate.shell (read g H) z
  have a := (hp t (h.band_read hz) rfl).re
  rw [KC.sub_re, show (H t).re = 0 from h.zero hz, sub_zero] at a
  exact a

theorem exact
    (h : Prize.Frame w r (bed g) (raw H))
    (h' : Prize.Frame w' r' (bed g') (raw H'))
    (hz : z ∈ Plate.band) (e : g' z.1 = g z.1)
    (eq : ∀ t ∈ Plate.fullBand, t.1 = z.1 → H' t = H t) :
    read g' H' z = read g H z :=
  eq_of_price fun _ =>
    compare h h' hz e fun t ht he => by rw [eq t ht he, sub_self]; exact Price.zero

end

theorem input_width [RawTheory] {s : Studio} (m : s.Specs) {a g f}
    (h : (s.single a g f).Fine) :
    UniformZ s.room g := by
  have e := h.g_uniform (d := MI.basis (.inl ())) (by simpa using Nat.succ_le_of_lt m.cap_pos)
  rw [Studio.single_entry] at e
  simpa only [sub_add_cancel] using e.add (m.venue_uniform a)

end Shimmer

namespace Purse

variable [Request] [Design] [Forecast]

namespace Charged

variable {r : Purse} {w : Wind r.active} {a : Sky}
  (h : r.Charged w a) (m : r.active.Mint r.z.year 0 ∅)

include m in
theorem g0 : (w.take a).g0 = w.metric a :=
  Studio.single_g0 _ _ _ _ m.cap_pos

include h m

theorem metric_symm (x) : (w.metric a x).IsSymm := by
  rw [← g0 m]
  exact h.symm.eval x

theorem metric_real (x i j) : conj (w.metric a x i j) = w.metric a x i j := by
  rw [← g0 m]
  exact h.pair.g.eval m.toSpecs _ _ _

theorem healthy [Silo.Warden.LowTheory] (x)
    (hg : Healthy (Shimmer.bed (r.active.venue a) x)) :
    Healthy (Shimmer.bed (w.metric a) x) :=
  Shimmer.healthy hg (h.metric_symm m x) ((h.bid.g.apply x).high (Studio.hot_pos _))

theorem body [RawTheory] : UniformZ (r.width 195) (w.metric a) :=
  (Shimmer.input_width m.toSpecs h.fine).mono (by rw [m.room]; eprice [r.z.pos])

end Charged

end Purse

section
variable [Request] [Design] [Forecast]

open Studio (rim gain)

/-- Both Hamiltonian reports. -/
def Report.ham (d : Report) {σ : Type} [Finite σ] {s : Studio}
    (v : s.View) (t : s.Take σ) : OH :=
  match d with
  | .actual => v.H t
  | .surrogate => v.H1 t

/-- Read at one sky. -/
def Wind.read {s : Studio} (w : Wind s) (v : s.View) (d : Report) (a : Sky) : Plate.Fn K :=
  Shimmer.read (w.metric a) (d.ham v (w.take a))

/-- Full band is within the angular domain. -/
theorem Shimmer.mem_rim (y : Year) : Plate.fullBand ⊆ rim y := by
  have p : 0 ≤ y.x * c 70 := mul_nonneg y.pos.le (Nat.cast_nonneg _)
  intro z hz
  change ExactPrice 0 z.2 at hz
  exact ⟨hz.price.mono (neg_nonpos.mpr p), hz.low.mono p⟩

namespace Dish

variable [HullTheory] [RawTheory] [Lucid.LucidTheory]

/-- The optical counterpart of the rear equality on the surrogate
effective force. -/
theorem eqOn_H1 {s : Studio} {v : s.View} {y k} {drive}
    (h : v.Halo y k drive)
    {U} (hu : s.air.Locality U)
    {a : Sky} {g g' f f'}
    (ht : (s.single a g f).Fine) (ht' : (s.single a g' f').Fine)
    (hg : U.EqOn g g') (hf : ∀ i, U.EqOn (f i) (f' i)) :
    ∀ z ∈ rim y, z.1 ∈ U →
      v.H1 (s.single a g f) z = v.H1 (s.single a g' f') z := by
  have c := h.color_H1 (Q := tape (σ := s.Tag Unit) U 0)
    (deck h.toMint hu a) (script_single ht ht' hg hf) (fun _ _ _ => id)
  exact fun _ hz hx => c.eqAt (i := (false,0)) (j := (true,0))
    hz hz (fun _ _ => rfl) (fun _ e => e.2 _ hx)

end Dish

namespace Purse

variable (r : Purse)

/-- The optical check for a purse. -/
structure Shines (v : r.active.View) : Prop where
  halo : v.Halo r.z.year 0 ∅
  healthy (a x) : Healthy (Shimmer.bed (r.active.venue a) x)
  graph (d w) : r.graph d w = w.read v d 0

namespace Shines

variable {r} {v : r.active.View} (h : r.Shines v)
  {w w' : Wind r.active} {a : Sky}

include h

theorem mint : r.active.Mint r.z.year 0 ∅ :=
  h.halo.toMint

theorem prize (d w) :
    r.prize d w = Prize.issue (Shimmer.bed (w.metric 0)) (r.vac d w 0)
      (d.ham v (w.take 0)) := by
  rw [Purse.prize, h.graph]; rfl

theorem localityH [RawTheory] [HullTheory] [Lucid.LucidTheory]
    {U} (hu : r.active.air.Locality U)
    (hw : (w.take a).Fine) (hw' : (w'.take a).Fine) (same : r.SameOn w w' a U) :
    ∀ z ∈ rim r.z.year, z.1 ∈ U → v.H1 (w.take a) z = v.H1 (w'.take a) z :=
  Dish.eqOn_H1 h.halo hu hw hw' same.1 same.2

theorem price_H (hw : r.Charged w a) (d : Report) :
    Raw.PriceOn (rim r.z.year) (gain r.z.year 0)
      (d.ham v (w.take a) - Score.Q (w.metric a)) := by
  cases d
  · exact h.halo.H1_price hw.fine hw.warm hw.symm
  · rw [← Charged.g0 h.mint]
    exact h.halo.H_price hw.fine hw.warm hw.symm

theorem real_H (hw : r.Charged w a) (d : Report) {z} (hz : z ∈ rim r.z.year) :
    ((d.ham v (w.take a) z).re : KC) = d.ham v (w.take a) z := by
  apply Shimmer.real_of_conj
  cases d
  · exact h.halo.pair_H1 hw.fine hw.fine hw.pair hz
  · exact h.halo.pair_H hw.fine hw.fine hw.pair hz

variable [Silo.Warden.LowTheory] [RawTheory]

theorem frame (hw : r.Charged w a) (d : Report) :
    Prize.Frame (r.width 195) (gain r.z.year 0)
      (Shimmer.bed (w.metric a)) (Shimmer.raw (d.ham v (w.take a))) := by
  have e : Avg.Well (r.width 195) (rim r.z.year) (d.ham v (w.take a)) := by
    cases d
    · exact h.halo.well_H1 hw.fine
    · exact h.halo.well_H hw.fine
  exact Shimmer.frame (by eprice [r.z.pos]) (by eprice [r.z.pos])
    (fun x => hw.healthy h.mint x (h.healthy _ _)) (hw.metric_real h.mint)
    (hw.body h.mint)
    (fun z hz => e.hol z (Shimmer.mem_rim _ hz)) le_rfl
    (e.lifts.mono (Shimmer.mem_rim _))
    (fun z hz => h.price_H hw d z (Shimmer.mem_rim _ hz))

variable [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

/-- Reading the two Hamiltonians preserves their comparison up to
the same price. -/
theorem drop (hw : r.Charged w a) :
    Plate.Paid (60 * r.z.year.p 0)
      (w.read v .actual a - w.read v .surrogate a) :=
  fun _ hz => Shimmer.compare (h.frame hw .surrogate) (h.frame hw .actual) hz rfl
    (fun t ht _ => h.halo.drop_H h.halo.flashy hw.fine hw.bid t (Shimmer.mem_rim _ ht))

/-- Exact version at locations where we have erasure. -/
theorem erase (hw : r.Charged w a) {U : Set K4}
    (e : ∀ z ∈ rim r.z.year, z.1 ∈ U → v.H (w.take a) z = v.H1 (w.take a) z) :
    ∀ z ∈ Plate.band, z.1 ∈ U →
      w.read v .actual a z = w.read v .surrogate a z :=
  fun _ hz hx => Shimmer.exact (h.frame hw .surrogate) (h.frame hw .actual) hz rfl
    (fun t ht eq => e t (Shimmer.mem_rim _ ht) (eq.symm ▸ hx))

/-- Exact propagation. -/
theorem rear [HullTheory] [Lucid.LucidTheory]
    {U} (hu : r.active.air.Locality U)
    (hw : r.Charged w a) (hw' : r.Charged w' a) (same : r.SameOn w w' a U) :
    ∀ z ∈ Plate.band, z.1 ∈ U →
      w.read v .surrogate a z = w'.read v .surrogate a z :=
  fun _ hz hx => Shimmer.exact (h.frame hw' .surrogate) (h.frame hw .surrogate) hz (same.1 hx)
    (fun t ht eq => h.localityH hu hw.fine hw'.fine same t (Shimmer.mem_rim _ ht) (eq.symm ▸ hx))

end Shines

/-! ## Completing the validation -/

/-- Elementary geometric checks on a purse. -/
structure Shape : Prop where
  start_le_wall : r.start ≤ r.wall
  pos : 0 < r.y.X
  refine : Cadence.Refine r.y.time r.h.mz .entered .refinement
  merge : Cadence.Refine r.y.time r.h.mz .refinement .merged
  deck_wide : doorWide r.z.year r.deck
  door_wide {φ} : Fuzzy r.start φ → doorWide r.z.year (r.door φ)
  outer_wide {φ} : Fuzzy r.start φ → doorWide r.z.year (r.outer φ)
  level_turn (a : Sky) (x) : r.h.level (a.turn.pos x) = r.h.level x
  ap_turn (a : Sky) (x) : r.inAp (a.turn.pos x) ↔ r.inAp x

/-- Erasure check for both equations. -/
def Erasure (v : r.active.View) : Prop :=
  ∀ {a g f}, (r.active.single a g f).Fine → r.Sheltered a f →
    (r.outer r.start).EqOn (r.active.single a g f).F (r.active.single a g f).F1 ∧
    ∀ z ∈ rim r.z.year, z.1 ∈ r.outer r.start →
      v.H (r.active.single a g f) z = v.H1 (r.active.single a g f) z

variable {r} {v : r.active.View}

theorem door_deck {φ} (lo : Fuzzy r.start φ) : r.door φ ⊆ r.deck := by
  apply Dial.door_anti
  refine lo.trans_left (le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ?_) ?_)
  · exact mul_nonneg (by norm_num) (sq_nonneg _)
  · exact mul_nonneg (by norm_num) (mon_pos _).le

open scoped Matrix

-- As in Studio.View's check on the momentum rim.

omit [Request] [Design] [Forecast] in
private theorem unmat (i : Rotate.Iso) {p} {B : KM} (h : Price p B) :
    Price p (i.unmat B) := by
  have m : Price 0 i.m := by
    refine price_matrix_iff.mpr fun j k => Price.one.of_abs_le (sq_le_sq.mp ?_)
    have e := Finset.single_le_sum (f := fun a => i.m a k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have u : (i.mᵀ * i.m) k k = 1 := by rw [i.orth, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at u
    simp only [pow_two, Matrix.transpose_apply] at e u
    rw [one_pow, pow_two, ← u]
    exact e
  have a : Price 0 i.mc := price_matrix_iff.mpr fun j k => (price_matrix_iff.mp m j k).ofK
  have b : Price 0 i.mcᵀ := price_matrix_iff.mpr fun j k => price_matrix_iff.mp a k j
  simpa only [Rotate.Iso.unmat, add_zero, zero_add] using (b.mul h).mul a

/-- The checks needed to issue validity. -/
theorem validate
    [RawTheory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
    [HullTheory] [Lucid.LucidTheory] [ArcTheory] [Plate.Theory]
    (s : r.Shape)
    (k : Treaty r.z.year r.active r.blank (r.door r.start) (r.outer r.start))
    (h : r.Shines v)
    (rot : r.active.Rotates)
    (loc : ∀ φ, r.At φ → r.active.air.Locality (r.door φ))
    (erase : r.Erasure v) : r.Valid where
  toTreaty := k
  start_le_wall := s.start_le_wall
  pos := s.pos
  refine := s.refine
  merge := s.merge
  door_wide := s.door_wide
  outer_wide := s.outer_wide
  locality := loc _
  exact_outer fine _ _ sheltered := (erase fine sheltered).1
  exact_graph hw sheltered := by
    rw [h.graph, h.graph]
    exact h.erase hw (erase hw.fine sheltered).2
  graph_price hw := by
    rw [h.graph, h.graph]
    exact h.drop hw
  rear hw hw' atφ same := by
    rw [h.graph, h.graph]
    exact h.rear (loc _ atφ) hw hw' same
  drift p l b _ := p.drift l b (wide s.deck_wide)
  move p q l _ b lo e _ :=
    p.keep l b (wide s.deck_wide) (wide (s.door_wide lo)) (door_deck lo) q.valid e
  level_turn := s.level_turn
  ap_turn := s.ap_turn
  unmat _ := unmat _
  rotate d _ _ hw hw' := by
    have j := rot.wind_rest hw.fine hw'.fine
    cases d
    · exact j.F1
    · exact j.F

end Purse
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
