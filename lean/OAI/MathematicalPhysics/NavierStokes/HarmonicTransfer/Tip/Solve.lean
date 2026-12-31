module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.StitchingEquations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Operators
import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Hyperfinite.Basic


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric Function
open Hyper (hsucc_le le_hsucc lt_hsucc lt_hsucc_iff zero_le_nat)

/-! ## All-range propagation and Green's formula -/

namespace Course
open Stitch

variable [Scale]

/-- Backward kernel coefficient: minus the vertical height multiplier. -/
def retreat (c : Course) (i j : Hyper ℕ) : 𝓡 :=
  -(((c.s j).m / (c.s i).m)^2)

/-- Response at node i to an impulse at node j. When heights propagate
backwards (vertical BVP), use minus the inverse propagation, for
strictly earlier nodes. -/
def wave (c : Course) (β : Bool) (i j : Hyper ℕ) (x : Knot) : Knot :=
  if j ≤ i then
    (c.pass j i x.1, if β then 0 else c.lift j i x.2)
  else
    (0, if β then c.retreat i j • x.2 else 0)

/-- Hyperfinite index set for nodes. -/
abbrev indices (c : Course) := (c.n + 1).range

/-- Linear correction solving for given impulses at all the nodes. -/
def green (c : Course) (β : Bool) (x : Line) : Line :=
  fun i => Knot.sum c.indices (fun j => c.wave β i j (x j))

variable {c : Course} {β : Bool} {i j : Hyper ℕ}

theorem wave_plot {x} (hx : Knot.Plot x) : Knot.Plot (fun z => c.wave β i j (x z)) := by
  unfold wave
  split
  · refine ⟨pass_plot hx.data, ?_⟩
    split
    · exact fun _ _ => Disc.const _
    · exact lift_plot hx.height
  · refine ⟨fun _ => Disc.const _, ?_⟩
    split
    · exact fun b t => (Disc.const (c.retreat i j)).smul (hx.height b t)
    · exact fun _ _ => Disc.const _

private theorem change_m {m m' A R : ℝ} {y : Height} {a : 𝓡} (ha : 0 ≤ A)
    (h : Height.Fits m R A y) (k : ‖a‖ ≤ 1) (l : m * ‖a‖ ≤ m') :
    Height.Fits m' R A (a • y) := fun b =>
  { h.smul a b with
    bound := fun x => ((h.smul a b).bound x).trans (mul_le_of_le_one_left ha k)
    osc := fun x => ((h.smul a b).osc x).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right l ha) }

variable [Params] {R : ℝ}

namespace Mode
variable (h : c.Mode β R)
include h

/-- The kernel carries weighted disks. For forward vertical height propagation
in the extra solve, the weight absorbs the height amplification, even paying
for the oscillation budget change. -/
theorem wave_local [FarApart] (hi : i ≤ c.n) (hj : j ≤ c.n)
    {x} (hx : c.Local β R j x) :
    c.Local β R i (c.wave β i j x) := by
  obtain ⟨x, d, rfl⟩ : ∃ x', Knot.Disk (c.s j) R x' ∧ x = c.wt β j • x' :=
    ⟨_, hx, (smul_inv_smul₀ (h.wt_ne hj) x).symm⟩
  unfold wave
  split
  next a =>
    refine ⟨?_, ?_⟩
    · change Data.Err _ (_ • (c.wt β j • c.pass j i x.1))
      rw [smul_smul]
      exact (h.pass a hi d.1).smul_of_le_one (by trop [h.wt_mono a hi, h.wt_pos hi])
    · simp only [Prod.smul_snd]
      split
      · rw [smul_zero]
        exact Height.Fits.zero (norm_nonneg _) (by trop)
      next forward =>
        cases up : c.up
        · have m : ‖(c.s j).m‖ = ‖(c.s i).m‖ := by rw [h.m_one up hj, h.m_one up hi]
          simp only [wt, up, Bool.eq_false_iff.mpr forward, ↓reduceIte, inv_one, one_smul]
          exact h.lift_unit a hi m h.rate.pace.1 d.2
        · rw [h.lift_vertical up a hi, smul_smul, smul_smul]
          simp only [wt, up, ite_eq_right forward]
          apply change_m (by trop) d.2
          all_goals trop [h.m_anti a hi, m_pos (h.node hi)]
  next a =>
    have b := (not_le.mp a).le
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, smul_zero]
      exact Data.Fits.zero _ (by trop) (by trop)
    · simp only [Prod.smul_snd]
      split
      next backward =>
        simp only [retreat, wt, h.up backward, backward, ↓reduceIte, inv_one, one_smul]
        apply change_m (by trop) d.2
        all_goals trop [h.m_anti b hj, m_pos (h.node hj)]
      · rw [smul_zero]
        exact Height.Fits.zero (norm_nonneg _) (by trop)

theorem wave_bulk {I : Type} {I₀ : ℕ → Type} [Model I I₀] {U : Set I}
    {i j : I → Hyper ℕ} (hi : NearlyInternalOn i U) (mi : MapsTo i U c.nodes)
    (hj : NearlyInternalOn j U) (mj : MapsTo j U c.nodes)
    {x} (hx : Knot.Bulk U x) :
    Knot.Bulk U (fun t => c.wave β (i t) (j t) (x t)) := by
  unfold wave
  have p : Knot.Bulk U (fun t => (c.pass (j t) (i t) (x t).1,
      if β then 0 else c.lift (j t) (i t) (x t).2)) := by
    refine ⟨h.many_pass hj hi hx.data, ?_⟩
    split
    · exact fun _ => NearlyInternalOn.const _
    · exact h.bulk_lift hj hi hx.height
  have q : Knot.Bulk U (fun t => (0,
      if β then c.retreat (i t) (j t) • (x t).2 else 0)) := by
    refine ⟨NearlyInternalOn.const _, ?_⟩
    split
    · have r := (h.batch hj mj).m.div (h.batch hi mi).m (fun _ ht => h.m_ne (mi ht))
      exact fun b => (Many.param (r.pow _).neg).smul (hx.height b)
    · exact fun _ => NearlyInternalOn.const _
  exact .split (NearlyInternalOn.cut_le hj hi)
    ((p.mono (fun _ ht => ht.1)).congr (fun _ ht => ite_eq_left ht.2))
    ((q.mono (fun _ ht => ht.1)).congr (fun _ ht => ite_eq_right ht.2))

private theorem carried (backward : β = true) (hi : i < c.n) (j : Hyper ℕ) (y) :
    c.lift i (i + 1) (c.retreat i j • y) =
      c.retreat (i + 1) j • y := by
  unfold retreat
  rw [h.lift_vertical (h.up backward) (Hyper.le_hsucc i)
    (Hyper.hsucc_le hi), smul_smul, mul_neg, ← mul_pow,
    div_mul_div_comm, mul_comm (c.s i).m, mul_div_mul_right _ _ (h.m_ne hi.le)]

/-- The kernel propagates via the linear step, off the jump. -/
theorem wave_off (hi : i < c.n) {x} (hx : c.Local β R j x)
    (ne : j ≠ i + 1) :
    c.nom i (c.wave β i j x) = c.wave β (i + 1) j x := by
  have l := Hyper.le_hsucc i
  have k := Hyper.hsucc_le hi
  rcases ne.lt_or_gt with a | a
  · have b := Hyper.lt_hsucc_iff.mp a
    rw [wave, wave, ite_eq_left b, ite_eq_left a.le]
    have d := (h.disk (a.le.trans k) hx).1
    split
    · rw [nom_set, h.pass_trans b l k d]
    · exact Prod.ext (h.pass_trans b l k d) (h.lift_trans b l k _)
  · rw [wave, wave, ite_eq_right (l.trans_lt a).not_ge, ite_eq_right a.not_ge]
    split
    next e => exact Prod.ext rfl (h.carried e hi j _)
    · rw [nom_set]; rfl

/-- The jump in the kernel is identity. -/
theorem wave_on (hi : i < c.n) (x) :
    c.wave β (i + 1) (i + 1) x - c.nom i (c.wave β i (i + 1) x) = x := by
  have k := Hyper.hsucc_le hi
  rw [wave, wave, ite_eq_left le_rfl, ite_eq_right (Hyper.lt_hsucc i).not_ge, h.pass_refl k]
  refine Prod.ext (sub_zero _) ?_
  split
  next e =>
    simp only [Prod.snd_sub, nom]
    rw [h.carried e hi, retreat, div_self (h.m_ne k), one_pow, neg_one_smul, zero_sub, neg_neg]
  · rw [nom_set, h.lift_refl k]
    exact sub_zero _

theorem count : c.indices.card.Small := by
  rw [indices, Hyper.card_range]
  exact h.seg.small.add Hyper.small_one

omit [Params] h in
private theorem here {j} (hj : j ∈ c.indices) : j ≤ c.n :=
  Hyper.lt_hsucc_iff.mp (Hyper.mem_range.mp hj)

omit [Params] h in
private theorem present {j} (hj : j ≤ c.n) : j ∈ c.indices :=
  Hyper.mem_range.mpr (Hyper.lt_hsucc_iff.mpr hj)

variable {x : Line}

private theorem row (hx : c.Whole β R x) (hi : i ≤ c.n) :
    Knot.Bulk c.indices.carrier (fun j => c.wave β i j (x j)) :=
  h.wave_bulk (.const _) (fun _ _ => hi) .id (fun _ => here) (hx.bulk.mono (fun _ => here))

theorem green_whole [FarApart] (hx : c.Whole β R x) :
    c.Whole β R (c.green β x) where
  bulk := Knot.bulk_sum h.count.poly
    (h.wave_bulk NearlyInternalOn.id.fst
      (fun _ ht => ht.1) NearlyInternalOn.id.snd (fun _ ht => here ht.2)
      (hx.bulk.along NearlyInternalOn.id.snd (fun _ ht => here ht.2)))
  node _ hi := by
    rw [Local, green, ← Knot.sum_smul h.count.poly (h.row hx hi)]
    exact Knot.disk_sum h.count (h.node hi)
      (fun _ hj => h.wave_local hi (here hj) (hx.node (here hj))) ((h.row hx hi).smul _)

theorem green_plot [FarApart] {x : 𝓡 → Line} (hx : ∀ z, ‖z‖ < 1 → c.Whole β R (x z))
    (p : c.panel.plot x) :
    c.panel.plot (fun z => c.green β (x z)) := by
  rw [plot_iff] at p ⊢
  intro i hi
  exact Knot.plot_sum h.count.poly (fun z hz => h.row (hx z hz) hi)
    (fun z hz _ hj => (h.disk hi (h.wave_local hi (here hj) ((hx z hz).node (here hj)))).small)
    (fun _ hj => wave_plot (p _ (here hj)))

theorem green_step (hx : c.Whole β R x) (hi : i < c.n) :
    c.green β x (i + 1) - c.nom i (c.green β x i) = x (i + 1) := by
  have k := Hyper.hsucc_le hi
  have b := h.row hx hi.le
  rw [green, green, ← Knot.sum_nom h.count.poly b, comp_def,
    ← Knot.sum_sub h.count.poly (h.row hx k) (h.nom_bulk (.const _) b)]
  refine (Knot.sum_spike h.count.poly (present k) ?_).trans (h.wave_on hi _)
  intro j hj ne
  exact sub_eq_zero.mpr (h.wave_off hi (hx.node (here hj)) ne).symm

theorem green_zero_data (x : Line) : (c.green β x 0).1 = (x 0).1 := by
  have k := Hyper.zero_le_nat c.n
  rw [green]
  refine (Knot.spike_data h.count.poly (present k) ?_).trans ?_
  · intro j _ ne
    rw [wave, ite_eq_right ((Hyper.zero_le_nat j).lt_of_ne ne.symm).not_ge]
  · rw [wave, ite_eq_left le_rfl, h.pass_refl k]

theorem green_zero (x : Line) (forward : β = false) : c.green β x 0 = x 0 := by
  subst β
  have k := Hyper.zero_le_nat c.n
  rw [green]
  refine (Knot.sum_spike h.count.poly (present k) ?_).trans ?_
  · intro j _ ne
    rw [wave, ite_eq_right ((Hyper.zero_le_nat j).lt_of_ne ne.symm).not_ge]; rfl
  · rw [wave, ite_eq_left le_rfl, h.pass_refl k, h.lift_refl k]; rfl

theorem green_end (x : Line) (backward : β = true) : (c.green β x c.n).2 = 0 := by
  subst β
  funext b t
  refine (Hyper.sum_congr h.count.poly ?_).trans (Hyper.sum_zero h.count.poly)
  intro j hj
  change (c.wave true c.n j (x j)).2 b t = 0
  rw [wave, ite_eq_left (here hj)]
  rfl

end Mode


/-- Stress, solution around which to center, boundary change at node zero. -/
structure Request where
  stress : 𝓡
  center : Line
  tap : Knot

structure Request.Plot (c : Course) (p : 𝓡 → Request) : Prop where
  stress : Disc (fun z => (p z).stress)
  center : c.panel.plot (fun z => (p z).center)
  tap : Knot.Plot (fun z => (p z).tap)

/-- Within budgets nodewise, with joint near-internality. -/
structure Fine (c : Course) (R : ℝ) (x : Line) : Prop where
  bulk : Knot.Bulk c.nodes x
  node : ∀ ⦃i⦄, i ≤ c.n → Knot.Fine (c.s i) R (x i)

theorem Fine.add (h : c.Mode β R) {x y} (hx : c.Fine R x) (hy : c.Whole β R y) :
    c.Fine R (x + y) :=
  ⟨hx.bulk.add hy.bulk, fun _ hi => (hx.node hi).add (h.disk hi (hy.node hi))⟩

variable [KnotCrossingOperators]

/-- Exact single-step map on knots. -/
abbrev push (c : Course) (σ : 𝓡) (i) (x) := (stride c i σ x).stop

/-- Implication for the next impulse given the correction `y`. -/
def jump (c : Course) (p : Request) (y : Line) (i) :=
  c.push p.stress i (p.center i + y i) - p.center (i + 1) - c.nom i (y i)

/-- Full impulse update map. -/
def update (c : Course) (β : Bool) (p : Request) (x : Line) : Line :=
  fun j => if j = 0 then p.tap else c.jump p (c.green β x) (j - 1)

/-- Belongs to the weighted disk shrunk by the bonus factor. -/
abbrev Saved (c : Course) (β : Bool) (R : ℝ) (i) (x : Knot) :=
  Knot.Disk (c.s i) R ((bonus * c.wt β i)⁻¹ • x)

/-- Like `Saved` but just as gauge bound (during the contraction estimate). -/
abbrev Target (c : Course) (β : Bool) (R : ℝ) (i) :=
  Sig.Within (Knot.Disk (c.s i) R) (‖bonus‖ * ‖c.wt β i‖)

/-- Suitable request in a valid mode; in particular center solves up to small errors. -/
structure Ready (c : Course) (β : Bool) (R : ℝ) (p : Request) : Prop extends c.Mode β R where
  range : InRange p.stress
  center : c.Fine R p.center
  tap : c.Saved β R 0 p.tap
  residual : ∀ ⦃i⦄, i < c.n →
    c.Saved β R (i + 1) (c.push p.stress i (p.center i) - p.center (i + 1))

section
omit [Params]

omit [Scale] [KnotCrossingOperators] in
private theorem prev {j n : Hyper ℕ} (le : j ≤ n) (ne : j ≠ 0) :
    j - 1 < n ∧ j - 1 + 1 = j := by
  transfer k [le, ne]
  omega

theorem update_next (p x) :
    c.update β p x (i + 1) = c.jump p (c.green β x) i := by
  have e : i + 1 ≠ 0 ∧ i + 1 - 1 = i := by transfer k; simp
  rw [update, ite_eq_right e.1, e.2]

end

open Step

variable [FarApart]

omit [KnotCrossingOperators] in
private theorem Mode.target (h : c.Mode β R) (hi : i ≤ c.n) {x}
    (hx : c.Saved β R i x) :
    c.Target β R i x := by
  rw [Target, ← norm_mul]
  exact (Knot.Disk.box (h.node hi)).within_of_scale (mul_ne_zero bonus_ne (h.wt_ne hi)) hx

variable [Solver] [BridgeOK]

namespace Ready

variable {p : Request} (h : c.Ready β R p)
include h

/-- Schwarz estimate converts absolute error bounds to bounds on changes,
making them useful even in the perturbed solve. -/
private theorem jump_bound {y} (hy : c.Whole β R y) (hi : i < c.n) :
    c.Target β R (i + 1) (c.jump p y i) := by
  have k := Hyper.hsucc_le hi
  let b := p.center i
  let f v := c.push p.stress i (b + v) - c.nom i (b + v)
  have hb : Knot.Fine _ _ b := h.center.node hi.le
  -- f is the single-step error around the current node, on the full unweighted disk.
  have rig : Knot.panel.Rig Knot.panel (Knot.Disk (c.s i) R) f := by
    intro u hu pu
    have q := (Knot.Plot.const b).add (Knot.plot_iff.mp pu)
    exact Knot.plot_iff.mpr
      ((BridgeOK.plot_stride h.toGood hi h.rate (fun z hz => ⟨h.range, hb.add (hu z hz)⟩)
        (Disc.const _) q).stop.sub (nom_plot q))
  have box := Knot.Disk.box (R := R) (h.node hi.le)
  have box' := Knot.Disk.box (R := R) (h.node k)
  have d := hy.node hi.le
  have w := box.within_of_scale (h.wt_ne hi.le) d
  rw [← sub_zero (y i)] at w
  -- Variation gains both the bonus and the weight.
  have l := rig.lip box box' (fun _ hv =>
    box'.within_of_scale bonus_ne (BridgeOK.strides h.toGood hi h.range h.rate (hb.add hv)).error)
    (h.disk hi.le d) box.zero w
  rw [← h.wt_next hi] at l
  have e : c.jump p y i = f (y i) - f 0 + (c.push p.stress i b - p.center (i + 1)) := by
    simp only [jump, f, b, add_zero]
    rw [nom_add]
    abel
  -- Thus just add in the center residual.
  rw [e]
  exact l.add box' (h.target k (h.residual hi))

private theorem target_update {x} (hx : c.Whole β R x) (hj : j ≤ c.n) :
    c.Target β R j (c.update β p x j) := by
  by_cases e : j = 0
  · subst j; rw [update, ite_eq_left rfl]; exact h.target hj h.tap
  · rw [← (prev hj e).2, update_next]
    exact h.jump_bound (h.green_whole hx) (prev hj e).1

omit [FarApart] in
private theorem bulk_jump {y} (hy : c.Whole β R y) :
    Knot.Bulk c.steps (c.jump p y) := by
  have s : c.steps ⊆ c.nodes := fun _ hi => le_of_lt (show _ < c.n from hi)
  have b := h.center.add h.toMode hy
  have push_bulk := (BridgeOK.bulk_stride h.toGood h.range h.rate
    (fun _ hi => b.node hi.le) (b.bulk.mono s)).2
  have n : NearlyInternalOn (fun i => i + 1) c.steps := NearlyInternalOn.hgmap₂ (· + ·) .id (.const _)
  exact (push_bulk.sub (h.center.bulk.along n (fun _ hi => Hyper.hsucc_le hi))).sub
    (h.nom_bulk .id (hy.bulk.mono s))

private theorem bulk_update {x} (hx : c.Whole β R x) :
    Knot.Bulk c.nodes (c.update β p x) := by
  apply Knot.Bulk.split (NearlyInternalOn.cut_eq NearlyInternalOn.id (.const 0))
  · have d := h.target (Hyper.zero_le_nat _) h.tap
    have t := d.mem (by trop [bonus_lt, h.wt_le (Hyper.zero_le_nat _)])
    exact t.constant.congr (fun _ ht => ite_eq_left ht.2)
  · have n : NearlyInternalOn (fun i => i - 1) {i | i ∈ c.nodes ∧ i ≠ 0} :=
      NearlyInternalOn.hgmap₂ (· - ·) .id (.const _)
    exact ((h.bulk_jump (h.green_whole hx)).along n (fun _ ht => (prev ht.1 ht.2).1)).congr
      (fun _ ht => ite_eq_right ht.2)

theorem gain {x} (hx : c.Whole β R x) :
    Sig.Within (c.Whole β R) ‖bonus‖ (c.update β p x) := by
  refine ⟨norm_nonneg _, fun a ha => ⟨(h.bulk_update hx).smul _, fun i hi => ?_⟩⟩
  rw [Local, Pi.smul_apply, smul_smul, ← mul_inv_rev]
  exact (h.target_update hx hi).scale (by trop [ha, h.wt_pos hi])

end Ready

theorem plot_update {p : 𝓡 → Request} (h : ∀ z, ‖z‖ < 1 → c.Ready β R (p z))
    (pp : Request.Plot c p) {x : 𝓡 → Line} (hx : ∀ z, ‖z‖ < 1 → c.Whole β R (x z))
    (px : c.panel.plot x) :
    c.panel.plot (fun z => c.update β (p z) (x z)) := by
  have m := (h 0 (by simp)).toMode
  have pb := (plot_iff ..).mp pp.center
  have py := (plot_iff ..).mp (m.green_plot hx px)
  rw [plot_iff]
  intro j hj
  unfold update
  split
  · exact pp.tap
  next ne =>
    have hi := (prev hj ne).1
    have s := (BridgeOK.plot_stride m.toGood hi m.rate
      (fun z hz => ⟨(h z hz).range,
        ((h z hz).center.add m (m.green_whole (hx z hz))).node hi.le⟩)
      pp.stress ((pb _ hi.le).add (py _ hi.le))).stop
    exact (s.sub (pb _ (Hyper.hsucc_le hi))).sub (nom_plot (py _ hi.le))

end Course

/-! ## Fixed point and stretch solves -/

open Step Stitch

namespace Course

variable [Scale] [KnotCrossingOperators]

/-- Fixed point on impulses. -/
def impulses (c : Course) (β : Bool) (p : Request) : Line :=
  c.panel.fp (c.update β p)

/-- Solution given by the fixed point. -/
def solve (c : Course) (β : Bool) (p : Request) : Line :=
  p.center + c.green β (c.impulses β p)

/-- Around the nominal solution. -/
def mainRequest (c : Course) (σ : 𝓡) (d : Data) : Request where
  stress := σ
  center i := (c.pass 0 i d, 0)
  tap := 0

/-- Main solve (IVP or BVP). -/
def main (c : Course) (σ : 𝓡) (d : Data) : Line :=
  c.solve c.up (c.mainRequest σ d)

/-- Around the main solution, injecting height error. -/
def extraRequest (c : Course) (σ : 𝓡) (d : Data) (e : Height) : Request where
  stress := σ
  center := c.main σ d
  tap := (0, e)

/-- Extra solve (IVP). -/
def extra (c : Course) (σ : 𝓡) (d : Data) (e : Height) : Line :=
  c.solve false (c.extraRequest σ d e)

/-- Read off a stretch from solved knot values. -/
def reach (c : Course) (σ : 𝓡) (x : Line) : Reach where
  start := x 0
  stop := x c.n
  routes i := (stride c i σ (x i)).route

/-- Stretch solvers. -/
abbrev spans : Spans where
  stretch c σ d := c.reach σ (c.main σ d)
  adjust c σ d e := c.reach σ (c.extra σ d e)

variable [Params] {c : Course} {β : Bool} {R : ℝ}

/-- Within budgets and stepping correctly. -/
structure Runs (c : Course) (R : ℝ) (σ : 𝓡) (x : Line) : Prop extends c.Fine R x where
  step : ∀ ⦃i⦄, i < c.n → x (i + 1) = c.push σ i (x i)

variable [FarApart] [Solver] [BridgeOK]

namespace Ready

variable {p : Request} (h : c.Ready β R p)
include h

theorem strict : c.panel.Strict (c.Whole β R) ‖bonus‖ (c.update β p) := by
  refine h.box.strict ?_ bonus_lt h.box.zero (fun _ hx => by simpa using h.gain hx)
  intro u hu pu
  exact plot_update (fun _ _ => h)
    ⟨Disc.const _, c.panel.plot_const _, Knot.Plot.const _⟩ hu pu

theorem mem : c.Whole β R (c.impulses β p) := h.strict.fp_mem

theorem fixed {j} (hj : j ≤ c.n) :
    c.impulses β p j = c.update β p (c.impulses β p) j :=
  (Knot.same_iff ..).mp (Sig.Panel.family_same.mp h.strict.fp_eq j hj)

theorem tap_eq : c.impulses β p 0 = p.tap := by
  rw [h.fixed (Hyper.zero_le_nat _), update, ite_eq_left rfl]

/-- Fixed point and Green formula give exact stepping. -/
theorem runs : c.Runs R p.stress (c.solve β p) where
  toFine := h.center.add h.toMode (h.green_whole h.mem)
  step i hi := by
    have e := h.green_step h.mem hi
    rw [h.fixed (Hyper.hsucc_le hi), update_next, jump] at e
    have a := sub_left_inj.mp e
    rw [solve, Pi.add_apply, Pi.add_apply, a, add_sub_cancel]

theorem start_data : (c.solve β p 0).1 = (p.center 0).1 + p.tap.1 := by
  rw [solve, Pi.add_apply, Prod.fst_add, h.green_zero_data, h.tap_eq]

omit [FarApart] [Solver] [BridgeOK] in
theorem finish (backward : β = true) : (c.solve β p c.n).2 = (p.center c.n).2 := by
  rw [solve, Pi.add_apply, Prod.snd_add, h.green_end _ backward, add_zero]

theorem start (forward : β = false) : c.solve β p 0 = p.center 0 + p.tap := by
  rw [solve, Pi.add_apply, h.green_zero _ forward, h.tap_eq]

end Ready

theorem plot_solve {p : 𝓡 → Request} (h : ∀ z, ‖z‖ < 1 → c.Ready β R (p z))
    (pp : Request.Plot c p) :
    c.panel.plot (fun z => c.solve β (p z)) :=
  pp.center.add ((h 0 (by simp)).green_plot (fun z hz => (h z hz).mem)
    (Sig.Panel.plot_fp (fun z hz => (h z hz).strict) (fun _ hu => plot_update h pp hu)))

/-- Valid inputs to the main solve. -/
structure Source (c : Course) (R : ℝ) (σ : 𝓡) (d : Data) : Prop extends c.Good where
  range : InRange σ
  rate : HRate R
  secure : Data.Secure (c.s 0) d

namespace Source

variable {σ : 𝓡} {d : Data} (h : c.Source R σ d)
include h

/-- Main solve: nominal center, hence zero tap. -/
theorem normal : c.Ready c.up R (c.mainRequest σ d) := by
  have total := h.secure.splits.total
  have center : c.Fine R (c.mainRequest σ d).center := {
    bulk := ⟨h.many_pass (.const _) NearlyInternalOn.id (Many.fixed total.reg.ni),
      fun _ => NearlyInternalOn.const _⟩
    node := fun _ hi => ⟨h.toGood.secure (Hyper.zero_le_nat _) hi h.secure,
      Height.Fits.zero (norm_nonneg _) (by trop)⟩ }
  refine ⟨⟨h.toGood, id, h.rate⟩, h.range, center, ?_, ?_⟩
  · simp only [Saved, mainRequest, smul_zero]
    exact Knot.Disk.zero
  · intro i hi
    have r := (BridgeOK.strides h.toGood hi h.range h.rate (center.node hi.le)).error
    simp only [mainRequest, nom_set, h.pass_trans (Hyper.zero_le_nat _)
      (Hyper.le_hsucc i) (Hyper.hsucc_le hi) total]
      at r
    rw [Saved, wt, ite_eq_left rfl, mul_one]
    exact r

theorem runs : c.Runs R σ (c.main σ d) := h.normal.runs

theorem main_data : (c.main σ d 0).1 = d := by
  rw [main, h.normal.start_data]
  change c.pass 0 0 d + 0 = d
  rw [h.pass_refl (Hyper.zero_le_nat _), add_zero]

theorem main_zero (f : c.up = false) : (c.main σ d 0).2 = 0 := by
  rw [main, h.normal.start f]
  exact add_zero 0

/-- Now the main solution is itself the center. -/
theorem perturb (vert : c.up = true) {e} (he : Tiny R e) :
    c.Ready false R (c.extraRequest σ d e) := by
  refine ⟨⟨h.toGood, fun _ => vert, h.rate⟩, h.range, h.runs.toFine, ?_, ?_⟩
  · simp only [Saved, wt, vert, h.m_start, Bool.false_eq_true, ↓reduceIte, one_pow, div_one,
      extraRequest, Knot.Disk, Prod.smul_fst, smul_zero, Prod.smul_snd, norm_one]
    exact ⟨Data.Fits.zero _ (by trop) (by trop),
      (he.smul _).mono zero_le_one (by trop [d_big])⟩
  · intro i hi
    simp only [Saved, extraRequest, h.runs.step hi, sub_self, smul_zero]
    exact Knot.Disk.zero

theorem extra_start (vert : c.up = true) {e} (he : Tiny R e) :
    c.extra σ d e 0 = c.main σ d 0 + (0, e) :=
  (h.perturb vert he).start rfl

omit [FarApart] in
theorem success {x} (hx : c.Runs R σ x) (hd : (x 0).1 = d) :
    (c.reach σ x).Success R c σ d := by
  have j i (hi : i < c.n) := hx.node hi.le
  refine ⟨hd, hx.node (Hyper.zero_le_nat _), hx.node le_rfl,
    (BridgeOK.bulk_stride h.toGood h.range h.rate j
      (hx.bulk.mono (fun _ hi => (mem_Iio.mp hi).le))).1,
    (fun i => world (c.s i) (x i)), rfl, rfl, ?_⟩
  intro i hi
  dsimp only
  rw [hx.step hi]
  exact (BridgeOK.strides h.toGood hi h.range h.rate (j i hi)).hop

end Source

variable {σ : 𝓡 → 𝓡} {d : 𝓡 → Data}
  (h : ∀ z, ‖z‖ < 1 → c.Source R (σ z) (d z))
  (ps : Disc σ)
include h ps

theorem plot_main (pd : Data.Plot d) :
    c.panel.plot (fun z => c.main (σ z) (d z)) :=
  plot_solve (fun z hz => (h z hz).normal)
    ⟨ps, (plot_iff ..).mpr (fun _ _ => ⟨pass_plot pd, fun _ _ => Disc.const _⟩),
      Knot.Plot.const _⟩

theorem plot_extra (pd : Data.Plot d) (vert : c.up = true)
    {e} (he : ∀ z, ‖z‖ < 1 → Tiny R (e z)) (pe : Height.Plot e) :
    c.panel.plot (fun z => c.extra (σ z) (d z) (e z)) :=
  plot_solve (fun z hz => (h z hz).perturb vert (he z hz))
    ⟨ps, plot_main h ps pd, fun _ => Disc.const _, pe⟩

omit [FarApart] in
theorem plot_reach {x : 𝓡 → Line} (hx : ∀ z, ‖z‖ < 1 → c.Runs R (σ z) (x z))
    (px : c.panel.plot x) :
    Reach.Plot c (fun z => c.reach (σ z) (x z)) := by
  have g := h 0 (by simp)
  rw [plot_iff] at px
  exact ⟨fun i hi =>
    (BridgeOK.plot_stride g.toGood hi g.rate
      (fun z hz => ⟨(h z hz).range, (hx z hz).node hi.le⟩) ps (px i hi.le)).route,
    px _ (Hyper.zero_le_nat _), px _ le_rfl⟩

omit h ps

attribute [local instance] spans

theorem spansOK : SpansOK where
  stretches {R c σ d} hc hs hr hd := by
    have g : c.Source R σ d := ⟨hc, hs, hr, hd⟩
    exact ⟨g.success g.runs g.main_data, g.main_zero, g.normal.finish⟩
  plot_stretch {R c σ d} hc hr u ps pd := by
    have g z (hz : ‖z‖ < 1) : c.Source R (σ z) (d z) := ⟨hc, (u z hz).1, hr, (u z hz).2⟩
    exact plot_reach g ps (fun z hz => (g z hz).runs) (plot_main g ps pd)
  adjusts {R c σ d e} hc vert hs hr hd he := by
    have g : c.Source R σ d := ⟨hc, hs, hr, hd⟩
    have eq := g.extra_start vert he
    refine ⟨g.success (x := c.extra σ d e) (g.perturb vert he).runs ?_, congrArg Prod.snd eq⟩
    rw [eq, Prod.fst_add, g.main_data, add_zero]
  plot_adjust {R c σ d e} hc vert hr u ps pd pe := by
    have g z (hz : ‖z‖ < 1) : c.Source R (σ z) (d z) := ⟨hc, (u z hz).1, hr, (u z hz).2.1⟩
    have he z hz := (u z hz).2.2
    exact plot_reach g ps (x := fun z => c.extra (σ z) (d z) (e z))
      (fun z hz => ((g z hz).perturb vert (he z hz)).runs) (plot_extra g ps pd vert he pe)

end Course

public theorem buildSpans :
    WStep (FarApart BridgeOK) (Spans : SpansOK) := by
  filter_upwards with p
  intros
  exact ⟨Course.spans, Course.spansOK⟩

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
