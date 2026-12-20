module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Technique
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Facts

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- Payment per unit of outgoing volume (strict discount). -/
def rate : ℝ := 99999 / 100000

def epsilon : ℚ := 1 / 1000000
def eps : ℝ := epsilon

lemma rate0 : 0 ≤ rate := by unfold rate; norm_num

lemma epsPos : 0 < epsilon := by unfold epsilon; norm_num

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
  (f : Fabric D B (Y × Vec k)) (p : Pattern g k D D' B Y)

/-- Full pack size × level. -/
def xscale : ℝ := 2 ^ k * (f.level : ℝ)

/-- Load and all error signals indexed by one representative slot.
Choose representative the packet head itself. -/
def power (b : B) (y : Y) (i : Vec k) : ℝ :=
  (f.load (b, y, i) : ℝ) ^ 2 +
    ∑ role, ∑ u ∈ range (k + 1),
      if i ∈ heads k u then (f.err b role u y i) ^ 2 else 0

def slots (b : BoxBase g B) : Finset (Vec k) := {i | (p.layout b).active i}

/-- Drift, enough to pay deviations from forecast. -/
def drift (z : Box g B Y) : ℝ :=
  √(∑ i ∈ slots p z.1, power f z.1.1 z.2 i)

/-- Occupancy (independent of lane in `Y`). -/
def Busy (b : BoxBase g B) : Prop :=
  f.live b.1 ∧ (slots p b).Nonempty

def occ (z : Box g B Y) : ℝ := if Busy f p z.1 then 1 else 0

/-- Occupied box count. -/
def N : ℝ := ∑ z, occ f p z

-- Box mass / outgoing volume.
def wt (z : Box g B Y) : ℝ := mass (p.ask f z)
def ow (z : Box g B Y) : ℝ :=
  ∑ i, ∑ d, (p.ask f z i (d, false) : ℝ)

/-- Does a supply count toward retention? -/
def routed (r : Routes g k D D') (a : g.A) : ℝ :=
  if (r.supply a).1.isSome then 1 else 0

/-- Certificate; flag `refresh` is 0 for shrink and 1 for refresh. -/
structure Bill (refresh surcharge : ℝ) : Prop where
  casesR : refresh = 0 ∨ refresh = 1
  g0 : 0 ≤ surcharge
  market : g.market.ε = epsilon
  valid : p.Valid f.graph
  count : N f p * 2 ^ k ≤ 8 * (f.n : ℝ)
  quoted (z : Box g B Y) (busy : Busy f p z.1) :
    Quote (p.layout z.1) (p.ask f z)
      (rate * ow f p z + surcharge * drift f p z + 100 * refresh * xscale f)
  cap (hr : refresh = 1) (z : Box g B Y) (busy : Busy f p z.1) :
    wt f p z ≤ xscale f + drift f p z
  old (hr : refresh = 0) (m b i d) : (((p.plan m).routes b).old i (d, false)).1 = none
  cost (b a) :
    routed ((p.plan false).routes b) a + routed ((p.plan true).routes b) a ≤
      2 * (g.market.cost a : ℝ)

/-! ## Local estimates -/

section
omit [Fintype B] [Fintype Y] [AddCommGroup Y]

lemma wt0 z : 0 ≤ wt f p z := by unfold wt; positivity

lemma ow0 z : 0 ≤ ow f p z := by unfold ow; positivity

lemma sum_ask z (c : Vec k → Port D → ℝ) :
    (∑ i, ∑ d, (p.ask f z i d : ℝ) * c i d) =
      ∑ i ∈ slots p z.1, ∑ d, (f.w (z.1.1, z.2, i) d : ℝ) * c i d := by
  rw [slots, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (p.layout z.1).active i <;> simp [Pattern.ask, h]

lemma wt_eq z : wt f p z = ∑ i ∈ slots p z.1, (f.load (z.1.1, z.2, i) : ℝ) := by
  simpa [wt, mass, Fabric.load] using sum_ask f p z (fun _ _ => 1)

lemma ow_eq z : ow f p z =
    ∑ i ∈ slots p z.1, ∑ d, (f.w (z.1.1, z.2, i) (d, false) : ℝ) := by
  rw [ow, slots, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (p.layout z.1).active i <;> simp [Pattern.ask, h]

lemma live_iff {X : Type} [Fintype X] (f : Fabric D B X) (b : B) :
    f.live b ↔ ∃ x, 0 < f.load (b, x) := by
  rw [Fabric.live, f.total_load]
  simp [sum_pos_iff_of_nonneg]

end

section
omit [Fintype B] [AddCommGroup Y]

lemma occ0 z : 0 ≤ occ f p z := by unfold occ; split <;> norm_num

lemma occ_sq z : occ f p z ^ 2 = occ f p z := by unfold occ; split <;> norm_num

lemma wt_dead z (h : ¬ Busy f p z.1) : wt f p z = 0 := by
  rw [wt_eq]
  refine sum_eq_zero fun i hi => ?_
  norm_cast
  by_contra! ha
  exact h ⟨(live_iff ..).mpr ⟨_, Nat.pos_of_ne_zero ha⟩, i, hi⟩

lemma power_load b y i : (f.load (b, y, i) : ℝ) ^ 2 ≤ power f b y i := by
  unfold power
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> positivity)

lemma power0 b y i : 0 ≤ power f b y i :=
  (sq_nonneg _).trans (power_load f b y i)

lemma power_err b role u y i (hu : u ≤ k) (hi : i ∈ heads k u) :
    (f.err b role u y i) ^ 2 ≤ power f b y i := by
  unfold power
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  refine le_trans ?_ (single_le_sum ?_ (mem_univ role))
  · refine le_trans ?_ (single_le_sum ?_ (mem_range.mpr (Nat.lt_succ_of_le hu)))
    · rw [ite_eq_left hi]
    · intro _ _; split <;> positivity
  · intros; exact sum_nonneg fun _ _ => by split <;> positivity

lemma drift0 z : 0 ≤ drift f p z := Real.sqrt_nonneg _

lemma drift_sq z :
    drift f p z ^ 2 = ∑ i ∈ slots p z.1, power f z.1.1 z.2 i :=
  Real.sq_sqrt (sum_nonneg fun i _ => power0 f z.1.1 z.2 i)

lemma drift_power z {i} (hi : i ∈ slots p z.1) :
    power f z.1.1 z.2 i ≤ drift f p z ^ 2 := by
  rw [drift_sq]
  exact single_le_sum (fun i _ => power0 f z.1.1 z.2 i) hi

lemma drift_load z {i} (hi : i ∈ slots p z.1) :
    (f.load (z.1.1, z.2, i) : ℝ) ≤ drift f p z :=
  le_of_sq_le_sq ((power_load ..).trans (drift_power f p z hi)) (drift0 ..)

/-- Drift covers forecast error for any packet with head in this box. -/
lemma packet_vol z role u i (hu : u ≤ k) (hi : i ∈ heads k u) (ha : i ∈ slots p z.1) :
    |(∑ j ∈ packet u i, (f.vol (z.1.1, z.2, j) role : ℝ)) - 2 ^ u * f.rate z.1.1 role|
      ≤ drift f p z := by
  have h := (power_err f z.1.1 role u z.2 i hu hi).trans (drift_power f p z ha)
  rw [Fabric.err, sum_sub_distrib, sum_const, nsmul_eq_mul, card_packet hu hi] at h
  push_cast at h
  exact le_of_sq_le_sq (by rwa [sq_abs]) (drift0 ..)

end

/-! ## Global estimates -/

section
omit [AddCommGroup Y]

lemma xscale0 : 0 ≤ xscale f := by unfold xscale; positivity

lemma N0 : 0 ≤ N f p := sum_nonneg fun z _ => occ0 f p z

lemma energy0 {X : Type} [Fintype X] (f : Fabric D B X) :
    0 ≤ f.energy := by unfold Fabric.energy; positivity

lemma V0 {X : Type} [Fintype X] (f : Fabric D B X) :
    0 ≤ f.V := Real.sqrt_nonneg _

lemma V_sq {X : Type} [Fintype X] (f : Fabric D B X) :
    f.V ^ 2 = f.n * f.energy :=
  Real.sq_sqrt (mul_nonneg (by positivity) (energy0 f))

lemma sum_power : (∑ z : B × Y × Vec k, power f z.1 z.2.1 z.2.2) =
    f.energy + f.loss := by
  unfold power Fabric.energy Fabric.loss
  rw [sum_add_distrib]
  congr 1
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [sum_comm (γ := Vec k) (α := Option (Port D))]
  rw [sum_comm]
  refine sum_congr rfl fun role _ => ?_
  simp_rw [sum_comm (γ := Vec k) (α := ℕ)]
  rw [sum_comm]
  simp

end

omit [Fintype D] in
lemma sum_slots (ok : p.Valid f.graph) (c : B × Y × Vec k → ℝ) :
    (∑ z : Box g B Y, ∑ i ∈ slots p z.1, c (z.1.1, z.2, i)) = ∑ z, c z := by
  simp only [Fintype.sum_prod_type, slots, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp [ok.partition]

lemma sum_wt (ok : p.Valid f.graph) (good : f.Good) :
    ∑ z, wt f p z = 2 * (f.W : ℝ) := by
  simp_rw [wt_eq]
  rw [sum_slots f p ok (fun z => (f.load z : ℝ))]
  exact_mod_cast good.sum_load

lemma sum_ow (ok : p.Valid f.graph) : ∑ z, ow f p z = f.W := by
  simp_rw [ow_eq]
  rw [sum_slots f p ok (fun z => ∑ d, (f.w z (d, false) : ℝ))]
  simp [Fabric.W]

/-- Crucial L² control. -/
lemma drift_sum (ok : p.Valid f.graph) (mix : f.Mixed) :
    ∑ z, drift f p z ^ 2 ≤ 9 * (k + 1 : ℝ) * f.energy := by
  simp_rw [drift_sq]
  rw [sum_slots f p ok (fun z => power f z.1 z.2.1 z.2.2), sum_power]
  unfold Fabric.Mixed at mix
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (energy0 f)]

lemma level_sum (good : f.Good) :
    (f.n : ℝ) * f.level ≤ 2 * f.W + f.n := by
  norm_cast
  unfold Fabric.level
  simp_rw [f.total_load, ← Fintype.sum_prod_type, good.sum_load]
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le ..) _

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo
