module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Counting.Till
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass
import OAI.Analysis.Calculus.JetBounds.Special
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Counting

open VortexLayer.Spec Set
open scoped FastVector RealInnerProductSpace

variable {p : TierBudgets}

/-! ## Glazing -/

abbrev full (p : TierBudgets) (f : R2 → ℝ) := ticket p f (topFee p)

def plusBlue (p : TierBudgets) (m : Mark) (f : R2 → ℝ) (k : R2) :=
  max (f (ray m k)) (blue p (k 1))

/-- Either an x or an xy price at full cap, set up for combination with blue. -/
structure Color (p : TierBudgets) where
  mark : Mark
  raw : R2 → ℝ
  kind : mark = .x ∨ mark = .xy
  fair : Fair p raw
  mixed : Fair p (plusBlue p mark raw)
  lamp : Lamp p mark (full p raw)

namespace Color

def whole {f} (hf : Fair p f) : Color p :=
  { mark := .xy
    raw := f
    kind := .inr rfl
    fair := hf
    mixed := ⟨hf.toTariff.join ((blueSolo p).toTariff.comp _ (fun _ _ => rfl)),
      fun k hk => max_le (hf.core k hk) ((blueSolo p).core _ (by payfund [coord k 1, hk])),
      fun k hk => hf.focus k (max_le_iff.mp hk).1⟩
    lamp := hf.full.toLeanFee.lamp }

variable (c : Color p)

abbrev base := full p c.raw
abbrev mix := plusBlue p c.mark c.raw
abbrev glazed := full p c.mix

variable {X : R3} {f : R3 → R3} {A : ℝ}

theorem ground
    (h : Source p c.mark X f c.base A) (hy : Source p .y X f (blueW p) A) :
    Ground p X f A (topFee p) := by
  have h₀ := c.fair.full.ceiling.ge
  rcases c.kind with hm | hm <;> rw [hm] at h
  · exact .split h hy h₀ (blue_valid p).ceiling.ge
  · exact .joint h h₀

theorem glaze (hb : Beam p 1)
    (hg : Ground p X f A (topFee p)) (hy : Source p .y X f (blueW p) A)
    (h : ∀ k, OnGrid k → ∃ m u, Source p m X f u A ∧
      c.base.cost (ray c.mark k) ≤ u.cost (ray m k) + 1) :
    Bound c.glazed .xy X f (p.tierBudget 229100 * A) := by
  refine (blend hb zero_le_one (by rwa [c.mixed.full.ceiling]) ?_).mono
    (by payfund [hy.nonneg, Real.exp_one_lt_three])
  intro k hk
  rw [c.mixed.full.charge k hk, plusBlue]
  rcases max_choice (c.raw (ray c.mark k)) (blue p (k 1)) with he | he
  · rw [he, ← c.fair.full.charge _ (grid_ray hk _)]
    exact h k hk
  refine ⟨_, _, hy, ?_⟩
  rw [he, (blue_valid p).charge _ (grid_ray hk _), twin_y (blueSolo p).toTariff]
  exact le_add_of_nonneg_right zero_le_one

theorem dye (hb : Beam p 1)
    (h : Source p c.mark X f c.base A) (hy : Source p .y X f (blueW p) A) :
    Bound c.glazed .xy X f (p.tierBudget 229100 * A) :=
  c.glaze hb (c.ground h hy) hy (fun _ _ => ⟨_, _, h, le_add_of_nonneg_right zero_le_one⟩)

/-- Going back to the unglazed price. -/
theorem plain : Tweak c.base c.glazed (ray c.mark) 0 :=
  c.mixed.full.tweak c.fair.full _ (fun _ hk => grid_ray hk _) (by simp)
    (fun k _ => by rw [add_zero]; exact le_max_left ..)

end Color

namespace Mint
variable (m : Mint p) {X : R3} {f : R3 → R3} {A : ℝ}

/-- Full-cap order fee (on x). -/
def stripe (j : ℕ) : Color p where
  mark := .x
  raw := twin (m.orderFee j)
  kind := .inl rfl
  fair := (m.orderSolo j).both
  mixed := by
    unfold plusBlue
    simp only [twin_x (m.orderFee_ok j)]
    exact (m.orderSolo j).pair (blueSolo p)
  lamp := (m.orderSolo j).both.full.lamp (m.orderSolo j) _

/-- Upgrade: install full cap after scrub, appealing to the red estimate
to pay at very high frequencies. -/
theorem scrub (hb : Beam p 1) {j} (hj : j ≤ p.rounds)
    (h : Source p .x X f (m.head j) A)
    (hx : Source p .x X f (redW p) A)
    (hy : Source p .y X f (blueW p) A) :
    Bound (m.stripe j).glazed .xy X f (p.tierBudget 229100 * A) := by
  refine (m.stripe j).glaze hb (.split hx hy (red_valid p).ceiling.ge
    (blue_valid p).ceiling.ge) hy ?_
  intro k hk
  rcases le_total (topFee p) (red p (k 0)) with high | low
  · refine ⟨_, _, hx, ((m.stripe j).fair.full.bound _).trans ?_⟩
    rw [(red_valid p).charge _ (grid_ray hk _), twin_x (redSolo p).toTariff, min_eq_left high]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨_, _, h, ((m.orderSolo j).both.full.upper (grid_ray hk .x)).trans ?_⟩
  rw [(m.head_valid hj).charge _ (grid_ray hk _), twin_x (m.orderFee_ok _), ← min_add_add_right]
  exact le_min (m.order_bound j (red_low low)) (le_add_of_nonneg_right zero_le_one)

end Mint

/-! ## Diagonal coordinates -/

/-- Change in frequency on pulling a field back along
`(x,y) ↦ (x + face b * y, y)`. -/
def slant (b : Bool) (k : R2) : R2 := !₂[k 0, k 1 + face b * k 0]

theorem grid_slant (b k) (hk : OnGrid k) : OnGrid (slant b k) := by
  refine grid (hk.node 0) ((hk.node 1).add ?_)
  cases b
  · simpa [face] using hk.node 0
  · simpa [face] using (hk.node 0).neg

/-- Component along the tilted line: decomposing the frequency into
the sum of two, one each line. -/
def diag (b : Bool) (k : R2) := (k 0 + face b * k 1) / 2

theorem diag_add (b) (k l) : diag b (k + l) = diag b k + diag b l := by
  simp only [diag, PiLp.add_apply]; ring

theorem diag_sum (b) (k : R2) : k 0 = diag b k + diag (!b) k := by
  rw [diag, diag, face_not]; ring

theorem diag_sub (b) (k : R2) : k 1 = face b * (diag b k - diag (!b) k) := by
  rw [diag, diag, face_not]
  linear_combination -k 1 * face_sq b

theorem abs_diag_le (b k) : |diag b k| ≤ ‖k‖ := by
  unfold diag; pay [face_abs b, coord k 0, coord k 1]

theorem diag_bound_x (b k) : |k 0| ≤ 2 * |diag b k| + |k 1| := by
  have e : k 0 = 2 * diag b k - face b * k 1 := by rw [diag]; ring
  rw [e]
  exact (abs_sub ..).trans_eq (by norm_num [abs_mul, face_abs])

/-! ## Common price, and bonuses -/

structure Bonus (p : TierBudgets) (B : ℝ → ℝ) : Prop extends Tariff B where
  tiny {x} (hx : |x| ≤ p.κ ^ (0.9821 : ℝ)) : B x ≤ 0.01

namespace Mint

variable (m : Mint p) (j : ℕ)

/-- The price shared between seats. -/
def common (k) := m.orderFee j (diag false k) + m.orderFee j (diag true k)

theorem shared (k) (b) : m.common j k =
    m.orderFee j (diag b k) + m.orderFee j (diag (!b) k) := by
  cases b
  · rfl
  · exact add_comm ..

theorem branch (b k) :
    m.orderFee j (diag b k) ≤ m.common j k := by
  rw [shared m j k b]
  exact le_add_of_nonneg_right ((m.orderFee_ok j).nonneg _)

theorem center_fee {k} (hk : ‖k‖ ≤ p.κ ^ (0.9823 : ℝ)) :
    m.common j k ≤ 0.02 := by
  have hk' := hk.trans (by payfund [] : _ ≤ p.κ ^ (0.9827 : ℝ))
  have h b := m.tiny_orderFee j ((abs_diag_le b k).trans hk')
  exact (add_le_add (h _) (h _)).trans (by norm_num)

theorem common_fair : Fair p (m.common j) where
  toTariff := ((m.orderFee_ok j).comp _ (diag_add _)).plus
    ((m.orderFee_ok j).comp _ (diag_add _))
  core k hk := (m.center_fee j (by payfund [hk])).trans (by norm_num)
  focus k hk := by
    have hd b := (m.orderSolo j).focus _ ((m.branch j b k).trans hk)
    apply focus_box
    · rw [diag_sum false]; payfund [hd false, hd (!false)]
    · rw [diag_sub false]; payfund [hd false, hd (!false), face_abs false]

/-- Fee on a row where we additionally protect the diagonal
frequency *other* than b (as if late tilt gives line b). -/
def reserved (b : Bool) (B : ℝ → ℝ) (k) := m.common j k + B (diag (!b) k)

variable {B : ℝ → ℝ}

theorem retained (hB : Bonus p B) (b k) : m.common j k ≤ m.reserved j b B k :=
  le_add_of_nonneg_right (hB.nonneg _)

theorem reserved_center (b) {k} (hk : ‖k‖ ≤ p.κ ^ (0.9823 : ℝ))
    (hd : B (diag (!b) k) ≤ 0.01) : m.reserved j b B k ≤ 1 :=
  (add_le_add (m.center_fee j hk) hd).trans (by norm_num)

theorem reserved_small (b) (hB : Bonus p B) {k} (hk : ‖k‖ ≤ p.κ ^ (0.9821 : ℝ)) :
    m.reserved j b B k ≤ 1 :=
  m.reserved_center j b (by payfund [hk]) (hB.tiny ((abs_diag_le ..).trans hk))

theorem reserved_fair (b) (hB : Bonus p B) : Fair p (m.reserved j b B) where
  toTariff := (m.common_fair j).toTariff.plus (hB.toTariff.comp _ (diag_add _))
  core _ hk := m.reserved_small j b hB (by payfund [hk])
  focus k hk := (m.common_fair j).focus k ((m.retained j hB b k).trans hk)

/-- Wiggle y within blue's low width at negligible cost. -/
theorem vertical (b) (hB : Bonus p B) (k l : R2) (he : k 0 = l 0)
    (hy : |k 1 - l 1| ≤ p.κ ^ (0.9821 : ℝ)) :
    m.reserved j b B k ≤ m.reserved j b B l + 1 := by
  refine ((m.reserved_fair j b hB).bump k l).trans
    (add_le_add_right (m.reserved_small j b hB ?_) _)
  have : k - l = (k 1 - l 1) • unitVec 1 := by ext i; fin_cases i <;> simp [he]
  simpa [this, norm_smul] using hy

/-- After an affine shear, diagonal !b is so small that we can pay
for both diagonals, with the bonus there. -/
theorem affine_shift (b) (hB : Bonus p B) :
    Tweak (full p (m.reserved j b B)) (m.stripe j).glazed (slant b) 1 := by
  refine (m.stripe j).mixed.full.tweak (m.reserved_fair j b hB).full _
    (grid_slant b) (le_add_of_nonneg_right zero_le_one) fun k hk => ?_
  let l : R2 := !₂[k 0, face b * k 0]
  have e : diag (!b) l = 0 := by
    simp [diag, l, face_not, ← mul_assoc, ← sq, face_sq]
  have f : diag b l = k 0 := by simpa [e] using! (diag_sum b l).symm
  have hy : |slant b k 1 - l 1| ≤ p.κ ^ (0.9821 : ℝ) := by
    simpa [slant, l] using blue_low (max_le_iff.mp hk).2
  refine (m.vertical j b hB (slant b k) l rfl hy).trans (add_le_add_left ?_ _)
  rw [reserved, shared m j l b, e, f, hB.zero, (m.orderFee_ok j).zero, add_zero, add_zero]
  exact (twin_x (m.orderFee_ok j) k).symm.trans_le (le_max_left ..)

/-! ### After mask in the non-affine tilt case ("dark")

Linear bonus to force narrow spectrum to very high accuracy:
after the mask both diagonals are charged and one is narrow;
subsequent y heat also forces narrow y, hence narrow in both.
-/

def shadow (p : TierBudgets) (x : ℝ) := 0.01 * (p.κ ^ (0.9821 : ℝ))⁻¹ * |x|

theorem for_mask (p : TierBudgets) : Bonus p (shadow p) where
  toTariff := Tariff.absVal.scale (by payfund [])
  tiny hx := by unfold shadow; payfund [hx]

def dark : Color p := .whole (m.reserved_fair j true (for_mask p))

theorem dark_narrow {k} (hk : k ∈ (m.dark j).glazed.low) :
    ‖k‖ ≤ p.κ ^ (0.98211 : ℝ) := by
  obtain ⟨_, _, h⟩ := (m.dark j).mixed.full.cheap hk
  obtain ⟨hd, hy⟩ := max_le_iff.mp h.le
  have hx : shadow p (diag false k) ≤ topFee p :=
    (le_add_of_nonneg_left ((m.common_fair j).nonneg k)).trans hd
  unfold shadow at hx
  have hy' := blue_low hy
  refine (norm_box (r := p.κ ^ (0.982105 : ℝ)) ?_ (by payfund [hy'])).trans (by payfund [])
  payfund [hx, hy', diag_bound_x false k]

/-! ### For communication -/

abbrev sharedW := full p (m.common j)

/-- Full strength: charge the initial ramp on the opposite diagonal. -/
abbrev strong (b : Bool) := full p (m.reserved j b (m.ramp 0))

theorem for_tilt : Bonus p (m.ramp 0) :=
  ⟨m.ramp_ok 0, fun hx => m.tiny_ramp 0 (by payfund [hx])⟩

theorem strong_fair (b) : Fair p (m.reserved j b (m.ramp 0)) :=
  m.reserved_fair j b m.for_tilt

theorem strong_width (b) :
    Allows (m.strong j b) (p.κ ^ (0.9823 : ℝ)) :=
  (m.strong_fair j b).full.width fun _ hk =>
    m.reserved_center j b hk (m.tiny_ramp 0 ((abs_diag_le ..).trans (by payfund [hk])))

theorem to_shared (b) : Cheaper (m.sharedW j) (m.strong j b) 1 :=
  (m.strong_fair j b).full.saves (m.common_fair j).full le_rfl (m.retained j m.for_tilt b)

def guard := m.N - 110 * β p

theorem guard_lo : 1000 * β p ≤ m.guard := by
  rw [guard, le_sub_iff_add_le]
  payfund []

/-- The reduced bonus. -/
def reduced (x) := min m.guard (m.ramp 0 x)

theorem for_seat : Bonus p m.reduced :=
  ⟨m.for_tilt.toTariff.clip (by payfund [m.guard_lo]),
    fun hx => min_le_of_right_le (m.for_tilt.tiny hx)⟩

def seat (b : Bool) : Color p := .whole (m.reserved_fair j b m.for_seat)

theorem retain (b) : Cheaper (m.seat j b).base (m.strong j b) 1 :=
  (m.strong_fair j b).full.saves (m.reserved_fair j b m.for_seat).full le_rfl
    (fun _ => add_le_add_right (min_le_right ..) _)

theorem surcharge (b) :
    Cheaper (m.seat j b).base (m.sharedW j) (p.E ^ 27 * p.b ^ 105) := by
  refine ⟨m.guard, (m.common_fair j).full.tweak (m.seat j b).fair.full id (fun _ => id)
    (le_add_of_nonneg_right (by payfund [m.guard_lo]))
    (fun _ _ => add_le_add_right (min_le_left ..) _), ?_⟩
  rw [guard, Real.exp_sub]
  payfund []

/-! ## Entering amplification -/

theorem refill (x) : m.tag 0 x ≤ m.reduced x + 110 * β p := by
  rw [tag, owed, accrued_zero, sub_zero, reduced, ← min_add_add_right, guard, sub_add_cancel]
  exact min_le_min le_rfl (le_add_of_nonneg_right (by payfund []))

/-- Once y has narrowed down, both diagonal frequencies are close to x/2
on cheap modes. Thus we can pay twice the order fee there and (after a
budget increase) the initial tag. -/
theorem enter_amp (b) :
    Tweak (m.amp j 0) (m.seat j b).glazed (ray .x) (111 * β p) := by
  have h := m.amp_valid j (Nat.zero_le _)
  rw [cap, accrued_zero, sub_zero] at h
  refine (m.seat j b).mixed.full.tweak h _ (fun _ hk => grid_ray hk _)
    (le_add_of_nonneg_right (by payfund [])) ?_
  intro k hk
  rw [twin_x (m.ampSolo j (Nat.zero_le _)).toTariff]
  have hy := blue_low (max_le_iff.mp hk).2
  have hw := m.vertical j b m.for_seat (ray .x k) k rfl (by simpa [ray])
  rw [reserved, common] at hw
  simp only [show ∀ s, diag s (ray .x k) = k 0 / 2 by simp [diag, ray]] at hw
  refine le_trans ?_ (add_le_add_left
    (show m.reserved j b m.reduced k ≤ (m.seat j b).mix k from le_max_left ..) _)
  rw [ampFee]
  linarith only [hw, m.refill (k 0 / 2), β_lo p]

/-! ## Low-price geometry for sieve readouts -/

variable {j : ℕ} {k : R2}

/-- Under the strong bonus, opposite diagonal narrow. -/
theorem strip (b) (h : m.reserved j b (m.ramp 0) k ≤ topFee p) :
    |diag (!b) k| ≤ p.κ ^ (0.9826 : ℝ) :=
  m.near_ramp (Nat.zero_le _) ((le_add_of_nonneg_left ((m.common_fair j).nonneg _)).trans h)

/-- So cannot come near a high doubled carrier. -/
theorem off_double (b)
    (h : m.reserved j b (m.ramp 0) k < topFee p) :
    OffDouble p m.Λ j k := by
  have hd := m.strip b h.le
  intro l hl hn
  have hg := Tuned.gap m.list (j + 1) hl m.list.zero hn
  rw [carrier_zero, sub_zero] at hg
  by_contra! hh
  rw [← sub_sub_cancel (k 0) (carrier p (j + 1) l)] at hg
  payfund [hg, hd, hh, diag_bound_x (!b) k]

/-- At lower common fee, narrow near a diagonal implies near a carrier there. -/
theorem on_line (hj : j ≤ p.rounds) (h : m.common j k < 150 * β p) (b)
    (hd : |diag (!b) k| ≤ band p j) :
    OnDiag p m.Λ j b k := by
  obtain ⟨l, hl, hx⟩ := order_near ((m.branch j b k).trans_lt h)
  refine ⟨l, hl, ?_, ?_⟩
  · rw [diag_sum b, add_sub_right_comm]
    payfund [hx, hd, band_hi hj]
  · rw [diag_sub b, ← mul_sub, sub_right_comm]
    payfund [hx, hd, band_hi hj, face_abs b]

/-- So must be near one of these. -/
theorem on_either (hj : j ≤ p.rounds) (h : m.common j k < 150 * β p) :
    OnEither p m.Λ j k := by
  obtain ⟨s, hd⟩ : ∃ s, |diag s k| ≤ band p j := by
    by_contra! hd
    have hi s : 100 * β p ≤ m.orderFee j (diag s k) := by
      have lo : 1 ≤ m.order j (diag s k) := le_of_not_gt fun ho => (hd s).not_ge (low_order ho)
      exact (le_mul_of_one_le_right (by payfund []) lo).trans (m.of_order j _)
    unfold common at h
    linarith only [h, hi false, hi true, β_lo p]
  exact ⟨_, m.on_line hj h (!s) (by simpa)⟩

/-- With reduced bonus, forced orientation. -/
theorem on_seat (hj : j ≤ p.rounds) (b) (h : m.reserved j b m.reduced k < 150 * β p) :
    OnDiag p m.Λ j b k := by
  refine m.on_line hj ((m.retained j m.for_seat b k).trans_lt h) b ?_
  have low : m.reduced (diag (!b) k) < 150 * β p :=
    (le_add_of_nonneg_left ((m.common_fair j).nonneg _)).trans_lt h
  have hi : 150 * β p ≤ m.guard := by payfund [m.guard_lo]
  have lo := ((min_lt_iff.mp low).resolve_left hi.not_gt).le
  exact (m.near_ramp (Nat.zero_le _) (lo.trans (by payfund []))).trans (by payfund [])

end Mint

namespace Mint
variable {X : R3} {f : R3 → R3} {g : R2 → ℝ} (m : Mint p)

/-- Leak smaller even than the initial signal level. -/
theorem tight (hg : Fair p g) (hf : Bound (full p g) .xy X f (p.b ^ (-102 : ℝ)))
    {keep : R2 → Prop} (h : ∀ k, g k < topFee p → keep k) :
    Sieve p .xy X f keep (m.s.μ * p.b ^ 10) :=
  hg.full.sieve hf le_rfl h (by payfund []) (by rw [topFee, ← p.bond_eq]; payfund [])

theorem narrow_glaze (j b)
    (hf : Bound (m.seat j b).glazed .xy X f (p.b ^ (-102 : ℝ))) :
    Sieve p .xy X f (fun k => |k 1| ≤ narrow p) (m.s.μ * p.b ^ 10) := by
  refine m.tight (m.seat j b).mixed hf (fun k hk => ?_)
  payfund [blue_low (max_lt_iff.mp hk).2.le]

end Mint

/-! ## Pulling across shears

Aperture is fixed in terms of an absolute profile bound (`Stencil C`).
We compose on this smaller window; in `Sort` we then multiply by the
Jacobian matrix factor and glue to recover a whole window.
-/

def aperture (C : ℝ) := (C ^ 8)⁻¹
attribute [trop_rule] aperture.eq_1

/-- Readiness for fee transitions. -/
structure Ready (m : Mint p) (C : ℝ) : Prop where
  stencil : Stencil C
  affordable : C ≤ p.tierBudget 0
  plates : Plates m.s p.hard
  beam : Beam p 1
  spot : Beam p (aperture C)
  fees : FeeRule p

/-- Within this lane, can pull an xy estimate across the shear. -/
def Warp (m : Mint p) (C y : ℝ) (g : Shear) (w u : Weight) :=
  ∀ (Y : R3), |Y 1 - y| ≤ p.V ^ (0.099 : ℝ) →
  ∀ {f : R3 → R3} {H}, Bound w .xy (g.back m.s Y) f H →
    BoundOn u (disk (aperture C)) (plot .xy Y (fun X => f (g.back m.s X)))
      (p.tierBudget 227000 * H)

/-! ### Affine branch -/

def skew (b : Bool) (z : R2) := z + (face b * z 1) • unitVec 0

theorem skew_adj (b k z) : ⟪k, skew b z⟫ = ⟪slant b k, z⟫ := by
  simp [skew, slant, ← dot_eq_inner, dot, Fin.sum_univ_two]
  ring

theorem skew_maps {r} (hr : r ≤ 1) (b) :
    MapsTo (skew b) (disk r) (cube2 2) := by
  intro z hz
  refine cube_of ((norm_add_le ..).trans ?_)
  rw [norm_smul, norm_unitVec, mul_one, norm_mul, norm_face, one_mul]
  have h := (mem_disk.mp hz).trans hr
  exact (add_le_add h ((coord z 1).trans h)).trans (by norm_num)

theorem embed_zero (u : ℝ) : Mark.xy.embed (u • unitVec 0) = u • unitVec 0 := by
  simp [embed_xy]

theorem add_embed_y (X z) : (X + Mark.xy.embed z) 1 = X 1 + z 1 := by
  simp [embed_xy]

/-- Affine along a y lane, on each plot. -/
def Flat (s : Setting p) (g : Shear) (b : Bool) (Y : ℝ) : Prop :=
  ∀ X : R3, |X 1 - Y| ≤ p.V ^ (0.099 : ℝ) → ∀ z ∈ cube2 2,
    g.back s (X + Mark.xy.embed z) =
      g.back s X + Mark.xy.embed (skew b z)

theorem flat (s : Setting p) (g : Shear) (b Y)
    (F : ℝ → ℝ) (u v) (he : u * v = -face b)
    (hf : ∀ t, |t - Y / p.stripe| ≤ 0.01 →
      F t = F (Y / p.stripe) + v * (t - Y / p.stripe))
    (hj : ∀ X, g.jump s X = (p.stripe * u * F (X 1 / p.stripe)) • unitVec 0) :
    Flat s g b Y := by
  intro X hX z hz
  rw [Shear.back, Shear.back, hj, hj, add_embed_y, skew, map_add, embed_zero]
  have ht :
      p.stripe * u * F ((X 1 + z 1) / p.stripe) =
      p.stripe * u * F (X 1 / p.stripe) - face b * z 1 := by
    rw [hf _ ?_, hf (X 1 / p.stripe) ?_, add_div]
    · linear_combination
        z 1 * he + u * v * (mul_div_cancel₀ (z 1) (by payfund [] : p.stripe ≠ 0))
    · rw [← sub_div]; payfund [hX]
    · rw [← sub_div, add_sub_right_comm]; payfund [hz.2, hX]
  rw [ht, sub_smul]; abel

variable {m : Mint p} {C y : ℝ} {g : Shear}

namespace Ready
variable (h : Ready m C)
include h

/-- On each y lane at least one shear acts by the affine skew. -/
theorem fork (a Y) :
    (∃ b, Flat m.s (.tilt a) b Y) ∨ Flat m.s .mask true Y := by
  rcases h.stencil.safety (Y / p.stripe) with ⟨b, hb⟩ | hb
  · exact Or.inl ⟨!(xor a b), flat _ _ _ _ _ (face a) _
      (by simp [face_not, face_xor]) hb (fun _ => rfl)⟩
  exact Or.inr (flat _ _ _ _ maskProfile 1 1 (by norm_num [face])
    (by simpa) (fun _ => by rw [mul_one]; rfl))

theorem narrow : aperture C ≤ 1 := by payfund [h.stencil.big]

theorem disk_cube : disk (aperture C) ⊆ cube2 2 :=
  fun _ hz => cube_of ((mem_disk.mp hz).trans (h.narrow.trans one_le_two))

theorem affine (j) {b B} (hf : Flat m.s g b y) (hB : Bonus p B) :
    Warp m C y g (m.stripe j).glazed (full p (m.reserved j b B)) := by
  intro Y hy f H hw
  have ht := m.affine_shift j b hB
  refine ((pull hw (skew_adj b) (skew_maps h.narrow b) ht).congr ?_).mono
    (by payfund [Real.exp_one_lt_three, hw.nonneg])
  intro z
  simp only [plot, hf Y hy z (h.disk_cube z.property)]

end Ready

/-! ### Non-affine branch

At tilt, if we used the mask to reduce to a narrow central band,
we can act on each low wave by Gevrey estimates.
-/

def shove (p : TierBudgets) (a : Bool) (X : R3) (z : R2) :=
  (p.stripe * face a) * tiltProfile (X 1 / p.stripe + p.stripe⁻¹ * z 1)

/-- The pullback displacement within a horizontal plot. -/
def bend (p : TierBudgets) (a : Bool) (X : R3) (z : R2) :=
  z - (shove p a X z - shove p a X 0) • unitVec 0

theorem back_bend (s : Setting p) (a X z) :
    (Shear.tilt a).back s (X + Mark.xy.embed z) =
      (Shear.tilt a).back s X + Mark.xy.embed (bend p a X z) := by
  rw [bend, map_sub, embed_zero]
  simp only [Shear.back, Shear.jump, Shear.u, shove, add_embed_y, mul_add,
    div_eq_inv_mul, PiLp.zero_apply, mul_zero, add_zero, sub_smul]
  abel

namespace Ready
variable (h : Ready m C) (a : Bool) (X : R3)
include h

theorem shove_jet (k z) :
    JetBoundAt k 2 (p.stripe / C) (shove p a X) z (p.stripe * C) := by
  let L : R2 →L[ℝ] ℝ := p.stripe⁻¹ • EuclideanSpace.proj 1
  refine (((h.stencil.tilt.jet k (X 1 / p.stripe + L z)).pull L ?_).const_smul
    (p.stripe * face a)).weaken ?_
  · unfold L; rw [norm_smul]
    payfund [h.stencil.big, norm_euc_proj_le (𝕜 := ℝ) (1 : Fin 2)]
  · payfund [h.stencil.big, face_abs a]

theorem bend_jet (k) :
    JetBoundOn k 2 (p.stripe / C) (bend p a X) (disk 6) (p.stripe * C ^ 5) := by
  intro z hz
  refine (JetBoundAt.id.sub (((h.shove_jet a X k z).sub
    (JetBoundAt.const (shove p a X 0))).smul (JetBoundAt.const (unitVec 0)))).weaken ?_
  rw [norm_unitVec]
  payfund [mem_disk.mp hz, (h.shove_jet a X k 0).norm_le, h.stencil.big]

theorem bend_maps :
    MapsTo (bend p a X) (disk (aperture C)) (cube2 2) := by
  intro z hz
  have h1 : z ∈ disk 6 := mem_disk.mpr (by payfund [mem_disk.mp hz, h.narrow])
  have ht := (h.bend_jet a X 1).norm_sub_le (by payfund [h.stencil.big]) le_rfl
    (convex_closedBall ..) h1 (mem_disk.mpr (by norm_num) : 0 ∈ disk 6)
  rw [show bend p a X 0 = 0 by simp [bend], sub_zero, sub_zero] at ht
  exact cube_of (by payfund [ht, mem_disk.mp hz, h.stencil.big])

theorem bent_wave {k : R2} (hk : ‖k‖ ≤ p.κ ^ (0.98211 : ℝ)) (φ n) :
    JetBoundOn n 2 (p.κ ^ (0.9822 : ℝ))⁻¹ (fun z => wave k φ (bend p a X z)) (cube2 3) 3 := by
  intro z hz
  have hj := (h.bend_jet a X n z (mem_disk.mpr
    ((norm_box hz.1 hz.2).trans (by norm_num)))).map (innerSL ℝ k)
  rw [innerSL_apply_norm] at hj
  refine jetAt_cos.comp' (hj.smooth.add contDiffAt_const) ?_
  refine (jetSeminorm_add_const hj.smooth φ).trans_le ?_
  refine (hj.taper (by payfund []) (by payfund [h.stencil.big, h.affordable])).trans ?_
  payfund [hk, h.stencil.big, h.affordable]

/-- Nonlinear pull: after paying the dark fee we can transition to
any orientation. -/
theorem dark (j b) :
    Warp m C y (.tilt a) (m.dark j).glazed (m.strong j b) := by
  intro X _ f H hf
  unfold plot
  simp_rw [back_bend]
  have hw := (m.strong_fair j b).full
  refine SheetBound.transfer hf (fun z => ⟨_, h.bend_maps a X z.property⟩)
    (fun _ => ContinuousLinearMap.id ℝ _) _ (by payfund []) ?_
  intro A g hg
  change BoundOn (m.strong j b) (disk (aperture C)) (fun z => g (bend p a X z))
    (p.tierBudget 227000 * A)
  have ha := hg.nonneg
  refine hg.low_cases ?_ ?_
  · intro u ht
    refine sheet_tiny (by payfund [ha]) (fun z => (ht _).trans ?_)
    rw [hw.ceiling, (m.dark j).mixed.full.ceiling]
    payfund [ha]
  · intro k hk φ v hv
    have he : BoundOn (m.strong j b) (cube2 2)
        (fun z => wave k φ (bend p a X z)) (p.tierBudget 227000 * 1) :=
      h.fees.gev hw.toNice (by payfund []) (by payfund [])
        ((m.strong_width j b).mono (by payfund []))
        (fun n => (h.bent_wave a X (m.dark_narrow j hk) φ n).weaken (by payfund []))
        (fun _ _ => abs_wave_le ..)
    refine ((restrict he h.disk_cube).smul ((sheet _ _).const v)).mono ?_
    have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((m.dark j).glazed.cost_nonneg k))
    rw [sheet_loss]
    payfund [ha, hv, hx]

end Ready

end VorticityPreparation.LayerGeneration.Purify.Counting

end

end OAI.MathematicalPhysics.NavierStokes
