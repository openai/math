module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalSob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoMatcalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Some algebra with temporal weights

Tools for the argument controlling arbitrarily high temporal frequencies.
Polynomial bounds suffice at many points in that argument; the key is
tracking losses and gains of temporal derivatives.

* `Nimble`: a domain (all temporal derivatives); `Swift`: readiness.
* `Tier`, `Dust`: polynomial and negligible bounds on vectors.
* `Cost`: polynomial operator estimate on given pair of Sobolev exponents.
* `Flight`: a calculus with a finite range of exponents (see discussion below).
  E.g. `Flight (-1) 0` for operator of order -1 and
  `Flight 1 1` for a time derivative.

Example usage (see variables below):
```
example (ha : Flight (-1) 0 A) (hb : Flight 1 1 B) :
    Flight 0 1 (A ⊚ B† - B ⊚ A†) := by
  charge [ha, hb]
  all_goals norm_num

example (ha : Flight 0 0 A) (hc : Flight 0 0 C) (hx : Nimble x) :
    Ev ((C ⊚ A ⊚ A† ⊚ A) x = (C ⊚ A) (A† (A x))) := by
  matcalc using [ha.swift, hc.swift, hx]

example (ha : Flight (-1) 0 A) (hb : Flight 1 1 B) (hc : Flight 0 0 C)
    (hx : Dust (-1) x) :
    Dust 0 (C ((A ⊚ B† - B ⊚ A†) (A x))) := by
  charge [ha, hb, hc, hx] <;> norm_num
```
When using `charge` to obtain a vector estimate, it asks for operator
`Cost` bounds and on leaves (and daggers) it can get those bounds by
`Flight`. To go to `Flight` immediately instead (e.g., when the hint
is already a `Flight` bound on a **compound** operator), pass
`Flight.cost` as one of the hints. Likewise for `Swift` via `Flight.swift`.
As usual make sure any metavariables (here mainly Sobolev exponents,
orders, widths) are inferable, or fill them in manually (this can be
needed e.g. for zero terms).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RM.Charge Ultra.Auction
open RM Ultra Micro

variable [Request] [Design] [Scene]

/-- Index types in use, tagged with their temporal weights. -/
class RateTag (ι : Type) where
  rate [UIdx] : SobWt ι

export RateTag (rate)

instance cylRateTag {I : Type} : RateTag (CIdx × I) where rate := temp
instance torRateTag {I : Type} : RateTag (Λ 4 × I) where
  rate := ⟨fun p => br (freq p.1 0), fun _ => one_le_br _⟩

variable {ι κ μ : Type} [RateTag ι] [RateTag κ] [RateTag μ]

/-- A test domain. No bounds. -/
def Nimble (x : Hy (Arr ι)) : Prop := ∀ s : ℝ, Ev (Fits (rate s) x)

abbrev Swift (A : Hy (MatOp ι κ)) : Prop := Ready Nimble Nimble A

/-- Costs a polynomial as map from r to s temporal derivatives. -/
def Cost (r s : ℝ) (A : Hy (MatOp ι κ)) : Prop :=
  OMB coarse (rate r) (rate s) A 1

def Tier (s : ℝ) (x : Hy (Arr ι)) : Prop := OBall coarse (rate s) x 1

def Dust (s : ℝ) (x : Hy (Arr ι)) : Prop := RBall coarse.Little (rate s) x 1

variable {A B : Hy (MatOp ι κ)} {C : Hy (MatOp κ μ)} {x y : Hy (Arr ι)} {r s t : ℝ}

section
omit [Request] [Design] [Scene]

namespace Nimble

theorem dom : TestDom (Nimble (ι := ι)) where
  fin h s := (TestDom.wtDom (rate s)).fin h
  congr hx he s := (TestDom.wtDom (rate s)).congr (hx s) he
  add hx hy s := (TestDom.wtDom (rate s)).add (hx s) (hy s)
  smul c hx s := (TestDom.wtDom (rate s)).smul c (hx s)

theorem congr (hx : Nimble x) (he : Ev (x = y)) : Nimble y := dom.congr hx he

@[charge_rule] theorem zero : Nimble (ι := ι) 0 := dom.zero

@[charge_rule] theorem add (hx : Nimble x) (hy : Nimble y) : Nimble (x+y) := dom.add hx hy

@[charge_rule] theorem neg (hx : Nimble x) : Nimble (-x) := dom.neg hx

@[charge_rule] theorem sub (hx : Nimble x) (hy : Nimble y) : Nimble (x-y) := dom.sub hx hy

@[charge_rule] theorem smul (hx : Nimble x) (c : Hy ℂ) : Nimble (c • x) := dom.smul c hx

@[charge_rule] theorem ap (hx : Nimble x) (hA : Swift A) : Nimble (A x) := hA.ap hx

theorem fits (hx : Nimble x) : Ev (Fits 1 x) := by simpa only [SobWt.zero] using hx 0

@[charge_rule] theorem sum {α : Type*} {l : Finset α} {f : [UIdx] → α → Arr ι}
    (h : ∀ a ∈ l, Nimble (f a)) : Nimble (∑ a ∈ l, f a) := dom.sum h

end Nimble

namespace Swift
open scoped FilterAll

theorem congr (h : Swift A) (he : Ev (A = B)) : Swift B := Ready.congr h he

@[charge_rule] theorem zero : Swift (ι := ι) (κ := κ) 0 := Ready.zero Nimble.dom Nimble.dom

@[charge_rule] theorem one : Swift (ι := ι) (κ := ι) 1 := Ready.one Nimble.dom

@[charge_rule] theorem add (h : Swift A) (k : Swift B) : Swift (A+B) := Ready.add h k

@[charge_rule] theorem neg (h : Swift A) : Swift (-A) := Ready.neg h

@[charge_rule] theorem sub (h : Swift A) (k : Swift B) : Swift (A-B) := Ready.sub h k

@[charge_rule] theorem dag (h : Swift A) : Swift A† := Ready.dag h

@[charge_rule] theorem smul (h : Swift A) (c : Hy ℂ) : Swift (c • A) := Ready.smul h _

@[charge_rule] theorem mul (h : Swift C) (k : Swift A) : Swift (C ⊚ A) := Ready.mul h k

@[charge_rule] theorem sum {α : Type*} {l : Finset α} {f : [UIdx] → α → MatOp ι κ}
    (h : ∀ a ∈ l, Swift (f a)) : Swift (∑ a ∈ l, f a) := Ready.sum Nimble.dom Nimble.dom h

theorem of_maps (m : ℝ) (h : ∀ s : ℝ, Ev (MMaps (rate (s+m)) (rate s) A)) :
    Swift A where
  left := Nimble.dom
  right := Nimble.dom
  ap hx s := filter_all _ => (¡(h s)).ap ¡(hx (s+m))
  adj hy s := by
    filter_upwards [h (-(s+m)), hy (s+m)] with i hm hf
    have ha := hm.dag
    rw [SobWt.inv, SobWt.inv, neg_neg, show -(-(s+m)+m) = s by abel] at ha
    exact ha.ap hf
  law hx hy := by
    filter_upwards [h 0, hx (0 + m), hy (-0)] with i hm hx hy
    exact hm.law hx (by rw [SobWt.inv]; exact hy)

end Swift

end

namespace Cost

theorem omb (h : Cost r s A) : OMB coarse (rate r) (rate s) A 1 := h

theorem congr (h : Cost r s A) (he : Ev (A = B)) : Cost r s B :=
  h.omb.congr he

theorem mono (h : Cost r s A) {r' s' : ℝ} (hr : r ≤ r') (hs : s' ≤ s) :
    Cost r' s' A :=
  h.omb.wmono_ev (.of_forall (rate.mono hr)) (.of_forall (rate.mono hs))

@[charge_adjust] theorem raise (h : Cost r s A) (hr : r ≤ t) :
    Cost t s A := h.mono hr le_rfl

theorem zero : Cost r s (ι := ι) (κ := κ) 0 := RMB.zero

theorem one : Cost s s (ι := ι) (κ := ι) 1 := RMB.one

theorem add (h : Cost r s A) (k : Cost r s B) : Cost r s (A+B) := h.omb.add k.omb

theorem neg (h : Cost r s A) : Cost r s (-A) := h.omb.neg

theorem sub (h : Cost r s A) (k : Cost r s B) : Cost r s (A-B) := h.omb.sub k.omb

theorem dag (h : Cost r s A) : Cost (-s) (-r) A† := by
  simpa only [Cost, SobWt.inv] using h.omb.dag

theorem smul (h : Cost r s A) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) :
    Cost r s (c • A) := by
  simpa only [Cost, mul_one] using h.omb.smul hc

theorem sum {α : Type*} {l : Finset α} {f : [UIdx] → α → MatOp ι κ}
    (h : ∀ a ∈ l, Cost r s (f a)) :
    Cost r s (∑ a ∈ l, f a) := RMB.sum h

theorem mul (h : Cost s t C) (k : Cost r s A) : Cost r t (C ⊚ A) := by
  simpa only [Cost, mul_one] using h.omb.mul k.omb

attribute [charge_rule] zero one add neg sub smul sum mul

end Cost

theorem cost0 : Cost 0 0 A ↔ OMB coarse 1 1 A 1 := by simp only [Cost, SobWt.zero]

namespace Tier

theorem rb (h : Tier s x) : OBall coarse (rate s) x 1 := h

theorem fits (h : Tier s x) : Ev (Fits (rate s) x) := h.rb.fits

theorem congr (h : Tier s x) (he : Ev (x = y)) : Tier s y := h.rb.congr he

@[charge_adjust] theorem mono (h : Tier s x) (hr : r ≤ s) : Tier r x :=
  h.rb.wmono fun i => .of_le (.of_forall ((rate r).pos i).le)
    (.of_forall (rate.mono hr i))

theorem zero : Tier s (ι := ι) 0 := RBall.zero

theorem add (h : Tier s x) (k : Tier s y) : Tier s (x+y) := h.rb.add k.rb

theorem neg (h : Tier s x) : Tier s (-x) := h.rb.neg

theorem sub (h : Tier s x) (k : Tier s y) : Tier s (x-y) := h.rb.sub k.rb

theorem smul (h : Tier s x) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Tier s (c • x) := by
  simpa only [Tier, mul_one] using h.rb.smul hc

theorem sum {α : Type*} {l : Finset α} {f : [UIdx] → α → Arr ι}
    (h : ∀ a ∈ l, Tier s (f a)) :
    Tier s (∑ a ∈ l, f a) := RBall.sum h

theorem ap (hA : Cost r s A) (h : Tier r x) : Tier s (A x) := by
  simpa only [Tier, mul_one] using RBd.ap_right hA.omb h.rb

attribute [charge_rule] zero add neg sub smul sum ap

end Tier

namespace Dust

theorem rb (h : Dust s x) : RBall coarse.Little (rate s) x 1 := h

theorem fits (h : Dust s x) : Ev (Fits (rate s) x) := h.rb.fits

theorem congr (h : Dust s x) (he : Ev (x = y)) : Dust s y := h.rb.congr he

@[charge_adjust] theorem mono (h : Dust s x) (hr : r ≤ s) : Dust r x :=
  h.rb.wmono fun i => .of_le (.of_forall ((rate r).pos i).le)
    (.of_forall (rate.mono hr i))

theorem zero : Dust s (ι := ι) 0 := RBall.zero

theorem add (h : Dust s x) (k : Dust s y) : Dust s (x+y) := h.rb.add k.rb

theorem neg (h : Dust s x) : Dust s (-x) := h.rb.neg

theorem sub (h : Dust s x) (k : Dust s y) : Dust s (x-y) := h.rb.sub k.rb

theorem smul (h : Dust s x) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Dust s (c • x) := by
  simpa only [Dust, mul_one] using h.rb.smul hc

theorem sum {α : Type*} {l : Finset α} {f : [UIdx] → α → Arr ι}
    (h : ∀ a ∈ l, Dust s (f a)) :
    Dust s (∑ a ∈ l, f a) := RBall.sum h

theorem ap (hA : Cost r s A) (h : Dust r x) : Dust s (A x) := by
  simpa only [Dust, mul_one] using RBd.ap_right hA.omb h.rb

attribute [charge_rule] zero add neg sub smul sum ap

end Dust

theorem Dust.tier (h : Dust s x) : Tier s x := h.rb.bound

theorem tier0 : Tier 0 x ↔ OBall coarse 1 x 1 := by simp only [Tier, SobWt.zero]
theorem dust0 : Dust 0 x ↔ RBall coarse.Little 1 x 1 := by simp only [Dust, SobWt.zero]

theorem Tier.norm (h : Tier s x) : wnorm (rate s) x ≲[coarse] 1 := h.rb.norm

theorem Dust.norm (h : Dust s x) : wnorm (rate s) x ≺[coarse] 1 := by
  aprice [h.rb.norm]

theorem Tier.pair (h : Tier (-s) x) (k : Tier s y) : ‖pair x y‖ ≲[coarse] 1 := by
  have h' : OBall coarse (rate s)⁻¹ x 1 := by simpa only [SobWt.inv] using h.rb
  simpa only [mul_one] using h'.pair k.rb

theorem Dust.pair (h : Dust (-s) x) (k : Tier s y) : ‖pair x y‖ ≺[coarse] 1 := by
  have h' : RBall coarse.Little (rate s)⁻¹ x 1 := by simpa only [SobWt.inv] using h.rb
  aprice [h'.pair k.rb]

theorem Dust.pair_right (h : Tier (-s) x) (k : Dust s y) : ‖Micro.pair x y‖ ≺[coarse] 1 := by
  have h' : OBall coarse (rate s)⁻¹ x 1 := by simpa only [SobWt.inv] using h.rb
  aprice [h'.pair_right k.rb]

theorem Tier.weight (h : Tier (s+t) x) : Tier s (weightOp (rate t) x) :=
  rBall_weightOp_iff.mpr (by simpa only [SobWt.add] using h.rb)

theorem Dust.weight (h : Dust (s+t) x) : Dust s (weightOp (rate t) x) :=
  rBall_weightOp_iff.mpr (by simpa only [SobWt.add] using h.rb)

private theorem middle (h : Dust r x) (k : Tier t x) (hs : s ≤ t) (hrs : 2*s ≤ r+t) :
    Dust s x := by
  have h' : Dust (-(t-s)+s) x := h.mono (by linarith)
  have k' : Tier ((t-s)+s) x := k.mono (by linarith)
  have hf := (k.mono hs).fits
  have hp : ‖wpair (rate s) x x‖ ≺[coarse] 1 := h'.weight.pair k'.weight
  have he : Ev (‖wpair (rate s) x x‖ = wnorm (rate s) x ^ 2) := by
    filter_upwards [hf] with i hi
    rw [hi.wpair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact RBall.iff.mpr ⟨hf, by aprice [hp, he]⟩

theorem Dust.up (h : Dust r x) (k : Tier t x) (hs : s < t) : Dust s x := by
  suffices aux : ∀ n : ℕ, Dust (s - n * (t-s)) x → Dust s x by
    obtain ⟨n, hn⟩ := exists_nat_gt ((s-r)/(t-s))
    exact aux n (h.mono (sub_le_comm.mp ((div_lt_iff₀ (sub_pos.mpr hs)).mp hn).le))
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero] using (id : Dust s x → _)
  | succ n ih =>
    have h0 : 0 ≤ n * (t-s) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs.le)
    rw [Nat.cast_succ]
    exact fun hd => ih (middle hd k (by linarith) (by linarith))

/-! ## A small filtered algebra

It will be convenient to use mostly operators of nonpositive order and
occasional positive-order ones such as a time derivative. Many of these
only have been costed in a *finite* range of shifts.

Here is a bookkeeping device with nice algebra properties in spite of this
finite range. `Flight m w` at width zero corresponds (when `m ≤ 0`) to
temporal order `m`, on a fixed interval of Sobolev exponents. The width gives
us some room for using operators of positive order. Order **and** width add
under composition. The point is to carefully define the actual region of
exponent pairs (r,s) we impose bounds at; in particular, to have the expected
variance, we actually use order `min m w`.

Readiness for algebraic operations is included as well.
-/

/-- Controlled order in a finite range (see above). -/
structure Flight (m w : ℝ) (A : Hy (MatOp ι κ)) : Prop where
  swift : Swift A
  nonneg : 0 ≤ w
  path {r s : ℝ} : -6 ≤ s → s+w ≤ 6 → w-6 ≤ r → r ≤ 6 → s + min m w ≤ r → Cost r s A

namespace Flight

variable {m n w v : ℝ}

theorem mk' (ha : Swift A) (hw : 0 ≤ w) (hm : m ≤ w)
    (f : ∀ s : ℝ, |s| ≤ 6 → Cost (s+m) s A) : Flight m w A where
  swift := ha
  nonneg := hw
  path hs hs' _ _ h := (f _ (abs_le.mpr ⟨hs, by linarith⟩)).raise (by rwa [min_eq_left hm] at h)

theorem of_all (hw : 0 ≤ w) (hm : m ≤ w) (f : ∀ s : ℝ, Cost (s+m) s A) : Flight m w A :=
  mk' (.of_maps m fun s => (f s).omb.maps) hw hm fun s _ => f s

theorem level (ha : Swift A) (f : ∀ s : ℝ, |s| ≤ 6 → Cost s s A) : Flight 0 0 A :=
  mk' ha le_rfl le_rfl fun s h => (f s h).raise (add_zero s).ge

theorem congr (ha : Flight m w A) (he : Ev (A = B)) : Flight m w B :=
  ⟨ha.swift.congr he, ha.nonneg, fun a b c d e => (ha.path a b c d e).congr he⟩

@[charge_adjust] theorem adjust (ha : Flight m w A) (hm : m ≤ n) (hw : w ≤ v) : Flight n v A :=
  ⟨ha.swift, ha.nonneg.trans hw, fun a b c d e =>
    ha.path a (by linarith) (by linarith) d ((add_le_add le_rfl (min_le_min hm hw)).trans e)⟩

theorem cost (ha : Flight m w A) (hs : s+w ≤ 6 ∧ w-6 ≤ s + min m w) : Cost (s+m) s A :=
  let h := min_le_right m w
  (ha.path (by linarith) hs.1 hs.2 (by linarith) le_rfl).raise (add_le_add le_rfl (min_le_left _ _))

theorem basic (ha : Flight 0 0 A) (hs : |s| ≤ 6) : Cost s s A :=
  (ha.cost (s := s) (by simp; exact (abs_le.mp hs).symm)).raise (add_zero _).le

theorem zero : Flight m 0 (ι := ι) (κ := κ) 0 :=
  ⟨.zero, le_rfl, fun _ _ _ _ _ => .zero⟩

theorem one : Flight 0 0 (ι := ι) (κ := ι) 1 :=
  level .one fun _ _ => .one

theorem add (ha : Flight m w A) (hb : Flight m w B) : Flight m w (A+B) :=
  ⟨ha.swift.add hb.swift, ha.nonneg, fun a b c d e => (ha.path a b c d e).add (hb.path a b c d e)⟩

theorem neg (ha : Flight m w A) : Flight m w (-A) :=
  ⟨ha.swift.neg, ha.nonneg, fun a b c d e => (ha.path a b c d e).neg⟩

theorem sub (ha : Flight m w A) (hb : Flight m w B) : Flight m w (A-B) :=
  ⟨ha.swift.sub hb.swift, ha.nonneg, fun a b c d e => (ha.path a b c d e).sub (hb.path a b c d e)⟩

theorem smul (ha : Flight m w A) {c : Hy ℂ} (h : ‖c‖ ≲[coarse] 1) : Flight m w (c • A) :=
  ⟨ha.swift.smul _, ha.nonneg, fun a b c d e => (ha.path a b c d e).smul h⟩

theorem sum {α : Type*} {l : Finset α} {f : [UIdx] → α → MatOp ι κ}
    (h : ∀ a ∈ l, Flight m w (f a)) (hw : 0 ≤ w) : Flight m w (∑ a ∈ l, f a) :=
  ⟨.sum fun _ hi => (h _ hi).swift, hw, fun a b c d e => .sum fun _ hi => (h _ hi).path a b c d e⟩

theorem dag (ha : Flight m w A) : Flight m w A† where
  swift := ha.swift.dag
  nonneg := ha.nonneg
  path {r s} a b c d e := by
    have g : Cost (-s) (-r) A := ha.path (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    simpa only [neg_neg] using g.dag

theorem mul (hc : Flight m w C) (ha : Flight n v A) : Flight (m+n) (w+v) (C ⊚ A) where
  swift := hc.swift.mul ha.swift
  nonneg := add_nonneg hc.nonneg ha.nonneg
  path {r s} a b c d e := by
    have hw := hc.nonneg
    have hv := ha.nonneg
    have gm := min_le_right m w
    have gn := min_le_right n v
    have gg : min m w + min n v ≤ min (m+n) (w+v) :=
      le_min (add_le_add (min_le_left ..) (min_le_left ..)) (add_le_add gm gn)
    let t := max (s + min m w) (w - 6)
    have ht : w-6 ≤ t := le_max_right ..
    have gt : t ≤ 6-v := max_le (by linarith) (by linarith)
    have gr : t ≤ r - min n v := max_le (by linarith) (by linarith)
    exact (hc.path a (by linarith) ht (by linarith) (le_max_left ..)).mul
      (ha.path (by linarith) (by linarith) (by linarith) d (by linarith))

attribute [charge_rule] zero one add neg sub smul sum dag mul
attribute [charge_rule low] swift cost

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
