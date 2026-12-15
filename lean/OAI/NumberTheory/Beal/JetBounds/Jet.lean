module

public import OAI.NumberTheory.Beal.JetBounds.FullRank

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}

/-! ## Blocks -/

/-- Frame probe for a whole shifted ξ to depth j. -/
def block (m j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.xi m ^ (b.n-j)) (T.F I g)

theorem stable_block (m j : ℕ) (g : Strip b) : (T.block I m j g).Stable :=
  T.C.stable_star (T.stable_F I g) _

theorem block_le (m j : ℕ) (g : Strip b) : T.block I m j g ≤ T.F I g :=
  T.C.star_le (T.stable_F I g) _

@[simp] theorem block_bot (m j : ℕ) : T.block I m j ⊥ = ⊥ := by simp [block]

theorem block_mono (m j : ℕ) : Monotone (T.block I m j) :=
  fun _ _ h => T.C.star_mono _ (T.F_mono I h)

theorem block_one_le_two (m : ℕ) (g : Strip b) : T.block I m 1 g ≤ T.block I m 2 g :=
  T.C.star_anti (T.stable_F I g) (pow_dvd_pow _ (by omega))

theorem cancel_block (m : ℕ) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 2 g) = T.block I m 1 g := by
  rw [block, ← Coeff.star_mul, ← pow_succ,
    show b.n-2+1 = b.n-1 by have := b.big; omega, block]

theorem block_teich (m j : ℕ) (s : Slot p K) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.block I m j g) = T.block I m j (g.tilt (P.w s z)) := by
  rw [block, Coeff.star_swap, T.star_F I s hz hn, block]

theorem block_eq_ker (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
  ((T.full I hm g).ker_pow (by have := b.big; omega)).symm

theorem kill_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [T.block_eq_ker I hm hj, Coeff.kill_ker]

theorem cap_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [T.block_eq_ker I hm hj, Coeff.cap_ker,
    (T.full I hm g).loss_pow_eq (by have := b.big; omega), T.loss_xi I hm]

theorem lit_block {D : Band} (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (hj : j ≤ b.n) :
    (T.block I m j g).pull T.lit = (tap t).pull (down (pow_dvd_pow p.val hj)) :=
  T.lit_xi_pow I hd hf hl _ _ (Nat.sub_add_cancel hj).symm

/-! ## Jets -/

/-- Probe for a branch parameter to depth j (one or two). -/
def jet (s : Slot p K) (j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.coeta s ^ j) (T.block I s.1 j g)

theorem stable_jet (s : Slot p K) (j : ℕ) (g : Strip b) : (T.jet I s j g).Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _

theorem jet_le_block (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.block I s.1 j g :=
  T.C.star_le (T.stable_block I _ _ _) _

theorem jet_le (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.F I g :=
  (T.jet_le_block ..).trans (T.block_le ..)

@[simp] theorem jet_bot (s : Slot p K) (j : ℕ) : T.jet I s j ⊥ = ⊥ := by simp [jet]

theorem jet_mono (s : Slot p K) (j : ℕ) : Monotone (T.jet I s j) :=
  fun _ _ h => T.C.star_mono _ (T.block_mono I _ _ h)

theorem ceil_jet (s : Slot p K) (j : ℕ) (hc : g.Ceil t) :
    (T.jet I s j g).Ceil t :=
  (T.ceil_F I g hc).of_le (T.jet_le ..)

theorem jet_sup (s : Slot p K) (j : ℕ) (f g : Strip b) :
    T.jet I s j (f ⊔ g) = T.jet I s j f ⊔ T.jet I s j g := by
  simp only [jet, block, F_sup, Coeff.star_sup]

theorem jet_cool (s : Slot p K) (j : ℕ) (g : Strip b) (ht : 0 ≤ t) :
    (T.jet I s j g).cool t = T.jet I s j (g.cool t) := by
  simp only [jet, block, Coeff.cool_star, T.F_cool I _ ht]

theorem curved_jet (s : Slot p K) (j : ℕ) : Curved (T.jet I s j) :=
  Curved.pull (Curved.pull (T.interp_F I) _) _

theorem cancel (s : Slot p K) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 2 g) = T.jet I s 1 g := by
  rw [jet, ← Coeff.star_mul, sq, mul_assoc, P.coeta_mul, mul_comm, Coeff.star_mul,
    cancel_block, jet, pow_one]

theorem one_le_two (s : Slot p K) (g : Strip b) : T.jet I s 1 g ≤ T.jet I s 2 g := by
  rw [← cancel]
  exact T.C.star_le (T.stable_jet I _ _ _) _

theorem jet_teich (s : Slot p K) (j : ℕ) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.jet I s j g) = T.jet I s j (g.tilt (P.w s z)) := by
  rw [jet, Coeff.star_swap, T.block_teich I _ _ s hz hn, jet]

theorem jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [jet, block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor (by have := b.big; omega : 2*j ≤ b.n)
    (by rw [← mul_pow, P.coeta_mul])).symm

theorem kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [T.jet_eq_ker I hs hj, Coeff.kill_ker]

theorem star_congr (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a c : P.R}
    (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (T.kill_jet I hs hj g) hd)

theorem one_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.C.ker (P.eta s) (T.F I g) := by
  rw [T.jet_eq_ker I hs (by decide), pow_one]

theorem one_eq_ghost (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.ghost s I g := by
  rw [T.one_eq_ker I hs, T.ghost_eq_ker I hs]

theorem kill_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 1 g) = ⊥ := by
  rw [T.one_eq_ker I hs, Coeff.kill_ker]

theorem cap_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 1 g).cap = g.area := by
  rw [T.one_eq_ghost I hs, T.cap_ghost I hs]

theorem cap_mixed (hs : s.1 ≤ b.shifts) (hg : g ≤ f) :
    (T.jet I s 1 f ⊔ T.jet I s 2 g).cap = f.area + g.area := by
  have hf := T.one_eq_ker I hs f
  rw [← T.C.cap_add (P.eta s), T.C.ker_interval (hf.symm.trans_le le_sup_left) ?_,
    ← hf, Coeff.star_sup, T.kill_one I hs, cancel, bot_sup_eq,
    T.cap_one I hs, T.cap_one I hs, add_comm]
  exact sup_le (T.jet_le ..) ((T.jet_le ..).trans (T.F_mono I hg))

theorem cap_two (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 2 g).cap = 2 * g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr (T.one_le_two ..)]

theorem jet_zero (hs : s.1 ≤ b.shifts) (g : Strip b) : T.jet I s 0 g = ⊥ := by
  simpa using T.kill_jet I hs (by decide : 0 ≤ 2) g

theorem cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  interval_cases j
  · simp [T.jet_zero I hs]
  · rw [T.cap_one I hs, Nat.cast_one, one_mul]
  · rw [T.cap_two I hs, Nat.cast_ofNat]

/-- First-layer pull sees the valuation of a coefficient. -/
theorem one_scalar (hs : s.1 ≤ b.shifts) {a : P.R} (ha : P.ev s a ≠ 0)
    (g : Strip b) :
    T.C.star a (T.jet I s 1 g) = T.jet I s 1 (g.tilt (P.w s a)) := by
  let z := P.teich s.1 (P.ev s a)
  have he : P.ev s z = P.ev s a :=
    P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
  have hw : P.w s z = P.w s a := by rw [Prism.w, he, Prism.w]
  have hn : z ≠ 0 := fun h => ha (by rw [← he, h, map_zero])
  have hd : P.eta s ^ 1 ∣ a - z := by
    rw [pow_one, ← P.ker, map_sub, he, sub_self]
  rw [T.star_congr I hs (by decide) hd, T.jet_teich I _ _ (P.isTeich_teich ..) hn, hw]

theorem cap_star_two (hs : s.1 ≤ b.shifts) (a : P.R) (g : Strip b) :
    2 * (T.C.star a (T.jet I s 1 g)).cap ≤ (T.C.star a (T.jet I s 2 g)).cap := by
  conv_rhs => rw [← T.C.cap_add (P.eta s), Coeff.star_swap, cancel]
  rw [two_mul]
  refine add_le_add le_rfl (cap_mono (T.C.le_ker.mpr
    ⟨T.C.star_mono _ (T.one_le_two ..), ?_⟩))
  rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]

theorem le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  · simpa only [Nat.cast_zero, zero_mul] using cap_nonneg _
  · rw [Nat.cast_one, one_mul]
  · rw [Nat.cast_ofNat]; exact T.cap_star_two I hs ..

theorem jet_unit (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (T.le_cap_star_jet I hs hj hn g)
  simp [T.cap_jet I hs hj, Prism.w, ha]

end Frame
end OAI.NumberTheory.Beal.Jets
