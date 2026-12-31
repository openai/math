module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KPayGesture

/-!
# The decoration test for degrees

Proof of `Pen.PayTheory`, the gesture construction used in the
pen payment argument. The issues are

1. unbalanced transactions or solos — detected by **yaw** decoration,
2. transaction with a marker but missing a species — detected by a
   more delicate **tilt** using the trial field of the pen.

In (2) we use the exact marker-insertion identity, taking advantage
of the exponential modulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

noncomputable section
open Classical

namespace Gestures

open ZoomCalc Logic

variable {s : Staff} {σ : Type}
  (stamp : Coin s.size → σ) {d : MI σ}

section
variable [Zoom]

/-! ## One summand at a time -/

def part (n : Nib s) (G : Glyph) (f : Fog s) (a : Drum KC)
    (p : Ink K KC) (d : MI σ) : KM :=
  if n.On stamp d then G.write f n a p (n.counts stamp d) else 0

/-- It suffices to realize the tangent on a single wave. -/
theorem parts (g : Gesture s) (τ : Dial σ)
    {X : Type} (P : X → Page s) (f : X → Ink K KC)
    (a : Drum KC) (i j : Fin 4)
    (hp : ∀ (n : Nib s) e, n.Active → e + τ.raise ≤ d → PolyAt Set.univ
      (fun m x => part stamp n (P x n) (g.fog m (f x)) a (f x) e i j)
      (fun x => τ.rate (e + τ.raise) *
        part stamp n (P x n) (g.fog 0 (f x)) a (f x) (e + τ.raise) i j)) :
    Twist τ {e | e ≤ d} Set.univ
      (fun m => ⟨fun e x => (P x).emit (g.fog m (f x)) a (f x) stamp e i j⟩) := by
  intro e he
  have each (n : Nib s) : PolyAt Set.univ
      (fun m x => part stamp n (P x n) (g.fog m (f x)) a (f x) e i j)
      (fun x => τ.rate (e + τ.raise) *
        part stamp n (P x n) (g.fog 0 (f x)) a (f x) (e + τ.raise) i j) := by
    by_cases hn : n.Active
    · exact hp n e hn he
    have h (d) : ¬ n.On stamp d := fun ha => hn ha.2.1
    apply PolyAt.zero.congr
    · intro m x _
      simp [part, h]
    · intro x _
      simp [part, h]
  apply (PolyAt.sum (s := Finset.univ) fun n _ => each n).congr
  · intro m x _
    simp only [Finset.sum_apply, Page.emit, Matrix.sum_apply, part]
  · intro x _
    simp only [Finset.sum_apply, Page.emit, Matrix.sum_apply, part, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]

theorem priceMark {G : Glyph} {l : s.Lane} (p : Ink K KC) {w}
    (hf : Price w (p l)) (hfl : Price 0 G.flare) (e t) :
    Price w (G.mark 0 l e p t) := by
  simpa only [zero_add] using! ((((Price.intCast (sign t)).mul
    (Price.phase ((sign t : K) * G.leg))).mul
    (Price.wave ((-(sign t : K)) * (0 : Fog s).angle l G.psi))).mul hfl.ofK
    |>.mul (hf e t G.take))

theorem priceSpot {G : Glyph} (n : Nib s) (p : Ink K KC) {w}
    (hf : Price w (p n.lane)) (hfl : Price 0 G.flare) (t) :
    Price w (G.spot 0 n p t) := by
  unfold Glyph.spot
  split
  · simpa only [zero_add] using hfl.ofK.mul (hf n.wing t G.take)
  · simpa only [zero_add] using (Price.intCast (sign n.neg)).mul
      (priceMark p hf hfl n.wing t)

@[simp] theorem noChar (l : s.Lane) (h : Label) : (0 : Fog s).char l h = 1 := by
  change KC.wave (∑ _, 0 * _) = 1
  simp

@[simp] theorem noTrial (G : Glyph) (l : s.Lane) (e) :
    G.trial 0 l e = 1 := by
  have : (0 : Fog s).trial = 0 := rfl
  simp [Glyph.trial, this, Glyph.mark]

@[simp] theorem noTwist (G : Glyph) (l : s.Lane) (e h) :
    G.twist 0 l e h = 1 := by simp [Glyph.twist]

/-- A bound at the undecorated pen, to make tangents meaningful. -/
theorem tame (n : Nib s) {X : Type} (G : X → Glyph) (p : X → Ink K KC)
    (a : Drum KC) {w}
    (hf : ∀ x, Price w (p x n.lane))
    (hfl : ∀ x, Price 0 (G x).flare)
    (hb : ∀ x, Price w (G x).base)
    (e : MI σ) (i j : Fin 4) :
    PolyAt Set.univ (fun _ x => part stamp n (G x) 0 a (p x) e i j) 0 := by
  apply PolyAt.const
  obtain ⟨r, hr⟩ := exists_price (a n.lane n.wing n.i n.neg)
  let q := n.counts stamp e
  choose c hc using fun t => exists_price (((q t).factorial : KC)⁻¹)
  refine ⟨r + (∑ t, ((q t : ℝ) * w + c t)) + w, fun x _ => ?_⟩
  simp only [part]
  split
  · rw [Glyph.write, Matrix.smul_apply, smul_eq_mul]
    refine Price.mul (.mul ?_ ?_) (hb x i j)
    · rw [Glyph.dial, noTwist, mul_one, ← add_zero r]
      apply hr.mul
      split
      · exact .wave _
      · exact .one
    · apply Price.prod
      intro t _
      rw [div_eq_mul_inv]
      exact ((priceSpot n (p x) (hf x) (hfl x) t).pow _).mul (hc t)
  · exact Price.zero
end

/-! ## Yaw

A probe checks a single species in a batch. In a transaction, yaw the
angle ψ and perturb hard character too, so it's as if *only* that
species (not necessarily species 0) picked up the phase. The net rate
per degree comes from the signed count of that species minus that of
the transaction's marker (since the ψ shift acts on the marker also).
For a solo just perturb the hard character.
-/

structure Probe (s : Staff) where
  b : Bool × Fin s.size
  j : Fin 24

namespace Probe
variable (p : Probe s)

def diff (f : Bool → Coin s.size) : (Coin s.size → ℕ) →+ ℤ where
  toFun bill := bill (f false) - (bill (f true) : ℤ)
  map_zero' := by simp
  map_add' := by intros; dsimp; ring

/-- Signed imbalance in this probe is the net exponent for the phase
charge. A nib contributes `earned` for its leaf plus `debt` for each
of its markers. -/
def charge : (Coin s.size → ℕ) →+ ℤ :=
  diff (Coin.leaf p.b p.j) -
    if p.b.1 then 0 else diff (Coin.marker p.b)

def weight : MI σ →+ ℤ :=
  p.charge.comp ⟨⟨fun i => i ∘ stamp, rfl⟩, fun _ _ => rfl⟩

variable {stamp}

theorem weight_fresh (h : d ∘ stamp = 0) : p.weight stamp d = 0 := by
  change p.charge (d ∘ stamp) = 0
  rw [h, map_zero]

/-- Count response of leaf. -/
def earned (n : Nib s) : ℤ :=
  if p.b = n.batch ∧ (p.b.1 = true ∨ p.j = n.i) then sign n.neg else 0

/-- Marker charge (independent of which species). -/
def debt (n : Nib s) (t : Bool) : ℤ :=
  if p.b = n.batch ∧ p.b.1 = false then -(sign t) else 0

variable (hs : Function.Injective stamp)
include hs

theorem basis (c : Coin s.size) :
    p.weight stamp (MI.basis (stamp c)) = p.charge (MI.basis c) := by
  apply congrArg p.charge
  funext k
  simp [MI.basis_apply, hs.eq_iff]

theorem weight_leaf (n : Nib s) :
    p.weight stamp (MI.basis (stamp n.leaf)) = p.earned n := by
  rw [basis p hs]
  unfold Nib.leaf earned charge
  rcases p.b with ⟨_ | _, _⟩ <;> rcases n.batch with ⟨_ | _, _⟩ <;>
    cases n.neg <;>
      simp [diff, Coin.leaf, Coin.marker, MI.basis_apply, sign] <;> split <;> rfl

theorem weight_mark (n : Nib s) (t) :
    p.weight stamp (MI.basis (stamp (n.marker t))) = p.debt n t := by
  rw [basis p hs]
  unfold Nib.marker debt charge
  rcases p.b with ⟨_ | _, _⟩ <;> rcases n.batch with ⟨_ | _, _⟩ <;>
    cases t <;>
      simp [diff, Coin.leaf, Coin.marker, MI.basis_apply, sign]
  split <;> rfl

theorem weight_deg (n : Nib s) (j : Bool → ℕ) :
    p.weight stamp (n.degree stamp j) =
      p.earned n + ∑ t, (j t : ℤ) * p.debt n t := by
  simp only [Nib.degree, map_sum, map_add, map_nsmul, weight_leaf p hs, weight_mark p hs]
  simp

omit hs

variable [Zoom]

/-! Implement a probe by decoration. On emissions this just applies
a multiplying phase `phase r` to that weight. -/

def phase (r : K) (k : ℤ) : KC := KC.wave (r * k)

theorem phase_add (r : K) (k l : ℤ) : phase r (k + l) = phase r k * phase r l := by
  simp [phase, mul_add, KC.wave_add]

theorem phase_pow (r : K) (k : ℤ) (m : ℕ) :
    phase r ((m : ℤ) * k) = phase r k ^ m := by
  induction m with
  | zero => simp [phase]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

/-- Vector representing the functional reading a species (relative to
the last): sends `h` to `r` times `h.base j`. -/
def dual (r : K) (j : Fin 24) : Fin 23 → K :=
  fun i => if j = i.castSucc then r else 0

theorem sum_dual (r : K) (j : Fin 24) (h : Label) :
    ∑ i, dual r j i * (h i : K) = r * (h.base j : K) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [dual, Label.base_last, ite_eq_right (Ne.symm (Fin.castSucc_ne_last _))]
    simp
  | cast j =>
    simp [dual, Label.base_castSucc]

/-- Yaw on the extra angle. The part charged to the leaf is `hop`. -/
def angle (r : K) : Fin s.size → K :=
  fun i => if p.b = (false, i) then r else 0

/-- Hard character command. On a transaction it's reading probe-species
minus species-zero; the latter compensates `hop`. On a solo we need
only consider species zero. -/
def gamma (r : K) : Bool × Fin s.size → Fin 23 → K :=
  fun b => if p.b ≠ b then 0 else if b.1 then dual r 0 else dual r p.j - dual r 0

def yaw (r : K) : Fog s where
  ψ := p.angle r
  γ := p.gamma r
  miss := 0
  trial := 0

variable (r : K) (G : Glyph) (n : Nib s)

theorem trial : G.trial (p.yaw r) n.lane n.wing = 1 := by
  simp [Glyph.trial, yaw, Glyph.mark]

def hop : K :=
  if !n.solo && n.i == 0 then (sign n.neg : K) * p.angle r n.batch.2 else 0

/-- Hard phase plus `hop` gives exactly the earned charge. -/
theorem rotation (hn : n.Active) :
    ∑ i, p.gamma r n.batch i * (n.label i : K) =
      r * (p.earned n : K) - p.hop r n := by
  by_cases hb : p.b = n.batch
  · by_cases hsolo : n.batch.1 = true
    · have i := hn hsolo
      have base : n.label.base 0 = sign n.neg := by
        rw [show (0 : Fin 24) = (0 : Fin 23).castSucc from rfl, Label.base_castSucc]
        simp [Nib.label, Label.single, Voice.single, Voice.label, i]
      simpa [gamma, hb, hsolo, hop, show n.solo = true from hsolo, earned, base]
        using sum_dual r 0 n.label
    · have he : p.b = (false, n.batch.2) := by ext <;> simp [hb, Bool.eq_false_iff.mpr hsolo]
      simp only [gamma, ite_eq_right (not_not.mpr hb), ite_eq_right hsolo, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, sum_dual]
      rw [← mul_sub, ← Int.cast_sub]
      change r * (n.label.miss 0 p.j : K) = _
      rw [Nib.label, Label.single, Label.miss_label]
      have : n.solo = false := Bool.eq_false_iff.mpr hsolo
      simp only [hop, angle, earned, this, ite_eq_left (hb.symm.trans he), hb, Voice.single, Int.cast_sub]
      rw [mul_sub]
      congr 1
      · simp [hsolo]
      · by_cases h : 0 = n.i
        · simp [h, mul_comm]
        · simp [h, Ne.symm h]
  · have hz : p.hop r n = 0 := by
      by_cases hs : n.solo = true
      · simp [hop, hs]
      · have : p.b ≠ (false, n.batch.2) := by
          rw [show (false, n.batch.2) = n.batch from Prod.ext
            (Bool.eq_false_iff.mpr hs).symm rfl]
          exact hb
        simp [hop, angle, this]
    simp [gamma, hb, earned, hz]

theorem dial (hn : n.Active) (a : Drum KC) :
    G.dial (p.yaw r) n a = G.dial 0 n a * phase r (p.earned n) := by
  have angleEq : (p.yaw r).angle n.lane G.psi =
      (0 : Fog s).angle n.lane G.psi + p.angle r n.batch.2 := by
    change _ = (G.psi + 0) + _
    rw [add_zero]
    rfl
  have tw : G.twist (p.yaw r) n.lane n.wing n.label * KC.wave (p.hop r n) =
      phase r (p.earned n) := by
    simp only [Glyph.twist, trial, one_zpow, ite_self, mul_one, Fog.char]
    rw [← KC.wave_add]
    apply congrArg KC.wave
    exact eq_sub_iff_add_eq.mp (rotation p r n hn)
  simp only [Glyph.dial, angleEq, noTwist, mul_add, KC.wave_add, ← tw]
  rw [hop]
  split <;> simp
  ring

theorem spot (u : Ink K KC) (t : Bool) :
    G.spot (p.yaw r) n u t = G.spot 0 n u t * phase r (p.debt n t) := by
  by_cases hs : n.solo = true
  · have h : p.debt n t = 0 := by
      by_cases hb : p.b = n.batch <;> simp [debt, hb, show n.batch.1 = true from hs]
    simp [h, phase, Glyph.spot, hs]
  · have e : (false, n.batch.2) = n.batch := Prod.ext (Bool.eq_false_iff.mpr hs).symm rfl
    have he : -(sign t : K) * (p.yaw r).angle n.lane G.psi =
        -(sign t : K) * (0 : Fog s).angle n.lane G.psi + r * (p.debt n t : K) := by
      change _ * (G.psi + p.angle r n.batch.2) = _ * (G.psi + 0) + _
      by_cases h : p.b = n.batch
      · simp [angle, debt, e, h, show n.batch.1 = false from Bool.eq_false_iff.mpr hs]; ring
      · simp [angle, debt, e, h]
    simp only [Glyph.spot, ite_eq_right hs, Glyph.mark, he, KC.wave_add, phase]
    ring

theorem extra (u : Ink K KC) (j : Bool → ℕ) :
    G.extra (p.yaw r) n u j = G.extra 0 n u j *
      phase r (∑ t, (j t : ℤ) * p.debt n t) := by
  simp only [Glyph.extra, Fintype.prod_bool, spot, Fintype.sum_bool, phase_add, phase_pow,
    mul_pow]
  ring

include hs in
theorem posed (a : Drum KC) (u : Ink K KC) (d : MI σ) :
    part stamp n G (p.yaw r) a u d =
      phase r (p.weight stamp d) • part stamp n G 0 a u d := by
  unfold part
  split
  next h =>
    have wt := weight_deg p hs n (n.counts stamp d)
    rw [h.1] at wt
    rw [Glyph.write, dial _ _ _ _ h.2.1, extra, Glyph.write, smul_smul, wt, phase_add]
    congr 1
    ring
  exact (smul_zero ..).symm

/-! Varying yaw phase with a positive-price slope makes a `Strike`. -/

def gesture : Gesture s where
  ψ m := p.angle ((m : K) * mon 1)
  γ m := p.gamma ((m : K) * mon 1)
  miss := 0
  scale := 0

theorem yaw_zero : p.yaw 0 = 0 := by
  change p.yaw 0 = (⟨0, 0, 0, 0⟩ : Fog s)
  unfold yaw
  congr 1
  · funext; simp [angle]
  · have this (j) : dual 0 j = 0 := by funext; simp [dual]
    funext _; simp [gamma, this]

theorem fog (m) (u : Ink K KC) :
    p.gesture.fog m u = p.yaw ((m : K) * mon 1) := by
  unfold Gesture.fog yaw
  congr 1
  funext
  exact zero_mul _

theorem fog_zero (u : Ink K KC) : p.gesture.fog 0 u = 0 := by
  simp [fog, yaw_zero]

def alpha (stamp : Coin s.size → σ) (d : MI σ) : K :=
  mon 1 * (p.weight stamp d)

def tau (stamp : Coin s.size → σ) : Dial σ where
  raise := 0
  rate d := 2 * (K.pi : KC) * KC.I * p.alpha stamp d
  rate_add i j := by simp [alpha, mul_add]
  le _ := bot_le

include hs
variable [ArcTheory] [ElemTheory]

theorem yaw_strike (hn : p.weight stamp d ≠ 0) (w : ℝ) :
    Strike stamp d w p.gesture (p.tau stamp) where
  tiny := Price.zero
  zero := by simp [fog_zero]
  hit := by simp [tau, alpha, hn, (mon_pos 1).ne', K.pi_ne_zero, KC.I_ne_zero]
  fresh h := by simp [tau, alpha, p.weight_fresh h]
  twist P f a hf hfl hb i j := by
    apply parts
    intro n e active _
    rw [show e + (p.tau stamp).raise = _ from add_zero e]
    have ok := tame stamp n (fun x => P x n) f a (fun x => hf x n.lane)
      (fun x => hfl x n active) (fun x => hb x n active) e i j
    have ht : Price 1 (p.alpha stamp e) := by
      simpa only [alpha, add_zero] using (Price.mon 1).mul
        (Price.intCast (p.weight stamp e) (A := K))
    apply ((PolyAt.wave_nat zero_lt_one (fun _ _ => ht)).mul ok).congr
    · intro m x _
      simp only [Pi.mul_apply, fog]
      rw [posed p hs]
      simp only [Matrix.smul_apply, smul_eq_mul, phase, alpha, mul_assoc]
    · intro x _
      simp [fog_zero, tau]

end Probe

/-! ## Tilt

A species `j` is missing but a marker of sign `t` is present in `d`.
Using that marker alone in a trial, an infinitesimal tilt raises the
marker count on waves of species zero — up to a compensation on
species `j`, so that this is permitted by the decoration format.

This realizes a lowering derivation on formal emissions through `d`,
since that compensator never matters there. Includes the case j=0:
there is then no effect at all, but the emission terms with the marker
are likewise absent.
-/

structure Tilt (s : Staff) where
  b : Fin s.size
  j : Fin 24
  t : Bool
  w : ℝ

namespace Tilt
variable (v : Tilt s) (n : Nib s)

/-! First, combinatorics of shifting degree by the marker `key`.
Only special waves can possibly have this marker in their degree,
and for them its multiplicity is completely free. See `on_shift`. -/

def target : Bool × Fin s.size := (false, v.b)
def Special : Prop := n.batch = v.target ∧ n.i = 0

def key : σ := stamp (.mark v.b v.t)
def shift : MI σ := MI.basis (v.key stamp)
def Scarce (d : MI σ) : Prop := ∀ neg, d (stamp (.wave v.b v.j neg)) = 0

variable {stamp n}

theorem misses {e : MI σ} (h : v.Scarce stamp d) (he : e ≤ d)
    (ha : n.On stamp e) (hb : n.batch = v.target) :
    n.i ≠ v.j := by
  have hl : MI.basis (stamp n.leaf) ≤ d := by
    refine le_trans ?_ he
    rw [← ha.1]
    exact n.basis_le_degree _ _
  intro eq
  rw [Nib.leaf, hb, eq] at hl
  have := hl (stamp (.wave v.b v.j n.neg))
  change MI.basis (stamp (.wave v.b v.j n.neg)) _ ≤ _ at this
  rw [MI.basis_self, h] at this
  contradiction

variable (hs : Function.Injective stamp)

theorem key_mark (ha : v.Special n) :
    v.key stamp = stamp (n.marker v.t) := by rw [Nib.marker, ha.1]; rfl

theorem not_solo (ha : v.Special n) : n.solo = false :=
  congrArg Prod.fst ha.1

theorem takes (ha : v.Special n) (j') : n.Takes j' := by
  have : n.Active := fun _ => ha.2
  simp [Nib.Takes, this, ha.2, v.not_solo ha]

include hs

theorem counts (ha : v.Special n) (e) :
    n.counts stamp (e + v.shift stamp) = n.counts stamp e + MI.basis v.t := by
  funext t'
  simp [Nib.counts, shift, v.key_mark ha, MI.basis_apply, hs.eq_iff,
    n.marker_injective.eq_iff]

theorem special_of_shift {e} (h : n.On stamp (e + v.shift stamp)) : v.Special n := by
  let c := n.counts stamp (e + v.shift stamp)
  have he : n.degree stamp c (v.key stamp) ≠ 0 := by
    rw [show n.degree stamp c = _ from h.1, Pi.add_apply, shift, MI.basis_self]
    simp
  have hl : MI.basis (stamp n.leaf) (v.key stamp) = 0 :=
    MI.basis_ne (by
      unfold Nib.leaf key
      apply hs.ne
      rcases n.batch with ⟨_ | _, _⟩ <;> simp [Coin.leaf])
  rw [Nib.degree, Pi.add_apply, hl, zero_add] at he
  constructor
  · by_contra hn
    have ho (t') : (.mark v.b v.t) ≠ n.marker t' := by
      unfold Nib.marker
      rcases hb : n.batch with ⟨_ | _, b⟩
      · have : v.b ≠ b := by rintro rfl; exact hn hb
        simp [Coin.marker, this]
      · simp [Coin.marker]
    exact he (by simp [key, MI.basis_ne (hs.ne (ho _))])
  · by_contra hn
    apply he
    rw [show c = 0 from h.2.2.1 hn]
    simp

theorem special_on (ha : v.Special n) (e) :
    n.On stamp (e + v.shift stamp) ↔ n.On stamp e := by
  have move (c) : n.degree stamp (c + MI.basis v.t) =
      n.degree stamp c + v.shift stamp := by
    simp only [Nib.degree, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]
    simp [shift, v.key_mark ha, MI.basis_apply]
  rw [Nib.On, Nib.On, v.counts hs ha, move]
  simp [v.takes ha]

theorem on_shift (e) :
    n.On stamp (e + v.shift stamp) ↔ v.Special n ∧ n.On stamp e :=
  ⟨fun h =>
    let sp := v.special_of_shift hs h
    ⟨sp, (v.special_on hs sp e).1 h⟩,
    fun h => (v.special_on hs h.1 e).2 h.2⟩

omit hs
variable [Zoom]

/-- The factorial coefficient recurrence: adding one marker `t`. -/
theorem extra_next (G : Glyph) (n : Nib s) (p : Ink K KC)
    (c : Bool → ℕ) (t) :
    (c t + 1 : KC) * G.extra 0 n p (c + MI.basis t) =
      G.spot 0 n p t * G.extra 0 n p c := by
  unfold Glyph.extra
  have ht := Finset.mem_univ t
  rw [← Finset.mul_prod_erase _ _ ht, ← mul_assoc, ← Finset.mul_prod_erase _ (fun u =>
    G.spot 0 n p u ^ c u / ((c u).factorial : KC)) ht, ← mul_assoc]
  congr 1
  · rw [Pi.add_apply, MI.basis_self, pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left]
    exact_mod_cast Nat.succ_ne_zero (c t)
  · apply Finset.prod_congr rfl
    intro u hu
    rw [Pi.add_apply, MI.basis_ne (Finset.mem_erase.mp hu).1, add_zero]

include hs in
/-- The measured recurrence at an arbitrary degree, on special waves. -/
theorem recurrence (ha : v.Special n)
    (G : Glyph) (p : Ink K KC) (a : Drum KC) (e) :
    ((e + v.shift stamp) (v.key stamp) : KC) • part stamp n G 0 a p (e + v.shift stamp)
      = G.spot 0 n p v.t • part stamp n G 0 a p e := by
  have hk : (e + v.shift stamp) (v.key stamp) = n.counts stamp e v.t + 1 := by
    rw [Pi.add_apply, shift, MI.basis_self, v.key_mark ha]
    rfl
  rw [part, part, v.special_on hs ha]
  split
  · rw [hk, Nat.cast_add, Nat.cast_one, v.counts hs ha]
    simp only [Glyph.write, smul_smul]
    rw [mul_left_comm _ (G.dial ..), extra_next, mul_left_comm]
  · simp

/-! ### Trial

Construct a trial using just this one marker (times the gesture
parameter and a small step). Thus on waves of the affected transaction,
the trial factor has slope proportional to that marker's insertion.
It's raised to the signed orientation of the wave for species zero,
compensated by the opposite for species `j`, in accordance with picking
`j` for the miss command.
-/

def step : KC := mon (v.w + 1)

def lit (lane : ℕ) : Prop := ∃ h : lane < s.lanes, s.batch ⟨lane, h⟩ = v.target

def gesture : Gesture s where
  ψ := 0
  γ := 0
  miss _ := v.j
  scale m l t := if v.lit l ∧ t = v.t then (m : KC) * v.step else 0

theorem scale (m) (n : Nib s) (t) :
    v.gesture.scale m n.lane t =
      if n.batch = v.target ∧ t = v.t then (m : KC) * v.step else 0 := by
  have hl : v.lit n.lane ↔ n.batch = v.target :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨n.lane.isLt, h⟩⟩
  simp [gesture, hl]

variable (G : Glyph) (p : Ink K KC) (n : Nib s)

def slope : KC :=
  if n.batch = v.target then v.step * G.mark 0 n.lane n.wing p v.t else 0

theorem trial (m) :
    G.trial (v.gesture.fog m p) n.lane n.wing =
      1 + (m : KC) * v.slope G p n := by
  have rot : (v.gesture.fog m p).angle = (0 : Fog s).angle := rfl
  unfold Glyph.trial Glyph.mark slope
  congr 1
  rw [rot, Finset.sum_eq_single v.t]
  · simp only [Gesture.fog, scale]
    simp only [Glyph.mark]
    split <;> simp_all
    ring
  · intro t' _ h
    simp [Gesture.fog, scale, h]
  · simp

def exponent : ℤ :=
  if n.solo then 0 else Voice.single n.i (sign n.neg) 0 - Voice.single n.i (sign n.neg) v.j

set_option backward.isDefEq.respectTransparency.types false in
theorem posed (a : Drum KC) (e : MI σ) (m) :
    part stamp n G (v.gesture.fog m p) a p e =
      ((1 + (m : KC) * v.slope G p n) ^ (v.exponent n)) • part stamp n G 0 a p e := by
  have char : (v.gesture.fog m p).char = (0 : Fog s).char := rfl
  have pow : (v.gesture.fog m p).power n.lane n.label =
      Voice.single n.i (sign n.neg) 0 - Voice.single n.i (sign n.neg) v.j := by
    rw [Fog.power, Nib.label, Label.canon_single]; rfl
  have tw : G.twist (v.gesture.fog m p) n.lane n.wing n.label =
      (1 + (m : KC) * v.slope G p n) ^ (v.exponent n) := by
    rw [Glyph.twist, char, noChar, one_mul, trial, pow]
    simp [exponent, Nib.solo]
  have extra : G.extra (v.gesture.fog m p) n p = G.extra 0 n p := rfl
  have rot : (v.gesture.fog m p).angle = (0 : Fog s).angle := rfl
  unfold part
  split
  · rw [Glyph.write, Glyph.write, extra, smul_smul]
    simp only [Glyph.dial, tw, rot, noTwist]
    congr 1
    ring
  · simp

theorem posed_zero (a : Drum KC) (e : MI σ) :
    part stamp n G (v.gesture.fog 0 p) a p e = part stamp n G 0 a p e := by
  simp [posed]

theorem emit_zero (P : Page s) (a : Drum KC) (d) :
    P.emit (v.gesture.fog 0 p) a p stamp d = P.emit 0 a p stamp d :=
  Finset.sum_congr rfl fun n _ => v.posed_zero (P n) p n a d

/-! ### Tangent verification

The trial slope always has positive price. Thus even negative powers
of the trial behave polynomially, with the expected linear tangent. -/

theorem price_slope
    (hp : Price (-v.w) (p n.lane)) (hfl : Price 0 G.flare) :
    Price 1 (v.slope G p n) := by
  unfold slope
  split
  · exact ((Price.mon (v.w + 1)).ofK.mul (priceMark p hp hfl ..)).mono (by linarith)
  · exact .zero

variable {X : Type}

theorem tangent_zpow (b : X → KC) (hb : ∀ x, Price 1 (b x)) (k : ℤ) :
    PolyAt Set.univ
      (fun m x => (1 + (m : KC) * b x) ^ k)
      (fun x => k * b x) := by
  have base : PolyAt Set.univ (fun m x => 1 + (m : KC) * b x) b := by
    have c := PolyAt.const (U := Set.univ) (y := b) ⟨1, fun x _ => hb x⟩
    apply (PolyAt.one.add (PolyAt.nat.mul c)).congr (fun _ _ _ => rfl)
    simp
  have inv : PolyAt Set.univ (fun m x => (1 + (m : KC) * b x)⁻¹) (-b) := by
    have h (m : ℕ) (x) (_hx : x ∈ Set.univ) : Price 1 ((1 + (m : KC) * b x) - 1) := by
      simpa using (Price.natCast m).mul (hb x)
    apply (base.invNear zero_lt_one h).congr (fun _ _ _ => rfl)
    intro x _; simp
  cases k with
  | ofNat k =>
    refine (base.pow k).congr (fun m x _ => ?_) (fun x _ => ?_) <;> simp
  | negSucc k =>
    refine (inv.pow (k + 1)).congr ?_ ?_
    · intro m x _; simp [zpow_negSucc, inv_pow]
    · intro x _; simp; ring

variable {n}

include hs
/-- The measured recurrence gives exactly the tangent on special
waves; elsewhere the compensating exponent only touches species `j`
(so costs nothing at these degrees). -/
theorem balance (h : v.Scarce stamp d) (a : Drum KC) (n : Nib s)
    (e : MI σ) (he : e + v.shift stamp ≤ d) :
    ((v.exponent n : KC) * v.slope G p n) • part stamp n G 0 a p e =
      (v.step * (e + v.shift stamp) (v.key stamp)) •
        part stamp n G 0 a p (e + v.shift stamp) := by
  by_cases hon : n.On stamp e
  swap
  · simp [part, v.on_shift hs, hon]
  by_cases ha : v.Special n
  · have hi := v.misses h (le_self_add.trans he) hon ha.1
    have hx : v.exponent n = sign n.neg := by
      rw [ha.2] at hi
      simp [exponent, v.not_solo ha, ha.2, Voice.single, Ne.symm hi]
    have hv : (v.exponent n : KC) * v.slope G p n = v.step * G.spot 0 n p v.t := by
      simp [hx, slope, ha.1, Glyph.spot, v.not_solo ha, mul_left_comm]
    rw [hv, mul_smul, mul_smul, v.recurrence hs ha]
  · have z : (v.exponent n : KC) * v.slope G p n = 0 := by
      by_cases hb : n.batch = v.target
      · have h0 : n.i ≠ 0 := fun hi => ha ⟨hb, hi⟩
        have hi := v.misses h (le_self_add.trans he) hon hb
        simp [exponent, Voice.single, Ne.symm h0, Ne.symm hi]
      · simp [slope, hb]
    simp [z, part, v.on_shift hs, ha]

omit hs
def tau (stamp : Coin s.size → σ) : Dial σ where
  raise := v.shift stamp
  rate i := v.step * i (v.key stamp)
  rate_add := by intros; simp [mul_add]
  le := by
    intro i hi x
    by_cases hx : x = v.key stamp
    · subst x
      have : i (v.key stamp) ≠ 0 := by intro hz; apply hi; rw [hz]; simp
      simpa [shift] using Nat.one_le_iff_ne_zero.mpr this
    · simp [shift, MI.basis_ne hx]

include hs
theorem tilt_strike (h : v.Scarce stamp d) (ht : d (v.key stamp) ≠ 0) :
    Strike stamp d v.w v.gesture (v.tau stamp) where
  tiny m l t := by
    simp only [gesture]
    split
    · simpa [step] using (Price.natCast m).mul (Price.mon (v.w + 1)).ofK
    · exact .zero
  zero P p a d := v.emit_zero p P a d
  hit := by simp [tau, step, (mon_pos (v.w + 1)).ne', ht]
  fresh {i} hf := by
    have : i (v.key stamp) = 0 := congrFun hf (.mark v.b v.t)
    simp [tau, this]
  twist P p a hf hfl hb i j := by
    apply parts
    intro n e active he
    have ok := tame stamp n (fun x => P x n) p a (fun x => hf x n.lane)
      (fun x => hfl x n active) (fun x => hb x n active) e i j
    have rate := tangent_zpow (fun x => v.slope (P x n) (p x) n) (fun x =>
      v.price_slope _ _ _ (hf x _) (hfl x n active)) (v.exponent n)
    apply (rate.mul ok).congr
    · intro m x _
      dsimp only
      rw [v.posed]
      rfl
    · intro x _
      simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, mul_zero, add_zero, posed_zero]
      exact congrArg (fun M => M i j) (balance v hs (P x n) (p x) h a n e he)

end Tilt

/-! ## Testing settlement

If neither yaw nor tilt hits this degree, it's settled. -/

variable [Zoom] [ArcTheory] [ElemTheory]
variable (hs : Function.Injective stamp)
include hs

theorem strike (back : Backed (d ∘ stamp)) (h : ¬Settled (d ∘ stamp)) (w : ℝ) :
    ∃ g τ, Strike stamp d w g τ := by
  by_contra fail
  have hc (p : Probe s) : p.charge (d ∘ stamp) = 0 := by
    by_contra hn
    exact fail ⟨_, _, p.yaw_strike hs hn w⟩
  refine h ⟨fun b => ⟨?_, ?_⟩, fun b => ⟨?_, back.tends b, ?_⟩⟩
  · intro i
    have bal := hc ⟨(false, b), i⟩
    simp [Probe.charge, Probe.diff, Coin.leaf, Coin.marker] at bal
    simp only [Function.comp_apply]
    omega
  · intro i t ht he
    let v : Tilt s := ⟨b, i, t, w⟩
    have hc : v.Scarce stamp d := by
      intro neg
      change (d ∘ stamp) (.wave b i neg) = 0
      cases neg <;> omega
    exact fail ⟨_, _, v.tilt_strike hs hc ht⟩
  · have bal := hc ⟨(true, b), 0⟩
    simp [Probe.charge, Probe.diff, Coin.leaf] at bal
    simp only [Function.comp_apply]
    omega
  · exact fun h neg => back.muted b neg h

end Gestures

public theorem payProof [ZoomCalc.ArcTheory] [ZoomCalc.ElemTheory] : PayTheory :=
  ⟨by intros; apply Gestures.strike; all_goals assumption⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.payProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
