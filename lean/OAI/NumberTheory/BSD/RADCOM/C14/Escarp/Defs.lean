module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

/-- The active box for coefficient c. -/
def active (p : Param) (c : ℝ) : Box :=
  (Band.ofEll (Real.log (1/c)) 0.1 (by norm_num) (by norm_num)).box (c/p.P)

/-- Age prefix. -/
def age (B : Box) (n j : ℕ) : Box :=
  B.band.box (j * B.h / n)

section
variable (p : Param) {c : ℝ}

theorem active_lo (c : ℝ) : (active p c).lo = Real.log (1/c) := rfl

theorem active_ell (c : ℝ) : (active p c).ell = 0.1 :=
  by simp [active]

theorem active_nuLo (hc : 0 < c) : (active p c).nuLo = 1/c :=
  Real.exp_log (one_div_pos.mpr hc)

theorem active_h (hc : 0 ≤ c) : (active p c).h = c/p.P :=
  Band.h_box_of_nonneg _ (div_nonneg hc p.P_pos.le)

theorem active_mass (hc : 0 ≤ c) : (active p c).mass = 0.1*c/p.P := by
  rw [Box.mass, active_h _ hc, active_ell]
  ring

end

section
variable (B : Box)

@[simp] theorem age_band (n j) : (age B n j).band = B.band := rfl

theorem age_h (n j) : (age B n j).h = j*B.h/n :=
  Band.h_box_of_nonneg _ (by positivity)

theorem age_mass (n j) : (age B n j).mass = j*B.mass/n := by
  simp only [Box.mass, age_h, age_band]; ring

theorem age_self {n : ℕ} (hn : 0 < n) : age B n n = B :=
  Box.ext rfl (by rw [age_h, mul_div_cancel_left₀ _ (by positivity)])

theorem age_mono (n : ℕ) : Monotone (age B n) := by
  intro i j h
  refine ⟨le_rfl, ?_⟩
  rw [age_h, age_h]
  gcongr

theorem age_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) : age B n j ≤ B :=
  (age_mono B n hj).trans_eq (age_self B hn)

end

/-- Vertical score data. -/
structure Ridge (W : Coh) (R : Type*) where
  /-- Height. -/
  M : ℝ
  /-- Score levels within each vertical sector. -/
  tier : R → ℝ → Drum.Thread W
  /-- Corresponding fractions. -/
  frac : R → ℝ → ℝ

variable {W : Coh} {R : Type*}

namespace Ridge
variable (Z : Ridge W R)

/-- The whole sector. -/
def sector (r : R) : Drum.Thread W := Z.tier r (-Z.M)

/-- The same score tier in an age prefix (at width zero). -/
def inAge (D : Drum W) (B : Box) (n j : ℕ) (r : R) (s : ℝ) : W.G.Back.Cut :=
  (D.up (age B n j) B 0).map (Z.tier r s (age B n j) 0)

/-- Class of labels. -/
def orbit [Fintype R] (rel : Setoid R) (r : R) : Finset R := by
  classical exact Finset.univ.filter (rel.r r)

structure Good [W.Here] [Fintype R] (D : Drum W) (rel : Setoid R) : Prop where
  nonneg : 0 ≤ Z.M
  anti (r) : Antitone (Z.tier r)
  floor (r) {s} : s ≤ -Z.M → Z.tier r s = Z.sector r
  ceil (r) {s} : Z.M < s → Z.tier r s = ⊥
  mesh (r) : ∃ m : Finset ℝ, ∀ s ≤ Z.M, ∃ t ∈ m, s ≤ t ∧ Z.tier r s = Z.tier r t
  frac (r) : Z.frac r (-Z.M) = 1 / Fintype.card R
  stitched (r s) : D.Stitched (Z.tier r s) (Z.frac r s)
  tight (r s) : D.Tight (Z.tier r s)
  low (r s) : D.Low (Z.tier r s)
  direct (B w) : Direct (W.H (D.S B w)) (fun r => Z.sector r B w)
  here : ∀ᶠ p in cofinite, p ∈ D.primes → ∀ h, 0 ≤ h → ∀ B w,
    Direct ((W.place p).bred h (D.S B w)) (fun r => D.bar p h B w (Z.sector r B w))
  crossing : ∀ᶠ p in cofinite, ∀ ⦃h A B⦄, D.Down p h A B → ∀ w r s,
    (D.cross p h A B w).map (D.bar p h A w (Z.tier r s A w)) ≤
      (orbit rel r).sup (fun r' => D.bar p h B w (Z.tier r' s B w))

end Ridge

namespace Lodge

variable (L : Lodge W R)

/-- Horizontal register, appended to each slot in placement. -/
def U : W.C.Ob := L.pkt * L.sep * L.Z.E

def theta : ℝ := len L.X / W.r L.sep

def K (r : R) : W.G.Back.Cut :=
  (L.shift r).map ((W.H L.pkt).full * L.X)

def I [Fintype R] [AddCommGroup R] (r : R) : W.G.Back.Cut :=
  L.Z.sum (fun σ => L.K (σ - r))

end Lodge

structure Placement (W : Coh) (R : Type*) where
  /-- Age bins. -/
  n : ℕ
  /-- Horizontal cuts, containing I. -/
  B : R → Fin n → W.G.Back.Cut
  /-- Their fractions. -/
  k : Fin n → ℝ
  /-- The slot × horizontal cut. -/
  V : Drum.Thread W

variable [Fintype R] [AddCommGroup R]

namespace Placement

open scoped BigOperators

variable (P : Placement W R)

/-- Tests for a subband, where `budget` covers score height plus any desired
other errors. -/
structure Tests (L : Lodge W R) (p : Param) (D : Drum W) (Z : Ridge W R)
    (c budget : ℝ) (A : Box) : Prop where
  rank : len (P.V A 0) ≤ W.r (D.S A 0 * L.U) * ((𝔼 j, P.k j) + c / budget)
  shallow (r j s) : ∃ t, s < t ∧
    Z.inAge D A P.n (j.val+1) r s * P.B r j ≤
      P.V A 0 ⊔ Z.inAge D A P.n (j.val+1) r t * (W.H L.U).full
  deep (r) (j : Fin P.n) (s) :
    Z.inAge D A P.n (j.val+1) r s * L.I r ≤
      P.V A 0 ⊔ Z.inAge D A P.n (j.val+1) r (s + c*p.T*p.L^5) * (W.H L.U).full

structure Good (L : Lodge W R) (p : Param) (D : Drum W) (Z : Ridge W R)
    (c budget : ℝ) : Prop where
  pos : 0 < P.n
  le (r j) : P.B r j ≤ (W.H L.U).full
  contains (r j) : L.I r ≤ P.B r j
  len (r j) : len (P.B r j) = W.r L.U * P.k j
  bound (j) : P.k j ≤ L.theta + 1/p.L^5
  splits : (D.extend L.U).Splits (active p c) P.V
  cost :
    let A := active p c
    W.cost (D.S A A.mass * L.U) (P.V A A.mass) ≤ W.r (D.S A A.mass * L.U) * p.L
  tests {I : Band} (hi : I ≤ (active p c).band) :
    P.Tests L p D Z c budget ((active p c).withBand I)

end Placement

variable [W.Here]

namespace Lodge
variable (L : Lodge W R)

/-- Geometric input to the simultaneous comparison. -/
structure Escarp (p : Param) (pr : Nat.Primes) : Prop extends L.Good (W.place pr) where
  log_le : logPrime pr ≤ p.T*p.P
  supply (s : Finset ℝ) (hne : s.Nonempty) (hs : ∀ c ∈ s, 0 < c) (H : ℝ) (hH : 0 < H) :
    ∃ (D : Drum W) (Z : Ridge W R),
      D.Good ∧ D.p = pr ∧ Z.Good D L.rel ∧
      ∀ c ∈ s, ∃ P : Placement W R, P.Good L p D Z c (Z.M + H)

end Lodge

class Simultaneous : Prop where
  winPrice {W : Coh} [W.Here] {R : Type} [Fintype R] [AddCommGroup R]
    {L : Lodge W R} {p : Param} {pr : Nat.Primes} (h : L.Escarp p pr)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    L.WinPrice p (W.place pr) 0.1 ρ (W.fee p.T L.sep L.X + 10*ρ + 1/p.L)

end OAI.NumberTheory.BSD.RADCOM.C14
