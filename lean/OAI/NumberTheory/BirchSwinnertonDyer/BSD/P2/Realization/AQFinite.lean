module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful

/-!
# Finite realizations of arithmetic operators

Bounded tower operators at p on a realization's reference object, and
faithful realization of AQ into these.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization

open P3 Log
variable (R : Realization) (p : Nat.Primes)

attribute [-simp] End.one_def End.mul_def

@[expose] section

@[instance_reducible] def fDiagram : FDiagram p where
  R k := End (R.Wmod (p.val ^ k))
  red h := R.red (pow_dvd_pow _ h)
  red_refl := R.red_rfl
  red_red _ _ _ := R.red_red ..
  kill x := by rw [nsmul_eq_mul, R.Wmod_end_char, zero_mul]
  cancel x := (R.red_zero_iff (pow_add ..) (pow_ne_zero _ p.prop.ne_zero) x).mpr
  divide x := R.red_divide (pow_add ..) (pow_ne_zero _ p.prop.ne_zero) x

/-- The bounded tower operator package at p. -/
def tower : FTower (R.fDiagram p) := (R.fDiagram p).tower

/-- Ring of bounded tower operators. -/
abbrev F := (R.tower p).F

/-- Integral operators. -/
abbrev fi : Subring (R.F p) := (R.tower p).fi
abbrev Fi := ↥(R.fi p)

/-- Reductions of tower operators. -/
abbrev redF (k : ℕ) : R.Fi p →+* End (R.Wmod (p.val ^ k)) := (R.tower p).red k

theorem red_redF {m n : ℕ} (h : m ≤ n) (x : R.Fi p) :
    R.red (pow_dvd_pow p.val h) (R.redF p n x) = R.redF p m x :=
  (R.tower p).red_red h x

/-- Version matching divisibility proofs. -/
@[simp]
theorem red_redF' {m n : ℕ} (h : p.val ^ m ∣ p.val ^ n) (x : R.Fi p) :
    R.red h (R.redF p n x) = R.redF p m x :=
  R.red_redF p ((Nat.pow_dvd_pow_iff_le_right p.prop.one_lt).mp h) x

theorem redF_ext {x y : R.Fi p} (h : ∀ k, R.redF p k x = R.redF p k y) : x = y :=
  (R.tower p).red_ext h

theorem redF_zero_iff (x : R.Fi p) (k) :
    R.redF p k x = 0 ↔ ∃ y, (p.val ^ k) • y = x :=
  (R.tower p).red_zero_iff ..

/-- Constructor for integral operators. -/
def mkFi (x : ∀ k, End (R.Wmod (p.val ^ k)))
    (hx : ∀ ⦃m n⦄ (h : m ≤ n), R.red (pow_dvd_pow _ h) (x n) = x m) :
    R.Fi p := (R.tower p).lift x hx

@[simp] theorem redF_mkFi (x) (hx) (k) :
    R.redF p k (R.mkFi p x hx) = x k :=
  (R.tower p).red_lift ..

/-- Integral scalar map. -/
abbrev scalarF : ℤ_[p] →+* R.Fi p := (R.tower p).scalar

@[simp] theorem scalarF_val (x : ℤ_[p]) :
    (R.scalarF p x : R.F p) = algebraMap ℚ_[p] (R.F p) x := rfl

theorem redF_scalarF (x : ℤ_[p]) (k) :
    R.redF p k (R.scalarF p x) = (PadicInt.toZModPow k x).val :=
  (R.tower p).red_scalar ..

theorem fi_isSpan : RatSpan.IsSpan (R.fi p).subtype where
  inj := Subtype.val_injective
  clr x :=
    let ⟨k, hk⟩ := (R.tower p).clear x
    ⟨p.val ^ k, pow_pos p.prop.pos k, ⟨_, hk⟩, rfl⟩

theorem clear_finite {ι : Type*} [Finite ι] (x : ι → R.F p) :
    ∃ k : ℕ, ∀ i, (p.val ^ k) • x i ∈ R.fi p := by
  have h (i) : RatSpan.Cleared (R.fi p) (x i) := by
    obtain ⟨k, hk⟩ := (R.tower p).clear (x i)
    exact ⟨p.val ^ k, pow_pos p.prop.pos k, hk⟩
  obtain ⟨n, hn, hx⟩ := RatSpan.cleared_family h
  obtain ⟨k, hk⟩ := (R.tower p).replace_denom n hn
  exact ⟨k, fun i ↦ hk _ (hx i)⟩

/-! ### Realization -/

abbrev AQ := R.W.AQ

end

private def integralTower : R.A →+* R.Fi p :=
  (R.tower p).liftHom (fun k ↦ R.reduce (p.val ^ k))
    (fun a _ _ _ ↦ R.red_reduce _ a)

/-- Finite realization on bounded towers. -/
def af : R.AQ →+* R.F p :=
  R.W.aAQ_isSpan.lift ((R.fi p).subtype.comp (integralTower R p))

private lemma af_aAQ_aux (x : R.A) :
    R.af p (R.W.aAQ x) = integralTower R p x :=
  R.W.aAQ_isSpan.lift_apply ..

@[expose] section

@[simp] theorem af_aAQ_mem (x : R.A) : R.af p (R.W.aAQ x) ∈ R.fi p := by
  rw [af_aAQ_aux]
  exact (integralTower R p x).property

theorem af_mem {x : R.AQ} (hx : x ∈ R.W.iAQ) : R.af p x ∈ R.fi p := by
  obtain ⟨a, rfl⟩ := R.W.mem_iAQ_iff.mp hx
  exact R.af_aAQ_mem ..

/-- Integral realization. Defined via `af` for strict compatibility. -/
def afi : R.A →+* R.Fi p :=
  ((R.af p).comp R.W.aAQ).codRestrict (R.fi p) (R.af_aAQ_mem p)

@[simp] theorem af_aAQ (x : R.A) :
    R.af p (R.W.aAQ x) = R.afi p x := rfl

@[simp] theorem redF_afi (x : R.A) (k) :
    R.redF p k (R.afi p x) = R.reduce (p.val ^ k) x := by
  have h : R.afi p x = integralTower R p x := Subtype.ext (R.af_aAQ_aux p x)
  rw [h]
  exact (R.tower p).red_liftHom ..

theorem afi_injective : Function.Injective (R.afi p) := by
  intro x y h
  apply R.reduce_jointly p
  intro k
  rw [← R.redF_afi, ← R.redF_afi, h]

theorem af_injective : Function.Injective (R.af p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨d, hd, a, ha⟩ := R.W.aAQ_isSpan.clr x
  have h : a = 0 := by
    apply R.afi_injective p
    apply Subtype.ext
    rw [← af_aAQ, ← af_aAQ, ← ha, map_nsmul, hx, smul_zero, map_zero, map_zero]
  exact RatSpan.nsmul_inj d hd (by simp [ha, h])

@[simp] theorem afi_inj {x y : R.A} :
    R.afi p x = R.afi p y ↔ x = y :=
  (R.afi_injective p).eq_iff

@[simp] theorem af_inj {x y : R.AQ} :
    R.af p x = R.af p y ↔ x = y :=
  (R.af_injective p).eq_iff

/-! ### Plot -/

/-- Local denominators only. -/
def plotF : Plot (R.F p) := Plot.localDenom (R.fi p)

variable {I : Type} {b : Budget I}

theorem plotF_tame_iff {x : I → R.F p} :
    (R.plotF p).Tame b x ↔ LocalDenom (R.fi p) b x := .rfl

theorem plotF_tame_integral {x : I → R.F p} (hx : ∀ i, x i ∈ R.fi p) :
    (R.plotF p).Tame b x :=
  LocalDenom.integral hx

theorem plotF_tame_iff_pow {x : I → R.F p} :
    (R.plotF p).Tame b x ↔
      ∀ t : ℝ, ∃ k : ℕ, ∀ i, b.u i ≤ t → (p.val ^ k) • x i ∈ R.fi p := by
  constructor
  · intro h t
    obtain ⟨n, hn, h⟩ := h t
    obtain ⟨k, hk⟩ := (R.tower p).replace_denom n hn
    exact ⟨k, fun i hi ↦ hk _ (h i hi)⟩
  · intro h t
    obtain ⟨k, hk⟩ := h t
    exact ⟨p.val ^ k, pow_pos p.prop.pos k, hk⟩

theorem plotF_tame_const (b : Budget I) (x : R.F p) :
    (R.plotF p).Tame b (fun _ ↦ x) := by
  obtain ⟨k, hk⟩ := (R.tower p).clear x
  exact (R.plotF_tame_iff_pow p).mpr fun _ ↦ ⟨k, fun _ _ ↦ hk⟩

theorem plotF_good_iff {m n : I → Shape} {x : CMat (R.F p) m n} :
    (R.plotF p).Good b x ↔ b.Fits m ∧ b.Fits n ∧ MatLocalDenom (R.fi p) b x :=
  Plot.good_localDenom_iff ..

@[instance_reducible]
def afHom : PlotHom R.W.plotAQ (R.plotF p) :=
  .of (R.af p) fun h ↦ h.2.map (R.af p) (fun _ ↦ R.af_mem p)

@[simp] theorem afHom_f : (R.afHom p).f = R.af p := rfl

end

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
