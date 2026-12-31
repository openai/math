module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Descend
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Slit

/-! Single-coordinate radius bookkeeping. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Real Filter

def boost (k : ℕ) (a : ℝ) : ℝ := (k:ℝ)^5 * (a+1)

theorem one_boost {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : 1 ≤ a) : 1 ≤ boost k a :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hk)) (by linarith)

def peeled (θ s : ℝ) (C : ℕ) (H : ℝ) : ℝ := θ / s * exp (C * (1+H)^2)

def cloak (p k C : ℕ) (r R s H : ℝ) : ℝ :=
  boost k 1 * (p*R) + peeled (p*r) s C H

variable {k p : ℕ} {r R s δ : ℝ}

/-- Radius δ is the allowed rounding error. -/
structure Fit (p : ℕ) (r s δ : ℝ) : Prop where
  ps : 1 ≤ s
  pr : 0 < r
  pad : 1 ≤ p * (r/s)
  err : δ ≤ p * (r/s)

theorem Fit.right (F : Fit p r s δ) : r/s ≤ r :=
  div_le_self F.pr.le F.ps

theorem Fit.unit (F : Fit p r s δ) {k : ℕ} (hk : 1 ≤ k)
    {a b : ℝ} (ha : 1 ≤ a) (b₀ : r/s ≤ b) : 1 ≤ boost k a * (p*b) :=
  one_le_mul_of_one_le_of_one_le (one_boost hk ha)
    (F.pad.trans (mul_le_mul_of_nonneg_left b₀ (by positivity)))

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    {L : ProLattice E X} {T : TanShift E} {z : L.Fiber T} {g : T.copy X}

theorem Fit.below (F : Fit p r s δ) (K : L.C ≤ k)
    {a b b' : ℝ} (ha : 1 ≤ a) (b₀ : r/s ≤ b)
    (bb : b' ≤ a*b)
    (small : z ∈ L.disk T b')
    (err : p • z - L.lat T g ∈ L.disk T δ) :
    ∀ᶠ σ in T.env, T.rep g σ ∈ L.ball (boost k a * (p*b)) := by
  have kb : (L.C:ℝ) ≤ k := by exact_mod_cast K
  have pb : 1 ≤ (p:ℝ)*b := F.pad.trans (by gcongr)
  have a0 := zero_le_one.trans ha
  have bn := (div_nonneg F.pr.le (zero_le_one.trans F.ps)).trans b₀
  refine pro_low L (by positivity : 0 ≤ a*b)
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ a+1) pb)
    ?_ ?_ (L.disk_mono T bb small) err
  · rw [add_mul, one_mul, mul_left_comm a]
    exact add_le_add le_rfl (F.err.trans (by gcongr))
  · rw [boost, mul_assoc]
    gcongr

variable {C : ℕ} {H : ℝ}

theorem Fit.peel_ge (F : Fit p r s δ) (C : ℕ) (H : ℝ) :
    p * (r/s) ≤ peeled (p*r) s C H := by
  rw [peeled, mul_div_assoc]
  exact le_mul_of_one_le_right (zero_le_one.trans F.pad)
    (one_le_exp_iff.mpr (by positivity))

/-- Cost lifted from observing the peeled value modulo m.
Ground assumption w typically established via finite peeling and `Rungs`.
-/
theorem Fit.pass (F : Fit p r s δ) (pp : 0 < p) (K : L.C ≤ k)
    {m f : ℕ} (fp : 0 < f)
    (deep : (k:ℝ)^3 * 2 * f * cloak p k C r R s H < m)
    (rR : r ≤ R) (crude : z ∈ L.disk T R)
    (err : p • z - L.lat T g ∈ L.disk T δ)
    {c : ℝ} (hc : 0 ≤ c)
    (w : ∀ᶠ σ in T.env, E.Force c (fun a =>
      ∃ y ∈ L.ball (f * peeled (p*r) s C H),
        ∃ z, f • a • T.rep g σ - y = m • z)) :
    T.target.Force c (fun a => a • z ∈ L.disk T (offer k C s H r)) := by
  have kb : (L.C:ℝ) ≤ k := by exact_mod_cast K
  have k1 := (one_le_two.trans L.two_le).trans K
  have b₀ := F.right.trans rR
  have u := F.unit k1 le_rfl b₀
  have ge := F.peel_ge C H
  have ep := F.pad.trans ge
  refine fiber_low L pp err (one_le_mul_of_one_le_of_one_le L.C_one ep) hc ?_ ?_
  · filter_upwards [F.below K le_rfl b₀ (by rw [one_mul]) crude err, w] with σ lo fee
    refine fee.imp fun a ⟨y,low,diff⟩ => ?_
    have base : boost k 1*(p*R) ≤ cloak p k C r R s H :=
      le_add_of_nonneg_right (zero_le_one.trans ep)
    have cl := zero_le_one.trans (u.trans base)
    exact unmask L ep
      (show _ ≤ cloak p k C r R s H from le_add_of_nonneg_left (zero_le_one.trans u))
      (L.mono u base (L.stable u a lo)) fp (lt_of_le_of_lt (by gcongr) deep) low diff
  · let y := peeled (p*r) s C H
    have yp : 0 ≤ y := zero_le_one.trans ep
    show δ + _ * (_ * y) ≤ _
    calc
      _ ≤ y + k^3 * (k*y) := add_le_add (F.err.trans ge) (by gcongr)
      _ = p * offer k C s H r := by dsimp [offer,y,peeled]; ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
