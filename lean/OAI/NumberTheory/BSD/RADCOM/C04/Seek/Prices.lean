module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Sim
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.HeckeWeil.AR.Arith

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter

/-- Uniform place weights at each prime. -/
abbrev placeWeight (K : NF) (_ : FinPlace K) : ℝ := (Module.finrank ℚ K : ℝ)⁻¹

/-- Any extension of the absolute value at a finite place works.
Here we pick one via `AV.lift`. -/
def placeAbs {K : NF} {p : Nat.Primes} (v : FinEmb K p) : Abs (some p) :=
  (Emb.av (K := K) (r := some p) v).lift

variable {E : Curve} {g : ℕ} {K : NF}

/-- Specialization distance comparison at price α. -/
def Close {I : Type*} {w : I → ℝ} (A : Arith w) (v : I) (f g : A.X) (α ε : ℝ) : Prop :=
  dist (A.R v (dil α f)) (A.R v (dil α g)) ≤ ε * α

/-- First component price requirements at packet level k, widths R W, uniform constant C.
Membership of packetField in K is a hypothesis as it is used to type Frobenius. -/
structure Prices (A : Arith.{1} (placeWeight K)) (S : Tuner E g A.X)
    (R W C : ℝ) (k : ℕ) (sub : E.packetField k ≤ K) : Prop where
  sim_cap (s) : s.Valid W k → InCap 0 1 (S.sim s)
  sim_split (s : Sim E g) : s.Valid W k → ∀ t, ∃ U, IsCompl (cut (S.sim s) t) U
  sim_height (s : Sim E g) : s.Valid W k →
    A.h (S.sim s) ≤ ↑(len (S.sim s) * s.box.nuHi * s.budget R W C k : ℝ)
  translate (s : Sim E g) : s.Valid W k →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p in cofinite, ∀ v : FinEmb K p, ∀ σ : Gal(KB/ℚ),
      σ.restrictNormal (E.packetField k) = frobeniusAt (v.comp (NF.incl sub).toRingHom) →
      Close A ⟨p, v⟩ (S.sim s) (S.sim (s.translate (Real.log p.val) σ⁻¹))
        (s.box.h * s.box.nuLo * Real.log p.val) ε
  contact (s : Sim E g) : s.Valid W k →
    ∀ i, 0 < s.c i → s.box.h ≤ R / s.c i →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p in cofinite, ∀ v : FinEmb K p,
      ∀ q ∈ E.rational (E.packetField k),
        s.P i ≠ q → 0 < E.contact (placeAbs v) (s.P i - q) →
        Close A ⟨p, v⟩ (S.sim s) (S.sim (s.changePoint i q))
          ((R / s.c i) * s.box.nuLo * E.contact (placeAbs v) (s.P i - q)) ε
  digit_cap (p) : E.PGood p → InCap 0 1 (S.digit p)
  digit_split (p) : E.PGood p → ∀ t, ∃ U, IsCompl (cut (S.digit p) t) U
  digit_height (p) : E.PGood p → A.h (S.digit p) ≠ ⊤
  digit_level (p) : E.PGood p → ∀ t : ℝ, 0 < t → t ≤ 1 → len (cut (S.digit p) t) = 1 - t
  digit_close (p) : E.PGood p → ∀ b : Box, b.h = W / Real.log p.val →
    ∀ v : FinEmb K p, ∃ f, InCap 0 1 f ∧ S.sim ⟨b, .all, 0, 0⟩ ≤ f ∧
      Close A ⟨p, v⟩ (S.digit p) f (W * b.nuLo) 0

end OAI.NumberTheory.BSD.RADCOM.Find
