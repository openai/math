module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Ring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Bezout


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
open Common.Hodge TopologicalSpace

variable {p : Nat.Primes} (h : EdgeProfile p) (U : Clopens (WeilGroup p))

theorem subsingleton_zero : Subsingleton (0 : EdgeProfile p).R :=
  Cyc.subsingleton_zero

theorem isRegular_p : IsRegular (p : h.R) :=
  (Cyc.emb_p h).regular

theorem isRegular_X : IsRegular h.X :=
  (Cyc.emb_X h).regular

theorem cancel_X (m : ℕ) (a : h.R) : (p : h.R)^m ∣ h.X * a → (p : h.R)^m ∣ a :=
  (Cyc.embMod_X h m).cancel ((Cyc.emb_p h).pow m)

theorem complete_p : IsAdicComplete (pIdeal p h.R) h.R :=
  (Cyc.emb_p h).adic (Cyc.nil_p h)

theorem complete_X : IsAdicComplete (Ideal.span {h.X}) h.R :=
  (Cyc.emb_X h).adic (Cyc.nil_X h)

theorem X_dvd_pow_Y : ∃ n : ℕ, h.X ∣ h.Y^n :=
  Cyc.X_dvd_pow_Y h

theorem Y_dvd_pow_X : ∃ n : ℕ, h.Y ∣ h.X^n :=
  Cyc.Y_dvd_pow_X h

/-- Clopen pieces detect equality. -/
theorem split_ker (a : h.R) :
    h.res _ (h.restrict_le U) a = 0 → h.res _ (h.restrict_le Uᶜ) a = 0 → a = 0 :=
  Cyc.split_ker h U a

/-- After multiplying by `w`, elements on the clopen part extend
by zero. -/
@[expose] def CanExtend (w : h.R) : Prop :=
  ∀ a : (h.restrict U).R, ∃ b : h.R,
    h.res _ (h.restrict_le U) b = h.res _ (h.restrict_le U) w * a ∧
    h.res _ (h.restrict_le Uᶜ) b = 0

theorem canExtend_pow : ∃ n : ℕ, h.CanExtend U (h.X^n) :=
  Cyc.extend_pow h U

theorem canExtend_degree (d : ℤ) (s : ℚ≥0) :
    h.mass < (s : ℝ) → h.CanExtend (fiber p d) (h.x (AInf.zPow p s)) :=
  Cyc.extend_degree h d s

/-- Uniform thin estimate on inertia, cost linear in the maximum,
even when profile itself is fine. -/
theorem canExtend_inertia :
    ∃ C : ℝ, 0 < C ∧ ∀ h : EdgeProfile p, h.OnDegree 0 →
      ∀ s : ℚ≥0, C * h.height 0 < (s : ℝ) →
        h.CanExtend U (h.x (AInf.zPow p s)) :=
  Cyc.extend_inertia U

theorem xy_dvd (hd : h.OnDegree 0) (s t : ℚ≥0) (hst : (s : ℝ) + h.height 0 < t) :
    h.x (AInf.zPow p s) ∣ h.y (AInf.zPow p t) :=
  (Cyc.trade_z h hd s t hst).1

theorem yx_dvd (hd : h.OnDegree 0) (s t : ℚ≥0) (hst : (s : ℝ) + h.height 0 < t) :
    h.y (AInf.zPow p s) ∣ h.x (AInf.zPow p t) :=
  (Cyc.trade_z h hd s t hst).2

theorem small_clopen (hd : h.OnDegree 0) (g : WeilGroup p) (hg : g ∈ h.support)
    (a : AInf p) (N : ℕ) :
    ∃ U : Clopens (WeilGroup p), g ∈ U ∧ ∀ g' ∈ U,
      (h.restrict U).y a - (h.restrict U).x (WeilGroup.gal g' • a) ∈
        Ideal.span {(p : (h.restrict U).R), (h.restrict U).X^N} :=
  Cyc.small_clopen h hd g hg a N

theorem associated_xi (hd : h.OnDegree 0) (j : ℤ) (hj : h.height 0 ≤ (p : ℝ)^j) :
    Associated (h.x (AInf.xi p j)) (h.y (AInf.xi p j)) :=
  Cyc.associated_xi h hd j hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
