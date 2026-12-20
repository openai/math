module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Eventual
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! Sandwiching slopes at arbitrary widths from bounds at signed
scalar diagonal widths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12
open Coh Pen Filter

variable {T : Tower} {κ : Type*} {W : Coh}

def endpoint (S : Finset ℕ) (m : ℕ) : HMat ℕ :=
  m^2 • HMat.diagId S

lemma endpoint_width (S) (m) : (endpoint S m).Width S :=
  (HMat.Width.diagId S).nsmul _

structure Sandwich (W : Coh) [W.C.Linear KB] (H : Ultrafilter κ)
    (F : κ → Pen T W.C) (S : Finset ℕ) : Prop extends
    EvEx H F S (all S), EvLinear H F (all S) where
  bundle (k u) : W.Bundle ((F k).obj u)
  rank (k u) : W.r ((F k).obj u) = 1
  bounds (m : ℕ) : ∃ b, ∀ᶠ k in H,
    (W.slope ((F k).obj (endpoint S m))).Upper b ∧
    (W.slope ((F k).obj (-endpoint S m))).Lower (-b)

namespace Sandwich

variable {S : Finset ℕ} {u v : HMat ℕ} [Steps]

lemma exists_endpoint (hu : u.Width S) : ∃ m, u ≤ endpoint S m := by
  obtain ⟨q,hq,h⟩ := Steps.bound hu.on
  obtain ⟨n,hn⟩ := exists_nat_gt q
  refine ⟨n,h.trans ?_⟩
  rw [endpoint, ← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_le_smul_of_nonneg_right
    (hn.le.trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n))
    (HMat.diagId_nonneg _)

variable [W.C.Linear KB] [W.Core] [T.Laws] {H : Ultrafilter κ} {F : κ → Pen T W.C}
  (h : Sandwich W H F S)
include h

lemma upper (hu : u.Width S) (hv : v.Width S) (le : u ≤ v) (b : ℝ) :
    ∀ᶠ k in H, (W.slope ((F k).obj v)).Upper b → (W.slope ((F k).obj u)).Upper b := by
  refine Steps.walk
    (P := fun v => ∀ᶠ k in H, (W.slope ((F k).obj v)).Upper b → (W.slope ((F k).obj u)).Upper b)
    hu hv le zero_lt_one (.of_forall fun _ g => g) ?_
  intro x d hx hd step _ _ _ ih
  obtain ⟨s,t,p⟩ := T.exists_pencil step
  filter_upwards [h.exAt hx hd step p, ih] with k e hk
  intro g
  apply hk
  have a := h.bundle k (x + d)
  apply (W.integral_eta (h.bundle k x) (a.plus a) ((F k).col_on ..)).upper
    (W.η.mono_arrT e.mono)
  rw [W.slope_plus a a, SLaw.upper_add_iff]
  exact ⟨g,g⟩

lemma lower (hu : u.Width S) (hv : v.Width S) (le : u ≤ v) (b : ℝ) :
    ∀ᶠ k in H, (W.slope ((F k).obj u)).Lower b → (W.slope ((F k).obj v)).Lower b := by
  refine Steps.walk
    (P := fun v => ∀ᶠ k in H, (W.slope ((F k).obj u)).Lower b → (W.slope ((F k).obj v)).Lower b)
    hu hv le zero_lt_one (.of_forall fun _ g => g) ?_
  intro x d hx hd step _ _ _ ih
  obtain ⟨s,t,p⟩ := T.exists_pencil step
  filter_upwards [h.exAt (hx.sub (step.width hd)) hd step p, ih] with k e hk
  intro g
  have z := (F k).row_on (x-d) d s t
  rw [sub_add_cancel] at z
  have a := h.bundle k x
  apply (W.integral_eta (a.plus a) (h.bundle k _) z).lower (W.η.epi_arrT e.epi)
  rw [W.slope_plus a a, SLaw.lower_add_iff]
  exact ⟨hk g,hk g⟩

lemma admissible : Admissible (W := fun _ => W) H F (all S) := by
  intro u hu
  change u.Width S at hu
  obtain ⟨m,hm⟩ := exists_endpoint hu
  obtain ⟨n,hn⟩ := exists_endpoint hu.neg
  obtain ⟨a,ha⟩ := h.bounds m
  obtain ⟨b,hb⟩ := h.bounds n
  refine ⟨.of_forall fun k => h.bundle k u,
    SLaw.UI.of_compact (SLaw.isCompact_supported 1 (-b) a) ?_⟩
  filter_upwards [ha, hb, h.upper hu (endpoint_width ..) hm a,
    h.lower (endpoint_width S n).neg hu (by simpa using neg_le_neg hn) (-b)] with k x y v w
  exact ⟨((h.bundle k u).slope_mass.trans (h.rank k u)).le, w y.2, v x.1⟩

end Sandwich
end OAI.NumberTheory.BSD.RADCOM.C12
