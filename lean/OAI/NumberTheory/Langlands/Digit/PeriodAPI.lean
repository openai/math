module

public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.Digit.Unfold

/-!
# Period API
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands


open Function Set

lemma exp_period (p : ℕ) [Fact p.Prime] (j : ℤ) : Real.exp (j • logP p) = (p : ℝ)^j := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [zsmul_eq_mul, logP, ← Real.log_zpow, Real.exp_log (zpow_pos hp _)]

section

variable (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D]

/-- An auxiliary definition to specify a Frobenius map by uniqueness. -/
def IsLocFrob (j : ℤ) (f : DLoc p D →+ DLoc p D) : Prop :=
  ∀ (q : ℚ) (x : DA p D),
    f (qmul p _ q (inc p _ x)) =
      qmul p _ ((p : ℚ)^j * q) (inc p _ (DA.frob p D j x))

variable {p D} in
/-- Frobenius power on localized digit modules. -/
def locFrob (j : ℤ) : DLoc p D →+ DLoc p D :=
  Classical.epsilon (IsLocFrob p D j)

/-- Frobenius and periodicity for finite p-group labels. -/
class PeriodFacts : Prop where
  frob_ι (j : ℤ) (x : D) :
    DA.frob p D j (DA.ι p x) = DA.ι p x
  frob_smul (j : ℤ) (r : AinfC p) (x : DA p D) :
    DA.frob p D j (r • x) = boxPhi p j r • DA.frob p D j x
  frob_zero (x : DA p D) : DA.frob p D 0 x = x
  frob_add (i j : ℤ) (x : DA p D) :
    DA.frob p D (i+j) x = DA.frob p D i (DA.frob p D j x)
  locFrob_inc (j : ℤ) (x : DA p D) :
    locFrob j (inc p _ x) = inc p _ (DA.frob p D j x)
  locFrob_smul (j : ℤ) (r : AinfC p) (x : DLoc p D) :
    locFrob j (r • x) = boxPhi p j r • locFrob j x
  locFrob_qmul (j : ℤ) (q : ℚ) (x : DLoc p D) :
    locFrob j (qmul p _ q x) = qmul p _ ((p : ℚ)^j * q) (locFrob j x)
  locFrob_zero (x : DLoc p D) : locFrob 0 x = x
  locFrob_add (i j : ℤ) (x : DLoc p D) : locFrob (i+j) x = locFrob i (locFrob j x)
  locFrob_mem {x : DLoc p D} {U : DRaw p D} {j : ℤ} :
    locFrob j x ∈ frobRaw j U ↔ x ∈ U
  frobRaw_zero (U : DRaw p D) : frobRaw 0 U = U
  frobRaw_add (i j : ℤ) (U : DRaw p D) :
    frobRaw (i+j) U = frobRaw i (frobRaw j U)
  frobRaw_le (j : ℤ) {U V : DRaw p D} : frobRaw j U ≤ frobRaw j V ↔ U ≤ V
  frobRaw_sup (j : ℤ) (U V : DRaw p D) :
    frobRaw j (U ⊔ V) = frobRaw j U ⊔ frobRaw j V
  frobRaw_inf (j : ℤ) (U V : DRaw p D) :
    frobRaw j (U ⊓ V) = frobRaw j U ⊓ frobRaw j V
  frobRaw_std (j : ℤ) : frobRaw j (std p (DA p D)) = std p _
  frobRaw_shift (j : ℤ) (t : ℝ) (U : DRaw p D) :
    frobRaw j (shift t U) = shift ((p : ℝ)^j * t) (frobRaw j U)
  gap_frobRaw (j : ℤ) {U V : DRaw p D} :
    IsLat U → IsLat V →
      boxGap p (frobRaw j U) (frobRaw j V) = (p : ℝ)^j * boxGap p U V
  shell {U : DShell p D} {a : ℝ} :
    FPeriodic U → IsShellOn U a (a + logP p) → ∀ b c, IsShellOn U b c
  bounds {U : DShell p D} {a h k : ℝ} :
    FPeriodic U → BetweenOn h k U a (a + logP p) → ∀ b c, BetweenOn h k U b c
  fg {U : DShell p D} {a : ℝ} :
    FPeriodic U → FGOn U a (a + logP p) → ∀ b c, FGOn U b c
  gap {U V : DShell p D} :
    FPeriodic U → FPeriodic V → IsShell U → IsShell V →
      ∀ a, gapOn U V a (a + logP p) = gapOn U V (-logP p) 0

variable (E : Type) [AddCommGroup E]

class PeriodMaps : Prop where
  map_frobRaw (j : ℤ) (f : D →+ E) (U : DRaw p D) :
    (frobRaw j U).map (DA.loc p f) = frobRaw j (U.map (DA.loc p f))
  comap_frobRaw (j : ℤ) (f : D →+ E) (V : DRaw p E) :
    (frobRaw j V).comap (DA.loc p f) = frobRaw j (V.comap (DA.loc p f))
  locFrob_loc (j : ℤ) (f : D →+ E) (x : DLoc p D) :
    locFrob j (DA.loc p f x) = DA.loc p f (locFrob j x)

end

class PeriodAPI : Prop extends API where
  facts (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] [PPower p D] :
    PeriodFacts p D
  maps (p : ℕ) [Fact p.Prime] (D E : Type) [AddCommGroup D] [Finite D] [PPower p D]
    [AddCommGroup E] [Finite E] [PPower p E] : PeriodMaps p D E

attribute [instance] PeriodAPI.facts PeriodAPI.maps

export PeriodFacts (frob_ι frob_smul frob_zero frob_add locFrob_inc locFrob_smul locFrob_qmul
  locFrob_zero locFrob_add locFrob_mem frobRaw_zero frobRaw_add frobRaw_le frobRaw_sup
  frobRaw_inf frobRaw_std frobRaw_shift gap_frobRaw)
export PeriodMaps (map_frobRaw comap_frobRaw locFrob_loc)

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {U V : DShell p D} {a u : ℝ}

section
variable [PeriodFacts p D]

lemma periodize_eq (h : u ∈ Ioc a (a + logP p)) : periodize a U u = U u :=
  unfoldFrom_of_mem h frobRaw_zero

lemma fPeriodic_periodize (a : ℝ) (U : DShell p D) : FPeriodic (periodize a U) :=
  fun _ _ => unfoldFrom_sub_zsmul frobRaw_add _


lemma FPeriodic.sup (hU : FPeriodic U) (hV : FPeriodic V) : FPeriodic (U ⊔ V) := by
  intro j u
  rw [Pi.sup_apply, Pi.sup_apply, hU, hV, frobRaw_sup]

lemma FPeriodic.inf (hU : FPeriodic U) (hV : FPeriodic V) : FPeriodic (U ⊓ V) := by
  intro j u
  rw [Pi.inf_apply, Pi.inf_apply, hU, hV, frobRaw_inf]

lemma fPeriodic_std : FPeriodic (fun _ => std p (DA p D)) :=
  fun _ _ => (frobRaw_std _).symm

lemma FPeriodic.delta (hU : FPeriodic U) (t : ℝ) : FPeriodic (delta t U) := by
  intro j u
  rw [Digit.delta, Digit.delta, frobRaw_shift, hU, neg_sub, sub_eq_add_neg, Real.exp_add,
    exp_period, mul_left_comm]

lemma FPeriodic.shell_iff (hU : FPeriodic U) (a : ℝ) :
    IsShellOn U a (a + logP p) ↔ IsShell U := by
  refine ⟨fun h => PeriodFacts.shell hU h _ _, fun h => ?_⟩
  exact PeriodFacts.shell hU (a := -logP p) (by rw [neg_add_cancel]; exact h) _ _

lemma IsShellOn.periodize (h : IsShellOn U a (a + logP p)) : IsShell (periodize a U) :=
  PeriodFacts.shell (fPeriodic_periodize a _) (h.congr fun _ hu => (periodize_eq hu).symm) _ _

lemma BetweenOn.periodize {h k : ℝ} (hb : BetweenOn h k U a (a + logP p)) (b c : ℝ) :
    BetweenOn h k (periodize a U) b c :=
  PeriodFacts.bounds (fPeriodic_periodize a _) (hb.congr fun _ hu => (periodize_eq hu).symm) _ _

lemma gap_periodize (hU : IsShellOn U a (a + logP p)) (hV : IsShellOn V a (a + logP p)) :
    (physical p D).gap (periodize a U) (periodize a V) = gapOn U V a (a + logP p) :=
  (PeriodFacts.gap (fPeriodic_periodize a _) (fPeriodic_periodize a _)
    hU.periodize hV.periodize a).symm.trans
      (gapOn_congr (fun _ => periodize_eq) (fun _ => periodize_eq))

end

variable {E : Type} [AddCommGroup E] {W : DShell p E}

lemma FPeriodic.project [PeriodMaps p D E] (hU : FPeriodic U) (f : D →+ E) :
    FPeriodic (project f U) := by
  intro j u
  rw [Digit.project, Digit.project, hU, map_frobRaw]

lemma FPeriodic.restrict [PeriodMaps p D E] (hW : FPeriodic W) (f : D →+ E) :
    FPeriodic (restrict f W) := by
  intro j u
  rw [Digit.restrict, Digit.restrict, hW, comap_frobRaw]

lemma FPeriodic.direct [PeriodAPI] [Finite D] [PPower p D] [Finite E] [PPower p E]
    (hU : FPeriodic U) (hW : FPeriodic W) : FPeriodic (direct U W) :=
  (hU.project _).sup (hW.project _)

end OAI.NumberTheory.Langlands.Digit
