module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC

/-!
# Legal pairs for calibration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV
open Cones

section

variable {y : Finset ℕ} {B : Box} {i j : ℕ} {e l : ℝ} {A : HMat ℕ}
  (p : CalPair y B i j e l A) {Λ : Type*}

namespace CalPair
include p

lemma ne : i ≠ j := by
  intro eq; exact p.fresh (eq ▸ p.mem)

lemma color : color j = .E := by
  simp [OAI.NumberTheory.BSD.RADCOM.color, show j % 2 = 0 by have := p.mod; omega]

lemma room : VMark.Room .E y {j} where
  disjoint := by simpa using p.fresh
  color hk := (Finset.mem_singleton.mp hk).symm ▸ p.color

lemma pairing : (Pairing.one (Λ := Λ) i j).Valid y {j} :=
  Pairing.valid_one p.mem (Finset.mem_singleton_self j)

omit p in
lemma signed [AddCommGroup Λ] (_ : CalPair y B i j e l A) : (Pairing.one (Λ := Λ) i j).Signed :=
  fun _ _ => SignedTag.id

lemma valid : (Event.coneConst {i} e l).Valid B {i} := by
  intro t ht; rcases ht with rfl
  exact Test.valid_const (Finset.Subset.refl _) p.slope

lemma legal : (Event.coneConst {i} e l).Legal B (Pairing.one (Λ := Λ) i j) A := by
  intro t ht; rcases ht with rfl
  intro k hk; have : k = i := Finset.mem_singleton.mp hk
  subst k; exact p.small

lemma mem_tail :
    A ∈ (Event.coneConst {i} e l).tail (y ∪ {j}) B (Pairing.one (Λ := Λ) i j) :=
  p.dp.mem_dpHull p.legal

end CalPair

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {G} (v : PhaseV T W P G)

/-- Ambient pen for calibration, in bundles. -/
abbrev calSlot [T.CoreBridge] (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) :=
  v.eventSlot {j} B w (.one i j) (.coneConst {i} e l)

abbrev calKer [T.CoreBridge] (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (U : Set (Z G)) :=
  v.maskedKer {j} B w (.one i j) (.coneConst {i} e l) U

namespace CalPair
variable {v} {c K : ℝ}

include p

lemma mem_slot [T.CoreBridge] (hv : v.Valid y c K) (w) :
    A ∈ (v.calSlot B w i j e l).dom :=
  hv.event_mem p.mem_tail

lemma mem_q [T.CoreBridge] (hv : v.Valid y c K) (w U) :
    A ∈ (v.calQ B w i j e l U).dom :=
  p.mem_slot hv w

variable [MaskTheory] [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete]
  (hv : v.Valid y c K) (hm : v.Masks y) (good : ∀ p ∈ P, T.E.Good p)

include hv hm good

lemma masked {U} (hU : MeasurableSet U) :
    v.MaskedCuts y {j} c (.one i j) B (.coneConst {i} e l) U :=
  (hm.maskLaw hv good p.room).masked p.pairing p.signed p.valid hU

lemma fine {U} (hU : MeasurableSet U) (w) :
    (v.calQ B w i j e l U).Fine :=
  ((p.masked hv hm good hU).pec w).quotient

lemma flat {U} (hU : MeasurableSet U) (w) :
    (v.calSlot B w i j e l).gen.FlatCut (v.calKer B w i j e l U) :=
  ((p.masked hv hm good hU).pec w).flat

end CalPair

end

end OAI.NumberTheory.BSD.RADCOM.PhaseV
