module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.CalibrationData
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Semidecision

/-!
# Period calibration algorithm

Using finitely much fixed pinning information it is possible
to semidecide existence of a point in a fixed patch satisfying
an input semialgebraic condition on periods there, provided
that

1. for each fixed point the test is open on matrices,
2. in the patches at matrices giving the correct flag,
   it depends on the matrix only through its flag.

One can add arbitrary semialgebraic conditions on the point —
these don't affect openness at fixed point.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

open scoped Matrix.Norms.Elementwise

def Window (x : i → ℂ) (j : X.patch) : Set (GroupGL X) :=
  if x ∈ X.U j then {g | max ‖g.val‖ ‖g⁻¹.val‖ ≤ ceilingP X x}
  else {1}

def record (x : i → ℂ) (j : X.patch) : GroupGL X :=
  if x ∈ X.U j then X.P j x else 1

lemma compact_window (x j) : IsCompact (Window X x j) := by
  unfold Window
  split_ifs
  · let R := Matrix X.n X.n ℂ
    let p : Rˣ → R × R := fun g => (g.val,g⁻¹.val)
    have a : IsClosedEmbedding p :=
      ((Homeomorph.refl R).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
        Units.isClosedEmbedding_embedProduct
    have b := isCompact_closedBall (0 : R) (ceilingP X x)
    rw [show Metric.closedBall (0:R) _ = {g | ‖g‖ ≤ ceilingP X x} by
      ext; simp] at b
    simp only [max_le_iff]
    exact a.isCompact_preimage (b.prod b)
  · exact isCompact_singleton

variable {X} (k : X.patch) (S : Set (i → ℂ))

def session : Puzzle (i → ℂ) (Values X) where
  ok x v := ∀ j, v j ∈ Window X x j
  edge x y v w :=
    pinned k S x v ∧
    (∀ j l, x ∈ X.U j ∩ X.U l → seam X j l x = v l * (v j)⁻¹) ∧
    (∀ j, x ∈ X.U j → y ∈ X.U j → HorizontalPair X j x y (v j) (w j))

variable {k S} (h : X.Good) (s : ValidCalibration k S)

include h s

lemma valid_record : (session k S).valid (record X) := by
  refine ⟨fun x j => ?_,fun x y => ⟨?_,?_,?_⟩⟩
  · unfold Window record
    split_ifs with hx
    · exact h.growth _ _ hx
    · rfl
  · intro hx; rw [record, ite_eq_left (s.subset hx)]
  · rintro _ _ ⟨a,b⟩
    simp [record,a,b,seam]
  · intro j a b
    simpa [record,a,b] using p_harmonize h x y

lemma good_session : (session k S).Good := by
  refine ⟨fun x => isCompact_pi_infinite (compact_window X x),
    fun x y => ?_,fun x => ⟨_, (valid_record h s).1 x⟩⟩
  simp only [session,pinned,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ =>
    (flag_closed X (X.P k x)).preimage
      (show Continuous (fun p : Values X × Values X => p.1 k) by fun_prop))
    (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun j => isClosed_iInter fun l => isClosed_iInter fun _ => ?_
    exact isClosed_eq continuous_const (by fun_prop)
  · refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (harmonize_closed (j := j) x y).preimage
      (show Continuous (fun p : Values X × Values X => (p.1 j,p.2 j)) by fun_prop)

lemma flag_session {Q} (q : (session k S).valid Q) :
    ∀ j, ∀ x ∈ X.U j, flag X (Q x j) = flag X (X.P j x) :=
  s.force Q ⟨fun j => harmony h _ (fun x a y b => (q.2 x y).2.2 j a b),
    fun x _ _ a b => (q.2 x x).2.1 _ _ ⟨a,b⟩⟩ (fun x => (q.2 x x).1)

variable [ERep i] [Easy i] [ERep X.n] [Easy X.n] [ERep X.patch] [Easy X.patch]

omit h in
lemma can_pinned :
    Can (esa (fun p : (i → ℂ) × Values X => pinned k S p.1 p.2)) := by
  have hk : Eff k := Can.of_enumerate (by eff) _
  have one (x : i → ℂ) (pt : AG.QPt x) (a : ∀ d,
      DefinedOver qbar (SetLike.coe (flag X (X.P k x) d))) :
      Can (esa (fun p : (i → ℂ) × Values X =>
        p.1 = x → flag X (p.2 k) = flag X (X.P k x))) := by
    have : Can (esa (fun y => y = x)) := (coded_singleton pt).can
    have := can_flag X _ a
    esa_eff
  have fin : Finite S := s.finite
  obtain ⟨_,_⟩ := exists_easy S
  let ok (x : S) (y : i → ℂ) (v : Values X) := y = (x:i → ℂ) → flag X (v k) = flag X (X.P k x)
  have : Can (INPUT x : S, esa (fun p : (i → ℂ) × Values X => ok x p.1 p.2)) :=
    (can_input_finite (by eff)).mpr fun x =>
      one x (s.algebraic x x.2).1 (s.algebraic x x.2).2
  esa_via fun p => ∀ x, ok x p.1 p.2
  · esa_eff
  · funext p
    simp [ok, pinned, Subtype.forall]
    exact ⟨fun a b => a _ b rfl, by rintro a _ b rfl; exact a b⟩

lemma can_session :
    Can (ALL (T : (i → ℂ) → Values X → Prop) (_ : ∀ x, IsOpen {v | T x v}),
      esa (fun p : (i → ℂ) × Values X => T p.1 p.2) ⟶ₑ
      semi (∃ x, ∀ f, (session k S).valid f → T x (f x))) := by
  have : Can (INPUT j, esa (fun x => x ∈ X.U j)) :=
    (can_input_finite (by eff)).mpr (can_patch h)
  refine Puzzle.can_test _ (good_session h s) ?_ ?_ (by eff) (by eff)
  · have e (x j g) : g ∈ Window X x j ↔ if x ∈ X.U j then
        max ‖g.val‖ ‖g⁻¹.val‖ ≤ ceilingP X x else g = 1 := by unfold Window; split <;> rfl
    simp only [session,e,ceilingP]
    esa_eff
  · have := can_pinned s
    have : Can (INPUT j l, esa (fun p : (i → ℂ) × GroupGL X =>
        p.1 ∈ X.U j ∩ X.U l → seam X j l p.1 = p.2)) :=
      (can_input_finite (by eff)).mpr fun j => (can_input_finite (by eff)).mpr (can_seam h j)
    have : Can (INPUT j, esa (fun p : (i → ℂ) × (i → ℂ) × GroupGL X × GroupGL X =>
        HorizontalPair X j p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
      (can_input_finite (by eff)).mpr (can_harmonize h)
    simp only [session]
    esa_eff

def Test (X : AffineSystem i) (T : (i → ℂ) → GroupGL X → Prop) : Prop :=
  (∀ x, IsOpen {g | T x g}) ∧
  (∀ x j, x ∈ X.U j → ∀ g, flag X g = flag X (X.P j x) → (T x g ↔ T x (X.P j x)))

def openTask (X : AffineSystem i) [ERep X.n] [ERep X.patch] : ETask :=
  (INPUT j, ALL T, ALL _ : Test X T,
    esa (fun p : (i → ℂ) × GroupGL X => T p.1 p.2) ⟶ₑ
      semi (∃ x ∈ X.U j, T x (X.P j x)))

lemma calibration : Can (openTask X) := by
  unfold openTask
  refine (can_input_finite (by eff)).mpr fun j => ?_
  have : Eff j := Can.of_enumerate (by eff) _
  have := can_patch h j
  eff_intro T t d
  let W x (v : Values X) := x ∈ X.U j ∧ T x (v j)
  eff_semi_via (∃ x, ∀ f, (session k S).valid f → W x (f x))
  · eff_apply (can_session h s) W
    · intro x
      by_cases a : x ∈ X.U j
      · simp only [W,a,true_and]
        exact (t.1 x).preimage (continuous_apply j)
      · simp [W,a]
    · unfold W; esa_eff
  · refine exists_congr (fun x => ⟨fun e => ?_,fun ⟨a,b⟩ f v => ⟨a,?_⟩⟩)
    · obtain ⟨a,b⟩ := e _ (valid_record h s)
      exact ⟨a, by simpa only [record,ite_eq_left a] using b⟩
    · exact (t.2 x j a _ (flag_session h s v j _ a)).mpr b

end OAI.AlgebraicGeometry.ZilberPink.Listing
