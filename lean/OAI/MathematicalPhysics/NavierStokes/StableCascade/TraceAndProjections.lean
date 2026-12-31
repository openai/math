module

public import OAI.Analysis.AsymptoticField.VectorRepresentation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Payload
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.Calculus.JetBounds.Basic


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Analysis.AsymptoticField
open scoped FastVector

/-! ## Trace: read a `DCad` history from a strongly cadenced tape -/

namespace SmTime

section

variable {m : ℕ} [Scale] {L : RepresentativeSequence ℝ}

abbrev ModelPath (m : ℕ) (L : RepresentativeSequence ℝ) := DCol (fun i => SmTime m (L i))

/-- Read off a `DCad` tape (i.e., the model data allowing hyper-time traces). -/
def trace : ModelPath m L →L[𝓡] DCad (fun i => Sol m (L i)) :=
  cLin _ _ fun _ => toCad

lemma desc_trace : LinDesc (trace (m := m) (L := L)) (fun _ => toCad) :=
  .contract (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => le_rfl)

variable {f g : ModelPath m L} {f₀ : ∀ i, SmTime m (L i)}

theorem trace_represents (hf : Represents f₀ f) :
    Represents (fun i => (f₀ i).toCad) (trace f) :=
  desc_trace.rep hf

theorem trace_at (hf : Represents f₀ f) {t₀ : RepresentativeSequence ℝ}
    {t : Hyper ℝ} (ht : Represents t₀ t) :
    Represents (fun i => f₀ i (t₀ i)) (trace f t) :=
  Rep.atCad (trace_represents hf) ht

theorem trace_ni : NearlyInternal (trace (m := m) (L := L)) :=
  desc_trace.ni

@[simp] theorem norm_trace (f : ModelPath m L) : ‖trace f‖ = ‖f‖ := by
  obtain ⟨_, hf⟩ := exists_represents f
  exact (trace_represents hf).norm_eq_norm_of_ev hf (holds_of_all fun _ => rfl)

theorem trace_ext (h : ∀ t, trace f t = trace g t) : f = g := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_trace, norm_eq_zero, map_sub, sub_eq_zero]
  exact MCad.ext h

theorem trace_represents_iff : Represents f₀ f ↔ ∀ t₀ : RepresentativeSequence ℝ,
    Represents (fun i => f₀ i (t₀ i)) (trace f (Hyper.mk t₀)) := by
  refine ⟨fun h _ => trace_at h rfl, fun h => ?_⟩
  have h' : Represents (fun i => (f₀ i).toCad) (trace f) := MCad.represents_iff.mpr h
  obtain ⟨_, hf⟩ := exists_represents f
  exact hf.congr_rapid (((h'.eq_iff (trace_represents hf)).mp rfl).mono
    (holds_of_all fun _ => le_rfl))

end

/-! ### Transfer bounds and agreements on time windows -/

lemma range_iff {a b : ℝ} {t : RepresentativeSequence ℝ} :
    Hyper.mk t ∈ Ico (Hyper.std a) (Hyper.std b) ↔ Ev i, t i ∈ Ico a b := by
  simp only [mem_Ico]
  transfer i
  rfl

variable [Scale]
variable {m L} {x y : ModelPath m L} {X : ∀ i, SmTime m (L i)}

/-- If traces agree on the window, we can match representatives there. -/
lemma patch (a b : ℝ) (hx : Represents X x)
    (h : EqOn (trace x) (trace y) (Ico (Hyper.std a) (Hyper.std b))) :
    ∃ Y, Represents Y y ∧ ∀ i, EqOn (X i) (Y i) (Ico a b) := by
  obtain ⟨Z, hz⟩ := exists_represents y
  refine ⟨fun i => Z i + clip a b (X i - Z i), trace_represents_iff.mpr ?_, ?_⟩
  · intro t
    by_cases ht : Ev i, t i ∈ Ico a b
    · rw [← h (range_iff.mpr ht)]
      apply (trace_represents_iff.mp hx t).congr
      filter_upwards [ht] with i hi
      simp [hi]
    · apply (trace_represents_iff.mp hz t).congr
      filter_upwards [holds_not.mpr ht] with i hi
      simp [hi]
  · intro i t ht; simp [ht]

lemma patch_zero (a b : ℝ)
    (h : ∀ t ∈ Ico (Hyper.std a) (Hyper.std b), trace y t = 0) :
    ∃ Y, Represents Y y ∧ ∀ i, ∀ t ∈ Ico a b, Y i t = 0 := by
  have d : EqOn (trace 0) (trace y) (Ico (Hyper.std a) (Hyper.std b)) := by
    intro t ht; rw [map_zero, h t ht, MCad.zero_apply]
  obtain ⟨Y, hy, z⟩ := patch a b Represents.zero d
  exact ⟨Y, hy, fun i _ ht => (z i ht).symm⟩

lemma trace_bound (a b : ℝ) {k} (hx : Represents X x)
    (h : ∀ t ∈ Ico (Hyper.std a) (Hyper.std b), ‖trace x t‖ < Real.exp k) :
    Ev i, ∀ t ∈ Ico a b, ‖X i t‖ < scalePower k i :=
  holds_all_dep.mpr fun t => holds_imp.mpr fun ht =>
    (trace_represents_iff.mp hx t).eventually_lt (h _ (range_iff.mpr ht))

end SmTime

/-! ## Point evaluation in model ambient velocity spaces -/

section
variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Raw evaluation operator has unit-cost first jet bounds.
Used also for time tapes whose spatial fields have no period. -/
def Eval3OK (e : ∀ i, R3 → E i →L[ℝ] R3) : Prop :=
  ∀ i f, JetBoundOn 1 1 1 (fun x => e i x f) univ ‖f‖

variable [Scale]

/-- Model evaluation (under `Eval3OK`). -/
@[no_expose]
def eval3 (e : ∀ i, R3 → E i →L[ℝ] R3) (x : AsymptoticVector3) : DCol E →L[𝓡] AsymptoticVector3 :=
  toVc.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    cLin _ _ (fun i => e i (reprSeq (toVc.symm x) i))

namespace Eval3OK

variable {e : ∀ i, R3 → E i →L[ℝ] R3} (h : Eval3OK e)
include h

private lemma desc (x₀ : RepresentativeSequence R3) :
    LinDesc (cLin (DCol E) (Col R3) (fun i => e i (x₀ i))) (fun i => e i (x₀ i)) :=
  cLin_desc_one _ _ _ fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
      ((h i f).everywhere _).norm_le.trans_eq (one_mul _).symm

lemma bound (f : DCol E) (x) : ‖eval3 e x f‖ ≤ ‖f‖ :=
  (toVc.norm_map _).trans_le ((h.desc _).bound f)

lemma rep {f : DCol E} {f₀ x₀ x} (hf : Represents f₀ f) (hx : VRep x₀ x) :
    VRep (fun i => e i (x₀ i) (f₀ i)) (eval3 e x f) := by
  have err := (hx.rep.eq_iff (represents_reprSeq _)).mp rfl
  apply Represents.vc
  refine ((h.desc _).rep hf).congr_rapid
    ((hf.poly.mag.mul_rapid err.mag).mono (holds_of_all fun i => ?_))
  exact ((h i _).norm_sub_le_unit le_rfl convex_univ (mem_univ _) (mem_univ _)).trans
    (le_abs_self _)

lemma ni : NearlyInternal (fun p : DCol E × AsymptoticVector3 => eval3 e p.2 p.1) :=
  ⟨fun i p => (e i (WithLp.toLp 2 p.2) p.1).ofLp, fun _ _ _ hp =>
    h.rep hp.1 (x₀ := fun _ => WithLp.toLp 2 _) hp.2⟩

end Eval3OK

end

namespace SolX

variable {m : ℕ}

theorem lip {L : ℝ} (f : Sol m L) (hm : 1 ≤ m) (x y : R3) :
    ‖f x - f y‖ ≤ ‖f‖ * ‖x - y‖ :=
  f.jetOn.norm_sub_le_unit hm convex_univ (mem_univ _) (mem_univ _)

variable [Scale] {L : RepresentativeSequence ℝ}

abbrev ModelField (m : ℕ) (L : RepresentativeSequence ℝ) := DCol (fun i => Sol m (L i))

/-- Evaluation. Use at levels m ≥ 1. -/
def evalLift (f : ModelField m L) (x : AsymptoticVector3) : AsymptoticVector3 :=
  eval3 (fun _ => eval) x f

omit [Scale] in
lemma eval3_ok (hm : 1 ≤ m) : Eval3OK (fun i => eval (p := .bc m) (L := L i)) :=
  fun _ f => f.jetOn.order hm

variable {f : ModelField m L} {f₀ : ∀ i, Sol m (L i)}
  {x : AsymptoticVector3} {x₀ : RepresentativeSequence R3}

lemma evalLift_represents (hm : 1 ≤ m) (hf : Represents f₀ f) (hx : VRep x₀ x) :
    VRep (fun i => f₀ i (x₀ i)) (evalLift f x) :=
  (eval3_ok hm).rep hf hx

lemma evalLift_ni (hm : 1 ≤ m) :
    NearlyInternal (fun p : ModelField m L × AsymptoticVector3 => evalLift p.1 p.2) :=
  (eval3_ok hm).ni

lemma evalLift_bound (hm : 1 ≤ m) (f : ModelField m L) (x) :
    ‖evalLift f x‖ ≤ ‖f‖ :=
  (eval3_ok hm).bound ..

lemma evalLift_lip (hm : 1 ≤ m) (f : ModelField m L) (x y : AsymptoticVector3) :
    ‖evalLift f x - evalLift f y‖ ≤ ‖f‖ * ‖x - y‖ := by
  obtain ⟨_, hf⟩ := exists_represents f
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  obtain ⟨_, hy⟩ := VRep.exists_rep y
  have hd := ((evalLift_represents hm hf hx).sub (evalLift_represents hm hf hy)).rep
  simpa only [norm_mul, norm_cmag, LinearIsometryEquiv.norm_map] using
    norm_mono_cmag (hd.cmag.le (hf.cmag.mul (hx.sub hy).rep.cmag)
      (holds_of_all fun _ => lip _ hm ..))

def evalMap (_hm : 1 ≤ m) (x : AsymptoticVector3) : ModelField m L →L[𝓡] AsymptoticVector3 :=
  eval3 (fun _ => eval) x

@[simp] lemma evalMap_apply (hm : 1 ≤ m) (x) (f : ModelField m L) :
    evalMap hm x f = evalLift f x := rfl

lemma evalLift_add (hm : 1 ≤ m) (f g : ModelField m L) (x) :
    evalLift (f + g) x = evalLift f x + evalLift g x :=
  map_add (evalMap hm x) ..

lemma evalLift_smul (hm : 1 ≤ m) (c : 𝓡) (f : ModelField m L) (x) :
    evalLift (c • f) x = c • evalLift f x :=
  map_smul (evalMap hm x) ..

end SolX

/-!
## Velocity projections

The chamber ambience uses different Gevrey-width budgets. Read velocities and
take arbitrarily many *fixed* spatial derivatives as needed when changing
coordinates for the sensors: here we construct the finite-order and evaluation
projections on DCol and invoice the drop in regularity.
-/

namespace AmbientField
open scoped FastCol
variable [Scale] [p : Params]

/-- Spatial Gevrey-2 tiers. -/
inductive Basin
  | fog
  | low
  | high
deriving DecidableEq

namespace Basin

@[reducible] def loss : Basin → ℝ
  | .fog => p.S 145
  | .low => p.S 211
  | .high => p.B 500

abbrev radius (b : Basin) := scalePower (-b.loss)
abbrev pot (b : Basin) (k : ℕ) := Real.exp (b.loss * k)

variable (b : Basin)

abbrev Raw (i : ℕ) := SolG (b.radius i) (P i)
abbrev Vel := DCol b.Raw
abbrev Wind := DCad b.Raw

abbrev rawThin (k : ℕ) (i : ℕ) : b.Raw i →L[ℝ] Sol k (P i) :=
  SolX.castMap (scalePower_pos ..) _

abbrev rawSound (k : ℕ) (i : ℕ) : Cad (b.Raw i) →L[ℝ] SmTime k (P i) :=
  SmTime.castMap (scalePower_pos ..) _

omit [Scale] in
lemma loss_pos : 0 < b.loss := by
  cases b
  · exact p.S_pos _
  · exact p.S_pos _
  · exact p.B_pos _

lemma growth_fee (k : ℕ) :
    (fun i => SolX.fee k (b.radius i)) ≼ scalePower (b.loss * k) := by
  intro ε hε
  filter_upwards [holds_le_scalePower hε k.factorial] with i hi
  rw [Real.norm_of_nonneg (SolX.fee_pos _ _).le, SolX.fee, radius, scalePower_neg, Pi.inv_apply,
    inv_inv, max_eq_right (one_le_scalePower b.loss_pos.le i),
      abs_scalePower, scalePower_mul_natCast, Pi.pow_apply]
  exact mul_le_mul_of_nonneg_right hi (pow_nonneg (scalePower_pos ..).le _)

lemma growth_thin (k : ℕ) : b.rawThin k ≼ scalePower (b.loss * k) := by
  refine (b.growth_fee k).mono (holds_of_all fun i => ?_)
  rw [Real.norm_of_nonneg (SolX.fee_pos _ _).le]
  exact ContinuousLinearMap.opNorm_le_bound _ (SolX.fee_pos _ _).le fun _ =>
    SolX.norm_toSol_gev _ (scalePower_pos ..) _

lemma growth_sound (k : ℕ) : b.rawSound k ≼ scalePower (b.loss * k) := by
  refine (b.growth_fee k).mono (holds_of_all fun i => ?_)
  rw [Real.norm_of_nonneg (SolX.fee_pos _ _).le]
  exact ContinuousLinearMap.opNorm_le_bound _ (SolX.fee_pos _ _).le
    (SmTime.norm_ofGev (scalePower_pos ..) _)

variable (k : ℕ)

/-- Recover a spatial snapshot at spatial order k. -/
def thin : b.Vel →L[𝓡] SolX.ModelField k P := cLin _ _ fun i => b.rawThin k i

lemma desc_thin : LinDesc (b.thin k) (fun i => b.rawThin k i) (b.pot k) :=
  cLin_desc_growth _ _ (b.growth_thin k)

lemma norm_thin : ‖b.thin k‖ ≤ b.pot k := (b.desc_thin k).norm

lemma ni_thin : NearlyInternal (b.thin k) := (b.desc_thin k).ni

lemma represents_thin {x₀} {x : b.Vel} (hx : Represents x₀ x) :
    Represents (fun i => b.rawThin k i (x₀ i)) (b.thin k x) :=
  (b.desc_thin k).rep hx

/-- Recover a tape at spatial order k. -/
def sound : b.Wind →L[𝓡] SmTime.ModelPath k P := cLin _ _ fun i => b.rawSound k i

lemma desc_sound : LinDesc (b.sound k) (fun i => b.rawSound k i) (b.pot k) :=
  cLin_desc_growth _ _ (b.growth_sound k)

lemma norm_sound : ‖b.sound k‖ ≤ b.pot k := (b.desc_sound k).norm

lemma ni_sound : NearlyInternal (b.sound k) := (b.desc_sound k).ni

lemma represents_sound {x₀} {x : b.Wind} (hx : Represents x₀ x) :
    Represents (fun i => b.rawSound k i (x₀ i)) (b.sound k x) :=
  (b.desc_sound k).rep hx

lemma trace_sound (w : b.Wind) (t : Hyper ℝ) :
    SmTime.trace (b.sound k w) t = b.thin k (w t) := by
  obtain ⟨_, hw⟩ := exists_represents w
  exact (SmTime.trace_at (b.represents_sound k hw) t.mk_seq).eq
    (b.represents_thin k (Rep.atCad hw t.mk_seq))

/-- The velocity as a function of space, not just a representative class. -/
def hear (v : b.Vel) (x : AsymptoticVector3) : AsymptoticVector3 :=
  SolX.evalLift (b.thin 1 v) x

lemma represents_hear {v₀} {v : b.Vel} (hv : Represents v₀ v) {x₀ x} (hx : VRep x₀ x) :
    VRep (fun i => v₀ i (x₀ i)) (b.hear v x) :=
  SolX.evalLift_represents (show 1 ≤ 1 from le_rfl) (b.represents_thin 1 hv) hx

lemma eval_thin (hk : 1 ≤ k) (v : b.Vel) (x) : SolX.evalLift (b.thin k v) x = b.hear v x := by
  obtain ⟨_, hv⟩ := exists_represents v
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  exact (SolX.evalLift_represents hk (b.represents_thin k hv) hx).eq (b.represents_hear hv hx)

private def mic (x : AsymptoticVector3) : b.Vel →L[𝓡] AsymptoticVector3 :=
  SolX.evalMap le_rfl x ∘L b.thin 1

@[simp] lemma hear_zero : b.hear 0 = 0 := funext fun x => map_zero (mic b x)

@[simp] lemma hear_add (v w : b.Vel) : b.hear (v + w) = b.hear v + b.hear w :=
  funext fun x => map_add (mic b x) v w

@[simp] lemma hear_smul (c : 𝓡) (v : b.Vel) : b.hear (c • v) = c • b.hear v :=
  funext fun x => map_smul (mic b x) c v

@[simp] lemma hear_neg (v : b.Vel) : b.hear (-v) = -b.hear v :=
  funext fun x => map_neg (mic b x) v

@[simp] lemma hear_sub (v w : b.Vel) : b.hear (v - w) = b.hear v - b.hear w :=
  funext fun x => map_sub (mic b x) v w

end Basin

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
