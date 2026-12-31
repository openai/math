module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder
public import OAI.Analysis.AsymptoticField.Symbol.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.EvalLift

/-!
# Up to sub-power losses

Operate on spectral gauges in a nonsingular regime (multiplication cost
sub-power). Here `Soft` indicates a bound in a gauge up to sub-power
factors.

* Operations, including integration and differences.
* Invert a small perturbation of 1.
* Composition: when the cost landscape allows all sub-power frequencies
  and has sub-power cap.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

open Filter _root_.MeasureTheory
open scoped Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Analysis.AsymptoticField

variable {D : Type}

section
variable [Scale]

/-- Gauge control with a sub-power loss. -/
def Soft (g : RepresentativeSequence (Gauge D))
    (f : RepresentativeSequence (D → E)) (A : RepresentativeSequence ℝ) : Prop :=
  ∃ B : RepresentativeSequence ℝ, B ≼ A ∧ Ev i, (g i).Bounds (f i) (B i)

/-- Gauge with multiplication cost sub-power. -/
class Cheap (g : RepresentativeSequence (Gauge D)) : Prop where
  loss : (fun i => (g i).loss) ≼ 1

instance (w : RepresentativeSequence Weight) (d : RepresentativeSequence ℝ) (q : ℕ) :
    Cheap (fun i => Vert (w i) (d i) q) :=
  ⟨(Growth.const ((2 : ℝ) ^ (q + 1))).congr (holds_of_all fun _ => vert_loss.symm)⟩

instance (g : RepresentativeSequence (Gauge D)) (r : RepresentativeSequence ℝ) [Cheap g] :
    Cheap (fun i => (g i).pair (r i)) := by
  have h := (Growth.const (2 : ℝ)).mul (Cheap.loss (g := g))
  rw [one_mul] at h
  exact ⟨h⟩

variable {g : RepresentativeSequence (Gauge D)}
  {f f' : RepresentativeSequence (D → E)} {A B C : RepresentativeSequence ℝ}

namespace Soft

theorem of_bounds (h : Ev i, (g i).Bounds (f i) (A i)) :
    Soft g f A := ⟨_, Growth.refl _, h⟩

theorem mono (hf : Soft g f A) (h : A ≼ B) : Soft g f B := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, ha.trans h, hb⟩

theorem congr (hf : Soft g f A) (h : Ev i, ∀ x, f i x = f' i x) : Soft g f' A := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, ha, by internal i; exact hb.congr h⟩

theorem norm_le (hf : Soft g f A) (x : RepresentativeSequence D) :
    (fun i => f i (x i)) ≼ A := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ha.mono (hb.mono fun i h => (h.norm_le (x i)).trans (le_abs_self _))

theorem bounds (hf : Soft g f A) (h : A ≺ B) (hB : Ev i, 0 ≤ B i) :
    Ev i, (g i).Bounds (f i) (B i) := by
  obtain ⟨_, ha, hb⟩ := hf
  have hc := (ha.trans_smaller h).lt
  internal i
  exact hb.mono ((le_abs_self _).trans (hc.le.trans_eq (abs_of_nonneg hB)))

theorem eps (hf : Soft g f A) {ε : ℝ} (he : 0 < ε) :
    Ev i, (g i).Bounds (f i) (scalePower ε i * |A i|) := by
  obtain ⟨_, ha, hb⟩ := hf
  have hc := ha ε he
  internal i
  exact hb.mono ((le_abs_self _).trans hc)

theorem of_eps (h : ∀ ε : ℝ, 0 < ε → Ev i, (g i).Bounds (f i) (scalePower ε i * |A i|)) :
    Soft g f A := by
  obtain ⟨R, hR, h⟩ := exists_slack (fun i r => (g i).Bounds (f i) (r * |A i|)) h
  exact ⟨_, hR.mul_abs_growth A, h⟩

/-- Uniformize a soft gauge bound over an internal parameter set. -/
theorem uniform {I : Type*} {s : RepresentativeSequence (Set I)}
    {g : RepresentativeSequence (I → Gauge D)}
    {f : RepresentativeSequence (I → D → E)} {a : RepresentativeSequence (I → ℝ)}
    (hf : ∀ x : RepresentativeSequence I, (Ev i, x i ∈ s i) →
      Soft (fun i => g i (x i)) (fun i => f i (x i)) (fun i => a i (x i))) :
    ∃ R : RepresentativeSequence ℝ, Slack R ∧ Ev i,
      ∀ x ∈ s i, (g i x).Bounds (f i x) (R i * |a i x|) := by
  refine exists_slack (fun i r => ∀ x ∈ s i, (g i x).Bounds (f i x) (r * |a i x|)) ?_
  intro ε he
  rw [holds_all]
  exact fun x => holds_imp.mpr fun hx => (hf x hx).eps he

/-! ## Gauge algebra -/

theorem zero (g : RepresentativeSequence (Gauge D))
    (A : RepresentativeSequence ℝ) : Soft g (fun _ _ => (0 : E)) A :=
  ⟨_, Growth.zero, holds_of_all fun i => (g i).zero⟩

theorem const (g : RepresentativeSequence (Gauge D)) {x : RepresentativeSequence E} (h : x ≼ A) :
    Soft g (fun i _ => x i) A :=
  ⟨_, h.mag, holds_of_all fun i => (g i).const (x i)⟩

theorem add (hf : Soft g f A) (hf' : Soft g f' A) :
    Soft g (fun i x => f i x + f' i x) A := by
  obtain ⟨_, ha, hb⟩ := hf
  obtain ⟨_, ha', hb'⟩ := hf'
  exact ⟨_, ha.add ha', by internal i; exact hb.add hb'⟩

theorem neg (hf : Soft g f A) : Soft g (fun i x => -f i x) A := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, ha, by internal i; exact hb.neg⟩

theorem sub (hf : Soft g f A) (hf' : Soft g f' A) :
    Soft g (fun i x => f i x - f' i x) A := by
  simp only [sub_eq_add_neg]; exact hf.add hf'.neg

theorem prod {k : RepresentativeSequence (D → F)} (hf : Soft g f A) (hk : Soft g k A) :
    Soft g (fun i x => (f i x, k i x)) A := by
  obtain ⟨_, ha, hb⟩ := hf
  obtain ⟨_, ha', hb'⟩ := hk
  exact ⟨_, ha.add ha', by internal i; exact hb.prod hb'⟩

theorem map (hf : Soft g f A) (L : E →L[ℝ] F) :
    Soft g (fun i x => L (f i x)) A := by
  obtain ⟨_, ha, hb⟩ := hf
  have h := (Growth.const ‖L‖).mul ha
  rw [one_mul] at h
  exact ⟨_, h, by internal i; exact hb.map L⟩

theorem csmul (hf : Soft g f A) {c : RepresentativeSequence ℝ} (hc : c ≼ B) :
    Soft g (fun i x => c i • f i x) (B * A) := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, hc.mag.mul ha, by internal i; exact hb.csmul (c i)⟩

theorem bilin [Cheap g] {k : RepresentativeSequence (D → F)} (hf : Soft g f A) (hk : Soft g k B)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Soft g (fun i x => L (f i x) (k i x)) (A * B) := by
  obtain ⟨_, ha, hb⟩ := hf
  obtain ⟨_, ha', hb'⟩ := hk
  have h := (((Cheap.loss (g := g)).mul (Growth.const ‖L‖)).mul ha).mul ha'
  rw [one_mul, one_mul] at h
  exact ⟨_, h, by internal i; exact hb.bilin hb' L⟩

theorem smul [Cheap g] {c : RepresentativeSequence (D → ℝ)} (hc : Soft g c B) (hf : Soft g f A) :
    Soft g (fun i x => c i x • f i x) (B * A) :=
  hc.bilin hf (ContinuousLinearMap.lsmul ℝ ℝ)

theorem clm_apply [Cheap g] {u : RepresentativeSequence (D → E →L[ℝ] F)}
    (hu : Soft g u B) (hf : Soft g f A) :
    Soft g (fun i x => u i x (f i x)) (B * A) :=
  hu.bilin hf (ContinuousLinearMap.id ℝ _)

theorem integral [CompleteSpace E] {I : Type} [MeasurableSpace I]
    {μ : RepresentativeSequence (Measure I)} {s : RepresentativeSequence (Set I)}
    {f : RepresentativeSequence (I → D → E)} {a : RepresentativeSequence (I → ℝ)}
    (hs : Ev i, ∀ᵐ x ∂μ i, x ∈ s i)
    (hf : ∀ x : RepresentativeSequence I, (Ev i, x i ∈ s i) →
      Soft g (fun i => f i (x i)) (fun i => a i (x i)))
    (hi : Ev i, ∀ y, Integrable (fun x => f i x y) (μ i))
    (ha : Ev i, Integrable (a i) (μ i))
    (hn : Ev i, ∀ᵐ x ∂μ i, 0 ≤ a i x) :
    Soft g (fun i y => ∫ x, f i x y ∂μ i) (fun i => ∫ x, a i x ∂μ i) := by
  obtain ⟨R, hR, h⟩ := uniform (g := fun i _ => g i) hf
  refine ⟨_, hR.mul_growth _, ?_⟩
  internal i
  have hba : ∀ᵐ x ∂μ i, (g i).Bounds (f i x) (R i * a i x) := by
    filter_upwards [hs, hn] with x hx hx'
    simpa only [abs_of_nonneg hx'] using h x hx
  rw [Pi.mul_apply, ← integral_const_mul]
  exact (g i).integral hba hi (ha.const_mul _)

/-! ## Differences -/

variable {r : RepresentativeSequence ℝ} {u : RepresentativeSequence (Bool × D → E)}

theorem face (hu : Soft (fun i => (g i).pair (r i)) u A) (b : Bool) :
    Soft g (fun i x => u i (b, x)) A := by
  obtain ⟨_, ha, hb⟩ := hu
  exact ⟨_, ha, by internal i; exact hb.face b⟩

theorem delta (hu : Soft (fun i => (g i).pair (r i)) u A) :
    Soft g (fun i x => r i • (u i (true, x) - u i (false, x))) A := by
  obtain ⟨_, ha, hb⟩ := hu
  exact ⟨_, ha, by internal i; exact hb.delta⟩

theorem pair_iff : Soft (fun i => (g i).pair (r i)) u A ↔
    (∀ b, Soft g (fun i x => u i (b, x)) A) ∧
    Soft g (fun i x => r i • (u i (true, x) - u i (false, x))) A := by
  refine ⟨fun hu => ⟨hu.face, hu.delta⟩, fun hu => of_eps fun ε he => ?_⟩
  have hf := (hu.1 false).eps he
  have ht := (hu.1 true).eps he
  have hd := hu.2.eps he
  internal i
  exact Gauge.pair_iff.mpr ⟨by rintro (_ | _); exact hf; exact ht, hd⟩

theorem pair (hf : Soft g f A) (r : RepresentativeSequence ℝ) :
    Soft (fun i => (g i).pair (r i)) (fun i x => f i x.2) A := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, ha, by internal i; exact hb.pair _⟩

variable {w : RepresentativeSequence Weight} {d : RepresentativeSequence ℝ}
  {q : ℕ} {f : RepresentativeSequence (R3 → E)}

theorem vert_le (hf : Soft (fun i => Vert (w i) (d i) q) f A)
    {q' : ℕ} (hle : q' ≤ q) : Soft (fun i => Vert (w i) (d i) q') f A := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, ha, by internal i; exact hb.vert_le hle⟩

theorem vert_slice (hf : Soft (fun i => Vert (w i) (d i) q) f A) (z : RepresentativeSequence ℝ) :
    Soft (fun i => Hor (w i)) (fun i => slice (f i) (z i)) A := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, ha, by internal i; exact hb.vert_slice _⟩

theorem vert_zero : Soft (fun i => Vert (w i) (d i) 0) f A ↔
    ∀ z : RepresentativeSequence ℝ, Soft (fun i => Hor (w i)) (fun i => slice (f i) (z i)) A := by
  refine ⟨fun hf => hf.vert_slice, fun hf => of_eps fun ε he => ?_⟩
  simp only [Spec.vert_zero, holds_all]
  exact fun z => (hf z).eps he

theorem vert_shift (hf : Soft (fun i => Vert (w i) (d i) q) f A) (y : RepresentativeSequence R3) :
    Soft (fun i => Vert (w i) (d i) q) (fun i x => f i (x + y i)) A := by
  obtain ⟨_, ha, hb⟩ := hf
  exact ⟨_, ha, by internal i; exact hb.vert_shift _⟩

theorem vert_rescale (hf : Soft (fun i => Vert (w i) (d i) q) f A)
    {d' : RepresentativeSequence ℝ} (hd : Ev i, 0 < d i) (hle : d' ≼ d) :
    Soft (fun i => Vert (w i) (d' i) q) f A := by
  obtain ⟨_, ha, hb⟩ := hf
  obtain ⟨R, hR, h⟩ := hle.slack
  refine ⟨_, ((hR.pow q).mul_growth _).trans ha, ?_⟩
  have hr : Ev i, 1 ≤ R i := holds_of_all hR.one_le
  internal i
  exact hb.vert_rescale hr hd (by rw [← abs_of_pos hd]; exact h)

variable {s : RepresentativeSequence ℝ}

theorem pair_vert_shift {u : RepresentativeSequence (Bool × R3 → E)}
    (h : Soft (fun i => (Vert (w i) (d i) q).pair (r i)) u A) (y : RepresentativeSequence R3) :
    Soft (fun i => (Vert (w i) (d i) q).pair (r i))
      (fun i x => u i (x.1, x.2 + y i)) A :=
  pair_iff.mpr ⟨fun b => (h.face b).vert_shift y, h.delta.vert_shift y⟩

theorem pp_vert_shift {u : RepresentativeSequence (Bool × Bool × R3 → E)}
    (h : Soft (fun i => ((Vert (w i) (d i) q).pair (r i)).pair (s i)) u A)
      (y : RepresentativeSequence R3) :
    Soft (fun i => ((Vert (w i) (d i) q).pair (r i)).pair (s i))
      (fun i x => u i (x.1, x.2.1, x.2.2 + y i)) A :=
  pair_iff.mpr ⟨fun b => (h.face b).pair_vert_shift y, h.delta.pair_vert_shift y⟩

end Soft
end

/-! ## Inversion -/

lemma Gauge.Bounds.invOne {s : Gauge D} {f : D → ℝ} {A : ℝ} (hf : s.Bounds f A)
    (h : s.loss * A ≤ 1 / 2) :
    s.Bounds (fun x => (1 + f x)⁻¹) 2 := by
  have hA : A < 1 :=
    ((le_mul_of_one_le_left hf.nonneg s.one_le_loss).trans h).trans_lt (by norm_num)
  have hp (n : ℕ) : s.Bounds (fun x => (-f x) ^ n) ((1 / 2) ^ n) := by
    induction n with
    | zero => simpa only [pow_zero, norm_one] using s.const (1 : ℝ)
    | succ n ih =>
      simp only [pow_succ']
      exact (hf.neg.mul ih).mono (mul_le_mul_of_nonneg_right h (by positivity))
  have hs : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := by
    have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [show (1 - (1 : ℝ) / 2)⁻¹ = 2 by norm_num] at hs
  refine s.limit (Eventually.of_forall fun t => s.sum (t := t) fun i _ => hp i) ?_ hs
  intro x
  have h' := hasSum_geometric_of_norm_lt_one
    ((norm_neg (f x)).trans_lt ((hf.norm_le x).trans_lt hA))
  rw [sub_neg_eq_add] at h'
  exact h'

namespace Soft

variable [Scale] {g : RepresentativeSequence (Gauge D)}
  {f : RepresentativeSequence (D → ℝ)} {A : RepresentativeSequence ℝ}

lemma one_add_ne (hf : Soft g f A) (h : A ≺ 1) :
    Ev i, ∀ x, 1 + f i x ≠ 0 := by
  rw [holds_all]
  intro x
  have hl := ((hf.norm_le x).trans_smaller h).lt
  internal i
  rw [Pi.one_apply, abs_one, Real.norm_eq_abs] at hl
  rw [add_comm]
  exact (neg_lt_iff_pos_add.mp (abs_lt.mp hl).1).ne'

lemma invOne [Cheap g] (hf : Soft g f A) (h : A ≺ 1) :
    Soft g (fun i x => (1 + f i x)⁻¹) 1 := by
  obtain ⟨K, hK, hf⟩ := hf
  have hk := ((Cheap.loss (g := g)).mul hK).mul (Growth.const (2 : ℝ))
  rw [one_mul, mul_one] at hk
  have hlt := (hk.trans_smaller h).lt
  refine ⟨_, Growth.const (2 : ℝ), ?_⟩
  internal i
  rw [Pi.one_apply, abs_one, Real.norm_eq_abs] at hlt
  exact hf.invOne ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((le_abs_self _).trans hlt.le))

end Soft

/-! ## Geometric coefficients

Need only a unit-scale GJet estimate *at tiny states*. Uniformization lets
us take a state ball whose reciprocal radius is still soft.
-/

variable [Scale]

section
variable {g : RepresentativeSequence (Gauge D)}
  {y : RepresentativeSequence (D → E)} {b : RepresentativeSequence ℝ}

theorem Soft.tiny (hy : Soft g y b) (hb : b ≺ 1) {L} (hL : Slack L) :
    Ev i, (g i).Bounds (y i) (L i)⁻¹ := by
  have h : (1 : RepresentativeSequence ℝ) ≼ L⁻¹ := by simpa using hL.growth_div 1
  exact hy.bounds (hb.trans_growth h) (holds_of_all fun i => inv_nonneg.mpr (hL.nonneg i))
end

/-- A weight with room for Gevrey coefficients of arbitrary soft cost.
Here and below "soft" means with a subpower loss. -/
structure SoftSep (w : RepresentativeSequence Weight) : Prop where
  cap : (fun i => (w i).cap) ≼ 1
  allows (R : RepresentativeSequence ℝ) : R ≼ 1 → Ev i, Allows (w i) (R i)

/-- A coefficient is periodic and has soft jets at tiny states. -/
structure SoftEvalData (σ : ℝ) (d : RepresentativeSequence ℝ)
    (f : RepresentativeSequence (R3 → E → F)) (A : RepresentativeSequence ℝ) : Prop where
  per (y : RepresentativeSequence E) : y ≺ 1 → Ev i, HPer 16 (fun x => f i x (y i))
  jet (x : RepresentativeSequence R3) (y : RepresentativeSequence E) : y ≺ 1 →
    GJetAt .all σ 1
      (fun i (h : R3 × E) => f i (x i + vertScale (d i) h.1) (y i + h.2)) 0 A

namespace SoftEvalData

variable {σ : ℝ} {d A : RepresentativeSequence ℝ} {f : RepresentativeSequence (R3 → E → F)}

private theorem realize (hf : SoftEvalData σ d f A) {R : RepresentativeSequence ℝ} (hR : R ≼ 1) :
    ∃ K : RepresentativeSequence ℝ, Slack K ∧ Ev i, 2 ≤ K i ∧ R i ≤ K i ∧
      EvalData σ (K i) (d i) (f i) (K i * |A i|) := by
  refine exists_slack (fun i k => 2 ≤ k ∧ R i ≤ k ∧ EvalData σ k (d i) (f i) (k * |A i|)) ?_
  intro ε he
  have small (y : RepresentativeSequence E) (hy : Ev i, ‖y i‖ < (scalePower ε i)⁻¹) : y ≺ 1 := by
    have h : y ≼ scalePower (-ε) := by
      rw [scalePower_neg]
      exact Growth.of_le (hy.mono fun _ hi => hi.le.trans (le_abs_self _))
    rw [← scalePower_zero]
    exact h.trans_smaller (smaller_scalePower (neg_lt_zero.mpr he))
  have hp : Ev i, ∀ y : E, ‖y‖ < (scalePower ε i)⁻¹ → HPer 16 (fun x => f i x y) := by
    nonstandard
    exact fun y hy => hf.per y (small y hy)
  have hj : Ev i, ∀ j x y, ‖y‖ < (scalePower ε i)⁻¹ →
      JetBoundAt j σ (scalePower ε i)⁻¹
        (fun h : R3 × E => f i (x + vertScale (d i) h.1) (y + h.2)) 0
        (scalePower ε i * |A i|) := by
    nonstandard
    intro k x y hy
    simpa using (hf.jet x y (small y hy)).jetAt (k := k) trivial he
  have h2 := holds_le_scalePower he 2
  have hr := hR ε he
  internal i
  refine ⟨h2, ?_, hp, hj⟩
  simp only [Real.norm_eq_abs, Pi.one_apply, abs_one, mul_one] at hr
  exact (le_abs_self _).trans hr

variable [CompleteSpace F] {w : RepresentativeSequence Weight}

theorem pp (hf : SoftEvalData σ d f A)
    (hw : SoftSep w) (hd : Ev i, 0 < d i) (q : ℕ) (r s : RepresentativeSequence ℝ)
    {y : RepresentativeSequence (Bool × Bool × R3 → E)} {b : RepresentativeSequence ℝ} (hb : b ≺ 1)
    (hy : Soft (fun i => ((Vert (w i) (d i) q).pair (r i)).pair (s i)) y b) :
    Soft (fun i => ((Vert (w i) (d i) q).pair (r i)).pair (s i))
      (fun i x => f i x.2.2 (y i x)) A := by
  obtain ⟨C, -, hc⟩ := EvalAux.criterion σ q
  obtain ⟨K, hK, h⟩ := hf.realize hw.cap
  have hL := hK.pow C
  have ha := hw.allows _ hL.growth
  have small := hy.tiny hb hL
  refine ⟨_, (hL.mul_growth _).trans (hK.mul_abs_growth A), ?_⟩
  internal i
  exact hc.pp ⟨h.1, h.2.1, ha⟩ hd h.2.2 small

end SoftEvalData
end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes
