module

public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.DifferentiatedBounds
public import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
public import OAI.Analysis.AsymptoticField.Vector
import OAI.Analysis.AsymptoticField.Piola

/-!
# Additional derivatives to be charged
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol FastMatrix
variable [Scale]

open Matrix
open scoped Matrix.Norms.Elementwise

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {X₀ : ℕ → Type} [Model X X₀]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {Y₀ : ℕ → Type} [Model Y Y₀]

/-- Loan also including first derivatives along specified vector fields.
No regularity of the fields themselves is assumed.
Used e.g. for delivery in RO (`Timed` and `Watch`). As for Loan, `jets` is available.
Index also on evidence that the sheet is OK for differentiation. -/
@[jet_pred f]
structure Duty {S : Sheet X} (_ok : S.OK) (ways : Set (X → X)) (f : X → Y) (A : ℝ) : Prop where
  loan : LineExtensionBound S f A
  rate : ∀ v ∈ ways, LineExtensionBound S (fun x => dirDerivWithin univ (v x) f x) A

namespace Duty

variable {S : Sheet X} {ok : S.OK} {ways : Set (X → X)}
  {f g : X → Y} {A B : ℝ}

lemma nonneg (hf : Duty ok ways f A) : 0 ≤ A := hf.loan.nonneg

@[jet_mono]
lemma mono (hf : Duty ok ways f A) (h : A ≤ B) : Duty ok ways f B :=
  ⟨hf.loan.mono h, fun v hv => (hf.rate v hv).mono h⟩

lemma congr (hf : Duty ok ways f A) (h : EqOn g f S.dom) : Duty ok ways g A :=
  ⟨hf.loan.congr h, fun v hv => (hf.rate v hv).congr
    (fun _ hx => dirDerivWithin_congr_open ok.open_dom hx h _)⟩

@[jet_rule]
lemma const (y : Y) : Duty ok ways (fun _ => y) ‖y‖ :=
  ⟨.const _ _, fun _ _ => ((LineExtensionBound.zero _).mono (norm_nonneg y)).congr
    (fun _ _ => dirDerivWithin_const ..)⟩

variable [ColFD X] [ModelVectorSpace X X₀]
  [ColFD Y] [ModelVectorSpace Y Y₀]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  {Z₀ : ℕ → Type} [Model Z Z₀] [ColFD Z] [ModelVectorSpace Z Z₀]

lemma cdAt (hf : Duty ok ways f A) {x} (hx : x ∈ S.dom) (v) :
    HasRegularDerivAlongAt x v f (dirDerivWithin univ v f x) :=
  ((hf.loan.reg ok).regAt (ok.open_dom.mem_nhds hx)).cdat _

omit [ColFD Z] [ModelVectorSpace Z Z₀] in
lemma unary (hf : Duty ok ways f A) (l : Y → Z)
    (hl : ∀ {f}, LineExtensionBound S f A → LineExtensionBound S (fun x => l (f x)) A)
    (hd : ∀ {x v u}, HasRegularDerivAlongAt x v f u →
      HasRegularDerivAlongAt x v (fun x => l (f x)) (l u)) :
    Duty ok ways (fun x => l (f x)) A :=
  ⟨hl hf.loan, fun v hv => (hl (hf.rate v hv)).congr (fun _ hx => (hd (hf.cdAt hx _)).eqn)⟩

lemma binary {U : Type} [NormedAddCommGroup U] [NormedSpace 𝓡 U]
    {U₀ : ℕ → Type} [Model U U₀] [ModelVectorSpace U U₀]
    {g : X → Z} (hf : Duty ok ways f A) (hg : Duty ok ways g B) (b : Y → Z → U)
    (hl : ∀ {f g}, LineExtensionBound S f A → LineExtensionBound S g B →
      LineExtensionBound S (fun x => b (f x) (g x)) (A * B))
    (hd : ∀ {x v u w}, HasRegularDerivAlongAt x v f u → HasRegularDerivAlongAt x v g w →
      HasRegularDerivAlongAt x v (fun x => b (f x) (g x)) (b u (g x) + b (f x) w)) :
    Duty ok ways (fun x => b (f x) (g x)) (A * B) :=
  ⟨hl hf.loan hg.loan, fun v hv => ((hl (hf.rate v hv) hg.loan).add_same
    (hl hf.loan (hg.rate v hv))).congr (fun _ hx => (hd (hf.cdAt hx _) (hg.cdAt hx _)).eqn)⟩

@[jet_rule]
lemma add (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x + g x) (max A B) :=
  ⟨hf.loan.add hg.loan, fun v hv => ((hf.rate v hv).add (hg.rate v hv)).congr
    (fun _ hx => ((hf.cdAt hx _).add (hg.cdAt hx _)).eqn)⟩

@[jet_rule]
lemma sub (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x - g x) (max A B) :=
  ⟨hf.loan.sub hg.loan, fun v hv => ((hf.rate v hv).sub (hg.rate v hv)).congr
    (fun _ hx => ((hf.cdAt hx _).sub (hg.cdAt hx _)).eqn)⟩

@[jet_rule]
lemma prod {g : X → Z} (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => (f x, g x)) (max A B) :=
  ⟨hf.loan.prod hg.loan, fun v hv => ((hf.rate v hv).prod (hg.rate v hv)).congr
    (fun _ hx => ((hf.cdAt hx _).prod (hg.cdAt hx _)).eqn)⟩

@[jet_rule]
lemma neg (hf : Duty ok ways f A) :
    Duty ok ways (fun x => -f x) A :=
  hf.unary Neg.neg LineExtensionBound.neg HasRegularDerivAlongAt.neg

@[jet_rule]
lemma fst {f : X → Y × Z} (hf : Duty ok ways f A) :
    Duty ok ways (fun x => (f x).1) A :=
  hf.unary Prod.fst LineExtensionBound.fst HasRegularDerivAlongAt.fst

@[jet_rule]
lemma snd {f : X → Y × Z} (hf : Duty ok ways f A) :
    Duty ok ways (fun x => (f x).2) A :=
  hf.unary Prod.snd LineExtensionBound.snd HasRegularDerivAlongAt.snd

@[jet_rule]
lemma trace {f : X → AsymptoticMatrix3} (hf : Duty ok ways f A) :
    Duty ok ways (fun x => (f x).trace) A :=
  hf.unary Matrix.trace LineExtensionBound.trace HasRegularDerivAlongAt.trace

@[jet_rule]
lemma transpose {f : X → AsymptoticMatrix3} (hf : Duty ok ways f A) :
    Duty ok ways (fun x => (f x)ᵀ) A :=
  hf.unary Matrix.transpose LineExtensionBound.transpose HasRegularDerivAlongAt.transpose

@[jet_rule]
lemma smul {f : X → 𝓡} (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x • g x) (A * B) :=
  hf.binary hg (· • ·) LineExtensionBound.smul HasRegularDerivAlongAt.smul

@[jet_rule]
lemma mul {f g : X → 𝓡} (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x * g x) (A * B) :=
  hf.binary hg (· * ·) LineExtensionBound.mul HasRegularDerivAlongAt.mul

@[jet_rule]
lemma matMul {f g : X → AsymptoticMatrix3} (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x * g x) (A * B) :=
  hf.binary hg (· * ·) LineExtensionBound.matMul HasRegularDerivAlongAt.matMul

@[jet_rule]
lemma dot {f g : X → AsymptoticVector3} (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x ⬝ᵥ g x) (A * B) :=
  hf.binary hg (· ⬝ᵥ ·) LineExtensionBound.dot HasRegularDerivAlongAt.dot

@[jet_rule]
lemma cross {f g : X → AsymptoticVector3} (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x ⨯₃ g x) (A * B) :=
  hf.binary hg (· ⨯₃ ·) LineExtensionBound.cross HasRegularDerivAlongAt.cross

@[jet_rule]
lemma vecMulVec {f g : X → AsymptoticVector3} (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => vecMulVec (f x) (g x)) (A * B) :=
  hf.binary hg Matrix.vecMulVec LineExtensionBound.vecMulVec HasRegularDerivAlongAt.vecMulVec

@[jet_rule]
lemma mulVec {f : X → AsymptoticMatrix3} {g : X → AsymptoticVector3}
    (hf : Duty ok ways f A) (hg : Duty ok ways g B) :
    Duty ok ways (fun x => f x *ᵥ g x) (A * B) :=
  hf.binary hg (· *ᵥ ·) LineExtensionBound.mulVec HasRegularDerivAlongAt.mulVec

lemma inv {f : X → 𝓡} (hf : Duty ok ways f A) (hn : ∀ x ∈ S.dom, f x ≠ 0)
    (hi : LineExtensionBound S (fun x => (f x)⁻¹) B) :
    Duty ok ways (fun x => (f x)⁻¹) (max B (A * B ^ 2)) :=
  ⟨hi.mono (le_max_left ..), fun v hv =>
    (((hf.rate v hv).mul (hi.pow 2)).neg.mono (le_max_right ..)).congr fun _ hx => by
      dsimp only
      rw [((hf.cdAt hx _).inv (hn _ hx)).eqn, inv_pow, div_eq_mul_inv]⟩

variable {ι : Type} [Fintype ι] {f : X → ι → Y}

lemma apply (hf : Duty ok ways f A) (i : ι) : Duty ok ways (fun x => f x i) A :=
  hf.unary (· i) (fun h => h.apply i) (fun h => h.apply i)

lemma pi (ha : 0 ≤ A) (hf : ∀ i, Duty ok ways (fun x => f x i) A) : Duty ok ways f A :=
  ⟨LineExtensionBound.pi ha (fun i => (hf i).loan),
    fun v hv => (LineExtensionBound.pi ha (fun i => (hf i).rate v hv)).congr
      fun _ hx => (HasRegularDerivAlongAt.pi (fun i => (hf i).cdAt hx _)).eqn⟩

variable {F : X → AsymptoticMatrix3}

lemma row (hf : Duty ok ways F A) (i) : Duty ok ways (fun x => F x i) A :=
  hf.unary (· i) (fun h => h.row i) (fun h => h.rowApply i)

lemma of_row (hf : ∀ i, Duty ok ways (fun x => F x i) A) : Duty ok ways F A :=
  pi (hf 0).nonneg hf

lemma adjugate (hf : Duty ok ways F A) : Duty ok ways (fun x => (F x).adjugate) (A ^ 2) := by
  rw [pow_two]
  exact of_row fun i =>
    ((hf.transpose.row _).cross (hf.transpose.row _)).congr fun _ _ => adjugate_eq_cross _ i

end Duty

end AsymptoticField.MovingDomain

end

end OAI.Analysis
