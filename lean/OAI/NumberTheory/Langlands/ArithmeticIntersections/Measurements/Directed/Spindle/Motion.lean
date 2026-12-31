module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool.SpoolLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cloud
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands Probability.Langlands
open scoped Ac
open Filter ProbabilityTheory Spool
variable {I : Type} {c : Clock I} {α : Type}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {k : Kit C} {F : Frame c D}

variable {X : PureWire c}
abbrev copies (c : Clock I) := fun i => c.n i ^ 2

section
variable [Fintype α] [DecidableEq α]
variable (e : Layout (copies c) α X) (T : Matrix α α ℚ) (u : T*T = 1)


include u in
private lemma twice : (power e T).seq (power e T) = X.idMat := by
  classical
  funext i
  ext a b
  let := Fintype.ofFinite (X.idx i)
  change (power e T i * power e T i) a b = _
  trans ∏ j, (T*T) (e i a j) (e i b j)
  · simp only [Matrix.mul_apply, power, Matrix.of_apply, ← Finset.prod_mul_distrib,
        Fintype.prod_sum]
    rw [← Equiv.sum_comp (e i)]
  · rw [u]
    simp only [Matrix.one_apply, PureWire.idMat, Finset.prod_boole]
    simp [← funext_iff, moveMatrix]


include u in
lemma twice_map (h : F.Law) : F.map X X (power e T) ≫ₐ F.map X X (power e T) = aid _ := by
  rw [← h.map_seq (.refl _) (.refl _), twice e T u, h.map_id]

def powerIso (h : F.Law) (u : T*T = 1) : IsoA (F X) (F X) :=
  ⟨_, _, twice_map e T u h, twice_map e T u h⟩


variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]

def displacement (h : F.Law) (s : F.Flag X) (u : T*T = 1) :=
  dist s (carry (powerIso e T h u) s) ^ 2

lemma Cloud.motion [QLinear C] [SingAPI D] {h : F.Valid}
    (d : Cloud k h) (l : d.Valid)
    {A : Rack I C (Vapor h)} {ha : A.Valid c.timer k} (p : Panel (node A ha) X)
    (s : F.Flag X) (disp : d.ink.display h.toLaw l.engine A ha p = s)
    (hs : Spool F (copies c) α X e s) :
    d.deck.call A A (p.gate p (power e T)) =
      callPayoff (gaussianReal 0 (displacement e T h.toLaw s u).toNNReal) := by
  rw [Cloud.deck, d.ink.call_iso h.toLaw l.engine d.obs p p rfl _
      (powerIso e T h.toLaw u) rfl, disp,
      hs.law h (divisible_sq c) T _ rfl]
  rfl

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
