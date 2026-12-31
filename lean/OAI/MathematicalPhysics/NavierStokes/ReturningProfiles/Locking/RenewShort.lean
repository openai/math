module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Chronicle.Rise
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Jets

/-!
# Taking normalized secants from fork bills

Prongs at lengths `σ` and `L`. The normalized changes `rise` and the
difference between these changes cost, respectively, 1 and `L` (times
the multiplier `M` on the bill).
-/

open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

/-- Bundle three vertices in the order base, tip fst (short), tip snd (long). -/
def Fork.triple {E : Type*} (x y z : E) : Fork → E
  | .base => x
  | .tip .fst => y
  | .tip .snd => z

lemma Fork.triple_eta {E : Type*} (f : Fork → E) :
    Fork.triple (f .base) (f (.tip .fst)) (f (.tip .snd)) = f := by
  funext b; rcases b with _|(_|_) <;> rfl

namespace Sec

open Chronicle

/-- Price caps for an extrapolated comparison. -/
structure Short (P : Sec) (σ L : ℝ) : Prop where
  pos : 0 < σ
  pair : σ ≤ L
  unit : L ≤ 1
  t : P.t = σ / L
  fst : P.cost .fst ≤ σ
  snd : P.cost .snd ≤ L
  d : P.d ≤ σ * L

variable {P : Sec} {σ L M : ℝ}

lemma Short.long_pos (s : P.Short σ L) : 0 < L := s.pos.trans_le s.pair

lemma Short.rise_sub_rise {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : P.Short σ L) (f : Fork → E) :
    rise σ (f .base) (f (.tip .fst)) - rise L (f .base) (f (.tip .snd)) =
    σ⁻¹ • bend P.t f := by
  rw [bend, smul_sub, smul_smul, s.t, div_eq_mul_inv, inv_mul_cancel_left₀ s.pos.ne']
  rfl

private lemma normalize {a b : ℝ} (ha : 0 < a) (hb : b ≤ a) (hm : 0 ≤ M) :
    ‖a⁻¹‖ * (b * M) ≤ M := by
  rw [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ha]
  exact mul_le_mul_of_nonneg_right hb hm

private lemma Short.normalize_d (s : P.Short σ L) (hm : 0 ≤ M) :
    ‖σ⁻¹‖ * (P.d * M) ≤ L * M := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le), inv_mul_le_iff₀ s.pos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right s.d hm

lemma Bill.rise_fst {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fork → E} (h : P.Bill M f) (s : P.Short σ L) (hm : 0 ≤ M) :
    ‖rise σ (f .base) (f (.tip .fst))‖ ≤ M :=
  (norm_smul_le ..).trans <|
    (mul_le_mul_of_nonneg_left (h.diff _) (norm_nonneg _)).trans (normalize s.pos s.fst hm)

section

open scoped Analysis.NormEstimates.FastNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Fork → E → F} {S : Set E} {kb kd k : ℕ} {M₀ : ℝ}

lemma Holders.rise_fst (h : P.Holders kb kd M₀ M f S) (s : P.Short σ L) (hm : 0 ≤ M) :
    HolderJetOn kd 0.5 1 (rise σ (f .base) (f (.tip .fst))) S M :=
  ((h.diff _).const_smul _).weaken (normalize s.pos s.fst hm)

variable (h : P.Jets kb kd k M₀ M f S) (s : P.Short σ L) (hm : 0 ≤ M)
include h s hm

lemma Jets.rise_fst : JetBoundOn kd 1 1 (rise σ (f .base) (f (.tip .fst))) S M :=
  ((h.diff _).const_smul _).weaken (normalize s.pos s.fst hm)

lemma Jets.rise_snd : JetBoundOn kd 1 1 (rise L (f .base) (f (.tip .snd))) S M :=
  ((h.diff _).const_smul _).weaken (normalize s.long_pos s.snd hm)

end

/-! ## Longer prong selected to enforce a floor -/

variable {ε : ℝ}

/-- Probing at a length floor `ε`.

Used when `L = max σ ε`; if the true secant length `σ` is already
large enough we probe the *same* endpoint again.
-/
structure Probe (P : Sec) (σ L ε : ℝ) {E : Type*} (f : Fork → E) : Prop
    extends P.Short σ L where
  floor : ε ≤ L
  nonneg : 0 ≤ ε
  either : L = ε ∨ (L = σ ∧ f (.tip .snd) = f (.tip .fst))

lemma Probe.map {E F : Type*} {f : Fork → E}
    (h : P.Probe σ L ε f) (g : E → F) : P.Probe σ L ε (fun b => g (f b)) :=
  { h with either := h.either.imp_right fun a => ⟨a.1, congrArg _ a.2⟩ }

lemma Bill.rise_probe {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fork → E} (h : P.Bill M f) (s : P.Probe σ L ε f) (hm : 0 ≤ M) :
    ‖rise σ (f .base) (f (.tip .fst)) - rise L (f .base) (f (.tip .snd))‖ ≤ ε * M := by
  rcases s.either with rfl | ⟨rfl, e⟩
  · rw [s.rise_sub_rise]
    exact (norm_smul_le ..).trans <|
      (mul_le_mul_of_nonneg_left h.defect (norm_nonneg _)).trans (s.normalize_d hm)
  · rw [e, sub_self, norm_zero]
    exact mul_nonneg s.nonneg hm

open scoped Analysis.NormEstimates.FastNormed in
lemma Jets.rise_probe {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Fork → E → F} {S : Set E} {kb kd k : ℕ} {M₀ : ℝ}
    (h : P.Jets kb kd k M₀ M f S) (s : P.Probe σ L ε f) (hm : 0 ≤ M) :
    JetBoundOn k 1 1 (rise σ (f .base) (f (.tip .fst)) - rise L (f .base) (f (.tip .snd))) S (ε * M) := by
  rcases s.either with rfl | ⟨rfl, e⟩
  · rw [s.rise_sub_rise]
    exact (h.defect.const_smul _).weaken (s.normalize_d hm)
  · rw [e, sub_self]
    exact fun _ _ => JetBoundAt.zero.weaken (mul_nonneg s.nonneg hm)

end Sec
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
