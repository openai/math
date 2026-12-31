module

public import OAI.Analysis.AsymptoticField.Point
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import OAI.Analysis.AsymptoticField.Growth


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

instance : Model (X × Y) (fun i => X₀ i × Y₀ i) where
  rel x z := Represents (fun i => (x i).1) z.1 ∧ Represents (fun i => (x i).2) z.2
  sound' hx hy := Prod.ext (hx.1.eq hy.1) (hx.2.eq hy.2)
  exists' z := ⟨fun i => (reprSeq z.1 i, reprSeq z.2 i),
    represents_reprSeq z.1, represents_reprSeq z.2⟩

instance {ι : Type} {A : ι → Type} {B : ι → ℕ → Type} [∀ j, Model (A j) (B j)] :
    Model (∀ j, A j) (fun i => ∀ j, B j i) where
  rel x z := ∀ j, Represents (fun i => x i j) (z j)
  sound' hx hy := funext fun j => (hx j).eq (hy j)
  exists' z := ⟨fun i j => reprSeq (z j) i, fun j => represents_reprSeq (z j)⟩

instance {P : X → Prop} : Model (Subtype P) X₀ where
  rel x z := Represents x z.val
  sound' hx hy := Subtype.ext (hx.eq hy)
  exists' z := exists_represents z.val

theorem Represents.prod {x : ∀ i, X₀ i} {a : X} {y : ∀ i, Y₀ i} {b : Y}
    (hx : Represents x a) (hy : Represents y b) : Represents (fun i => (x i, y i)) (a, b) :=
  ⟨hx, hy⟩

theorem Represents.fst {x : ∀ i, X₀ i × Y₀ i} {a : X × Y} (hx : Represents x a) :
    Represents (fun i => (x i).1) a.1 := hx.1

theorem Represents.snd {x : ∀ i, X₀ i × Y₀ i} {a : X × Y} (hx : Represents x a) :
    Represents (fun i => (x i).2) a.2 := hx.2

/-! ### Nearly-internal functions -/

/-- `g` represents `f` on `S`. -/
def RepOn (g : ∀ i, X₀ i → Y₀ i) (f : X → Y) (S : Set X) : Prop :=
  ∀ ⦃x z⦄, z ∈ S → Represents x z → Represents (fun i => g i (x i)) (f z)

/-- Nearly-internal: admitting a representative. -/
def NearlyInternalOn (f : X → Y) (S : Set X) : Prop :=
  ∃ g, RepOn g f S

abbrev NearlyInternal (f : X → Y) := NearlyInternalOn f Set.univ

variable [Scale]

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Nearly-internal regularity through the given order, using total tangent maps. -/
def RegularUpToOn : (n : ℕ) → {X : Type} → {X₀ : ℕ → Type} → [Model X X₀] →
    [NormedAddCommGroup X] → [NormedSpace 𝓡 X] → (X → Y) → Set X → Prop
  | 0, _, _, _, _, _, f, S => NearlyInternalOn f S
  | n + 1, X, _, _, _, _, f, S => NearlyInternalOn f S ∧
      ∃ g : X → X →L[𝓡] Y,
        (∀ x ∈ S, HasFDerivWithinAt f (g x) S x) ∧
        RegularUpToOn n (fun p : X × X => g p.1 p.2) (S ×ˢ Set.univ)

/-- Nearly-internal regularity of all orders. -/
def RegularOn (f : X → Y) (S : Set X) : Prop :=
  ∀ n, RegularUpToOn n f S

abbrev Regular (f : X → Y) := RegularOn f Set.univ

/-- Directional derivative. Uses fderivWithin. -/
def dirDerivWithin (S : Set X) (v : X) (f : X → Y) (x : X) : Y :=
  fderivWithin 𝓡 f S x v

/-- String of directional derivatives, outermost first. -/
def cds (S : Set X) : List X → (X → Y) → X → Y
  | [], f => f
  | v :: vs, f => dirDerivWithin S v (cds S vs f)

/-- Interval integral via nearly-internal primitives. -/
def CI (a b : 𝓡) (f : 𝓡 → Y) (r : Y) : Prop :=
  ∃ F : 𝓡 → Y, NearlyInternalOn F (Set.uIcc a b) ∧
    (∀ x ∈ Set.uIcc a b, HasFDerivWithinAt F
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id 𝓡 𝓡) (f x)) (Set.uIcc a b) x) ∧
    F b - F a = r

/-- Interval integral (when exists and unique). -/
def intervalIntegral (a b : 𝓡) (f : 𝓡 → Y) : Y := Classical.epsilon (CI a b f)

/-- Regular germ. -/
def RegularAt (f : X → Y) (x : X) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ RegularOn f U

/-- Regular at `x`, with directional derivatives of all orders bounded there
on directions `P`. Includes a bound on the value (`vs = []`). -/
structure JetBound (P : Set X) (f : X → Y) (x : X) (A : ℝ) : Prop where
  reg : RegularAt f x
  bound : ∀ vs : List X, (∀ v ∈ vs, v ∈ P) → ‖cds univ vs f x‖ ≤ A

/-- At one point: thin jets, also after finitely many thick directions. -/
structure MixedJet (thin thick : Set X) (k : ℕ) (f : X → Y) (x : X) (A : ℝ) : Prop where
  jets : ∀ vs : List X, vs.length ≤ k → (∀ v ∈ vs, v ∈ thick) →
    JetBound thin (cds univ vs f) x A

/-- Regular on `S` and jet-bounded there in directions `P`, uniformly,
with no specific cost demanded. -/
structure JReg (S P : Set X) (f : X → Y) : Prop where
  reg : RegularOn f S
  jetNorm : ∃ A, ∀ x ∈ S, JetBound P f x A

/-! ### Normed models -/

/-- Points modeled isometrically by moderate sequences modulo rapid decay. -/
class ModelNorm (Z : Type) (Z₀ : ℕ → Type) [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    [∀ i, SeminormedAddCommGroup (Z₀ i)] [∀ i, NormedSpace ℝ (Z₀ i)] : Prop where
  equiv : ∃ e : Z ≃ₗᵢ[𝓡] DCol Z₀, ∀ x z, Represents x z ↔ Represents x (e z)

/-- Model vector space: `ModelNorm` for *some* seminormed structure on `Z₀`. -/
class ModelVectorSpace (Z : Type) (Z₀ : ℕ → Type) [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] : Prop where
  exists_norm :
    ∃ (_ : ∀ i, SeminormedAddCommGroup (Z₀ i)) (_ : ∀ i, NormedSpace ℝ (Z₀ i)), ModelNorm Z Z₀

instance (priority := low)
    [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀] :
    ModelVectorSpace X X₀ :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩⟩

instance {E : ℕ → Type} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    ModelNorm (DCol E) E :=
  ⟨⟨LinearIsometryEquiv.refl 𝓡 _, fun _ _ => Iff.rfl⟩⟩

instance {E : ℕ → Type} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    ModelVectorSpace (DCol E) E := inferInstance

/-! ### Calculus of representatives -/

section

variable [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
variable [ModelNorm X X₀]
variable {x y : ∀ i, X₀ i} {a b : X}

@[no_expose]
private def eCol : X ≃ₗᵢ[𝓡] DCol X₀ := ModelNorm.equiv.choose

private theorem represents_iff : Represents x a ↔ Represents x (eCol a) :=
  ModelNorm.equiv.choose_spec ..

theorem Represents.poly (hx : Represents x a) : PolyGrowth x :=
  (represents_iff.mp hx).dc_poly

theorem Represents.congr_rapid (hx : Represents x a) (h : Rapid (y - x)) : Represents y a :=
  represents_iff.mpr ((represents_iff.mp hx).dc_iff.mpr h)

theorem Represents.congr (hx : Represents x a) (h : Ev i, x i = y i) : Represents y a :=
  represents_iff.mpr ((represents_iff.mp hx).dc_congr h)

theorem Represents.eq_iff (hx : Represents x a) (hy : Represents y b) : a = b ↔ Rapid (x - y) :=
  eCol.injective.eq_iff.symm.trans ((represents_iff.mp hx).dc_eq_iff (represents_iff.mp hy))

theorem poly_iff_represents : PolyGrowth x ↔ ∃ a : X, Represents x a := by
  refine ⟨fun h => ⟨eCol.symm (DCol.lift x), represents_iff.mpr ?_⟩, fun ⟨_, hx⟩ => hx.poly⟩
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact DCol.represents_lift h

theorem Represents.norm_le_exp_iff (hx : Represents x a)
    {r : ℝ} : ‖a‖ ≤ Real.exp r ↔ x ≼ scalePower r := by
  rw [← (represents_iff.mp hx).dc_norm, LinearIsometryEquiv.norm_map]

theorem Represents.norm_lt_exp_iff (hx : Represents x a)
    {r : ℝ} : ‖a‖ < Real.exp r ↔ x ≺ scalePower r := by
  rw [← (represents_iff.mp hx).dc_norm_lt, LinearIsometryEquiv.norm_map]

theorem Represents.eventually_lt (hx : Represents x a) {r : ℝ} (ha : ‖a‖ < Real.exp r) :
    Ev i, ‖x i‖ < scalePower r i := by
  simpa only [abs_scalePower] using (hx.norm_lt_exp_iff.mp ha).lt

theorem Represents.zero_iff (hx : Represents x a) : a = 0 ↔ Rapid x := by
  rw [← (represents_iff.mp hx).dc_zero_iff, map_eq_zero_iff _ eCol.injective]

theorem Represents.zero : Represents (fun _ => 0) (0 : X) := by
  rw [represents_iff, map_zero]
  exact dc_zero

theorem Represents.eq_of_eq (hx : Represents x a)
    (hy : Represents y b) (h : Ev i, x i = y i) : a = b :=
  (hx.congr h).eq hy

theorem Represents.rapid_sub (hx : Represents x a) (hy : Represents y a) : Rapid (x - y) :=
  (hx.eq_iff hy).mp rfl

theorem represents_zero_iff : Represents x (0 : X) ↔ Rapid x :=
  ⟨fun h => h.zero_iff.mp rfl, fun h => Represents.zero.congr_rapid (by
    change Rapid (x - 0)
    rwa [sub_zero])⟩

theorem Represents.ev_ne_zero (hx : Represents x a) (ha : a ≠ 0) : Ev i, x i ≠ 0 :=
  ultra.eventually_not.mpr fun h => ha (hx.eq_of_eq Represents.zero h)

theorem Represents.neg (hx : Represents x a) : Represents (fun i => -x i) (-a) := by
  rw [represents_iff, map_neg]
  exact (represents_iff.mp hx).dc_neg

theorem Represents.add (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i + y i) (a + b) := by
  rw [represents_iff, map_add]
  exact (represents_iff.mp hx).dc_add (represents_iff.mp hy)

theorem Represents.sub (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i - y i) (a - b) := by
  rw [represents_iff, map_sub]
  exact (represents_iff.mp hx).dc_sub (represents_iff.mp hy)

theorem Represents.smul {t : RepresentativeSequence ℝ}
    {s : 𝓡} (ht : Represents t s) (hx : Represents x a) :
    Represents (fun i => t i • x i) (s • a) := by
  rw [represents_iff, map_smul]
  exact ht.dc_smul (represents_iff.mp hx)

variable [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
variable [ModelNorm Y Y₀]

theorem Represents.norm_le_norm_of_ev {y : ∀ i, Y₀ i} {b : Y}
    (hx : Represents x a) (hy : Represents y b) (h : Ev i, ‖x i‖ ≤ ‖y i‖) :
    ‖a‖ ≤ ‖b‖ :=
  dc_le_by_exp (norm_nonneg _) fun _ he =>
    hx.norm_le_exp_iff.mpr ((hy.norm_le_exp_iff.mp he).mono h)

theorem Represents.norm_le_of_ev {y : RepresentativeSequence ℝ} {b : 𝓡}
    (hx : Represents x a) (hy : Represents y b) (h : Ev i, ‖x i‖ ≤ y i) : ‖a‖ ≤ ‖b‖ :=
  hx.norm_le_norm_of_ev hy (h.mono fun _ hi => hi.trans (le_abs_self _))

theorem Represents.norm_eq_norm_of_ev {y : ∀ i, Y₀ i} {b : Y}
    (hx : Represents x a) (hy : Represents y b) (h : Ev i, ‖x i‖ = ‖y i‖) :
    ‖a‖ = ‖b‖ :=
  le_antisymm (hx.norm_le_norm_of_ev hy (h.mono fun _ => Eq.le))
    (hy.norm_le_norm_of_ev hx (h.mono fun _ => Eq.ge))

end

/-! ### Constructing product models -/

/-- Criterion for a normed model: it suffices that addition, subtraction and
scalar multiplication act on representatives, that the norm has the expected
formula, and that moderate sequences have images. -/
theorem ModelNorm.of_calculus
    [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    (hadd : ∀ {x y : ∀ i, X₀ i} {a b : X}, Represents x a →
      Represents y b → Represents (x + y) (a + b))
    (hsub : ∀ {x y : ∀ i, X₀ i} {a b : X}, Represents x a →
      Represents y b → Represents (x - y) (a - b))
    (hsmul : ∀ {s : RepresentativeSequence ℝ} {x : ∀ i, X₀ i} {t : 𝓡} {a : X},
      Represents s t → Represents x a → Represents (fun i => s i • x i) (t • a))
    (hnorm : ∀ {x : ∀ i, X₀ i} {a : X}, Represents x a → ∀ {r}, ‖a‖ ≤ Real.exp r ↔ x ≼ scalePower r)
    (hsurj : ∀ {x : ∀ i, X₀ i}, PolyGrowth x → ∃ a : X, Represents x a) :
    ModelNorm X X₀ := by
  choose x hx using fun a : X => exists_represents a
  let f (a) := DCol.lift (x a)
  have h (a) : Represents (x a) (f a) :=
    DCol.represents_lift ⟨‖a‖, (hnorm (hx a)).mp (by linarith [Real.add_one_le_exp ‖a‖])⟩
  have hf {y} {a : X} (hy : Represents y a) : Represents y (f a) :=
    (h a).dc_iff.mpr fun r => (hnorm (hsub hy (hx a))).mp (by simp [(Real.exp_pos r).le])
  let e : X →ₗᵢ[𝓡] DCol X₀ :=
    { toFun := f
      map_add' := fun a b => (hf (hadd (hx a) (hx b))).eq ((h a).dc_add (h b))
      map_smul' := fun t a => (hf (hsmul (represents_reprSeq t) (hx a))).eq
        ((represents_reprSeq t).dc_smul (h a))
      norm_map' := fun a => le_antisymm
        (dc_le_by_exp (norm_nonneg _) fun _ ha => (h a).dc_norm.mpr ((hnorm (hx a)).mp ha))
        (dc_le_by_exp (norm_nonneg _) fun _ ha => (hnorm (hx a)).mpr ((h a).dc_norm.mp ha)) }
  have he : Function.Surjective e := by
    intro b
    obtain ⟨a, ha⟩ := hsurj (represents_reprSeq b).dc_poly
    exact ⟨a, (hf ha).eq (represents_reprSeq b)⟩
  refine ⟨⟨LinearIsometryEquiv.ofSurjective e he, fun y a => ⟨hf, fun hy => ?_⟩⟩⟩
  obtain ⟨b, hb⟩ := hsurj hy.dc_poly
  exact (e.injective ((hf hb).eq hy) : b = a) ▸ hb

instance [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
    [ModelNorm X X₀] [ModelNorm Y Y₀] :
    ModelNorm (X × Y) (fun i => X₀ i × Y₀ i) := by
  apply ModelNorm.of_calculus
  · exact fun hx hy => ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  · exact fun hx hy => ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
  · exact fun hs hx => ⟨hs.smul hx.1, hs.smul hx.2⟩
  · intro x a hx r
    rw [Prod.norm_def, max_le_iff, hx.1.norm_le_exp_iff, hx.2.norm_le_exp_iff]
    simp only [Growth, Prod.norm_def, max_le_iff, holds_and, forall_and]
  · intro x hx
    obtain ⟨a, ha⟩ := (poly_iff_represents (X := X) (x := fun i => (x i).1)).mp
      (hx.mono (holds_of_all fun _ => norm_fst_le _))
    obtain ⟨b, hb⟩ := (poly_iff_represents (X := Y) (x := fun i => (x i).2)).mp
      (hx.mono (holds_of_all fun _ => norm_snd_le _))
    exact ⟨(a, b), ha, hb⟩

instance [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] :
    ModelVectorSpace (X × Y) (fun i => X₀ i × Y₀ i) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  infer_instance

end

namespace Represents

variable [Scale] {α : Type*}

/-- Ordinary (not hyperfinite) sum of representatives. -/
theorem sum {X : Type} {F : ℕ → Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X F]
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm X F]
    {x : α → ∀ i, F i} {a : α → X} (h : ∀ j, Represents (x j) (a j)) (s : Finset α) :
    Represents (fun i => ∑ j ∈ s, x j i) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

theorem finsetProd {𝕜 : Type} [RCLike 𝕜] {x : α → ℕ → 𝕜} {a : α → Col 𝕜}
    (h : ∀ j, Represents (x j) (a j)) (s : Finset α) :
    Represents (fun i => ∏ j ∈ s, x j i) (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact one
  | insert j s hj ih => simp only [Finset.prod_insert hj]; exact (h j).mul ih

end Represents

end AsymptoticField

end

end OAI.Analysis
