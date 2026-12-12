module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TrivialPowers
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.BoundedSolution
public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.SpanningFamily
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ShortInvariant
import Mathlib.LinearAlgebra.Matrix.Vec
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! # Stacking columns

Similar to packings for rational line/vector tests;
here we pack a spanning family. See reconstruction packer and
GeometricPeriods for context.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open scoped Kronecker
open GeometricPeriods

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Subgroup (GL n ℂ)} {f : TensorExpr}
variable {p : ℕ}

public abbrev layers (f : TensorExpr) (p : ℕ) : TensorExpr :=
  (unitsExpr p).tens f

local notation "J" p:max => TensorExpr.idx (unitsExpr p) n

local instance layer_ne : Nonempty (J p) :=
  Fintype.card_pos_iff.mp (by rw [card_idx_unitsExpr]; omega)

lemma eval_layers {A : Type} [CommRing A] (g : GL n A) :
    ((layers f p).eval g).val =
      (1 : Matrix (J p) (J p) A) ⊗ₖ (f.eval g).val := by
  unfold layers
  rw [TensorExpr.eval_tens, eval_unitsExpr]
  rfl

lemma fixed {A : Type} [CommRing A] (g : GL n A) (v : (layers f p).idx n → ℤ) :
    ((layers f p).eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v ↔
      ∀ j : J p, (f.eval g).val *ᵥ (Int.cast ∘ v ∘ Prod.mk j) = Int.cast ∘ v ∘ Prod.mk j := by
  let V : Matrix (f.idx n) (J p) A := Matrix.of fun i j => (v (j,i) : A)
  rw [eval_layers]
  change (_ ⊗ₖ _) *ᵥ V.vec = V.vec ↔ _
  rw [kronecker_mulVec_vec, transpose_one, Matrix.mul_one, vec_inj]
  exact ⟨fun h j => congrArg (fun M => M.col j) h,
    fun h => Matrix.ext fun i j => congrFun (h j) i⟩

lemma keeps_layers (v : (layers f p).idx n → ℤ) :
    FixesTensor G (layers f p) v ↔ ∀ j : J p, FixesTensor G f (v ∘ Prod.mk j) := by
  exact ⟨fun h j g hg => (fixed g v).mp (h g hg) j,
    fun h g hg => (fixed g v).mpr fun j => h j g hg⟩

lemma short_layers {H} (h : Short G (layers f p) H) : Short G f H := by
  intro w hw
  let j : J p := Classical.ofNonempty
  let L : ((layers f p).idx n → ℚ) →ₗ[ℚ] (f.idx n → ℚ) :=
    ⟨⟨fun v => v ∘ Prod.mk j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have a := h (w ∘ Prod.snd) ((keeps_layers _).mpr fun _ => hw)
  have b := Submodule.mem_map_of_mem (f := L) a
  rw [Submodule.map_span] at b
  refine Submodule.span_mono ?_ b
  rintro _ ⟨_,⟨v,k,le,rfl⟩,rfl⟩
  refine ⟨_, (keeps_layers _).mp k j, le_trans ?_ le, rfl⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => norm_le_pi_norm v (j,i)

variable {V : Matrix (f.idx n) ((unitsExpr p).idx n) ℤ}

lemma cuts_layers (t : TensorTest G f)
    (k : ∀ j, FixesTensor G f (V.col j))
    (s : ∀ w, FixesTensor G f w → Int.cast ∘ w ∈ colSpace V) :
    Cuts G (layers f p) V.vec := by
  let v : (layers f p).idx n → ℤ := V.vec
  have q {A : Type} [CommRing A] [Algebra ℚ A] (g : GL n A) :
      g ∈ modelPoints ℚ G A ↔
        ((layers f p).eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v := by
    refine (t.spanning (fun j => Int.cast ∘ V.col j) ?_ (spans_rat _ s) g).trans ?_
    · intro j x hx
      rw [cast_integral]
      exact k j x hx
    · simp only [cast_integral]
      exact (fixed g v).symm
  obtain ⟨_,_,a,b⟩ := t
  exact ⟨fun g => (a g).trans ((b g).symm.trans (q g)), q⟩

lemma intertwines_layers (A : Matrix (J p) (J p) ℤ) :
    Intertwines n (layers f p) (Aᵀ ⊗ₖ (1 : Matrix (f.idx n) (f.idx n) ℤ)) := by
  intro R _ g
  rw [eval_layers]
  change (_ ⊗ₖ (1 : Matrix (f.idx n) (f.idx n) ℤ)).map (Int.castRingHom R) *
    ((1 : Matrix (J p) (J p) R) ⊗ₖ (f.eval g).val) =
    (_ ⊗ₖ (f.eval g).val) * (Aᵀ ⊗ₖ _).map (Int.castRingHom R)
  rw [map_kron, Matrix.map_one _ (map_zero _) (map_one _),
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp

lemma size_layers (V : Matrix (f.idx n) (J p) ℤ) :
    ‖(V.vec : (layers f p).idx n → ℤ)‖ = ‖V‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
    ((norm_le_iff (norm_nonneg _)).mpr ?_)
  · rintro ⟨j,i⟩
    exact show ‖V i j‖ ≤ _ from norm_entry_le_entrywise_sup_norm V
  · intro i j
    exact norm_le_pi_norm V.vec (j,i)

lemma detector_layers (c : Cuts G (layers f p) V.vec)
    (s : ∀ w, FixesTensor G f w → Int.cast ∘ w ∈ colSpace V) :
    TensorDetector G (layers f p) V.vec := by
  refine ⟨c, fun w hw => ?_⟩
  let W : Matrix (f.idx n) (J p) ℤ := Matrix.of fun i j => w (j,i)
  have h : colSpace W ≤ colSpace V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact s _ ((keeps_layers _).mp hw j)
  have le : Fintype.card (f.idx n) ≤ Fintype.card ((layers f p).idx n) := by
    change _ ≤ Fintype.card (J p × f.idx n)
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨A,m,ne,e,b⟩ := fit h le
  refine ⟨_, _, intertwines_layers A, ne, ?_, ?_⟩
  · change (Aᵀ ⊗ₖ (1 : Matrix (f.idx n) (f.idx n) ℤ)) *ᵥ V.vec = m • W.vec
    rw [kronecker_mulVec_vec, transpose_transpose, Matrix.one_mul, e]
    rfl
  · rw [size_layers, (show ‖w‖ = _ from size_layers W)]
    refine le_trans (max_le_max ?_ le_rfl) b
    apply (norm_le_iff (norm_nonneg _)).mpr
    rintro ⟨a,i⟩ ⟨b,j⟩
    change ‖A b a * ((1 : Matrix _ _ ℤ) i j)‖ ≤ _
    rw [one_apply]
    split
    · rw [mul_one]
      exact norm_entry_le_entrywise_sup_norm ..
    · simp

public lemma detector_of_short (t : TensorTest G f)
    (rank : Fintype.card (f.idx n) ≤ p)
    {H} (pos : 0 ≤ H) (h : Short G (layers f p) H) :
    ∃ v, TensorDetector G (layers f p) v ∧ ‖v‖ ≤ H := by
  let S : Set (f.idx n → ℚ) :=
    {y | ∃ v, FixesTensor G f v ∧ ‖v‖ ≤ H ∧ Int.cast ∘ v = y}
  obtain ⟨x,hx,span⟩ := harvest («J» := (unitsExpr p).idx n)
    (by rw [card_idx_unitsExpr]; omega) (show S.Nonempty from
      ⟨_, _, keeps_zero, by rwa [norm_zero], rfl⟩)
  choose v k b e using hx
  let V : Matrix (f.idx n) (J p) ℤ := Matrix.of fun i j => v j i
  have s : ∀ w, FixesTensor G f w → Int.cast ∘ w ∈ colSpace V := by
    rw [← funext e] at span
    exact fun w hw => span (short_layers h w hw)
  refine ⟨vec V, detector_layers (cuts_layers t k s) s, ?_⟩
  rw [size_layers]
  exact (norm_le_iff pos).mpr fun i j => (norm_le_pi_norm (v j) i).trans (b j)

public lemma sweep_layers {i : FI} {X : AffineSystem i}
    (t : ∀ s, TensorTest (X.V.fiber s).mt f) :
    HasDetector X (layers f (Fintype.card (f.idx X.n))) :=
  fun s _ => detector_of_short (t s) le_rfl

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
