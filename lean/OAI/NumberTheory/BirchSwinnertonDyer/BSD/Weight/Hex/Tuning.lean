module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Notes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Wt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Test.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint

/-!
# Predicates for weight bounds

Propagation along degree-wise injections. Reduction to pure dimension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Function
open BSD.Plate
open BSD.Common hiding Test
open scoped Analytic

namespace BSD.Weight.Hex

open Spread Sing

variable {A : Type} [CommRing A]
  {ℓ : ℕ} [Fact ℓ.Prime]

variable (ℓ) (X : QP A)

/-- z is heard in degree j. -/
abbrev Sound (t : Test A) [Algebra ℚ_[ℓ] ℂ] (j : ℤ) (z : ℂ) : Prop :=
  Note (act_linear ℚ_[ℓ] _ (t.symm X)) j z

/-- Eventual condition on all eigenvalues. -/
def Goal (P : Fr → ℤ → ℂ → Prop) : Prop :=
  ∀ᶠ t in Test.generic A, ∀ [Algebra ℚ_[ℓ] ℂ], ∀ j z, Sound ℓ X t j z → P t.f j z

abbrev Lower (ε : ℝ) : Prop :=
  Goal ℓ X (fun f j z => j - ε ≤ wt f.q z)

abbrev LowerAt (i : ℤ) (ε : ℝ) : Prop :=
  Goal ℓ X (fun f j z => j = i → j - ε ≤ wt f.q z)

abbrev Upper (ε : ℝ) : Prop :=
  Goal ℓ X (fun f j z => wt f.q z ≤ 2 * j + ε)

abbrev Sharp (ε : ℝ) : Prop :=
  Goal ℓ X (fun f j z => wt f.q z ≤ j + ε)

variable {ℓ X} {Y : QP A} {P : Fr → ℤ → ℂ → Prop}

section

variable {t : Test A} [Algebra ℚ_[ℓ] ℂ] {j : ℤ} {z : ℂ}

lemma Sound.ne (h : Sound ℓ X t j z) : z ≠ 0 :=
  h.ne_zero (act_bijective _ _ _).injective

lemma Sound.nonneg (h : Sound ℓ X t j z) : 0 ≤ j := by
  obtain ⟨x,dx,nx⟩ := h.nonempty
  exact le_of_not_gt fun hj => nx (Betti_GE _ _ hj dx)

lemma Sound.pull (h : Sound ℓ Y t j z) (u : X ⟶ Y)
    (inj : ∀ y, (Y.B (cx.comp t.gen) ℚ_[ℓ]).Deg j y →
      u.B (cx.comp t.gen) ℚ_[ℓ] y = 0 → y = 0) :
    Sound ℓ X t j z :=
  h.along ((u.bc t.gen).B_linear cx ℚ_[ℓ] ℚ_[ℓ]) (act_B _ _ (t.symm_over u)) inj

end

lemma Goal.pull (h : Goal ℓ X P) (u : X ⟶ Y)
    (inj : ∀ b : A →+* ℂ, Injective (u.B b ℚ_[ℓ])) :
    Goal ℓ Y P := by
  filter_upwards [h] with t ht
  exact fun j z hz => ht j z (hz.pull u (fun _ _ hy => inj _ (hy.trans (map_zero _).symm)))

lemma Goal.iso (h : Goal ℓ X P) (e : X ≅ Y) : Goal ℓ Y P :=
  h.pull e.hom (fun _ => (e.hom.B_bijective _ _).injective)

lemma Goal.away [IsDomain A] {B : Type} [CommRing B] [Algebra A B]
    {a : A} (ha : a ≠ 0) [IsLocalization.Away a B]
    (h : Goal ℓ (X.bc (algebraMap A B)) P) :
    Goal ℓ X P :=
  (Test.generic_away B a ha).mpr h

lemma goal_of_family {ι : Type} [Finite ι] {F : ι → QP A}
    (u : ∀ i, F i ⟶ Y) (h : ∀ i, Goal ℓ (F i) P)
    (inj : ∀ (b : A →+* ℂ) y, (∀ i, (u i).B b ℚ_[ℓ] y = 0) → y = 0) :
    Goal ℓ Y P := by
  filter_upwards [eventually_all.mpr h] with t ht
  intro _ j z hz
  obtain ⟨y,_,ny,test⟩ := hz.heard
  obtain ⟨i,ni⟩ := not_forall.mp (mt (inj (cx.comp t.gen) y) ny)
  exact ht i j z (test _ (((u i).bc t.gen).B_linear cx ℚ_[ℓ] ℚ_[ℓ])
    (act_B _ _ (t.symm_over _)) ni)

lemma goal_of_piece (h : ∀ n, Goal ℓ (X.piece n) P) : Goal ℓ X P := by
  have := X.dims_finite.to_subtype
  refine goal_of_family (ι := Set.range X.dimAt) (fun n => X.pieceι n) (fun n => h n) ?_
  intro b y hy
  let F := fun n : Set.range X.dimAt => (X.pieceι n).hom.app b
  have ha : PathPartition F := by
    refine .of_open (fun n => (X.pieceι n).hom.isOpenEmbedding_app b) ?_ ?_
    · exact fun i k ne => Set.disjoint_left.mpr fun x hx hx' => ne (Subtype.ext
        (((X.piece_app _ x).mp hx).symm.trans ((X.piece_app _ x).mp hx')))
    · apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iUnion.mpr ⟨⟨_,_,rfl⟩,(X.piece_app _ x).mpr (X.dimAt_support x).symm⟩
  exact ha.b_ext y 0 (fun n => (hy n).trans (map_zero _).symm)

lemma sharp_upper {ε : ℝ} (hs : Sharp ℓ X ε) : Upper ℓ X ε := by
  filter_upwards [hs] with t ht
  intro _ j z hz
  have : (j:ℝ) ≤ 2*j := by
    have := hz.nonneg
    exact_mod_cast (show j ≤ 2*j by omega)
  exact (ht j z hz).trans (by gcongr)

end BSD.Weight.Hex

end OAI.NumberTheory.BirchSwinnertonDyer
