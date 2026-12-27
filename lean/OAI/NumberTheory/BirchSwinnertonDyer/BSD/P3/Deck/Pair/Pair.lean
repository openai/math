module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Total.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Nonneg.Nonneg

/-!
# Two-term resolution case

To repeat total comparison for the infinite cyclic group, use the special
case of resolutions of length one (here by generator minus one).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat

namespace Pair
open BSD.Common Total
open scoped ZeroObject

variable {C : Type*} [Category* C] [Abelian C]
abbrev Ch (C : Type*) [Category* C] [Abelian C] := CochainComplex C ℤ

abbrev term (X : Ch C) : ℕ → Ch C
  | 0 => X
  | 1 => X
  | _+2 => 0

variable {A B X Y : Ch C} (s : X ⟶ X) (t : Y ⟶ Y)

abbrev diff : ∀ n, term X n ⟶ term X (n+1)
  | 0 => s
  | _+1 => 0

abbrev two : Bichain C := Nonneg.complex (term X) (diff s)
  (fun _ ↦ show _ ≫ 0 = 0 from comp_zero)

abbrev grid : Bichain C := (two s).flip

abbrev arrow (f : X ⟶ Y) : ∀ n, term X n ⟶ term Y n
  | 0 => f
  | 1 => f
  | _+2 => 0

variable {s t} (f : X ⟶ Y) (hf : f ≫ t = s ≫ f)

abbrev twoMap (hf : f ≫ t = s ≫ f) : two s ⟶ two t :=
  Nonneg.mkHom Nonneg.isZero_neg (arrow f) (fun n ↦ by
    rw [Nonneg.d, Nonneg.d]
    cases n with
    | zero => exact hf
    | succ _ => exact (comp_zero).trans (zero_comp).symm)

abbrev map (hf : f ≫ t = s ≫ f) : grid s ⟶ grid t :=
  (HomologicalComplex₂.flipFunctor C _ _).map (twoMap f hf)

lemma rest (s : X ⟶ X) (j : ℤ) (h : j ≠ 0 ∧ j ≠ 1) : IsZero ((two s).X j) := by
  match j with
  | .ofNat 0 => exact (h.1 rfl).elim
  | .ofNat 1 => exact (h.2 rfl).elim
  | .ofNat (_+2) => exact isZero_zero _
  | .negSucc _ => exact isZero_zero _

lemma rest_cell (s : X ⟶ X) (i j) (h : j ≠ 0 ∧ j ≠ 1) :
    IsZero (((grid s).X i).X j) := (eval C _ i).map_isZero (rest s j h)

local instance (s : X ⟶ X) [hX : CochainComplex.IsStrictlyGE X 0] : Quadrant (grid s) where
  support i j h := by
    rcases eq_or_ne j 0 with rfl|hj
    · exact CochainComplex.isZero_of_isStrictlyGE X 0 i (by omega)
    rcases eq_or_ne j 1 with rfl|hj'
    · exact CochainComplex.isZero_of_isStrictlyGE X 0 i (by omega)
    exact rest_cell s i j ⟨hj,hj'⟩

lemma grid_d (s : X ⟶ X) (i) : ((grid s).X i).d 0 1 = s.f i := by
  have e : (two s).d 0 1 = s := Nonneg.d _ _ 0
  exact congrArg (·.f i) e

variable {u : A ⟶ X} {v : B ⟶ Y}

def resolves (hu : ∀ i, IsSES (u.f i) (s.f i)) : Resolves A (grid s) where
  aug i := u.f i
  comm := u.comm
  mono i := (hu i).mono
  zero i := by rw [grid_d]; exact (hu i).zero
  kernel i T g hg := by rw [grid_d] at hg; exact ⟨_, (hu i).lift_f g hg⟩
  acyclic i j hj := by
    rcases eq_or_ne j 1 with rfl|hne
    · rw [exactAt_iff' _ 0 1 2 (by simp) (by simp), ShortComplex.exact_iff_epi]
      · change Epi (((grid s).X i).d 0 1)
        rw [grid_d]; exact (hu i).epi
      · exact (rest_cell s i 2 (by decide)).eq_of_tgt ..
    · exact .of_isZero (rest_cell s i j ⟨hj.ne',hne⟩)

include hf in
lemma compare [CochainComplex.IsStrictlyGE X 0] [CochainComplex.IsStrictlyGE Y 0]
    (hu : ∀ i, IsSES (u.f i) (s.f i)) (hv : ∀ i, IsSES (v.f i) (t.f i))
    (g : A ⟶ B) (h : ∀ i, u.f i ≫ f.f i = g.f i ≫ v.f i)
    (N : ℤ) (hi : ∀ i, i ≤ N → QuasiIsoAt f i) :
    ∀ n, n ≤ N → QuasiIsoAt g n := by
  refine Total.compare (resolves hu) (resolves hv) (map f hf) g h N (fun i hi' j ↦ ?_)
  change QuasiIsoAt ((twoMap f hf).f j) i
  rcases eq_or_ne j 0 with rfl|hj
  · exact hi i hi'
  rcases eq_or_ne j 1 with rfl|hk
  · exact hi i hi'
  rw [quasiIsoAt_iff_exactAt]
  · exact .of_isZero (rest_cell t i j ⟨hj,hk⟩)
  · exact .of_isZero (rest_cell s i j ⟨hj,hk⟩)

end Pair

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
