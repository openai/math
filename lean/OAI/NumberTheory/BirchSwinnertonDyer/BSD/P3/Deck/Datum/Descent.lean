module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Pair.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Datum.Nerve

/-!
# Deck descent

Two applications of range comparison by totals:
first J cochains, then two-term complexes for Frobenius difference.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat

open Category Preadditive BSD.Common
variable {C : Type*} [Category* C] [Abelian C]
variable {J : Type} [Group J] {X A Y B : CochainComplex C ℤ}

namespace Datum

variable [Fintype J]

namespace Stage

variable {X A Y B : C} {d : Datum J X A} {e : Datum J Y B}
variable (s : d.Stage) (t : e.Stage) (f : X ⟶ Y)
variable (hf : ∀ j, d.ρ j ≫ f = f ≫ e.ρ j)

def res : s.X ⟶ t.X := (s.ι ≫ f) ≫ t.p

include hf

lemma res_ι : s.res t f ≫ t.ι = s.ι ≫ f :=
  t.lift <| fun j ↦ by rw [assoc, ← hf, ← assoc, s.fixed]

lemma res_base (hd : d.Fixed d.i) (he : e.Fixed e.i)
    (g : A ⟶ B) (h : d.i ≫ f = g ≫ e.i) :
    s.base ≫ s.res t f = g ≫ t.base := by
  rw [← cancel_mono t.ι, assoc, assoc, res_ι _ _ _ hf,
    ← assoc, s.base_ι hd, t.base_ι he, h]

lemma res_diff (h : d.φ ≫ f = f ≫ e.φ) :
    s.diff ≫ s.res t f = s.res t f ≫ t.diff := by
  rw [← cancel_mono t.ι, assoc, assoc, res_ι _ _ _ hf,
    ← assoc, diff_ι, diff_ι, sub_comp, comp_sub,
    ← assoc _ t.ι, res_ι _ _ _ hf, assoc, assoc, h]

lemma res_aug :
    s.aug ≫ (d.nerveMap e f hf).f 0 = s.res t f ≫ t.aug := by
  change s.aug ≫ (termFunctor J 0).map f = _
  refine e.eval_ext fun x ↦ ?_
  rw [assoc, assoc, t.aug_eval, res_ι _ _ _ hf,
    d.map_eval _ _ hf, ← assoc, s.aug_eval]

end Stage

variable (a : Datum J X A) (b : Datum J Y B)

omit [Fintype J] in
lemma lin (i j) (k) :
    (a.term i).ρ k ≫ X.d i j = X.d i j ≫ (a.term j).ρ k := (a.ρ k).comm _ _

/-- The comparison bicomplex: resolution direction vertical. -/
abbrev bic : Bichain C where
  X i := (a.term i).nerve
  d i j := (a.term i).nerveMap (a.term j) (X.d i j) (a.lin i j)
  shape i j h := Nonneg.hom_ext (a.term i).nerve_neg fun n ↦ by
    rw [nerveMap_f, X.shape _ _ h, Functor.map_zero]; rfl
  d_comp_d' i j k _ _ := Nonneg.hom_ext (a.term i).nerve_neg fun n ↦ by
    rw [comp_f, nerveMap_f, nerveMap_f, ← Functor.map_comp, X.d_comp_d, Functor.map_zero]; rfl

local instance [X.IsStrictlyGE 0] : Total.Quadrant a.bic where
  support i j h := by
    cases j with
    | negSucc _ => exact (a.term i).nerve_neg (by simp)
    | ofNat n =>
      change i < 0 ∨ (n : ℤ) < 0 at h
      exact (termFunctor J n).map_isZero (X.isZero_of_isStrictlyGE 0 i (by omega))

abbrev Linear (f : X ⟶ Y) : Prop := ∀ k, a.ρ k ≫ f = f ≫ b.ρ k

omit [Fintype J] in
lemma Linear.term {a : Datum J X A} {b : Datum J Y B} {f : X ⟶ Y}
    (hf : a.Linear b f) (i) (k) :
    (a.term i).ρ k ≫ f.f i = f.f i ≫ (b.term i).ρ k :=
  congrArg (·.f i) (hf k)

abbrev bicMap (f : X ⟶ Y) (hf : a.Linear b f) : a.bic ⟶ b.bic where
  f i := (a.term i).nerveMap (b.term i) (f.f i) (hf.term i)
  comm' i j _ := Nonneg.hom_ext (a.term i).nerve_neg fun n ↦ by
    rw [comp_f, comp_f]
    change (termFunctor J n).map _ ≫ (termFunctor J n).map _ =
      (termFunctor J n).map _ ≫ (termFunctor J n).map _
    rw [← Functor.map_comp, ← Functor.map_comp, f.comm]

lemma row_iso (f : X ⟶ Y) (hf : a.Linear b f) (i) (h : QuasiIsoAt f i) (j) :
    QuasiIsoAt ((Bichain.row j).map (a.bicMap b f hf)) i := by
  cases j with
  | negSucc _ =>
    rw [quasiIsoAt_iff_exactAt]
    all_goals exact .of_isZero (isZero_zero C)
  | ofNat n =>
    change QuasiIsoAt (((termFunctor J n).mapHomologicalComplex _).map f) i
    infer_instance

def Ready : Prop := ∀ i, (a.term i).Good

namespace Ready
variable {a b} (ha : a.Ready) (hb : b.Ready)

def s (ha : a.Ready) (i) := (ha i).2.choose

/-- J-invariants in all degrees. -/
abbrev mid : CochainComplex C ℤ where
  X i := (ha.s i).X
  d i j := (ha.s i).res (ha.s j) (X.d i j)
  shape i j h := by rw [X.shape i j h, Stage.res, comp_zero, zero_comp]
  d_comp_d' i j k _ _ := by
    rw [← cancel_mono (ha.s k).ι, zero_comp, assoc, Stage.res_ι _ _ _ (a.lin _ _),
      ← assoc, Stage.res_ι _ _ _ (a.lin _ _), assoc, X.d_comp_d, comp_zero]

instance [X.IsStrictlyGE 0] : ha.mid.IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff ..).mpr fun i hi ↦
    .of_mono (ha.s i).ι (X.isZero_of_isStrictlyGE 0 i hi)

def base : A ⟶ ha.mid where
  f i := (ha.s i).base
  comm' i j _ := Stage.res_base _ _ _ (a.lin i j) (ha i).1 (ha j).1 _ (a.i.comm i j)

def diff : ha.mid ⟶ ha.mid where
  f i := (ha.s i).diff
  comm' i j _ := Stage.res_diff _ _ _ (a.lin i j) (a.φ.comm i j)

lemma ses (i) : IsSES (ha.base.f i) (ha.diff.f i) := (ha i).2.choose_spec

def resolves : Total.Resolves ha.mid a.bic where
  aug i := (ha.s i).aug
  comm i j := Stage.res_aug _ _ _ (a.lin i j)
  mono i := inferInstanceAs (Mono (ha.s i).aug)
  zero i := by
    change _ ≫ (a.term i).nerve.d (0 : ℕ) (0+1 : ℕ) = 0
    rw [nerve_d]
    exact (ha.s i).aug_zero
  kernel i T g hg := (ha.s i).aug_kernel g (by rw [← nerve_d]; exact hg)
  acyclic i := (ha.s i).cut.acyclic

def restrict (f : X ⟶ Y) (hf : a.Linear b f) : ha.mid ⟶ hb.mid where
  f i := (ha.s i).res (hb.s i) (f.f i)
  comm' i j _ := by
    dsimp only [mid]
    rw [← cancel_mono (hb.s j).ι, assoc, assoc,
      Stage.res_ι _ _ _ (b.lin _ _), Stage.res_ι _ _ _ (hf.term j),
      ← assoc, Stage.res_ι _ _ _ (hf.term i), ← assoc _ (ha.s j).ι,
      Stage.res_ι _ _ _ (a.lin _ _), assoc, assoc, f.comm]

variable [X.IsStrictlyGE 0] [Y.IsStrictlyGE 0]

/-- First descent: comparison on J-invariants. -/
lemma restrict_iso (f : X ⟶ Y) (hf : a.Linear b f) (N : ℤ)
    (h : ∀ i, i ≤ N → QuasiIsoAt f i) :
    ∀ i, i ≤ N → QuasiIsoAt (ha.restrict hb f hf) i :=
  Total.compare ha.resolves hb.resolves (a.bicMap b f hf) (ha.restrict hb f hf)
    (fun i ↦ Stage.res_aug (ha.s i) (hb.s i) _ (hf.term i)) N
    (fun i hi ↦ a.row_iso b f hf i (h i hi))

end Ready

/-- Second descent: comparison on full invariants. -/
theorem descend [X.IsStrictlyGE 0] [Y.IsStrictlyGE 0]
    (ha : a.Ready) (hb : b.Ready)
    (f : X ⟶ Y) (hf : a.Linear b f) (hφ : a.φ ≫ f = f ≫ b.φ)
    (g : A ⟶ B) (hg : a.i ≫ f = g ≫ b.i)
    (N : ℤ) (h : ∀ i, i ≤ N → QuasiIsoAt f i) :
    ∀ i, i ≤ N → QuasiIsoAt g i := by
  refine Pair.compare (ha.restrict hb f hf) ?_ ha.ses hb.ses g ?_ N (ha.restrict_iso hb f hf N h)
  · ext i
    exact (Stage.res_diff _ _ _ (hf.term i) (congrArg (·.f i) hφ)).symm
  · exact fun i ↦ Stage.res_base _ _ _ (hf.term i) (ha i).1 (hb i).1 _ (congrArg (·.f i) hg)

end Datum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
