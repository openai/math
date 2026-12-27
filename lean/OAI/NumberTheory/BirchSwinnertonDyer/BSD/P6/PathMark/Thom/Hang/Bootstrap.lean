module

public import Mathlib.Order.Filter.AtTopBot.Basic

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
public import Mathlib.Algebra.FiveLemma

/-!
# Cells to diagrams
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate

open Dia Function

variable {C : Type} [Category C]

structure Scale (C : Type) [Category C] where
  T : Theory C
  U : Theory C
  go (D : Dia C) : (D.ev T).Hom (D.ev U)
  nat {D E : Dia C} {n : ℤ} (f : D.Hom E n) (z) :
    f.ev U (go E z) = go D (f.ev T z)

namespace Scale

variable (s : Scale C) {A B D : Dia C}

def Good (D : Dia C) (n : ℤ) := Bijective ((s.go D).slice n)

lemma sq {n : ℤ} (f : A.Hom B n) (j k : ℤ) (e : j+n=k) :
    ((f.ev s.U).sliceMap j k e).comp ((s.go B).slice j) =
    ((s.go A).slice k).comp ((f.ev s.T).sliceMap j k e) :=
  AddMonoidHom.ext fun z => Subtype.ext (s.nat f z.val)

lemma middle {i : A ⟶ᵈ B} {p : B ⟶ᵈ D} (s₀ : Dia.SES i p)
    {n : ℤ} (a : s.Good A n) (b : s.Good D n)
    (l : s.Good A (n-1)) (r : s.Good D (n+1)) :
    s.Good B n :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (s.sq s₀.connecting (n-1) n (by omega)) (s.sq p n n (add_zero _))
    (s.sq i n n (add_zero _)) (s.sq s₀.connecting n (n+1) rfl)
    (DG.exact_sliceMap (s₀.les s.T).left _ _ _ (by omega) (add_zero _))
    (DG.exact_sliceMap (s₀.les s.T).middle _ _ _ (add_zero _) (add_zero _))
    (DG.exact_sliceMap (s₀.les s.T).right _ _ _ (add_zero _) rfl)
    (DG.exact_sliceMap (s₀.les s.U).left _ _ _ (by omega) (add_zero _))
    (DG.exact_sliceMap (s₀.les s.U).middle _ _ _ (add_zero _) (add_zero _))
    (DG.exact_sliceMap (s₀.les s.U).right _ _ _ (add_zero _) rfl)
    l.2 b a r.1

lemma raise (k n : ℤ) (a : s.Good A (n-k)) :
    s.Good (A.raise k) n := by
  have e : n + -k = n-k := rfl
  have b (T : Theory C) : Bijective (((A.down k).ev T).sliceMap n (n-k) e) :=
    ⟨DG.Hom.injective_sliceMap _ (A.ev_down_bijective k T).1 ..,
      DG.Hom.surjective_sliceMap _ (A.ev_down_bijective k T).2 _ _ e⟩
  apply ((b s.U).of_comp_iff' _).mp
  have h := Bijective.comp a (b s.T)
  exact Eq.mpr (congrArg Bijective (congrArg DFunLike.coe (s.sq (A.down k) n _ e))) h

open Filter

theorem advance {I : Type} (F : Filter I) (r : I → Scale C)
    (cell : ∀ (v : C) (n : ℤ), ∀ᶠ i in F, (r i).Good (of v) n) (E : Dia C) :
    ∀ (n : ℤ), ∀ᶠ i in F, (r i).Good E n := by
  refine E.cell_induction ?_ ?_ ?_
  · intro D _ n
    filter_upwards with i
    have := D.ev_subsingleton (r i).T
    have := D.ev_subsingleton (r i).U
    exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  · intro v n
    filter_upwards [cell (E.X v) (n-E.deg v)] with _ a
    exact raise _ _ _ a
  · intro _ _ _ _ _ h a b n
    filter_upwards [a n, b n, a (n-1), b (n+1)] with i
    exact (r i).middle h

end Scale

section

variable (I : Type)

def grid {A B : DG} {n : ℤ} (f : A.Hom B n) : (I → A) →+ (I → B) where
  toFun z := fun i => f (z i)
  map_zero' := funext fun _ => map_zero f
  map_add' _ _ := funext fun _ => map_add f _ _

lemma exact_grid {A B D : DG} {n m : ℤ} {f : A.Hom B n} {g : B.Hom D m}
    (h : Exact f g) : Exact (grid I f) (grid I g) := by
  intro z
  constructor
  · intro e
    choose y q using fun i => (h (z i)).mp (congrFun e i)
    exact ⟨y,funext q⟩
  · rintro ⟨y,rfl⟩
    exact funext fun i => h.apply_apply_eq_zero (y i)

variable [Fintype I] (T U : Theory C) (f : ∀ D : Dia C, I → D.ev T →+ D.ev U)

def pack (D : Dia C) : (I → D.ev T) →+ D.ev U where
  toFun z := ∑ i, f D i (z i)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem pack_bij
    (nat : ∀ {A B : Dia C} {n : ℤ} (g : A.Hom B n) i z,
      g.ev U (f B i z) = f A i (g.ev T z))
    (cell : ∀ v : C, Bijective (pack I T U f (of v)))
    (D : Dia C) : Bijective (pack I T U f D) := by
  have sq {A B : Dia C} {n : ℤ} (g : A.Hom B n) :
      (g.ev U).toAddMonoidHom.comp (pack I T U f B) =
        (pack I T U f A).comp (grid I (g.ev T)) := by
    refine AddMonoidHom.ext fun z => ?_
    change g.ev U (∑ i, f B i (z i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => nat g i (z i)
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have := E.ev_subsingleton T
    have := E.ev_subsingleton U
    exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  · intro i
    have b (S : Theory C) := (of (D.X i)).ev_down_bijective (D.deg i) S
    apply ((b U).of_comp_iff' _).mp
    have a := (cell (D.X i)).comp (Equiv.piCongrRight (fun _ => Equiv.ofBijective _ (b T))).bijective
    exact Eq.mpr (congrArg Bijective (congrArg DFunLike.coe
      (sq ((of (D.X i)).down (D.deg i))))) a
  · intro _ _ _ i p h a b
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _
      (sq h.connecting) (sq p) (sq i) (sq h.connecting)
      (exact_grid I (h.les T).left) (exact_grid I (h.les T).middle)
      (exact_grid I (h.les T).right)
      (h.les U).left (h.les U).middle (h.les U).right
      a.2 b a b.1

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang
