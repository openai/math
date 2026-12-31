module

public import OAI.NumberTheory.Langlands.FRep.FRepSimple
public import OAI.NumberTheory.Langlands.FRep.Weight

/-!
# The canonical blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open Function

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {X Y : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} {w w' : ℤ}

theorem GoodWeight.sub (h : X.GoodWeight w) (S : X.Subrep) : (X.sub S).GoodWeight w :=
  h.of_embeds (embeds_sub ..)

theorem GoodWeight.range (h : X.GoodWeight w) (f : X.Hom Y) :
    (Y.sub f.range).GoodWeight w :=
  ((f.ses_ker_range).goodWeight_iff.mp h).2

theorem GoodWeight.hom_zero (h : X.GoodWeight w) (h' : Y.GoodWeight w')
    (hw : w ≠ w') (f : X.Hom Y) : f = 0 := by
  by_contra ne
  refine hw ((h.range f).unique (h'.sub _) (Nat.pos_of_ne_zero ?_))
  rwa [Ne, dim_sub_eq_zero, f.range_eq_bot]

theorem le_weightSub {w : ℕ} {S : X.Subrep} (h : (X.sub S).GoodWeight w) :
    S ≤ X.weightSub w :=
  le_sSup (s := {S | (X.sub S).GoodWeight w}) h

theorem weightBlock_good (X : FRep (QpBar p) (AbsGal F)) (w : ℕ) :
    (X.weightBlock w).GoodWeight w := by
  classical
  have ex : ∃ n, ∃ S : X.Subrep, (X.sub S).GoodWeight w ∧ (X.quot S).dim = n :=
    ⟨_, ⊥, goodWeight_of_dim_zero (by simp), rfl⟩
  obtain ⟨S,hS,eqn⟩ := Nat.find_spec ex
  have : X.weightSub w = S := by
    refine le_antisymm (sSup_le ?_) (le_weightSub hS)
    intro T hT
    let f := Hom.coprod (X.subtype S) (X.subtype T)
    have hs : S ≤ f.range := by
      intro x hx
      exact ⟨(⟨x,hx⟩,0), by change x + 0 = x; simp⟩
    have ht : T ≤ f.range := by
      intro x hx
      exact ⟨(0,⟨x,hx⟩), by change 0 + x = x; simp⟩
    rcases hs.eq_or_lt with h|h
    · rwa [h]
    have hm := Nat.find_min' ex ⟨_, (hS.prod hT).range f, rfl⟩
    have hd := X.strictMono_dim_sub h
    have d₁ := (X.ses_sub_quot S).dim
    have d₂ := (X.ses_sub_quot f.range).dim
    dsimp only at hd
    omega
  simpa only [weightBlock, this]

theorem goodWeight_sub_iff {w : ℕ} {S : X.Subrep} :
    (X.sub S).GoodWeight w ↔ S ≤ X.weightSub w :=
  ⟨le_weightSub, fun h => (weightBlock_good ..).of_embeds
    ⟨_, X.inclusion_injective h⟩⟩

theorem goodWeight_simple
    (h : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X → Y.GoodWeight w) : X.GoodWeight w := by
  induction X using ses_induction with
  | zero X hx => exact goodWeight_of_dim_zero hx
  | step X Y Z e hs ih =>
    exact e.goodWeight_iff.mpr ⟨h X hs e.isSubquotient_left,
      ih (fun T ht hq => h T ht (hq.trans e.isSubquotient_right))⟩

theorem weightAt_simple
    (h : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X → Y.WeightAt v w) : X.WeightAt v w := by
  induction X using ses_induction with
  | zero X hx => exact weightAt_of_dim_zero hx
  | step X Y Z e hs ih =>
    exact e.weightAt_iff.mpr ⟨h X hs e.isSubquotient_left,
      ih (fun T ht hq => h T ht (hq.trans e.isSubquotient_right))⟩

theorem weightAt_iff_goodWeight
    (h : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X →
      ∃ u, Y.WeightAt v u ∧ Y.GoodWeight u) :
    X.WeightAt v w ↔ X.GoodWeight w := by
  constructor
  · intro hv
    refine goodWeight_simple fun Y hs hq => ?_
    obtain ⟨u,hu,hg⟩ := h Y hs hq
    rwa [(hv.of_isSubquotient hq).unique hu hs.dim_pos]
  · intro hg
    refine weightAt_simple fun Y hs hq => ?_
    obtain ⟨u,hv,hu⟩ := h Y hs hq
    rwa [(hg.of_isSubquotient hq).unique hu hs.dim_pos]

variable {N : ℕ}

def weightSum (X : FRep (QpBar p) (AbsGal F)) (N : ℕ) :
    (pi fun i : Fin N => X.weightBlock i).Hom X :=
  piDesc fun i => X.subtype (X.weightSub i)

theorem weightSum_injective (h : X.Semisimple) : Injective (X.weightSum N) := by
  intro x y eqn
  funext i
  obtain ⟨r,hr⟩ := h.exists_leftInverse _ (X.subtype_injective (X.weightSub i))
  have read z : r (X.weightSum N z) = z i := by
    rw [weightSum, piDesc_apply, map_sum, Finset.sum_eq_single i]
    · exact hr _
    · intro j _ hji
      have eq0 := (X.weightBlock_good j).hom_zero (X.weightBlock_good i)
        (by exact_mod_cast Fin.val_ne_of_ne hji) (r.comp (X.subtype _))
      exact DFunLike.congr_fun eq0 (z j)
    · simp
  rw [← read x, ← read y, eqn]

theorem weightSum_bijective (h : X.Semisimple)
    (all : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X →
      ∃ i : Fin N, Y.GoodWeight (i : ℕ)) :
    Bijective (X.weightSum N) := by
  refine ⟨weightSum_injective h, (X.weightSum N).range_eq_top.mp ?_⟩
  let R := (X.weightSum N).range
  let Q := X.quot R
  have le (i : Fin N) : X.weightSub i ≤ R := by
    intro x hx
    exact ⟨_, piDesc_single (A := fun j : Fin N => X.weightBlock j) (fun j => X.subtype (X.weightSub j.val)) i ⟨x,hx⟩⟩
  by_contra ne
  have pos : 0 < Q.dim := Nat.pos_of_ne_zero (by rwa [Ne, dim_quot_eq_zero])
  obtain ⟨S,hS⟩ := Q.exists_simple_sub pos
  obtain ⟨i,hi⟩ := all _ hS ((Q.embeds_sub S).isSubquotient.trans
    (X.ses_sub_quot R).isSubquotient_right)
  obtain ⟨r,hr⟩ := h.exists_rightInverse _ (X.mkQ_surjective R)
  let f : (Q.sub S).Hom X := r.comp (Q.subtype S)
  have hf : f.range ≤ R := (le_weightSub (hi.range f)).trans (le i)
  have := hS.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : Q.sub S)
  apply hx
  apply Subtype.ext
  exact (hr (Q.subtype S x)).symm.trans (X.mkQ_eq_zero R |>.mpr (hf ⟨x,rfl⟩))

end OAI.NumberTheory.Langlands.FRep
