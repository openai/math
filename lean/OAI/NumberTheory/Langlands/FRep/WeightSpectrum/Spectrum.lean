module

public import OAI.NumberTheory.Langlands.FRep.WeightBlock
import OAI.NumberTheory.Langlands.FRep.FactorsBase
import OAI.NumberTheory.Langlands.FRep.RootsClass

/-!
# A bounded spectrum of weights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

def WeightSpectrum (X : FRep (QpBar p) (AbsGal F)) (S : Set (FinPlace F)) (A : Set ℤ) : Prop :=
  ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X →
    ∃ w ∈ A, Y.GoodWeight w ∧ ∀ v ∈ S, Y.WeightAt v w

namespace WeightSpectrum

variable {X Y Z : FRep (QpBar p) (AbsGal F)}
    {S : Set (FinPlace F)} {A B : Set ℤ}

theorem mono (h : X.WeightSpectrum S A) (hab : A ⊆ B) : X.WeightSpectrum S B := by
  intro Y hs hq
  obtain ⟨w,hw,h'⟩ := h Y hs hq
  exact ⟨w,hab hw,h'⟩

theorem of_pure {w : ℤ} (hw : w ∈ A) (hg : X.GoodWeight w)
    (hv : ∀ v ∈ S, X.WeightAt v w) : X.WeightSpectrum S A :=
  fun _ _ h => ⟨w,hw,hg.of_isSubquotient h,fun v hvs => (hv v hvs).of_isSubquotient h⟩

theorem of_isSubquotient (h : X.WeightSpectrum S A) (hq : Y.IsSubquotient X) :
    Y.WeightSpectrum S A :=
  fun _ hs hq' => h _ hs (hq'.trans hq)

theorem zero (hz : X.dim = 0) : X.WeightSpectrum S A :=
  fun _ hs hq => False.elim ((not_le_of_gt hs.dim_pos) (hq.dim_le.trans hz.le))

theorem extension (e : X.SES Y Z) (hx : X.WeightSpectrum S A) (hz : Z.WeightSpectrum S A) :
    Y.WeightSpectrum S A := by
  intro U hs hq
  rw [← irr_mem_factors _ hs, e.factors, Multiset.mem_add,
    irr_mem_factors, irr_mem_factors] at hq
  exact hq.elim (hx U hs) (hz U hs)

theorem dual (h : X.WeightSpectrum S Set.univ) : X.dual.WeightSpectrum S Set.univ := by
  induction X using ses_induction with
  | zero X hx => exact zero (by simpa)
  | step X Y Z e hs ih =>
    obtain ⟨w,_,hg,hv⟩ := h _ hs e.isSubquotient_left
    exact extension e.dual (ih (h.of_isSubquotient e.isSubquotient_right))
      (of_pure (Set.mem_univ _) hg.dual (fun v t => (hv v t).dual))

theorem tensor (h : X.WeightSpectrum S Set.univ) (t : Y.WeightSpectrum S Set.univ) :
    (X.tensor Y).WeightSpectrum S Set.univ := by
  induction X using ses_induction with
  | zero X hx => exact zero (by simp [hx])
  | step X U V e hs ih =>
    refine extension (e.rTensor Y) ?_ (ih (h.of_isSubquotient e.isSubquotient_right))
    obtain ⟨w,_,hg,hv⟩ := h _ hs e.isSubquotient_left
    clear ih
    induction Y using ses_induction with
    | zero Y hy => exact zero (by simp [hy])
    | step Y U' V' d sy ih =>
      obtain ⟨w',_,tg,tv⟩ := t _ sy d.isSubquotient_left
      exact extension (d.lTensor X)
        (of_pure (Set.mem_univ _) (hg.tensor tg) (fun v s => (hv v s).tensor (tv v s)))
        (ih (t.of_isSubquotient d.isSubquotient_right))

theorem generated (h : X.WeightSpectrum S A) (g : X.TensorGenerated Y) :
    Y.WeightSpectrum S Set.univ := by
  induction g with
  | self => exact h.mono (Set.subset_univ _)
  | one => exact of_pure (Set.mem_univ _) goodWeight_one (fun _ _ => weightAt_one)
  | prod _ _ hh ht => exact extension (ses_prod ..) hh ht
  | tensor _ _ hh ht => exact tensor hh ht
  | dual _ hh => exact dual hh
  | sub _ he hh => exact hh.of_isSubquotient he.isSubquotient

variable {w : ℕ} {v : FinPlace F}

theorem characterize (h : X.WeightSpectrum S A) (hv : v ∈ S) {T : X.Subrep} :
    (X.sub T).WeightAt v w ↔ T ≤ X.weightSub w := by
  rw [← goodWeight_sub_iff]
  refine weightAt_iff_goodWeight fun Y hs hq => ?_
  obtain ⟨u,_,hg,t⟩ := h _ hs (hq.trans (embeds_sub ..).isSubquotient)
  exact ⟨u,t v hv,hg⟩

theorem pure_block (h : X.WeightSpectrum S A) (hv : v ∈ S) (w : ℕ) :
    (X.weightBlock w).WeightAt v w :=
  (h.characterize hv).mpr le_rfl

theorem vanishes (h : X.WeightSpectrum S A) (hw : (w : ℤ) ∉ A) :
    X.weightSub w = ⊥ := by
  by_contra ne
  obtain ⟨T,hs⟩ := (X.weightBlock w).exists_simple_sub
    (Nat.pos_of_ne_zero (by rwa [weightBlock, Ne, dim_sub_eq_zero]))
  obtain ⟨u,hu,hg,_⟩ := h _ hs ((embeds_sub ..).trans (embeds_sub ..)).isSubquotient
  rw [hg.unique ((X.weightBlock_good w).sub T) hs.dim_pos] at hu
  exact hw hu

section

variable (h : X.WeightSpectrum S A) (hs : X.Semisimple) {N : ℕ}
    (hn : ∀ z ∈ A, ∃ i : Fin N, (i.val : ℤ) = z)
include h hs hn

theorem bijective : Function.Bijective (X.weightSum N) := by
  refine weightSum_bijective hs fun Y simple hq => ?_
  obtain ⟨u,hu,hg,_⟩ := h _ simple hq
  obtain ⟨i,rfl⟩ := hn _ hu
  exact ⟨i,hg⟩

theorem decompose : X.Iso (pi fun i : Fin N => X.weightBlock i) :=
  Iso.symm ⟨(X.weightSum N).ofBijective (h.bijective hs hn)⟩

open scoped Classical

theorem filter_roots (hv : v ∈ S) (hw : w < N) :
    (X.aFrobRoots v).filter (fun x => HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))) =
      (X.weightBlock w).aFrobRoots v := by
  let P (x : QpBar p) := HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))
  let f : Multiset (QpBar p) →+ Multiset (QpBar p) :=
    ⟨⟨Multiset.filter P, by simp⟩, by simp⟩
  have pu (i : Fin N) : ∀ x ∈ (X.weightBlock i).aFrobRoots v,
      HasAllNorm x ((v.q : ℝ) ^ ((i.val : ℝ) / 2)) := by
    simpa only [WeightAt, Int.cast_natCast] using h.pure_block hv i
  change f _ = _
  rw [aFrobRoots, (h.decompose hs hn).roots, roots_pi, map_sum,
    Finset.sum_eq_single (⟨w,hw⟩ : Fin N)]
  · exact Multiset.filter_eq_self.mpr (pu ⟨w,hw⟩)
  · intro i _ ne
    refine Multiset.filter_eq_nil.mpr fun x hx hp => ne (Fin.ext ?_)
    have q : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
    have r := (Real.strictMono_rpow_of_base_gt_one q).injective ((pu i x hx).unique hp)
    exact_mod_cast div_left_inj' (two_ne_zero' ℝ) |>.mp r
  · simp

end

end WeightSpectrum
end OAI.NumberTheory.Langlands.FRep
