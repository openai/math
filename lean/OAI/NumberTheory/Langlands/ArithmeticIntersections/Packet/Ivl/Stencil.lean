module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSizeFinite

/-!
# Rectangle stencil amounts and comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Ivl

variable {S : RawSpace ℝ} {I I' J : Ivl S} {T X Y : Cut S} {κ : Type} [Fintype κ]
variable {x x' y : κ → Cut S}

def stencil (I J : Ivl S) (x y : κ → Cut S) : Cut S :=
  (I ⊗ᵥ J).lo ⊔ Finset.univ.sup (fun i => I.rect J (x i) (y i))

def stencilSize (I J : Ivl S) (x y : κ → Cut S) : ℝ :=
  (I ⊗ᵥ J).size (I.stencil J x y)

theorem has_stencil (hx : ∀ i, I.Has (x i)) (hy : ∀ i, J.Has (y i)) :
    (I ⊗ᵥ J).Has (I.stencil J x y) :=
  ⟨le_sup_left, sup_le (I ⊗ᵥ J).le (Finset.sup_le fun i _ => ((hx i).rect (hy i)).2)⟩

private def raw (x y : κ → Cut S) : Cut S :=
  Finset.univ.sup (fun i => x i ⊗ᵤ y i)

private theorem size_eq :
    I.stencilSize J x y = (raw x y).gap (I ⊗ᵥ J).lo := by
  rw [Cut.gap_eq, stencilSize, size_def]
  congr 2
  unfold stencil rect raw
  exact le_antisymm
    (sup_le le_sup_right (Finset.sup_le fun i h => sup_le
      ((Finset.le_sup (f := fun k => x k ⊗ᵤ y k) h).trans le_sup_left) le_sup_right))
    (sup_le (Finset.sup_le fun i h => le_sup_left.trans
      ((Finset.le_sup (f := fun k => I.rect J (x k) (y k)) h).trans le_sup_right)) le_sup_left)

private theorem denom (ht : T ≤ I.hi) (b : J.Bare) (d : Apart J I) (dt : Apart J T) :
    (T ⊗ᵤ J.hi) ⊓ (I ⊗ᵥ J).lo = ((T ⊓ I.lo) ⊗ᵤ J.hi) ⊔ T ⊗ᵤ J.lo := by
  have ht' : I.hi.ivl.Has T := ⟨bot_le, ht⟩
  have hh : J.hi.ivl.Has J.hi := ⟨bot_le, le_rfl⟩
  have e := rect_inf_corect ht' hh ⟨bot_le, I.le⟩ ⟨bot_le, J.le⟩ b
    (by
      have a := d.hiK.ivlI.prod (dt.prod d.loK)
      exact (a.symm.hiK.ivlI.prod (a.symm.hiK.prod a.symm.loK)).symm)
  simpa [tensor_lo, corect, rect, J.le] using e

private theorem step (X Y T : Cut S) :
    X.gap T ≤ X.gap (Y ⊔ T) + Y.gap T := by
  refine (Cut.gap_triangle X (Y ⊔ T) T).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [Cut.gap_eq, Cut.gap_eq, sup_assoc, sup_idem]

private theorem per (hx : I.Has X) (Y T : Cut S) :
    X.gap ((T ⊓ Y) ⊔ I.lo) ≤ I.hi.gap (T ⊔ I.lo) + (T ⊓ X).gap (T ⊓ Y) := calc
  _ ≤ X.gap ((T ⊓ X) ⊔ I.lo) + ((T ⊓ X) ⊔ I.lo).gap _ := Cut.gap_triangle ..
  _ ≤ _ := by
    apply add_le_add
    · rw [inf_comm T X, inf_sup_assoc_of_le _ hx.1]
      rw [Cut.gap_def, ← inf_assoc, inf_idem]
      exact Cut.gap_mono_left hx.2 _
    · exact (Cut.gap_sup ..).trans (by simp)

section
variable (ht : T ≤ I.hi) (ht' : T ≤ I'.hi) (hx : ∀ i, I.Has (x i)) (hy : ∀ i, J.Has (y i))
  (b : J.Bare) (d : Apart (J, y) (I, x)) (d' : Apart (J, y) (I', x')) (dt : Apart (J, y) T)

include ht ht' hy b d d' dt in
private theorem second :
    (raw (fun i => T ⊓ x' i) y).gap (I ⊗ᵥ J).lo ≤
       (raw x' y).gap (I' ⊗ᵥ J).lo + (T ⊓ I'.lo).gap (T ⊓ I.lo) * J.hi.rk := by
  have e := d.fst.symm.fst.symm
  have e' := d'.fst.symm.fst.symm
  have t := dt.symm.fst.symm
  set H := raw _ y
  set Z := T ⊗ᵤ J.hi
  refine (Cut.gap_triangle H (Z ⊓ (I' ⊗ᵥ J).lo) _).trans (add_le_add ?_ ?_)
  · have hz : H ≤ Z := Finset.sup_le fun i _ => Cut.tensor_mono inf_le_left (hy i).2
    rw [Cut.gap_def, ← inf_assoc, inf_eq_left.mpr hz]
    exact Cut.gap_mono_left (X := H) (Finset.sup_mono_fun fun i _ =>
      Cut.tensor_mono inf_le_right le_rfl) _
  · apply le_trans (Cut.gap_mono le_rfl (inf_le_right (a := Z)))
    unfold Z
    rw [denom ht' b e' t, denom ht b e t]
    apply le_trans (Cut.gap_sup ..)
    have e₁ := (t.infK e'.loK).symm.hiK.symm
    rw [Cut.gap_self, add_zero, Cut.gap_tensor b.hi e₁ (t.infK e.loK).symm.hiK.symm]

include hx hy b d d' dt in
private theorem first :
    (raw x y).gap (raw (fun i => T ⊓ x' i) y ⊔ (I ⊗ᵥ J).lo) ≤
      (∑ i, (I.hi.gap (T ⊔ I.lo) + (T ⊓ x i).gap (T ⊓ x' i))) * J.hi.rk := by
  have e (i) := (dt.infK (d'.snd.apply i)).symm.snd.apply i
  have f (i) := (d.fst.loK).symm.snd.apply i
  let z (i) := (T ⊓ x' i) ⊔ I.lo
  refine le_trans (Cut.gap_mono (Y := raw z y) le_rfl (Finset.sup_le ?_)) ?_
  · intro i hi
    change z i ⊗ᵤ y i ≤ _
    unfold z
    rw [Cut.sup_tensor (b.has (hy i)) (e i).symm (f i).symm]
    exact sup_le_sup (Finset.le_sup (f := fun i => (T ⊓ x' i) ⊗ᵤ y i) hi)
      ((Cut.tensor_mono le_rfl (hy i).2).trans le_sup_left)
  · apply le_trans (Cut.gap_finset_sup ..)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have g := ((d.snd.apply i).symm.snd.apply i).symm
    unfold z
    rw [Cut.gap_tensor (b.has (hy i)) g ((e i).symm.supK (f i).symm)]
    exact mul_le_mul (per (hx i) (x' i) T) (Cut.rk_mono' (hy i).2)
      (y i).rk_nonneg (add_nonneg (Cut.gap_nonneg ..) (Cut.gap_nonneg ..))

include ht ht' hx hy b d d' dt in
/-- Compare amounts after restricting to T. If T fills the first interval modulo
its denominator, then only slot and denominator gaps inside T are charged. -/
theorem stencil_compare :
    I.stencilSize J x y - I'.stencilSize J x' y ≤
     ((T ⊓ I'.lo).gap (T ⊓ I.lo) +
        ∑ i, (I.hi.gap (T ⊔ I.lo) + (T ⊓ x i).gap (T ⊓ x' i))) * J.hi.rk := by
  rw [size_eq, size_eq, sub_le_iff_le_add', add_mul, ← add_assoc]
  exact (step ..).trans ((add_le_add (first hx hy b d d' dt)
    (second ht ht' hy b d d' dt)).trans (add_comm ..).le)

end

theorem stencil_borrow {K : Ivl S} (hx : ∀ i, I.Has (x i)) (hy : ∀ i, J.Has (y i))
    (b : J.Bare) (c : K.Bare)
    (d : Apart (I, x) (J, y)) (f : Apart K (I, x)) (g : Apart K (J, y)) :
    (I ⊗ᵥ K).stencilSize J (fun i => I.cyl K (x i)) y =
      I.stencilSize J x y * K.rk := by
  have tens := tensor_right_comm b c d.fst.symm.fst.symm f.fst.symm g.fst.symm
  have sep := f.fst.tensorI g.fst
  let z i := I.rect J (x i) (y i)
  let w i := (I ⊗ᵥ K).rect J (I.cyl K (x i)) (y i)
  have step (s : Finset κ) : Apart K ((I ⊗ᵥ J).lo ⊔ s.sup z) ∧
      (I ⊗ᵥ J).cyl K ((I ⊗ᵥ J).lo ⊔ s.sup z) = (I ⊗ᵥ K ⊗ᵥ J).lo ⊔ s.sup w := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, sup_bot_eq, cyl_lo, tens, Finset.sup_empty, sup_bot_eq]
      exact ⟨sep.loK, rfl⟩
    | @insert i s _ ih =>
      have xi := f.snd.apply i
      have yi := g.snd.apply i
      have a : Apart K (z i) := f.fst.rectK g.fst xi yi
      have zj : (I ⊗ᵥ J).cyl K (z i) = w i := by
        have dy := (d.fst.prod (d.snd.apply i)).symm
        have ef := (f.fst.prod xi).symm
        have eg := (g.fst.prod yi).symm
        exact rect_right_comm (hx i) (hy i) K.has_hi b c
          (dy.fst.prod (dy.snd.apply i)).symm (ef.prod ef.hiK) (eg.prod eg.hiK)
      rw [Finset.sup_insert, sup_left_comm _ (z i), cyl_sup _ c a ih.1, zj, ih.2,
        Finset.sup_insert, sup_left_comm (w i)]
      exact ⟨a.supK ih.1, rfl⟩
  obtain ⟨ad, eq⟩ := step Finset.univ
  unfold stencilSize
  rw [← size_cyl (has_stencil hx hy) c sep ad, tens]
  exact congrArg _ eq.symm

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
