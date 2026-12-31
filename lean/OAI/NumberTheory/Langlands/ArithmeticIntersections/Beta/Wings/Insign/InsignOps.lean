module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Insign
public import OAI.NumberTheory.Langlands.CellInterp
import OAI.NumberTheory.Langlands.CellRdist
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Positive and negative expressions on wings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Insign

open CategoryTheory.Langlands Geometry.Langlands Langlands

open Langlands.BLine Langlands.LForm Langlands.Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {Ω : Type} {b : Box K}
  {W : Wings b (FB.system C)} {s : Stage b Ω}
  {P Q : FG C} {A : LForm P} {B : LForm Q}
  {x : Ω → Cell A} {y : Ω → Cell B} {σ : Rack.Side}

lemma const (z : Cell A) : W.Insign s σ (fun _ => z) :=
  Sign.insign (plays_const _ (fun _ _ => CellSignedOn.const z))

lemma reframe (h : W.Insign s σ x) (e : IsoA P Q) :
    W.Insign s σ (fun i => Cell.reframe e (x i)) :=
  h.map₁ (fun _ _ t => t.reframe e) (Cell.isometry_reframe e).uniformContinuous 1 (by simp)

lemma rebase (h : W.Insign s σ x)
    {D : LForm P} (t : EBT.Same (Finish.mk A) (Finish.mk D)) :
    W.Insign s σ (fun i => EBT.Cell.rebase t (x i)) :=
  h.map₁ (fun _ _ u => u.rebase t) (EBT.Cell.isometry_rebase t).uniformContinuous 1 (by simp)

lemma sum (h : W.Insign s σ x) (k : W.Insign s σ y) :
    W.Insign s σ (fun i => Cell.sum (x i) (y i)) :=
  h.map₂ k (fun _ _ => CellSignedOn.sum) Cell.lip_sum.uniformContinuous 1
    (by simp [Cell.rdist_sum])

lemma tensor (h : W.Insign s σ x) (k : W.Insign s σ y) :
    W.Insign s σ (fun i => Cell.tensor (x i) (y i)) := by
  obtain ⟨c,_,hc⟩ := Cell.exists_rdist_tensor A B
  exact h.map₂ k (fun _ _ => CellSignedOn.tensor)
    Cell.lip_tensor.choose_spec.uniformContinuous c hc

lemma project (h : W.Insign s .pos x) {f : Mor P Q} (hf : f.Epic) :
    W.Insign s .pos (fun i => Cell.project hf (x i)) :=
  h.map₁ (fun _ _ u => u.project hf) (Cell.lip_project hf).uniformContinuous 1
    (by simp only [one_mul]; exact Cell.rdist_project hf)

lemma sup (h : W.Insign s .pos x) {z : Ω → Cell A} (k : W.Insign s .pos z) :
    W.Insign s .pos (fun i => x i ⊔ z i) :=
  h.map₂ k (fun _ _ => CellSignedOn.sup) BTMetric.lipschitz_sup.uniformContinuous 1
    (fun x y z w => by
      rw [one_mul]
      exact le_trans (le_add_of_nonneg_right (rdist_nonneg ..))
        (rdist_sup_add_rdist_inf ..))

lemma restrict (h : W.Insign s .neg x) {f : Mor Q P} (hf : f.Monic) :
    W.Insign s .neg (fun i => Cell.restrict hf (x i)) :=
  h.map₁ (fun _ _ u => u.restrict hf) (Cell.lip_restrict hf).uniformContinuous 1
    (by simp only [one_mul]; exact Cell.rdist_restrict hf)

lemma inf (h : W.Insign s .neg x) {z : Ω → Cell A} (k : W.Insign s .neg z) :
    W.Insign s .neg (fun i => x i ⊓ z i) :=
  h.map₂ k (fun _ _ => CellSignedOn.inf) BTMetric.lipschitz_inf.uniformContinuous 1
    (fun x y z w => by
      rw [one_mul]
      exact le_trans (le_add_of_nonneg_left (rdist_nonneg ..))
        (rdist_sup_add_rdist_inf ..))

variable [IsAlgClosed K]

lemma shift (h : W.Insign s σ x) {f} (hf : W.Prescription s f) :
    W.Insign s σ (fun i => BT.shift (x i) (f i)) :=
  h.map (t := fun i x => BT.shift x (f i))
    (fun h' => h'.map₂ hf.plays BTMetric.lipschitz_shift.uniformContinuous
      (fun _ _ u v => u.shift v))
    1 (fun _ _ x y => by simp)

variable [Rack.NatTransferWorks.{0,0}]

lemma segment [Rack.TransferAPI.{0,0}] {t : Ω → unitInterval}
    (ht : W.Prescription s (fun i => t i)) (a b : Cell A) :
    W.Insign s σ (fun i => interp a b (t i)) :=
  Sign.insign <| ht.unit.map
    (CompactSpace.uniformContinuous_of_continuous
      (f := fun t : unitInterval => interp a b t)
        (by
          by_cases thin : 0 < len (FG C) P
          · obtain ⟨_,⟨c⟩⟩ := A.exists_coord thin
            have := c.cat
            exact continuous_const.interp continuous_const continuous_subtype_val
          have := A.cell_subsingleton thin
          rw [Subsingleton.elim (fun t : unitInterval => interp a b t) (fun _ => a)]
          exact continuous_const))
    (fun _ _ hf => ((CellMarkOn.const a).interp (CellMarkOn.const b) hf
      (fun _ _ => Subtype.property _) (harmOn_const _)).signed _)

variable [CompleteSpace K]

lemma rank (h : W.Insign s .pos x) : W.Comparison s (fun i => rk (x i)) :=
  h.compare₁ (fun o g k => k.rank o g) BTMetric.lipschitz_rk.uniformContinuous
    (fun _ _ => abs_rk_sub_le_rdist ..)

lemma neg_rank (h : W.Insign s .neg x) : W.Comparison s (fun i => -rk (x i)) :=
  h.compare₁ (fun o g k => k.neg_rank o g) BTMetric.lipschitz_rk.uniformContinuous.neg
    (fun _ _ => by rw [dist_neg_neg]; exact abs_rk_sub_le_rdist ..)

lemma gap (h : W.Insign s .pos x) {z} (k : W.Insign s .neg z) :
    W.Comparison s (fun i => Langlands.gap (x i) (z i)) := by
  refine h.compare₂ k (fun o g t u => t.gap u o g) ?_ ?_
  · exact (BTMetric.lipschitz_rk.uniformContinuous.comp uniformContinuous_fst).sub
      (BTMetric.lipschitz_rk.uniformContinuous.comp BTMetric.lipschitz_inf.uniformContinuous)
  · have l (x y u v : Cell A) : Langlands.gap x u - Langlands.gap y v ≤ rdist x y + rdist u v := by
      rw [rdist_comm u v]
      linarith [gap_triangle x y u, gap_triangle y v u,
        gap_le_rdist x y, gap_le_rdist v u]
    rintro x y u v
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨l .., by rw [rdist_comm x, rdist_comm u]; exact l ..⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Insign
