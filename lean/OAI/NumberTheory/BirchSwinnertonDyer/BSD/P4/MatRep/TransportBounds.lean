module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FeeBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Finish


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.Common.Hodge Disk P3

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : LocalRep p ι)

lemma nonempty_boundSet : X.boundSet.Nonempty := by
  exact bound_proof X

lemma singleBound_fee : X.SingleBound X.fee := by
  rw [fee_eq]
  exact X.singleBound_inf X.nonempty_boundSet

variable {X} {h : EdgeProfile p} {o : Dir} {B C : MIso ι ι (Mer p)}
  {i j d : ℤ} {m : ℕ} {H : ℝ} {r : ℚ≥0}

namespace DRWeights
variable (hw : X.DRWeights 0 m) (hB : X.IsFrame i B) (hC : X.IsFrame j C)
    (hc : o.Covers h i j)
include hw hB hC hc

lemma exists_isClear_degree (hd : h.OnDegree d) (hr : X.fee * h.height d < r) :
    ∃ T, X.IsClear h o B C (h.x (AInf.zPow p r)) T :=
  X.singleBound_fee h o hw hB hC hc hd r (.inl hr)

lemma exists_isClear_cris (hd : h.OnDegree d) (hX : X.IsCris) :
    ∃ T, X.IsClear h o B C 1 T := by
  simpa only [AInf.zPow_zero, map_one] using
    X.singleBound_fee h o hw hB hC hc hd 0 (.inr hX)

lemma hasPoleBound_degree (hd : h.OnDegree d) (u v : ι) :
    h.HasPoleBound (X.fee * h.height d) (o.mat (X.transport h B C) u v) := by
  intro r hr
  obtain ⟨T,t⟩ := exists_isClear_degree hw hB hC hc hd hr
  exact ⟨T u v, congrArg (· u v) t.map⟩

lemma hasPoleBound (hH : ∀ d, h.height d ≤ H) (u v : ι) :
    h.HasPoleBound (h.mass + X.fee * H) (o.mat (X.transport h B C) u v) := by
  have hn := (h.height_nonneg 0).trans (hH 0)
  refine h.poleBound_degree _ (mul_nonneg X.fee_nonneg hn) _ fun d _ => ?_
  change (h.piece d).HasPoleBound _
    ((o.mat (X.transport h B C)).map (h.resL _ (h.piece_le d)) u v)
  rw [Dir.map_mat, resL_transport]
  have t := hasPoleBound_degree hw hB hC (hc.mono (h.piece_le d)) (h.piece_onDegree d) u v
  rw [EdgeProfile.height_piece] at t
  exact t.mono (mul_le_mul_of_nonneg_left (hH d) X.fee_nonneg)

lemma exists_isClear (hH : ∀ d, h.height d ≤ H) (hr : h.mass + X.fee * H < r) :
    ∃ T, X.IsClear h o B C (h.x (AInf.zPow p r)) T := by
  choose t ht using fun u v => hasPoleBound hw hB hC hc hH u v r hr
  exact ⟨Matrix.of t, Matrix.ext ht⟩

lemma transport_descends :
    (o.mat (X.transport h B C)).Descends (PComp.of p) := by
  obtain ⟨H,hH⟩ := h.finite_range.bddAbove
  refine Matrix.Descends.of_entry fun u v => (hasPoleBound hw hB hC hc (H := H) ?_ u v).punct
  exact fun d => h.height_le.mpr fun g _ => hH (Set.mem_range_self g)

end DRWeights
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
