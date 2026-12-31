module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt.RampReturn
public import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.EvalPullSigned

/-!
# Promotion to a marking

Pullback gives a negative ramp. On the standard study, the rank defect
vanishes on collars, hence throughout the pad by maximum principle.
Thus rank is harmonic also for other admissible studies, giving a mark.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open Arith Mixed Jensen BLine

private lemma harm_scaled {p : Nat.Primes} {a : Params p} (D : Chamber a)
    (δ c d : ℝ) :
    HarmOn (D.pad δ) (fun z => D.lift δ z * c / d) := by
  convert (D.harm_pad δ).const_mul (c / d) using 1
  ext z
  ring

variable {p : Nat.Primes} {B : Base} [Full B.R] [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [IsAlgClosed (C p)]
  {s : Spindle B.R} (hs : s.Valid B.pal Set.univ 1)
  {d : Flow B s} {T : PlaceTower} (hd : d.QuotLaw T p)
  {m : Marking B} (hm : m.JointAt p) (hQ : d.quotients T p ≤ m p)
  {e : (B.prime p).Eval} {S : Study (C p)} {U : Set (BLine (C p))}

variable (hl : (Study.line (C p)).Admissible)

namespace Belt.Allows

variable {a : Params p} {L : Belt p s} {ι : L.b.F →+* Cp p}
  (h : L.Allows T a e ι) {hx : 0 < L.X.rank} {D : Chamber a} {δ : ℝ}

include hs hm hQ h

lemma neg_ramp (hU : S.Domain U) (sub : U ⊆ D.pad δ) (reg : S.WRegOn U cpTeich) :
    SignedOn e.system U (m p e S U) .neg (fun z => L.ramp d e ι hx z (D.lift δ z)) := by
  have hq := Blade.q_pos hs h.fits.blade
  have hx' := hQ e S U _ (h.qplay_mem hs d hq hU sub reg)
  have hy := (((hm e hU).markOn hx').signed .neg).eval_pull (A := L.X.row hx) h.fits.sat
  exact hy.congr hU.isOpen (fun _ _ => (h.fits.act_eq_pull hq).symm)

end Belt.Allows

variable [HaveCanSpec] [EvalRank] [BoxBranchAPI] [Rack.NatTransferWorks.{0,0}]

namespace Belt.Allows

variable {a : Params p} {L : Belt p s} {ι : L.b.F →+* Cp p}
  (h : L.Allows T a e ι) {hx : 0 < L.X.rank} {D : Chamber a} {δ : ℝ}

include hs hm hQ h
include hd hl

lemma rank_ramp {z} (hδ : δ ∈ Set.Icc 0 a.margin) (hz : pt z ∈ D.pad δ) :
    rk (L.ramp d e ι hx z (D.lift δ z)) = D.lift δ z * L.b.mass / L.X.rank := by
  have hp : (Study.line (C p)).Domain (D.pad δ) :=
    ⟨hl, D.isOpen_pad δ, Set.subset_univ _⟩
  have hneg := h.neg_ramp (hx := hx) hs hm hQ hp (Set.Subset.refl _) (D.reg_pad δ)
  have hw := (harm_scaled D δ L.b.mass L.X.rank).wpshOn.add
    (hneg.neg_rank hp.isOpen (hm e hp))
  have hm' := D.pad_max hδ hw (fun y hy v hv hnear => by
    rw [(h.ramp_returns hs hd D hx).near_lift hδ.2 hy hv hnear,
      h.fits.rank_static hs e hx (D.k_allowed hv) (D.pad_pos hy).le, add_neg_cancel])
    z hz
  apply le_antisymm _ (sub_nonpos.mp hm')
  exact h.act_rank_le hs hd ⟨_, half_pos a.d_pos, thick (D.loose_pad hz)⟩ (D.pad_pos hz).le

lemma mark_ramp (hU : S.Domain U) (hδ : δ ∈ Set.Icc 0 a.margin)
    (sub : U ⊆ D.pad δ) (reg : S.WRegOn U cpTeich) :
    MarkOn e.system U (m p e S U) (fun z => L.ramp d e ι hx z (D.lift δ z)) := by
  apply (h.neg_ramp hs hm hQ hU sub reg).markOn
  apply ((harm_scaled D δ L.b.mass L.X.rank).mono sub).congr
  intro x hx'
  filter_upwards [x.tendsto_pt_cn.eventually (hU.isOpen.mem_nhds hx')] with z hz
  exact (h.rank_ramp hs hd hm hQ hl hδ (sub hz)).symm

end Belt.Allows

include hs hl

include hd in
lemma hasRamps_of : HasRamps d T p := by
  intro m hm' e S U hU
  have hm := hd.add m hm'
  have hQ : d.quotients T p ≤ (d.quotients T ⊔ m) p := le_sup_left
  apply (hm e hU).of_markOn hU.isOpen
  rintro A x (h|h)
  · cases h with
    | play h _ _ hδ sub reg => exact h.mark_ramp hs hd hm hQ hl hU hδ sub reg
  · exact (hm e hU).markOn (Or.inr h)

lemma hasRamps [Flow.QuotientsAPI] (hd : d.Good T) : HasRamps d T p := by
  intro m hm'
  exact hasRamps_of hs (Flow.quotLaw hs hd (hm'.mono le_sup_left)) hl m hm'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
