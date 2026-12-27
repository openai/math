module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PilotPrelim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Attain

/-! # Removing preliminary charges -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {p : Nat.Primes} {I : Type} {r : Crossing I} {E : Cut Seam} {P Q : Cut Pole}

lemma cash (hc : E.val.Compact) (hf : r.o.Margin E.val r.cx r.cy)
    (hw : r.A.Elastic p) (h : DiskPays p r.A.coeff E.val P.val)
    (t : NNReal) (ht : 0 < t) :
    r.Paid E (SBase.ordPin p r.x P + SBase.ordPin p r.y Q + physPin p r.x t) := by
  obtain ⟨m,b,hb,hm,htk,hP⟩ := h
  have hF := diskCharge_nonneg p m (r.A.coeff.localRep p).fee_nonneg hb
  refine ⟨r.ne,hc,⟨hw,hf⟩,⟨⟨_,hF⟩ + t,?_,?_⟩⟩
  · exact (r.job p).paid_of_strict hm hb htk (lt_add_of_pos_right _ ht)
  · rw [map_add]
    exact add_le_add
      ((SBase.physPin_le_ordPin p r.x (P := P) (b := ⟨_,hF⟩) hP).trans le_self_add) le_rfl

variable {R : Realization} [R.World] [Finite I] [LinearOrder I]

public lemma pilot (S : Sense R p I) (r : Crossing I) (bg : Option (Wrd I))
    (hc : E.val.Compact) (hf : r.o.Margin E.val r.cx r.cy)
    (hw : r.A.Elastic p) (hp : SharpPays p r.A.coeff E.val P.val Q.val)
    (hd : DiskPays p r.A.coeff E.val P.val) :
    ∃ g : S.Crew r bg E (SBase.ordPin p r.x P + SBase.ordPin p r.y Q), Pilots g := by
  let d := SBase.ordPin p r.x P + SBase.ordPin p r.y Q
  obtain ⟨m,n,f,hf'⟩ := S.pilot_prelim r bg hc hw hp
  have path t ht := hf'.lower_both hc le_self_add (cash hc hf hw hd t ht)
  have align t : (STw.plainCut (d + physPin p r.x t)).val ≤
      (STw.plainCut d).val + (STw.width p r.x t).val := by
    rw [map_add]
    exact le_rfl
  have reg (x) (t) : QSlot.Regular (S.X x) (STw.width p r.x t :: r.seam p E) := by
    rw [← ordPin_duration]
    exact S.regular_channel r.ne hc List.mem_cons_self _ x
  obtain ⟨g,a,ha,hg⟩ := path 1 zero_lt_one
  have vanish := S.window_zero r.x [seamCut r.x r.y E]
    ((reg _ 1).tail) (reg _) _ (g.relax (align 1)) (fun t ht _ => by
      obtain ⟨g',b,hb,hg'⟩ := path t ht
      have bright := S.bright_seam r hc (r.Y.onRight bg)
      exact ⟨g'.relax (align t), ((hg'.relax _).relax _).unique (hg.relax _)
        (bright _ hb) (bright _ ha)⟩)
  obtain ⟨k,hk⟩ := Sat.refines_of_vanish (reg (r.Y.onRight bg) 1).head (align 1) vanish
  have fog : STw.Fog (STw.width p r.x 1) := by
    rw [← ordPin_duration]
    exact .pin ..
  exact ⟨k,(hf'.of_refines ha hg).of_refines fog hk⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
