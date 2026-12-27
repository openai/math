module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pour


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD
open Log P5 BSD.Bound

namespace P4.Ribbon
variable {I : Type} {u : I → ℝ} {C : Context} {X Y : I → Ribbon}
variable {z : I → Zone} {v : I → Place ℚ}

/-- Parallel activation estimate. -/
lemma actTests (hz : Zone.Small u z) : ActTests C u z := by
  exact actTests_pf hz

namespace Skinny
variable (hx : Skinny C u X) (hy : Skinny C u Y)
include hx hy

lemma subQ_restrict (hz : Zone.Small u z)
    (w : ∀ i, Restrict (X i) (Y i))
    (b : ∀ i, (X i).base = (Y i).base) :
    SubQ u (fun i => bandRes C (X i) (Y i) (z i)) :=
  (actTests hz).restrict hx hy w b

lemma restrict_deal (hz : Zone.Small u z)
    (w : ∀ i, Restrict (X i) (Y i))
    (b : ∀ i, (X i).base = (Y i).base) :
    Deal .subq u (fun i => bandRes C (X i) (Y i) (z i)) where
  affordable := hx.subQ_restrict hy hz w b
  ordinary := by
    have l := lin_padded u
    exact ordinary_iff_pad.mpr
      (((hx.comp Prod.fst).mono l).subQ_restrict ((hy.comp _).mono l)
        ((hz.comp _).mono l) (fun _ => w _) (fun _ => b _)).mild

lemma paid_restrict (hv : ExpLin u (fun i => (v i).size))
    (w : ∀ i, Restrict (X i) (Y i))
    (b : ∀ i, (X i).base = (Y i).base) :
    PaidRes .subq C u v X Y := by
  have p i := (w i).tight (hx.valid i) (hy.valid i) (v i)
  refine PaidBand.strict (hx.quickBand hv) (hy.quickBand hv)
    (fun i => (p i).strict) (fun {a d} ha hd => ?_)
  exact (hx.restrict_deal hy (z := fun i => ⟨v i,a i,d i⟩) ⟨hv,ha,hd⟩ w b).congr
    fun i => StrictLink.bandRes_eq _ (p i)


private lemma centers
    (hv : ExpLin u (fun i => (v i).size))
    (w : ∀ i, Switch (X i) (Y i))
    (b : ∀ i, (X i).base = (Y i).base)
    (live : ∀ i, (Y i).star.mask.Nonempty) :
    PaidRes .subq C u v X Y := by
  let s i := ({(X i).star.root} : Set ℝ) ∪ {(Y i).star.root}
  have small : BoundedCard s := (BoundedCard.ofSingle _).union (.ofSingle _)
  let G i := (X i).ghost (v i) (s i)
  have hg : Skinny C u G := hx.ghost _ _
  let A i := (Y i).reset (v i).spare (G i).width
  have e i : (G i).width = (X i).patchWidth (s i) := width_reset ..
  have wid i : (X i).width = (Y i).width := by funext; rw [width,width,b]
  have off i j (h : j ∉ (Y i).leaves) : (G i).width j = (Y i).width j := by
    rw [e,←wid]
    by_cases he : j = (Y i).star.root
    · exact patchWidth_mem _ _ (.inr he)
    exact patchWidth_off _ _ (fun m =>
      h ((Y i).mem_leaves.mpr ⟨(w i).star.1 ((X i).mem_leaves.mp m).1,he⟩))
  have ha : Skinny C u A := hy.reset (size_spare _ _) hg.nonneg hg.width_bound
    fun i j h => off _ _ (fun k => h ((Y i).mem_leaves.mp k).1)
  have base i : (G i).base = (A i).base := by
    funext j
    simp only [G,A,base_reset,base_keep,width_keep,width_reset,b,wid]

  let K i := (A i).keep (s i)
  have hk : Skinny C u K := ha.keep _
  have sk : Sparse K :=
    small.mono (fun i _ h => ((leaf_keep _ _).mp ((K i).mem_leaves.mp h)).2)
  have sw i : Switch (G i) (K i) :=
    let u := (w i).keep (s := s i) (live i) (.inl rfl) (.inr rfl)
    ⟨u.star,(base i).le,u.coeff⟩
  have keep i : Restrict (K i) (A i) := Restrict.keep ..
  have gk i := (sw i).link (hg.valid i) (hk.valid i)
  have ka i := (keep i).link (hk.valid i) (ha.valid i)
  have main : PaidRes .subq C u v G A :=
    PaidRes.trans
      ((hg.paid_sparse (ghost_sparse X v small) hk sk hv sw (small.mono
        (fun i j h => (h (congrFun (base i) j)).elim))).of_lin)
      (hk.paid_restrict ha hv keep (fun _ => rfl)) gk ka
  refine main.same fun i => ?_
  have r : Reset (Y i) (A i) (v i).spare := Reset.reset _ _ _ (off i)
  have l := (hx.valid i).ghost_coincide (v i) (s i)
  have j := r.symm.coincide (ha.valid i) (hy.valid i)
  refine l.strict.square j.strict ?_
  exact (((gk i).trans (ka i)).band_comp j.toLink _).trans
    (l.toLink.band_comp ((w i).link (hx.valid i) (hy.valid i)) _).symm

omit hx hy in
lemma switch_mono (hx : Skinny C u X) (hy : Skinny C u Y) {i}
    (w : (X i).star ≤ (Y i).star) (b : (X i).base ≤ (Y i).base) :
    Switch (X i) (Y i) :=
  ⟨w,b,by rw [hx.scalar,hy.scalar]; exact Wrd.Match.one⟩

/-- Subquadratic estimate for scalar restriction, even across
centers. No goodness assumption on the place. -/
lemma paidRes
    (hv : ExpLin u (fun i => (v i).size))
    (w : ∀ i, (X i).star ≤ (Y i).star)
    (b : ∀ i, (X i).base = (Y i).base) :
    PaidRes .subq C u v X Y :=
  hx.paid_live hy hv fun e live =>
    (hx.comp e).centers (hy.comp e) (hv.comp e) (fun _ => hx.switch_mono hy (w _) (b _).le)
      (fun _ => b _) live

end Skinny
end P4.Ribbon
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
