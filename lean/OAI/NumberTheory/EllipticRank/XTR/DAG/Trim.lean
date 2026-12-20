module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G H : Scale} {I S : NSA.Obj} [Testable I] [Testable S] [HFinite S] [Nonempty S]
open Classical

theorem typical {f : I → S → H.R} (lf : Legal f) (p : ∀ i s, 0 ≤ f i s)
    (gh : G ≤ H) (low : ∀ i, ravg (f i) ≤ₐ[H.res G.v] 0) :
    ∃ ok : I → S → Prop, Legal ok ∧ (∀ i s, ok i s → f i s ≤ₐ[H.res G.v] 0) ∧
      ∀ i, ravg (fun s => if ok i s then 0 else (1 : G.R)) = 0 := by
  obtain ⟨ε,pos,tiny⟩ := G.exists_tiny
  obtain ⟨g,lg,r⟩ := lf.approxRes2 (by legal)
  let z i s := max (g i s) 0
  have lz : Legal z := by legal
  have rz i s : z i s =ₐ[H.v] (f i s).val := by
    unfold z; rtrop only [r i s,p i s]
  let b i := hexpect (HDist.unif S) (z i)
  have b0 i : 0 ≤ b i := by
    unfold b; focus_sum; intro; exact le_max_right ..
  have tb i : G.Tiny (b i) := by
    have u : b i =ₐ[H.v] (ravg (f i)).val := reval_approx _ (by legal) (rz i)
    rtrop only [u,gh,b0 i,low i]
  let c i := hsqrt (b i + ε)
  have lb : Legal b := by legal
  have lc : Legal c := by legal
  have cp i : 0 < c i ∧ G.Tiny (c i) ∧ b i ≤ c i * c i := by
    unfold c; trop +ring only [b0 i,tb i,pos,tiny]
  let ok i s := z i s ≤ c i
  have lo : Legal ok := by legal
  refine ⟨ok,lo,fun i s h => ?_,fun i => ?_⟩
  · change z i s ≤ c i at h
    rtrop only [gh,h,rz i s,cp i]
  · let pr := hexpect (HDist.unif S) (fun s => if ok i s then 0 else 1)
    have pp : 0 ≤ pr := by unfold pr; focus_sum; intro; split; rfl; norm_num
    have le : c i * pr ≤ b i := by
      unfold pr b
      focus_sum
      intro s; split
      · rw [mul_zero]; exact le_max_right ..
      · next h => rw [mul_one]; exact (not_le.mp h).le
    have e : pr =ₐ[G.v] (ravg (fun s => if ok i s then 0 else (1 : G.R))).val :=
      reval_approx _ (by legal) (fun s => by split <;> rtrop)
    rtrop only [e,pp, (le_of_mul_le_mul_left (le.trans (cp i).2.2) (cp i).1), (cp i).2.1]

end OAI.NumberTheory.RankCircuits.XTR
