module
public import OAI.NumberTheory.EllipticRank.Oracle.Base
public import OAI.NumberTheory.RankCircuits.NSA.REval

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-! ## Averaging readers -/

open HMeasure hiding eval

variable {S : Site} {full : Prop} (ω : Observer full)
variable {G : Scale} {I : Obj} (μ : HMeasure I) (r : I ⟶ᵢ Read)

@[internal] def blend : Read := ★(fun w => μ.eval (fun i => r i w))

@[simp] theorem blend_apply (w : Worlds) :
    blend μ r w = heval μ (fun i => r i w) := by
  standardize; rfl

variable [SlimSupport μ]

/-- Oracle commutes with internal integration (slim supports). -/
@[simp] theorem Observer.eval_blend :
    ω.eval (blend μ r) = heval μ (fun i => ω.eval (r i)) := by
  have := SlimSupport.test (μ := μ)
  obtain ⟨s,rfl'⟩ : IsInternal (fun x : SupportObj μ => r (ival x)) := by is_internal
  obtain ⟨σ,e,h⟩ := ((ω.see (blend μ r)).and (ω.seeAll s)).exists
  rw [← rfl'] at h
  have e' : heval μ (fun i => ω.eval (r i)) = heval μ (fun i => applyForm σ (r i)) := by
    refine heval_congr _ (by legal) (by legal) (fun i hi => ?_)
    simpa using h (isub i (HFinset.mem_pred.mpr hi))
  rw [e,e']
  standardize
  have e : (fun w => μ.eval (fun i => r i w)) =
      ∑ i ∈ μ.supp, μ.weight i • r i := by
    funext w
    rw [μ.eval_eq, Finset.sum_apply]
    rfl
  rw [e, map_sum, μ.eval_eq]
  exact Finset.sum_congr rfl fun i _ => σ.map_smul _ _

theorem safe_blend [G.ModMass μ] (h : ∀ i ∈ supp μ, Safe S G (r i)) :
    Safe S G (blend μ r) where
  guard l ω hw := by
    rw [Observer.eval_blend]
    rcases heval_bounds μ (f:=fun i => ω.eval (r i)) (by legal) with b|⟨pos,i,hi,j,hj,b⟩
    · trop only [b,l]
    · trop only [pos,b, (h i hi).guard l ω hw, (h j hj).guard l ω hw, l, G.mod_mass μ]
  const n w := by
    rw [Observer.eval_blend, blend_apply]
    exact heval_congr _ (by legal) (by legal) fun i hi => (h i hi).const n w

/-! ### Averaging menus -/

@[internal] def mix (m : I ⟶ᵢ Menu) : Menu :=
  opack (fun s => truthData (∃ r : I ⟶ᵢ Read,
    (∀ i ∈ supp μ, r i ∈ m i) ∧ blend μ r = s))

omit [SlimSupport μ] in
theorem mem_mix {m : I ⟶ᵢ Menu} {s : Read} :
    s ∈ mix μ m ↔ ∃ r : I ⟶ᵢ Read, (∀ i ∈ supp μ, r i ∈ m i) ∧ blend μ r = s := by
  standardize; rfl

variable {m : I ⟶ᵢ Menu} {x : I → G.R}

/-- Simultaneous attainment on the (slim) support. -/
theorem attain_supp (o : ∀ i ∈ supp μ, Offers S (m i) (x i)) :
    ∃ p : I ⟶ᵢ Read, ∀ i ∈ supp μ, p i ∈ m i ∧ master.eval (p i) =ₐ[G.v] (x i).val := by
  have := SlimSupport.test (μ := μ)
  obtain ⟨n,en⟩ : IsInternal (fun j : SupportObj μ => m (ival j)) := by is_internal
  obtain ⟨s,hs⟩ := select (S:=S) n (fun j => by
    rw [← en]
    exact (o _ (HFinset.mem_pred.mp (ival_mem j))).viable)
  rw [← en] at hs
  refine ⟨icomp s m,fun i hi => ?_⟩
  have w : Winner G (m i) (s (m i)) := by
    simpa using hs (isub i (HFinset.mem_pred.mpr hi))
  rw [icomp_apply]
  exact ⟨w.mem,w.attains (o i hi)⟩

theorem offers_mix [G.ModMass μ] (o : ∀ i ∈ supp μ, Offers S (m i) (x i)) :
    Offers S (mix μ m) (reval μ x) := by
  obtain ⟨p,hp⟩ := attain_supp μ o
  have e := reval_approx_on μ (g:=fun i => master.eval (p i)) (by legal)
    (fun i hi => (hp i hi).2)
  constructor
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (mem_mix μ).mp hs
    exact safe_blend _ _ (fun i hi => (o i hi).safe _ (hr i hi))
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (mem_mix μ).mp hs
    rw [Observer.eval_blend]
    refine AlmostLE.trans (heval_ale _ (G.mod_mass μ) (by legal) (by legal) ?_) e.le
    exact fun i hi => ((o i hi).le _ (hr i hi)).trans (hp i hi).2.symm.le
  · exact ⟨blend μ p, (mem_mix μ).mpr ⟨p,fun i hi => (hp i hi).1,rfl⟩,
      by rw [Observer.eval_blend]; exact e⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
