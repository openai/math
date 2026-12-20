module
public import OAI.NumberTheory.EllipticRank.Oscillator.Share
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj}

theorem rank_parts (p q : X.End)
    (p2 : p*p=p) (q2 : q*q=q) (pq : p*q=0) (qp : q*p=0) :
    (p+q).rank = p.rank + q.rank := by
  have sup : (p+q).range = p.range ⊔ q.range := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro o y hy
      obtain ⟨x,rfl⟩ := mem_range.mp hy
      exact Sub.mem_sup.mpr ⟨_,p.apply_mem_range x,_,q.apply_mem_range x,(add_apply ..).symm⟩
    · intro o y hy
      obtain ⟨x,rfl⟩ := mem_range.mp hy
      exact mem_range.mpr ⟨p x, by rw [← mul_apply,add_mul,p2,qp,add_zero]⟩
    · intro o y hy
      obtain ⟨x,rfl⟩ := mem_range.mp hy
      exact mem_range.mpr ⟨q x, by rw [← mul_apply,add_mul,pq,q2,zero_add]⟩
  have inf : p.range ⊓ q.range = ⊥ := by
    apply le_bot_iff.mp
    intro o x hx
    obtain ⟨hx,hy⟩ := Sub.mem_inf.mp hx
    obtain ⟨a,rfl⟩ := mem_range.mp hx
    obtain ⟨b,h⟩ := mem_range.mp hy
    rw [Sub.mem_bot, ← p2, mul_apply, ← h, ← mul_apply, pq, zero_apply]
  unfold rank
  rw [sup, ← Sub.dim_inf_add_sup, inf, Sub.dim_bot, zero_add]

theorem rank_switch_le {p q : X.End} (h : ∃ f g : X.End, p = f * (q*g)) :
    p.rank ≤ q.rank := by
  obtain ⟨f,g,rfl⟩ := h
  have h : (f * (q*g)).range ≤ f.image q.range := by
    intro o x hx
    obtain ⟨y,rfl⟩ := mem_range.mp hx
    exact mem_image.mpr ⟨_,q.apply_mem_range (g y),by simp⟩
  exact (Sub.dim_mono h).trans (f.dim_image_le _)

theorem rank_id (X : C.Obj) : (1 : X.End).rank = X.dim := by
  have h : (1 : X.End).range = ⊤ := top_le_iff.mp fun _ x _ => mem_range.mpr ⟨x,one_apply _⟩
  rw [rank,h,Sub.dim_top]

open HFinset

/-- For such a legal, exchangeable orthogonal decomposition (given on all
internal subfamilies), each projection has rank exactly proportional
to its share. -/
theorem rank_uniform {I : NSA.Obj} [HFinite I] [Nonempty I]
    (p : HFinset I → X.End) (lp : Legal p)
    (all : p (univ I) = 1)
    (same : ∀ s, p s * p s = p s)
    (orth : ∀ s t, Separate s t → p s * p t = 0)
    (add : ∀ s t, Separate s t → p (s ∪ t) = p s + p t)
    (exchange : ∀ s t, card s = card t → ∃ f g : X.End, p s = f * (p t * g))
    (s : HFinset I) :
    (p s).rank = G.res (share s) * X.dim := by
  rw [← rank_id X, ← all]
  refine uniform (f := fun s => (p s).rank) (by legal) (B := X.dim) ?_ ?_ ?_ s
  · intro s; rw [abs_of_nonneg (p s).rank_nonneg]; exact rank_le_left _
  · intro s t h; exact le_antisymm (rank_switch_le (exchange _ _ h))
      (rank_switch_le (exchange _ _ h.symm))
  · intro s t h; rw [add _ _ h]
    exact rank_parts _ _ (same _) (same _) (orth _ _ h)
      (orth _ _ (by standardize with h; exact h.symm))

end OAI.NumberTheory.RankCircuits.HX.Hom
