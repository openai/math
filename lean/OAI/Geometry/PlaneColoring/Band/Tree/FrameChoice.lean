module

public import OAI.Geometry.PlaneColoring.Band.Tree.Invariants

/-!
# Preferred frames for the context tree

Among all ways to view a node and meet the positive marks of a context
of the right type, choose a context maximal in preorder. A negative
answer (taking the left child in the tree) requires no evidence, so
this is automatically a leaf. And there can be no "flip" to positive
at such a choice, even in another frame, if earlier positive marks
are met: the right child would be larger than our context.

A context's marks remain satisfied on changing frame by K. This gives
the mark property of preferences in `Band.ContextTree`.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band

open Book Pipes
namespace Tree.Cert

variable {H : Cover} {s : Score H} {d : Tree} (c : Cert d)

def Accepts (d : Tree) (v : View s) (i : Ctx) : Prop :=
  d.valid i ∧ d.ty i = v.ty ∧ ∀ m, d.mark i m → d.Answer v m

def MaximalAt (d : Tree) (v : View s) (i : Ctx) : Prop :=
  ∀ j (w : View s), v.x = w.x → Accepts d w j → lo d j ≤ lo d i

include c

variable {v w : View s} {i j : Ctx}

lemma acceptsChild (h : Accepts d v i) (hi : Branch d i)
    (b : Bool) (hb : b → d.Answer v (d.child i b)) :
    Accepts d v (d.child i b) := by
  refine ⟨c.cvalid hi b, (c.cty hi b).symm.trans h.2.1, fun m hm => ?_⟩
  rcases c.mark_child hi hm with hu | ⟨he,rfl⟩
  · exact h.2.2 m hu
  · exact hb he

lemma leaf_maximal (h : Accepts d v i) (hm : MaximalAt d v i) : d.leaf i := by
  by_contra hn
  have hb : Branch d i := ⟨h.1,hn⟩
  exact (c.bounds hb false).1.not_ge (hm _ _ rfl (c.acceptsChild h hb false (by simp)))

lemma exists_maximal (x : Set.range (View.x (s := s))) :
    ∃ v : View s, ∃ i, v.x = x ∧ Accepts d v i ∧ MaximalAt d v i := by
  let A := {i | ∃ w : View s, w.x = x ∧ Accepts d w i}
  have hA : A.Nonempty := by
    obtain ⟨w, hw⟩ := x.property
    refine ⟨d.root w.ty, w, hw, (c.root _).1, (c.root _).2.1, fun m hm => ?_⟩
    exact (c.mark_root _ hm).elim
  have : Finite Ctx :=
    Finite.of_injective BitVec.toFin fun _ _ => BitVec.toFin_inj.mp
  obtain ⟨i,⟨v,hv,h⟩,hm⟩ := Set.exists_max_image A (lo d) A.toFinite hA
  exact ⟨v,i,hv,h, fun j w he hw => hm j ⟨w,he.symm.trans hv,hw⟩⟩

lemma isLeft (h : d.valid i) (hn : d.no i) :
    ∃ k, Branch d k ∧ i = d.child k false := by
  obtain ⟨hn,hp⟩ := no_iff.mp hn
  rcases c.cases h with ⟨t,rfl⟩ | ⟨k,b,hb,rfl⟩
  · exact (hp (c.root_props t).1).elim
  cases b
  · exact ⟨k,hb,rfl⟩
  · exact (hn (c.active hb true)).elim

lemma flip [Sound] (h : Accepts d v i) (hm : MaximalAt d v i)
    (he : v.x = w.x) (ha : d.anc j i) (hn : d.no j) (hw : d.Answer w j) :
    ∃ m, d.mark (d.prior j) m ∧ ¬ d.Answer w m := by
  obtain ⟨k,hb,rfl⟩ := c.isLeft (anc_iff.mp ha).1.1 hn
  unfold prior
  rw [c.parent hb]
  by_contra! hok
  have ht : d.ty k = w.ty := by
    rw [c.cty hb false, c.ancTy ha, h.2.1]
    exact v.ty_eq w he
  have hk : Accepts d w k :=
    ⟨hb.1, ht, fun m hkm => hok m ((c.keep hb.1).2 m hkm)⟩
  have hr : d.Answer w (d.child k true) := by
    obtain ⟨h1,h2⟩ := (c.children k hb.1 hb.2).2.2
    unfold Answer hit at hw ⊢
    rwa [h1,h2] at hw
  have := hm _ _ he (c.acceptsChild hk hb true (fun _ => hr))
  rw [(c.split hb).2.1] at this
  exact Nat.not_lt_of_ge (anc_iff.mp ha).2.2 this

lemma transport [Sound] [Census s] (h : Accepts d v i) (he : v.x = w.x)
    (ha : d.anc j i) (hk : d.K j (v.delta w)) {m} (hm : d.mark j m) :
    d.Answer w m := by
  obtain ⟨hm,hj⟩ := mark_iff.mp hm
  have hi := c.ancTrans hj ha
  have ht := (c.ancTy hi).trans h.2.1
  have hit (a : Ang) (ha : d.hit m (v.pipe a)) : d.hit m (w.pipe a) := by
    rw [← v.pipe_delta w he]
    exact c.hitK (anc_iff.mp hj).1.1 hm (c.ancK hj hk) ha (by rw [View.pipe_ty, ht])
  obtain ⟨a,b,ha,hb,hne⟩ := h.2.2 m (mark_iff.mpr ⟨hm,hi⟩)
  exact ⟨a,b,hit a ha,hit b hb,hne⟩

theorem preference (s : Score H) [Sound] [Census s] :
    ∃ p : PreferredFrames d s, p.Optimal := by
  choose v i h using c.exists_maximal (s := s)
  let x : View s → Set.range (View.x (s := s)) := fun w => ⟨w.x,w,rfl⟩
  let p : PreferredFrames d s := {
    view w := v (x w)
    ctx w := i (x w)
    view_x w := (h (x w)).1
    view_eq e := congrArg v (Subtype.ext e)
    ctx_eq e := congrArg i (Subtype.ext e)
    valid w := (h (x w)).2.1.1
    leaf w := c.leaf_maximal (h (x w)).2.1 (h (x w)).2.2
    ty w := (h (x w)).2.1.2.1.trans (View.ty_eq _ w (h (x w)).1)
    mark_spec {w} _ _ ha hk hm := c.transport (h (x w)).2.1 (h (x w)).1 ha hk hm
  }
  refine ⟨p, ⟨?_⟩⟩
  intro w j ha hn hw
  exact c.flip (h (x w)).2.1 (h (x w)).2.2 (h (x w)).1 ha hn hw

end Tree.Cert
end OAI.Geometry.PlaneColoring.Band
