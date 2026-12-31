module

public import OAI.NumberTheory.Langlands.BlochKato.Warp.Weave.Shuttle
public import OAI.NumberTheory.Langlands.BlochKato.Warp.Rake
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.BlochKato.Section.FamSym.AxisSymmetry

/-!
# Arranging the weave on a product of flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open ArithmeticIntersections.Packet Section Section.Fam

section

variable {L : Type} [CompleteLattice L] [Ranked L]
variable [MulAction Sym L] [RankAction Sym L]

-- Same wire construction as BareProduct.fork; record also that the legs
-- send points along orbits. We spell this out here to avoid a change in
-- the much more widely depended-on BareProduct.
private lemma forking (h : BareProduct L)
    {s t : Set Wire} (hs : Local s) (ht : Local t) (hd : Disjoint s t) :
    ∃ p : IndepPair L L L,
      (∀ x, Supports s x → p.left x = x) ∧
      (∀ y, Supports t y → p.right y = y) ∧
      (∀ x, ∃ g : Sym, p.left x = g • x) ∧
      (∀ y, ∃ g : Sym, p.right y = g • y) := by
  obtain ⟨e,f,d,he,hf⟩ := exists_wire_split hs ht hd
  have fixed {u : Set Wire} {e : WireEmbedding}
      (hu : Local u) (fix : ∀ w ∈ u, e w = w) (x : L) (hx : Supports u x) :
      e.act x = x :=
    (e.act_eq hu hx (g := 1) (by simpa using fun w hw => (fix w hw).symm)).trans (one_smul _ _)
  refine ⟨⟨(h.wire e).toBoundedLatticeHom,(h.wire f).toBoundedLatticeHom,?_⟩,
    fixed hs he, fixed ht hf, fun x => e.exists_act_eq (h.supported x),
    fun y => f.exists_act_eq (h.supported y)⟩
  intro x y
  rw [h.rk_inf]
  · rw [(h.wire e).rk_apply, (h.wire f).rk_apply]
    simp only [BareProduct.wire, one_mul]
  · obtain ⟨u,hu,hx⟩ := h.supported x
    obtain ⟨v,hv,hy⟩ := h.supported y
    exact ⟨_,_,hu.image e, hv.image f, e.supports_act hu hx, f.supports_act hv hy,
      d.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)⟩

end

variable {D : DivSys} {F : Fam D} [Scene F]
  [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [PaintAPI] [Scope.SunAPI]
  [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
  {n m} {A : FlagChain F.Generic n} {B : FlagChain F.Generic m}

theorem arrange (hs : F.Swept) (p : BareProduct F.Generic)
    (a : ∀ j, F.Good (A.cut j)) (b : ∀ j, F.Good (B.cut j))
    (h : Apart A.cut B.cut) :
    ∃ I, ∀ i, Weave (F.free.axis i) I A B := by
  have call i := probe hs i a b h
  obtain ⟨s,t,hs',ht,hx,hy,hd⟩ := h
  obtain ⟨I,l,r,ml,mr⟩ := forking p hs' ht hd
  have moves (g : Sym) i x : F.free.axis i (g • x) = F.free.axis i x := by
    simpa using! (F.ren g).axis F.free i x
  refine ⟨I,fun i => ⟨p.one,call i,
    fun k => l _ fun g hg => congrFun (hx g hg) k,
    fun k => r _ fun g hg => congrFun (hy g hg) k,
    F.total_free i, F.free.axis_l2 i, fun k => finite (a k), fun k => finite (b k), ?_, ?_⟩⟩
  · intro x; obtain ⟨g,e⟩ := ml x; rw [e,moves]
  · intro x; obtain ⟨g,e⟩ := mr x; rw [e,moves]

end OAI.NumberTheory.Langlands.BlochKato.Warp
