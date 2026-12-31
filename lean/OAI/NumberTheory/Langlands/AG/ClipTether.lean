module

public import OAI.NumberTheory.Langlands.AG.ECy.ClipPush
public import OAI.NumberTheory.Langlands.AG.Cup.Tether.TetherComp
import OAI.NumberTheory.Langlands.AG.Cup.Atom
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Selecting coefficients and top-degree transfers
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace Cup.Tether

open Langlands

variable {k : Type} [Field k] {O P X Y : Space k} {p : P ⟶ O} {f : Y ⟶ X}
  {x : X ⟶ O} {y : Y ⟶ P} {n m d : ℤ}

lemma Room.base (h : Room p d) (s : IsPullback y f p x) : Room f d where
  charted t := h.charted (t.paste_horiz s)
  dim t := h.dim (t.paste_horiz s)

lemma Room.source (h : Room f d) (hx : Charted X) : Charted Y :=
  h.charted (.id_horiz _) hx

lemma Room.source_dim (h : Room f d) (hx : Charted X) (dx : DimLE X n) (he : n - m = d) :
    DimLE Y m := by
  rw [show m = n - d by omega]
  exact h.dim (.id_horiz _) hx dx

variable [ChartDimAPI k]

lemma Room.top (h : Room f d) (hx : Charted X) (dx : DimLE X n) (he : n - m = d)
    {q : Y.Pt} (hq : HasDim q m) : HasDim (ptMap f q) n := by
  by_contra nv
  let v := ptMap f q
  have := hx.t0
  have ht : Slim (closure {v}) (n - 1) := by
    apply Slim.of_miss (by simpa using dx)
    intro w hw hd
    rw [sub_add_cancel] at hd
    have hl : v ≤ w := pt_le_iff.mpr hw
    exact nv ((hl.antisymm (top_min dx hd hl)).symm ▸ hd : HasDim v n)
  have s := pb.isPullback f (Atom.inc v)
  have hc := Atom.charted hx v
  have hr := Slim.range (h.charted s hc) (h.source hx)
    (h.dim s hc (ht.dim_red hx isClosed_closure)) (pb.fst ..)
  refine hr.miss (x := q) (by rwa [show n - 1 - d + 1 = m by omega]) ?_
  obtain ⟨a,ha⟩ := (range_red _).ge (subset_closure (Set.mem_singleton v))
  obtain ⟨b,hb,-⟩ := s.exists_pt q a ha.symm
  exact ⟨b,hb⟩

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]

open ECy

lemma Valid.clip_cap {α : Tether f} (ha : α.Valid d) (h : Room f d)
    (hx : Charted X) (dx : DimLE X n) (he : n - m = d)
    (s : Set X.Pt) (z : ECy X n) :
    clip (ptMap f ⁻¹' s) (α.cap m z) = α.cap m (clip s z) := by
  classical
  have hy := h.source hx
  have dy := h.source_dim hx dx he
  refine Atom.inductionOn hx dx z
    (P := fun a => clip (ptMap f ⁻¹' s) (α.cap m a) = α.cap m (clip s a)) ?_ ?_ ?_
  · rw [clip_zero hx dx, map_zero, clip_zero hy dy]
  · intro _ _ ha hb
    rw [clip_add hx dx, map_add, map_add, clip_add hy dy, ha, hb]
  intro q hq w
  let i := Atom.inc q
  have t := pb.isPullback f i
  have hz := Atom.charted hx q
  have dz := Atom.dim hx dx q
  have hi : PQPProper i := .of_closedImm hz hx (Atom.closed hx q)
  have hr := h.base t
  have hu := hr.source hz
  have du := hr.source_dim hz dz he
  have H (a) (hd : HasDim a n) : ptMap i a ∈ s ↔ q ∈ s := by
    have ad := (hz.hasDim_immersion hx (hx.red_immersion isClosed_closure.isLocallyClosed)
      _).mpr hd
    have hl : q ≤ ptMap i a := pt_le_iff.mpr ((range_red _).le ⟨_,rfl⟩)
    have := hx.t0
    rw [← hl.antisymm (top_min dx ad hl)]
  have H' (b) (hd : HasDim b m) :
      ptMap (pb.fst f i) b ∈ ptMap f ⁻¹' s ↔ q ∈ s := by
    rw [Set.mem_preimage, t.pt_comm]
    exact H _ (hr.top hz dz he hd)
  change clip _ (α.cap m (ECy.push i w)) = α.cap m (clip s (ECy.push i w))
  rw [clip_push hx hz hi dx dz, (ha.at_cap t hx hy hz hu).push dx dy dz du he hi,
    clip_push hy hu (hi.base t.flip) dy du,
    clip_ite hu du (ptMap (pb.fst f i) ⁻¹' ptMap f ⁻¹' s) (q ∈ s) H',
    clip_ite hz dz (ptMap i ⁻¹' s) (q ∈ s) H, (ha.at_cap t hx hy hz hu).push dx dy dz du he hi]
  split_ifs
  · rfl
  · simp only [map_zero]

lemma Valid.clip_app {α : Tether p} (ha : α.Valid d) (h : Room p d)
    (t : IsPullback y f p x) (hx : Charted X) (dx : DimLE X n) (he : n - m = d)
    (s : Set X.Pt) (z : ECy X n) :
    clip (ptMap f ⁻¹' s) (α.app t m z) = α.app t m (clip s z) := by
  rw [← cap_base]
  exact (ha.base t).clip_cap (h.base t) hx dx he s z

end Cup.Tether

namespace ECy

open Cup

variable {k : Type} [Field k] [ChartDimAPI k] [BM (Space k)] [Biv (Space k)]
  [ChartChow k] [ECyAPI k] {X Y : Space k} {f : Y ⟶ X} {n m : ℤ}

lemma clip_cap (hx : Charted X) (hf : PQPRep f)
    (h : Tether.Room f (n - m)) (dx : DimLE X n)
    {α : Op f} (ha : α.HasDegree (n - m))
    (s : Set X.Pt) (z : ECy X n) :
    clip (ptMap f ⁻¹' s) (cap α m z) = cap α m (clip s z) := by
  simpa only [Tether.cap_op] using
    (Tether.valid_op hf ha).clip_cap h hx dx rfl s z

end ECy
end OAI.NumberTheory.Langlands.AG
