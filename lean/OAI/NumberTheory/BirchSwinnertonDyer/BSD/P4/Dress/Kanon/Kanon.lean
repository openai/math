module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Covers.Covers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TieStep

/-!
# Global peel from a minimal sighting

We choose each coordinate comparison on a minimal singleton window.
Its triple sighting formula then holds for every sighting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress
open Log _root_.CategoryTheory CategoryTheory WX

variable {C : Context} {X Y Z : Dress C}

namespace Kanon

/-- Specification: tight, supported, tied by every integral singleton sighting. -/
structure Global (K : Knot X.raw Y.raw Z.raw) : Prop where
  tight : K.Tight
  over : K.Over (C.inBlock (X.support ∪ Y.support ∪ Z.support))
  singleton {W : WX C} {L M : W.Limb} {x : L.wx.Box} {y : M.wx.Box} {z : W.Box} {i : W.α}
    (one : Subsingleton W.α)
    (hx : x.Sees i X) (hy : y.Sees i Y) (hz : z.Sees i Z)
    (b : L.PeelBox M x y z) : b.Ties hx hy hz K

lemma exists_global (h : Peel X Y Z) : ∃ K, Global (X := X) (Y := Y) (Z := Z) K := by
  let blk := (h.x.block.union h.y.block).union h.z.block
  let W := WX.basis blk
  have c := covers_basis blk
  have cx : W.Covers X.support () := c.mono (by exact fun _ p => .inl (.inl p))
  have cy : W.Covers Y.support () := c.mono (by exact fun _ p => .inl (.inr p))
  obtain ⟨x,hx⟩ := h.x.exists_sees cx.covers
  obtain ⟨y,hy⟩ := h.y.exists_sees cy.covers
  obtain ⟨z,hz⟩ := h.z.exists_sees (c.mono Set.subset_union_right)
  have b : cx.limb.PeelBox cy.limb x y z :=
    .of_peel hx hy hz c.one (cx.apart cy h.disjoint) h
  obtain ⟨K,k,tk,o⟩ := b.exists_ties c.one hx hy hz
  rw [support_basis] at o
  refine ⟨K, tk, o, ?_⟩
  intro V L M x' y' z' i one hx' hy' hz' b'
  have larger : V.Covers (X.support ∪ Y.support ∪ Z.support) i :=
    ⟨one,Set.union_subset (Set.union_subset
      (hx'.subset.trans (L.step.subset i))
      (hy'.subset.trans (M.step.subset i))) hz'.subset⟩
  let s : W.Step V := larger.basis.step
  let l : s.Link cx.limb L := cx.link s ⟨one,hx'.subset⟩
  let m : s.Link cy.limb M := cy.link s ⟨one,hy'.subset⟩
  exact k.forward l m one c.one tk

/-- Canonical peel. -/
def knot (X Y Z : Dress C) : Knot X.raw Y.raw Z.raw := by
  classical
  exact if h : Peel X Y Z then (exists_global h).choose else ⟨0,0⟩

lemma global (h : Peel X Y Z) : Global (knot X Y Z) := by
  rw [knot,dite_eq_left h]
  exact (exists_global h).choose_spec

variable {g : Glass C.R} {W : WX C} {L M : W.Limb}
variable {x : L.wx.Box} {y : M.wx.Box} {z : W.Box} {i : W.α}
variable (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (hz : z.SeesG g i Z)
variable (b : L.PeelBox M x y z)

lemma singleton (one : Subsingleton W.α) :
    b.Ties hx hy hz ((knot X Y Z).push g.f) := by
  have k := global (b.peel hx hy hz)
  have x₀ := hx.valid.sees (W := L.wx) X ⟨one,hx.subset⟩ hx.addr
  have y₀ := hy.valid.sees (W := M.wx) Y ⟨one,hy.subset⟩ hy.addr
  have z₀ := hz.valid.sees Z ⟨one,hz.subset⟩ hz.addr
  exact (k.singleton one x₀ y₀ z₀ b).more one k.tight g

lemma ties : b.Ties hx hy hz ((knot X Y Z).push g.f) := by
  let s := W.spotStep i
  have one := (W.covers_spot i).one
  have cx : (s.lift L).wx.Covers X.support () := ⟨one,hx.subset⟩
  have cy : (s.lift M).wx.Covers Y.support () := ⟨one,hy.subset⟩
  have cz : (W.spot i).Covers Z.support () := ⟨one,hz.subset⟩
  obtain ⟨x',hx'⟩ := hx.valid.exists_sees cx
  obtain ⟨y',hy'⟩ := hy.valid.exists_sees cy
  obtain ⟨z',hz'⟩ := hz.valid.exists_sees cz
  have b' : (s.lift L).PeelBox (s.lift M) x' y' z' :=
    .of_peel hx' hy' hz' one (s.apart_lift b.apart) (b.peel hx hy hz)
  exact (singleton (hx'.push g) (hy'.push g) (hz'.push g) b' one).backward
    (s.link L) (s.link M) one

lemma clear (hx : x.Sees i X) (hy : y.Sees i Y) (hz : z.Sees i Z)
    (b : L.PeelBox M x y z) :
    b.Ties hx hy hz (knot X Y Z) :=
  ties hx hy hz b

end Kanon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress
