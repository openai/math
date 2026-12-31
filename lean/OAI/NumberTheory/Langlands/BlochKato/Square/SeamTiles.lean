module

public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamRaw
public import OAI.NumberTheory.Langlands.BlochKato.Square.Prism
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Binary band tiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

/-- Bound rectangles on a join from testing on generators, all apart
from the second party. -/
theorem rect_le_of {S : Space} {I J : Ivl S} {X Y Z : Cut S}
    (hx : I.Has X) (hy : J.Has Y) (b : J.Bare) (d : Apart (J,Y) (I,X))
    (hz : (I ⊗ᵥ J).lo ≤ Z) (gen : ∀ c : Cut S, I.lo ≤ c →
      (∀ x, I.Has x → x ≤ X → Apart (J,Y) x → I.rect J x Y ≤ Z → x ≤ c) → X ≤ c) :
    I.rect J X Y ≤ Z := by
  let G := {x // I.Has x ∧ x ≤ X ∧ Apart (J,Y) x ∧ I.rect J x Y ≤ Z}
  let u : G → Cut S := Subtype.val
  have lo : I.rect J I.lo Y ≤ Z := by rwa [Ivl.rect_lo_left I hy]
  let g : G := ⟨_,I.has_lo,hx.1,d.fst.loK,lo⟩
  have : Nonempty G := ⟨g⟩
  have : IsDirectedOrder G := by
    constructor
    rintro ⟨x,hx,lx,dx,bx⟩ ⟨y,hy',ly,dy,by'⟩
    have bY := Cut.In.of_le b hy.2
    exact ⟨⟨x ⊔ y,hx.sup hy',sup_le lx ly,dx.supK dy,by
      rw [Ivl.rect_sup_left _ _ bY dx.symm.snd.symm dy.symm.snd.symm]; exact sup_le bx by'⟩,
      le_sup_left (a := x) (b := y),le_sup_right (a := x) (b := y)⟩

  have hc : IsLUB (Set.range u) X := by
    constructor
    · rintro _ ⟨x,rfl⟩; exact x.2.2.1
    · intro c hc
      exact gen c (hc ⟨g,rfl⟩) (fun x a l d b => hc ⟨⟨x,a,l,d,b⟩,rfl⟩)
  have ht := Cut.tendsto_span_mono hc.bddAbove (fun _ _ h => h)
  rw [Cut.span_eq hc] at ht
  have ht' : Tendsto (fun i => I.rect J (u i) Y) atTop (𝓝 (I.rect J X Y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    convert (tendsto_iff_dist_tendsto_zero.mp ht).mul_const (J.size Y) using 1
    · funext i
      rw [Cut.dist_of_le (Ivl.rect_mono I J i.2.2.1 le_rfl), Cut.dist_of_le i.2.2.1]
      have h₁ := Ivl.size_rect hx hy b d
      have h₂ := Ivl.size_rect i.2.1 hy b (d.fst.prod i.2.2.2.1)
      unfold Ivl.size at *
      dsimp [u] at *
      linear_combination h₁ - h₂
    · simp
  exact le_of_tendsto' ht' (fun i => i.2.2.2.2)


variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {P Q : Post G ι}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem apart_axes (d : Apart P Q) :
    Apart (P.h,Q.h) (P.v,Q.v) :=
  have pv : Apart P.v (P.h,Q.h) :=
    (Chart.apart_iff.mpr (P.wire_ne true)).prod (((d.symm.getP true).symm).getP false)
  have qv : Apart Q.v (P.h,Q.h) :=
    ((d.getP true).symm.getP false).prod (Chart.apart_iff.mpr (Q.wire_ne true))
  pv.symm.prod qv.symm

variable {A : Slots G ι S} (h : A.Seams)
include h

section

variable {α : Type*} [MulAction Sym α] {x : α} {p q : Chart G ι}

theorem apart_obj_slot (d : Apart x p) (X) : Apart x (A.obj p,A.slot p X) :=
  (h.mobile.apart_obj d).prod (h.mobile.apart_slot d X)

theorem apart_box_tri (d : Apart x (p,q)) (f) : Apart x (A.box p q,A.tri p q f) :=
  (d.fst.box h.mobile d.snd).prod (d.fst.tri h.mobile d.snd f)

private theorem apart_tile (d : Apart x (p,q)) (i s t) : Apart x (A.tile p q i s t) :=
  d.map (fun z => A.tile z.1 z.2 i s t) (fun g => (h.mobile.smul_tile g ..).symm)

end

theorem rect_tri_le_of {p q : Chart G ι} {f} {J : Ivl S} {Y Z : Cut S}
    (hy : J.Has Y) (b : J.Bare) (d : Apart (J,Y) (p,q))
    (hz : (A.box p q ⊗ᵥ J).lo ≤ Z)
    (ht : ∀ i s t, Test f s t → (A.box p q).rect J (A.tile p q i s t) Y ≤ Z) :
    (A.box p q).rect J (A.tri p q f) Y ≤ Z := by
  refine rect_le_of (A.has_tri ..) hy b (apart_box_tri h d f) hz (fun c hc test => ?_)
  rw [A.tri_le]
  exact ⟨hc, fun i s t he => test _ (A.has_tile ..) (A.tile_le_tri _ _ _ he)
    (apart_tile h d i s t) (ht i s t he)⟩

theorem rect_panels (d : Apart P Q) (X X' Y Y') :
    (P.box A).rect (Q.box A) (P.panel A false X X') (Q.panel A false Y Y') =
      (A.box P.h Q.h).rect (A.box P.v Q.v)
        (A.rect P.h Q.h X Y) (A.rect P.v Q.v X' Y') := by
  have aux {p q} (e : Apart p q) (x y) : Apart (A.obj p,A.slot p x) (A.obj q,A.slot q y) :=
    apart_obj_slot h (apart_obj_slot h e.symm x).symm y
  have e := apart_axes d
  exact Ivl.rect_exchange (h.mds.has_slot ..) (h.mds.has_slot ..) (h.mds.has_slot ..)
    (h.mds.has_slot ..) (A.bare_obj _) (A.bare_obj _) (A.bare_obj _)
    (aux e.fst.symm.fst.symm ..) (aux ((d.getP false).symm.getP false).symm ..)
    (aux ((d.getP true).symm.getP false).symm ..)
    (aux ((d.getP false).symm.getP true).symm ..)
    (aux ((d.getP true).symm.getP true).symm ..) (aux e.snd.symm.snd.symm ..)

/-- A matched panel. -/
abbrev Post.testPanel (P : Post G ι) (A : Slots G ι S)
    (e e' : ι) (s s' : Strip G) : Cut S :=
  P.panel A false (Finsupp.single e s.profile) (Finsupp.single e' s'.profile)

variable [T2Space G] [SecondCountableTopology G]
variable [ZoomGeometry] (d : Apart P Q)
include d

theorem rect_le_band (j e e') {s s' t t' : Strip G}
    (ht : Test ((lens G).f j) s t) (ht' : Test ((lens G).f j) s' t') :
    (P.box A).rect (Q.box A) (P.testPanel A e e' s s') (Q.testPanel A e e' t t') ≤
      band A P Q j := by
  unfold Post.testPanel
  rw [rect_panels h d]
  exact Ivl.rect_mono _ _ (A.tile_le_tri _ _ e ht) (A.tile_le_tri _ _ e' ht')

theorem band_le_of (j) {Z : Cut S} (hz : (P.box A ⊗ᵥ Q.box A).lo ≤ Z)
    (test : ∀ (e e' : ι) (s s' t t' : Strip G),
      Test ((lens G).f j) s t → Test ((lens G).f j) s' t' →
      (P.box A).rect (Q.box A) (P.testPanel A e e' s s') (Q.testPanel A e e' t t') ≤ Z) :
    band A P Q j ≤ Z := by

  have e := apart_axes d
  have b (p q) : (A.box p q).Bare := (A.bare_obj _).tensor (A.bare_obj _)
  rw [box_exchange h d] at hz
  apply rect_tri_le_of h (A.has_tri ..) (b ..) (apart_box_tri h e _).symm hz
  intro i s t ht
  rw [Ivl.rect_comm]
  rw [Ivl.tensor_comm] at hz
  apply rect_tri_le_of h (A.has_tile ..) (b ..)
    ((e.symm.fst.box h.mobile e.symm.snd).prod (apart_tile h e.symm ..)).symm hz
  intro i' s' t' ht'
  rw [Ivl.rect_comm]
  have a := test i i' s s' t t' ht ht'
  rw [Post.testPanel,Post.testPanel,rect_panels h d] at a
  exact a

theorem size_band (j) : (P.box A ⊗ᵥ Q.box A).size (band A P Q j) =
    (A.box P.h Q.h).size (A.tri P.h Q.h ((lens G).f j)) *
      (A.box P.v Q.v).size (A.tri P.v Q.v ((lens G).f j)) := by
  rw [box_exchange h d]
  exact Ivl.size_rect (A.has_tri ..) (A.has_tri ..) ((A.bare_obj _).tensor (A.bare_obj _))
    (apart_box_tri h (apart_box_tri h (apart_axes d) _).symm _)

theorem rk_bandObj (j) :
    (bandObj A P Q j).rk = (A.bandObj P.h Q.h j).rk * (A.bandObj P.v Q.v j).rk :=
  (has_band h d j).rk_sub.trans ((size_band h d j).trans
    (congrArg₂ _ (A.has_tri ..).rk_sub.symm (A.has_tri ..).rk_sub.symm))

end OAI.NumberTheory.Langlands.BlochKato.Square
