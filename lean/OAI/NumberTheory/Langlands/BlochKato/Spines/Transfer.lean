module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepRank
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Special
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex
public import OAI.NumberTheory.Langlands.CutObs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
import OAI.NumberTheory.Langlands.ArrayCost

/-!
# Magnifying rank-preserving specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

variable {S T : Space}

/-- Rank-preserving monotone, e.g. specialization. -/
structure Sp (s : Cut S → Cut T) : Prop where
  mono : Monotone s
  rank (X) : (s X).rk = X.rk

variable [Zoom] {k : ℕ}

/-- Joint zoom representatives linked by s. -/
def ZLink (s : Cut S → Cut T) (x : Cut (zoom S k)) (x' : Cut (zoom T k)) : Prop :=
  ∃ X, x.ZRep X ∧ x'.ZRep (s ∘ X)

namespace Sp

variable {s : Cut S → Cut T} (h : Sp s)
variable {x y : Cut (zoom S k)} {x' y' : Cut (zoom T k)}
include h

lemma rk (hx : ZLink s x x') : x'.rk = x.rk := by
  obtain ⟨X,hx,hx'⟩ := hx
  rw [hx'.rk, hx.rk]
  simp only [Function.comp_apply, h.rank]

lemma lift {X} (hx : x.ZRep X) : ∃ x' : Cut (zoom T k), x'.ZRep (s ∘ X) := by
  obtain ⟨c,hc⟩ := hx.bdd
  exact ⟨_, Cut.ZRep.of_bdd _ (c := s c) (hc.mono fun _ hj => h.mono hj)⟩

lemma le (hx : ZLink s x x') (hy : ZLink s y y') (hxy : x ≤ y) : x' ≤ y' := by
  obtain ⟨X,hx,hx'⟩ := hx
  obtain ⟨Y,hy,hy'⟩ := hy
  have hr := hx.inf hy
  rw [inf_of_le_left hxy] at hr
  obtain ⟨z,hz⟩ := h.lift hr
  have l : z ≤ x' := hz.le hx' (.of_forall fun _ => h.mono inf_le_left)
  have r : z ≤ y' := hz.le hy' (.of_forall fun _ => h.mono inf_le_right)
  have rz : z.rk = x.rk := h.rk ⟨_, hr, hz⟩
  have rz' : x'.rk = x.rk := h.rk ⟨_, hx, hx'⟩
  rwa [← Cut.eq_of_le_of_rk_ge l (rz'.trans rz.symm).le]

lemma le_iff (si : ∀ X Y, s (X ⊓ Y) = s X ⊓ s Y)
    (hx : ZLink s x x') (hy : ZLink s y y') : x' ≤ y' ↔ x ≤ y := by
  refine ⟨fun hxy => ?_, h.le hx hy⟩
  have hi : ZLink s (x ⊓ y) (x' ⊓ y') := by
    obtain ⟨X,hx,hx'⟩ := hx
    obtain ⟨Y,hy,hy'⟩ := hy
    exact ⟨_, hx.inf hy, (hx'.inf hy').congr (.of_forall fun _ => (si ..).symm)⟩
  apply inf_eq_left.mp
  refine Cut.eq_of_le_of_rk_ge inf_le_left ?_
  rw [← h.rk hx, ← h.rk hi, inf_of_le_left hxy]

end Sp
end OAI.NumberTheory.Langlands.BlochKato.Spines

end

end

/-!
# Specialization through magnified face tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T : Space}

/-- Hypotheses on a (not necessarily exact) specialization to a target
scene. Slot restriction is baked in on both sides. -/
structure Transfer (A : Slots G ι S) (B : Slots G ι T) (s : Cut S → Cut T) : Prop
    extends Sp s where
  source : A.Scene
  target : B.Scene
  smul (g : Sym) (X) : g • s X = s (g • X)
  lo (P) : s (A.obj P).lo = (B.obj P).lo
  hi (P) : s (A.obj P).hi = (B.obj P).hi
  tri (P Q f) : s (A.tri P Q f) = B.tri P Q f
  corect {P Q : Chart G ι} {X Y} :
    P.wire ≠ Q.wire →
    X ≤ (A.obj P).hi → Supports {P.wire} X →
    Y ≤ (A.obj Q).hi → Supports {Q.wire} Y →
    s ((A.obj P).corect (A.obj Q) X Y) =
      (B.obj P).corect (B.obj Q) (s X) (s Y)

variable [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G]
variable {A : Slots G ι S} {B : Slots G ι T} {s : Cut S → Cut T}

namespace Transfer

open Langlands

/-- Standard-scale version of the face test's input set. -/
def test (A : Slots G ι S) (P Q : Chart G ι) (F : MP G ι) (X : Cut S) (i : ZIdx) : Cut S :=
  A.tri P Q ((lens G).f i) ⊓
    (A.obj P).corect (A.obj Q) X (A.slot Q (trim F i))

lemma rep (P Q : Chart G ι) (F : MP G ι) (X : Cut S) :
    (A.faceIn P Q F X).ZRep (test A P Q F X) := by
  have td (i) := A.has_tri P Q ((lens G).f i)
  have tr := Cut.ZRep.of_bdd 1 (.of_forall fun i => (td i).2)
  have tc := (Ivl.ZRep.std 1 (A.box P Q)).has tr (.of_forall td)
  have tb : (A.zTab 1 Q F).ZRep (A.tab Q F) :=
    Ivl.ZRep.of_bdd 1 (c := (A.obj Q).hi) (.of_forall fun _ => le_rfl)
  rw [Slots.faceIn, Slots.delta, tc.sub_hi]
  refine Cut.ZRep.inf tr ?_
  refine Cut.ZRep.op₂ (· ⊔ ·) Cut.map_sup ?_ ?_
  · exact Cut.ZRep.op₂ Cut.tensor Cut.map_tensor (.std ..) (.std ..)
  · exact Cut.ZRep.op₂ Cut.tensor Cut.map_tensor (.std ..) tb.lo

variable (h : Transfer A B s)

omit [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G] in
lemma slot (h : Transfer A B s) (P F) :
    s (A.slot P F) = B.slot P F :=
  h.lo (P.cut F)

include h
variable [A.FaceLaws] [B.FaceLaws]

lemma face {P Q : Chart G ι} {F : MP G ι} {X}
    (hpq : P.wire ≠ Q.wire) (hp : 0 < P.width) (hq : 0 < Q.width) (hf : F.mass = Q.width)
    (hx : (A.obj P).Has X) (hs : Supports {P.wire} X) :
    ZLink s (A.faceIn P Q F X) (B.faceIn P Q F (s X)) := by
  obtain ⟨z,hz⟩ := h.lift (rep (A := A) P Q F X)
  have l : z ≤ B.faceIn P Q F (s X) := by
    refine hz.le (rep ..) (.of_forall fun i => ?_)
    unfold Function.comp test
    rw [← h.tri, ← h.slot, ← h.corect (Y := A.slot Q _) hpq hx.2 hs (Ivl.le (A.obj (Q.cut _)))
      (h.source.mobile.supports_slot Q _)]
    exact le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  have hx' : (B.obj P).Has (s X) := by
    rw [Ivl.Has, ← h.lo, ← h.hi]
    exact ⟨h.mono hx.1, h.mono hx.2⟩
  have a : Apart X Q :=
    ⟨_, _, .singleton _, .singleton _, hs, Q.supports, by simpa⟩
  have a' : Apart (s X) Q := a.symm.map s (fun _ => (h.smul ..).symm) |>.symm

  have box : s (A.box P Q).lo = (B.box P Q).lo := by
    have lo (R : Chart G ι) : Supports {R.wire} (A.obj R).lo :=
      fun g hg => congrArg Ivl.lo (h.source.mobile.supports_obj R g hg)
    have e := h.corect hpq (A.obj P).le (lo P) (A.obj Q).le (lo Q)
    rwa [h.lo, h.lo] at e
  have lr : (A.delta 1 P Q).lo.rk = (B.delta 1 P Q).lo.rk := by
    change ((A.box ..).lo.map _).rk = ((B.box ..).lo.map _).rk
    rw [Cut.rk_zStd, Cut.rk_zStd, ← box, h.rank]
  have zl : ZLink s (A.faceIn P Q F X) z := ⟨_, rep .., hz⟩
  suffices z = B.faceIn P Q F (s X) by rwa [← this]
  apply Cut.eq_of_le_of_rk_ge l
  rw [h.rk zl]
  apply le_of_eq
  apply (sub_left_inj (a := (B.delta 1 P Q).lo.rk)).mp
  calc
    _ = ZRank.lead 1 (Q.width + (B.obj P).size (s X)) :=
      h.target.size_faceIn hpq hf hp hq hx' a'
    _ = ZRank.lead 1 (Q.width + (A.obj P).size X) := by
      rw [Ivl.size, ← h.lo, h.rank, h.rank]; rfl
    _ = _ := by rw [← lr]; exact (h.source.size_faceIn hpq hf hp hq hx a).symm

theorem special : Special A B Rechart.id s where
  source := h.source
  target := h.target
  mono := h.mono
  rank := h.rank
  smul := h.smul
  lo := h.lo
  hi := h.hi
  twin pq p q f x xs y ys :=
    h.le (h.face pq p (q ▸ p) f x xs)
         (h.face pq.symm (q ▸ p) p (f.trans q.symm) y ys)
  face pq p q f x xs y ys z zs := by
    apply h.le (h.face pq p q f x xs)
    rw [← h.corect pq y.2 ys z.2 zs]
    exact ⟨_, .std .., .std ..⟩

end Transfer

/-- The extra exactness of a packet extension. -/
structure Exact (A : Slots G ι S) (B : Slots G ι T) (s : Cut S → Cut T) : Prop
    extends Transfer A B s where
  inf (X Y) : s (X ⊓ Y) = s X ⊓ s Y
  sup (X Y) : s (X ⊔ Y) = s X ⊔ s Y
  exact_rect (P Q X Y) :
    s ((A.obj P).corect (A.obj Q) X Y) =
      (B.obj P).corect (B.obj Q) (s X) (s Y)
  image (a X) : s (a.image X) = (s a).image (s X)
  iso {P Q a} : A.HIso P Q a → B.HIso P Q (s a)

namespace Exact

variable (h : Exact A B s)
include h

lemma exact_face (P Q F X) :
    ZLink s (A.faceIn P Q F X) (B.faceIn P Q F (s X)) :=
  ⟨_, Transfer.rep ..,
    (Transfer.rep ..).congr (.of_forall fun _ => by
      simp only [Function.comp_apply, Transfer.test, h.inf, h.tri, h.exact_rect, h.slot])⟩

theorem reflects [A.FaceLaws] [B.FaceLaws] : Reflects A B s where
  toSpecial := h.special
  le_iff := by
    refine fun {x y} => ⟨fun l => inf_eq_left.mp ?_, fun l => h.mono l⟩
    refine Cut.eq_of_le_of_rk_ge inf_le_left ?_
    rw [← h.rank x, ← h.rank (x ⊓ y), h.inf, inf_of_le_left l]
  sup := h.sup
  image := h.image
  iso := h.iso

  twin_back := (h.le_iff h.inf (h.exact_face ..) (h.exact_face ..)).mp
  face_back := by
    intro _ _ _ _ _ _
    apply (h.le_iff h.inf (h.exact_face ..) _).mp
    rw [← h.exact_rect]
    exact ⟨_, .std .., .std ..⟩

end Exact

end OAI.NumberTheory.Langlands.BlochKato.Spines

end

end

/-!
# Restriction of divisors along an infinite epoch subset

This controls ambient vs fresh.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T : Space}

variable [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G]
variable {κ : Type} [Infinite κ]
variable {A : Slots G ι S} (h : A.Scene) {σ : κ → ι} (hσ : Function.Injective σ)
variable {P Q : Chart G κ}

omit [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G] [Infinite κ] in
lemma tab_eq (F : MP G κ) (i) :
    (A.reindex σ).tab Q F i = A.tab (Q.reindex σ) (F.mapDomain σ) i := by
  rw [Slots.tab, Slots.tab, Slots.obj_reindex, Chart.reindex_cut]
  simp [trim, Finsupp.mapDomain_smul]

include h hσ

lemma delta_eq (hpq : P.wire ≠ Q.wire) :
    (A.reindex σ).delta 1 P Q = A.delta 1 (P.reindex σ) (Q.reindex σ) := by
  simp only [Slots.delta, Slots.box_reindex, h.tri_reindex hσ hpq]

lemma faceIn_eq (hpq : P.wire ≠ Q.wire) (F X) :
    (A.reindex σ).faceIn P Q F X =
      A.faceIn (P.reindex σ) (Q.reindex σ) (F.mapDomain σ) X := by
  rw [Slots.faceIn, Slots.faceIn, delta_eq h hσ hpq]
  rw [Slots.zTab, Slots.zTab, funext (tab_eq _)]
  rfl

theorem reindex : Special A (A.reindex σ) (Rechart.reindex σ) id where
  source := h
  target := ⟨h.toSeams.reindex hσ, h.sat⟩
  mono := monotone_id
  smul _ _ := rfl
  rank _ := rfl
  lo _ := rfl
  hi _ := rfl
  twin pq _ _ _ _ _ _ _ hab := by
    rw [Slots.Twin, faceIn_eq h hσ pq, faceIn_eq h hσ pq.symm]
    exact hab
  face pq _ _ _ _ _ _ _ _ _ hab := by
    rw [Slots.Face, faceIn_eq h hσ pq]
    exact hab

end OAI.NumberTheory.Langlands.BlochKato.Spines

end

end

/-!
# Transporting through a length-preserving nominal observation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

/-- A tangent glint. -/
structure Glint (S T : Space) extends Obs S.toRankPP T.toRankPP where
  one : scale = 1
  smul (g : Sym) {a} (x : S.pred a) : sp (g • x) = g • sp x

namespace Glint

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T : Space}

variable (c : Glint S T) {a b : Mat}

theorem length (x : S.pred a) : T.len (c.sp x) = S.len x := by
  rw [c.len, c.one, one_mul]

theorem rank (X) : (c.cut X).rk = X.rk := by
  rw [Obs.rk_cut, c.one, one_mul]

theorem cut_smul (g : Sym) (X) : c.cut (g • X) = g • c.cut X := by
  obtain ⟨_, _, _, rfl⟩ := Cut.exists_place X
  rw [Cut.smul_place, c.cut_place, c.smul, c.cut_place, Cut.smul_place]

theorem sp_rect (x : S.pred a) (y : S.pred b) (d : Apart x y) :
    c.sp (S.rect x y) = T.rect (c.sp x) (c.sp y) := by
  by_contra hn
  have d' : Apart (c.sp x) (c.sp y) :=
    (d.symm.map c.sp (fun _ => c.smul ..)).symm.map _ fun _ => c.smul ..
  have h := T.strict (lt_of_le_of_ne (c.sp_rect_le x y) hn)
  rw [c.length, S.len_rect _ _ d, T.len_rect _ _ d', c.length, c.length] at h
  exact lt_irrefl _ h

theorem tensor {X Y} (b : Y.Bare) (d : Apart X Y) :
    c.cut (X ⊗ᵤ Y) = c.cut X ⊗ᵤ c.cut Y := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,h,k⟩ := d.exists_direct b
  rw [Cut.tensor_place_of h, c.cut_place, c.sp_rect _ _ k, c.cut_place,
    c.cut_place, Cut.tensor_place_of h]

theorem sup_of_inf {X Y} (h : c.cut (X ⊓ Y) = c.cut X ⊓ c.cut Y) :
    c.cut (X ⊔ Y) = c.cut X ⊔ c.cut Y := by
  symm
  apply Cut.eq_of_le_of_rk_ge (sup_le (c.cut_mono le_sup_left) (c.cut_mono le_sup_right))
  rw [c.rank, Cut.rk_sup_eq, Cut.rk_sup_eq, Cut.gap, Cut.gap, ← h,
    c.rank, c.rank, c.rank]

variable {A : Slots G ι S} {B : Slots G ι T}

theorem transfer (ha : A.Scene) (hb : B.Scene)
    (l : ∀ P, c.cut (A.obj P).lo = (B.obj P).lo)
    (u : ∀ P, c.cut (A.obj P).hi = (B.obj P).hi)
    (t : ∀ P Q f, c.cut (A.tri P Q f) = B.tri P Q f) :
    Transfer A B c.cut where
  source := ha
  target := hb
  mono := c.cut_mono
  rank := c.rank
  smul g X := (c.cut_smul g X).symm
  lo := l
  hi := u
  tri := t
  corect {P Q X Y} h hx xs hy ys := by
    have d : Apart (X,(A.obj P).hi) ((A.obj Q).hi,Y) :=
      ⟨_,_,.singleton _,.singleton _, xs.prod (ha.mobile.supports_obj P).hiK,
        (ha.mobile.supports_obj Q).hiK.prod ys, by simpa⟩
    have xs' : Supports {P.wire} (c.cut X) :=
      fun g hg => by rw [← c.cut_smul, xs g hg]
    have ys' : Supports {Q.wire} (c.cut Y) :=
      fun g hg => by rw [← c.cut_smul, ys g hg]
    have d' : Apart (c.cut X,(B.obj P).hi) ((B.obj Q).hi,c.cut Y) :=
      ⟨_,_,.singleton _,.singleton _, xs'.prod (hb.mobile.supports_obj P).hiK,
        (hb.mobile.supports_obj Q).hiK.prod ys', by simpa⟩
    have hx' := c.cut_mono hx
    have hy' := c.cut_mono hy
    rw [u] at hx' hy'

    have a : (A.obj Q).hi.Bare := A.bare_obj Q
    have b : (B.obj Q).hi.Bare := B.bare_obj Q
    have l₁ := c.tensor a d.fst.symm.fst.symm
    have l₂ := c.tensor (a.of_le hy) d.snd.symm.snd.symm
    rw [u] at l₁ l₂
    rw [Ivl.corect, Ivl.corect, ← l₁, ← l₂]
    apply c.sup_of_inf
    rw [l₁,l₂, ← Cut.inf_tensor_inf a (a.of_le hy) d,
      ← Cut.inf_tensor_inf b (b.of_le hy') d',
      inf_of_le_left hx, inf_of_le_right hy, inf_of_le_left hx', inf_of_le_right hy']
    exact c.tensor (a.of_le hy) d.snd.symm.fst.symm

end Glint
end OAI.NumberTheory.Langlands.BlochKato.Spines

end

end
