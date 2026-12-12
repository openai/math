import OAI.Geometry.Manifold.Gluing.SuccessiveGluing

/-!
A common chart transports a cut in the interior of a face. Cutting and regluing there preserves the
collar germ of the glued manifold.
-/

namespace OAI.Geometry.Manifold.Gluing.CollarGluing.DisjointCuts

open Set Function _root_.Topology TopologicalSpace Filter _root_.Manifold Rounding
open Sum (inl inr)
open BoundaryPairing (reflDiffeo)
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S T : OpenManifold n} {X Y P Q W : Type}
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
 [TopologicalSpace W]
variable {A : CollaredManifold X S} {B : CollaredManifold Y T} {G : CollaredManifold P S} {H : CollaredManifold Q T}
variable (C : CollarGluing A.collar G.collar W) (D : CollarGluing B.collar H.collar W)

lemma tube_mem_right (x : S.X × Gluing.Band) : C.tube x ∈ range C.j ↔ 0 ≤ x.2.val := by
 rcases x with ⟨x,t⟩; rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 rw [C.tube_pos]; exact iff_of_true (mem_range_self _) t.property.1
 rw [C.tube_neg,C.pushout.mem_right_iff]; erw [A.collar.mem_boundary_iff]
 constructor
 · rintro rfl; exact le_of_eq (by simp; rfl)
 intro h; refine Subtype.ext ?_; change 0 ≤ - t.val at h; change t.val=0; linarith only [h,t.property.1]
lemma right_diff_seam : range C.j \ (range (fun t => C.tube (t,0))) = (range C.i)ᶜ := by
 ext x; constructor
 · rintro ⟨⟨y,rfl⟩,e⟩ ⟨z,t⟩; obtain ⟨u,h,H⟩ := ((C.pushout.eq_iff ..).1 t); subst y
   exact e ⟨u,C.tube_pos u 0⟩
 rintro k; refine ⟨(C.pushout.onto x).resolve_left k,?_⟩
 rintro ⟨u,rfl⟩; exact k ⟨_,(C.tube_zero _).symm⟩

variable {M : SmoothStructure W (n+1)}
structure DisjointSupports : Prop where
  red : Disjoint (range C.i) (range D.i)
  strips : Disjoint (range C.tube) (range D.tube)
  redLeft : Disjoint (range C.i) (range D.tube)
  redRight : Disjoint (range C.tube) (range D.i)
variable (j : DisjointSupports C D)
include j
abbrev remainder := range C.j ∩ range D.j
private abbrev tube := Sum.elim C.tube D.tube ∘ Homeomorph.sumProdDistrib
private theorem isOpenEmbedding_tube : IsOpenEmbedding (DisjointCuts.tube C D) := by
  apply (IsOpenEmbedding.sumElim C.isOpenEmbedding_tube D.isOpenEmbedding_tube ?_).comp Homeomorph.sumProdDistrib.isOpenEmbedding
  rintro (x|x) (y|y) k
  exact congrArg inl (C.isOpenEmbedding_tube.injective k)
  exact (disjoint_left.mp j.strips (mem_range_self x) ⟨_,(show C.tube x = _ from k).symm⟩).elim
  exact (disjoint_left.mp j.strips ⟨_,k.symm⟩ (mem_range_self _)).elim
  exact congrArg inr (D.isOpenEmbedding_tube.injective k)

private theorem tube_mem_iff (s : S.X⊕T.X) (t : Gluing.Band) : DisjointCuts.tube C D (s,t) ∈ remainder C D ↔ 0 ≤ t.1 := by
 cases s
 · rename_i s
   refine (and_iff_left ?_).trans (tube_mem_right C (s,t))
   exact (D.pushout.onto _).resolve_left (fun e => disjoint_left.mp j.redRight (mem_range_self (s,t)) e)
 rename_i s
 refine (and_iff_right ?_).trans (tube_mem_right D (s,t))
 exact (C.pushout.onto _).resolve_left (fun e => disjoint_left.mp j.redLeft e (mem_range_self _))

def region : OneSidedRegion (S.sum T).X (remainder C D) := by
 refine ⟨DisjointCuts.tube C D, DisjointCuts.isOpenEmbedding_tube C D j, tube_mem_iff C D j, ?_⟩
 let F (x : (S.sum T).X) := DisjointCuts.tube C D (x,0)
 have h : range F = range (fun t => C.tube (t,0)) ∪ range (fun t => D.tube (t,0)) := by
   ext x; constructor; rintro ⟨a|b,rfl⟩; exact Or.inl ⟨_,rfl⟩; exact Or.inr ⟨_,rfl⟩
   rintro (⟨x,rfl⟩|⟨x,rfl⟩); exact ⟨inl x,rfl⟩; exact ⟨inr x,rfl⟩
 change IsOpen (remainder C D \ range F)
 let U := range (fun t => C.tube (t,0))
 let V := range (fun t => D.tube (t,0))
 rw [show remainder C D \ range F = (range C.j\ U) ∩ (range D.j\ V) from ?_, show range C.j \U = (range C.i)ᶜ from right_diff_seam C, show range D.j \V = (range D.i)ᶜ from right_diff_seam D]
 · exact C.pushout.closed_left.isClosed_range.isOpen_compl.inter D.pushout.closed_left.isClosed_range.isOpen_compl
 ext x; rw [h]; simp only [Set.mem_sdiff,mem_inter_iff,not_or,mem_union,remainder,U,V]; tauto
private lemma tube_local (L : C.Smooth M) (U : D.Smooth M) : ((S.atlas.sum T.atlas).prod bandAtlas).LocalDiffeo M (region C D j).tube :=
 SmoothStructure.localDiffeo_of_sum_prod S.atlas T.atlas bandAtlas (DisjointCuts.tube C D) L.tube_local U.tube_local
variable (L : C.Smooth M) (U : D.Smooth M)
def complement : CollaredManifold (remainder C D) (S.sum T) := OneSidedRegion.manifold (region C D j) M (tube_local C D j L U)
variable {C D}
private lemma overlap_left (x :X) (z : remainder C D) (k : C.i x = z.val) :
    ∃ u : (S.sum T).X, (A.sum B).collar.boundary u = inl x ∧ (region C D j).collar.boundary u=z := by
 obtain ⟨u,h⟩ := (C.pushout.mem_right_iff _).1 (show C.i x ∈ range C.j from k.symm ▸ z.2.1)
 exact ⟨inl u,congrArg inl h,Subtype.ext ((C.tube_zero u).trans ((congrArg C.i h).trans k))⟩
private lemma overlap_right (x : Y) (z : remainder C D) (k : D.i x = z.val) :
    ∃ u : (S.sum T).X, (A.sum B).collar.boundary u = inr x ∧ (region C D j).collar.boundary u=z := by
 obtain ⟨u,h⟩ := (D.pushout.mem_right_iff _).1 (show D.i x ∈ range D.j from k.symm ▸ z.2.2)
 exact ⟨inr u,congrArg inr h,Subtype.ext ((D.tube_zero u).trans ((congrArg D.i h).trans k))⟩
omit j in
lemma isClosed_remainder : IsClosed (remainder C D) := C.pushout.closed_right.isClosed_range.inter D.pushout.closed_right.isClosed_range

variable (C D)
/-- Actual double `CollarGluing` across both faces with exactly the same contact heights. -/
def unionGluing : CollarGluing (A.sum B).collar (complement C D j L U).collar W := by
 refine ⟨Sum.elim C.i D.i,Subtype.val,?positions⟩
 constructor
 · refine IsClosedEmbedding.sumElim C.pushout.closed_left D.pushout.closed_left ?_
   rintro (x|x) (y|y) h
   exact congrArg inl (C.pushout.closed_left.injective h); exact (disjoint_left.mp j.red (mem_range_self (f:=C.i) x) ⟨_,show _= C.i x from h.symm⟩).elim
   exact (disjoint_left.mp j.red (mem_range_self (f:=C.i) y) ⟨_,show _= C.i y from h⟩).elim; exact congrArg inr (D.pushout.closed_left.injective h)
 · exact IsClosed.isClosedEmbedding_subtypeVal isClosed_remainder
 · rintro (x|x) z
   · constructor
     · intro h; exact overlap_left j x z h
     rintro ⟨u|u,h,rfl⟩
     exact (congrArg C.i (Sum.inl_injective h).symm).trans (C.tube_zero u).symm
     cases h
   constructor
   · intro h; exact overlap_right j x z h
   rintro ⟨u|u,h,rfl⟩; cases h
   exact (congrArg D.i (Sum.inr_injective h).symm).trans (D.tube_zero u).symm
 intro x; rcases C.pushout.onto x with ⟨y,rfl⟩|c
 · exact Or.inl ⟨inl y,rfl⟩
 rcases D.pushout.onto x with ⟨y,rfl⟩|w; exact Or.inl ⟨inr y,rfl⟩; exact Or.inr ⟨⟨x,c,w⟩,rfl⟩
lemma tube_inl (x : S.X) (t) : (unionGluing C D j L U).tube (inl x,t) = C.tube (x,t) := by
 rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
 exact (unionGluing C D j L U).tube_pos (inl x) u
 exact ((unionGluing C D j L U).tube_neg (inl x) u).trans (C.tube_neg x u).symm
lemma tube_inr (x : T.X) (t) : (unionGluing C D j L U).tube (inr x,t) = D.tube (x,t) := by
 rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
 exact (unionGluing C D j L U).tube_pos (inr x) u
 exact ((unionGluing C D j L U).tube_neg (inr x) u).trans (D.tube_neg x u).symm
lemma smooth_union : (unionGluing C D j L U).Smooth M := by
 refine ⟨SmoothStructure.localDiffeo_of_sum _ _ _ L.red U.red, ?_, ?_⟩
 · exact SmoothStructure.localDiffeoAt_inclusion (A:=M) (region C D j).inside
 exact SmoothStructure.localDiffeo_of_sum_prod _ _ _ _ (by erw [show (unionGluing C D j L U).tube ∘ Prod.map inl id = C.tube from funext fun q => tube_inl ..]; exact L.tube_local) (by erw [show (unionGluing C D j L U).tube ∘ Prod.map inr id = D.tube from funext fun q => tube_inr ..]; exact U.tube_local)

-- Projection preserves exposures under pattern `CornerMap`.
open Rounding
variable {N : Type} [TopologicalSpace N] (P₀ : WithBoundary N M) (Ω : CornerMap)
variable [T2Space X] [T2Space Y] [T2Space W] [CompactSpace S.X] [CompactSpace T.X]
local instance : T2Space (remainder C D) := inferInstance
include L U j
variable [T2Space P] [T2Space Q]
omit [T2Space X] [T2Space Y] [T2Space W] [CompactSpace S.X] [CompactSpace T.X] [T2Space P] [T2Space Q] in
lemma tile_inl (x t) : (unionGluing C D j L U).tile Ω (inl x,t) = C.tile Ω (x,t) := by
 by_cases h : x ∈ range A.collar.map
 · obtain ⟨⟨u,w⟩,rfl⟩ := h
   erw [show (inl (β:=Y) (A.collar.map (u,w))) = (A.sum B).collar.map (inl u,w) from rfl, CollarGluing.tile_collar,C.tile_collar,tube_inl]
 rw [CollarGluing.tile_off _ _ _ _ (show _ from ?_), CollarGluing.tile_off _ _ _ _ h]
 · rfl
 rintro ⟨⟨b|b,u⟩,H⟩; exact h ⟨_,Sum.inl_injective H⟩; cases H

end

end OAI.Geometry.Manifold.Gluing.CollarGluing.DisjointCuts

/-! ## Slit transport across intermediate chamber -/

namespace OAI.Geometry.Manifold.Gluing.CollarGluing.CutTransport

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {X Y M N V : Type} [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace V]
 {n : ℕ} {S : OpenManifold n} {Xr : CollaredManifold X S} {Yb : CollaredManifold Y S} {W : CollarGluing Xr.collar Yb.collar M}
 {s : SmoothStructure M (n+1)} {t : SmoothStructure N (n+1)} (D : W.Smooth s)
structure CommonChart (W : CollarGluing Xr.collar Yb.collar M) (s : SmoothStructure M (n+1)) (t : SmoothStructure N (n+1)) (c : SmoothStructure V (n+1)) where
 f : V → M
 g : V → N
 left : c.LocalDiffeo s f
 right : c.LocalDiffeo t g
 source_injective : Injective f
 target_injective : Injective g
 covers_piece : range W.i ⊆ range f
 covers_tube : range W.tube ⊆ range f
namespace CommonChart
variable {c : SmoothStructure V (n+1)}
variable (k : CommonChart W s t c)
lemma first_open : IsOpenEmbedding k.f := SmoothStructure.LocalDiffeo.isOpenEmbedding k.left k.source_injective
lemma second_open : IsOpenEmbedding k.g := SmoothStructure.LocalDiffeo.isOpenEmbedding k.right k.target_injective

def liftPiece (x : X) : V := (k.covers_piece (mem_range_self x)).choose
def liftTube (v : S.X × Band) : V := (k.covers_tube (mem_range_self v)).choose
lemma map_liftPiece (x) : k.f (k.liftPiece x) = W.i x := (k.covers_piece (mem_range_self x)).choose_spec
lemma map_liftTube (v) : k.f (k.liftTube v) = W.tube v := (k.covers_tube (mem_range_self v)).choose_spec
lemma liftTube_neg (x u) : k.liftTube (x,Band.neg u)=k.liftPiece (Xr.collar.map (x,u)) := k.source_injective ((k.map_liftTube _).trans ((W.tube_neg ..).trans (k.map_liftPiece _).symm))

def piece (x : X) := k.g (k.liftPiece x)
lemma isClosedEmbedding_piece [CompactSpace X] [T2Space N] : IsClosedEmbedding k.piece := by
 have h : IsEmbedding k.liftPiece := (IsEmbedding.of_comp_iff k.first_open.isEmbedding).mp (by
   rw [show k.f ∘ k.liftPiece = W.i from funext k.map_liftPiece]; exact W.pushout.closed_left.isEmbedding)
 exact (k.second_open.isEmbedding.comp h).continuous.isClosedEmbedding (k.target_injective.comp h.injective)
include D in
lemma piece_local : Xr.inner.domain.atlas.LocalDiffeo t (k.piece ∘ Xr.inner.f) := by
 apply SmoothStructure.LocalDiffeo.comp ?_ k.right
 intro x; refine SmoothStructure.cancel_left (k.left _) k.source_injective ?_
 erw [show k.f ∘ (fun x => k.liftPiece (Xr.inner.f x)) = W.i ∘ Xr.inner.f from funext fun x => k.map_liftPiece _]
 exact D.red x

abbrev tube := k.g ∘ k.liftTube
lemma isOpenEmbedding_tube : IsOpenEmbedding k.tube := by
 have l : IsOpenEmbedding k.liftTube := (IsOpenEmbedding.of_comp_iff _ k.first_open).mp (by
   rw [show k.f ∘ k.liftTube = W.tube from funext k.map_liftTube]
   exact W.isOpenEmbedding_tube)
 exact k.second_open.comp l
include D in
lemma tube_local : (S.atlas.prod bandAtlas).LocalDiffeo t k.tube := by
 apply SmoothStructure.LocalDiffeo.comp ?_ k.right
 intro x; refine SmoothStructure.cancel_left (k.left _) k.source_injective ?_
 rw [show k.f ∘ k.liftTube = W.tube from funext k.map_liftTube]
 exact D.tube_local _
-- Complement side of q. Define locus cut by interior `(i (x, where x inner_not_boundary from r edges))`.
def remainder := (k.piece '' range Xr.inner.f)ᶜ
include D in
lemma isClosed_remainder : IsClosed k.remainder := by
 have h := (k.piece_local D).isOpen_range
 rw [range_comp] at h; exact h.isClosed_compl
lemma mem_remainder_iff (x : S.X × Band) : k.tube x ∈ k.remainder ↔ 0 ≤ x.2.val := by
 have u : k.piece '' range Xr.inner.f = range (k.piece ∘ Xr.inner.f) := (range_comp _ _).symm
 change _ ∉ _ ↔ _
 rw [u, ← DisjointCuts.tube_mem_right W]
 obtain ⟨x,t⟩ := x
 constructor
 · intro L
   by_contra H
   obtain ⟨x',h⟩ := (W.pushout.onto _).resolve_right H
   obtain ⟨y,rfl⟩ := (Xr.mem_inner_iff x').2 (show x' ∉ range Xr.collar.boundary from fun ⟨w,Hx⟩ => H (by rw [← h]; apply (W.pushout.mem_right_iff _).2; exact ⟨_,Hx⟩))
   exact L ⟨y, congrArg k.g (k.source_injective ((k.map_liftPiece _).trans (h.trans (k.map_liftTube _).symm)))⟩
 rintro h ⟨a,e⟩
 have U : k.liftPiece (Xr.inner.f a)=k.liftTube (x,t) := k.target_injective e
 exact Xr.inner_not_boundary a ((W.pushout.mem_right_iff _).1 (show W.i (Xr.inner.f a)∈ range W.j from by rw [← k.map_liftPiece, U,k.map_liftTube]; exact h))

lemma tube_zero (x : S.X) : k.tube (x,0) = k.piece (Xr.collar.boundary x) := by
  change k.g _ = k.g _; congr 1; exact k.source_injective ((k.map_liftTube _).trans ((W.tube_zero ..).trans (k.map_liftPiece _).symm))
include D
variable [CompactSpace X] [T2Space N]
omit D [CompactSpace X] [T2Space N] in
lemma remainder_diff_seam (_D : W.Smooth s) : k.remainder \ range (fun x : S.X => k.tube (x,0)) = (range k.piece)ᶜ := by
 ext x
 constructor
 · rintro ⟨a,b⟩ ⟨z,rfl⟩
   rcases Xr.inner_or_boundary z with ⟨w,rfl⟩|⟨w,rfl⟩
   exact a ⟨_,mem_range_self _,rfl⟩
   exact b ⟨w,k.tube_zero w⟩
 rintro n
 refine ⟨fun L => n ?_,?_⟩
 · rcases L with ⟨a,k,h⟩; exact ⟨a,h⟩
 rintro ⟨t,h⟩; exact n ⟨_, (k.tube_zero t).symm.trans h⟩

def region : OneSidedRegion S.X k.remainder where
 tube := k.tube
 open_emb := k.isOpenEmbedding_tube
 mem_iff t x := k.mem_remainder_iff (t,x)
 isOpen_inside := by rw [show k.remainder \ _= _ from remainder_diff_seam k D]; exact (k.isClosedEmbedding_piece).isClosed_range.isOpen_compl

def complement := (region D k).manifold t (tube_local D k)

def gluing : CollarGluing Xr.collar (complement D k).collar N := by
 refine ⟨k.piece, Subtype.val,⟨k.isClosedEmbedding_piece,(isClosed_remainder D k).isClosedEmbedding_subtypeVal,?_,?_⟩⟩
 · intro x y; constructor
   · intro h
     rcases Xr.inner_or_boundary x with ⟨_,rfl⟩|⟨a,rfl⟩
     · exact (y.2 ⟨_,mem_range_self _,h⟩).elim
     exact ⟨a,rfl,Subtype.ext ((k.tube_zero a).trans h)⟩
   rintro ⟨a,rfl,rfl⟩; exact (k.tube_zero a).symm
 intro x; classical by_cases h : x ∈ range k.piece
 exact Or.inl h
 refine Or.inr ⟨⟨x,?_⟩,rfl⟩; exact fun ⟨y,_,e⟩ => h ⟨y,e⟩
lemma gluing_tube (x:S.X×Band) : (k.gluing D).tube x = k.tube x := by
  obtain ⟨x,t'⟩ := x; rcases Band.pos_or_neg t' with ⟨w,rfl⟩|⟨w,rfl⟩
  exact (k.gluing D).tube_pos x w
  exact ((k.gluing D).tube_neg x w).trans (congrArg k.g (k.liftTube_neg x w)).symm
lemma gluing_smooth : (k.gluing D).Smooth t := by
 refine ⟨piece_local D k, ?_, ?_⟩
 exact SmoothStructure.localDiffeoAt_inclusion (A:=t) (region D k).inside
 rw [show (k.gluing D).tube = k.tube from funext (gluing_tube D k)]
 exact tube_local D k

end CommonChart
end

end OAI.Geometry.Manifold.Gluing.CollarGluing.CutTransport

namespace OAI.Geometry.Manifold.Gluing.Corner.InteriorCut

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold Rounding
open Sum (inl inr)
open scoped ContDiff
open BoundaryPairing (reflDiffeo SmoothGluing)
open CollarGluing CollarGluing.CutTransport CollarGluing.DisjointCuts PartialGluing SuccessiveGluing
noncomputable section
variable {n : ℕ} {S T : OpenManifold n} {X P N N' Y Y' YR W Z Z' : Type}
 [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace N] [TopologicalSpace N']
 [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace YR]
variable {A : CollaredManifold X S} {C : CollaredManifold P S} {C' : CollaredManifold Y' S} {E : CollaredManifold Y T} {E' : CollaredManifold YR T}
  {K : Corner N A C} {R : Corner N' A C'} {J : CornerGluing K.toCornerCollars R.toCornerCollars W Z}
variable {Z₀ : Type} [TopologicalSpace Z₀] {U : SmoothStructure Z₀ (n+1)} (L : CollarGluing A.collar C.collar Z₀) (U0 : L.Smooth U)

variable (Q : CollarGluing E.collar E'.collar Z) (H : Q.Smooth J.boundaryManifold.atlas)

structure Contained where
 piece_subset : range Q.i ⊆ range (J.p ∘ C.inner.f)
 tube_subset : range Q.tube ⊆ range (J.p ∘ C.inner.f)

 piece_disjoint : Disjoint (range Q.i) ((J.p) '' range C.collar.map)
 tube_disjoint : Disjoint (range Q.tube) ((J.p) '' range C.collar.map)

variable (U' : Contained (J:=J) Q)
def commonChart : CommonChart Q J.boundaryManifold.atlas U C.inner.domain.atlas := {
 f := J.p ∘ C.inner.f
 g := L.j ∘ C.inner.f
 left := CollaredManifold.left_loc _ _ J.boundaryPushout
 right := U0.blue
 source_injective := J.boundaryPushout.closed_left.injective.comp C.inner.open_emb.injective
 target_injective := L.pushout.closed_right.injective.comp C.inner.open_emb.injective
 covers_piece := U'.piece_subset
 covers_tube := U'.tube_subset
}

variable [T2Space Z₀] [CompactSpace Y]
protected abbrev liftCut := (commonChart L U0 Q U').gluing H
set_option synthInstance.maxSize 2048
lemma disjoint : DisjointCuts.DisjointSupports L (InteriorCut.liftCut L U0 Q H U') := by
 let K := commonChart L U0 Q U'
 constructor
 · rw [disjoint_left]; rintro z ⟨w,Hw⟩ ⟨v,Hv⟩
   obtain rfl := Hw
   exact C.inner_not_boundary (K.liftPiece v) ((L.pushout.flip.mem_right_iff _).1 ⟨_,Hv.symm⟩)
 · apply disjoint_left.2; rintro z ⟨x,rfl⟩ ⟨y,e⟩
   rw [(commonChart L U0 Q U').gluing_tube] at e
   rcases x with ⟨x,t⟩; rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
   · erw [L.tube_pos] at e; have Tk : C.inner.f (K.liftTube y) = C.collar.map (x,t) := L.pushout.closed_right.injective e
     refine disjoint_left.mp U'.tube_disjoint (mem_range_self (f:=Q.tube) y) ?_
     refine ⟨C.collar.map (x,t),mem_range_self _,?_⟩; exact (congrArg J.p Tk).symm.trans (K.map_liftTube y)
   rw [L.tube_neg] at e
   exact C.inner_not_boundary (K.liftTube y) ((L.pushout.flip.mem_right_iff _).1 ⟨_,e.symm⟩)
 · rw [disjoint_left]; rintro z ⟨x,rfl⟩ ⟨y,e⟩
   rw [CommonChart.gluing_tube] at e
   exact C.inner_not_boundary (K.liftTube y) ((L.pushout.flip.mem_right_iff _).1 ⟨_,e.symm⟩)
 · rw [disjoint_left]; rintro z ⟨x,rfl⟩ ⟨y,e⟩
   rcases x with ⟨x,t⟩; rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
   · rw [L.tube_pos] at e; have Tk : C.inner.f (K.liftPiece y) = C.collar.map (x,t) := L.pushout.closed_right.injective e
     refine disjoint_left.mp U'.piece_disjoint (mem_range_self (f:=Q.i) y) ?_
     refine ⟨C.collar.map (x,t),mem_range_self _,?_⟩; exact (congrArg J.p Tk).symm.trans (K.map_liftPiece y)
   rw [L.tube_neg] at e
   exact C.inner_not_boundary (K.liftPiece y) ((L.pushout.flip.mem_right_iff _).1 ⟨_,e.symm⟩)

private abbrev transport := commonChart L U0 Q U'
private abbrev liftedCut := InteriorCut.liftCut L U0 Q H U'
variable {F : WithBoundary N U} (μ : CornerMap)
variable [T2Space X] [T2Space P] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X]

instance : CompactSpace ((S.sum T).X) := inferInstanceAs (CompactSpace (S.X ⊕ T.X))
private instance remainder_hausdorff : T2Space ((commonChart L U0 Q U').remainder) := inferInstance

abbrev unionCut := unionGluing L (InteriorCut.liftCut L U0 Q H U') (disjoint L U0 Q H U') U0 ((transport L U0 Q U').gluing_smooth H)
abbrev unionCut_smooth := smooth_union L (liftedCut L U0 Q H U') (disjoint L U0 Q H U') U0 ((transport L U0 Q U').gluing_smooth H)
abbrev remainder := complement L (InteriorCut.liftCut L U0 Q H U') (disjoint L U0 Q H U') U0 ((transport L U0 Q U').gluing_smooth H)

variable (F)
def rounded := L.roundCorner μ K U U0
abbrev split := (unionCut L U0 Q H U').splitCorner μ (rounded (K:=K) L U0 μ) (unionCut_smooth L U0 Q H U')

lemma split_red (x t) : (split L U0 Q H U' μ).red.map (inl x,t) = K.red.map (x,t) := by
 change L.rounding μ K ((unionCut L U0 Q H U').tile μ (inl x,t)) = _
 rw [DisjointCuts.tile_inl]; exact CollarGluing.rounding_red ..
lemma reglued_red (x t) : (firstCorner (split L U0 Q H U' μ) (unionCut L U0 Q H U') (unionCut_smooth L U0 Q H U') μ).red.map (x,t) = K.red.map (x,t) := by
 exact (splitCorner_red (unionCut L U0 Q H U') (D:=unionCut_smooth L U0 Q H U') (P:=split L U0 Q H U' μ) μ x t).trans (split_red ..)

abbrev regluedCut := Corner.PartialGluing.remainingCut (unionCut L U0 Q H U') (unionCut_smooth L U0 Q H U')

omit [T2Space X] [T2Space P] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X] in
lemma regluedCut_left (x) : L.i x = (regluedCut L U0 Q H U').i x := (PartialGluing.remainingCut_left (unionCut L U0 Q H U') (unionCut_smooth L U0 Q H U') x).symm
omit [T2Space X] [T2Space P] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X] in
lemma regluedCut_tube (x v) : L.tube (x,v) = (regluedCut L U0 Q H U').tube (x,v) := by
 exact (Corner.PartialGluing.remainingCut_tube (unionCut L U0 Q H U') (unionCut_smooth L U0 Q H U') x v|>.trans (DisjointCuts.tube_inl ..)).symm

abbrev complementHomeomorph := CollarGluing.rightHomeomorph (CollaredManifold.PreservesCollar.refl A).preservesGerm
   (show ∀ x, (Diffeomorph.refl .. : U.Diffeo U) (L.i x) = (regluedCut L U0 Q H U').i ((Homeomorph.refl _) x) from regluedCut_left L U0 Q H U')

private abbrev reglued := firstCorner (split L U0 Q H U' μ) (unionCut L U0 Q H U') (unionCut_smooth L U0 Q H U') μ

omit [T2Space X] [T2Space P] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X] in
lemma complement_preservesCollar : C.PreservesCollar (remainderManifold E (InteriorCut.remainder L U0 Q H U')) (reflDiffeo _) (complementHomeomorph L U0 Q H U') :=
 right_preservesCollar (D:=U0) (E:=PartialGluing.remainingCut_smooth ..) (J:=CollaredManifold.PreservesCollar.refl A) (δ:=fun x t => regluedCut_tube L U0 Q H U' x t) (regluedCut_left L U0 Q H U')

lemma reglued_blue (b) (t) :
    (reglued L U0 Q H U' μ).blue.map (complementHomeomorph L U0 Q H U' b,t) = K.blue.map (b,t) := by
  let θ := rounded (K:=K) L U0 μ
  have HH := round_split_preservesCollar (unionCut L U0 Q H U') μ (unionCut_smooth L U0 Q H U') θ
  refine Eq.symm ?_
  exact ((split_round_blue L μ U0 K b t).symm).trans (map_split_blue (P:=L) (Q:=regluedCut L U0 Q H U') (D:=U0) (E:=PartialGluing.remainingCut_smooth ..) (L:=θ) (Θ:=HH.symm) (J:=CollaredManifold.PreservesCollar.refl A) (δ:=fun x t => regluedCut_tube L U0 Q H U' x t) (regluedCut_left L U0 Q H U') μ b t)

def extendedGluing : CornerGluing (reglued L U0 Q H U' μ).toCornerCollars R.toCornerCollars W Z := by
 refine ⟨J.i,J.j,J.p ∘ (complementHomeomorph L U0 Q H U').symm,J.q,?_,?_⟩
 · refine ⟨J.pushout.closed_left,J.pushout.closed_right, fun x y => ?_,J.pushout.onto⟩
   rw [J.pushout.eq_iff]; exact exists_congr fun z => and_congr_left fun _ => iff_of_eq (congrArg (fun v => v = x) (reglued_red L U0 Q H U' μ z 0).symm)
 refine ⟨J.boundaryPushout.closed_left.comp (complementHomeomorph L U0 Q H U').symm.isClosedEmbedding,J.boundaryPushout.closed_right,fun x y => ?_, fun x => ?_⟩
 · erw [Function.comp_apply,J.boundaryPushout.eq_iff ..]; apply exists_congr; intro x₁
   refine and_congr_left fun _ => ?_
   constructor
   · intro h; apply (complementHomeomorph L U0 Q H U').symm.injective
     exact (((complement_preservesCollar L U0 Q H U').symm).map_boundary x₁).trans h
   exact fun h => ((complement_preservesCollar L U0 Q H U').symm.map_boundary x₁).symm.trans (congrArg (complementHomeomorph L U0 Q H U').symm h)
 obtain ⟨x,rfl⟩|e := J.boundaryPushout.onto x
 exact Or.inl ⟨complementHomeomorph L U0 Q H U' x,congrArg J.p ((complementHomeomorph L U0 Q H U').symm_apply_apply x)⟩; exact Or.inr e

lemma reglued_preservesGerms : K.PreservesFaceGerms (reglued L U0 Q H U' μ) (CollaredManifold.PreservesCollar.refl A).preservesGerm (complement_preservesCollar L U0 Q H U').preservesGerm (Homeomorph.refl _) :=
 ⟨Eventually.of_forall fun _x _t=> (reglued_red ..).symm,Eventually.of_forall fun _t _x=>(reglued_blue ..).symm,Diffeomorph.refl ..,fun _=>rfl⟩

omit [T2Space X] [T2Space P] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X] in
lemma complement_piece (x : Y) : (complementHomeomorph L U0 Q H U').symm (toRemainder E (InteriorCut.remainder L U0 Q H U') (inl x)) =
    C.inner.f ((transport L U0 Q U').liftPiece x) := by
  let D : CollarGluing A.collar (remainderManifold E (InteriorCut.remainder L U0 Q H U')).collar Z₀ := regluedCut L U0 Q H U'
  let D' := unionCut L U0 Q H U'
  apply L.pushout.closed_right.injective
  calc
    _ = (regluedCut L U0 Q H U').j ((complementHomeomorph L U0 Q H U') ((complementHomeomorph L U0 Q H U').symm _)) := map_rightHomeomorph (CollaredManifold.PreservesCollar.refl A).preservesGerm (regluedCut_left L U0 Q H U') _
    _ = _ := by rw [Homeomorph.apply_symm_apply]; exact PartialGluing.remainingCut_middle ..
lemma complement_collar (x) :
    let k := extendedGluing L U0 Q H U' μ
    (SuccessiveGluing.remainingCut (split L U0 Q H U' μ) (unionCut L U0 Q H U') _ μ k).i x = Q.i x := by
    intro V; refine Eq.trans (Corner.SuccessiveGluing.remainingCut_left _ _ _ _ V x) ?_
    change J.p ((complementHomeomorph L U0 Q H U').symm _) = _
    rw [complement_piece]; exact (commonChart L U0 Q U').map_liftPiece x
omit [T2Space X] [T2Space P] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X] in
lemma complement_tube (x : T.X × Gluing.Band) :
    (complementHomeomorph L U0 Q H U').symm (((pairing S T).collars (E.sum (InteriorCut.remainder L U0 Q H U'))).tube (f:=toRemainder E (InteriorCut.remainder L U0 Q H U')) x) = C.inner.f ((transport L U0 Q U').liftTube x) := by
  let p := regluedCut L U0 Q H U'; apply L.pushout.closed_right.injective
  let y := (((pairing S T).collars (E.sum (InteriorCut.remainder L U0 Q H U'))).tube (f:=toRemainder E (InteriorCut.remainder L U0 Q H U')) x)
  refine Eq.trans (show L.j ((complementHomeomorph L U0 Q H U').symm y) = p.j (complementHomeomorph L U0 Q H U' ((complementHomeomorph L U0 Q H U').symm y)) from map_rightHomeomorph (P:=L) (Q:=regluedCut L U0 Q H U') (F:=reflDiffeo (OpenManifold.mk Z₀ U)) (CollaredManifold.PreservesCollar.refl A).preservesGerm (regluedCut_left L U0 Q H U') _) ?_
  dsimp only [y]
  rw [Homeomorph.apply_symm_apply]
  obtain ⟨x,t⟩ := x
  rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
  · let w := (InteriorCut.remainder L U0 Q H U').collar.map (inr x,u)
    refine Eq.trans (congrArg p.j (((pairing S T).collars (E.sum (InteriorCut.remainder L U0 Q H U'))).pos ((pairing S T).quotientGluing _).model (x,u))) ?_
    have k := PartialGluing.remainingCut_right (unionCut L U0 Q H U') (unionCut_smooth L U0 Q H U') w
    exact k.trans (((unionCut L U0 Q H U').tube_pos (inr x) u).symm.trans ((DisjointCuts.tube_inr ..).trans ((transport L U0 Q U').gluing_tube H _)))
  · refine Eq.trans (congrArg p.j (show _ from (((pairing S T).collars (E.sum (InteriorCut.remainder L U0 Q H U'))).neg (x,u)))) ?_
    have k := PartialGluing.remainingCut_middle (unionCut L U0 Q H U') (unionCut_smooth L U0 Q H U') (E.collar.map (x,u))
    exact k.trans (((unionCut L U0 Q H U').tube_neg (inr x) u).symm.trans ((DisjointCuts.tube_inr ..).trans ((transport L U0 Q U').gluing_tube H _)))

variable [T2Space Y']
omit [T2Space Y'] in
lemma complement_formula (x : T.X × Gluing.Band) :
    let g := SuccessiveGluing.remainingCut (split L U0 Q H U' μ) (unionCut L U0 Q H U') _ μ (extendedGluing L U0 Q H U' μ)
    g.tube x = Q.tube x := by
  intros g; have Lh := complement_tube L U0 Q H U' x
  exact Eq.trans (SuccessiveGluing.remainingCut_tube _ _ _ _ _ x.1 x.2) ((congrArg J.p Lh).trans ((commonChart L U0 Q U').map_liftTube x))

omit [T2Space X] [CompactSpace S.X] [T2Space Y'] in
private lemma preservesGerms_refl : R.PreservesFaceGerms R (CollaredManifold.PreservesCollar.refl A).preservesGerm (CollaredManifold.PreservesCollar.refl C').preservesGerm (Homeomorph.refl _) :=
  ⟨Eventually.of_forall fun _ _ => rfl,Eventually.of_forall fun _ _=>rfl,Diffeomorph.refl ..,fun _=>rfl⟩

open GlueMaps
def boundaryDiffeo := GlueMaps.boundaryDiffeo J (extendedGluing L U0 Q H U' μ) (k:=(complement_preservesCollar L U0 Q H U').preservesGerm) (l:=(CollaredManifold.PreservesCollar.refl C').preservesGerm)

def gluedHomeomorph := homeomorph J (extendedGluing L U0 Q H U' μ) (reglued_preservesGerms L U0 Q H U' μ) preservesGerms_refl
omit [T2Space Y'] in
lemma gluedHomeomorph_apply (x) : gluedHomeomorph L U0 Q H U' μ x = x := by
 rcases J.pushout.onto x with ⟨x,rfl⟩|⟨y,rfl⟩
 exact GlueMaps.homeomorph_left ..;exact GlueMaps.homeomorph_right ..
omit [T2Space Y'] in
lemma boundaryDiffeo_apply (x) : InteriorCut.boundaryDiffeo L U0 Q H U' μ x = x := by
 rcases J.boundaryPushout.onto x with ⟨x,rfl⟩|⟨y,rfl⟩
 · exact (GlueMaps.boundaryDiffeo_left _ _ x).trans (congrArg J.p ((complementHomeomorph L U0 Q H U').symm_apply_apply x))
 exact GlueMaps.boundaryDiffeo_right ..
omit [T2Space Y'] in
theorem glued_preservesGerm : J.gluedManifold.PreservesCollarGerm (extendedGluing L U0 Q H U' μ).gluedManifold (InteriorCut.boundaryDiffeo L U0 Q H U' μ) (gluedHomeomorph L U0 Q H U' μ) := GlueMaps.preservesGerm ..

end

end OAI.Geometry.Manifold.Gluing.Corner.InteriorCut
