module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Overlap
public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Dance
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-!
# Induction proving vertical symmetry
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe
open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y T : Space k} {G : GD O} {H : GD X} {I : GD Y} {J : GD T}
  {f : X ⟶ O} {g : Y ⟶ X} {F : Map I H g} {ls : List H.lineR}
variable {d m n : ℤ} {μ ν : Degree G d} {v w : Values O}
attribute [local instance]
  Kit.toChartDimAPI Kit.toECyAPI Kit.toCycleAPI Kit.toFlatAPI Kit.toEulerAPI
  Kit.toCarrierAPI Kit.toChernAPI Kit.toTotalChowAPI Kit.toEulerOnAPI Kit.toECyEulerAPI
  Kit.toSplitAPI

variable {i : Y ⟶ T} {S : Map I J i} {D E A B C : Stroke J}

section
omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]

lemma Fits.iso (h : Fits S D) (a : A.Same D) : Fits S A :=
  ⟨⟨h.closed,a.zeros_eq.le.trans h.sub⟩, by rw [a.cl_eq]; exact h.port⟩

lemma Fits.split (h : Fits S (A.mul C)) (b : Fits S (B.mul C))
    (hne : Disjoint A.zeros B.zeros) :
    Fits S A ∧ Fits S B ∧ Fits S C := by
  have ha := h.sub; have hb := b.sub
  rw [Stroke.zeros_mul] at ha hb
  have a := h.port; have b := b.port
  rw [Stroke.cl_mul,map_add] at a b
  have ap := (A.pull S).mem_port (B.pull S) (by
    rw [A.cl_pull,B.cl_pull]; simpa using (Cup.port I).sub_mem a b) (by
    rw [A.zeros_pull,B.zeros_pull]; exact hne.preimage _)
  rw [A.cl_pull] at ap
  have cp : linePull S C.cl ∈ Cup.port I := by
    simpa using (Cup.port I).sub_mem a ap
  have bp : linePull S B.cl ∈ Cup.port I := by
    simpa using (Cup.port I).sub_mem b cp
  exact ⟨⟨⟨h.closed, Set.subset_union_left.trans ha⟩,ap⟩,
    ⟨⟨h.closed, Set.subset_union_left.trans hb⟩,bp⟩,
    ⟨h.closed, Set.subset_union_right.trans ha⟩,cp⟩
end

variable [Kit k]

private lemma expand_side (hy : Charted Y) (dy : DimLE Y n) (ht : Charted T)
    (h : Fits S A) (hc : Fits S C)
    (a : (A.mul C).Same D) (b : (B.mul C).Same E)
    {f : Y ⟶ O} {ls : List I.lineR} (z : ECy T (n+1)) :
    side v f ls S z D E =
      (side v f ls S z A B + side v f ls S z A C) +
        (side v f ls S z C B + side v f ls S z C C) := by
  unfold side
  rw [← b.cl_eq,Stroke.cl_mul,map_add,
    ← (h.toHolds.mul hc.toHolds).iso a,h.toHolds.add hc.toHolds ht hy dy rfl,map_add,
    v.add,v.add]

section Lift

variable {T' Y' : Space k} {J' : GD T'} {I' : GD Y'}
  {i' : Y' ⟶ T'} {S' : Map I' J' i'}
  {p : T' ⟶ T} {b : Y' ⟶ Y} {P : Map J' J p} {R : Map I' I b}
  (sq : IsPullback b i' i p) (a : Agree (S'.trans P) (R.trans S))
include sq a

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] [Kit k] in
lemma Fits.pull (h : Fits S D) : Fits S' (D.pull P) :=
  ⟨h.toHolds.base P sq, by
    rw [D.cl_pull,a.line_trans,linePull_trans]; exact port_pull h.port R⟩

lemma Couple.transfer (c : Couple G v w)
    (hx : Visit G H f n) (hl : Ports ls) (l : Leg F n) (r : Leg R n)
    (ht : Charted T) (ht' : Charted T') (hp : PQPProper p)
    (hD : Fits S D) (hE : Fits S E) (z : ECy T' (n+1)) :
    side v (g ≫ f) (lines F ls) S (ECy.push p z) D E =
      side v ((b ≫ g) ≫ f) (lines (R.trans F) ls) S' z (D.pull P) (E.pull P) := by
  have h := (hD.pull sq a).toHolds
  rw [side,side,hD.toHolds.cap_eq ht l.charted l.dim rfl
      (hD.toHolds.graph_push h ht l.charted ht' r.charted hp sq.w
        (h.graph ht' r.charted r.dim rfl z)),
    c.now.push (hx.next l).toStage l.dim r.charted r.dim r.proper R r.cart
      ((hl.pull _).cons hE.port),
    List.map_cons,E.cl_pull,a.line_trans,linePull_trans,Category.assoc,← lines_trans]

end Lift

namespace Couple

open Langlands

variable {T₀ : Space k} {U : Set T₀.Pt} {q : T ⟶ T₀} {i₀ : X ⟶ T₀}

lemma dancing (c : Couple G v w)
    (hx : Visit G H f n) (hl : Ports ls) (ht₀ : Charted T₀)
    (ho : IsOpen U) (hi₀ : ClosedImm i₀)
    (s : Dance n U q D E) :
    Charted T → DimLE T (n+1) → PQPProper q → Dense (ptMap q ⁻¹' U) →
    ∀ {Y : Space k} {I : GD Y} {g : Y ⟶ X} {F : Map I H g} {i : Y ⟶ T} {S : Map I J i},
    Leg F n → i ≫ q = g ≫ i₀ → Set.range (ptMap i) = ptMap q ⁻¹' Uᶜ →
    Fits S D → Fits S E →
    ∀ z : ECy T (n+1),
      side v (g ≫ f) (lines F ls) S z D E =
      side v (g ≫ f) (lines F ls) S z E D := by
  have hi := PQPProper.of_closedImm hx.charted ht₀ hi₀
  induction s with
  | @tiny T J q D E sm =>
    intro ht _ hq _ Y I g F i S l e _ hD hE z
    refine c.overlap hx hl l ht ht₀ hq hi e hD hE ?_ z
    apply Slim.of_miss (by simpa using hx.dim)
    rintro _ ⟨y,hy,rfl⟩ dy
    apply sm.miss ((hx.charted.hasDim_immersion ht₀ (ChartDimAPI.closed_immersion hi₀) _).mpr dy)
    rw [← ptMap_comp, ← e,ptMap_comp]
    exact ⟨_,hy,rfl⟩
  | @split T T' J q D E p P A B C ht' hp iso hd a b ne _ _ ih jh =>
    intro ht dt hq dense Y I g F i S l e range hD hE z
    obtain ⟨dt',z,rfl⟩ := modification ht dt (ho.preimage (continuous_ptMap q)) dense
      ht' hp iso (by
        have k : ptMap p ⁻¹' (ptMap q ⁻¹' U) = ptMap (p ≫ q) ⁻¹' U := by ext; simp
        rw [k]; exact hd) z
    have sq := (pb.isPullback p i).flip
    let S' := (P.equivariant_pull S).map
    have eq : Agree (S'.trans P.map) ((P.pull S).map.trans S) := ⟨sq.w.symm,rfl⟩
    have d := hD.pull sq eq
    have d' := hE.pull sq eq
    obtain ⟨ha,hb,hc⟩ := (d.iso a).split (d'.iso b) ne
    have rg : Set.range (ptMap (pb.fst p i)) = ptMap (p ≫ q) ⁻¹' Uᶜ := by
      rw [sq.flip.range_ptMap,range]; ext; simp
    have hy := ht'.pb l.charted ht p i
    have r : Leg (P.pull S).map n := by
      refine ⟨hy,?_,hp.base sq.flip,.action _⟩
      refine Slim.dimLE (.of_dense ht' dt' d.closed.pt.isClosed_range ?_) hy ht'
        (ChartDimAPI.closed_immersion d.closed)
      rw [rg,Set.preimage_compl,compl_compl]; exact hd
    have e' : pb.fst p i ≫ p ≫ q = (pb.snd p i ≫ g) ≫ i₀ := by
      rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
    have k := r.trans l
    have pp := hp.comp hq
    rw [c.transfer sq eq hx hl l r ht ht' hp hD hE,
      c.transfer sq eq hx hl l r ht ht' hp hE hD,
      expand_side hy r.dim ht' ha hc a b, expand_side hy r.dim ht' hb hc b a,
      ih ht' dt' pp hd k e' rg ha hc,
      jh ht' dt' pp hd k e' rg hb hc,
      c.overlap hx hl k ht' ht₀ pp hi e' ha hb (by
        rw [Set.disjoint_iff_inter_eq_empty.mp ne,Set.preimage_empty,Set.image_empty]
        apply Slim.of_miss (by simpa using hx.dim); simp)]
    abel

lemma swap (c : Couple G v w) (win : Dances k) : Swap G v where
  vertical := by
    intro X T H J f i m n hx dx ht dt hm ha hi hd S D E hD hE pD pE ls hl z
    subst m
    have ho := hi.pt.isClosed_range.isOpen_compl
    have s := win ht dt ha ho hd
      (Set.disjoint_left.mpr fun _ i j ↦ i (hD j)) (Set.disjoint_left.mpr fun _ i j ↦ i (hE j))
      (D := D) (E := E)
    have b : Visit G H f n := ⟨hx,hx.fresh c.fresh,dx⟩
    have l : Leg (GD.refl H) n :=
      ⟨hx.charted,dx,(Stage.refl H hx.charted).proper,.refl _⟩
    have idpt : ptMap (𝟙 T) = id := funext fun x ↦ ptMap_id _
    have a := c.dancing b hl ht ho hi s ht dt (Stage.refl J ht).proper
      (by simpa [idpt]) (S := S) l (by simp) (by simp [idpt])
      ⟨⟨hi,hD⟩,pD⟩ ⟨⟨hi,hE⟩,pE⟩ z
    have e : lines (GD.refl H) ls = ls :=
      (List.map_congr_left (g := id) fun x _ ↦ linePull_refl x).trans (List.map_id _)
    rw [Category.id_comp,e] at a
    exact a

end Couple

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
