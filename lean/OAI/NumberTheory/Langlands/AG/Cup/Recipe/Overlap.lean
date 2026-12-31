module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Small

/-!
# Commuting vertical cuts when their overlap has small image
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

variable {i : Y ⟶ T} {S : Map I J i} {D E : Stroke J}

/-- Vertical data for comparison. -/
structure Fits (S : Map I J i) (D : Stroke J) : Prop extends Holds D i where
  port : linePull S D.cl ∈ Cup.port I

/-- One side of the vertical identity. -/
def side (v : Values O) (f : Y ⟶ O) (ls : List I.lineR) (S : Map I J i)
    (z : ECy T (n+1)) (D E : Stroke J) : ℝ :=
  v.app I f (linePull S E.cl :: ls) (ECy.cap (eulerAt D.s i) n z)

variable [Kit k]

namespace Couple

variable {R U V Z : Space k} {K : GD R} {L : GD U} {j : R ⟶ X} {A : Map K H j}
  {a : U ⟶ Y} {B : Map L I a} {b : V ⟶ T} {d₁ : Z ⟶ U} {d₂ : Z ⟶ V}

variable (hx : Visit G H f n) (hl : Ports ls) (l : Leg F n)

include hx l in
private lemma support (hD : Fits S D) :
    ∃ (U : Space k) (L : GD U) (a : U ⟶ Y) (B : Map L I a),
      Leg B n ∧ Holds D (a ≫ i) ∧ Set.range (ptMap a) = ptMap i ⁻¹' D.zeros := by
  let D' := D.pull S
  refine ⟨_,_,_,_,(hx.next l).leg D'.closed D'.stable (.of_dim l.dim _),
    ⟨(l.charted.red_closed D'.closed).comp hD.closed,?_⟩,(range_red _).trans (D.zeros_pull S)⟩
  intro p hp
  obtain ⟨q,rfl⟩ := hD.sub hp
  obtain ⟨y,rfl⟩ := (range_red D'.zeros).ge ((D.zeros_pull S).ge (show q ∈ _ from hp))
  exact ⟨y,ptMap_comp ..⟩

variable (ht : Charted T)
include hx hl l ht

private lemma side_graph (c : Couple G v w) (r : Leg A (n-1)) (hj : ClosedImm j)
    (hD : Fits S D) (hE : Fits S E) (z : ECy T (n+1))
    (k' : Leg B n) (h : Holds D (a ≫ i)) (hb : Holds E b)
    (hz : Charted Z) (p : IsPullback d₁ d₂ (a ≫ i) b)
    {u : Z ⟶ R} (e : u ≫ j = d₁ ≫ a ≫ g)
    {o : Z ⟶ T} (eqn : d₁ ≫ (a ≫ i) = o) :
    ∃ t : ECy Z (n-1),
      ECy.CapGraph ((eulerAt D.s _).thenAs ((eulerAt E.s _).base p.flip) eqn) z t ∧
      side v (g ≫ f) (lines F ls) S z D E = onStage w f ls A _ (ECy.push u t) := by
  have gr := h.graph ht k'.charted k'.dim rfl z
  have h' := hb.base (B.trans S) p.flip
  have hp : (E.pull (B.trans S)).cl ∈ port L := by
    rw [E.cl_pull,linePull_trans]
    exact port_pull hE.port B
  obtain ⟨t,hg,eq⟩ := c.small_graph hx hl r hj (k'.trans l) hp h' hz e
    (ECy.cap (eulerAt D.s (a ≫ i)) n z)
  refine ⟨t,?_,?_⟩
  · rw [eulerAt_base E.L.isLine E.s hb.closed.carries hb.sub]
    exact gr.thenAs ht k'.charted hz (PQPProper.of_closedImm k'.charted ht h.closed).rep
      (PQPProper.of_closedImm hz k'.charted h'.closed).rep hg eqn
  · rw [side,hD.toHolds.cap_eq ht l.charted l.dim rfl
        (hD.toHolds.enlarge h ht l.charted k'.charted gr (j := a) rfl),
      c.now.push (hx.next l).toStage l.dim k'.charted k'.dim k'.proper B k'.cart
        ((hl.pull F).cons hE.port), List.map_cons,← eq,E.cl_pull,linePull_trans,
      Category.assoc,← lines_trans]

omit hl ht in
private lemma anchorAux (s : Set Y.Pt) (hc : IsClosed s) (hs : I.Stable s)
    (sm : Slim (ptMap g '' s) (n-1)) :
    ∃ (R : Space k) (K : GD R) (j : R ⟶ X) (A : Map K H j),
      Leg A (n-1) ∧ ClosedImm j ∧ ptMap g '' s ⊆ Set.range (ptMap j) := by
  have c := l.proper.universallyClosed.isClosedMap s hc
  have e : ptMap g '' s = Set.range (ptMap ((Y.red s).ι ≫ g)) := by
    conv_lhs => rhs; rw [← range_red s]
    ext; simp [ptMap_comp]
  have st : H.Stable (ptMap g '' s) :=
    e ▸ (((hx.next l).leg hc hs (.of_dim l.dim _)).trans l).cart.stable
  exact ⟨_,_,_,_,hx.leg c st sm,hx.charted.red_closed c,(range_red _).ge⟩

/-- Vertical symmetry for small image of the overlap. -/
lemma overlap (c : Couple G v w)
    {T₀ : Space k} (ht₀ : Charted T₀) {q : T ⟶ T₀} {i₀ : X ⟶ T₀}
    (hq : PQPProper q) (hi : PQPProper i₀) (e : i ≫ q = g ≫ i₀)
    (hD : Fits S D) (hE : Fits S E)
    (sm : Slim (ptMap g '' (ptMap i ⁻¹' (D.zeros ∩ E.zeros))) (n-1))
    (z : ECy T (n+1)) :
    side v (g ≫ f) (lines F ls) S z D E =
      side v (g ≫ f) (lines F ls) S z E D := by
  rw [Set.preimage_inter, ← D.zeros_pull S, ← E.zeros_pull S] at sm
  obtain ⟨R, K, j, A, r, hj, hr⟩ := anchorAux hx l _
    ((D.pull S).closed.inter (E.pull S).closed)
    (fun p ↦ and_congr ((D.pull S).stable p) ((E.pull S).stable p)) sm
  rw [D.zeros_pull,E.zeros_pull] at hr
  obtain ⟨U,_,a,_,l₁,h₁,e₁⟩ := support hx l hD
  obtain ⟨V,_,b,_,l₂,h₂,e₂⟩ := support hx l hE

  have p := pb.isPullback (a ≫ i) (b ≫ i)
  let d := pb.fst (a ≫ i) (b ≫ i)
  let d' := pb.snd (a ≫ i) (b ≫ i)
  have pd : d ≫ a = d' ≫ b := by
    have := hD.closed.mono
    apply (cancel_mono i).mp
    rw [Category.assoc,Category.assoc]; exact p.w
  have hz := l₁.charted.pb l₂.charted ht (a ≫ i) (b ≫ i)
  obtain ⟨u,eu⟩ := hj.exists_lift hz.reduced (d ≫ a ≫ g) (by
    rintro _ ⟨x,rfl⟩
    rw [← Category.assoc,ptMap_comp]
    refine hr (Set.mem_image_of_mem _ ⟨?_,?_⟩)
    · rw [ptMap_comp]
      exact e₁.le ⟨_,rfl⟩
    · rw [pd,ptMap_comp]
      exact e₂.le ⟨_,rfl⟩)
  have eu' : u ≫ j = d' ≫ b ≫ g := by
    rw [eu,← Category.assoc,pd,Category.assoc]
  obtain ⟨t₁,g₁,w₁⟩ := c.side_graph hx hl l ht r hj hD hE z l₁ h₁ h₂ hz p eu rfl
  obtain ⟨t₂,g₂,w₂⟩ := c.side_graph hx hl l ht r hj hE hD z l₂ h₂ h₁ hz p.flip eu' p.w.symm
  have pa := PQPProper.of_closedImm l₁.charted ht h₁.closed
  have pb := PQPProper.of_closedImm l₂.charted ht h₂.closed
  rw [← Op.interchange _ _ (pa.rep.brep l₁.charted ht)
    (pb.rep.brep l₂.charted ht) p rfl p.w.symm] at g₁
  have hu := proper_of_factor ((pb.base p.flip).comp (l₁.proper.comp l.proper)) hj.mono eu
  have eqn : (d ≫ (a ≫ i)) ≫ q = u ≫ (j ≫ i₀) := by
    rw [← Category.assoc u,eu]
    simp only [Category.assoc,e]
  rw [w₁,w₂,g₁.unique_push ht₀ r.charted r.dim hq.rep (r.proper.comp hi).rep hu eqn g₂]

end Couple

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
