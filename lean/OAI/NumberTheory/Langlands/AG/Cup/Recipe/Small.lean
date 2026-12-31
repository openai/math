module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Start

/-!
# Computing a stage cut with small image

Key step in proving the vertical symmetry law.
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

structure Couple (G : GD O) (v w : Values O) : Prop where
  fresh : G.Fresh
  now : Covariant G v
  prev : Covariant G w
  cuts : Cuts G v w

variable {b : T ⟶ Y} {B : Map J I b}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] in
lemma lines_trans (B : Map J I b) (F : Map I H g) (ls : List H.lineR) :
    lines B (lines F ls) = lines (B.trans F) ls :=
  Agree.list (U := B.trans F) ⟨rfl,rfl⟩ _

variable [Kit k]

lemma Leg.trans (h : Leg B n) (l : Leg F m) : Leg (B.trans F) n :=
  ⟨h.charted,h.dim,h.proper.comp l.proper,h.cart.trans l.cart⟩

namespace Couple

variable {R : Space k} {K : GD R} {j : R ⟶ X} {A : Map K H j}

/-- Functional on a stage, with tail from the fixed stage X. -/
abbrev onStage (w : Values O) (f : X ⟶ O) (ls : List H.lineR)
    (A : Map K H j) : Probe R :=
  fun _ ↦ w.app K (j ≫ f) (lines A ls)

variable (c : Couple G v w) (hx : Visit G H f n) (hl : Ports ls)
  (r : Leg A (n-1)) (hj : ClosedImm j)
include c hx hl r hj

lemma proper_cut (l : Leg F n) {D : Stroke I} (p : D.cl ∈ port I)
    (k' : Leg B (n-1)) (h : Holds D b) {u : T ⟶ R} (e : u ≫ j = b ≫ g) (z : ECy Y n) :
    v.app I (g ≫ f) (D.cl :: lines F ls) z =
      onStage w f ls A _ (ECy.push u (ECy.cap (eulerAt D.s b) (n-1) z)) := by
  obtain ⟨U,hU,a⟩ := (k'.cart.trans l.cart).factor r.cart hj.mono e
  unfold onStage
  rw [c.cuts.cut (hx.next l).toStage l.dim k'.charted k'.dim (by simp)
      h.closed B k'.cart D h.sub p (hl.pull _),
    c.prev.push (hx.next r).toStage r.dim k'.charted k'.dim
      (proper_of_factor (k'.proper.comp l.proper) hj.mono e) U hU (hl.pull _),
    ← Category.assoc u,e,Category.assoc]
  simp only [lines,a.list]
  have e' := lines_trans B F ls; unfold lines at e'; rw [e']

lemma proper_graph (l : Leg F n) {D : Stroke I} (p : D.cl ∈ port I)
    (sm : Slim D.zeros (n-1)) {u : Y ⟶ R} (e : u ≫ j = g) (z : ECy Y n) :
    v.app I (g ≫ f) (D.cl :: lines F ls) z =
      Probe.hit (Probe.pull u (onStage w f ls A)) D.cl n z := by
  have b := (hx.next l).leg D.closed D.stable sm
  have h : Holds D (Y.red D.zeros).ι := ⟨l.charted.red_closed D.closed,(range_red _).ge⟩
  have hu := proper_of_factor l.proper hj.mono e
  have hm : n = (n-1)+1 := by simp
  rw [c.proper_cut hx hl r hj l p b h (u := _ ≫ u) (by rw [Category.assoc,e]),
    Probe.hit_cut l.charted b.charted h.closed D h.sub hm _
      (h.graph l.charted b.charted b.dim hm z),
    ← Probe.pull_comp hu b.proper]
  rfl

lemma full_graph (l : Leg F n) {D : Stroke I} (p : D.cl ∈ port I)
    (hy : Whole Y n) {u : Y ⟶ R} (e : u ≫ j = g) (z : ECy Y n) :
    v.app I (g ≫ f) (D.cl :: lines F ls) z =
      onStage w f ls A _ (ECy.push u (ECy.cap (eulerAt D.s (𝟙 Y)) (n-1) z)) := by
  let φ := Probe.pull u (onStage w f ls A)
  have h : Holds D (𝟙 Y) :=
    ⟨.of_isIso _, fun y _ ↦ ⟨y,ptMap_id _⟩⟩
  suffices v.app I (g ≫ f) (D.cl :: lines F ls) z = Probe.hit φ D.cl n z by
    rw [this, Probe.hit_cut l.charted l.charted h.closed D h.sub (sub_add_cancel n 1).symm _
      (ECy.cap_id_graph (by
        simpa using eulerAt_degree D.L.isLine D.s h.closed.carries h.sub) z)]
    simp only [φ,Probe.pull,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,ECy.push_id]
  refine (hx.next l).port hy p
    (P := fun x ↦ v.app I (g ≫ f) (x :: lines F ls) z = Probe.hit φ x n z)
    (by simp [Values.zero])
    (fun _ _ _ _ _ i k ↦ by simp [Values.add,Values.smul,i,k]) ?_
  intro E p sm
  exact c.proper_graph hx hl r hj l p sm e z

/-- Cutting with small image. The support need not itself have small
dimension. We produce a cap graph and evaluate its push to the small
image stage. -/
lemma small_graph (l : Leg F n) {D : Stroke I} (p : D.cl ∈ port I)
    (h : Holds D b) (ht : Charted T) {u : T ⟶ R} (e : u ≫ j = b ≫ g) (z : ECy Y n) :
    ∃ t : ECy T (n-1), ECy.CapGraph (eulerAt D.s b) z t ∧
      v.app I (g ≫ f) (D.cl :: lines F ls) z = onStage w f ls A _ (ECy.push u t) := by
  apply Atom.whole_induction l.charted l.dim (hx.next l).fresh z (P := fun z ↦
    ∃ t : ECy T (n-1), ECy.CapGraph (eulerAt D.s b) z t ∧
      v.app I (g ≫ f) (D.cl :: lines F ls) z = onStage w f ls A _ (ECy.push u t))
  · exact ⟨0,.zero _,by simp⟩
  · rintro _ _ ⟨t,i,a⟩ ⟨t',i',a'⟩
    exact ⟨_,i.add i',by rw [map_add,map_add,map_add,a,a']⟩
  intro Z L q hz dz wz hq Q cQ z
  have leg : Leg Q n := ⟨hz,dz,.of_closedImm hz l.charted hq,cQ⟩
  have l' := leg.trans l
  have hu := proper_of_factor ((PQPProper.of_closedImm ht l.charted h.closed).comp l.proper)
    hj.mono e
  rw [c.now.push (hx.next l).toStage l.dim hz dz leg.proper Q cQ ((hl.pull F).cons p),
    List.map_cons,← Category.assoc,← D.cl_pull]
  have eq := lines_trans Q F ls
  unfold lines at eq ⊢
  rw [eq]
  let E := D.pull Q
  have pe : E.cl ∈ port L := (D.cl_pull Q).symm ▸ port_pull p Q
  obtain ⟨a,da,ha⟩ := wz
  by_cases hae : a ∈ E.zeros
  · obtain ⟨t,et⟩ := h.closed.exists_lift hz.reduced q (by
      rintro _ ⟨y,rfl⟩
      apply h.sub
      change y ∈ ptMap q ⁻¹' D.zeros
      rw [← D.zeros_pull Q]
      exact closure_minimal (Set.singleton_subset_iff.mpr hae) E.closed (ha y))
    have eqn : (t ≫ u) ≫ j = q ≫ g := by
      rw [Category.assoc,e,← Category.assoc,et]
    have h' : Holds E (𝟙 Z) := ⟨.of_isIso _,fun y _ ↦ ⟨_,ptMap_id _⟩⟩
    refine ⟨_,h.graph_push h' l.charted ht hz hz leg.proper
      (et.trans (Category.id_comp _).symm)
      (ECy.cap_id_graph (by
        simpa using eulerAt_degree E.L.isLine E.s h'.closed.carries h'.sub) z), ?_⟩
    rw [← ECy.push_comp (proper_of_factor leg.proper h.closed.mono et) hu]
    exact c.full_graph hx hl r hj l' pe ⟨a,da,ha⟩ eqn z
  · have sm : Slim E.zeros (n-1) :=
      .of_dense hz (by simpa) E.closed (ha.mono (Set.singleton_subset_iff.mpr hae))
    have l'' := (hx.next l').leg E.closed E.stable sm
    let i := (Z.red E.zeros).ι
    obtain ⟨t,et⟩ := h.closed.exists_lift l''.charted.reduced (i ≫ q) (by
      rintro _ ⟨y,rfl⟩
      rw [ptMap_comp]
      exact h.sub ((D.zeros_pull Q).le ((range_red E.zeros).le ⟨y,rfl⟩)))
    have eqn : (t ≫ u) ≫ j = i ≫ q ≫ g := by
      rw [Category.assoc,e,← Category.assoc,et,Category.assoc]
    have h' : Holds E i := ⟨hz.red_closed E.closed,(range_red _).ge⟩
    refine ⟨_,h.graph_push h' l.charted ht hz l''.charted leg.proper et
      (h'.graph hz l''.charted l''.dim (by simp) z),?_⟩
    rw [← ECy.push_comp (proper_of_factor (l''.proper.comp leg.proper) h.closed.mono et) hu]
    exact c.proper_cut hx hl r hj l' pe l'' h' eqn z

end Couple

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
