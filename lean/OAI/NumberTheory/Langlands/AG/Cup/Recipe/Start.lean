module

public import OAI.NumberTheory.Langlands.AG.Cup.Atom
public import OAI.NumberTheory.Langlands.AG.Cup.Factor
public import OAI.NumberTheory.Langlands.AG.Cup.Base
public import OAI.NumberTheory.Langlands.AG.Cup.Probe
public import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild
public import OAI.NumberTheory.Langlands.AG.Cup.SplitAPI.Split
public import OAI.NumberTheory.Langlands.AG.EulerPositive
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Helpers for the construction: cut graphs, modification lifts
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe

open Langlands
open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y T : Space k} {G : GD O} {H : GD X} {I : GD Y} {J : GD T}
  {f : X ⟶ O} {g : Y ⟶ X} {F : Map I H g} {ls : List H.lineR}
variable {d m n : ℤ} {μ ν : Degree G d} {v w : Values O}

/-- The zeros are supported on a chosen closed subscheme. -/
structure Holds (D : Stroke H) (g : Y ⟶ X) : Prop where
  closed : ClosedImm g
  sub : D.zeros ⊆ Set.range (ptMap g)

section
variable {D E : Stroke H}
variable [ChartDimAPI k] [ECyAPI k] [CycleAPI k] [FlatAPI k]
  [TotalChowAPI k] [CarrierAPI k]

lemma Holds.graph (h : Holds D g) (hx : Charted X) (hy : Charted Y) (dy : DimLE Y n)
    (hm : m = n+1) (z : ECy X m) :
    ECy.CapGraph (eulerAt D.s g) z (ECy.cap (eulerAt D.s g) n z) := by
  apply ECy.cap_graph hx hy (PQPProper.of_closedImm hy hx h.closed).rep dy
  simpa [hm] using eulerAt_degree D.L.isLine D.s h.closed.carries h.sub

lemma Holds.cap_eq (h : Holds D g) (hx : Charted X) (hy : Charted Y) (dy : DimLE Y n)
    (hm : m = n+1) {z : ECy X m} {y : ECy Y n}
    (hy' : ECy.CapGraph (eulerAt D.s g) z y) :
    ECy.cap (eulerAt D.s g) n z = y :=
  (h.graph hx hy dy hm z).unique hx hy (PQPProper.of_closedImm hy hx h.closed).rep dy hy'

variable {b : T ⟶ X} {Z : Space k}

lemma Holds.enlarge (h : Holds D g) (ht' : Holds D b) (hx : Charted X)
    (hy : Charted Y) (ht : Charted T)
    {z : ECy X m} {t : ECy T n} (a : ECy.CapGraph (eulerAt D.s b) z t)
    {j : T ⟶ Y} (e : j ≫ g = b) :
    ECy.CapGraph (eulerAt D.s g) z (ECy.push j t) := by
  rw [← eulerAt_post D.L.isLine D.s ht'.closed.carries ht'.sub
    h.closed.carries h.sub j e]
  exact a.post hx hy ht (PQPProper.of_closedImm hy hx h.closed).rep
    (proper_of_factor (.of_closedImm ht hx ht'.closed) h.closed.mono e) e

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
  [ChartDimAPI k] [ECyAPI k] [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [CarrierAPI k] in
lemma Holds.base (h : Holds D g) (B : Map J H b)
    {j : Z ⟶ Y} {i : Z ⟶ T} (p : IsPullback j i g b) :
    Holds (D.pull B) i :=
  ⟨h.closed.base p, by rw [D.zeros_pull,p.flip.range_ptMap]; exact Set.preimage_mono h.sub⟩

lemma Holds.graph_push (h : Holds D g) {B : Map J H b} {j : Z ⟶ Y} {i : Z ⟶ T}
    (hi : Holds (D.pull B) i) (hx : Charted X) (hy : Charted Y)
    (ht : Charted T) (hz : Charted Z)
    (hb : PQPProper b) (e : j ≫ g = i ≫ b)
    {t : ECy T m} {z : ECy Z n} (a : ECy.CapGraph (eulerAt (D.pull B).s i) t z) :
    ECy.CapGraph (eulerAt D.s g) (ECy.push b t) (ECy.push j z) := by
  have p := pb.isPullback g b
  obtain ⟨_,e₁,e₂⟩ := p.exists_lift j i e
  have r := h.base B p
  rw [← e₁, ECy.push_comp
    (proper_of_factor (.of_closedImm hz ht hi.closed) r.closed.mono e₂) (hb.base p.flip)]
  apply ECy.CapGraph.push (PQPProper.of_closedImm hy hx h.closed).rep hb p
  rw [eulerAt_base D.L.isLine D.s h.closed.carries h.sub]
  exact r.enlarge hi ht (hy.pb ht hx _ _) hz a e₂

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
  [ChartDimAPI k] [ECyAPI k] [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [CarrierAPI k] in
lemma Holds.mul (h : Holds D g) (k' : Holds E g) : Holds (D.mul E) g :=
  ⟨h.closed, by rw [Stroke.zeros_mul]; exact Set.union_subset h.sub k'.sub⟩

lemma Holds.add [EulerOnAPI k] (h : Holds D g) (k' : Holds E g) (hx : Charted X) (hy : Charted Y)
    (dy : DimLE Y n) (hm : m = n+1) (z : ECy X m) :
    ECy.cap (eulerAt (D.mul E).s g) n z =
      ECy.cap (eulerAt D.s g) n z + ECy.cap (eulerAt E.s g) n z := by
  apply (h.mul k').cap_eq hx hy dy hm
  have := (h.graph hx hy dy hm z).add_op (k'.graph hx hy dy hm z)
  rw [← eulerAt_tensor D.L.isLine E.L.isLine _ _ h.closed.carries h.sub k'.sub] at this
  exact this

omit [ChartChow k] [ChartDimAPI k] [ECyAPI k] in
lemma Holds.iso [EulerOnAPI k] (h : Holds D g) (he : D.Same E) :
    eulerAt D.s g = eulerAt E.s g := by
  obtain ⟨e,he⟩ := he
  rw [← he]
  exact (eulerAt_iso D.L.isLine E.L.isLine D.s h.closed.carries h.sub
    ((EQC.forget _).mapIso e)).symm

omit [Orientation k] [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [CarrierAPI k] in
/-- Strict lifting through a graph modification (adapting `Well.lift_top`). -/
lemma modification (hx : Charted X) (dx : DimLE X m)
    {U : Set X.Pt} (hu : IsOpen U) (hd : Dense U)
    (hy : Charted Y) (hf : PQPProper g) (hi : IsoAbove g U)
    (hden : Dense (ptMap g ⁻¹' U)) (z : ECy X m) :
    DimLE Y m ∧ ∃ y, ECy.push g y = z := by
  let V := ptMap g ⁻¹' U
  have s := locus.pb g U
  have a : OpenImm (locus.incl U) := openImm_onSet hu
  have b : OpenImm (locus.incl V) := openImm_onSet (hu.preimage (continuous_ptMap g))
  have ca := hx.openImm a
  have cb := hy.openImm b
  have := hi.base_isIso s (range_ptMap_onSet _).le
  have hd' := cb.dimLE_etale hx ((OpenImm.of_isIso (locus.preMap g U)).etale.comp a.etale) dx
  have dr : DenseRange (ptMap (locus.incl V)) := hden.mono (range_ptMap_onSet V).ge
  have dy := cb.dimLE_dense hy dr hd'
  obtain ⟨η,e⟩ := ECy.pull_surjective hy cb b.etale dy b.injective
    (ECy.pull (locus.preMap g U) (ECy.pull (locus.incl U) z))
  refine ⟨dy,η,ECy.pull_injective hx ca a.etale dx ?_ ?_⟩
  · rintro p hp
    apply (range_ptMap_onSet _).ge
    by_contra hn
    have sm : Slim Uᶜ (m-1) :=
      .of_dense hx (by simpa) hu.isClosed_compl (by simpa)
    exact sm.miss (x := p) (by simpa) hn
  · rw [ECy.pull_push hf a.etale s, e, ECy.push_pull_iso]

end

class Kit (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] :
    Prop where
  toChartDimAPI : ChartDimAPI k
  toECyAPI : ECyAPI k
  toCycleAPI : CycleAPI k
  toFlatAPI : FlatAPI k
  toEulerAPI : EulerAPI k
  toCarrierAPI : CarrierAPI k
  toChernAPI : ChernAPI k
  toTotalChowAPI : TotalChowAPI k
  toEulerOnAPI : EulerOnAPI k
  toECyEulerAPI : ECyEulerAPI k
  toSplitAPI : SplitAPI k

/-- A stage to which we can apply the intersection machinery, in degree n. -/
structure Visit (G : GD O) (H : GD X) (f : X ⟶ O) (n : ℤ) : Prop extends Stage G H f where
  fresh : H.Fresh
  dim : DimLE X n

/-- Transition, recording the dimension of the domain only. -/
structure Leg {g : Y ⟶ X} (F : Map I H g) (n : ℤ) : Prop where
  charted : Charted Y
  dim : DimLE Y n
  proper : PQPProper g
  cart : Cart F

abbrev Ports (ls : List H.lineR) := ∀ x ∈ ls, x ∈ port H
abbrev Weaks (ls : List H.lineR) := ∀ x ∈ ls, x ∈ H.weak
abbrev lines (F : Map I H g) (ls : List H.lineR) := ls.map (linePull F)

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]

lemma Ports.pull (h : Ports ls) (F : Map I H g) : Ports (lines F ls) :=
  port_list_pull F h

lemma Weaks.pull (h : Weaks ls) (F : Map I H g) : Weaks (lines F ls) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact weak_pull F (h y hy)

lemma Ports.cons {x : H.lineR} (hx : x ∈ port H) (h : Ports ls) :
    Ports (x :: ls) := List.forall_mem_cons.mpr ⟨hx,h⟩

lemma Leg.stage (h : Leg F n) : Stage H I g :=
  ⟨h.charted,h.proper,_,h.cart⟩

variable [ChartDimAPI k]

lemma Visit.next (h : Visit G H f m) (hF : Leg F n) :
    Visit G I (g ≫ f) n :=
  ⟨hF.stage.comp h.toStage, hF.cart.fresh h.fresh,hF.dim⟩

lemma Visit.leg (h : Visit G H f m) {s} (hc : IsClosed s)
    (hs : H.Stable s) (hd : Slim s n) : Leg (redMap H s) n :=
  let r := stage_red h.charted h.fresh.toAiry hc hs
  ⟨r.charted, hd.dim_red h.charted hc, r.proper, cart_red h.charted h.fresh.toAiry hc hs⟩

lemma Visit.port {P : H.lineR → Prop} (h : Visit G H f m)
    (w : Whole X m) {x} (hx : x ∈ port H)
    (zero : P 0)
    (step : ∀ a b (r : ℝ), a ∈ port H → b ∈ port H → P a → P b → P (a + r • b))
    (stroke : ∀ D : Stroke H, D.cl ∈ port H → Slim D.zeros (m-1) → P D.cl) : P x := by
  obtain ⟨p,_,hp⟩ := w
  refine port_induction h.charted hp hx zero (fun _ a _ b i j r ↦ step _ _ r a b i j)
    (fun D a d ↦ stroke D a (.of_dense h.charted (by simpa using h.dim) D.closed d))

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
