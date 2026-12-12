module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Data
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Localization
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Connectedness
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen

/-!
# Realizing a leaf
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

variable {E}

-- As AG Imm.of_comp.
open _root_.AlgebraicGeometry in
omit [DomainLaws] [PureDomainLaws] in
lemma open_cancel {X Y Z : Type} [Var X] [Var Y] [Var Z] {f : X → Y} {g : Y → Z}
    (hg : OpenImm g) (h : OpenImm (g ∘ f)) : OpenImm f := by
  have m := hg.imm.morph_comp_iff.mp h.morph
  have := hg.prop
  have e : IsOpenImmersion (hg.morph.comp m).arrow.hom := h.prop
  rw [hg.morph.arrow_comp m,SFT.comp_hom] at e
  exact .of_morph m (IsOpenImmersion.of_comp _ hg.morph.arrow.hom)

private lemma page {W : AffineChart E} {a : W.Pt → k.C.T}
    (o : OpenImm a) (m : ∀ p, a p ∈ k.P.U)
    (z : k.P.I → W.A) (hz : ∀ p : W.Pt, p ∘ z = k.P.z (a p)) :
    Charted E z ∧ ∃ (V : AffineChart.Away W (∏ i ∈ k.P.b, z i)) (f : V.U.Pt → B.X),
      OpenImm f ∧ ∀ p, k.C.u (f p) = a (V.loc.pt p) := by
  have c : Charted E z := by
    refine charted_hall W.H fun p => ?_
    rw [funext hz]
    exact (o.etaleCoord_iff.mpr (k.P.chart (m p)).coord).holIsoAt
  obtain ⟨V⟩ := AffineChart.away (c.prod_ne k.P.b)
  have (p : V.U.Pt) : a (V.loc.pt p) ∈ range k.C.u := by
    obtain ⟨_,h,_,k'⟩ := mem_znhds.mp (k.P.chart (m (V.loc.pt p))).mem
    refine (h k').mpr ?_
    rw [← hz]
    have t : V.loc.pt p (∏ i ∈ k.P.b, z i) ≠ 0 := (V.unit.map p).ne_zero
    rw [map_prod, Finset.prod_ne_zero_iff] at t
    exact t
  choose f hf using this
  exact ⟨c,V,f, open_cancel k.C.openImm
    ((o.comp V.openImm).congr fun p => (hf p).symm),hf⟩

lemma ev_leaf (w : Snip k.C.T) (m : ∀ p, w.j p ∈ k.P.U)
    {l : Fieldlet} (M : Model (qmodel w.T) l) :
    ∀ᶠ b in atTop, ∀ (h : l ≤ b) (D : Display (M.raise h)),
      ∃ (L : Leaf b.E k) (f : Hom D.U.H L.W.H), Charted b.E L.z ∧
        ∀ p, L.canvas (f.pt p) = w.j (D.map p) := by
  have z : QMorph (k.P.z ∘ w.j) :=
    .of_qmorphAt fun p => (k.P.qz (m p)).comp (w.map.qmorphAt _)
  have a i r t : QMorph (fun p => k.P.A i (w.j p) r t) :=
    .of_qmorphAt fun p => (k.P.qA (m p) ..).comp (w.map.qmorphAt _)
  have g r t : QMorph (fun p => k.P.P (w.j p) r t) :=
    .of_qmorphAt fun p => (k.P.qP (m p) ..).comp (w.map.qmorphAt _)

  filter_upwards [M.ev_vec z,
    eventually_all.mpr (fun i => M.ev_mat (p := k.P.A i ∘ w.j) (a i)),
    M.ev_mat (p := k.P.P ∘ w.j) g,
    M.ev_open B.shell.M w.map k.rational.u k.C.openImm] with b z' a' g' j h D

  obtain ⟨Z,hz⟩ := z' h D
  choose A ha using fun i => a' i h D
  obtain ⟨G,hg⟩ := g' h D
  have o := w.op.comp D.openImm
  obtain ⟨c,V,f,op,eq⟩ := page k o (fun _ => m _) Z hz
  exact ⟨⟨D.U,_,w.map.comp D.qmorph,o,fun _ => m _,Z,hz,A,
    fun p i => ha i p,G,hg,V,f,op,eq,j h D _ V.loc f eq⟩,
    Hom.id D.U.H,c,fun _ => rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
