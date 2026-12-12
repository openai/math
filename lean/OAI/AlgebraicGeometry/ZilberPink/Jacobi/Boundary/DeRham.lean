module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.AffineOpens

/-!
# Spreading the de Rham data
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
variable {sng k} [HodgeRealization] (u : Passage sng k) (c : IntegralCoordinates sng.toScore)

variable {u c}

lemma Prep.ev_tune (p : Prep u c) {l : Fieldlet} (M : Model (qmodel p.x.T) l) :
    ∀ᶠ b in atTop, ∀ (h : l ≤ b) (D : Display (M.raise h)) (r : Scene b.E sng k)
      (f : Hom r.X.H D.U.H),
      (∀ x, r.ash x = u.v (p.x.j (D.map (f.pt x)))) →
      (∀ x : r.X.Pt, x ∘ r.w = u.w (p.x.j (D.map (f.pt x)))) →
      Nonempty (Tune r c) := by
  have a := u.qres.comp p.x.map
  have o := p.cut.qm_out a (fun y => (p.good y).unit)
  have t := p.cut.qm_echo a (fun y => (p.good y).unit) a
  have i j : QMorph (fun x => k.ink (u.v x) (u.w x) j) :=
    .of_qmorphAt fun x => (k.qink (u.side x).mem (u.side x).unit j).comp (f := fun x => (u.v x,u.w x)) (x := x)
      ((u.qv.prodMk u.qw).qmorphAt x)
  have n j := p.cut.qm_echo a (fun y => (p.good y).unit) ((i j).comp p.x.map)
  filter_upwards [M.ev_mat (qmorph_matrix_iff.mp o),
    M.ev_mat (qmorph_matrix_iff.mp t),
    eventually_all.mpr (fun j => M.ev_mat (qmorph_matrix_iff.mp (n j)))]
    with b o' t' i' h D r f v w
  obtain ⟨O,g⟩ := o' h D
  obtain ⟨T,k₁⟩ := t' h D
  choose I k₂ using fun j => i' j h D
  exact ⟨⟨p.cut,fun x => by rw [v]; exact p.good _,
    O.map f.ψ, fun x => by rw [v]; exact g (f.pt x),
    T.map f.ψ, fun x => by rw [v]; exact k₁ (f.pt x),
    fun j => (I j).map f.ψ, fun x j => by rw [v,w]; exact k₂ j (f.pt x)⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
