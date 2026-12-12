module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeriodChartLaws
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety
import OAI.AlgebraicGeometry.ZilberPink.AG.Iso
import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd

/-!
# PeriodChartLaws criterion from marked data
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Pink AG Period
variable {m : PointedDomain} {Y : Type} [Var Y] {i : FI}

lemma cert {π : m.dom → Y} (X : AffineSystem i) (g : X.Good)
    (j : X.H.Pt → Y) (op : OpenImm j)
    (cm : ∀ p x, π x = j p → (m.h x).Toric → QPt p)
    (ρ : m.P.Rep X.n) (faith : Function.Injective ρ)
    (marked : ∀ s, ∃ x, π x = j (X.H.loc s) ∧
      ∀ t, (X.V.fiber s).action t = ρ.rep (m.h x t⁻¹)) :
    ∃ e, PeriodChartLaws π X e := by
  have imm : Imm X.coords := (hall_coord_imm _ _ g.adjoin).imm
  choose f eq using fun z : X.base => show ∃ p, X.coords p = z.val from z.property
  have back (p : X.H.Pt) : f ⟨X.coords p,_,rfl⟩ = p := imm.injective (eq _)
  refine ⟨j ∘ f,?_,?_,ρ,faith,?_⟩
  · intro
    apply op.comp
    exact (IsoMorph.mk (f := f)
      (imm.morph_of_comp (morph_val.congr (fun z => (eq z).symm)))
      (imm.morph.subtype_mk (s := X.base) (fun p => ⟨p,rfl⟩)) (fun z => Subtype.ext (eq z)) back).openImm
  · intro z x h t
    rw [← eq]
    exact (qmorph_hall_coord _ _).map_qpt (cm (f z) x h t)
  · intro s
    change ∃ x, π x = j (f ⟨X.coords (X.H.loc s),_,rfl⟩) ∧ _
    rw [back]
    exact marked s

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
