module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Markings

/-!
# Use a pure dyadic shell along a chart

A raw arithmetic transport on a Hall H with a map `j` to the pure variety.
The role of Betti markings here is played by lifts of `j` to the domain.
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

open OAI.NumberTheory.Transcendence.Curves.Paths Jacobi.Dyadic

variable {H : Hall} {j : H.Pt → B.X}
  (p : Painted B.shell.M H j) {x y z : H.Pt} {a b c : B.dom}

namespace Painted

lemma lands (h : B.π a = j x) : p.choose.pt (H.seat x) = B.shell.mark a :=
  (p.choose_spec x).trans (congrArg B.shell.M.spot h.symm)

variable (u : B.π a = j x) (v : B.π b = j y) (w : B.π c = j z)

/-- Passenger transport. -/
def ride (u : B.π a = j x) (v : B.π b = j y) (r : H.Route x y) : group B.P :=
  B.shell.tr _ _ (mapEtalePath _ (p.lands u) (p.lands v) r)

lemma mem (r) : p.ride u v r ∈ K B.P :=
  B.shell.tr_mem _

lemma continuous_ride : Continuous (p.ride u v) :=
  (B.shell.continuous_tr ..).comp (continuous_mapEtalePath ..)

include v in
lemma trans (r s) : p.ride u w (r.trans s) = p.ride v w s * p.ride u v r := by
  rw [ride,mapEtalePath_trans _ _ (p.lands v), B.shell.tr_trans]; rfl

lemma dock (e : x = y) {g} (h : g ∈ B.Γ) (hq : B.act g a = b) :
    emb B.P (p.ride u v (H.dock e)) = g := by
  subst y
  rw [ride, Hall.dock_rfl]
  let γ : B.venue.Γ := ⟨⟨_,B.Gamma_moves _ h⟩,h⟩
  erw [Route.id_send _ (p.lands u) (p.lands v) rfl,B.shell.tr_shift γ hq]
  exact Pure.dyadic_see ..

attribute [local instance] etaleAnFacts

lemma sail (r : Path x y) (q : Path a b) (e : ∀ i, B.π (q i) = j (r i)) :
    p.ride u v (H.sail ⟦r⟧) = 1 := by
  let Z := {z : H.Pt × B.dom | B.π z.2 = j z.1}
  let t : Path (⟨(x,a),u⟩ : Z) ⟨(y,b),v⟩ :=
    ⟨⟨_, (r.continuous.prodMk q.continuous).subtype_mk e⟩,
     Subtype.ext (Prod.ext r.source q.source), Subtype.ext (Prod.ext r.target q.target)⟩
  let f : C(Z,H.Pt) := ⟨_,continuous_subtype_val.fst⟩
  let g : C(Z,B.dom) := ⟨_,continuous_subtype_val.snd⟩
  have m := mapEtalePath_arch (g := H.seat.comp f) (i := B.shell.mark.comp g) _
    (fun z => p.lands z.property) ⟦t⟧
  rw [← Arch.path_map f H.seat ⟦t⟧, ← Arch.path_map g B.shell.mark ⟦t⟧] at m
  rw [ride]
  exact (congrArg _ m).trans (B.shell.tr_arch _)

lemma escape (blue : B.K = blue B.toPointedDomain) (hj : QMorph j)
    (d : H.Mark) (u : B.π a = j (H.loc d)) (h : ∀ a, H.loc d a ∈ E)
    (l : ℂˣ →* B.P) (test : Purity.Test l) :
    ∃ σ hσ, ¬ Purity.Extends l (emb B.P (p.ride u u (Purity.loop h σ hσ))) := by
  let F : Fieldlet := ⟨E,inferInstance⟩
  have hx : QPt (B.π a) := by
    intro σ
    have e : qconj σ (H.loc d) = _ := Sol.ext fun t =>
      (qconj_hall ..).trans (σ.commutes (inclAlg E ⟨_,h t⟩))
    rw [u, hj.qconj_apply,e]
  obtain ⟨σ,hσ,v,m⟩ := B.escape blue hx F test
  have eq : p.ride u u (Purity.loop h σ hσ) = B.shell.β v :=
    congrArg (B.shell.tr _ _) (mapEtalePath_embedding _ _ _ _ _ rfl)
  exact ⟨_,hσ,by rw [eq]; exact m⟩

end Painted

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
