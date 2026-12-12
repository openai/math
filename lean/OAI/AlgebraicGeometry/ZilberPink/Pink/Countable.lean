module

public import OAI.AlgebraicGeometry.ZilberPink.Pink
import OAI.NumberTheory.Transcendence.Analytic.Analytification

/-!
# Basic topology; countability for tori.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Topology Filter AG

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D : Datum}

lemma Datum.hasPt (D : Datum) : Nonempty D.X := ⟨D.good.choose⟩

lemma Datum.continuous_smul (g : D.plus) :
    Continuous (fun x : D.X => g • x) := by
  obtain ⟨x⟩ := D.hasPt
  refine (D.quotient x).continuous_iff.mpr ?_
  simpa only [Function.comp_def, Pi.mul_apply, mul_smul] using
    (D.quotient x).continuous.comp (continuous_const (y := g) |>.mul continuous_id')

lemma Datum.finite_torus (h : IsTorus D.P.sub) : Finite D.X := by
  obtain ⟨x⟩ := D.hasPt
  refine finite_univ_iff.mp ((D.finite (D.h x)).subset ?_)
  intro y _
  obtain ⟨g,rfl⟩ := D.transitive x y
  change D.h (g • x) = D.h x
  apply Hodge.ext
  apply MonoidHom.ext
  intro s
  rw [D.equivariant]
  apply mul_inv_eq_iff_eq_mul.mpr
  exact Subtype.ext (h.commute g.val.property (D.h x s).property).eq

variable {K : D.Level}

lemma Space.open_proj (s : Space D K) (a : D.P.af) : IsOpenMap (s.proj a) := by
  intro u hu
  apply s.quotient.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨b,x⟩ ⟨y,hy,he⟩
  obtain ⟨g,rfl,hg⟩ := (s.proj_eq x y b a).mp he.symm
  have h1 := (Datum.continuous_smul (D.rationalLift g)).comp
    (continuous_snd (X := D.P.af))
  have h2 := (continuous_const (y := a⁻¹ * D.P.diag g)).mul
    (continuous_fst (Y := D.X))
  filter_upwards [h1.continuousAt.preimage_mem_nhds (hu.mem_nhds hy),
    h2.continuousAt.preimage_mem_nhds (K.property.2.mem_nhds hg)]
  rintro ⟨b',x'⟩ h' e'
  exact ⟨_,h',((s.proj_eq _ _ b' a).mpr ⟨g,rfl,e'⟩).symm⟩

open Analytic

lemma Space.countable_torus (s : Space D K) (h : IsTorus D.P.sub) : Countable s := by
  have := Datum.finite_torus h
  have : SecondCountableTopology (model s).ratPt := Actual.second _ _
  let e : (model s).ratPt ≃ₜ s := { (points s).symm with
    continuous_toFun := continuous_iff_continuousAt.mpr fun x => (Var.hol_points_symm x).continuousAt
    continuous_invFun := continuous_iff_continuousAt.mpr fun x => (Var.hol_points x).continuousAt }
  have := e.symm.secondCountableTopology
  obtain ⟨c,hc,hcov⟩ := isLindelof_univ (X := s) |>.elim_countable_subcover _
    (fun a => (s.open_proj a).isOpen_range) (by
      intro y _
      obtain ⟨⟨a,x⟩,rfl⟩ := s.quotient.surjective y
      exact mem_iUnion.mpr ⟨a,x,rfl⟩)
  exact countable_univ_iff.mp ((hc.biUnion fun _ _ => countable_range _).mono hcov)
