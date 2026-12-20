module
public import OAI.NumberTheory.BSD.AG.Stage.Geo
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Curve.Acyclic
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.End.Isogeny
public import OAI.NumberTheory.BSD.AG.Nary.Product
public import OAI.NumberTheory.BSD.AG.Coh.Clean
import OAI.NumberTheory.BSD.AG.Coh.CBC
import OAI.NumberTheory.BSD.AG.Coh.Terminal
import OAI.NumberTheory.BSD.AG.Coh.Kunneth
import OAI.NumberTheory.BSD.AG.Space.TowerVB
import OAI.NumberTheory.BSD.AG.Stage.Reg
import OAI.NumberTheory.BSD.AG.Stage.TowerDetect
import OAI.NumberTheory.BSD.AG.Nary.QCS
import OAI.NumberTheory.BSD.AG.Pos.Ample
import OAI.NumberTheory.BSD.AG.Pos.Embed
import OAI.NumberTheory.BSD.AG.Pos.Serre
import OAI.NumberTheory.BSD.AG.Pos.Good
import OAI.NumberTheory.BSD.AG.VB.Pi
import Mathlib.LinearAlgebra.Countable

/-!
# Cohomological setup on stages

We establish CBC and ampleness on ordinary stages, and ampleness with
acyclicity on division stages, using the basic ample line given by
total degree of the basic pencil system.

This finalizes `SetupAPI`, also `GeoAPI` including size bounds on sections.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)
open Filter

theorem IsPi.clean_line {I : Type} [Fintype I] {A : Type} [CommRing A]
    {X : I → Space} [∀ i, Over A (X i)] [∀ i, QCS (X i)]
    {P : Space} [Over A P] {p : ∀ i, Hom P (X i)} {L : ∀ i, Line (X i)}
    (e : IsPi A p) (h : ∀ i, (L i).Clean A) :
    (∑ i, (L i).pull (p i)).Clean A :=
  (e.line_induction (fun {T} _ L => QCS T ∧ L.Clean A)
    (fun he => ⟨he.qcs_iff.mpr inferInstance, Line.clean_zero he⟩)
    (fun h ⟨_,h₁⟩ ⟨_,h₂⟩ => ⟨h.qcs, h.clean_line h₁ h₂⟩)
    (fun i => ⟨inferInstance,h i⟩)).2

namespace stage

section

variable (E : Geo) (A : Type) [CommRing A] [Smooth E A] (J : Scope)

section

variable [Curve.RRAPI] [Curve.AcyclicAPI]

private theorem clean_step_aux (n : ℕ) (hn : 0 < n) (d : ℕ+) :
    let H := (n • ∑ i, (setup E A false J).d i).pull (step E A J d)
    H.Clean A ∧ H.Ample := by
  let k (i : ↥J) := if i.val.div then (d:ℕ) else 1
  let L (i : ↥J) := n • (2:ℕ) • (Curve.θ (i.val.color.geo E)).pull
    (k i • Hom.snd (Spec A) _)
  have h (i) : (L i).Clean A ∧ (L i).Ample := by
    have := Smooth.color E A i.val.color
    have he := Curve.HasDegree.theta_mul (i.val.color.geo E) (Spec A) (k i)
    rw [natCast_zsmul] at he
    have hk : 0 < k i := by unfold k; split <;> positivity
    have hd := (he.nsmul 2).nsmul n
    exact ⟨hd.clean (by positivity), hd.ample (by positivity)⟩
  have : ∀ i : ↥J, QCS ((Spec A).prod (Curve (i.val.color.geo E))) :=
    fun i => (h i).2.qcs
  have e : (n • ∑ i, (setup E A false J).d i).pull (step E A J d) =
      ∑ i, (L i).pull (coordBase E A false J i.val) := by
    rw [Finset.smul_sum, Line.sum_pull]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [setup_d, L, Line.nsmul_pull, ← Line.pull_comp, coord_comp_step]
    rfl
  rw [e]
  have p := isPi_coordBase E A J
  exact ⟨p.clean_line fun i => (h i).1, p.ample fun i => (h i).2⟩

theorem clean_step_setup (n : ℕ) (hn : 0 < n) (d : ℕ+) :
    ((n • ∑ i, (setup E A false J).d i).pull (step E A J d)).Clean A :=
  (clean_step_aux E A J n hn d).1

theorem clean_setup (n : ℕ) (hn : 0 < n) :
    (n • ∑ i, (setup E A false J).d i).Clean A := by
  simpa using clean_step_setup E A J n hn 1

theorem ample_setup_false : (∑ i, (setup E A false J).d i).Ample := by
  simpa using (clean_step_aux E A J 1 one_pos 1).2

theorem cbc : CBC A (stage E A false J) :=
  (ample_setup_false E A J).cbc ((eventually_gt_atTop 0).mono (clean_setup E A J))

end

omit [Smooth E A] in
private theorem pull_sum_one :
    (∑ i, (setup E A false J).d i).pull (proj E A J 1) =
    ∑ i, (setup E A true J).d i := by
  simp only [Line.sum_pull, setup_d_proj_one]

variable [Curve.IsogenyAPI]

theorem ample_setup [Curve.RRAPI] [Curve.AcyclicAPI] (t : Bool) :
    (∑ i, (setup E A t J).d i).Ample := by
  cases t
  · exact ample_setup_false ..
  · rw [← pull_sum_one]
    exact (ample_setup_false E A J).pull (proj_isAff_of_isogeny E A J 1)

variable [Curve.GeometryAPI]

variable {E A J} in
theorem acyclic_pull_proj {L : Line (stage E A false J)}
    (h : ∀ e : ℕ+, (L.pull (step E A J e)).Acyclic) (d : ℕ+) :
    (L.pull (proj E A J d)).Acyclic := by
  have := qcs_false E A J
  refine ((tower E A J).tailBase d).acyclic_line
    (fun _ => step_isAff E A J _) L ?_
  intro e
  change (L.pull ((tower E A J).lower d (d*e) (dvd_mul_right _ _))).Acyclic
  rw [tower_lower_mul]
  exact h e

variable [Curve.RRAPI] [Curve.AcyclicAPI]

theorem acyclic_setup (t : Bool) (n : ℕ) (hn : 0 < n) :
    (n • ∑ i, (setup E A t J).d i).Acyclic := by
  cases t
  · exact (clean_setup E A J n hn).acyclic
  · rw [← pull_sum_one, ← Line.nsmul_pull]
    exact acyclic_pull_proj (fun d => (clean_step_setup E A J n hn d).acyclic) 1

end

theorem setupAPI [Curve.RRAPI] [Curve.AcyclicAPI] [Curve.IsogenyAPI]
    [Curve.GeometryAPI] : SetupAPI where
  setup_ample E A _ _ t J := ample_setup E A J t
  setup_good E A _ _ t J := Line.Setup.good _ (ample_setup E A J t)
    ((eventually_gt_atTop 0).mono (acyclic_setup E A J t))

section

variable [Curve.RRAPI] [Curve.AcyclicAPI] {E : Geo} {K : Type} [Field K] [Smooth E K] {J : Scope}

private theorem finite_line_aux (L : Line (stage E K false J)) : Module.Finite K L.Γ :=
  have := (ample_setup_false E K J).qcs
  (cbc E K J).finite_Γ_line L

variable [Countable K]

private theorem countable_line_false (L : Line (stage E K false J)) : Countable L.Γ :=
  have := finite_line_aux L
  Finsupp.Countable.of_moduleFinite (R := K)

variable [Curve.GeometryAPI] [Curve.IsogenyAPI]

private theorem countable_line_proj (L : Line (stage E K false J)) (d : ℕ+) :
    Countable (L.pull (proj E K J d)).Γ := by
  have : ∀ e : ℕ+, Countable (L.pull (step E K J e)).Γ :=
    fun e => countable_line_false _
  let f : (Σ e : ℕ+, (L.pull (step E K J e)).Γ) → (L.pull (proj E K J d)).Γ :=
    fun s => ⟨(proj E K J (d*s.1)).val s.2.val, by
      have h := s.2.property.pull (proj E K J (d*s.1))
      rwa [← Line.pull_comp, step_comp_proj_mul] at h⟩
  apply Function.Surjective.countable (f := f)
  rintro ⟨s,hs⟩
  obtain ⟨e,t,ht,rfl⟩ := descend_section_of_isogeny hs
  exact ⟨⟨e,t,ht⟩,rfl⟩

private theorem countable_line_aux {t : Bool} (L : Line (stage E K t J)) :
    Countable L.Γ := by
  cases t
  · exact countable_line_false L
  let H := ∑ i, (setup E K true J).d i
  have h : H.Ample := ample_setup E K J true
  obtain ⟨n,m,f,hf⟩ := (h.embed L.vb).exists
  have : Countable (n • H).Γ := by
    rw [show H = _ from (pull_sum_one E K J).symm, ← Line.nsmul_pull]
    exact countable_line_proj ..
  have : Countable (n • H).vb.Γ := (n • H).ΓEquiv.injective.countable
  exact ((VB.piΓEquiv _).injective.comp (hf.Γ.comp L.ΓEquiv.symm.injective)).countable

end

theorem geoAPI [Curve.RRAPI] [Curve.AcyclicAPI] [Curve.IsogenyAPI] [Curve.GeometryAPI]
    [Curve.CoordAPI] [Curve.ThetaAPI] : GeoAPI where
  qcs E A _ _ t J := qcs_of_isogeny E A J t
  proj_isAff := proj_isAff_of_isogeny
  descend_section := descend_section_of_isogeny
  proj_surjective := proj_surjective_of_isogeny
  finite_line := finite_line_aux
  countable_line := countable_line_aux
  detectZero E K _ _ _ t J := (detectZero_of_isogeny E K J t).1
  detectClosed E K _ _ _ t J := detectClosed_of_isogeny E K J t
  irreducibleSpace E K _ _ _ t J := (detectZero_of_isogeny E K J t).2

end stage
end OAI.NumberTheory.BSD.AG
