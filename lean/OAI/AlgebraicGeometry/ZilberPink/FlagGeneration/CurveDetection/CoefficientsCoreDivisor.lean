module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsDenominators
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.EtaleDivisor

/-!
# Separating the core divisor
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable (W : Pole Y)

omit [FiniteDimensional ℚ E] in
lemma var_ne {κ : Type} (P : Plain E κ) (i : κ) : P.X i ≠ 0 :=
  (map_ne_zero_iff _ P.injective_alg).mpr (MvPolynomial.X_ne_zero _)

private lemma initial (Y : BoundaryPair E ι) :
    ∃ P : Plain E (J ι),
      (∀ s, P.coord s ∘ xi ∈ Y.face.good) ∧ (∀ s i, P.coord s (ti i) ≠ 0) := by
  let Q := Y.face.cylinder.cylinder
  obtain ⟨P,a,u⟩ := Plain.exists_unit (mul_ne_zero (var_ne Q (ti false)) (var_ne Q (ti true)))
  refine ⟨P,fun s => ?_,fun s i => ?_⟩
  · have ht : P.coord s ∈ Y.face.cylinder.cylinder.good := a (P.good_coord s)
    rw [Plain.cylinder_good,Plain.cylinder_good] at ht
    exact ht
  · rw [map_mul,a.incl_X,a.incl_X] at u
    have := (Plain.unit_hall _ _).mp u s
    rw [map_mul,mul_ne_zero_iff] at this
    cases i
    · exact this.1
    · exact this.2

open Polynomial

private lemma raw (P : Plain E (J ι)) (h : ∀ s, P.coord s ∘ xi ∈ Y.face.good) :
    ∃ B : P.Strip, ∀ s z, B.Good s z ↔ W.Safe (P.coord s) z ∧ z ≠ 1 := by
  let C : P.Strip := ⟨(1 + X)*(X-1), by
    intro e
    simpa using congrArg (eval 0) e⟩
  have eq (s z) : C.Good s z ↔ 1 + z ≠ 0 ∧ z ≠ 1 := by
    change ev s z ((1 + X)*(X-1)) ≠ 0 ↔ _
    rw [map_mul,mul_ne_zero_iff,map_add,map_sub,map_one,ev_X,sub_ne_zero]
  obtain ⟨d,ed⟩ := W.test (v := fun t => P.coord (C.base.pt t))
    (fun i => (Has.coord P i).pull C.base) (Has.atom C.z)
    (fun t => ((eq ..).mp (C.good_coord t)).1) le_rfl
  have m (s z hz) : W.Safe (P.coord s) z ↔ C.make s z hz d ≠ 0 := by
    rw [← ed,C.make_base,C.make_z]
  have dn : d ≠ 0 := by
    intro k
    exact (m P.H.a 0 ((eq ..).mpr (by norm_num))).mp
      (W.safe_zero (h _)) (by rw [k,map_zero])
  obtain ⟨B,e⟩ := strip_cut C dn
  refine ⟨B,fun s z => ?_⟩
  rw [e]
  exact ⟨fun ⟨hz,n⟩ => ⟨(m ..).mpr n,((eq ..).mp hz).2⟩,
    fun ⟨r,z1⟩ => ⟨(eq ..).mpr ⟨r.denom,z1⟩,(m ..).mp r⟩⟩

structure Core (Y : BoundaryPair E ι) where
  W : Pole Y
  stage : Plain E (J ι)
  roots : stage.Strip
  mon : roots.poly.Monic
  sep : roots.poly.Separable
  deg : 2 ≤ roots.poly.natDegree
  zero (s) : roots.Good s 0
  safe (s z) : roots.Good s z → W.Safe (stage.coord s) z
  tne (s i) : stage.coord s (ti i) ≠ 0

lemma core_exists (Y : BoundaryPair E ι) : Nonempty (Core Y) := by
  obtain ⟨W⟩ := pole_exists Y
  obtain ⟨P,h,t⟩ := initial Y
  obtain ⟨B,e⟩ := raw W P h
  obtain ⟨Q,a,R,mf,sep,g⟩ := exists_sep B
  have w (s z) : R.Good s z ↔ W.Safe (Q.coord s) z ∧ z ≠ 1 := by
    rw [g,e,a.incl_coord]
  refine ⟨⟨W,Q,R,mf,sep,?_,fun s => ?_,fun s z r => ((w s z).mp r).1,fun s i => ?_⟩⟩
  · classical
    let s := Q.H.a
    rw [← mf.natDegree_map s.toRingHom,
      show 2 = ({1,-1} : Finset ℂ).card by rw [Finset.card_pair]; norm_num]
    refine card_le_degree_of_subset_roots (fun z hz => ?_)
    refine (mem_roots (mf.map s.toRingHom).ne_zero).mpr (by
      by_contra hn
      have hz' : z = 1 ∨ z = -1 := by simpa using hz
      obtain ⟨r,n⟩ := (w s z).mp hn
      exact r.denom (by rw [hz'.resolve_left n,add_neg_cancel]))
  · rw [w, ← a.incl_coord]
    exact ⟨W.safe_zero (h _),zero_ne_one⟩
  · rw [← a.incl_coord]
    exact t _ _
