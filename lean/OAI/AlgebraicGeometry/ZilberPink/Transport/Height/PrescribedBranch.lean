module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.AdelicBounds
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FormalBranches

/-!
Prescribing a branch by a cap point.
Follows/adapts PuiseuxBounds.voices.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open HodgeBounds.PuiseuxBounds HahnSeries HodgeBounds.CompositeHeights VolumeComparison

variable (c : p.Cap d F) (σ : E →+* qbar)

def Cap.Placid (φ : p.T d F →+* Puiseux Bool qbar) : Prop :=
  ∀ (z : c.J), ∀ i ∈ (φ (c.j z)).support, 0 ≤ i

def Cap.Pipe (φ : p.T d F →+* Puiseux Bool qbar) : Prop :=
  On (C.comp σ) sX (if p.cusp then uX else 0) φ ∧ c.Placid φ

open MvPowerSeries hiding C

private lemma sew_C (x : qbar) : sew (MvPowerSeries.C x) = C x := by
  apply HahnSeries.ext
  funext i
  rw [C_apply,coeff_single]
  by_cases h : 0 ≤ i
  · obtain ⟨j,rfl⟩ := (HodgeBounds.PuiseuxBounds.image _).mpr h
    rw [coeff_sew,MvPowerSeries.coeff_C]
    simp [map_eq_zero_iff _ inj]
  rw [off_sew _ h, ite_eq_right]
  rintro rfl; exact h le_rfl

-- Adapt false_X
private lemma true_X : sew (X true) = sX := by
  classical
  have eq : pair 1 0 = extend (Finsupp.single true 1) := by ext (_|_) <;> simp [extend,pair]
  apply HahnSeries.ext
  funext i
  rw [sX, eq, HahnSeries.coeff_single]
  by_cases h : 0 ≤ i
  · obtain ⟨j, rfl⟩ := (HodgeBounds.PuiseuxBounds.image _).mpr h
    rw [coeff_sew, coeff_X, inj.eq_iff]
    split_ifs <;> rfl
  rw [off_sew _ h, ite_eq_right]
  rintro rfl
  exact h ((HodgeBounds.PuiseuxBounds.image _).mp ⟨_, rfl⟩)

private lemma desc_coeff {x y} (e : down x = down y) :
    constantCoeff x = constantCoeff y := by
  have h : joint ≤ RingHom.ker constantCoeff := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact constantCoeff_X i
  rw [← sub_eq_zero,← map_sub]
  exact h (Ideal.Quotient.eq.mp e)

abbrev hub (p : Port P) (d : ℕ+) {K : Type} [CommRing K] (τ : E →+* K) :=
  p.pt d τ 0 0 (p.center d τ)

private lemma lift_flow (b : Bool) (hb : p.cusp → b) (x : Sol (p.hub d σ) c.J) :
    ∃ φ : p.T d F →+* Puiseux Bool qbar,
      On (C.comp σ) sX (if b then uX else 0) φ ∧
      c.Placid φ ∧
      ∀ z, (φ (c.j z)).coeff 0 = x z := by
  let K : qbar →+* Bi := MvPowerSeries.C
  let y : Bi := if b then X false else 0
  let f := p.pt d (K.comp σ) (X true) y (by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, Plane.map_value,
      constantCoeff_X,map_add,map_pow,p.map_c]
    rw [show constantCoeff.comp (K.comp σ) = σ from RingHom.ext fun z => constantCoeff_C (σ := Bool) (σ z),
      show constantCoeff y = 0 by unfold y; split <;> simp]
    exact p.center d σ)
  let v := down.comp K
  have e : down.comp f = v.comp (p.hub d σ) := by
    refine p.ext_B d ?_ ?_ ?_
    · intro z; simp [f,v,hub,pt_k]
    · simp [f,hub,pt_s,down_X]
    · have : down y = 0 := by unfold y; split <;> simp [down_X]
      simp [f,hub,pt_u,this]
  let := f.toAlgebra
  let q : c.J →ₐ[p.B d] Bi ⧸ joint :=
    { v.comp x.toRingHom with commutes' := fun z =>
        (congrArg v (x.commutes z)).trans (RingHom.congr_fun e.symm _) }

  have : IsAdicComplete joint Bi := inferInstanceAs (IsAdicComplete (Ideal.span (Set.range X)) Bi)
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  have base z : (sew.comp g.toRingHom) (c.a z) = sew (f z) := congrArg sew (g.commutes z)
  obtain ⟨φ,on,j⟩ := c.flow (σ := C.comp σ) (x := sX) (y := if b then uX else 0)
    (sew.comp g.toRingHom) (fun z => (base _).trans (by
      rw [pt_k]; exact sew_C _))
    ((base _).trans (by rw [pt_s,true_X]))
    ((base _).trans (by
      rw [pt_u]
      unfold y; split
      · exact false_X
      exact map_zero _))
    (fun h => by
      rw [ite_eq_left (hb h)]
      exact isUnit_iff_exists_inv.mpr ⟨single (-(pair 0 1)) 1,
        by simp [uX, single_mul_single]⟩)
  refine ⟨φ,on,?_,fun z => ?_⟩
  · intro z i
    rw [j]; exact fun hi => not_not.mp (fun h => hi (off_sew _ h))
  · rw [j,RingHom.comp_apply]
    have dy : down (g z) = down (K (x z)) := DFunLike.congr_fun hg z
    exact (show (sew (g z)).coeff 0 = constantCoeff (g z) by simpa using coeff_sew (g z) 0).trans
      ((desc_coeff dy).trans (constantCoeff_C _))

lemma Cap.pipe (x : Sol (p.hub d σ) c.J) :
    ∃ φ, c.Pipe σ φ ∧ ∀ z, (φ (c.j z)).coeff 0 = x z := by
  obtain ⟨_,t,h,j⟩ := lift_flow c σ p.cusp id x
  exact ⟨_,⟨t,h⟩,j⟩

lemma Cap.tone [FiniteDimensional ℚ E] [Finite G] :
    ∃ φ : p.T d F →+* Puiseux Bool qbar, Tone σ φ ∧ c.Placid φ := by
  obtain ⟨_,t,h,-⟩ := lift_flow c σ true (fun _ => rfl) (c.origin σ).some
  exact ⟨_,t,h⟩

lemma Cap.Placid.support_tone {φ} (h : c.Placid φ) (t : Tone σ φ)
    (y : p.T d F) (i) (hi : i ∈ (φ y).support) :
    0 ≤ i true ∧ (¬p.cusp → 0 ≤ i false) := by
  obtain ⟨z,n,nn,j⟩ := c.sweep y
  have g := h z (i + pair (0:ℤ) n) (by
    rw [← j,map_mul,map_pow,t.u,uX_pow,HahnSeries.mem_support,coeff_mul_single_add,mul_one]
    exact hi)
  exact ⟨by simpa [pair] using g true, fun nc => by simpa [pair,nn nc] using g false⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
