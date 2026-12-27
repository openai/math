module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RR

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


open Sch
open scoped PowerSeries
attribute [local instance] proper_curve integral_curve smooth_dim_curve

variable {K F : Type} [Field K] [Field F]
variable {X Y Z : Sch K} [X.IsCurve] [Y.IsCurve] [Z.IsCurve]

namespace Sch
theorem infinite_points_impl [IsAlgClosed K] : Infinite (X.pts K) := by
  exact infinite_points_smooth

theorem param_nonempty_impl (x : X.pts K) : Nonempty (X.Param x) := by
  exact X.nonempty_param x

theorem Param.exists_bc_impl {x : X.pts K} (p : X.Param x) (i : K →+* F) :
    ∃ t : (X.bc i).Param (X.bcPoint i x), t.arc = X.bcArc i p.arc := by
  exact ⟨p.baseChange i, rfl⟩

namespace NatHom

theorem ramification_pos_impl (f : X ⟶ Y) (x : X.pts K) : 0 < f.ramification x := by
  exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (f.one_le_ramification x)

theorem ramification_comp_impl (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pts K) :
    (f ≫ g).ramification x = f.ramification x * g.ramification (f.onPts _ x) := by
  exact f.ramification_comp_smooth g x

end NatHom
end Sch

namespace LineBundle
variable {L M : LineBundle X}

theorem Section.order_param_impl (s : L.Section) {x : X.pts K} (p : X.Param x)
    (e : (L.fiber p.arc).Frame) :
    s.order x = (L.taylor p.arc e s).order := by
  exact s.order_param_smooth p e

theorem Section.order_ne_top_impl {s : L.Section} (hs : s ≠ 0) (x : X.pts K) :
    s.order x ≠ ⊤ := by
  exact order_ne_top_integral hs x

theorem Section.order_pull_impl {L : LineBundle Y} (s : L.Section) (f : X ⟶ Y) (x : X.pts K) :
    (s.pull f).order x = s.order (f.onPts _ x) * f.ramification x := by
  exact s.order_pull_smooth f x

theorem finite_sections_impl (L : LineBundle X) : FiniteDimensional K L.Section := by
  let i := algebraMap K (AlgebraicClosure K)
  have := finite_sections_ac (L.bc i)
  exact finite_of_bc L i

attribute [local instance] finite_sections_impl

theorem exists_basis_bc_impl (i : K →+* F) {ι : Type} (b : Module.Basis ι K L.Section) :
    ∃ b' : Module.Basis ι F (L.bc i).Section, ∀ j, b' j = (b j).bc i := by
  exact ⟨L.bcBasis i b,L.bcBasis_apply i b⟩

omit [X.IsCurve] in
private theorem bc_ne {s : L.Section} (hs : s ≠ 0) (i : K →+* F) : s.bc i ≠ 0 :=
  (map_ne_zero_iff _ (L.bcSection_injective' i)).mpr hs

section Closed
variable [IsAlgClosed K]

private theorem Section.bc_count {s : L.Section} (hs : s ≠ 0) (i : K →+* F) :
    (s.bc i).zeroCount = s.zeroCount := by
  have supp (x : X.pts K) :
      X.support (f := i) (X.bcPoint i x) = X.support x := support_map i rfl _
  have inj : Function.Injective (X.bcPoint i) := fun x y e =>
    support_inj_rational (by rw [← supp x,← supp y,e])
  have eq : (s.bc i).zeros = s.zeros.mapDomain (X.bcPoint i) := by
    ext y
    suffices (s.bc i).order y = ↑(s.zeros.mapDomain (X.bcPoint i) y) by
      rwa [order_zeros_curve (bc_ne hs i),Nat.cast_inj] at this
    by_cases h : y ∈ Set.range (X.bcPoint i)
    · obtain ⟨x,rfl⟩ := h
      rw [order_bc_smooth, order_zeros_curve hs, Finsupp.mapDomain_apply_of_injective inj]
    rw [_root_.Finsupp.mapDomain_of_notMem_range _ _ h,Nat.cast_zero,order_eq_zero]
    change s.app (f := i) y ≠ 0
    rw [← mem_basicOpen_field, OpenSub.contains_local, ← cDiv_apply_zero hs]
    have : X.support (f := i) y = genericPoint _ := by
      by_contra a
      obtain ⟨x,e⟩ := exists_support_nongeneric a
      exact h ⟨x,map_rational_support e.symm⟩
    rw [this, Cartier.generic_zero]
  rw [zeroCount,eq,Finsupp.sum_mapDomain_index (by simp) (by simp)]
  rfl

private theorem rationalDegree_bc [IsAlgClosed F] (L : LineBundle X) (i : K →+* F) :
    (L.bc i).rationalDegree = L.rationalDegree := by
  obtain ⟨M,s,t,h,k⟩ := L.exists_fraction_pair
  have e := rationalDegree_section (bc_ne h i)
  change (L.bc i * M.bc i).rationalDegree = _ at e
  rw [rationalDegree_mul] at e
  rw [rationalDegree_section (bc_ne k i), Section.bc_count h,Section.bc_count k,
    ← rationalDegree_section h, rationalDegree_mul,rationalDegree_section k] at e
  exact add_right_cancel e

theorem degree_eq_rational (L : LineBundle X) :
    L.degree = L.rationalDegree :=
  rationalDegree_bc L _

theorem Section.degree_eq_zeroCount_impl {s : L.Section} (h : s ≠ 0) :
    L.degree = s.zeroCount := by
  rw [degree_eq_rational,rationalDegree_section h]

theorem Section.order_eq_zeros_impl {s : L.Section} (h : s ≠ 0) (x : X.pts K) :
    s.order x = ↑(s.zeros x) := by
  have _ := ‹IsAlgClosed K› -- interface compatibility; lemma stronger
  exact order_zeros_curve h x

theorem Section.divides_impl {s : L.Section} (t : (L*M).Section)
    (h : ∀ x, s.order x ≤ t.order x) :
    ∃ u : M.Section, t = s.mul u := by
  exact divides_ac t h

theorem exists_section_with_zeros_impl (D : X.pts K →₀ ℕ) :
    ∃ (L : LineBundle X) (s : L.Section), s ≠ 0 ∧ s.zeros = D := by
  exact exists_zeros_ac D

end Closed

theorem degree_mul_impl (L M : LineBundle X) :
    (L * M).degree = L.degree + M.degree := by
  exact rationalDegree_mul (L.bc (algebraMap K (AlgebraicClosure K))) (M.bc _)

theorem Iso.degree_eq_impl (f : Iso L M) : L.degree = M.degree := by
  exact (f.bc (algebraMap K (AlgebraicClosure K))).rationalDegree_eq

private theorem via_closure [IsAlgClosed F] (i : K →+* F) :
    ∃ j : AlgebraicClosure K →+* F, j.comp (algebraMap K (AlgebraicClosure K)) = i := by
  let := i.toAlgebra
  exact ⟨_,(IsAlgClosed.lift (M := F) (R := K) (S := AlgebraicClosure K)).comp_algebraMap⟩

theorem degree_via_ac [IsAlgClosed F] (L : LineBundle X) (i : K →+* F) :
    (L.bc i).rationalDegree = L.degree := by
  obtain ⟨j,rfl⟩ := via_closure i
  exact rationalDegree_bc (L.bc _) j

theorem degree_bc_impl (L : LineBundle X) (i : K →+* F) :
    (L.bc i).degree = L.degree := by
  exact degree_via_ac L ((algebraMap F (AlgebraicClosure F)).comp i)

theorem Section.degree_nonneg_impl {s : L.Section} (h : s ≠ 0) :
    0 ≤ L.degree := by
  rw [degree, rationalDegree_section (bc_ne h (algebraMap K (AlgebraicClosure K)))]
  positivity

open Cartier

private theorem ac_lower [IsAlgClosed K] (L : LineBundle X) :
    L.degree + 1 - g X ≤ (Module.finrank K L.Section : ℤ) := by
  let s : L.RFrame := Classical.ofNonempty
  rw [← ell_div s, degree_eq_rational,rationalDegree_eq s]
  exact rr_lower _

private theorem ac_large [IsAlgClosed K] (h : 2*(g X : ℤ)-2 < L.degree) :
    (Module.finrank K L.Section : ℤ) = L.degree + 1 - g X := by
  let s : L.RFrame := Classical.ofNonempty
  rw [degree_eq_rational,rationalDegree_eq s] at h ⊢
  rw [← ell_div s]
  exact rr_large h

theorem exists_degree_ac [IsAlgClosed K] (n : ℤ) :
    ∃ L : LineBundle X, L.degree = n := by
  have := infinite_points_impl (X := X)
  let x : X.pts K := Classical.ofNonempty
  exact ⟨(n • point x).line, by rw [degree_eq_rational, degree_line];simp⟩

private theorem ac_genus [IsAlgClosed K] : X.rationalGenus = g X := by
  let d (L : LineBundle X) :=
    (L.degree + 1 - Module.finrank K L.Section : ℤ).toNat
  have h (L) : d L ≤ g X := by
    dsimp [d]
    have := ac_lower L
    omega
  obtain ⟨L,e⟩ := exists_degree_ac (X := X) (2*(g X : ℤ))
  have k : g X ≤ d L := by
    dsimp [d]
    rw [ac_large (by omega)]
    omega
  have : Nonempty (LineBundle X) := ⟨L⟩
  exact le_antisymm (ciSup_le h) (k.trans (le_ciSup (f := d)
    ⟨_, by rintro _ ⟨_,rfl⟩; exact h _⟩ L))

private theorem g_bc [IsAlgClosed K] [IsAlgClosed F] (i : K →+* F) : g (X.bc i) = g X := by
  obtain ⟨M,e⟩ := exists_degree_ac (X := X) (2*((g X : ℤ) + g (X.bc i)))
  have h := ac_large (L := M.bc i) (by rw [degree_bc_impl];omega)
  rw [degree_bc_impl,finrank_bc',ac_large (by omega)] at h
  omega

theorem genus_ac [IsAlgClosed F] (i : K →+* F) : g (X.bc i) = X.genus := by
  obtain ⟨j,rfl⟩ := via_closure i
  rw [genus,ac_genus]
  exact g_bc (X := X.bc _) j

theorem finrank_lower_impl (L : LineBundle X) :
    L.degree + 1 - X.genus ≤ (Module.finrank K L.Section : ℤ) := by
  let i := algebraMap K (AlgebraicClosure K)
  rw [← L.finrank_bc' i, ← genus_ac i, ← L.degree_bc_impl i]
  exact ac_lower _

theorem finrank_large_impl (h : 2 * (X.genus : ℤ) - 2 < L.degree) :
    (Module.finrank K L.Section : ℤ) = L.degree + 1 - X.genus := by
  let i := algebraMap K (AlgebraicClosure K)
  rw [← genus_ac i, ← L.degree_bc_impl i] at h ⊢
  rw [← L.finrank_bc' i]
  exact ac_large h

private theorem ac_finrank_one [IsAlgClosed K] :
    Module.finrank K (1 : LineBundle X).Section = 1 := by
  have h := ell_div (L := (1 : LineBundle X)) .o
  rw [div_o,ell_zero] at h
  omega

theorem finrank_one_impl :
    Module.finrank K (1 : LineBundle X).Section = 1 := by
  let i := algebraMap K (AlgebraicClosure K)
  rw [← finrank_bc' _ i]
  exact ac_finrank_one (X := X.bc i)

end LineBundle

namespace Sch

open LineBundle

theorem genus_bc_impl (i : K →+* F) : (X.bc i).genus = X.genus := by
  let j := algebraMap F (AlgebraicClosure F)
  rw [← genus_ac (j.comp i), ← genus_ac j]
  rfl

namespace NatHom

private def Rule (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ L : LineBundle Y, (L.pull f).degree = d * L.degree

private theorem rule_ac [IsAlgClosed K] (f : X ⟶ Y) :
    ∃ d, Rule f d ∧ (0 < d ↔ IsFinite f.scheme.left) := by
  obtain ⟨d,a,b⟩ := Cartier.exists_pull_degree f
  exact ⟨d,fun L => by rw [degree_eq_rational,degree_eq_rational,b],a⟩

omit [X.IsCurve] in
private theorem rule_unique [IsAlgClosed K] {f : X ⟶ Y} {d e}
    (h : Rule f d) (k : Rule f e) : d = e := by
  obtain ⟨M,m⟩ := exists_degree_ac (X := Y) 1
  simpa [m] using (h M).symm.trans (k M)

private theorem rule_desc {f : X ⟶ Y} {i : K →+* F} {d} (h : Rule (f.bc i) d) :
    Rule f d := by
  intro L
  rw [← degree_bc_impl _ i, ← L.degree_bc_impl i]
  exact h (L.bc i)

private theorem rule_closure (f : X ⟶ Y) :
    Rule (f.bc (algebraMap K (AlgebraicClosure K))) f.curveDegree := by
  obtain ⟨d,h,-⟩ := rule_ac (f.bc (algebraMap K (AlgebraicClosure K)))
  exact Classical.epsilon_spec (p := Rule _) ⟨d,h⟩

private theorem rule_value [IsAlgClosed F] {f : X ⟶ Y} {i : K →+* F} {d}
    (h : Rule (f.bc i) d) : f.curveDegree = d := by
  obtain ⟨j,rfl⟩ := via_closure i
  exact rule_unique (rule_closure f) (rule_desc (i := j) h)

theorem curveDegree_bc_impl (f : X ⟶ Y) (i : K →+* F) :
    (f.bc i).curveDegree = f.curveDegree := by
  exact (rule_value (i := (algebraMap F (AlgebraicClosure F)).comp i)
    (f := f) (rule_closure (f.bc i))).symm

theorem curveDegree_comp_impl (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).curveDegree = f.curveDegree * g.curveDegree := by
  apply rule_value (i := algebraMap K (AlgebraicClosure K))
  let i := algebraMap K (AlgebraicClosure K)
  intro L
  change ((L.pull (g.bc i)).pull (f.bc i)).degree = _
  rw [rule_closure, rule_closure,Nat.cast_mul,mul_assoc]

theorem curveDegree_pos_iff_impl (f : X ⟶ Y) :
    0 < f.curveDegree ↔ AlgebraicGeometry.IsFinite f.scheme.left := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨d,h,k⟩ := rule_ac (f.bc i)
  rw [rule_value h,k]
  exact ⟨descend_left @IsFinite (ff_field i) f, fun a => prop_bc @IsFinite f a i⟩

end NatHom
end Sch

namespace LineBundle

theorem degree_pull_impl (L : LineBundle Y) (f : X ⟶ Y) :
    (L.pull f).degree = f.curveDegree * L.degree := by
  exact NatHom.rule_desc (NatHom.rule_closure f) L

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
