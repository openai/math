module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteMap

/-!
# Riemann–Roch inequalities and sharp range, given a positive divisor

On a curve over an algebraically closed field work with Cartier divisors.
A jump at x means x is not a base point, equivalently l(D) and l(D-x)
differ (necessarily by one). Suppose we have a positive divisor H, in
the sense of an effective divisor such that at each x any D acquires
a jump after sufficiently many twists by H. Then deficiency
`deg D + 1 - l(D)`, monotone in D, stabilizes along these twists to a
common maximum g. In particular principal divisors have degree zero.

Sharpness is a gap counting argument: if D+x has a base point at x then
A+x and D−A cannot both have a jump there. Varying A along translates
by x and counting jumps gives deg D ≤ 2g−2.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


namespace Sch.Cartier

open LineBundle

attribute [local instance] proper_curve integral_curve smooth_dim_curve

variable {K : Type} [Field K]
variable {X : Sch K} [X.IsCurve]

/-- Dimension l(D). -/
def ell (D : X.Cartier) : ℤ := Module.finrank K D.sections

/-- X's point x is not a base point of |D|. -/
def Jump (D : X.Cartier) (x : X.pts K) : Prop :=
  ∃ f : X.ffˣ, 0 ≤ principal f + D ∧ (principal f + D).coeff x = 0

theorem ell_div {L : LineBundle X} (s : L.RFrame) :
    (L.div s).ell = Module.finrank K L.Section :=
  congrArg _ (sectionsEquiv s).symm.finrank_eq

@[simp] theorem ell_principal_add (D : X.Cartier) (f : X.ffˣ) :
    (principal f + D).ell = D.ell := by
  obtain ⟨L,s,rfl⟩ := D.exists_div
  rw [← LineBundle.div_smul,ell_div,ell_div]

theorem ell_nonneg (D : X.Cartier) : 0 ≤ D.ell := Int.natCast_nonneg _

theorem Jump.add {D E : X.Cartier} {x} (h : D.Jump x) (k : E.Jump x) :
    (D+E).Jump x := by
  obtain ⟨f,a,b⟩ := h
  obtain ⟨g,c,d⟩ := k
  exact ⟨f*g, by rw [principal_mul,add_add_add_comm,coeff_add,b,d,add_zero]
                 exact ⟨add_nonneg a c,rfl⟩⟩

theorem principal_jump (f : X.ffˣ) (x : X.pts K) :
    (principal f).Jump x :=
  ⟨f⁻¹, by simp⟩

@[simp] theorem jump_principal_add {D : X.Cartier} {f : X.ffˣ} {x} :
    (principal f + D).Jump x ↔ D.Jump x :=
  ⟨fun h => by simpa using (principal_jump f⁻¹ x).add h, (principal_jump f x).add⟩

theorem jump_div {L : LineBundle X} (s : L.RFrame) (x : X.pts K) :
    (L.div s).Jump x ↔ ∃ u : L.Section, u.app x ≠ 0 := by
  constructor
  · rintro ⟨f,h,k⟩
    rw [← LineBundle.div_smul] at h k
    obtain ⟨u,e⟩ := (LineBundle.div_nonneg _).mp h
    rw [← Section.cDiv_of_eta e, Section.cDiv_coeff_zero] at k
    exact ⟨u,k⟩
  · rintro ⟨u,h⟩
    have hu : u ≠ 0 := fun e => h (by rw [e];rfl)
    use (u.rframe hu).ratio s
    rw [← LineBundle.div_smul, LineMod.Frame.ratio_smul]
    exact ⟨Section.cDiv_nonneg hu,(Section.cDiv_coeff_zero hu x).mpr h⟩

theorem sectionsLine_cDiv {D : X.Cartier} {s : D.line.Section} (h : s ≠ 0) :
    ∃ f : X.ffˣ, (D.sectionsLine s).val = f.val ∧ principal f + D = s.cDiv h :=
  ⟨(s.rframe h).ratio D.ratFrame,rfl,
    calc
      _ = principal ((s.rframe h).ratio D.ratFrame) + D.line.div D.ratFrame :=
        congrArg _ D.div_ratFrame.symm
      _ = s.cDiv h := by rw [← LineBundle.div_smul,LineMod.Frame.ratio_smul];rfl⟩

variable [IsAlgClosed K]

theorem sectionsLine_mem_sub (D : X.Cartier) (x : X.pts K) (s : D.line.Section) :
    (D.sectionsLine s).val ∈ (D-point x).sections ↔ s.app x = 0 := by
  by_cases h : s = 0
  · simp [h]
  obtain ⟨f,a,b⟩ := sectionsLine_cDiv h
  rw [a,val_mem_sections, ← add_sub_assoc,b,sub_nonneg, ← not_ne_iff (a := s.app x),
    ← Section.cDiv_coeff_zero h]
  have k := Section.cDiv_nonneg h
  have l := nonneg_coeff.mp k x
  constructor
  · intro hp
    have := le_coeff.mp hp x
    rw [coeff_point_same] at this
    omega
  · intro hp
    exact point_le k (by omega)

private theorem eval_exists (D : X.Cartier) (x : X.pts K) :
    ∃ u : D.sections →ₗ[K] K, u.ker = (D-point x).sections.comap D.sections.subtype ∧
      (D.Jump x ↔ u ≠ 0) := by
  let e : (D.line.fiber x).Frame := Classical.ofNonempty
  let f : D.line.Section →ₗ[K] K := {
    toFun s := e.coord (s.app x)
    map_add' _ _ := map_add _ _ _
    map_smul' _ _ := map_smul _ _ _
  }
  refine ⟨f.comp D.sectionsLine.symm.toLinearMap, ?_, ?_⟩

  · ext s
    obtain ⟨t,rfl⟩ := D.sectionsLine.surjective s
    change f (D.sectionsLine.symm _) = 0 ↔ (D.sectionsLine t).val ∈ (D-point x).sections
    rw [LinearEquiv.symm_apply_apply,sectionsLine_mem_sub]
    exact e.coord.map_eq_zero_iff
  · have h := jump_div D.ratFrame x
    rw [D.div_ratFrame] at h
    rw [h, ne_eq, LinearMap.ext_iff, D.sectionsLine.surjective.forall]
    simp [f]

omit [IsAlgClosed K] in
private theorem ker_equiv {D : X.Cartier} {x} {u : D.sections →ₗ[K] K}
    (h : u.ker = (D-point x).sections.comap D.sections.subtype) :
    Nonempty (u.ker ≃ₗ[K] (D-point x).sections) := by
  rw [h]
  exact ⟨Submodule.comapSubtypeEquivOfLe (sections_mono (sub_le_self _ (point_nonneg x)))⟩

theorem finite_ac (D : X.Cartier) : Module.Finite K D.sections := by
  obtain ⟨E,a,b⟩ := exists_ge 0 D
  have : Module.Finite K E.sections := by
    refine induction_nonneg (P := fun D => Module.Finite K D.sections) a ?_ ?_
    · exact Module.Finite.equiv constants_curve.some
    intro D x _ ih
    obtain ⟨u,h,-⟩ := eval_exists (D+point x) x
    have : Module.Finite K u.ker := by
      have k := ker_equiv h
      rw [add_sub_cancel_right] at k
      exact Module.Finite.equiv k.some.symm
    have := Module.Finite.equiv u.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient u.ker
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective (sections_mono b))

attribute [local instance] finite_ac

theorem ell_zero : (0 : X.Cartier).ell = 1 := by
  rw [ell, ← constants_curve.some.finrank_eq]
  simp

open scoped Classical in
theorem ell_step (D : X.Cartier) (x : X.pts K) :
    D.ell = (D-point x).ell + (if D.Jump x then 1 else 0) := by
  obtain ⟨u,h,k⟩ := eval_exists D x
  rw [ell,← u.finrank_range_add_finrank_ker,(ker_equiv h).some.finrank_eq,
    ell,Nat.cast_add,add_comm]
  congr 1
  by_cases a : u = 0
  · rw [_root_.ite_eq_right (mt k.mp (not_not.mpr a)),a, LinearMap.range_zero,
        finrank_bot,Nat.cast_zero]
  · rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero a),_root_.ite_eq_left (k.mpr a)]
    simp

theorem ell_mono {D E : X.Cartier} (h : D ≤ E) : D.ell ≤ E.ell :=
  Int.ofNat_le.mpr (Submodule.finrank_mono (sections_mono h))

theorem ell_pos (D : X.Cartier) :
    0 < D.ell ↔ ∃ f : X.ffˣ, 0 ≤ principal f + D := by
  constructor
  · intro h
    have : Nontrivial D.sections := Module.finrank_pos_iff.mp (Int.natCast_pos.mp h)
    obtain ⟨⟨z,hz⟩,k⟩ := exists_ne (0 : D.sections)
    exact ⟨Units.mk0 z (fun e => k (Subtype.ext e)),(val_mem_sections ..).mp hz⟩
  · rintro ⟨f,h⟩
    have b := ell_mono h
    rw [ell_zero,ell_principal_add] at b
    omega

/-- Deficiency. -/
def deficiency (D : X.Cartier) : ℤ :=
  D.deg + 1 - D.ell

theorem deficiency_zero : (0 : X.Cartier).deficiency = 0 := by
  simp [deficiency,ell_zero]

open scoped Classical in
theorem deficiency_step (D : X.Cartier) (x : X.pts K) :
    (D+point x).deficiency =
      D.deficiency + if (D+point x).Jump x then 0 else 1 := by
  unfold deficiency
  rw [deg_add,deg_point, ell_step (D+point x) x,add_sub_cancel_right]
  split <;> omega

theorem deficiency_mono {D E : X.Cartier} (h : D ≤ E) :
    D.deficiency ≤ E.deficiency := by
  refine induction_le (P := fun E => D.deficiency ≤ E.deficiency) h le_rfl ?_
  intro A x _ ih
  rw [deficiency_step]; split <;> omega

/-- Positivity hypothesis: an effective divisor whose high multiples
after any twist are basepoint free at any prescribed point. -/
def Cofinal (H : X.Cartier) : Prop :=
  0 ≤ H ∧ ∀ D x, ∀ᶠ n : ℕ in atTop, (D + n • H).Jump x

namespace Cofinal

variable {H : X.Cartier} (h : H.Cofinal)
include h

private theorem eventual_pair_le {D E : X.Cartier} (le : D ≤ E) :
    ∀ᶠ n : ℕ in atTop, (D + n • H).deficiency = (E + n • H).deficiency := by
  refine induction_le (P := fun E => ∀ᶠ n : ℕ in atTop,
    (D + n • H).deficiency = (E + n • H).deficiency) le
    (Eventually.of_forall fun _ => rfl) ?_
  intro A x _ ih
  filter_upwards [ih,h.2 (A+point x) x] with n e k
  rw [add_right_comm A] at k
  rw [add_right_comm A,e,deficiency_step,_root_.ite_eq_left k,add_zero]

theorem eventual_pair (D E : X.Cartier) :
    ∀ᶠ n : ℕ in atTop, (D + n • H).deficiency = (E + n • H).deficiency := by
  obtain ⟨A,a,b⟩ := exists_ge D E
  filter_upwards [eventual_pair_le h a,eventual_pair_le h b] with _ i j
  exact i.trans j.symm

theorem deg_principal (f : X.ffˣ) : (principal f).deg = 0 := by
  obtain ⟨n,e⟩ := (h.eventual_pair (principal f) 0).exists
  rw [zero_add,deficiency,deficiency,ell_principal_add,deg_add] at e
  omega

theorem exists_maximum : ∃ D : X.Cartier, ∀ E : X.Cartier, E.deficiency ≤ D.deficiency := by
  obtain ⟨N,a⟩ := eventually_atTop.mp (h.eventual_pair 0 H)
  have b (m : ℕ) (hm : N ≤ m) :
      (N • H).deficiency = (m • H).deficiency := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [ih,succ_nsmul']
      simpa only [zero_add] using a m hm
  refine ⟨N • H,fun E => ?_⟩
  obtain ⟨m,e,k⟩ := ((h.eventual_pair E 0).and (eventually_ge_atTop N)).exists
  rw [zero_add] at e
  rw [b _ k, ← e]
  exact deficiency_mono (le_add_of_nonneg_right (nsmul_nonneg h.1 _))

end Cofinal

/-- If D + x has a base point at x, then
`a ↦ l(a) + deficiency(D-a)` is nonincreasing as we add x. -/
theorem mono_of_gap {D : X.Cartier} {x} (gap : ¬ (D+point x).Jump x) (A : X.Cartier) :
    (A+point x).ell + (D-(A+point x)).deficiency ≤ A.ell + (D-A).deficiency := by
  rw [ell_step _ x, add_sub_cancel_right]
  have h := deficiency_step (D-(A+point x)) x
  rw [show D-(A+point x)+point x = D-A by abel] at h
  rw [h]
  split
  · rename_i i
    have k : ¬ (D-A).Jump x := by
      intro j
      exact gap (by rw [← sub_add_cancel D A, add_assoc]; exact j.add i)
    rw [_root_.ite_eq_right k]
    omega
  · split <;> omega

theorem ell_eq_zero_of_negative (hp : ∀ f : X.ffˣ, (principal f).deg = 0)
    {D : X.Cartier} (h : D.deg < 0) : D.ell = 0 := by
  refine le_antisymm (le_of_not_gt ?_) D.ell_nonneg
  intro i
  obtain ⟨f,k⟩ := D.ell_pos.mp i
  exact h.not_ge (by simpa [hp] using deg_nonneg k)

theorem jump_of_large (hp : ∀ f : X.ffˣ, (principal f).deg = 0) {g : ℤ}
    (hg : ∀ A : X.Cartier, A.deficiency ≤ g) {D : X.Cartier} (h : 2*g - 2 < D.deg)
    (x : X.pts K) : (D + point x).Jump x := by
  by_contra gap
  let A (n : ℕ) := n • point x - point x
  have k (n : ℕ) : (A n).ell + (D-A n).deficiency ≤ g := by
    induction n with
    | zero =>
      rw [ell_eq_zero_of_negative hp (by simp [A]),zero_add]
      exact hg _
    | succ n ih =>
      rw [show A (n+1) = A n + point x by dsimp [A];rw [succ_nsmul];abel]
      exact (mono_of_gap gap (A n)).trans ih
  let n := D.deg.toNat + 2
  specialize k n
  have d : (D-A n).deg < 0 := by simp [A,n];omega
  rw [deficiency, ell_eq_zero_of_negative hp d, deg_sub] at k
  have i := hg (A n)
  rw [deficiency] at i
  omega

theorem maximal_of_large (hp : ∀ f : X.ffˣ, (principal f).deg = 0) {g : ℤ}
    (hg : ∀ A : X.Cartier, A.deficiency ≤ g) {D : X.Cartier} (h : 2*g - 2 < D.deg)
    (E : X.Cartier) : E.deficiency ≤ D.deficiency := by
  obtain ⟨A,a,b⟩ := exists_ge D E
  refine (deficiency_mono b).trans ?_
  refine induction_le (P := fun A => A.deficiency ≤ D.deficiency) a le_rfl ?_
  intro B x le ih
  rw [deficiency_step, _root_.ite_eq_left (jump_of_large hp hg (h.trans_le (deg_mono le)) x), add_zero]
  exact ih

end Sch.Cartier
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
