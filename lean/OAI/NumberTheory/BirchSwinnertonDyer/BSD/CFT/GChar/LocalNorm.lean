module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Scaling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AdeleLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Local norm subgroups, including the archimedean calculation
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Module GalAbs

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace GChar

lemma open_norms {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    (m : GChar F) : IsOpen (m.norms : Set Fˣ) := by
  have p := m.pos
  have r : Set.range (fun x : F => x^m.order) ∈ 𝓝 (1:F) := by
    have e := (hasStrictDerivAt_pow m.order (1:F)).map_nhds_eq (by simpa using p.ne')
    simp only [one_pow] at e
    exact e.ge range_mem_map
  apply m.norms.isOpen_of_mem_nhds
  filter_upwards [Units.continuous_val.tendsto (1:Fˣ) r]
  rintro x ⟨y,hy⟩
  have n : y ≠ 0 := by rintro rfl; simp only [zero_pow p.ne'] at hy; exact x.ne_zero hy.symm
  rw [show x = (Units.mk0 y n)^m.order from Units.ext hy.symm]
  exact m.pow_norm _

lemma N_open (m : GChar K) (v : Place K) : IsOpen (m.N v : Set v.Completionˣ) :=
  (m.atV v).open_norms

section arch
variable (v : IPlace K) (t : GChar v.Completion)

lemma arch_trivial (h : t.χ v.localConj = 1) : t.order = 1 ∧ t.norms = ⊤ := by
  have e : t.χ = 1 := by ext σ; rcases v.local_eq_or σ with rfl|rfl; exact map_one t.χ; exact h
  have r : t.order = 1 := by simp [order,e]
  exact ⟨r,top_unique (fun x _ => by simpa [r] using t.pow_norm x)⟩

lemma arch_nontrivial (h : t.χ v.localConj ≠ 1) :
    t.order = 2 ∧ t.norms.index = 2 ∧ -1 ∉ t.norms := by
  classical
  have ne : v.localConj ≠ 1 := fun e => h (by rw [e,map_one])
  have r : v.IsReal := not_not.mp (mt v.localConj_eq_one_iff.mpr ne)
  have c : t.Cuts (AlgebraicClosure v.Completion) := by
    intro a
    rw [quotient_ker_eq a (AlgHom.id _ _)]
    ext σ
    rw [mem_quotient_ker]
    rcases v.local_eq_or σ with rfl | rfl
    · exact iff_of_true (fun _ => rfl) (map_one t.χ)
    · exact iff_of_false (fun p => ne (AlgEquiv.ext p)) h
  have d : t.order = 2 := by
    rw [← c.degree, ← IsGalois.card_aut_eq_finrank]
    exact v.card_two r
  have not : -1 ∉ t.norms := by
    rw [c.norms]; rintro ⟨x,hx⟩
    have e := Algebra.norm_eq_prod_automorphisms v.Completion x.val
    have ee : Algebra.norm v.Completion x.val = -1 := congrArg Units.val hx
    have un : Finset.univ = {1,v.localConj} := by ext σ; simpa using v.local_eq_or σ
    rw [ee,map_neg,map_one,un,Finset.prod_pair ne.symm] at e
    have g := congrArg v.toComplex e
    rw [map_neg,map_one,map_mul,v.localConj_spec r] at g
    rw [show (1:GalAbs v.Completion) x.val = x.val from rfl,Complex.star_def,Complex.mul_conj] at g
    have := congrArg Complex.re g
    simp at this
    exact (Complex.normSq_nonneg _).not_gt (by rw [← this]; simp)
  let A := v.equivReal r
  have pos (x : v.Completionˣ) (p : 0 ≤ A x) : x ∈ t.norms := by
    obtain ⟨y,hy⟩ := A.surjective (Real.sqrt (A x))
    have s : y ^ t.order = x.val := A.injective (by rw [d,map_pow,hy,Real.sq_sqrt p])
    have n : y ≠ 0 := by rintro rfl; rw [d] at s; simp at s; exact x.ne_zero s.symm
    rw [← show (Units.mk0 y n)^t.order = x from Units.ext s]
    exact t.pow_norm _
  refine ⟨d,Subgroup.index_eq_two_iff.mpr ⟨-1,fun x => ?_⟩,not⟩
  have bad (p : x * -1 ∈ t.norms) (q : x ∈ t.norms) : False :=
    not ((t.norms.mul_mem_cancel_left q).mp p)
  rcases le_total 0 (A x.val) with u | u
  · exact .inr ⟨pos _ u, fun p => bad p (pos _ u)⟩
  · have p : x * -1 ∈ t.norms := pos _ (by simpa using u)
    exact .inl ⟨p,bad p⟩

end arch

variable (m : GChar K)
lemma arch_minus (v : IPlace K) :
    -1 ∈ m.N (.infinite v) ↔ m.χ v.conj = 1 := by
  let t : GChar v.Completion := m.atV (.infinite v)
  change -1 ∈ t.norms ↔ t.χ v.localConj = 1
  exact ⟨not_imp_not.mp (fun h => (arch_nontrivial _ _ h).2.2),fun h => by rw [(arch_trivial _ _ h).2]; trivial⟩

namespace Cuts
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

variable [IsGalois K L] {m} (h : m.Cuts L)

include h

lemma N_index_fin (v : FPlace K) : (m.N (.finite v)).index = (m.atV (.finite v)).order := by
  obtain ⟨w,e⟩ := FPlace.below_surjective K L v
  let := w.completionAlg e
  have t := w.isCompletionTower e
  have : IsGalois v.Completion w.Completion := t.isGalois
  have : FiniteDimensional v.Completion w.Completion := t.finiteDimensional
  let f : GChar v.Completion := m.atV (.finite v)
  have c : f.Cuts w.Completion := h.loc t
  have := c.cyclic
  change f.norms.index = f.order
  rw [c.norms, local_cyclic_norm_index,c.degree]

variable {v : FPlace K} (hv : m.unr v) {w : FPlace L}
include hv

lemma q (e : w.below K = v) :
    w.q = v.q ^ (m.atV (.finite v)).order := by
  let := w.completionAlg e
  have d : w.relDegree K = (m.atV (.finite v)).order := h.relDegree (w.isCompletionTower e)
  rw [w.relDegree_eq K,(h.ram e).mp hv,one_mul] at d
  rw [w.q_eq_pow K,e,d]

lemma ord_norm [NormedAlgebra v.Completion w.Completion]
    (t : v.IsCompletionTower w) (x : w.Completionˣ) :
    DVR.ord v (normTo v.Completion x) = (m.atV (.finite v)).order * DVR.ord w x := by
  apply neg_injective
  apply (zpow_right_strictMono₀ (by exact_mod_cast v.one_lt_q : (1:ℝ) < v.q)).injective
  dsimp only
  rw [← DVR.mod]
  have g : modAt (.finite v) (normTo v.Completion x) = modAt (.finite w) x :=
    tower_mod_norm t x.val
  rw [g,DVR.mod,h.q hv t.below_fin,Nat.cast_pow,← mul_neg,zpow_mul,zpow_natCast]

lemma norm_ord (e : w.below K = v) (x : w.Completionˣ) :
    ‖(x:w.Completion)‖ = ‖(DVR.π v : v.Completion)‖ ^ DVR.ord w x := by
  let := w.completionAlg e
  have t := w.isCompletionTower e
  have a := tower_norm_norm t x.val
  have d := h.relDegree t
  rw [d] at a
  change ‖(normTo v.Completion x : v.Completion)‖ = _ at a
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (m.atV (.finite v)).pos.ne').mp
  obtain ⟨u,hu,l⟩ := DVR.split v (normTo v.Completion x)
  rw [← a,l,Units.val_mul,norm_mul,(U_finite _ _).mp hu,mul_one,Units.val_zpow_eq_zpow_val,
    norm_zpow,h.ord_norm hv t,mul_comm,zpow_mul,zpow_natCast]

lemma frob_test (x : v.Completionˣ) :
    x ∈ m.N (.finite v) ↔ m.χ v.arithFrob ^ DVR.ord v x = 1 := by
  let f : v.Completionˣ →* QZ :=
    { toFun x := m.χ v.arithFrob ^ DVR.ord v x
      map_one' := by rw [DVR.ord_one,zpow_zero]
      map_mul' := by intros; rw [DVR.ord_mul,zpow_add] }
  have r : f.range = Subgroup.zpowers (m.χ v.arithFrob) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
    · rw [Subgroup.zpowers_le]
      exact ⟨DVR.π v,by simp [f,DVR.ord_pi]⟩
  have le : m.N (.finite v) ≤ f.ker := by
    obtain ⟨w,e⟩ := FPlace.below_surjective K L v
    let := w.completionAlg e
    have t := w.isCompletionTower e
    rw [h.N_eq t]
    rintro _ ⟨y,rfl⟩
    change m.χ v.arithFrob ^ DVR.ord v (normTo v.Completion y) = 1
    rw [h.ord_norm hv t,zpow_mul,zpow_natCast,← m.frob_order hv,pow_orderOf_eq_one,one_zpow]
  have eq := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_ker,r,Nat.card_zpowers,m.frob_order hv,h.N_index_fin,
    mul_eq_right₀ (m.atV _).pos.ne', Subgroup.relIndex_eq_one] at eq
  exact ⟨fun hx => le hx, fun hx => eq hx⟩

end Cuts

omit [Places K] in
lemma with_extension {P : Prop}
    (h : ∀ (L : Type) [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L],
      m.Cuts L → P) : P := by
  obtain ⟨E,e⟩ := m.realized
  let := NumberField.of_module_finite K E
  let := Places.canonical E
  exact h E e

lemma frob_test {v : FPlace K} (h : m.unr v) (x) :
    x ∈ m.N (.finite v) ↔ m.χ v.arithFrob ^ DVR.ord v x = 1 :=
  m.with_extension (fun _ _ _ _ _ _ c => c.frob_test h x)

lemma U_le_N {v : FPlace K} (h : m.unr v) : U (.finite v) ≤ m.N (.finite v) := by
  intro x hx
  rw [m.frob_test h,(DVR.ord_zero _ _).mpr hx,zpow_zero]

lemma N_tail : ∀ᶠ v in cofinite, U v ≤ m.N v :=
  Place.eventually_cofinite_iff.mpr (m.tail.mono fun _ => m.U_le_N)

lemma N_index (v : Place K) : (m.N v).index = (m.atV v).order := by
  cases v with
  | finite v => exact m.with_extension (fun _ _ _ _ _ _ c => c.N_index_fin v)
  | infinite v =>
    let t : GChar v.Completion := m.atV (.infinite v)
    change t.norms.index = t.order
    by_cases h : t.χ v.localConj = 1
    · obtain ⟨a,b⟩ := arch_trivial v t h; rw [a,b,Subgroup.index_top]
    · obtain ⟨a,b,_⟩ := arch_nontrivial v t h; rw [a,b]

end GChar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
