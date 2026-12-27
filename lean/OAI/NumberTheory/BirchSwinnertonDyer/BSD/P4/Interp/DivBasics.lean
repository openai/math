module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI

/-!
# Divisor tables at all levels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ


private lemma count {X : Sch Ω} [X.IsCurve] {L : LineBundle X}
    (s : L.Section) {ι : Type} [Fintype ι] (p : ι → X.pts Ω) (m : ι → ℕ)
    (hi : Function.Injective p) (ho : ∀ a, s.order (p a) = m a)
    (ha : ∀ x : X.pts Ω, s.app x = 0 → ∃ a, p a = x) :
    s ≠ 0 ∧ L.degree = (∑ a, m a : ℕ) := by
  classical
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (Finset.univ.image p)
    obtain ⟨a,rfl⟩ := ha x rfl
    simp at hx
  refine ⟨hs, ?_⟩
  have hsub : s.zeros.support ⊆ Finset.univ.image p := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    apply ha
    by_contra h
    have he := LineBundle.Section.order_eq_zero.mpr h
    rw [s.order_eq_zeros hs] at he
    exact (Finsupp.mem_support_iff.mp hx) (by exact_mod_cast he)
  rw [s.degree_eq_zeroCount hs, LineBundle.Section.zeroCount,
      s.zeros.sum_of_support_subset hsub _ (fun _ _ => rfl),
      Finset.sum_image hi.injOn]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact_mod_cast (s.order_eq_zeros hs _).symm.trans (ho a)

namespace Tower
variable (T : Tower)

/-- Degree of the line bundle at base level, strictly positive. -/
def baseDeg : ℕ := (T.L.pull T.q).degree.toNat

/-- Degree of the line bundle at level n. -/
def deg (n : ℕ+) : ℕ := (T.line n).degree.toNat

lemma baseDeg_pos : 0 < T.baseDeg := Int.pos_iff_toNat_pos.mp T.positive

lemma degree_base : (T.L.pull T.q).degree = T.baseDeg := (Int.toNat_of_nonneg T.positive.le).symm

lemma degree_line_mul (n : ℕ+) :
    (T.line n).degree = (T.p n).curveDegree * T.baseDeg := by
  rw [← T.degree_base]
  exact (T.L.pull T.q).degree_pull (T.p n)

lemma degree_line_pos (n : ℕ+) : 0 < (T.line n).degree := by
  rw [degree_line_mul]
  exact_mod_cast mul_pos (T.pdeg n) T.baseDeg_pos

lemma degree_line (n : ℕ+) : (T.line n).degree = T.deg n :=
  (Int.toNat_of_nonneg (T.degree_line_pos n).le).symm

lemma deg_pos (n : ℕ+) : 0 < T.deg n := Int.pos_iff_toNat_pos.mp (T.degree_line_pos n)

lemma deg_eq (n : ℕ+) : T.deg n = (T.p n).curveDegree * T.baseDeg := by
  exact_mod_cast (T.degree_line n).symm.trans (T.degree_line_mul n)

end Tower

namespace DivTable
variable {T : Tower} (U : DivTable T) (n : ℕ+)

instance : Fintype (U.Index n) := Fintype.ofFinite _

/-- The interpolation section at this level. -/
abbrev sec : (T.line n).Section := T.liftSection n U.U

lemma generate (x : (T.X n).pts Ω) :
    (U.sec n).app x ≠ 0 ∨ (T.liftSection n T.R).app x ≠ 0 := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨a,ha⟩ := U.all _ (show (U.U.pull T.q).app ((T.p n).onPts Ω x) = 0 from not_not.mp h)
  change (T.R.pull T.q).app ((T.p n).onPts Ω x) ≠ 0
  rw [← ha]
  exact U.nonzero a

lemma sec_order (a : U.Index n) : (U.sec n).order a.pt = a.mult := by
  change ((U.U.pull T.q).pull (T.p n)).order a.pt = _
  rw [LineBundle.Section.order_pull, T.pram n _ _ a.over, mul_one, a.over]
  exact U.order _

lemma sec_app (a : U.Index n) : (U.sec n).app a.pt = 0 := by
  rw [← LineBundle.Section.one_le_order_iff, sec_order]
  exact_mod_cast a.pos

lemma ref_ne (a : U.Index n) : (T.liftSection n T.R).app a.pt ≠ 0 :=
  (U.generate n _).resolve_left (not_not.mpr (U.sec_app n a))

lemma sec_app_eq_zero (x : (T.X n).pts Ω) :
    (U.sec n).app x = 0 ↔ ∃ a : U.Index n, a.pt = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := U.all ((T.p n).onPts Ω x) h
    exact ⟨⟨a,x,ha.symm⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact U.sec_app n a

lemma sec_ne : U.sec n ≠ 0 :=
  (count (U.sec n) _ _ Index.pt_injective (U.sec_order n)
    (fun x => (U.sec_app_eq_zero n x).mp)).1

lemma sum_mult [Fintype U.I] : ∑ a, U.mult a = T.baseDeg := by
  have h := (count (U.U.pull T.q) _ _ U.inj U.order U.all).2
  exact_mod_cast h.symm.trans T.degree_base

lemma sum_mult_index : ∑ a : U.Index n, a.mult = T.deg n := by
  have h := (count (U.sec n) _ _ Index.pt_injective (U.sec_order n)
    (fun x => (U.sec_app_eq_zero n x).mp)).2
  exact_mod_cast h.symm.trans (T.degree_line n)

instance : Nonempty (U.Index n) := by
  by_contra! h
  have := U.sum_mult_index n
  simp [(T.deg_pos n).ne] at this

instance : Nonempty U.I := ⟨(Classical.ofNonempty : U.Index 1).base⟩

lemma fiber_card (a : U.I) :
    Nat.card {b : U.Index n // b.base = a} = (T.p n).curveDegree := by
  obtain ⟨S,hS,h⟩ := (T.p n).fiber_formula (T.pdeg n) (U.center a)
  let e : {b : U.Index n // b.base = a} ≃ S :=
    { toFun := fun b => ⟨b.1.pt, (hS _).mpr (b.1.over.trans (congrArg _ b.2))⟩
      invFun := fun x => ⟨⟨a,x.1,(hS _).mp x.2⟩,rfl⟩
      left_inv := fun b => Subtype.ext (Index.pt_injective rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hone : ∀ x ∈ S, (T.p n).ramification x = 1 :=
    fun x hx => T.pram n _ _ ((hS _).mp hx)
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_one] at h
  exact_mod_cast h

lemma fiber_nonempty (a : U.I) : ∃ b : U.Index n, b.base = a :=
  nonempty_subtype.mp (Nat.card_pos_iff.mp (by rw [U.fiber_card n a]; exact T.pdeg n)).1

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
