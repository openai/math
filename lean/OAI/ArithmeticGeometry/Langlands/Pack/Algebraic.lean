module

public import OAI.ArithmeticGeometry.Langlands.Pack.Ground
import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Realize
import OAI.ArithmeticGeometry.Langlands.Pack.RankLaw
import OAI.ArithmeticGeometry.Langlands.Pack.PhaseStock
import OAI.ArithmeticGeometry.Langlands.Pack.Locale

/-!
# Algebraic case: finite extension

If the values are algebraic, transfer forces them into one finite
extension. In the mirror, independence of algebraic numbers is
preserved from rational to low-field coefficients. Thus the rank
move traps subsequent values in the same field.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open Sim Filter Real Finset Module

variable {K : Type} [NontriviallyNormedField K]

section preservation
variable {F : Type} [Field F]

private theorem change_indep
    {C E : Type} [Field C] [Field E] [CharZero C] [CharZero E] [CharZero F] [Algebra C F]
    {X J : Type} [Fintype X]
    (f : E →+* F) (b : Basis J ℚ E) (hb : LinearIndependent C (f ∘ b))
    (v : X → E) (hv : LinearIndependent ℚ v) :
    LinearIndependent C (f ∘ v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨p,one,zero⟩ := picker hv i
  let q : E →ₗ[ℚ] C := (Algebra.linearMap ℚ C).comp p
  obtain ⟨r,hr⟩ :=
    ((Finsupp.linearCombination C (q ∘ b)).comp hb.repr).exists_extend
  let g : E →ₐ[ℚ] F := { f with commutes' := map_ratCast f }
  have eq : (r.restrictScalars ℚ).comp g.toLinearMap = q := by
    apply b.ext
    intro j
    have t := LinearMap.congr_fun hr
      ⟨f (b j),Submodule.subset_span ⟨j,rfl⟩⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hb.repr_eq_single j _ rfl,
      Finsupp.linearCombination_single,one_smul] at t
    exact t
  have eval (j) : r ((f ∘ v) j) = ((p (v j) : ℚ) : C) :=
    LinearMap.congr_fun eq _
  have t := congrArg r hc
  rw [map_sum,map_zero] at t
  simp_rw [map_smul,eval,smul_eq_mul] at t
  rwa [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne ↦ by rw [zero j ne]; simp),
    one,Rat.cast_one,mul_one] at t

variable [Ground K] {s : Horizon} (M : Mirror s K F)

private theorem preserve_basis {E : Type} [Field E] [NumberField E]
    (f : E →+* K) :
    LinearIndependent M.low (M.incl ∘ (f ∘ (NF.basis E))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra ne
  obtain ⟨d,dn,-,clear⟩ := M.common c
  have has (j) : ∃ z, M.Pen z ((d * c j : M.low) : F) := clear j
  choose z hz using has
  let x n := ∑ j, (z j n : K) * f (NF.basis E j)
  have lifts : M.Lifts x 0 := by
    have eq : ∑ j, ((d * c j : M.low) : F) * M.incl (f (NF.basis E j)) = 0 := by
      change ∑ j, (d * c j) • ((M.incl ∘ f ∘ (NF.basis E)) j) = 0
      simp_rw [mul_smul]
      rw [← smul_sum,hc,smul_zero]
    rw [← eq]
    exact Mirror.Lifts.sum (fun j ↦ (hz j).lifts.mul (M.const_lifts _)) univ
  obtain ⟨D,hD⟩ := NF.overhead f
  have nz : ((d * c i : M.low) : F) ≠ 0 :=
    fun e ↦ mul_ne_zero dn ne (Subtype.ext e)
  have small (j) := (hz j).slow 1 zero_lt_one
  obtain ⟨n,lo,zn,sn,bigD,pos⟩ :=
    (((lifts.zero.mp rfl).lt (-((NF.rank E:ℝ) + 1))).and (((hz i).nonzero nz).and
      ((eventually_all.mpr small).and
        ((s.big.eventually (eventually_ge_atTop D)).and s.positive)))).exists
  have width (j) : |(z j n : ℝ)| ≤ exp (s.H n) :=
    (sn j).trans (by rw [one_mul])
  have sep := NF.sep_basis hD pos.le (fun j ↦ z j n) width
    (fun e ↦ zn (congrFun e i))
  exact not_lt_of_ge sep (lo.trans_le (exp_le_exp.mpr (by linarith)))

private theorem preserve [CharZero K] [CharZero F] {X : Type} [Fintype X]
    (v : X → K) (hv : ∀ i, IsAlgebraic ℚ (v i)) (ind : LinearIndependent ℚ v) :
    LinearIndependent M.low (M.incl ∘ v) := by
  let E := IntermediateField.adjoin ℚ (Set.range v)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i,rfl⟩; exact (hv i).isIntegral)
  let := NumberField.of_module_finite ℚ E
  let w i : E := ⟨v i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have win : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have e := congrArg E.val hc
    simp only [map_sum,map_zero] at e
    exact Fintype.linearIndependent_iff.mp ind c e
  exact change_indep (M.incl.comp E.val.toRingHom) (NF.basis E)
    (preserve_basis M _) w win

end preservation

variable [CharZero K]

/-- Doubling the dimension outside a field. -/
private theorem joint_ind {E : IntermediateField ℚ K} {X : Type} [Fintype X]
    (b : Basis X ℚ E) {y : K} (hy : y ∉ E) :
    LinearIndependent ℚ (plus (E.val ∘ b) id y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  let v := ∑ i, c (.inl i) • b i
  let w := ∑ i, c (.inr i) • b i
  have e : (v : K) + y * (w:K) = 0 := by
    change E.val v + y * E.val w = 0
    unfold v w
    rw [map_sum,map_sum,mul_sum]
    refine (congrArg (_ + ·) (sum_congr rfl ?_)).trans hc
    intro i _
    exact mul_smul_comm _ _ _
  have wk : (w : K) = 0 := by
    by_contra ne
    have : y = -(v : K) / w := (eq_div_iff ne).mpr (by linear_combination e)
    exact hy (this ▸ E.div_mem (E.neg_mem v.property) w.property)
  rw [wk,mul_zero,add_zero] at e
  have test := Fintype.linearIndependent_iff.mp b.linearIndependent
  rintro (i|i)
  · exact test (fun j ↦ c (.inl j)) (Subtype.ext e) i
  · exact test (fun j ↦ c (.inr j)) (Subtype.ext wk) i

private theorem field_price {E : IntermediateField ℚ K} {X : Type} [Fintype X]
    {F C : Type} [Field F] [Field C] [CharZero F] [CharZero C] [Algebra C F]
    (f : K →+* F) (b : Basis X ℚ E) {y : K} (hy : y ∈ E) :
    price C (plus (f ∘ E.val ∘ b) id (f y)) ≤ Fintype.card X := by
  let u := f ∘ E.val ∘ b
  let S := Submodule.span C (Set.range u)
  have mem (z : E) : f z ∈ S := by
    change f (E.val z) ∈ S
    rw [← b.sum_repr z, map_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    have t : u i ∈ S := Submodule.subset_span ⟨_,rfl⟩
    have a (q : ℚ) (w : E) : f (E.val (q • w)) = (q:C) • f (E.val w) := by
      simp [Algebra.smul_def]
    rw [a]
    exact S.smul_mem _ t
  apply le_trans _ (price_card C u)
  apply price_le
  rintro (i|i)
  · exact mem (b i)
  · change f y * f (b i) ∈ S
    rw [← map_mul]
    exact mem (⟨y,hy⟩ * b i)

/-- If all values are algebraic, they are in a single finite extension
(which we allow to include a prescribed algebraic element as well). -/
public theorem one_field [Ground K] {b : PhaseBase K} (hb : GoodPhase b)
    {d : ℤ} {s : Seq K} (transfer : Transfer (twisted d s))
    (alg : ∀ p j, 0 < j → IsAlgebraic ℚ (s p j)) {z : K} (hz : IsAlgebraic ℚ z) :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ z ∈ E ∧
      ∀ p j, 0 < j → s p j ∈ E := by
  obtain ⟨F,_,⟨M⟩⟩ := Mirror.exists_field Horizon.standard K
  let := M.char_zero
  obtain ⟨δ,dp,move⟩ := transfer.move (ε := (1/2)/3) (by norm_num)
  obtain ⟨T₀,start⟩ := eventually_atTop.mp (move.and (eventually_gt_atTop 0))
  let S := insert z (Set.range (fun q : ↥(band 0 T₀) ↦ s q 1))
  have : S.Finite := (Set.finite_range _).insert _
  have : Finite S := this
  let E := IntermediateField.adjoin ℚ S
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro x (rfl|⟨q,rfl⟩)
    · exact hz.isIntegral
    · exact (alg _ _ Nat.one_pos).isIntegral)
  have incl : S ⊆ E := IntermediateField.subset_adjoin _ _
  refine ⟨E,fd,incl (Or.inl rfl),?_⟩
  refine propagate (start T₀ le_rfl).2 (fun p j ↦ s p j ∈ E)
    (fun p hp ↦ incl (Or.inr ⟨⟨p,hp⟩,rfl⟩)) ?_
  let := NumberField.of_module_finite ℚ E
  intro T hT band p j hj
  by_contra outside
  let e := NF.basis E
  let w := E.val ∘ e
  let y := s p j
  have wind : LinearIndependent ℚ (plus w id y) := joint_ind e outside
  have wa (i) : IsAlgebraic ℚ (w i) :=
    (IsAlgebraic.of_finite ℚ _).algHom E.val
  have all (i) : IsAlgebraic ℚ (plus w id y i) := by
    rcases i with i|i
    · exact wa i
    · exact (alg p j hj.1).mul (wa i)
  have ind : LinearIndependent M.low (plus (M.incl ∘ w) id (M.incl y)) := by
    have e' : plus (M.incl ∘ w) id (M.incl y) = M.incl ∘ plus w id y := by
      ext (i|i)
      · rfl
      · exact (map_mul _ _ _).symm
    rw [e']
    exact preserve M _ all wind
  obtain ⟨m,tp⟩ := start T hT
  have rank := m.map tp.le dp (by norm_num) M.incl (M.simulates hb)
  have absurd : (Fintype.card (NF.Axis E) : ℝ) ≤ (1/2)*Fintype.card (NF.Axis E) := by
    refine rank p j hj _ _ ind ∅ (by rw [mass_empty]; positivity) (fun q qs _ ↦ ?_)
    exact (field_price M.incl e (band q qs)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
  have pos : (0:ℝ) < Fintype.card (NF.Axis E) := Nat.cast_pos.mpr Fintype.card_pos
  linarith

end OAI.ArithmeticGeometry.Langlands.Pack
