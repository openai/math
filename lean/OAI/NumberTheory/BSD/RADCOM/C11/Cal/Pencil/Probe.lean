module

public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits.Op
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Flag
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Bits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} {V : C.Ob}

section Diagonal

variable [C.Length] [C.Complete]
variable {ι : Type*}

private lemma len_act_sum_le (X : Lat V) (s : Finset ι) (f : ι → V.End) :
    len (act (∑ i ∈ s, f i) X) ≤ ∑ i ∈ s, len (act (f i) X) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (len_mono (act_add ..)).trans ?_
    rw [eq_sub_of_add_eq' (len_val ..)]
    exact (sub_le_self _ (len_nonneg _)).trans (add_le_add le_rfl ih)

variable [Fintype ι] (μ : MatrixUnits ι V.End)

private lemma pack_col (Z : ι → Lat V) (j) (s : Finset ι) :
    len (s.sup fun i => act (μ.e i j) (Z i)) = ∑ i ∈ s, len (act (μ.e i j) (Z i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih]
    apply len_pair
    let m : Mask V := ⟨μ.e i i, μ.mul_same ..⟩
    refine le_bot_iff.mp (le_trans (inf_le_inf ?_ ?_) m.disjoint.le)
    · exact m.act_le_space (μ.mul_same ..) _
    · rw [Finset.sup_le_iff]
      intro k hk
      apply mᶜ.act_le_space
      simp [Mask.compl_p, m, sub_mul, μ.mul_ne i i k j (ne_of_mem_of_not_mem hk hi).symm]

private lemma pack_row (X : Lat V) (i) :
    len X ≤ ∑ j, len (act (μ.e i j) X) := by
  calc
    _ = len (act (∑ j, μ.e j i * μ.e i j) X) := by
      simp [μ.mul_same, μ.sum]
    _ ≤ _ := by
      refine (len_act_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [act_mul]
      exact len_act_le ..

/-- Pack the j-th column of each Zᵢ into the i-th row in Y. -/
lemma pack {Z : ι → Lat V} {Y : Lat V}
    (h : ∀ i j, act (μ.e i j) (Z i) ≤ Y) :
    ∑ i, len (Z i) ≤ ∑ _j : ι, len Y := by
  refine (Finset.sum_le_sum (fun i _ => pack_row μ (Z i) i)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← pack_col]
  exact len_mono (Finset.sup_le_iff.mpr fun i _ => h i j)

open scoped BigOperators

lemma dist_diagonal [Nonempty ι] (x : V.Flag) (h : ∀ i j, StableF (μ.e i j) x)
    {a : V.End} (ha : IsUnit a) {f : ι → V.End} (hf : ∀ i, IsUnit (f i))
    (he : ∀ i j, μ.e i j * f i = a * μ.e i j) :
    dist x (actF a x) ^ 2 ≤ 𝔼 i, dist x (actF (f i) x) ^ 2 := by
  suffices ∑ _i : ι, dist x (actF a x) ^ 2 ≤ ∑ i, dist x (actF (f i) x) ^ 2 by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    exact (le_div_iff₀' (by exact_mod_cast Fintype.card_pos)).mpr this
  refine CompareFlags.dist_sq_le (fun _ => rfl) ?_ ?_
  · intro t
    exact Finset.sum_congr rfl fun i _ => by
      rw [cut_actF (hf i), cut_actF ha, len_act_unit (hf i), len_act_unit ha]
  · intro s t
    apply pack μ
    intro i j
    refine (act_below_inf ..).trans (inf_le_inf (h i j s) ?_)
    rw [cut_actF (hf i), cut_actF ha, ← act_mul, he, act_mul]
    exact act_mono _ (h i j t)

end Diagonal

/-- Matrix units on left+right bits and a commuting function action. -/
structure Probe (V : C.Ob) (I Λ Ξ k : Type)
    [Fintype I] [DecidableEq I] [Field k] [Algebra k V.End] where
  B : (Λ × Ξ → k) →ₐ[k] V.End
  μ : MatrixUnits (Bits I) V.End
  commute (i j f) : Commute (μ.e i j) (B f)

namespace Probe

variable {I Λ Ξ k : Type} [Fintype I] [DecidableEq I] [Field k] [Algebra k V.End]
variable (P : Probe V I Λ Ξ k)

def lift : (Λ × Ξ → BitMat I k) →ₐ[k] V.End :=
  (P.μ.act P.B P.commute).comp (Matrix.piAlgEquiv k).symm.toAlgHom

lemma lift_eq (A) :
    P.lift A = ∑ i, ∑ j, P.B (fun w => A w i j) * P.μ.e i j := rfl

lemma lift_mem (S : Subring V.End) (he : ∀ i j, P.μ.e i j ∈ S)
    (A : Λ × Ξ → BitMat I k) (h : ∀ i j, P.B (fun w => A w i j) ∈ S) :
    P.lift A ∈ S := by
  rw [lift_eq]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.mul_mem (h i j) (he i j)

lemma lift_commutes (y : V.End) (he : ∀ i j, Commute y (P.μ.e i j))
    (A : Λ × Ξ → BitMat I k) (h : ∀ i j, Commute y (P.B (fun w => A w i j))) :
    Commute y (P.lift A) := by
  rw [lift_eq]
  refine Commute.sum_right _ _ _ (fun i _ => Commute.sum_right _ _ _ ?_)
  exact fun j _ => (h i j).mul_right (he i j)

lemma commute_B (A : Λ × Ξ → BitMat I k) (f) : Commute (P.lift A) (P.B f) :=
  (P.lift_commutes _ (fun _ _ => (P.commute ..).symm) A
    (fun _ _ => (Commute.all ..).map P.B)).symm

lemma lift_diag (d : Λ × Ξ → Bits I → k) :
    P.lift (fun w => Matrix.diagonal (d w)) = ∑ i, P.B (fun w => d w i) * P.μ.e i i := by
  rw [lift_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have e : (fun w => Matrix.diagonal (d w) i j) = 0 := by
      funext w
      simp [h.symm]
    rw [e, map_zero, zero_mul]
  · simp

lemma lift_scalar (f : Λ × Ξ → k) :
    P.lift (fun w => algebraMap k _ (f w)) = P.B f := by
  simp_rw [Matrix.algebraMap_eq_diagonal]
  rw [lift_diag]
  change ∑ i, P.B f * P.μ.e i i = _
  rw [← Finset.mul_sum, P.μ.sum, mul_one]

variable (π : Λ → Equiv.Perm I)

/-- Sign of one bit-string pair. -/
def signVal (x : Bits I) (l : Λ) : k :=
  ∏ i, cond (x.1 i && x.2 (π l i)) (-1) 1

omit [DecidableEq I] in
lemma signVal_sq (x : Bits I) (l : Λ) :
    signVal π x l * signVal π x l = (1 : k) := by
  rw [signVal, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x.1 i && x.2 (π l i) <;> simp

def sign (x : Bits I) : V.End := P.B (fun w => signVal π x w.1)

lemma sign_unit (x : Bits I) : IsUnit (P.sign π x) := by
  have e : P.sign π x * P.sign π x = 1 := by
    unfold sign
    rw [← map_mul, ← map_one P.B]
    exact congrArg P.B (funext fun _ => signVal_sq ..)
  exact isUnit_iff_exists.mpr ⟨_, e, e⟩

variable [C.Length] [C.Complete]
open scoped BigOperators

def disp (x : V.Flag) : ℝ :=
  𝔼 i, dist x (actF (P.sign π i) x) ^ 2

lemma disp_nonneg (x : V.Flag) : 0 ≤ P.disp π x :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

structure Seed (x : V.Flag) : Prop where
  bits (i j) : StableF (P.μ.e i j) x
  zone (f : Ξ → k) : StableF (P.B (fun w => f w.2)) x

lemma fixed_free {x : V.Flag} (hx : P.Seed x) (A : Ξ → BitMat I k) :
    StableF (P.lift (fun w => A w.2)) x := by
  intro t
  exact P.lift_mem (stabilizer _) (fun i j => hx.bits i j t) _
    (fun i j => hx.zone (fun r => A r i j) t)

theorem dist_le {x : V.Flag} (hx : P.Seed x)
    {A : Λ × Ξ → BitMat I k} {n : ℕ} (h : Cost π n A) :
    dist x (actF (P.lift A) x) ≤ n * Real.sqrt (P.disp π x) := by
  have hu := h.isUnit.map P.lift
  induction h with
  | free a _ =>
    rw [actF_eq_self hu (P.fixed_free hx a)]
    simp
  | sign =>
    rw [Nat.cast_one, one_mul]
    apply Real.le_sqrt_of_sq_le
    refine dist_diagonal P.μ x hx.bits hu (P.sign_unit π) ?_
    intro i j
    simp_rw [zip_parity]
    rw [sign, (P.commute i j _).eq, lift_diag, Finset.sum_mul]
    simp [mul_assoc, P.μ.mul, mul_ite, signVal]
  | @mul m n A B h k ih ik =>
    have ha := h.isUnit.map P.lift
    have hb := k.isUnit.map P.lift
    rw [map_mul, actF_mul ha hb, Nat.cast_add, add_mul]
    exact (dist_triangle _ (actF (P.lift A) x) _).trans
      (add_le_add (ih ha) ((dist_actF_le ha ..).trans (ik hb)))

lemma disp_out (f : Fork V) (h : ∀ b, f.Keeps (P.B b)) (x : V.Flag) :
    P.disp π (f.outF false x) + P.disp π (f.outF true x) ≤ 2 * P.disp π x := by
  unfold disp
  rw [← Finset.expect_add_distrib, Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ => ?_
  have a : f.Keeps (P.sign π i) := h _
  rw [f.act_outF a (P.sign_unit π i), f.act_outF a (P.sign_unit π i)]
  exact f.dist_outF ..

lemma disp_grade (m : Mask V) (h : ∀ b, Commute m.p (P.B b)) (x : V.Flag) :
    P.disp π (m.gradeF x) ≤ P.disp π x := by
  refine Finset.expect_le_expect fun i _ => ?_
  rw [m.act_gradeF (P.sign_unit π i) (h _).symm]
  exact m.dist_gradeF ..

end Probe
end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
