module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProCarry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.GoodPush
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProCoeff.ETransfer

/-! # The rational Leray–Hirsch principle -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open GAlg CategoryTheory Function

variable {S : Site} {X Y Z : Spc} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : Type 1} [Finite ι] {d : ι → ℕ}

namespace Tower

lemma clear_many (T : ι → Tower ℓ) (x : ∀ i, (T i).Q) :
    ∃ (a : ℚ_[ℓ]), a ≠ 0 ∧ ∃ y : ∀ i, (T i).lim, ∀ i, (T i).of (y i) = a • x i := by
  let := Fintype.ofFinite ι
  obtain ⟨z,rfl⟩ := (idx_Q T).2 x
  obtain ⟨n,y,e⟩ := clear z
  refine ⟨((ℓ ^ n : ℕ) : ℚ_[ℓ]), ?_, fun i => (idx T i).lim y, fun i => ?_⟩
  · exact_mod_cast pow_ne_zero n (Fact.out (p := ℓ.Prime)).ne_zero
  rw [← Hom.Q_of,← e,map_nsmul,Nat.cast_smul_eq_nsmul]

end Tower

private lemma scale_bij {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    {a : ℚ_[ℓ]} (ha : a ≠ 0) :
    Bijective (fun x : V => a • x) :=
  bijective_iff_has_inverse.mpr
    ⟨fun x => a⁻¹ • x, inv_smul_smul₀ ha, smul_inv_smul₀ ha⟩

namespace RAdic

variable {f : X ⟶ Y} {v : ∀ i, alg S ℓ X (d i)}

omit [Finite ι] in
lemma LocalFrame.smul (h : LocalFrame f d v) {a : ℚ_[ℓ]} (ha : a ≠ 0) :
    LocalFrame f d (fun i => a • v i) := by
  intro p k _
  refine (congrArg Bijective ?_).mp ((scale_bij ha).comp (h p k))
  funext c
  rw [comp_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with ⟨i,rfl⟩
  rw [atFiber_self,atFiber_self,map_smul,smul_comm a]

lemma basis_of_smul {a : ℚ_[ℓ]} (ha : a ≠ 0)
    (h : BasisOver (pull S ℓ f) d (fun i => a • v i)) :
    BasisOver (pull S ℓ f) d v := by
  intro k
  apply ((scale_bij ha).of_comp_iff' _).mp
  refine (congrArg Bijective ?_).mp (h k)
  funext x
  rw [comp_apply,expand_apply,expand_apply,Finset.smul_sum]
  simp only [map_smul]

private lemma slot_good (d : ι → ℕ) :
    ((U S ℓ Y).resolved.slot d).Good S := by
  refine ⟨(U S ℓ Y).descent_slot d,fun k => ?_⟩
  have t := Tower.scalar_sound ℓ
  exact (Adic.good_const
    (Tower.finite_batch _ (fun _ => t.finiteLevels))
    (Tower.fg_batch _ (fun _ => t.fg))).iso (Adic.seed_iso _ d k)

/-- If the edges of `v` give bases on rational stalks of derived direct
image, then `v` is a Leray–Hirsch basis over the cohomology of Y. -/
lemma leray (h : LocalFrame f d v)
    (t : Adic.GoodPush ℓ S f) {u : Y ⟶ Z} (t' : Adic.GoodPush ℓ S u)
    (p : S.Pt Z) (hp : p.Split) :
    BasisOver (pull S ℓ f) d v := by
  obtain ⟨a,ha,w,e⟩ := Tower.clear_many (fun i => co S ℓ X (d i)) v
  have hw := h.smul ha
  have ee : qvec (d:=d) w = fun i => a • v i := funext e
  rw [← ee] at hw
  apply basis_of_smul ha
  rw [← ee]
  obtain ⟨r⟩ := exists_reps (d:=d) w
  apply basisOfComparison f r
  exact ProCoeff.Hom.transfer t' p hp _ (slot_good d)
    ⟨(U S ℓ X).descent_dp f, t.good (Adic.good_unit ℓ S X)⟩
    (fun k q => comparison_stalk_bijective f r q hw k)

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
