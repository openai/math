module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Elliptic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.NumberTheory.PrimesCongruentOne


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings

open Common
attribute [local instance] acAlg
variable {q : Nat.Primes} {m : ℕ} [NeZero m]

structure Conclusion (A : AV ℚ) (D : Dial q m) : Prop where
  valid : D.Valid A
  criterion (n : ZMod m → ℚ) :
    ∑ j, n j • D.bearings A j = 0 ↔ ∀ a, ∑ j, n j * column j a = 0
  rank :
    2 * Module.finrank ℚ (Submodule.span ℚ (Set.range (D.bearings A))) = m.totient
  support : Submodule.span ℚ (Set.range (D.bearings A)) ≤ shore q
  trace {F : Type} [Field F] [NumberField F] [Algebra ℚ F] [IsGalois ℚ F]
    {i : F →ₐ[ℚ] AlgebraicClosure ℚ} (cut : D.Cut i) :
    D.Valid (A.traceKernel F) ∧ ∀ j, D.bearings (A.traceKernel F) j = -D.bearings A j

variable {D : Dial q m} {A : AV ℚ}

theorem phase_relations_of_plain (pos : 0 < A.dim) (hp : Plain A q) (h : RelativeFE A D) :
    Conclusion A D := by
  obtain ⟨v,r⟩ := phases hp h
  exact ⟨v,r.criterion pos,r.rank pos,r.span_le,fun c => D.trace _ c v⟩

theorem phase_relations (pos : 0 < A.dim) (hs : Semistable A q) (h : RelativeFE A D) :
    Conclusion A D :=
  phase_relations_of_plain pos hs.plain h

lemma ec_pos (E : EC ℚ) : 0 < E.dim := by rw [E.dim_eq_one]; decide

/-- Semistable-at-q elliptic case, with no FE assumption. -/
theorem phase_relations_ec (E : EC ℚ) (D : Dial q m) (hs : Semistable E.toAV q) :
    Conclusion E.toAV D :=
  phase_relations (ec_pos E) hs (elliptic E D)

lemma plain_ec (E : EC ℚ) (h : E.degree q = 2) : Plain E.toAV q :=
  plain_of_degree _ _ (by rw [E.dim_eq_one,mul_one]; exact h)

/-- Good elliptic case in coefficient language. -/
theorem phase_relations_good (E : EC ℚ) (D : Dial q m) (h : E.degree q = 2) :
    Conclusion E.toAV D :=
  phase_relations_of_plain (ec_pos E) (plain_ec E h) (elliptic E D)

theorem common_bearings (E E' : EC ℚ) (D : Dial q m)
    (hs : Semistable E.toAV q) (hs' : Semistable E'.toAV q) :
    D.bearings E.toAV = D.bearings E'.toAV := by
  apply (hs.phases (elliptic E D)).2.unique
  rw [E.dim_eq_one, ← E'.dim_eq_one]
  exact (hs'.phases (elliptic E' D)).2

namespace Conclusion

theorem direct {ι : Type*} (p : ι → Nat.Primes) (hp : Function.Injective p)
    (B : ι → AV ℚ) (d : ι → ℕ) [∀ i, NeZero (d i)] (dial : ∀ i, Dial (p i) (d i))
    (h : ∀ i, Conclusion (B i) (dial i)) :
    iSupIndep (fun i => Submodule.span ℚ (Set.range ((dial i).bearings (B i)))) :=
  (shores_independent.comp hp).mono (fun i => (h i).support)

lemma zero (c : Conclusion A D) : D.bearings A 0 = 0 :=
  D.zero A c.valid

/-- Transfer an additive relation. -/
lemma transfer (c : Conclusion A D) (i j k)
    (h : ∀ a, column i a + column j a = column k a) :
    D.bearings A i + D.bearings A j = D.bearings A k := by
  have e := c.criterion (fun x =>
    ((if x=i then 1 else 0) + (if x=j then 1 else 0)) - (if x=k then 1 else 0))
  simpa [sub_smul,add_smul,ite_smul,sub_mul,add_mul,ite_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,sub_eq_zero,h] using e

lemma odd (c : Conclusion A D) (i) : D.bearings A (-i) = -D.bearings A i := by
  rw [eq_neg_iff_add_eq_zero, ← c.zero]
  apply c.transfer
  intro a
  rw [column,column,column,mul_neg,center_neg]
  simp [center]

lemma half_list (c : Conclusion A D) {r : ℕ} (J : Fin r → ZMod m)
    (hr : 2*r = m.totient)
    (h : ∀ x : ZMod m, x=0 ∨ ∃ i, x=J i ∨ x= -J i) :
    LinearIndependent ℚ (D.bearings A ∘ J) := by
  let S := Submodule.span ℚ (Set.range (D.bearings A ∘ J))
  have t (i) : D.bearings A (J i) ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have s : S = Submodule.span ℚ (Set.range (D.bearings A)) := by
    apply le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change D.bearings A x ∈ S
    rcases h x with rfl|⟨i,rfl|rfl⟩
    · rw [c.zero]; exact S.zero_mem
    · exact t i
    · rw [c.odd]; exact S.neg_mem (t i)
  unfold S at s
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Set.finrank,s]
  exact Nat.eq_of_mul_eq_mul_left (by decide) (hr.trans c.rank.symm)

theorem five {D : Dial q 5} (c : Conclusion A D) :
    LinearIndependent ℚ ![D.bearings A 1, D.bearings A 2] := by
  convert c.half_list ![1,2] (by rw [Nat.totient_prime (by decide)]) (by decide)
  funext i; fin_cases i <;> rfl

end Conclusion

variable (E : EC ℚ)

/-- Good primes 1 mod five. See also `Common.AV.goodAt_iff_degree`. -/
abbrev Lantern := {q : Nat.Primes // E.degree q = 2 ∧ q.val ≡ 1 [MOD 5]}

theorem choose_lantern (l : Lantern E) : Nonempty (Dial l.val 5) :=
  dial_exists _ (by decide)
    ((Nat.modEq_iff_dvd' l.val.property.pos).mp l.property.2.symm)

theorem lanterns : Infinite (Lantern E) := by
  apply (Set.infinite_range_iff (f := fun l : Lantern E => l.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))).mp
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p,hp,h,h'⟩ := Nat.exists_prime_gt_modEq_one (n + E.conductor)
    (by decide : 5 ≠ 0)
  let q : Nat.Primes := ⟨p,hp⟩
  have good : E.degree q = 2 :=
    (E.degree_two _).mpr (Nat.not_dvd_of_pos_of_lt E.conductor_pos (by change _ < p; omega))
  exact ⟨p,⟨⟨q,good,h'⟩,rfl⟩,by omega⟩

theorem infinite_list (dial : ∀ l : Lantern E, Dial l.val 5) :
    LinearIndependent ℚ (fun a : Lantern E × Fin 2 =>
      ![(dial a.1).bearings E.toAV 1, (dial a.1).bearings E.toAV 2] a.2) := by
  have c (l) := phase_relations_good E (dial l) l.property.1
  refine list_independent (fun l : Lantern E => l.val) Subtype.val_injective
    (fun l => ![(dial l).bearings E.toAV 1, (dial l).bearings E.toAV 2])
    (fun l j => ?_) (fun l => (c l).five)
  apply (c l).support
  fin_cases j
  · exact Submodule.subset_span ⟨1,rfl⟩
  · exact Submodule.subset_span ⟨2,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings
