module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Vol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Cris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Yawl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.Wind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.LocalIndex


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
open Common Strict Ordinary _root_.CategoryTheory CategoryTheory Function

open scoped BSD.ModuleTop

variable {S : Finset Nat.Primes} {p : Nat.Primes}

namespace Shoot

open Rondo

lemma available (h : two ∈ S) (p : Nat.Primes) : Y.obj.Small (insert p S) p :=
  Coeff.Small.of_good (Finset.mem_insert_self ..) (entry (Finset.mem_insert_of_mem h))

lemma fixed (p) : Y.obj.fixedHyp p := noCrisFixed p

lemma flow : Y.obj.Flow where
  fixed := fixed
  h0 p q := (C ℚ).at_h0 Y.obj (hear p) q
  skeletal p := by
    have h := available (Finset.mem_singleton_self two) p
    exact (Coeff.skeletal_iff_three (Finset.mem_insert_self ..) h).mpr
      (central_three (Finset.mem_insert_self ..) h).1

/-! ### Local indices -/

open ZWeight

lemma raft_diag :
    weight p (Y.obj.raftInc p p) (Y.obj.bub p ∘ tanBasis p) =
      padicValRat p (euler p) := by
  have h := available (Finset.mem_singleton_self two) p
  rw [tanBasis_axis p, (C ℚ).at_weight_tablets Y.obj (hear p) h]
  exact (circle_index p).diag

lemma raft_off {q : Nat.Primes} (hne : q ≠ p) :
    (alog p (Y.obj.raft p q) : ℤ) = padicValRat p (euler q) := by
  have h := available (Finset.mem_singleton_self two) p
  rw [(C ℚ).at_alog_raft Y.obj (hear p) h q]
  exact (circle_index q).off p (Ne.symm hne)

lemma fee {q} (hq : q ∈ S) :
    Y.obj.buoyFee p S (tanBasis p) q = - padicValRat p (euler q) := by
  rw [Coeff.buoyFee]
  split_ifs with h
  · subst q; rw [raft_diag, Coeff.credit, _root_.ite_eq_left hq, zero_sub]
  · rw [raft_off h]

lemma fee_self (hp : p ∉ S) :
    Y.obj.buoyFee p S (tanBasis p) p = 0 := by
  rw [Coeff.buoyFee, _root_.ite_eq_left rfl, raft_diag, Coeff.credit, _root_.ite_eq_right hp,
    show Y.obj.crys p = _ from det_one_sub_phi p, Padic.valuation_ratCast, sub_self]

lemma packed (S p) :
    index S p = -padicValRat p 8 - ∑ q ∈ insert p S, Y.obj.buoyFee p S (tanBasis p) q := by
  rw [index, show ∑ q ∈ insert p S, Y.obj.buoyFee p S (tanBasis p) q =
      ∑ q ∈ S, Y.obj.buoyFee p S (tanBasis p) q from by
        by_cases hp : p ∈ S
        · rw [Finset.insert_eq_of_mem hp]
        · rw [Finset.sum_insert hp, fee_self hp, zero_add],
    Finset.sum_congr rfl (fun _ h => fee h), Finset.sum_neg_distrib, sub_neg_eq_add]

variable (hp : p ∈ S) (hx : Y.obj.Small S p)
abbrev globe := Y.obj.repS hx
abbrev plant := Y.obj.bay hx
local notation "R" => ℤ_[p]

/-! ### Infinity -/

lemma arch_fixed (x : atArch (globe hx)) (g) :
    (atArch (globe hx)).ρ g x = x := by
  refine (Coeff.invariance_iff (X := Y.obj) x).mpr ?_ g
  rw [Y_conj, Matrix.castInt_one, Matrix.one_mulVec]

lemma arch_z1 : Subsingleton (atArch (globe hx)).Z1 := by
  suffices h : ∀ z : (atArch (globe hx)).Z1, z = 0 from
    ⟨fun _ _ => (h _).trans (h _).symm⟩
  intro z
  refine CRep.Z1.ext fun g => ?_
  have h : g * g = 1 := by
    rcases ratInf.local_eq_or g with rfl|rfl
    · rw [one_mul]
    · rw [← pow_two, ratInf.localConj_sq]
  have e := z.mul g g
  rw [h, z.one, arch_fixed] at e
  exact (smul_eq_zero.mp (show (2:ℕ) • z g = 0 from (two_nsmul _).trans e.symm)).resolve_left (by decide)

lemma arch_zero : Subsingleton (atArch (globe hx)).H1 :=
  have := arch_z1 hx
  CRep.H1.mk_surjective.subsingleton

lemma B_zero : Subsingleton ((diagram (globe hx)).Bh 1) :=
  have := arch_zero hx
  (arch (globe hx)).injective.subsingleton

open scoped _root_.Matrix

lemma sec_fixed (g) :
    (mark.E.obj.rep p).ρ g (sec.hom.rep p (fun _ => 1)) =
      sec.hom.rep p (fun _ => 1) := by
  have h : (Primary.unit.obj.rep p).ρ g (fun _ => 1) = fun _ => 1 := by
    change (Coeff.triv _).act p g *ᵥ _ = _
    rw [Coeff.triv_act, Matrix.one_mulVec]
  exact ((sec.hom.rep p).comm g _).symm.trans (congrArg _ h)

lemma mark_split :
    (Y.obj.rep p).coboundary (fun _ => 1) = mark.bow p := by
  refine CRep.Z1.ext fun g => ?_
  apply mark.inj_rep p
  have e : mark.star p =
      mark.ι.hom.rep p (fun _ => 1) + sec.hom.rep p (fun _ => 1) := lift_cast R
  rw [mark.bow_spec, e, map_add, sec_fixed, add_sub_add_right_eq_sub,
    CRep.coboundary_apply, map_sub, (mark.ι.hom.rep p).comm]

lemma split (f : Y.obj.Flow) (hp : p ∈ S) :
    (Y.obj.sloop hx).Split (fun i => (ms i).xi f hp hx) := by
  let b := LinearEquiv.ofTop (atArch (globe hx)).invariants
    (top_le_iff.mp (fun x _ => arch_fixed hx x))
  apply Marking.split _ _ _ _ ((Pi.basisFun R Unit).map b.symm)
  rintro ⟨⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact mark_split

/-! ### Descent -/

include hp

local notation "s" => CRep.Plan.deck (plant hx)
local notation "r" => Ref.canon ℚ

lemma regular : (s).Regular :=
  Ordinary.regular _ hp (fun q => (globe hx).subsingleton_loc_invariants
    ((C ℚ).atBark Y.obj (hear p) hx) r (ratPlace q))

lemma one : Finite ((s).Nh 1) ∧ alog p ((s).Nh 1) = padicValNat p 4 := by
  have := subsingleton_sha
  have : Finite (C ℚ).allBounded :=
    Nat.finite_of_card_ne_zero (by rw [gamma_card]; decide)
  let e : (s).Nh 1 ≃ₗ[R] (C ℚ).selmerAbs p r :=
    CRep.Plan.catchY _ hp ((C ℚ).at_kelp_eq Y.obj (hear p) hx)
  let f := (Equiv.ofBijective _ ((C ℚ).selmerPoints_bijective p r divApproximation)).trans
    e.symm.toEquiv
  refine ⟨Finite.of_equiv _ f, ?_⟩
  rw [← alog_congr p f, PadicCompletion.alog_of_finite, alog, gamma_card]

lemma two_zero : Subsingleton ((s).Nh 2) := by
  obtain ⟨b, -⟩ := split hx flow hp
  have h := (regular hp hx).both
  have := h.fg
  have := (central_three hp hx).1
  have e := h.rank
  rw [(FGP.finite_iff p _).mp (one hp hx).1,
    ← (plant hx).nThree.finrank_eq, (FGP.finite_iff p _).mp this,
    Coeff.span_rank (fixed p) hp hx, Module.finrank_eq_card_basis (tanBasis p),
    ← (Clip.isoZero (s).L).finrank_eq, Module.finrank_eq_card_basis b, sub_self] at e
  have : Finite ((s).Nh 2) := (FGP.finite_iff p _).mpr (by simpa using e)
  have := subsingleton_sha
  let foot : (C ℚ).Footrope p ((s).Nh 2) :=
    CRep.Plan.rope _ hp ((C ℚ).at_kelp_eq Y.obj (hear p) hx) (Coeff.firm hx) divApproximation
  have : Nonempty ((C ℚ).ShaPrimary p) := ⟨0⟩
  rw [← FGP.alog_zero_iff p, ← FGP.alog_torsion, foot.alog_torsion, alog_unique]

omit hp in
lemma real_zero : Subsingleton ((s).real.F.homology 1) :=
  have := B_zero hx
  (Clip.isoOne (s).L).injective.subsingleton

lemma strict_two_zero : Subsingleton ((s).Kh 2) :=
  zero_of_exact ((s).ses.exact₁' 1 2 rfl).exₗ (real_zero hx) (two_zero hp hx)

/-! ### Cost of split marking -/

lemma bk_cost : Cost (s).bk (padicValNat p 4) := by
  obtain ⟨hf, he⟩ := one hp hx
  exact Cost.of_exact (regular hp hx).inj_bk ((s).ses.exact₁' 0 1 rfl).exₗ
    (surj_of_exact ((s).ses.exact₂ 1).exₗ (real_zero hx)) hf (congrArg _ he)

omit hp in
private lemma split_price {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {f : A →ₗ[R] B} {d : ℤ} (h : Cost f d)
    {I : Type} [Finite I] (b : Module.Basis I R A) (z : I → B) (hz : ∀ i, z i = f (b i)) :
    Cost (nailgun p z) d := by
  let e := (Pi.basisFun R I).equiv b (Equiv.refl I)
  have hmap : nailgun p z = f.comp e.toLinearMap := by
    apply (Pi.basisFun R I).ext
    intro i
    dsimp only [e]
    rw [pound, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    exact hz i
  rw [hmap]
  exact h.transport e (.refl ..) (fun _ => rfl)

abbrev xi (i : Unit) := (ms i).xi flow hp hx

lemma strict_exponent : (s).Stamp (xi hp hx) (-padicValRat p 8) := by
  have := strict_two_zero hp hx
  refine ⟨inferInstance, flow.three hp hx, ?_⟩
  rw [alog_unique, ← alog_congr p (plant hx).kThree.toEquiv, (central_three hp hx).2,
    show (8:ℚ) = ((4:ℕ):ℚ) * ((2:ℕ):ℚ) by norm_num,
    padicValRat.mul (by decide) (by decide), padicValRat.of_nat, padicValRat.of_nat,
    Nat.cast_zero, zero_sub, sub_neg_eq_add, add_comm, add_neg_cancel_right]
  obtain ⟨b, hb⟩ := split hx flow hp
  exact split_price (bk_cost hp hx) b _ hb

omit hp in
lemma based (p : Nat.Primes) :
    Y.obj.Frost p ∧ ZWeight.Based p (Y.obj.boatInc p) (fun i => (ms i).z p) := by
  have h := available (Finset.mem_singleton_self two) p
  have b := (flow.stamp_iff (Finset.mem_insert_self ..) h _
    (fun i => (ms i).z p) (fun i => (ms i).xi_unfurl ..) _).mp (strict_exponent (Finset.mem_insert_self ..) h)
  exact ⟨b.1, b.2.1⟩

end Shoot

open Shoot

abbrev IsSelIndex (S : Finset Nat.Primes) (p : Nat.Primes) : ℤ → Prop :=
  IsSelmerIndex S p ms (tanBasis p)

lemma isSelIndex (h : two ∈ S) (p : Nat.Primes) :
    IsSelIndex S p (index S p) :=
  ⟨flow, available h p, _, strict_exponent _ _, packed S p⟩

theorem punctured_volume_C {S : Finset Nat.Primes} (h : two ∈ S) :
    (∀ p, IsSelIndex S p (index S p)) ∧
    per.det ≠ 0 ∧
    Function.HasFiniteSupport (index S) ∧
    V S = Real.pi / 4 * ∏ p ∈ S, (euler p : ℝ) ∧
    (V S : ℂ) = L S 0 :=
  ⟨isSelIndex h, det_per_pos.ne', finiteSupport_index S, V_eq S, V_eq_L S⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
