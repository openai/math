module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Low
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
Algebra for evaluating the mod p invariant on the permutation lattices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb
open Function

variable {G : Type} [Group G] {p : ℕ} {X Y : GAb G}

lemma RedFinite.model (h : RedFinite p X) : RedModel p X (X.tors p) (X.red p) :=
  ⟨⟨X.torsSub p,Subtype.val_injective,fun x ↦
      ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.prop⟩⟩,
    ⟨_,X.π_surj p,(X.mulMap p).exact_proj⟩,h.torsFinite,h.redFinite⟩

lemma RedFinite.prod (hx : RedFinite p X) (hy : RedFinite p Y) :
    RedFinite p (X.prod Y) := (hx.model.prod hy.model).finite

lemma IsAdditive.reduced_prod {D : GAb G → ℝ} (h : IsAdditive p D)
    (hx : RedFinite p X) (hy : RedFinite p Y) :
    reduced p D (X.prod Y) = reduced p D X + reduced p D Y := by
  rw [(hx.model.prod hy.model).reduced_eq h, h.prod hx.goodRed hy.goodRed,
    h.prod hx.goodTors hy.goodTors,reduced,reduced]
  ring


lemma redModel_int [NeZero p] :
    RedModel p (trivial G ℤ) (trivial G Unit) (trivial G (ZMod p)) := by
  let f := Int.castRingHom (ZMod p)
  refine redModel_torsFree ?_ ⟨f.toAddMonoidHom,fun _ _ ↦ rfl⟩ (ZMod.ringHom_surjective f) ?_
  · intro (x : ℤ); simp [NeZero.ne p]
  · intro (x : ℤ)
    change (x : ZMod p) = 0 ↔ ∃ y : ℤ, p • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun y ↦ by rw [nsmul_eq_mul,eq_comm]

lemma cyclicOf_zmod [NeZero p] : CyclicOf p (ZMod p) :=
  ⟨NeZero.ne _,inferInstance,by rw [Nat.card_eq_fintype_card,ZMod.card]⟩

section

variable [Fact p.Prime] [Finite G] (hc : p.Coprime (Nat.card G))
include hc

lemma fixed_dual (hx : Good p X) :
    Nat.card (internal X (trivial G (ZMod p))).fixed = Nat.card X.fixed := by
  have := hx.finite
  let := Fintype.ofFinite G
  let f : (internal X (trivial G (ZMod p))).fixed → (X.fixed →+ ZMod p) :=
    fun a ↦ a.val.comp X.fixed.subtype
  let P := (average p X).codRestrict X.fixed (average_mem p)
  let s (b : X.fixed →+ ZMod p) : (internal X (trivial G (ZMod p))).fixed :=
    ⟨b.comp P,(mem_fixed_internal _).mpr (fun g x ↦
      congrArg b (Subtype.ext (average_act p g x)))⟩

  have sf (a) : s (f a) = a := by
    let φ : X →ₐ₊ trivial G (ZMod p) := ⟨a.val,(mem_fixed_internal _).mp a.prop⟩
    exact Subtype.ext (AddMonoidHom.ext fun x ↦ (φ.average p x).trans
      (average_fixed hc cyclicOf_zmod.killed (fun _ ↦ rfl)))
  have fs (b) : f (s b) = b :=
    AddMonoidHom.ext fun x ↦ congrArg b (Subtype.ext (average_fixed hc hx.killed x.prop))
  exact (Nat.card_congr ⟨f,s,sf,fs⟩).trans
    (cyclicOf_zmod.card_hom (fun x ↦ Subtype.ext (hx.killed x)))

lemma reduced_int (hx : Good p X) :
    reduced p (homLog X) (trivial G ℤ) = lc X.fixed := by
  have h := homLog_additive hc hx
  rw [redModel_int.reduced_eq h,h.zero (trivial G Unit),sub_zero]
  rw [homLog,lc,lc,fixed_dual hc hx]

end

section Orbits

variable {I : Type} [MulAction G I]
    {J : Type} (r : J → I)

abbrev atStab (X : GAb G) (i : I) := X.restrict (MulAction.stabilizer G i).subtype

abbrev dualStab (X : GAb G) (i : I) (A : Type) [AddCommGroup A] :=
  (internal (atStab X i) (trivial _ A)).fixed

lemma fixed_perm_eq (A : Type) [AddCommGroup A]
    (sur : ∀ i, ∃ (j : J) (g : G), g • r j = i) (ind : ∀ j k (g : G), g • r j = r k → j = k) :
    Nat.card (internal X (perm G I A)).fixed =
      Nat.card (∀ j, dualStab X (r j) A) := by

  have ha (a : (internal X (perm G I A)).fixed) (g : G) (x) (i) :
      a.val (X.act g x) (g • i) = a.val x i := by
    rw [(mem_fixed_internal _).mp a.prop]
    change a.val x (g⁻¹ • g • i) = _
    rw [inv_smul_smul]
  let φ (a : (internal X (perm G I A)).fixed) (j) : dualStab X (r j) A :=
    ⟨(Pi.evalAddMonoidHom _ (r j)).comp a.val,
     (mem_fixed_internal _).mpr (fun g x ↦ by
       have h := ha a g x (r j)
       rw [show g.val • r j = _ from g.prop] at h
       exact h)⟩
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_,?_⟩)
  · intro a b h
    refine Subtype.ext (AddMonoidHom.ext fun x ↦ funext fun i ↦ ?_)
    obtain ⟨j,g,rfl⟩ := sur i
    rw [show x = X.act g (X.act g⁻¹ x) by rw [← mul_act,mul_inv_cancel,one_act],ha,ha]
    exact DFunLike.congr_fun (congrArg Subtype.val (congrFun h j)) _
  intro b
  choose s t ht using (fun i ↦ sur i)
  let a : X →+ perm G I A :=
    AddMonoidHom.pi fun i ↦ (b (s i)).val.comp (X.act (t i)⁻¹)
  have e (g : G) (x) (j) : a (X.act g x) (g • r j) = (b j).val x := by

    let i := g • r j
    have h : ((t i)⁻¹ * g) • r j = r (s i) := by rw [mul_smul,inv_smul_eq_iff]; exact (ht i).symm
    have hj := ind _ _ _ h
    rw [← hj] at h
    change (b (s i)).val (X.act _ (X.act _ _)) = _
    rw [← mul_act,← hj]
    exact (mem_fixed_internal _).mp (b j).prop ⟨_,h⟩ x
  have hh : a ∈ (internal X (perm G I A)).fixed := by
    intro g
    refine AddMonoidHom.ext fun x ↦ funext fun i ↦ ?_
    change a (X.act g⁻¹ x) (g⁻¹ • i) = a x i
    obtain ⟨j,k,rfl⟩ := sur i
    rw [show x = X.act k (X.act k⁻¹ x) by rw [← mul_act,mul_inv_cancel,one_act],
        ← mul_smul, ← mul_act,e,e]
  refine ⟨⟨a,hh⟩,funext fun j ↦ Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)⟩
  have h := e 1 x j
  rw [one_act,one_smul] at h
  exact h

lemma reduced_perm [Fact p.Prime] [Finite G] [Finite I] [Finite J]
    (sur : ∀ i, ∃ (j : J) (g : G), g • r j = i) (ind : ∀ j k (g : G), g • r j = r k → j = k)
    (hc : p.Coprime (Nat.card G)) (hx : Good p X) :
    reduced p (homLog X) (perm G I ℤ) = lc (∀ j, (atStab X (r j)).fixed) := by
  have h := homLog_additive hc hx
  rw [redModel_perm.reduced_eq h,h.zero (trivial G Unit), sub_zero,homLog,lc,lc,
    fixed_perm_eq r _ sur ind]
  let := Fintype.ofFinite J
  rw [Nat.card_pi,Nat.card_pi]
  congr 2
  exact Finset.prod_congr rfl fun j _ ↦
    fixed_dual (hc.of_dvd_right (Subgroup.card_subgroup_dvd_card _)) ⟨hx.finite,hx.killed⟩

end Orbits

lemma fixed_regular_eq (A : Type) [AddCommGroup A] :
    Nat.card (internal X (perm G G A)).fixed = Nat.card (X →+ A) := by
  let r (_ : Unit) := (1 : G)
  rw [fixed_perm_eq r _ (fun i ↦ ⟨(),i,mul_one i⟩) (fun _ _ _ _ ↦ rfl)]
  unfold r
  rw [Nat.card_congr (Equiv.funUnique Unit _)]
  refine Nat.card_congr (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun a ↦
    ⟨⟨a, (mem_fixed_internal _).mpr (fun g x ↦ ?_)⟩,rfl⟩⟩)
  have h : g.val = 1 := (mul_one _).symm.trans g.prop
  change a (X.act g x) = a x
  rw [h,X.one_act]

variable [Finite G] [Fact p.Prime] (q : ℕ) [Fact q.Prime]

private lemma model_regular (d : ℕ) {A : Type} [AddCommGroup A] [Finite A]
    (f : ℤ_[q] →+ A) (hf : Surjective f)
    (he : ∀ x, f x = 0 ↔ (p : ℤ_[q]) ∣ x) :
    RedModel p (perm G G (Fin d → ℤ_[q])) (trivial G Unit) (perm G G (Fin d → A)) := by
  let g : (Fin d → ℤ_[q]) →+ (Fin d → A) :=
    AddMonoidHom.pi fun i ↦ f.comp (Pi.evalAddMonoidHom _ i)
  refine redModel_perm_of ?_ g ?_ ?_
  · intro x hx
    funext i
    have : p • x i = 0 := congrFun hx i
    simpa [nsmul_eq_mul,NeZero.ne p] using this
  · intro x
    choose y hy using fun i ↦ hf (x i)
    exact ⟨y,funext hy⟩
  · intro x
    constructor
    · intro hx
      choose y hy using fun i ↦ (he (x i)).mp (congrFun hx i)
      exact ⟨y,funext fun i ↦ show p • y i = _ by rw [nsmul_eq_mul,← hy]⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i ↦ (he (p • y i)).mpr ⟨y i,nsmul_eq_mul ..⟩

lemma reduced_regular (d : ℕ) (hc : p.Coprime (Nat.card G)) (hx : Good p X) :
    RedFinite p (perm G G (Fin d → ℤ_[q])) ∧
    reduced p (homLog X) (perm G G (Fin d → ℤ_[q])) =
      if p = q then d * lc X else 0 := by
  have := hx.finite
  have h := homLog_additive hc hx
  split_ifs with eq
  · subst q
    have m := model_regular (G := G) (p := p) p d PadicInt.toZMod.toAddMonoidHom
      (ZMod.ringHom_surjective PadicInt.toZMod)
      (fun x ↦ by
        change x ∈ RingHom.ker PadicInt.toZMod ↔ _
        rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton])
    refine ⟨m.finite,?_⟩
    let e : (X →+ (Fin d → ZMod p)) ≃ (Fin d → (X →+ ZMod p)) :=
      ⟨fun f i ↦ (Pi.evalAddMonoidHom _ i).comp f, AddMonoidHom.pi, fun _ ↦ rfl,fun _ ↦ rfl⟩
    rw [m.reduced_eq h,h.zero (trivial G Unit),sub_zero,homLog,lc,fixed_regular_eq,
      Nat.card_congr e,Nat.card_fun,Nat.card_fin,cyclicOf_zmod.card_hom hx.killed,
      Nat.cast_pow,Real.log_pow,lc]
  · have unit : IsUnit (p : ℤ_[q]) := PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr (Ne.symm eq)))
    have m := model_regular (G := G) (p := p) q d (A := Unit) 0
      (fun _ ↦ ⟨0,rfl⟩) (fun _ ↦ iff_of_true rfl unit.dvd)
    exact ⟨m.finite, by rw [m.reduced_eq h,h.zero (trivial G Unit),h.zero,sub_self]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb
