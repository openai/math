module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Curves
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.LimExact
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Kummer
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked

/-!
# Degree identifies H² of a curve

After the bound at prime level (`CurveBound`), one line of degree 1
generates by Kummer, hence generates adically by strictness.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open Deep

variable {X : Scheme.{0}} (d : X.Pic →+ ℤ)


variable {L : X.Pic} (dL : d L = 1)
include dL

lemma detect {n : ℕ} (h : Good n X) (a : ℕ) (M : X.Pic)
    (e : a • c1 h L = c1 h M) : (a : ZMod n) = d M := by
  obtain ⟨N,hN⟩ := (c1_zero_iff h (a • L - M)).mp (by rw [map_sub, map_nsmul, e, sub_self])
  have := congrArg (fun t => (d t : ZMod n)) hN
  simpa [dL, sub_eq_zero] using this.symm


lemma prime_step {n : ℕ} [NeZero n] (h : Good n X)
    (cyc : ∃ f : ZMod n → H n X 2, Function.Surjective f) :
    ∃ e : H n X 2 ≃+ ZMod n, ∀ M : X.Pic, e (c1 h M) = d M := by
  let _ : Module (ZMod n) (H n X 2) := AddCommGroup.zmodModule kill
  let g := (LinearMap.toSpanSingleton (ZMod n) _ (c1 h L)).toAddMonoidHom
  have eqn (a) (M : X.Pic) (e : g a = c1 h M) : a = d M := by
    rw [← ZMod.natCast_zmod_val a]
    exact detect d dL h _ M (by rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]; exact e)
  have gi : Injective g := (injective_iff_map_eq_zero _).mpr fun a ha => by
    simpa using eqn a 0 (by rw [ha,map_zero])
  have gs : Function.Surjective g := by
    obtain ⟨_,s⟩ := cyc
    obtain ⟨t,h⟩ := s.hasRightInverse
    intro x
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective (h.injective.comp gi) (t x)
    exact ⟨a,h.injective ha⟩
  let e := AddEquiv.ofBijective g ⟨gi,gs⟩
  exact ⟨e.symm,fun M => eqn _ _ (e.apply_symm_apply _)⟩


variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma detectZ (h : Good ℓ X) (a : ℤ_[ℓ]) (M : X.Pic)
    (e : a • c1Z h L = c1Z h M) : a = d M := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have e' := congrArg (fun x : HZ ℓ X 2 => x n) e
  rw [map_intCast, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n a)]
  let _ : Module (ZMod (ℓ^n)) (H (ℓ^n) X 2) := AddCommGroup.zmodModule kill
  refine detect d dL (h.pow n) _ M ?_
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ^n)), ZMod.natCast_zmod_val]
  exact e'


lemma adic_step (h : Good ℓ X)
    (cyc : ∃ f : ZMod ℓ → H ℓ X 2, Function.Surjective f) :
    ∃ e : HZ ℓ X 2 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ M : X.Pic, e (c1Z h M) = d M := by
  let g := LinearMap.toSpanSingleton ℤ_[ℓ] _ (c1Z h L)
  have gi : Injective g := (injective_iff_map_eq_zero _).mpr fun a ha => by
    simpa using detectZ d dL h a 0 ((ha).trans (map_zero _).symm)
  have gs : Function.Surjective g := by
    -- As in OAI.NumberTheory.Transcendence.Deep.ATower.Finite Strict.finite
    apply surjective_of_mkQ_comp_surjective (I := IsLocalRing.maximalIdeal ℤ_[ℓ])
    intro x
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨e,he⟩ := prime_step d dL (h.pow 1) (by rwa [pow_one])
    let a := (e (y 1)).val
    refine ⟨a,(Submodule.Quotient.eq _).mpr ?_⟩
    rw [← pow_one (IsLocalRing.maximalIdeal ℤ_[ℓ]), mem_adic]
    refine strict h 2 1 _ ?_
    change ( ((a : ℤ_[ℓ]) • c1Z h L) 1 - y 1) = 0
    rw [sub_eq_zero, Nat.cast_smul_eq_nsmul]
    apply e.injective
    change e (a • c1 (h.pow 1) L) = _
    simp [he,dL,a]
  let e := LinearEquiv.ofBijective g ⟨gi,gs⟩
  exact ⟨e.symm,fun M => detectZ d dL h _ _ (e.apply_symm_apply _)⟩


omit dL

open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

variable [EtProperBaseChange.{0}] [SmoothGeneric] [Spread.BasicFacts.{0}]
  [AffineVanishing] [Purity]

lemma cyc {k : Type} [Field k] [IsAlgClosed k] (s : X ⟶ Sp k)
    [Smooth s] [IsProper s] [ConnectedSpace X]
    (hd : Order.krullDim X = 1) (hℓ : (ℓ : k) ≠ 0) :
    (∃ L : X.Pic, L.degree s = 1) ∧ (∃ f : ZMod ℓ → H ℓ X 2, Function.Surjective f) := by
  obtain ⟨L,h⟩ := s.exists_degree_one hd
  obtain ⟨f,hf⟩ := curve_cyclic s hd hℓ
  obtain ⟨z⟩ := KummerRoot.nonempty_of_sepClosed hℓ
  exact ⟨⟨_,(Scheme.Pic.degree_pic s L).trans h⟩,_,(exp (z.sp.pull s) 2).surjective.comp hf⟩

public instance : Curves where
  prime := by
    intro _ _ _ _ s _ _ _ hd _ _ hℓ
    have := IsProjective.isProper s
    obtain ⟨⟨L,dL⟩,hc⟩ := cyc s hd hℓ
    exact ⟨⟨L,dL⟩,prime_step (Scheme.Pic.degreeHom s hd.le) dL _ hc⟩
  adic := by
    intro _ _ _ _ s _ _ _ hd _ _ hℓ
    have := IsProjective.isProper s
    obtain ⟨⟨L,dL⟩,hc⟩ := cyc s hd hℓ
    exact ⟨⟨L,dL⟩,adic_step (Scheme.Pic.degreeHom s hd.le) dL _ hc⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
