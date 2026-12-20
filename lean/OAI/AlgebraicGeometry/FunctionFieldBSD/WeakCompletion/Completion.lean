module

import Mathlib.RingTheory.Flat.EquationalCriterion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# The full completion

Recognize it via residues. Noetherian/flat criteria used for weak completion.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {p : ℕ}

/-- Same adic residues. -/
def SameMod (p : ℕ) (f : A →+* B) := ∀ n, Bijective (ModPower.map p n f)

namespace SameMod

variable {f : A →+* B} {g : B →+* C}

lemma comp (hg : SameMod p g) (hf : SameMod p f) : SameMod p (g.comp f) :=
  fun n => by rw [ModPower.map_comp]; exact (hg n).comp (hf n)

lemma of_comp (hf : SameMod p f) (h : SameMod p (g.comp f)) : SameMod p g := by
  intro n; specialize h n; rw [ModPower.map_comp] at h
  exact (Bijective.of_comp_iff _ (hf n)).mp h

lemma inWeak (p : ℕ) (S : Subring A) : SameMod p (MonskyWashnitzer.inWeak p S) :=
  Weak.bijective_modPower p S

open AdicCompletion

private lemma down_eval (x : AdicCompletion (powerIdeal p A) A) {m n : ℕ} (h : m ≤ n) :
    ModPower.down p h (evalₐ _ n x) = evalₐ _ m x := by
  have t : transitionMap _ _ h (AdicCompletion.eval _ _ n x) = AdicCompletion.eval _ _ m x := x.2 h
  rw [← factor_eval_eq_evalₐ _ _ (by simp), ← factor_eval_eq_evalₐ _ _ (by simp), ← t]
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval _ _ n x)
  rw [← ha]; rfl

private lemma of_complete [IsAdicComplete (powerIdeal p B) B] (hf : SameMod p f) :
    ∃ i : B →+* AdicCompletion (powerIdeal p A) A, Bijective i ∧
      i.comp f = algebraMap _ _ := by
  let e (n) := RingEquiv.ofBijective _ (hf n)
  let q (n) := (e n).symm.toRingHom.comp (ModPower.mk p n)
  have eqn (n b) : ModPower.map p n f (q n b) = ModPower.mk p n b :=
    (e n).apply_symm_apply _
  let i := liftRingHom (powerIdeal p A) q (by
    intro m n h; apply RingHom.ext; intro b
    change ModPower.down p h (q n b) = q m b
    apply (hf m).1
    rw [← ModPower.down_map,eqn,eqn,ModPower.down_mk])
  have spec (n b) : ModPower.map p n f (evalₐ _ n (i b)) = ModPower.mk p n b := by
    rw [evalₐ_liftRingHom,eqn]
  refine ⟨i,⟨?_,?_⟩,RingHom.ext fun a => ext_evalₐ fun n => (hf n).1 ?_⟩
  · intro x y h
    exact ModPower.ext p fun n => by rw [← spec, ← spec, h]
  · intro x
    obtain ⟨b,hb⟩ := ModPower.exists_limit (p := p)
      (f := fun n => ModPower.map p n f (evalₐ _ n x))
      (fun {_ _} h => by rw [ModPower.down_map,down_eval])
    exact ⟨b,ext_evalₐ fun n => (hf n).1 ((spec n b).trans (hb n))⟩
  · rw [RingHom.comp_apply,spec,AlgHom.commutes]; rfl

lemma flat [IsNoetherianRing A] [IsAdicComplete (powerIdeal p B) B]
    (hf : SameMod p f) : f.Flat := by
  obtain ⟨i,hi,e⟩ := of_complete hf
  rw [← RingHom.Flat.comp_iff_of_bijective_left hi,e,RingHom.flat_algebraMap_iff]
  infer_instance

end SameMod

abbrev FullRing (p : ℕ) (A : Type) [CommRing A] := Weak p (⊤ : Subring A)

open Weak Digits PowerSeries in
lemma FullRing.noetherian (p : ℕ) (A : Type) [CommRing A] [IsNoetherianRing A] :
    IsNoetherianRing (FullRing p A) := by
  let f : PowerSeries A → FullRing p A :=
    fun x => series p (Growth.top (fun n => coeff n x))
  have plus (x y) : f (x + y) = f x + f y := by
    apply Weak.ext; intro n
    simp only [f,map_add,reduce_series]
    exact read_add ..
  have mul (x y) : f (x * y) = f x * f y := by
    apply Weak.ext; intro n
    simp only [f,map_mul,reduce_series,coeff_mul]
    exact read_conv p (fun n => coeff n x) (fun n => coeff n y) n
  have sur : Surjective f := by
    intro x; obtain ⟨a,h,rfl⟩ := exists_series x
    exact ⟨mk a,Weak.ext fun n => by simp [f]⟩
  have one : f 1 = 1 := by
    obtain ⟨x,hx⟩ := sur 1
    simpa [hx] using (mul 1 x).symm
  let F : PowerSeries A →+* FullRing p A :=
    { AddMonoidHom.mk' f plus with map_one' := one, map_mul' := mul }
  exact isNoetherianRing_of_surjective _ _ F sur

lemma SameMod.faithfullyFlat {f : A →+* B} (h : SameMod p f)
    (fj : (p : A) ∈ (⊥ : Ideal A).jacobson) (flat : f.Flat) :
    f.FaithfullyFlat := by
  let := f.toAlgebra
  have : Module.Flat A B := flat
  change Module.FaithfullyFlat A B
  constructor
  intro m hm
  rw [Ideal.smul_top_eq_map]
  intro top
  have pin : (p : A) ∈ m := (show (⊥ : Ideal A).jacobson ≤ m from
    sInf_le ⟨bot_le,hm⟩) fj
  have p0 : (p : A ⧸ m)^1 = 0 := by
    rw [pow_one, ← map_natCast (Ideal.Quotient.mk m)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr pin
  let e := RingEquiv.ofBijective _ (h 1)
  let g := (ModPower.factor p (Ideal.Quotient.mk m) p0).comp
    (e.symm.toRingHom.comp (ModPower.mk p 1))
  have hg (a : A) : g (f a) = Ideal.Quotient.mk m a := by
    change ModPower.factor p (Ideal.Quotient.mk m) p0 (e.symm (e (ModPower.mk p 1 a))) = _
    rw [RingEquiv.symm_apply_apply,ModPower.factor_mk]
  have le : m.map f ≤ RingHom.ker g :=
    Ideal.map_le_iff_le_comap.mpr fun a ha =>
      RingHom.mem_ker.mpr ((hg a).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
  have one : (1 : B) ∈ m.map f :=
    top.ge (show (1 : B) ∈ (⊤ : Submodule A B) from trivial)
  exact one_ne_zero ((map_one g).symm.trans (RingHom.mem_ker.mp (le one)))

lemma noetherian_of_faithfullyFlat (f : A →+* B) (h : f.FaithfullyFlat)
    [IsNoetherianRing B] : IsNoetherianRing A := by
  let := f.toAlgebra
  have : Module.FaithfullyFlat A B := h
  exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat
    (A := B) inferInstance

lemma flat_of_comp {f : A →+* B} {g : B →+* C}
    (hg : g.FaithfullyFlat) (h : (g.comp f).Flat) : f.Flat := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Module.Flat A C := h
  have : Module.FaithfullyFlat B C := hg
  change Module.Flat A B
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro M N _ _ _ _ u hu
  apply (Module.FaithfullyFlat.lTensor_injective_iff_injective B C (u.baseChange B)).mp
  change Injective ⇑((u.baseChange B).baseChange C)
  rw [LinearMap.baseChange_baseChange]
  simp only [LinearMap.coe_comp,LinearEquiv.coe_coe]
  refine Injective.comp (LinearEquiv.injective _) (.comp ?_ (LinearEquiv.injective _))
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := C) u hu

lemma flat_of_union (f : A →+* B)
    (stages : ∀ s : Set A, s.Finite → ∃ R : Subring A, s ⊆ R ∧
      (f.comp R.subtype).Flat) : f.Flat := by
  let := f.toAlgebra
  change Module.Flat A B
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro n a x h
  obtain ⟨R,hr,flat⟩ := stages _ (Set.finite_range a)
  have : Module.Flat R B := by
    apply RingHom.flat_algebraMap_iff.mp
    exact flat
  let b (i) : R := ⟨a i,hr (Set.mem_range_self _)⟩
  obtain ⟨k,c,y,hx,hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := b) (x := x) h
  refine ⟨k,fun i j => R.subtype (c i j),y,hx,fun j => ?_⟩
  have := congrArg R.subtype (hc j)
  simp only [map_sum,map_mul,map_zero] at this
  exact this

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
