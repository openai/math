module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.AdeScalar

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.AdicDenom


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

variable [P.Saturated]

attribute [local irreducible] Adic.Hat Frac.functor

open QForm

variable (p : Nat.Primes) (v : Place ℚ) {X Y : Lat P}

private def localize : (X ⟶ Y) →+ LocalHom v X.toQ Y.toQ :=
  (realizeLinear v).toAddMonoidHom.comp (toQFunctor P).mapAddHom

private lemma localize_hom (f : X ⟶ Y) :
    LocalHom.hom v (localize v f) = f.realize v := realizeMap_toQ v f

private abbrev V (X Y : Lat P) := LocalHom (.finite p) X.toQ Y.toQ

private def unitMaps (X Y : Lat P) : AddSubgroup (V p X Y) where
  carrier := {g | ∃ h, X.unitι p ≫ LocalHom.hom _ g = h ≫ Y.unitι p}
  zero_mem' := ⟨0, by rw [(LocalHom.hom _).map_zero, comp_zero, zero_comp]⟩
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [(LocalHom.hom _).map_add, Preadditive.comp_add, hc, hd, Preadditive.add_comp]⟩
  neg_mem' := by
    rintro a ⟨c, hc⟩
    exact ⟨-c, by rw [(LocalHom.hom _).map_neg, Preadditive.comp_neg, hc, Preadditive.neg_comp]⟩

private abbrev lModule (X Y : Lat P) : Module v.Completion (LocalHom v X.toQ Y.toQ) := inferInstance
private local instance : Module ℚ_[p.val] (LocalHom (.finite p) X.toQ Y.toQ) :=
  lModule (.finite p) ..

private lemma unit_smul (a : ℤ_[p.val]) (g : V p X Y) (h : g ∈ unitMaps p X Y) :
    (a : ℚ_[p.val]) • g ∈ unitMaps p X Y := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k ≫ Adic.act p.val (Y.pc_unit p).complete a, ?_⟩
  change X.unitι p ≫ LocalHom.hom _ g ≫ Y.padicScalars p a = _
  rw [← Category.assoc,hk, Category.assoc, Y.unit_act, Category.assoc]

private lemma integral_iff (f : X ⟶ Y) : f.Integral ↔
    ∀ p, localize (.finite p) f ∈ unitMaps p X Y := f.integral_iff_factors

private lemma of_pow (f : X ⟶ Y) (hf : (p.val • f).Integral)
    (hp : localize (.finite p) f ∈ unitMaps p X Y) : f.Integral := by
  apply (integral_iff _).mpr
  intro q
  by_cases h : q = p
  · subst q; exact hp
  obtain ⟨a, ha⟩ := (show IsUnit (p.val : ℤ_[q.val]) by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,Nat.coprime_primes q.prop p.prop]
    exact fun e => h (Subtype.ext e)).exists_left_inv
  have e : (a:ℚ_[q.val]) * p.val = 1 := by simpa using congrArg (fun z : ℤ_[q.val] => (z : ℚ_[q.val])) ha
  have := unit_smul q a _ ((integral_iff _).mp hf q)
  rwa [map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[q.val],smul_smul,e,one_smul] at this

variable {J : Type*} [Fintype J] {g : J → (X ⟶ Y)}

private lemma no_relation (hg : ArchBasis g) (a : J → ℤ_[p.val]) (i : J)
    (hi : a i = 1)
    (h : ∑ j, (a j : ℚ_[p.val]) • localize (.finite p) (g j) = 0) : False := by
  have (j : J) : ∃ (z : ℤ) (b : ℤ_[p.val]), (j = i → z = 1) ∧
      (z : ℚ_[p.val]) = a j + p.val * b := by
    by_cases e : j = i
    · exact ⟨1,0,by simp,by simp [e,hi]⟩
    · have H := PadicInt.sub_zmodRepr_mem (a j)
      rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at H
      obtain ⟨b,hb⟩ := H
      refine ⟨(a j).zmodRepr,-b, by simp [e], ?_⟩
      have e' : ((a j).zmodRepr : ℤ_[p.val]) = a j + p.val * -b := by
        rw [mul_neg, ← hb]; abel
      simpa using congrArg (fun x : ℤ_[p.val] => (x : ℚ_[p.val])) e'
  choose z b hz hb using this
  let x := (p.val : ℚ)⁻¹ • (∑ j, z j • g j)
  have ex : p.val • x = ∑ j, z j • g j := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero) _
  have hx : x.Integral := by
    apply of_pow p
    · rw [ex]
      exact integral_sum (fun _ _ => (hg.integral _).zsmul _)
    · have e : localize (.finite p) x =
          ∑ j, (b j : ℚ_[p.val]) • localize (.finite p) (g j) := by
        apply smul_right_injective _ (Nat.cast_ne_zero.mpr p.prop.ne_zero : (p.val : ℚ_[p.val]) ≠ 0)
        dsimp only
        rw [Nat.cast_smul_eq_nsmul,← map_nsmul,ex,map_sum]
        simp only [map_zsmul,← Int.cast_smul_eq_zsmul ℚ_[p.val],hb,add_smul,mul_smul,
          Finset.sum_add_distrib,h,zero_add,Finset.smul_sum]
      rw [e]
      exact (unitMaps p X Y).sum_mem (fun _ _ =>
        unit_smul p _ _ ((integral_iff _).mp (hg.integral _) p))
  have := hg.pure x hx p.val p.prop.pos z ex i
  rw [hz i rfl] at this
  exact p.prop.not_dvd_one (by exact_mod_cast this)

private lemma rel_fin (hg : ArchBasis g) (a : J → ℚ_[p.val])
    (h : ∑ j, a j • localize (.finite p) (g j) = 0) (j : J) : a j = 0 := by
  by_contra ne
  obtain ⟨i,-,m⟩ := Finset.exists_max_image Finset.univ (fun k => ‖a k‖) ⟨j,Finset.mem_univ _⟩
  have pos : 0 < ‖a i‖ := lt_of_lt_of_le (norm_pos_iff.mpr ne) (m _ (Finset.mem_univ j))
  let b : J → ℤ_[p.val] := fun k => ⟨(a i)⁻¹ * a k, by
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ pos,mul_one]
    exact m _ (Finset.mem_univ _)⟩
  apply no_relation p hg b i (Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.mp pos)))
  change ∑ k, ((a i)⁻¹ * a k) • _ = _
  simp_rw [mul_smul, ← Finset.smul_sum,h,smul_zero]

private lemma localize_indep (hg : ArchBasis g) :
    LinearIndependent v.Completion (fun j => localize v (g j)) := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  have he := congrArg (LocalHom.hom v) h
  simp only [map_sum,LocalHom.hom_smul,localize_hom,map_zero] at he
  cases v with
  | finite p => exact rel_fin p hg a h
  | infinite w =>
    change J → ℝ at a
    apply Fintype.linearIndependent_iff.mp hg.linearIndependent
    apply Ban.hom_ext
    simp only [Ban.sum_hom,Ban.smul_hom,Ban.zero_hom]
    change ∑ j, (g j).arch.hom ≫ Y.toQ.realScalars (a j) = 0 at he
    rw [Y.realScalars_eq] at he
    exact he

/-- A common domain of integrality. -/
lemma common_domain (g : J → (X ⟶ Y)) :
    ∃ (Z : Lat P) (s : Z ⟶ X), IsIso s ∧ s.Integral ∧ ∀ j, (s ≫ g j).Integral := by
  classical
  suffices ∀ S : Finset J,
      ∃ (Z : Lat P) (s : Z ⟶ X), IsIso s ∧ s.Integral ∧ ∀ j ∈ S, (s ≫ g j).Integral by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_,𝟙 _,inferInstance,by simp,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨Z,s,_,hs,h⟩ := ih
    let f := s ≫ g i
    refine ⟨_,f.domLeft ≫ s,inferInstance,f.integral_domLeft.comp hs,fun j hj => ?_⟩
    rw [Category.assoc]
    rcases Finset.mem_insert.mp hj with e|hj
    · rw [e,f.domLeft_comp]
      exact f.integral_domRight
    · exact f.integral_domLeft.comp (h _ hj)

end Lat

namespace QForm

open SharedCat

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{u}} [P.Saturated] (v : Place ℚ) {X Y Z : QForm P}
    {M : Lat P}

/-- Descent along the lattice quotient. -/
lemma desc_lat (f : X ⟶ M.toQ) :
    ∃ g : X.lat ⟶ M, X.πLat ≫ g.toQ = f := by
  have hf : X.ιT ≫ f = 0 := archMap_injective (X.isZero_T.eq_of_src ..)
  exact ⟨Lat.fromQ (X.ses_T.desc f hf), by rw [Lat.toQ_fromQ]; exact X.ses_T.g_desc f hf⟩

private def pre (s : X ⟶ Y) :
    LocalHom v Y Z →ₗ[v.Completion] LocalHom v X Z where
  toFun f := realizeMap v s ≫ LocalHom.hom v f
  map_add' _ _ := Preadditive.comp_add ..
  map_smul' _ _ := (Category.assoc ..).symm

private lemma indep_pre {J : Type*} {f : J → (Y ⟶ Z)} (s : X ⟶ Y) [Epi s]
    (h : LinearIndependent v.Completion (fun j => realizeLinear v (f j))) :
    LinearIndependent v.Completion (fun j => realizeLinear v (s ≫ f j)) := by
  have e (j : J) : realizeLinear v (s ≫ f j) = pre v s (realizeLinear v (f j)) :=
    realizeMap_comp ..
  simp_rw [e]
  have : Epi (realizeMap v s) :=
    inferInstanceAs (Epi ((realizeFunctor P v).map s))
  exact h.map' (pre v s) (LinearMap.ker_eq_bot.mpr (fun _ _ he =>
    (cancel_epi (realizeMap v s)).mp he))

lemma joint_basis {I : Type*} [Finite I] (f : I → (X ⟶ M.toQ)) :
    ∃ (n : ℕ) (g : Fin n → (X ⟶ M.toQ)),
      (∀ v : Place ℚ, LinearIndependent v.Completion (fun j => realizeLinear v (g j))) ∧
      ∀ i, ∃ a : Fin n → ℤ, ∑ j, a j • g j = f i := by
  choose t ht using fun i => desc_lat (f i)
  let := Fintype.ofFinite I
  obtain ⟨L,s,_,_,int⟩ := Lat.common_domain t
  obtain ⟨n,b,hb,-,gen⟩ := Lat.arch_basis _ int
  refine ⟨n,fun j => (X.πLat ≫ inv s.toQ) ≫ (b j).toQ,fun v =>
    indep_pre (f := fun i => (b i).toQ) v _ (Lat.localize_indep v hb),fun i => ?_⟩
  obtain ⟨a,e⟩ := gen i
  refine ⟨a,?_⟩
  simpa [Preadditive.comp_sum,ht] using
    congrArg (fun g : L ⟶ M => (X.πLat ≫ inv s.toQ) ≫ g.toQ) e

open scoped TensorProduct

/-- Independence theorem, for arbitrary source in Q and lattice target. -/
theorem realizeTensor_injective :
    Function.Injective (realizeTensor (X := X) (Y := M.toQ) v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s,e⟩ := TensorProduct.exists_finset x
  obtain ⟨n,g,lin,gen⟩ := joint_basis (fun i : s => i.val.2)
  choose c hc using gen
  let d (j) := ∑ i : s, c i j • i.val.1
  have e' : x = ∑ j, d j ⊗ₜ g j := by
    rw [e,← Finset.sum_attach]
    simp only [d,TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hc i,TensorProduct.tmul_sum]
    simp only [TensorProduct.smul_tmul]
  rw [e'] at hx ⊢
  simp only [map_sum, realizeTensor_tmul] at hx
  have z := Fintype.linearIndependent_iff.mp (lin v) d hx
  simp [z]

theorem linearIndependent_realize {I : Type*} {f : I → (X ⟶ M.toQ)}
    (h : LinearIndependent ℚ f) :
    LinearIndependent v.Completion (fun i => realizeLinear v (f i)) := by
  simpa [Function.comp_def,realizeTensor_tmul] using
    (Module.Flat.linearIndependent_one_tmul (S := v.Completion) h).map' (realizeTensor v)
      (LinearMap.ker_eq_bot.mpr (realizeTensor_injective v))

theorem multiple_realize {f g : X ⟶ M.toQ} (hg : g ≠ 0)
    {a : v.Completion} (h : realizeMap v f = realizeMap v g ≫ M.scalars v a) :
    ∃ q : ℚ, algebraMap ℚ v.Completion q = a ∧ q • g = f := by
  have h' : ∃ q : ℚ, q • g = f := by
    by_contra! bad
    have : LinearIndependent ℚ ![f,g] := linearIndependent_fin2.mpr ⟨hg,bad⟩
    exact (linearIndependent_fin2.mp (linearIndependent_realize v this)).2 a h.symm
  obtain ⟨q,rfl⟩ := h'
  have ne : realizeLinear v g ≠ 0 := fun e => hg (realizeMap_injective v (by
    rw [realizeMap_zero]; exact e))
  rw [realizeMap_smul] at h
  exact ⟨q,smul_left_injective v.Completion ne h,rfl⟩

theorem scalar_realize (nz : ¬IsZero M.toQ)
    {f : M.toQ ⟶ M.toQ} {a : v.Completion} (h : realizeMap v f = M.scalars v a) :
    ∃ q : ℚ, algebraMap ℚ v.Completion q = a ∧ q • 𝟙 _ = f :=
  multiple_realize v (by simpa [IsZero.iff_id_eq_zero] using nz) (by simp [h])

@[reassoc] lemma realizeTensor_post (g : Y ⟶ Z) (x : v.Completion ⊗[ℚ] (X ⟶ Y)) :
    LocalHom.hom v (realizeTensor v ((Linear.rightComp ℚ X g).lTensor v.Completion x)) =
      LocalHom.hom v (realizeTensor v x) ≫ realizeMap v g := by
  induction x with
  | tmul a f =>
    rw [LinearMap.lTensor_tmul,Linear.rightComp_apply,realizeTensor_tmul,
      realizeTensor_tmul,LocalHom.hom_smul,LocalHom.hom_smul]
    change realizeMap v (f ≫ g) ≫ _ = _
    rw [realizeMap_comp,Category.assoc,← inter _ _ _ _ a,← Category.assoc]
    rfl
  | add _ _ h k => simp only [map_add, (LocalHom.hom v).map_add, h, k, Preadditive.add_comp]

theorem exact_realizeTensor :
    Function.Exact ((Linear.rightComp ℚ X Y.ιT).lTensor v.Completion) (realizeTensor v) := by
  have h : Function.Exact (Linear.rightComp ℚ X Y.ιT) (Linear.rightComp ℚ X Y.πLat) := by
    intro f
    exact ⟨fun hf => ⟨_,Y.ses_T.lift_f f hf⟩,
      by rintro ⟨g,rfl⟩; simp [Y.ses_T.zero]⟩
  intro x
  rw [← Module.Flat.lTensor_exact v.Completion h x]
  rw [← (realizeTensor_injective v).eq_iff, map_zero]
  conv_lhs => rw [← (LocalHom.hom v).map_eq_zero_iff]
  conv_rhs => rw [← (LocalHom.hom v).map_eq_zero_iff, realizeTensor_post]
  rw [← cancel_mono (realizeMap v Y.πLat), zero_comp]

end QForm
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
