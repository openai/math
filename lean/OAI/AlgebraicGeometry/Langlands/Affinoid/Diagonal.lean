module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pushout

import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Nakayama

/-!
# The diagonal ideal near an unramified-looking point
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Set Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

/-- A p-span condition around y, allowing division away from y. -/
@[expose] def SpansAt (p : ℕ) (f : A →ₐ[K] B) (y : Berk B) : Prop :=
  Dense {b : B | ∃ d : B, y d ≠ 0 ∧ d ^ p * b ∈
    Algebra.adjoin K (range f ∪ range (fun b : B => b ^ p))}

private def diag (i j : B →ₐ[K] C) : Ideal C :=
  Ideal.span (range fun b => i b - j b)

variable {f : A →ₐ[K] B} {i j : B →ₐ[K] C} {y : Berk B} {p : ℕ}
  [Fact p.Prime] [CharP K p]

private lemma ann_aux {R : Type} [CommRing R] [IsNoetherianRing R]
    (P : PrimeSpectrum R) (I : Ideal R) (hi : I ≤ P.asIdeal)
    (h : let J := I.map (algebraMap R (Localization.AtPrime P.asIdeal)); J ≤ J ^ 2) :
    ¬ Module.annihilator R I ≤ P.asIdeal := by
  let J := I.map (algebraMap R (Localization.AtPrime P.asIdeal))
  have hz : J = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J J
      (IsNoetherian.noetherian _) ?_ ?_
    · change J ≤ J ^ 2 at h
      rw [sq] at h
      exact h
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hi
  rw [← Module.mem_support_iff_of_finite, Module.notMem_support_iff']
  rintro ⟨a,ha⟩
  have ha' : algebraMap R (Localization.AtPrime P.asIdeal) a ∈ J := Ideal.mem_map_of_mem _ ha
  rw [hz] at ha'
  obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff P.asIdeal.primeCompl _ _).mp ha'
  exact ⟨m,m.property,Subtype.ext hm⟩

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]
  [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B]
  [IsUltrametricDist C] [CompleteSpace C] [Affinoid K C]
  [IsUltrametricDist K] [CompleteSpace K] in
private lemma mul_diff_mem [Nontrivial C] (he : i.comp f = j.comp f)
    (d b : B) (hb : d ^ p * b ∈ Algebra.adjoin K (range f ∪ range (fun b : B => b ^ p))) :
    i d ^ p * (i b - j b) ∈ diag i j ^ 2 := by
  let q := Ideal.Quotient.mkₐ K (diag i j ^ 2)
  have : CharP C p := charP_of_injective_ringHom (algebraMap K C).injective p
  have hp (a) : q (i a ^ p) = q (j a ^ p) := by
    rw [← sub_eq_zero, ← map_sub, ← sub_pow_char]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_le_pow_right (Fact.out (p := p.Prime)).two_le
        (Ideal.pow_mem_pow (Ideal.subset_span (mem_range_self a)) _))
  have hm : d^p*b ∈ (q.comp i).equalizer (q.comp j) := by
    refine Algebra.adjoin_le ?_ hb
    rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · exact (AlgHom.mem_equalizer _ _ _).mpr (congrArg q (DFunLike.congr_fun he a))
    · change q (i (a ^ p)) = q (j (a ^ p))
      rw [map_pow i, map_pow j, hp]
  change q (i (d ^ p * b)) = q (j (d ^ p * b)) at hm
  rw [map_mul i, map_mul j, map_pow i, map_pow j, map_mul, map_mul q, hp] at hm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = _
  rw [map_mul, map_sub, hp, mul_sub, hm, sub_self]

private lemma exists_ann (he : i.comp f = j.comp f) (hs : SpansAt p f y)
    (hsurj : Function.Surjective (mapH f (y := y) rfl))
    (z : Berk C) (hi : Berk.map i z = y) (hj : Berk.map j z = y) :
    ∃ c ∈ Module.annihilator C (diag i j), z c ≠ 0 := by
  have := isNoetherianRing K C
  have : Nontrivial C := ⟨0,1,fun h => by simpa using congrArg z h⟩
  have eq : mapH i hi = mapH j hj := by
    ext a
    obtain ⟨b,rfl⟩ := hsurj a
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← mapH_comp, ← mapH_comp]
    congr 2
  let P : PrimeSpectrum C := ⟨RingHom.ker (z.val K), RingHom.ker_isPrime (z.val K).toRingHom⟩
  have : P.asIdeal.IsPrime := P.isPrime
  have hP c : c ∈ P.asIdeal ↔ z c = 0 := by
    change z.val K c = 0 ↔ _
    rw [← norm_eq_zero, norm_val]
  have hle : diag i j ≤ P.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change z.val K (i b - j b) = 0
    rw [map_sub, ← mapH_val i hi, ← mapH_val j hj, eq, sub_self]
  by_contra! hn
  refine ann_aux P _ hle ?_ (fun c hc => (hP c).mpr (hn c hc))
  let g := algebraMap C (Localization.AtPrime P.asIdeal)
  let J := (diag i j).map g
  let T := (J^2).comap g
  refine (Ideal.map_le_iff_le_comap).mpr (Ideal.span_le.mpr ?_)
  rintro _ ⟨b,rfl⟩
  change i b - j b ∈ T
  refine closure_minimal ?_ ((isClosed K T).preimage
    ((continuous i).sub (continuous j))) (hs b)
  rintro a ⟨d,hd,ha⟩
  have hu : IsUnit (g (i d)) :=
    IsLocalization.map_units _ (⟨i d, show i d ∉ P.asIdeal from by
      rwa [hP, ← Berk.map_apply, hi]⟩ : P.asIdeal.primeCompl)
  refine ((J^2).unit_mul_mem_iff_mem (hu.pow p)).mp ?_
  rw [← map_pow, ← map_mul, show J = _ from rfl, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (mul_diff_mem he d a ha)

private lemma ann_uniform (he : i.comp f = j.comp f) (hs : SpansAt p f y)
    (hsurj : Function.Surjective (mapH f (y := y) rfl)) :
    ∃ U ∈ nhds y, ∀ z : Berk C, Berk.map i z ∈ U → Berk.map j z ∈ U →
      ∃ c ∈ Module.annihilator C (diag i j), z c ≠ 0 := by
  let M := Module.annihilator C (diag i j)
  let S := {z : Berk C | ∀ c ∈ M, z c = 0}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (Berk.continuous_eval _) continuous_const
  let l z := (Berk.map i z, Berk.map j z)
  have hc : Continuous l := (continuous_map i).prodMk (continuous_map j)
  have hy : (y,y) ∈ (l '' S)ᶜ := by
    rintro ⟨z,hz,heq⟩
    obtain ⟨c,hm,hc⟩ := exists_ann he hs hsurj z
      (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    exact hc (hz _ hm)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp
    ((hS.isCompact.image hc).isClosed.isOpen_compl.mem_nhds hy)
  refine ⟨U ∩ V, Filter.inter_mem hU hV, fun z hi hj => ?_⟩
  by_contra! hn
  exact h ⟨hi.1,hj.2⟩ ⟨z,hn,rfl⟩

@[expose] def MonoOn (f : A →ₐ[K] B) (U : Set (Berk B)) : Prop :=
  ∀ (D : AffinoidAlg K) (u v : B →ₐ[K] D), (∀ z, Berk.map u z ∈ U) → (∀ z, Berk.map v z ∈ U) →
    u.comp f = v.comp f → u = v

omit [Fact p.Prime] [CharP K p]
  [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist B] [CompleteSpace B]
  [Affinoid K B] [IsUltrametricDist C] [CompleteSpace C] [Affinoid K C] in
private lemma kills_diff (b : B) (c : C) (hc : c ∈ Module.annihilator C (diag i j)) :
    c * (i b - j b) = 0 :=
  congrArg Subtype.val ((Module.mem_annihilator.mp hc)
    ⟨_, Ideal.subset_span (mem_range_self b)⟩)

omit [Fact p.Prime] [CharP K p] in
private lemma mate (hsurj : Function.Surjective (mapH f (y := y) rfl))
    (z : Berk B) (hz : Berk.map f z = Berk.map f y) :
    ∃ v : B →ₐ[K] z.H K, Continuous v ∧ (∀ b, ‖v b‖ = y b) ∧
      (z.val K).comp f = v.comp f := by
  let e := AlgEquiv.ofBijective _ ⟨(mapH f (y := y) rfl).injective, hsurj⟩
  have hn (a) : ‖e.symm a‖ = ‖a‖ :=
    (norm_mapH f (y := y) rfl _).symm.trans (congrArg _ (e.apply_symm_apply a))
  have hi : Isometry e.symm := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm_sub,dist_eq_norm_sub, ← map_sub,hn]
  refine ⟨(mapH f hz).comp (e.symm.toAlgHom.comp (y.val K)),
    (continuous_mapH ..).comp (hi.continuous.comp (y.continuous_val K)),
    by simp [hn], ?_⟩
  ext a
  change z.val K (f a) = mapH f hz (e.symm (y.val K (f a)))
  rw [← mapH_val f hz, ← mapH_val f (y := y) rfl]
  exact (congrArg _ (e.symm_apply_apply _)).symm

lemma monoOn_and_isolated (hs : SpansAt p f y)
    (hsurj : Function.Surjective (mapH f (y := y) rfl)) :
    ∃ U ∈ nhds y, MonoOn f U ∧ ∀ z ∈ U, Berk.map f z = Berk.map f y → z = y := by
  obtain ⟨C,i,j,hp⟩ := exists_pushout f f
  obtain ⟨U,hu,h⟩ := ann_uniform hp.eqn hs hsurj
  refine ⟨U,hu,?_,?_⟩
  · intro D u v hi hj he
    obtain ⟨w,rfl,rfl⟩ := hp.exists_lift u v he
    ext b
    let δ := w (i b - j b)
    let I := (⊥ : Ideal D).colon {δ}
    have he : I = ⊤ := by
      refine Berk.ideal_eq_top K I fun z => ?_
      obtain ⟨c,hc,hn⟩ := h (Berk.map w z) (hi z) (hj z)
      refine ⟨w c, Submodule.mem_colon_singleton.mpr ?_, hn⟩
      change w c * w _ = 0
      rw [← map_mul, kills_diff b c hc, map_zero]
    apply sub_eq_zero.mp
    simpa [δ] using Submodule.mem_colon_singleton.mp (show 1 ∈ I by simp [he])
  · intro z hz he
    obtain ⟨v,hv,hn,he'⟩ := mate hsurj z he
    obtain ⟨w,⟨hw,hi,hj⟩,-⟩ := hp.factor _ _ (z.continuous_val K) hv he'
    let t := mapCont w hw (ofField _)
    have hi' : Berk.map i t = z := by
      ext b
      change ‖w.comp i b‖ = _
      rw [hi, norm_val]
    have hj' : Berk.map j t = y := by
      ext b
      change ‖w.comp j b‖ = _
      rw [hj, hn]
    obtain ⟨c,hc,hc'⟩ := h t (hi'.symm ▸ hz) (hj'.symm ▸ mem_of_mem_nhds hu)
    ext b
    have hm : w (i b - j b) = 0 :=
      (mul_eq_zero.mp (by rw [← map_mul,kills_diff b c hc,map_zero])).resolve_left
        (norm_ne_zero_iff.mp hc')
    rw [map_sub, sub_eq_zero] at hm
    rw [← hi', ← hj']
    exact congrArg norm hm

end OAI.AlgebraicGeometry.Langlands.Affinoid
