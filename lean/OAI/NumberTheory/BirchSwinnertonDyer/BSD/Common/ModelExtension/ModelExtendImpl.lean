module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelVertical

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false

namespace ModelExtension

open CategoryTheory GS.Var

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "a" => algebraMap R K

variable (G H : GS R) [G.IsSmooth] [G.FiniteType] [H.IsSmooth] [H.FiniteType]
variable [(G.bc (algebraMap R K)).IsAV] [(H.bc (algebraMap R K)).IsAV]

lemma unique_impl (P Q : Biext G H)
    (h : (P.bc a).line.cl = (Q.bc a).line.cl) :
    P.line.cl = Q.line.cl := by
  have := prod_av K G H
  let p := P.line.cl - Q.line.cl
  have hp : G.BiPrimitive H p := by
    unfold p
    rw [sub_eq_add_neg]
    exact P.biPrimitive.add Q.biPrimitive.neg
  have zero : (G.space.prod H.space).bcCls a p = 0 := by
    unfold p
    rw [map_sub]
    exact sub_eq_zero.mpr h
  let u := GS.prodLift (G.prodFst H + G.prodFst H) (G.prodSnd H)
  have t : pairCls (fst G _ + fst G _) (snd _ H) p = p + p := by
    rw [hp.left, pairCls_fst_snd]
  exact sub_eq_zero.mp (doubled K (G.prod H) u p zero t)

variable [H.GeomConnected]
variable (p : (G.space.prod H.space).Pics)
variable (hp : (G.bc (algebraMap R K)).BiPrimitive (H.bc (algebraMap R K))
  ((G.space.prod H.space).bcCls (algebraMap R K) p))
variable (hz : ∀ {X : Sch R} (x : G.Var X), pairCls x 0 p = 0)

include hp hz

private lemma horizontal : G.HPrimitive H p := by
  have := prod_av K G G
  let X := (G.space.prod G.space).prod H.space
  let v : X ⟶ G.space.prod G.space := Sch.prodFst ..
  let x := precomp v (fst G _)
  let y := precomp v (snd _ G)
  let b : H.Var X := snd _ H
  have e : pairCls (x + y) b p = pairCls x b p + pairCls y b p := by
    apply sub_eq_zero.mp
    apply axis K (G.prod G) H
    · change X.bcCls a _ = _
      rw [map_sub,map_add,bcCls_pair,bcCls_pair,bcCls_pair,map_add]
      exact sub_eq_zero.mpr (hp.left _ _ _)
    · let i : (G.prod G).space ⟶ X := pair (gen (G.prod G)) 0
      change i.pullCls (pairCls (x+y) b p - (pairCls x b p + pairCls y b p)) = _
      rw [map_sub,map_add,pull_pairCls,pull_pairCls,pull_pairCls]
      change pairCls _ (0 : H.Var _) p - (pairCls _ 0 p + pairCls _ 0 p) = 0
      simp [hz]
  intro Z l r d
  have t := congrArg (Sch.prodLift (pair l r) d.mor).pullCls e
  rw [map_add,pull_pairCls,pull_pairCls,pull_pairCls] at t
  exact t

private lemma allPrimitive : G.BiPrimitive H p := by
  refine ⟨horizontal K G H p hp hz, ?_⟩
  have := prod_av K H H
  let X := G.space.prod (H.space.prod H.space)
  let v : X ⟶ H.space.prod H.space := Sch.prodSnd ..
  let x := precomp v (fst H _)
  let y := precomp v (snd _ H)
  let b : G.Var X := fst G _
  have e : pairCls b (x + y) p = pairCls b x p + pairCls b y p := by
    apply sub_eq_zero.mp
    apply axis K G (H.prod H)
    · change X.bcCls a (pairCls b (x+y) p - (pairCls b x p + pairCls b y p)) = _
      rw [map_sub,map_add,bcCls_pair,bcCls_pair,bcCls_pair,map_add]
      exact sub_eq_zero.mpr (hp.right_add ..)
    · let i : G.space ⟶ X := pair (gen G) (0 : (H.prod H).Var _)
      change i.pullCls (pairCls b (x+y) p - (pairCls b x p + pairCls b y p)) = _
      rw [map_sub,map_add,pull_pairCls,pull_pairCls,pull_pairCls]
      change pairCls _ (0+0) p - (pairCls _ 0 p + pairCls _ 0 p) = 0
      simp [hz]
  intro Z l r d
  have t := congrArg (Sch.prodLift d.mor (pair l r)).pullCls e
  rw [map_add,pull_pairCls,pull_pairCls,pull_pairCls] at t
  rw [GS.pairCls_swap,GS.pairCls_swap,GS.pairCls_swap]
  exact t

omit hp hz

lemma extend_impl (P : Biext (G.bc a) (H.bc a)) :
    ∃ Q : Biext G H, (Q.bc a).line.cl = P.line.cl := by
  have := prod_av K G H
  have : Function.Surjective ((G.space.prod H.space).bcCls a) :=
    pic_surjective K (G.prod H)
  obtain ⟨q,hq⟩ := this P.line.cl
  let x := fst G H.space
  let p := q - pairCls x 0 q
  have he : (G.space.prod H.space).bcCls a p = P.line.cl := by
    have e := P.biPrimitive.right.zero_pull (baseChange a x)
    rw [GS.pairCls_swap] at e
    unfold p
    rw [map_sub,bcCls_pair,map_zero,hq]
    exact (sub_eq_self ..).mpr e
  have hp : G.BiPrimitive H p := by
    apply allPrimitive K
    · rw [he]
      exact P.biPrimitive
    · intro Z z
      unfold p
      rw [map_sub,pairCls_pairCls,map_zero]
      exact sub_self _
  obtain ⟨d,hd⟩ := rigid_domain (R := R) K
  obtain ⟨Q,hQ⟩ := (d.exists_biext_iff (hd G) (hd H) p).mpr hp
  exact ⟨Q,(congrArg ((G.space.prod H.space).bcCls a) hQ).trans he⟩

end ModelExtension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
