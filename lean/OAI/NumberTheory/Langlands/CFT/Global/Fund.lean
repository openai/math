module

public import OAI.NumberTheory.Langlands.CFT.GlobalAPI
import OAI.NumberTheory.Langlands.GlobalDescent
import OAI.NumberTheory.Langlands.CFT.DecompGal
import OAI.NumberTheory.Langlands.CFT.World.Tower
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.LocalGalois
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-!
# Localization of the global fundamental class

Deduce the decomposition subgroup identity from the invariant laws.
Restrict to the decomposition field so there is one place over a specified
place; then a local class gives a global idèle class in H² supported there.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Langlands

open Function

section

variable {G H A : Type} [Group G] [Group H] [CommGroup A]

private theorem inverse
    (ρ : Act G A) (σ : Act H A) (f : H →* G) (g : G →* H) (hg : RightInverse g f)
    (e e') :
    LeftInverse (H2.map σ ρ g (.id _) e') (H2.map ρ σ f (.id _) e) := by
  intro x
  rw [H2.map_comp]
  exact (DFunLike.congr_fun (H2.map_congr _ _
    (show ∀ j, (f.comp g) j = MonoidHom.id _ j from hg)
    (fun _ => rfl) _ _) x).trans (H2.map_id ρ x)

private theorem change_bijective
    (ρ : Act G A) (σ : Act H A) (f : H →* G) (hf : Bijective f) (e) :
    Bijective (H2.map ρ σ f (.id _) e) := by
  let p := MulEquiv.ofBijective f hf
  let g := p.symm.toMonoidHom
  have hg : RightInverse g f := p.right_inv
  have e' : Equivariant σ ρ g (.id _) := fun j a =>
    (e (g j) a).symm.trans (by rw [hg j]; rfl)
  exact ⟨(inverse ρ σ f g hg e e').injective,
    Function.RightInverse.surjective (inverse σ ρ g f p.left_inv e' e)⟩

variable {B : Type} [CommGroup B]

private theorem map_trivial (ρ : Act G A) (σ : Act H B) (f : H →* G)
    (i : A →* B) (hi : ∀ x, i x = 1) (e) (x) :
    H2.map ρ σ f i e x = 1 := by
  obtain ⟨z,rfl⟩ := H2.mk_surjective _ x
  have hz : zmap ρ σ f i e z = 1 :=
    Subtype.ext <| funext fun _ => funext fun _ => hi _
  rw [H2.map_mk, hz, map_one]

end

private theorem scale {m n r : ℕ} (eq : m = r*n) (hr : 0 < r) :
    Multiplicative.ofAdd (QZ.frac m) ^ r = Multiplicative.ofAdd (QZ.frac n) := by
  subst m
  exact congrArg Multiplicative.ofAdd (QZ.nsmul_frac_mul _ _ hr.ne')

variable {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L]
    {f : K →+* L} (hf : f.IsGalois)
    {v : Place K} {w : Place L} (h : w.restrict f = v)

private def Matches : Prop :=
  H2.pull (classAct f) (decompGal hf h) (globalFund f) =
    classSingle hf h (localFund (Place.map f h))

private theorem lift_single (hd : Bijective (decompGal hf h)) (x : Br (Place.map f h)) :
    ∃ y : H2 (ideleAct f),
      H2.pull (classAct f) (decompGal hf h) (toClass f y) = classSingle hf h x ∧
      ideleLoc hf h y = x ∧
      ∀ (u : Place L) (v' : Place K) (h' : u.restrict f = v'), u ≠ w →
        ideleLoc hf h' y = 1 := by
  let p := MulEquiv.ofBijective _ hd
  let g := p.symm.toMonoidHom
  have hg (d) : decompGal hf h (g d) = d := p.right_inv d
  have hg' (d) : g (decompGal hf h d) = d := p.left_inv d
  have e : Equivariant (unitAct (Place.map f h)) (ideleAct f) g
      (Idele.single w).toMonoidHom := by
    intro d a
    exact (idele_single_equivariant hf h (g d) a).trans (by
      rw [MonoidHom.comp_apply, hg])
  refine ⟨H2.map _ _ _ _ e x, ?_, ?_, ?_⟩
  · erw [H2.pull, toClass, H2.map_comp, H2.map_comp, classSingle]
    apply DFunLike.congr_fun
    exact H2.map_congr _ _ hg' (fun a => IdeleClass.mk_single w a) _ _
  · rw [ideleLoc, H2.map_comp]
    refine Eq.trans ?_ (H2.map_id _ x)
    apply DFunLike.congr_fun
    exact H2.map_congr _ _ hg' (fun a => Idele.single_same w a) _ _
  · intro u v' h' hu
    rw [ideleLoc, H2.map_comp]
    exact map_trivial _ _ _ _ (fun a => Idele.single_of_ne hu a) _ _

variable [LocalFormation] (I : GlobalInvLaws globalInv)

include I in
private theorem full_group (hd : Bijective (decompGal hf h)) : Matches hf h := by
  classical
  have hf' := Place.isGalois_map hf h
  have cf' := Place.continuous_map f h
  have deg : (Place.map f h).degree = f.degree := by
    rw [← hf.card_gal f.finite_of_numberField, ← hf'.card_gal
      (RingHom.finite_of_continuous_local _ cf')]
    exact Nat.card_congr (Equiv.ofBijective _ hd)
  obtain ⟨y,hc,hy,h0⟩ := lift_single hf h hd (localFund _)
  have ext (v' : Place K) : ∃ u, u.restrict f = v' ∧ (v' = v → u = w) := by
    by_cases e : v' = v
    · subst v'; exact ⟨w,h,fun _ => rfl⟩
    · obtain ⟨u,hu⟩ := Place.restrict_surjective f v'
      exact ⟨u,hu,fun p => (e p).elim⟩
  choose u hu huv using ext
  obtain rfl := huv v rfl
  have : toClass f y = globalFund f := by
    apply (I.isInvariant hf).injective
    rw [I.sum hf u hu y, finprod_eq_single _ v, hy,
      localInv_fund hf' cf', deg, globalFund, (I.isInvariant hf).invGen_spec]
    intro v' hv
    have ne : u v' ≠ u v := fun e => hv (by rw [← hu v', e, h])
    rw [h0 _ _ _ ne, map_one]
  rwa [this] at hc

variable {M : Type} [Field M] [NumberField M] (i : K →+* M) (j : M →+* L)
    (eq : j.comp i = f) (hj : j.IsGalois)
    {v' : Place M} (hi : v'.restrict i = v) (h' : w.restrict j = v')
    (sq : (Place.map j h').comp (Place.map i hi) = Place.map f h)

omit [LocalFormation] in
private theorem square (d : (Place.map j h').Gal) :
    decompGal hf h (RingHom.galIncl _ _ sq d) =
      RingHom.galIncl _ _ eq (decompGal hj h' d) := by
  ext x
  apply (algebraMap L w.Comp).injective
  rw [decompGal_apply, RingHom.galIncl_apply, RingHom.galIncl_apply, decompGal_apply]

omit [LocalFormation] in
private theorem fixed_bijective
    (hr : (RingHom.galIncl i j eq).range = (decompGal hf h).range) :
    Bijective (decompGal hj h') ∧ Bijective (RingHom.galIncl _ _ sq) := by
  have surj : Surjective (decompGal hj h') := by
    intro g
    apply (mem_range_decompGal hj h' g).mpr
    change w.restrict (RingHom.galIncl _ _ eq g).toRingHom = w
    rw [← mem_range_decompGal hf h, ← hr]
    exact ⟨g,rfl⟩
  refine ⟨⟨decompGal_injective .., surj⟩, RingHom.galIncl_injective .., fun d => ?_⟩
  have : decompGal hf h d ∈ (RingHom.galIncl i j eq).range := by rw [hr]; exact ⟨d,rfl⟩
  obtain ⟨g,hg⟩ := this
  obtain ⟨e,rfl⟩ := surj g
  exact ⟨e,decompGal_injective hf h ((square hf h i j eq hj hi h' sq e).trans hg)⟩

include I hj in
omit [LocalFormation] in
private theorem global_res :
    classRes hf j i (.id _) eq.symm (globalFund f) = globalFund j := by
  apply (I.isInvariant hj).injective
  rw [I.res hf hj, globalFund, globalFund, (I.isInvariant hf).invGen_spec,
    (I.isInvariant hj).invGen_spec]
  exact scale (by rw [← eq, RingHom.degree_comp]) i.finite_of_numberField.degree_pos

include hj in
private theorem local_res :
    brRes (Place.isGalois_map hf h) _ _ (.id _) sq.symm (localFund (Place.map f h)) =
      localFund (Place.map j h') := by
  have hj' := Place.isGalois_map hj h'
  have cj := Place.continuous_map j h'
  have cf := Place.continuous_map f h
  have ci := Place.continuous_map i hi
  apply (LocalFormation.laws.isInvariant hj' cj).injective
  rw [LocalFormation.laws.res _ cf hj' cj ci (show Continuous (RingHom.id w.Comp) from
    continuous_id), localInv_fund (Place.isGalois_map hf h) cf, localInv_fund hj' cj]
  exact scale (by rw [← sq, RingHom.degree_comp])
    (RingHom.finite_of_continuous_local _ ci).degree_pos

include I sq in
private theorem descend (hb : Bijective (RingHom.galIncl _ _ sq))
    (match' : Matches hj h') (eq : j.comp i = f) : Matches hf h := by
  have e := square hf h i j eq hj hi h' sq
  have he : Equivariant ((classAct f).comp (decompGal hf h))
      ((classAct j).comp (decompGal hj h')) (RingHom.galIncl _ _ sq) (.id _) := by
    intro g a
    rw [MonoidHom.comp_apply, e]
    rfl
  unfold Matches
  apply (change_bijective _ _ _ hb he).injective
  refine Eq.trans ?_ (Eq.trans match' ?_)
  · erw [← global_res hf I i j eq hj, H2.pull, H2.pull, classRes,
      H2.map_comp, H2.map_comp]
    apply DFunLike.congr_fun
    apply H2.map_congr
    · rw [RingHom.restrict_id_eq_galIncl _ _ eq]
      exact e
    · intro a; exact (IdeleClass.map_id a).symm
  · rw [← local_res hf h i j hj hi h' sq, classSingle, classSingle,
      brRes, H2.map_comp, H2.map_comp]
    apply DFunLike.congr_fun
    apply H2.map_congr
    · rw [RingHom.restrict_id_eq_galIncl _ _ sq]
      intro; rfl
    · intro; rfl

include I eq in
private theorem fixed
    (hr : (RingHom.galIncl i j eq).range = (decompGal hf h).range) :
    Matches hf h := by
  have hj := RingHom.IsGalois.tower i j eq hf
  have hi : (w.restrict j).restrict i = v := by rw [← Place.restrict_comp, eq, h]
  have sq : (Place.map j (w := w) rfl).comp (Place.map i hi) = Place.map f h := by
    subst f
    rw [Place.map_comp i hi j (w := w.restrict j) rfl]
  obtain ⟨hd,hb⟩ := fixed_bijective hf h i j eq hj hi rfl sq hr
  exact descend hf h I i j hj hi rfl sq hb (full_group hj rfl I hd) eq

include I in
public theorem matches_local :
    H2.pull (classAct f) (decompGal hf h) (globalFund f) =
      classSingle hf h (localFund (Place.map f h)) := by
  obtain ⟨M,i,j,e,hr,_⟩ := World.fixed (f := emb f) hf (decompGal hf h).range
  exact fixed hf h I i.hom j.hom (congrArg World.Emb.hom e) hr

end OAI.NumberTheory.Langlands.CFT.Global
