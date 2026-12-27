module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Lifting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
Comparison of smooth locus of minimal equation and Néron model.
The Néron property supplies a map; the arc speed bound upgrades
it to a Lie isomorphism, hence open immersion.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common CategoryTheory AlgebraicGeometry

section immersion
variable {R S : Type} [CommRing R] [CommRing S]

open scoped TensorProduct

private lemma bc_monic {X Y : Sch R} [Smooth X.scheme.hom] [IsSeparated Y.scheme.hom]
    {f : R →+* S} (hf : Function.Injective f)
    {u v : X ⟶ Y} (e : u.bc f = v.bc f) : u = v := by
  have h : Sch.IsAtlas (fun c : X.AffChart => c) := fun p => X.exists_affChart p
  apply h.hom_ext
  intro c
  let := f.toAlgebra
  let := c.a.toAlgebra
  have : Algebra.Smooth R c.S := c.smooth
  let i : S →ₐ[R] S ⊗[R] c.S := Algebra.TensorProduct.includeLeft
  let j : c.S →ₐ[R] S ⊗[R] c.S := Algebra.TensorProduct.includeRight
  have hj : j.toRingHom.comp c.a = i.toRingHom.comp f :=
    RingHom.ext fun x => (j.commutes x).trans (i.commutes x).symm
  apply Y.map_injective_sep (show Function.Injective j.toRingHom from
      Algebra.TensorProduct.includeRight_injective hf) hj
  rw [← u.naturality,← v.naturality]
  exact congrArg (fun g : X.bc f ⟶ Y.bc f => g.app i.toRingHom (X.map _ hj c.pt)) e

private lemma immersion {X Y : Sch R} [Smooth X.scheme.hom] [IsSeparated X.scheme.hom]
    {f : R →+* S} (hf : Function.Injective f)
    (u : X ⟶ Y) [Etale u.scheme.left] [Mono (u.bc f)] :
    IsOpenImmersion u.scheme.left := by
  have sq := Sch.fiberSquare u u
  let p := Sch.fiberSnd u u
  have : Smooth p.scheme.left :=
    MorphismProperty.of_isPullback (P := @Smooth) sq.scheme (by infer_instance)
  have : Smooth (Sch.fiberProd u u).scheme.hom := by
    rw [← Over.w p.scheme]
    infer_instance
  have eq : Sch.fiberFst u u = Sch.fiberSnd u u :=
    bc_monic hf ((cancel_mono (u.bc f)).mp (sq.bc f).w)
  have : Mono u.scheme.left := by
    rw [Sch.mono_scheme_iff,Sch.mono_iff_app]
    intro A _ j x y e
    obtain ⟨z,rfl,rfl⟩ := sq.lift x y e
    rw [eq]
  exact IsOpenImmersion.of_flat_of_mono _

lemma open_of_lie {X Y : GS R} [X.IsSmooth] [X.Separated] [Y.IsSmooth]
    {f : R →+* S} (hf : Function.Injective f)
    (u : X ⟶ Y) [Mono (u.bc f)] (h : Function.Bijective u.lie) :
    IsOpenImmersion u.scheme.left := by
  have : Mono (u.space.bc f) :=
    (Sch.mono_scheme_iff _).mp ((GS.mono_scheme_iff (u.bc f)).mpr inferInstance)
  have : Etale u.space.scheme.left := u.etale_iff_lie.mpr h
  exact immersion hf u.space

variable {k : Type} [Field k] {G H : GS k}

private lemma open_iso [G.FiniteType] [H.IsSmooth] [H.GeomConnected]
    (u : G ⟶ H) [IsOpenImmersion u.scheme.left] : IsIso u := by
  rw [← GS.isIso_scheme_iff]
  have := GS.surjective_flat u
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,this⟩

lemma onto_neutral [G.IsSmooth] [G.FiniteType] [G.GeomConnected] [H.IsSmooth] [H.FiniteType]
    (u : G ⟶ H) [IsOpenImmersion u.scheme.left] :
    ∃ e : G ≅ H.neutral, e.hom ≫ H.neutralι = u := by
  obtain ⟨v,rfl⟩ := GS.exists_neutralLift u
  have : Mono (v ≫ H.neutralι) := (GS.mono_scheme_iff _).mp inferInstance
  have : Mono v.scheme.left := (GS.mono_scheme_iff _).mpr (mono_of_mono _ H.neutralι)
  have : Etale v.scheme.left := by
    apply v.etale_iff_lie.mpr
    have b := (v ≫ H.neutralι).etale_iff_lie.mp inferInstance
    constructor
    · intro x y h
      exact b.1 (congrArg H.neutralι.lie h)
    · intro y
      obtain ⟨x,h⟩ := b.2 (H.neutralι.lie y)
      exact ⟨x,H.neutralι_lie.1 h⟩
  have : IsOpenImmersion v.scheme.left := IsOpenImmersion.of_flat_of_mono _
  have := open_iso v
  exact ⟨asIso v,rfl⟩

lemma range_iff {X Y : GS R} [IsLocalRing R] (u : X ⟶ Y) [IsOpenImmersion u.scheme.left]
    (j : R →+* k) [IsLocalHom j]
    (e : X.bc j ≅ (Y.bc j).neutral)
    (h : e.hom ≫ (Y.bc j).neutralι = u.bc j)
    (y : Y.pts R) :
    y ∈ Set.range (u.onPts R) ↔ Y.map j rfl y ∈ Set.range ((Y.bc j).neutralι.onPts k) := by
  have : IsOpenImmersion u.space.scheme.left := inferInstanceAs (IsOpenImmersion u.scheme.left)
  have s : y ∈ Set.range (u.onPts R) ↔ Y.map j rfl y ∈ Set.range ((u.bc j).onPts k) :=
    ((Sch.OpenSub.ofHom u.space).contains_map_local_iff y j rfl).symm
  rw [s,← h]
  change _ ∈ Set.range (_ ∘ GS.isoPt e (RingHom.id k)) ↔ _
  rw [Set.range_comp,(GS.isoPt e _).surjective.range_eq,Set.image_univ]
  rfl
end immersion

open Cubic Arc Y

private lemma up_ds {K : Type} [Field K] (V : WeierstrassCurve K) [V.IsElliptic] :
    (upgrade V).hom.lie (ds V) = dg V := by
  ext1
  change (upgrade V).hom.app _ (ds V).val = _
  rw [upgrade_hom]
  exact (on_ds V).unq (on_dg V)

lemma dg_spans {K : Type} [Field K] (V : WeierstrassCurve K) [V.IsElliptic] (w : (grp V).Lie) :
    ∃ c : K, c • dg V = w :=
  (finrank_eq_one_iff_of_nonzero' _ (dg_ne V)).mp (by rw [GS.finrank_lie, Cubic.dim]) w

variable {p : ℕ} [Fact p.Prime]
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]
variable {N : GS (PadicInt p)} [N.IsSmooth]

theorem no_faster (V : WeierstrassCurve ℚ_[p]) [V.IsElliptic] (m : V.IsMinimal ℤ_[p])
    (e : N.bc ι ≅ grp V) (v : N.Lie) :
    ∃ c : ℤ_[p], ι c • dg V = e.hom.lie (N.lieBaseChange ι v) := by
  let b := Module.Free.chooseBasis ℤ_[p] N.Lie
  have mem : v ∈ Submodule.span ℤ_[p] (Set.range b) := by rw [b.span_eq]; trivial
  induction mem using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    have h := wide (b i) (by rw [← GS.lieBasisBC_apply]; exact Module.Basis.ne_zero _ _)
    obtain ⟨a,ha⟩ := dg_spans V (e.hom.lie (N.lieBaseChange ι (b i)))
    exact ⟨⟨a,speed_bound m (ha.symm ▸ h.iso e)⟩, ha⟩
  | zero => exact ⟨0,by simp⟩
  | add v w _ _ ih ik =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,k⟩ := ik
    exact ⟨a+b, by rw [map_add,map_add,map_add,add_smul,h,k]⟩
  | smul r v _ ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨r*a, by rw [map_mul,mul_smul,h,LinearMap.map_smulₛₗ,map_smul]⟩

-- Sm-to-Néron lift has isomorphism on Lie.
variable {W : WeierstrassCurve (PadicInt p)}
variable [ell : (W.map (algebraMap (PadicInt p) (Padic p))).IsElliptic]

lemma lies (m : (W.map ι).IsMinimal ℤ_[p]) (u : sm W ⟶ N)
    (e : N.bc ι ≅ grp (W.map ι))
    (h : u.bc ι ≫ e.hom = (upgrade (W.map ι)).hom) : Function.Bijective u.lie := by
  have c (v : (sm W).Lie) :
      (upgrade (W.map ι)).hom.lie ((sm W).lieBaseChange ι v) =
      e.hom.lie (N.lieBaseChange ι (u.lie v)) := by
    rw [← u.lie_baseChange]
    exact congrArg (fun f : (sm W).bc ι ⟶ grp _ => f.lie ((sm W).lieBaseChange ι v)) h.symm
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  constructor
  · intro v w h
    apply (sm W).lieBaseChange_injective ι inj
    apply (GS.lieEquiv (upgrade (W.map ι))).injective
    rw [GS.lieEquiv_apply,GS.lieEquiv_apply,c,c,h]
  · intro v
    obtain ⟨r,hr⟩ := no_faster _ m e v
    refine ⟨r • ds W,N.lieBaseChange_injective ι inj ?_⟩
    apply (GS.lieEquiv e).injective
    rw [GS.lieEquiv_apply,GS.lieEquiv_apply,← c,
      LinearMap.map_smulₛₗ,ds_bc]
    change (upgrade (W.map ι)).hom.lie (ι r • ds (W.map ι)) = _
    rw [map_smul]
    rw [up_ds]
    exact hr

lemma wing (m : (W.map ι).IsMinimal ℤ_[p]) (u : sm W ⟶ N)
    (e : N.bc ι ≅ grp (W.map ι))
    (h : u.bc ι ≫ e.hom = (upgrade (W.map ι)).hom) :
    IsOpenImmersion u.scheme.left := by
  have : Mono (u.bc ι ≫ e.hom) := by rw [h]; infer_instance
  have := mono_of_mono (u.bc ι) e.hom
  exact open_of_lie (IsFractionRing.injective _ ℚ_[p]) u (lies m u e h)

variable {G : GS (Padic p)} {M : GroupModel (PadicInt p) G}

theorem lift_wing (m : (W.map ι).IsMinimal ℤ_[p]) (ner : M.IsNeron)
    (e : grp (W.map ι) ≅ G) :
    ∃ u : sm W ⟶ M.scheme, IsOpenImmersion u.scheme.left ∧
      u.bc ι ≫ M.generic = (upgrade (W.map ι)).hom ≫ e.hom := by
  obtain ⟨u,h⟩ := (ner.ump_gs (sm W) inferInstance).2
    ((upgrade (W.map ι)).hom ≫ e.hom)
  have := ner.iso
  have := ner.smooth
  refine ⟨u,wing m u (asIso M.generic ≪≫ e.symm) ?_,h⟩
  rw [Iso.trans_hom,asIso_hom,Iso.symm_hom,← Category.assoc]
  exact (congrArg (· ≫ e.inv) h).trans (by rw [Category.assoc,e.hom_inv_id]; exact Category.comp_id _)

theorem lattice (m : (W.map ι).IsMinimal ℤ_[p])
    {M : GroupModel ℤ_[p] (grp (W.map ι))} (ner : M.IsNeron) (a : ℚ_[p]) :
    a • dg (W.map ι) ∈ M.lie.range ↔ ‖a‖ ≤ 1 := by
  have := ner.iso
  have := ner.smooth
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨c,hc⟩ := no_faster _ m (asIso M.generic) v
    have eq : ι c = a := smul_left_injective ℚ_[p] (dg_ne _) (hc.trans h)
    exact eq ▸ c.prop
  · intro ha
    obtain ⟨u,_,h⟩ := lift_wing m ner (Iso.refl _)
    rw [Iso.refl_hom,Category.comp_id] at h
    have w := congrArg (fun f : (sm W).bc ι ⟶ grp _ => f.lie ((sm W).lieBaseChange ι (ds W))) h
    have b : M.lie (u.lie (ds W)) = dg (W.map ι) := by
      change M.generic.lie (M.scheme.lieBaseChange ι _) = _
      rw [← u.lie_baseChange]
      refine w.trans ?_
      simp only [ds_bc]
      exact up_ds _
    let c : ℤ_[p] := ⟨a,ha⟩
    refine ⟨c • u.lie (ds W), ?_⟩
    rw [map_smul,b, ← IsScalarTower.algebraMap_smul ℚ_[p]]
    rfl

lemma neutral_wing [N.FiniteType] {V : WeierstrassCurve ℤ_[p]} {u : sm V ⟶ N}
    [IsOpenImmersion u.scheme.left] {k : Type} [Field k] (j : ℤ_[p] →+* k) :
    ∃ e : sm (V.map j) ≅ (N.bc j).neutral, e.hom ≫ (N.bc j).neutralι = u.bc j := by
  have : IsOpenImmersion (u.bc j).scheme.left :=
    GS.prop_bc (@IsOpenImmersion) u inferInstance j
  exact onto_neutral (u.bc j)

theorem reduction_neutral [M.scheme.FiniteType] (m : (W.map ι).IsMinimal ℤ_[p])
    (ner : M.IsNeron) (e : grp (W.map ι) ≅ G)
    {k : Type} [Field k] (j : ℤ_[p] →+* k) :
    Nonempty (sm (W.map j) ≅ (M.scheme.bc j).neutral) := by
  have := ner.smooth
  obtain ⟨u,hu,_⟩ := lift_wing m ner e
  exact ⟨(neutral_wing (u := u) j).choose⟩


/-- Generic-fiber identification of a smooth integral point. -/
@[expose] def realize : (sm W).pts ℤ_[p] →+ (grp (W.map ι)).pts ℚ_[p] :=
  ((upgrade (W.map ι)).hom.onPts ℚ_[p]).comp ((sm W).map ι rfl)

theorem range_reduction (m : (W.map ι).IsMinimal ℤ_[p])
    {M : GroupModel ℤ_[p] (grp (W.map ι))} (ner : M.IsNeron) [M.scheme.FiniteType]
    {k : Type} [Field k] (j : ℤ_[p] →+* k) [IsLocalHom j] (y : M.scheme.pts ℤ_[p]) :
    M.points y ∈ realize.range ↔
      M.scheme.map j rfl y ∈ ((M.scheme.bc j).neutralι.onPts k).range := by
  have := ner.smooth
  obtain ⟨u,hu,h⟩ := lift_wing m ner (Iso.refl _)
  rw [Iso.refl_hom,Category.comp_id] at h
  have maps (x) : M.points (u.onPts _ x) = realize x := by
    change M.generic.app (.id _) (M.scheme.map ι rfl (u.app _ x)) = _
    rw [← u.naturality]
    exact congrArg (fun f : (sm W).bc ι ⟶ grp _ => f.app (.id _) ((sm W).map ι rfl x)) h
  obtain ⟨e,he⟩ := neutral_wing (u := u) j
  refine Iff.trans ?_ (range_iff u j e he y)
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,ner.bijective_points.1 ((maps x).trans hx)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,(maps x).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
