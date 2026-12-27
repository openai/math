module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FullSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section
open _root_.CategoryTheory CategoryTheory Limits Category
namespace BSD.P4.Rect
open SharedCat P3.Stars

universe v
variable {C : Type*} [Category.{v} C] [Abelian C]

namespace Gem
abbrev PP (C : Type*) [Category.{v} C] := Pro (Pro C)
abbrev PPP (C : Type*) [Category.{v} C] := Pro (PP C)

abbrev up : PP C ⥤ PPP C := Pro.const
abbrev S : PP C ⥤ PPP C := Pro.map Pro.const
abbrev T : PP C ⥤ PPP C := Pro.map (Pro.map Pro.const)
abbrev μ : @up C _ ⟶ S := Pro.dup
abbrev η : @S C _ ⟶ T := Pro.mapNatTrans Pro.dup
abbrev embed : PP C ⥤ PIP C := Pro.map Ind.yoneda

omit [Abelian C] in
lemma isIso_of_const {D : Type*} [Category* D] {F G : Pro C ⥤ D}
    [PreservesCofilteredLimitsOfSize.{v, v} F] [PreservesCofilteredLimitsOfSize.{v, v} G]
    (θ : F ⟶ G) (h : ∀ Y, IsIso (θ.app (Pro.const.obj Y))) : IsIso θ := by
  have : ∀ Y, IsIso ((Functor.whiskerLeft Pro.const θ).app Y) := h
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft Pro.const θ)
  let e := Pro.liftNatIso (H := F) (K := G) (asIso (Functor.whiskerLeft Pro.const θ))
  have : θ = e.hom := Pro.natTrans_ext fun _ => by simp [e]
  rw [this]
  infer_instance

abbrev flat : PPP C ⥤ PP C := Pro.extension (𝟭 (PP C))
def upFlat : up ⋙ flat ≅ 𝟭 (PP C) := Pro.constCompExtensionIso _

omit [Abelian C] in
lemma flatIso : IsIso (Functor.whiskerRight μ (flat (C := C))) := by
  let θ := (upFlat (C := C)).inv ≫ Functor.whiskerRight μ flat
  have : IsIso θ := by
    apply isIso_of_const
    intro Y
    change IsIso (((upFlat).symm.app (Pro.const.obj Y)).hom ≫
        flat.map (Pro.dup.app (Pro.const.obj Y)))
    infer_instance
  exact IsIso.of_isIso_comp_left (upFlat (C := C)).inv _

def sFlat : S ⋙ flat ≅ 𝟭 (PP C) :=
  letI := flatIso (C := C)
  (asIso (Functor.whiskerRight μ flat)).symm ≪≫ upFlat

omit [Abelian C] in
lemma μ_flat (X : PP C) : IsIso (flat.map (μ.app X)) := by
  have := flatIso (C := C)
  exact inferInstanceAs (IsIso ((Functor.whiskerRight μ flat).app X))

lemma flat_cont : PreservesLimitsOfSize.{0, 0} (flat (C := C)) :=
  letI := preservesLimits_of_finite_and_cofiltered.{v} (flat (C := C))
  preservesLimitsOfSize_shrink.{0, v, 0, v} _

/-- Arrow condition expressing the full-stage duplication comparison. -/
def Diamond {a b : PP C} (f : a ⟶ b) : Prop :=
  IsSES (μ.app a ≫ S.map f) (η.app b)

lemma push_inr {a b z : C} (s : BinSum z a) (t : BinSum z b) (f : a ⟶ b) :
    IsPushout s.inr f (s.map t (𝟙 _) f) t.inr :=
  push_of_SES (bin_right_ses s) (bin_right_ses t)
    (s.inr_map ..) (by rw [s.map_fst, comp_id])

lemma ses_inr {a b c z w : C} (s : BinSum z b) (t : BinSum w c) {f : a ⟶ b} {g : b ⟶ c}
    (h : IsSES f g) (i : z ⟶ w) [IsIso i] :
    IsSES (f ≫ s.inr) (s.map t i g) := by
  have := (bin_right_ses s).mono
  have := h.mono
  have := h.epi
  refine ⟨?_, inferInstance, ⟨?_⟩⟩
  · have eq : (f ≫ s.inr) ≫ s.map t i g = 0 := by rw [assoc, s.inr_map, h.zero_assoc, zero_comp]
    refine .of_isKernel eq (KernelFork.IsLimit.ofι' _ _ ?_)
    intro d m hm
    have v : m ≫ s.fst = 0 := by
      rw [← cancel_mono i, assoc, ← s.map_fst t i g, ← assoc, hm, zero_comp, zero_comp]
    have u : (m ≫ s.snd) ≫ g = 0 := by rw [assoc, ← s.map_snd t i g, ← assoc, hm, zero_comp]
    refine ⟨h.lift _ u, ?_⟩
    rw [h.lift_f_assoc, assoc]
    exact s.hom_ext (by simp [v]) (by simp)
  · intro d l r eq
    refine t.hom_ext' ?_ ?_
    · rw [← cancel_epi i, ← s.inl_map_assoc t i g, ← s.inl_map_assoc t i g, eq]
    · rw [← cancel_epi g, ← s.inr_map_assoc t i g, ← s.inr_map_assoc t i g, eq]

lemma Diamond.adjoin {a b z : PP C} (s : BinSum z b) {f : a ⟶ b} (d : Diamond f)
    (e : IsIso (η.app z)) : Diamond (f ≫ s.inr) := by
  unfold Diamond
  rw [s.image_naturality, Functor.map_comp, ← assoc]
  exact ses_inr (s.image S) (s.image T) d _

omit [Abelian C] in
lemma η_finite (X : C) : IsIso (η.app (Pro.const.obj (Pro.const.obj X))) := by
  unfold η
  rw [Pro.mapNatTrans_const]
  infer_instance

lemma of_dup {X : Pro C} {Y : PP C} {f : Y ⟶ Pro.const.obj X}
    (h : IsSES f (Pro.dup.app X)) : Diamond f := by
  change IsSES _ ((Pro.mapNatTrans Pro.dup).app _)
  rw [Pro.mapNatTrans_const]
  refine (h.map up).of_iso (.refl _) (Pro.mapConstIso _ _).symm (Pro.mapConstIso _ _).symm ?_ ?_
  · rw [Iso.refl_hom, id_comp]
    exact Pro.dup_map f
  · rw [Iso.symm_hom, Iso.inv_hom_id_assoc]
    rfl

open Opposite Panel

/-- Diamond for short stars follows by comparing the filtration
kernel with all finite truncations. -/
lemma short_tail (P : Panel C) (a : ℝ) :
    Diamond ((limit.cone (P.hat.down ⋙ Pro.const)).π.app (op a)) := by
  let c := limit.cone (P.hat.down ⋙ Pro.const)
  let i := c.π.app (op a)
  let d := isLimitOfPreserves (Pro.map Pro.const) (P.hatLim a)
  have m : Mono i := P.hat.down_mono _ (limit.isLimit _) a
  refine of_dup ⟨?_, m, ?_⟩
  · have z : i ≫ Pro.dup.app _ = 0 := d.hom_ext fun b => by
      change (i ≫ _) ≫ (Pro.map Pro.const).map (P.hat.tip a b.unop) = _
      erw [assoc, Pro.dup_map, ← assoc, zero_comp]
      rw [show i ≫ Pro.const.map (P.hat.tip a b.unop) = 0 from P.hat.down_get _ c le_rfl, zero_comp]
    refine .of_isKernel z (KernelFork.IsLimit.ofι' _ _ ?_)
    intro w f e
    have h (b) : f ≫ Pro.const.map (P.hat.tip a b) = 0 := by
      rw [← cancel_mono (Pro.mapConstIso Pro.const _).inv, assoc, ← Pro.dup_map,
        ← assoc, e, zero_comp, zero_comp]
    let k := P.hat.downCone Pro.const f h
    refine ⟨limit.lift _ k, (limit.lift_π ..).trans ?_⟩
    change f ≫ Pro.const.map (P.hat.jump a a) = _
    erw [Roll.jump_self, CategoryTheory.Functor.map_id, comp_id]
  · refine epi_to_limit d _ fun b => ?_
    change Epi (_ ≫ (Pro.map Pro.const).map (P.hat.tip a b.unop))
    have : Epi (P.hat.tip a b.unop) := epi_of_epi_fac (P.hat.put_get_id _)
    rw [Pro.dup_map]
    infer_instance

lemma lim {J : Type} [SmallCategory J] {U V : J ⥤ PP C} (f : U ⟶ V)
    (hf : ∀ j, Diamond (f.app j)) [PreservesLimit U up]
    (h : ∀ {a : U ⋙ up ⟶ V ⋙ S} {b : V ⋙ S ⟶ V ⋙ T},
      IsSES a b → IsSES (limMap a) (limMap b)) :
    Diamond (limMap f) := by
  let a := Functor.whiskerLeft U μ ≫ Functor.whiskerRight f S
  let b := Functor.whiskerLeft V η
  refine (h (a := a) (b := b) (.of_app hf)).of_iso (preservesLimitIso up U).symm
    (preservesLimitIso S V).symm (preservesLimitIso T V).symm ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq]
    rw [← assoc, Iso.eq_comp_inv]
    refine limit.hom_ext fun j => ?_
    rw [assoc, preservesLimitIso_hom_π, assoc, assoc, limMap_π, preservesLimitIso_hom_π_assoc]
    change _ = _ ≫ μ.app _ ≫ S.map (f.app j)
    rw [← Functor.map_comp, limMap_π, Functor.map_comp, μ.naturality_assoc]
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv]
    refine limit.hom_ext fun j => ?_
    rw [assoc, preservesLimitIso_hom_π, assoc, limMap_π, preservesLimitIso_hom_π_assoc]
    exact (η.naturality _).symm

end Gem

/-!
## The two comparisons on Full

We're aiming for `Theatre`: that Full has a model in PP and the kernel
of its inner duplication in PPP is the completed germ limit `dust`.
Here set it up and derive the cohomological comparison to panes from
it. `reveal` and `curtainCall`: Full → panes agrees with the canonical
comparison to the flattening (duplication followed by flattening).
`applause`: via this identification and LES for *duplication*,
it gives cohomology isos in range.

The actual construction of `Theatre` will be via observation stages
to prove the kernel description, further on.
-/

variable {p : Cfg} {X : Raw p C}

namespace Valid
open Gem Tail
variable (x : Valid X)

lemma γplus_tests : StarTests X x.γplus := by
  have t (q : Spot p) :=
    (((StarTests.pointwise (S := x.hatMove.descending q)
      (fun _ => x.hat_stripe_tests _ _)).post Sys.q).post Sys.run).iso (x.γisoSpot q)
  exact .of_fixed (fun i => t (p.fixed i))

def Γplus : FaceLimit x.γplus :=
  .chosen p.stage.domain x.γplus_tests.toSubdivision

def ΓplusIso : x.Γplus.diagram ⋙ embed ≅ x.Γ.diagram :=
  (x.Γplus.post embed).mapIso x.Γ x.γplusIso

def dust : FaceLimit (x.γplus ⋙ up) :=
  .chosen p.stage.domain (x.γplus_tests.post up).toSubdivision

def spray : x.dust.diagram ⟶ x.Γplus.diagram ⋙ S :=
  x.dust.map (x.Γplus.post S) (Functor.whiskerLeft _ μ)

@[reassoc] lemma spray_proj {i} (s) (h : i ⊆ _) :
    x.spray.app i ≫ S.map (x.Γplus.proj s h) = x.dust.proj s h ≫ μ.app _ :=
  x.dust.map_app_proj (x.Γplus.post S) (Functor.whiskerLeft _ μ) _ _ _

lemma spray_flat (i) : IsIso (flat.map (x.spray.app i)) := by
  have := flat_cont (C := C)
  let A := x.dust.post flat
  let B := (x.Γplus.post S).post flat
  let f := Functor.whiskerRight (Functor.whiskerLeft x.γplus μ) flat
  have : ∀ i, IsIso (f.app i) := fun _ => μ_flat _
  have := NatIso.isIso_of_isIso_app f
  have eq : ((A.mapIso B (asIso f)).app i).hom = flat.map (x.spray.app i) := by
    refine B.hom_ext fun s h => ?_
    refine (A.map_app_proj B f i s _).trans ?_
    change flat.map (x.dust.proj s _) ≫ flat.map (μ.app _) =
      _ ≫ flat.map (S.map (x.Γplus.proj s _))
    rw [← flat.map_comp, ← flat.map_comp, x.spray_proj]
  rw [← eq]
  infer_instance

lemma dust_cofaces {r A} (s : StableOn X r A) : Sharp.Cofaces x.dust.diagram A :=
  cofaces_limit x.dust (x.γplus_tests.post up).toSubdivision
    ((x.γplus_tests.post up).stable s)

/-- Vanishing of the discrepancy candidate, *before* flattening. -/
lemma dust_vanish {r} {J : Finset ℝ} (s : StableOn X r ↑J)
    (n : ℤ) (hn : n+1 ≤ J.card) :
    ((co J).obj x.dust.diagram).ExactAt n := by
  have test := x.γplus_tests.post up
  have st := test.stable s
  let R := FaceLimit.chosen st.stage.domain st.regular.subdiv
  have := block_iso x.dust J R test.toSubdivision (le_refl (J : Set ℝ))
  have e : ((co J).obj R.diagram).ExactAt n :=
    Filtered.vanishing (x.γBasic J) (x.γInsert J s) (x.γSpeed J)
      (p.patch_stage J) J le_rfl up (Iso.refl _) R 0 n (by omega)
  exact e.of_iso
    (asIso ((co J).map (x.dust.reduceHom (p.patch_ok J) R))).symm

variable [fl : Flooring p]

/-- PP model plus the crucial presentation of the kernel of
duplication: the germ limit `dust` in PPP. -/
structure Theatre where
  play : Finset ℝ ⥤ PP C
  model : play ⋙ embed ≅ x.F
  actor : x.Γplus.diagram ⟶ play
  link : Functor.whiskerRight actor embed ≫ model.hom = x.ΓplusIso.hom ≫ x.ΓF
  effect : IsSES (x.spray ≫ Functor.whiskerRight actor S) (Functor.whiskerLeft play η)

namespace Theatre
variable {x}

open CategoryTheory.Functor

abbrev see : PPP C ⥤ PIP C := flat ⋙ embed
abbrev down : PP C ⥤ Pro C := Pro.extension (𝟭 (Pro C))
abbrev out : Pro C ⥤ PP C := Pro.map Pro.const

def tFlat : T ⋙ flat ≅ down ⋙ (out (C := C)) :=
  Pro.liftNatIso (
    isoWhiskerRight (Pro.constCompMapIso out) flat ≪≫
    isoWhiskerLeft out upFlat ≪≫
    isoWhiskerRight (Pro.constCompExtensionIso (𝟭 _)).symm out)

abbrev s (U : Finset ℝ ⥤ PP C) :
    (U ⋙ S) ⋙ see ≅ U ⋙ embed :=
  isoWhiskerLeft U (isoWhiskerRight sFlat embed)

abbrev t (U : Finset ℝ ⥤ PP C) :
    (U ⋙ T) ⋙ see ≅ (U ⋙ down) ⋙ (out ⋙ embed) :=
  isoWhiskerLeft U (isoWhiskerRight tFlat embed)

omit [Abelian C] in
lemma s_nat {U V : Finset ℝ ⥤ PP C} (f : U ⟶ V) :
    whiskerRight (whiskerRight f S) see ≫ (s V).hom = (s U).hom ≫ whiskerRight f embed := by
  ext1
  funext i
  exact (isoWhiskerRight sFlat embed).hom.naturality (f.app i)

abbrev ribbon : x.dust.diagram ⋙ see ≅ x.Γ.diagram :=
  let f := whiskerRight x.spray see
  haveI : ∀ i, IsIso (f.app i) := fun i => by
    have := x.spray_flat i
    exact embed.map_isIso _
  letI := NatIso.isIso_of_isIso_app f
  asIso f ≪≫ s _ ≪≫ x.ΓplusIso

variable (w : Theatre x)

abbrev cloak := s w.play ≪≫ w.model

/-- The map to the flattening, still placed in PIP. -/
def curtain : x.F ⟶ (w.play ⋙ down) ⋙ (out ⋙ embed) :=
  w.cloak.inv ≫ whiskerRight (whiskerLeft w.play η) see ≫ (t _).hom

lemma curtain_ses : IsSES x.ΓF w.curtain := by
  refine (IsSES.of_app (i := whiskerRight (x.spray ≫ whiskerRight w.actor S) see)
    (p := whiskerRight (whiskerLeft w.play η) see)
    (fun i => (w.effect.app i).map see)).of_iso ribbon w.cloak (t _) ?_ ?_
  · change (_ ≫ (s _).hom ≫ x.ΓplusIso.hom) ≫ _ = _ ≫ (s _).hom ≫ _
    rw [assoc, assoc, ← w.link, ← assoc _ _ w.model.hom, ← s_nat,
      whiskerRight_comp, assoc, assoc]
    rfl
  · rw [curtain, Iso.hom_inv_id_assoc]

/-- The flattened Full is indeed the pane system (under the fully
faithful embedding placing the pro level out front). -/
def curtainCall : (w.play ⋙ down) ⋙ (out ⋙ embed) ≅ x.A where
  hom := w.curtain_ses.desc _ x.Γ_F_A.zero
  inv := x.Γ_F_A.desc _ w.curtain_ses.zero
  hom_inv_id := by
    have := w.curtain_ses.epi
    rw [← cancel_epi w.curtain, w.curtain_ses.g_desc_assoc,
      x.Γ_F_A.g_desc, comp_id]
  inv_hom_id := by
    have := x.Γ_F_A.epi
    rw [← cancel_epi x.FA, x.Γ_F_A.g_desc_assoc,
      w.curtain_ses.g_desc, comp_id]

abbrev salute := (t _) ≪≫ w.curtainCall

lemma reveal :
    w.cloak.hom ≫ x.FA = whiskerRight (whiskerLeft w.play η) see ≫ w.salute.hom := by
  have e : w.curtain ≫ w.curtainCall.hom = x.FA := w.curtain_ses.g_desc _ _
  rw [← e, curtain, assoc, Iso.hom_inv_id_assoc, assoc]
  rfl

open _root_.HomologicalComplex HomologicalComplex

section
variable {D : Type*} [Category* D] [Abelian D] {q : Prop}

/-- A degree-endpoint test to transfer through flattening. -/
abbrev Aim (q : Prop) {U V : D} (f : U ⟶ V) : Prop :=
  Mono f ∧ (q → Epi f)

variable {U V W X : D} {f : U ⟶ V}
omit [Abelian D] in
lemma Aim.bend (h : Aim q f) {g : W ⟶ X} (a : U ≅ W) (b : V ≅ X)
    (e : f ≫ b.hom = a.hom ≫ g) : Aim q g := by
  rw [show g = a.inv ≫ f ≫ b.hom by rw [e, Iso.inv_hom_id_assoc]]
  have := h.1
  exact ⟨inferInstance, fun hr => by have := h.2 hr; infer_instance⟩

lemma Aim.send (h : Aim q f) {E : Type*} [Category* E] [Abelian E] (F : D ⥤ E)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : Aim q (F.map f) :=
  have := h.1
  ⟨inferInstance, fun hr => by have := h.2 hr; infer_instance⟩
end

section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} [Preorder ι] [Finite ι] (c : Cell ι) (j : ι ⥤ Finset ℝ)

abbrev islands {D : Type*} [Category* D] [Abelian D] :=
  (whiskeringLeft _ _ D).obj j ⋙ c.cochainFunctor

abbrev starH (n : ℤ) {D : Type*} [Category* D] [Abelian D] :=
  islands c j ⋙ homologyFunctor D _ n

lemma Aim.travel {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E] {q n}
    {U V : Finset ℝ ⥤ D} {f : U ⟶ V} (h : Aim q ((starH c j n).map f))
    (F : D ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Aim q ((starH c j n).map (whiskerRight f F)) := by
  let g := (islands c j).map f
  have k : Aim q (homologyMap ((F.mapHomologicalComplex _).map g) n) :=
    (h.send F).bend (mapHomologyIso _ F n).symm (mapHomologyIso _ F n).symm
      (mapHomologyIso_inv_naturality _ _ g)
  refine k.bend ((homologyFunctor _ _ n).mapIso (c.cochainIso F _))
    ((homologyFunctor _ _ n).mapIso (c.cochainIso F _)) ?_
  exact (map_commSq (homologyFunctor _ _ n) ⟨c.cochainComparison_naturality F (whiskerLeft j f)⟩).w

include w in
lemma applause (n : ℤ) (h : ((islands c j).obj x.dust.diagram).ExactAt n) :
    Aim (((islands c j).obj x.dust.diagram).ExactAt (n+1)) ((starH c j n).map x.FA) := by
  have cmp : Aim (((islands c j).obj x.dust.diagram).ExactAt (n+1))
      ((starH c j n).map (whiskerLeft w.play η)) := by
    let a := w.effect.map (islands c j)
    exact ⟨(a.exact₂ n).mono_iff.mpr (h.isZero_homology.eq_of_src ..),
      fun h' => (a.exact₃ n).epi_iff.mpr (h'.isZero_homology.eq_of_tgt ..)⟩
  refine (cmp.travel c j see).bend ((starH c j n).mapIso w.cloak)
    ((starH c j n).mapIso w.salute) ?_
  exact (map_commSq (starH c j n) ⟨w.reveal.symm⟩).w

end

variable {J : Finset ℝ} {r : Rate p}
include w

lemma FA_mono (s : StableOn X r ↑J) (n : ℤ) (hn : n+1 ≤ J.card) :
    Mono ((coH J n).map x.FA) :=
  (w.applause ((simplex J).offset 0) (faceIncl J) n (x.dust_vanish s n hn)).1

lemma FA_iso (s : StableOn X r ↑J) (n : ℤ) (hn : n+2 ≤ J.card) :
    IsIso ((coH J n).map x.FA) := by
  have := w.FA_mono s n (by omega)
  have : Epi ((coH J n).map x.FA) :=
    (w.applause ((simplex J).offset 0) (faceIncl J) n (x.dust_vanish s n (by omega))).2
      (x.dust_vanish s _ (by omega))
  exact isIso_of_mono_of_epi _

lemma F_cofaces {A : Set ℝ} (s : StableOn X r A) (u : Sharp.Cofaces x.A A) :
    Sharp.Cofaces x.F A := by
  intro D J nd dj hD hJ n hn
  have m := (w.applause (cubeFr J) (Sharp.attachTo D J) n
    (x.dust_cofaces s D J nd dj hD hJ n hn)).1
  have z : IsZero ((starH (cubeFr J) (Sharp.attachTo D J) n).obj x.A) :=
    (u D J nd dj hD hJ n hn).isZero_homology
  have e := z.of_mono ((starH (cubeFr J) _ n).map x.FA)
  exact (exactAt_iff_isZero_homology ..).mpr e

end Theatre
end Valid

end BSD.P4.Rect

end
end

end OAI.NumberTheory.BirchSwinnertonDyer
