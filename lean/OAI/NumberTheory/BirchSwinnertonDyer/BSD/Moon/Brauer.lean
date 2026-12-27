module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rectify
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Pieces
public import Mathlib.AlgebraicGeometry.FunctionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RightImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Vanishing

/-!
# Brauer vanishing for integral curves

For an integral scheme of dimension at most one and of finite
type over a countable algebraically closed field, `brauer` proves
that H² of the unit sheaf vanishes. Restriction to the generic
point is injective in degree two, and Tsen’s theorem gives the
vanishing at the generic point.
-/

/-!
## Two local lemmas on units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Land
open CategoryTheory AlgebraicGeometry
variable {X Y Z W : Land}
lemma resUnit_monic (f : X ⟶ Y)
    (h : IsSchemeTheoreticallyDominant f.scm) :
    Function.Injective f.resUnit :=
  fun _ _ e => Units.ext (f.scm.app_injective ⊤ (congrArg Units.val e))

section
variable {P Q R S : Scheme.{0}}

private lemma local_lift (f : P ⟶ Q) (hf : IsPreimmersion f)
    (u : Γ(P, ⊤)ˣ) (x : P) :
    ∃ (V : Q.Opens) (_ : f x ∈ V) (v : Γ(Q, V)ˣ),
      f.app V v = P.presheaf.map (homOfLE le_top).op u := by
  obtain ⟨g,hg⟩ := f.stalkMap_surjective x (P.presheaf.germ ⊤ x trivial u)
  have gu : IsUnit g :=
    (isUnit_map_iff (f.stalkMap x).hom g).mp (by rw [hg]; exact u.isUnit.map (P.presheaf.germ ⊤ x trivial).hom)
  obtain ⟨W,hW,a,rfl⟩ := Q.presheaf.exists_germ_eq g
  obtain ⟨U,hU,i,j,e⟩ := P.presheaf.germ_eq (U := f ⁻¹ᵁ W) (V := ⊤) x hW trivial (f.app W a) (u : Γ(P,⊤))
    (by rw [←hg]; exact ConcreteCategory.congr_hom (f.germ_stalkMap W x hW).symm _)
  obtain ⟨S,hS,w⟩ := f.isEmbedding.isOpen_iff.mp U.isOpen
  let V : Q.Opens := Q.basicOpen a ⊓ ⟨S,hS⟩
  have l : V ≤ Q.basicOpen a := inf_le_left
  have hV : f x ∈ V := ⟨(Q.mem_basicOpen a _ hW).mpr gu, show x ∈ f ⁻¹' S from w.symm ▸ hU⟩
  have k : f ⁻¹ᵁ V ≤ U := fun _ hz => Set.ext_iff.mp w _ |>.mp hz.2
  let r : V ⟶ W := homOfLE l ≫ homOfLE (Q.basicOpen_le a)
  have ia : IsUnit (Q.presheaf.map r.op a) := by
    unfold r
    rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
    exact (Q.toRingedSpace.isUnit_res_basicOpen a).map (Q.presheaf.map (homOfLE l).op).hom
  refine ⟨V,hV,ia.unit,?_⟩
  rw [IsUnit.unit_spec, ← ConcreteCategory.comp_apply,f.naturality,
    ConcreteCategory.comp_apply]
  let p := homOfLE k
  change P.presheaf.map (p ≫ i).op _ = P.presheaf.map (p ≫ j).op _
  rw [op_comp,op_comp,Functor.map_comp,Functor.map_comp,
    ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,e]

private lemma app_top (f : P ⟶ Q) : f.appLE ⊤ ⊤ le_rfl = f.appTop := by
  simp [Scheme.Hom.appLE]

private lemma via (f : P ⟶ Q) (g : S ⟶ Q) {V : Q.Opens} (hg : ⊤ ≤ g ⁻¹ᵁ V)
    {u : Γ(P, ⊤)} {v : Γ(Q, V)}
    (e : f.app V v = P.presheaf.map (homOfLE le_top).op u)
    (a : R ⟶ P) (b : R ⟶ S) (w : a ≫ f = b ≫ g) :
    a.appTop u = b.appTop (g.appLE V ⊤ hg v) := by
  have l : ⊤ ≤ (a ≫ f) ⁻¹ᵁ V := by
    rw [w]; exact fun _ _ => hg trivial
  calc
    _ = (a ≫ f).appLE V ⊤ l v := by
      rw [Scheme.Hom.comp_appLE,ConcreteCategory.comp_apply,e,← ConcreteCategory.comp_apply,
        Scheme.Hom.map_appLE, app_top]
    _ = _ := by
      rw [← app_top b,← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
      congr 3

end

lemma lift_unit (f : X ⟶ Y) (hf : IsPreimmersion f.scm)
    (u : X.Secˣ) (x : X.Pt) :
    ∃ (Z : Land) (g : Z ⟶ Y), Op g ∧ f x ∈ Set.range g ∧ ∃ v : Z.Secˣ,
      ∀ ⦃W⦄ (a : W ⟶ X) (b : W ⟶ Z), a ≫ f = b ≫ g →
        a.resUnit u = b.resUnit v := by
  obtain ⟨V,h,v,e⟩ := local_lift f.scm hf u x.top
  have l : ⊤ ≤ (Y.ι V).scm ⁻¹ᵁ V := by simp
  refine ⟨_,_,Y.op_ι V,?_, Units.map ((Y.ι V).scm.appLE _ _ l).hom.toMonoidHom v,
    fun _ a b w => Units.ext (via _ _ l e a.scm b.scm (by rw [← comp_scm,w,comp_scm]))⟩
  simpa

end Land
end BSD.Moon

/-!
## Direct image of units
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate
variable {X Y T W : Land} {f : Y ⟶ X} {b : T ⟶ X} {a : W ⟶ Y} {g : W ⟶ T}

/-- Direct image on sections over a test. -/
def through (B : Box Y) (w : a ≫ f = g ≫ b) :
    (pull b (push f B)).sec.Hom (pull a B).sec :=
  ((closed_revPush f B).rp a).sec.comp (restrict _ g w.symm)

lemma through_def (B : Box Y) (w : a ≫ f = g ≫ b) (s) :
    through B w s = (revPush f B).send a (restrict (push f B) g w.symm s) := rfl

lemma through_bij (B : Box Y) (hb : Et b) (h : PB a g f b) :
    Function.Bijective (through B h.w) := by
  have e : (through B h.w : _ → _) = pushSections h hb B := by
    funext s; ext w
    rw [pushSections_apply, through_def, RawMap.send_apply]
    erw [restrict_apply]
  rw [e]; exact bijective_pushSections h hb B

lemma through_pushMap {B C : Box Y} (w : a ≫ f = g ≫ b)
    (u : B.raw C) (s) :
    through C w ((pushMap f u).send b s) = u.send a (through B w s) := by
  rw [through_def,through_def,← RawMap.send_restrict]
  exact sec.ext fun z => rev_pushMap_apply f u _ _

def diagonal (f : Y ⟶ X) : (Gm X).raw (push f (Gm Y)) :=
  (cartPush f (Gm Y)).lift (gmMap f)

lemma closed_diagonal (f : Y ⟶ X) : (diagonal f).Closed 0 :=
  (cartPush f (Gm Y)).closed_lift (closed_gmMap f)

lemma gmUnit_through (w : a ≫ f = g ≫ b) (s) :
    gmUnit a (through (Gm Y) w ((diagonal f).send b s)) =
      g.resUnit (gmUnit b s) := by
  rw [through_def,← RawMap.send_restrict]
  change gmUnit a (((revPush _ _).comp (rp f (diagonal f))).send a _) = _
  rw [diagonal, RawCart.fac,gmUnit_map,gmUnit_restrict]

open AlgebraicGeometry

lemma diagonal_monic (hf : IsSchemeTheoreticallyDominant f.scm) :
    (diagonal f).Monic := by
  have test {T} (b : T ⟶ X) (hb : Et b) :
      Function.Injective ((diagonal f).send b) := by
    obtain ⟨W,g,a,h⟩ := hb.ft.pb f
    have : Etale b.scm := hb
    intro s t e
    apply (gmUnit_bij hb).1
    apply resUnit_monic g (.of_isPullback h.flip.scm)
    rw [← gmUnit_through h.flip.w,← gmUnit_through h.flip.w,e]
  have m : ∀ x t, diagonal f x t = 0 → t = 0 := by
    apply (Gm X).realizeSec
    intro T b hb s
    apply ((diagonal f).send b s).glPull.sep
    intro _ k hk e z
    have l := test _ (hk.comp hb)
    have c : (pull b (Gm X)).res k s = 0 := l (by rw [map_zero]; exact sec.ext e)
    exact DFunLike.congr_fun c z
  exact fun x => (injective_iff_map_eq_zero _).mpr (m x)

lemma through_res {T' W'} (B : Box Y) (w : a ≫ f = g ≫ b)
    {i : W' ⟶ W} {j : W' ⟶ T'} {k : T' ⟶ T} (w' : i ≫ g = j ≫ k) (s) :
    through B (a := i ≫ a) (g := j) (b := k ≫ b)
        (by rw [Category.assoc,w,← Category.assoc,w',Category.assoc])
        ((pull b (push f B)).res k s) =
      (pull a B).res i (through B w s) := by
  rw [through_def,through_def]
  let A := push f B
  have e : (j ≫ k) ≫ b = (i ≫ a) ≫ f := by rw [← w',Category.assoc,←w,Category.assoc]
  change _ = (revPush f B).send (i ≫ a) (A.restrict i rfl (A.restrict g w.symm s))
  change (revPush f B).send (i ≫ a) (A.restrict j (f := k ≫ b) (g := (i ≫ a) ≫ f) e (A.restrict k rfl s)) = _
  rw [restrict_comp,restrict_comp]
  apply congrArg
  have tr (l l' : W' ⟶ T) (el : l ≫ b = (i ≫ a) ≫ f) (el' : l' ≫ b = (i ≫ a) ≫ f)
      (eq : l = l') : A.restrict l el s = A.restrict l' el' s := by cases eq; rfl
  exact tr _ _ _ _ w'.symm

lemma diagonal_surjective (hf : IsPreimmersion f.scm)
    (x : X.Pt) (hx : x ∈ Set.range f) :
    Function.Surjective (diagonal f x) := by
  intro t
  revert hx; revert t; revert x
  apply (push f (Gm Y)).realizeSec
  intro T b hb s z hz
  obtain ⟨W,g,a,h⟩ := hb.ft.pb f
  obtain ⟨w,rfl⟩ := (h.flip.mem_range z).mpr hz
  have hg : IsPreimmersion g.scm := MorphismProperty.of_isPullback h.flip.scm hf
  obtain ⟨D,k,hk,⟨d,hd⟩,v,e⟩ := lift_unit g hg
    (gmUnit a (through (Gm Y) h.flip.w s)) w
  obtain ⟨_,j,i,m⟩ := hk.et.ft.pb g
  have p := m.flip.paste_horiz h.flip
  obtain ⟨t,rfl⟩ := (gmUnit_bij (hk.et.comp hb)).2 v
  have r : (diagonal f).send (k ≫ b) t = (pull b (push f (Gm Y))).res k s := by
    apply (through_bij _ (hk.et.comp hb) p).1
    apply (gmUnit_bij ((hk.et.comp hb).bc p.flip)).1
    rw [gmUnit_through,through_res _ h.flip.w m.flip.w,gmUnit_res]
    exact (e _ _ m.flip.w).symm
  rw [← hd]
  exact ⟨_,DFunLike.congr_fun r d⟩

end Box.Kummer
end BSD.Moon

/-!
## Leray edge in degree two
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate

variable {X Y : Land} (f : Y ⟶ X) {B C : Box Y}

lemma test_cycle (A : Box X) (i : ℤ) (P : ∀ x, A.stalk x → Prop)
    (k : ∀ {T} (b : T ⟶ X), Et b → ∀ s, (pull b A).sec.Deg i s →
      (pull b A).sec.Cycle s → ∀ y, P (b y) (s y)) :
    ∀ x t, (A.stalk x).Deg i t → (A.stalk x).Cycle t → P x t := by
  apply A.realizeSec
  intro T b hb s y d c
  rw [← d.eq]
  replace c : (A.stalk (b y)).Cycle ((A.stalk (b y)).part i (s y)) := c.part _
  let p := (pull b A).sec.part i s
  refine p.glPull.d.sep (fun z => P (b z) (p z)) ?_ y c
  intro _ l hl e
  exact k _ (hl.comp hb) ((pull b A).res l p) (((pull b A).res l).deg₀ (DG.deg_part ..)) (sec.ext e)

lemma push_zero (h : B.RawSingle 0) :
    ∀ x t, ((push f B.resolve).stalk x).Deg 0 t →
      ((push f B.resolve).stalk x).Cycle t →
      ∃ s, pushMap f B.embed x s = t := by
  apply test_cycle
  intro T b hb s d c y
  obtain ⟨_,_,a,w⟩ := hb.ft.pb f
  obtain ⟨t,e⟩ := h.exists_embed_sec a ((through _ w.flip.w).deg₀ d)
    ((through _ w.flip.w).cycle c)
  obtain ⟨t,rfl⟩ := (through_bij _ hb w.flip).2 t
  have r : (pushMap f B.embed).send b t = s :=
    (through_bij _ hb w.flip).1 (by rw [through_pushMap]; exact sec.ext e)
  exact ⟨_,DFunLike.congr_fun r y⟩

lemma push_one (g : ∀ {W} (a : W ⟶ Y), Et a → Gap (pull a B) 1) :
    ∀ x t, ((push f B.resolve).stalk x).Deg 1 t →
      ((push f B.resolve).stalk x).Cycle t →
      ((push f B.resolve).stalk x).Boundary t := by
  apply test_cycle
  intro T b hb s d c y
  obtain ⟨_,_,a,w⟩ := hb.ft.pb f
  have i : (pull a B.resolve).Inj := by
    exact B.inj_resolve.pull (hb.bc w)
  obtain ⟨t,e⟩ := ((g a (hb.bc w)).iso ((deg_dcl_embed B).pb a)).boundary i
    ((through _ w.flip.w).deg₀ d) ((through _ w.flip.w).cycle c)
  obtain ⟨t,rfl⟩ := (through_bij _ hb w.flip).2 t
  rw [DG.Hom.d_apply₀,(through_bij _ hb w.flip).1.eq_iff] at e
  exact ⟨_,DFunLike.congr_fun e y⟩

lemma push_gap (h : B.RawSingle 0)
    (g : ∀ {W} (a : W ⟶ Y), Et a → Gap (pull a B) 1) (k : Gap B 2) :
    Gap (push f B) 2 := by
  have v : Cart f (dcl (revPush f B.resolve)) := by
    exact (cartPush f _).cart B.inj_resolve
  have s := (B.closed_embed.pushMap f).ses_range (B.monic_embed.pushMap f)
  apply Gap.left s (gap_cart v (k.iso (deg_dcl_embed _)))
  apply gap_of_ge
  intro j hj x z d c
  obtain ⟨y,dy,rfl⟩ := (s.right.hom x).lift_deg₀ d (s.epic x _)
  by_cases l : j < 0
  · rw [h.ge.resolve.push f x l dy, map_zero]
    exact DG.boundary_zero _
  have cy : ((push f B.resolve).stalk x).Cycle y := by
    obtain ⟨a, -, e⟩ := (s.stalk x).exists_lift_d c
    have da := (s.left.hom x).deg_of₀ (s.monic x) (e.symm ▸ dy.d)
    rw [(h.push f).le x (by omega) da,map_zero] at e
    exact e.symm
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · rw [(s.stalk x).exact _ |>.mpr (push_zero f h x y dy cy)]
    exact DG.boundary_zero _
  · exact (s.right.hom x).boundary (push_one f g x y dy cy)

end Box.Kummer
end BSD.Moon

/-!
## Brauer vanishing for integral curves
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {X : Land} {K k : Type} [Field K] [Countable K]
  [Field k] [Countable k] [IsAlgClosed k]

lemma field_one {f : X ⟶ spec K} (h : Et f) :
    Gap (pull f (Gm (spec K))) 1 := by
  have d := closed_gmMap f
  have := (d.qi_of_bij (gmMap_bij h)).iso
  refine Gap.iso ?_ d.deg_dcl.inv₀
  intro t dt
  obtain ⟨p,rfl⟩ := hue_surj dt
  rw [pic_zero_of_et_field h p,map_zero]

omit [Countable k] in
lemma field_two [Algebra k K] (l : Algebra.trdeg k K ≤ 1) :
    Gap (Gm (spec K)) 2 := by
  intro z dz
  apply field_two_zero (single_Gm _) _ k l dz
  intro L _ _ _ _ _ f hf
  refine ⟨(AddEquiv.ofBijective _ (gmRead_bij hf)).trans
    (Units.mapEquiv (specEquiv L).toMulEquiv).toAdditive, ?_⟩
  intro g w s
  change specEquiv L (gmUnit f ((Gm _).restrict g w s) : (spec L).Sec) =
    specEquiv L (g.res ((specEquiv L).symm (specEquiv L (gmUnit f s : (spec L).Sec))))
  rw [RingEquiv.symm_apply_apply, gmUnit_restrict]
  rfl

open AlgebraicGeometry

variable [AlgebraicGeometry.IsIntegral X.scm]

private local instance : Countable X.scm.functionField :=
  inferInstanceAs (Countable (X.scm.presheaf.stalk (genericPoint X.scm)))

private def eta (X : Land) [AlgebraicGeometry.IsIntegral X.scm] :
    spec X.scm.functionField ⟶ X := arrow (X.scm.fromSpecStalk (genericPoint X.scm))

omit [AlgebraicGeometry.IsIntegral X.scm] in
private lemma lifts_stalk (x : X.Pt) {s : X.scm} (e : x.top = s) :
    ∃ a, a ≫ X.scm.fromSpecStalk s = x.scm := by
  subst s
  exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk x.scm⟩

private lemma eta_contains (x : X.Pt) (e : x.top = genericPoint X.scm) :
    x ∈ Set.range (eta X) := by
  obtain ⟨a,h⟩ := lifts_stalk x e
  let b : spec (Ω x.color) ⟶ spec X.scm.functionField := arrow a
  have t : b ≫ eta X = x.asArrow := by
    apply arrow_ext
    rw [comp_scm,eta,arrow_scm,arrow_scm]
    exact h
  exact ⟨b (center x.color), show (b ≫ eta X) (center x.color) = x by rw [t]; rfl⟩

private lemma eta_dense : IsSchemeTheoreticallyDominant (eta X).scm := by
  have : IsDominant (eta X).scm := by
    rw [eta,arrow_scm]
    constructor
    intro y
    have m : genericPoint X.scm ∈ Set.range (X.scm.fromSpecStalk (genericPoint X.scm)) :=
      ⟨_,Scheme.fromSpecStalk_closedPoint⟩
    have z : y ∈ closure {genericPoint X.scm} := by
      rw [show closure {genericPoint X.scm} = _ from genericPoint_spec _]; trivial
    exact closure_mono (Set.singleton_subset_iff.mpr m) z
  exact .of_isDominant _

theorem brauer {f : X ⟶ spec k} (h : Ft f) (dim : topologicalKrullDim X.scm ≤ 1) :
    Gap (Gm X) 2 := by
  have w (x) (wx : Wild x) : Function.Bijective (diagonal (eta X) x) :=
    ⟨diagonal_monic eta_dense x,diagonal_surjective (by rw [eta,arrow_scm]; infer_instance)
      x (eta_contains x (wx.generic dim))⟩
  apply (match_map h (single_Gm X) ((single_Gm _).push (eta X)) (closed_diagonal _) w).gap.mpr
  apply push_gap _ (single_Gm _) (fun _ => field_one)
  obtain ⟨_,l⟩ := Edge.function_trdeg h dim
  exact field_two l

end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
