import OAI.CategoryTheory.DG.PresheafModels
import OAI.CategoryTheory.DG.PrismReflection

/-!
Corepresentable diagrams supply weight tests for reflection and derived Kan extension along a prism
action.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace discreteCorepresentable

abbrev One : SmallSSet := (const _).obj Unit

def element {i j : I} (f : i ⟶ j) : One ⟶ (discreteCorepresentable i).obj j :=
  (const _).map (↾fun _ => f)

variable {i : I} {X Y : I ⥤ SmallSSet}

def enter (a : discreteCorepresentable i ⟶ X) : One ⟶ X.obj i :=
  element (𝟙 i) ≫ a.app i

theorem element_eq {j : I} (f : i ⟶ j) :
    element f = element (𝟙 i) ≫ (discreteCorepresentable i).map f := by
  ext n ⟨⟩
  exact (id_comp f).symm

theorem enter_map (a : discreteCorepresentable i ⟶ X) {j : I} (f : i ⟶ j) :
    enter a ≫ X.map f = element f ≫ a.app j := by
  rw [enter, assoc, ← a.naturality, element_eq f, assoc]

theorem enter_comp (a : discreteCorepresentable i ⟶ X) (b : X ⟶ Y) :
    enter (a ≫ b) = enter a ≫ b.app i :=
  (assoc ..).symm

theorem ext (a b : discreteCorepresentable i ⟶ X) (h : enter a = enter b) : a = b := by
  ext j n f
  have : element f ≫ a.app j = element f ≫ b.app j := by rw [← enter_map, ← enter_map, h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app this n) ()

def desc (x : One ⟶ X.obj i) : discreteCorepresentable i ⟶ X where
  app j :=
    { app := fun n => ↾fun f => (x ≫ X.map f).app n ()
      naturality _ _ θ := ConcreteCategory.ext_apply fun f =>
        (x ≫ X.map f).naturality_apply θ () }
  naturality _ _ g := by
    ext n f
    change (x ≫ X.map (f ≫ g)).app n () = _
    rw [X.map_comp, ← assoc]
    rfl

theorem enter_desc (x : One ⟶ X.obj i) :
    enter (desc x) = x := by
  ext n ⟨⟩
  change (x ≫ X.map (𝟙 i)).app n () = _
  rw [X.map_id, comp_id]
  rfl

theorem free (i : I) : Cofibrant (discreteCorepresentable i) := by
  intro X Y p hp
  obtain ⟨s, hs⟩ := SimplicialHomotopy.tf_section (p := p.app i) (hp i)
  constructor
  intro a b sq
  exact .mk' ⟨desc (enter b ≫ s), initial.hom_ext ..,
    ext _ _ (by rw [enter_comp, enter_desc, assoc, hs, comp_id])⟩

def push (u : I ⥤ J) (i : I) :
    discreteCorepresentable i ⟶ u ⋙ discreteCorepresentable (u.obj i) where
  app _ := (const _).map (↾fun f => u.map f)
  naturality _ _ g := by
    ext n f
    exact u.map_comp f g

theorem enter_push (u : I ⥤ J)
    {Z : J ⥤ SmallSSet} (a : discreteCorepresentable (u.obj i) ⟶ Z) :
    enter (push u i ≫ whiskerLeft u a) = enter a := by
  rw [enter_comp]
  have : enter (push u i) = element (𝟙 (u.obj i)) := by
    ext n ⟨⟩
    exact u.map_id _
  rw [this]
  rfl

theorem lan (u : I ⥤ J) (i : I) :
    IsLan u (ho (push u i)) := by
  apply (free i).isLan
  refine ⟨⟨IsInitial.ofUniqueHom (fun P =>
    StructuredArrow.homMk (desc (X := P.right) (enter (i := i) P.hom)) ?_) ?_⟩⟩
  · apply ext
    exact (enter_push u _).trans (enter_desc _)
  · intro P f
    apply StructuredArrow.hom_ext
    apply ext
    exact (enter_push u f.right).symm.trans
      ((congrArg enter (StructuredArrow.w f)).trans
        (enter_desc (X := P.right) (i := u.obj i) (enter (i := i) P.hom)).symm)

end discreteCorepresentable

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open Homotopical

namespace PrismAction

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {C : Type u} [Category.{v} C] [Relative C]
  {n : PrismAction J} {W : MorphismProperty I} {u : I ⥤ J}

section param

variable {X : I ⥤ K ⥤ C} {Y Z : J ⥤ K ⥤ C}

lemma param_inverts (W : MorphismProperty I) (X : I ⥤ K ⥤ C) :
    Inverts W X ↔ ∀ k, Inverts W (X ⋙ (evaluation K C).obj k) :=
  ⟨fun h k _ _ f t => h f t k, fun h _ _ f t k => h k f t⟩

lemma param_isLocal (n : PrismAction J) (Y : J ⥤ K ⥤ C) :
    n.IsLocal Y ↔ ∀ k, n.IsLocal (Y ⋙ (evaluation K C).obj k) :=
  ⟨fun h k j p => h j p k, fun h j p k => h k j p⟩

variable [PointwiseConservative C] [ExtendsLeft C]

lemma param_fiberHocolimIso (n : PrismAction J) (e : DerivedHom Y Z) :
    n.FiberHocolimIso e ↔ ∀ k, n.FiberHocolimIso ((homotopical_eval k).post e) := by
  simp only [FiberHocolimIso, HocolimIso, param_HocolimEquiv_iff, res_post]
  exact forall_comm

variable [Finality C]

lemma shift_finality : Finality (K ⥤ C) where
  preservesHocolim h _ := (param_PreservesHocolim_iff _ _).mpr (fun _ => h.preservesHocolim _)

attribute [local instance] shift_extends_left shift_detects shift_finality

variable [Saturated C]

lemma param_prismReflection (s : n.CompatibleJoin) (e : DerivedHom Y Z) :
    n.PrismReflection e ↔ ∀ k, n.PrismReflection ((homotopical_eval k).post e) := by
  simp only [prismReflection_iff s, param_isLocal, param_fiberHocolimIso, forall_and]

lemma param_reflectedLan (s : n.CompatibleJoin) (f : DerivedHom X (u ⋙ Y)) :
    n.ReflectedLan u f ↔ ∀ k, n.ReflectedLan u (Y := Y ⋙ (evaluation K C).obj k)
      ((homotopical_eval k).post f) := by
  obtain ⟨_, _, hg⟩ := lan_exists u X
  rw [← hg.fac f, reflectedLan_comp_iff hg, param_prismReflection s]
  refine forall_congr' fun k => ?_
  erw [HoAction.comp, ← res_post, reflectedLan_comp_iff ((param_Lan_iff _ _).mp hg k)]

end param

variable [ExtendsLeft C] [PointwiseConservative C] [Saturated C]

lemma localDiagramEquiv_iff [Finality C] (s : n.CompatibleJoin) :
    LocalDiagramEquiv C W n.entries u ↔
      ((∀ (Y : J ⥤ C), n.IsLocal Y →
        Inverts W (u ⋙ Y) ∧ n.ReflectedLan u (Y := Y) (𝟙 _)) ∧
       ∀ (X : I ⥤ C), Inverts W X →
        ∃ (Y : J ⥤ C) (e : DerivedHom X (u ⋙ Y)), n.ReflectedLan u e ∧ IsIso e) := by
  constructor
  · intro h
    refine ⟨fun Y hy => ⟨h.pre hy.inverts, (reflectedLan_iff_marked s _).mpr
          (h.marked_id hy.inverts)⟩,
      fun X hx => ?_⟩
    obtain ⟨_, _, he⟩ := n.reflectedLan_exists u X
    exact ⟨_, _, he, h.isIso hx (he.marked s)⟩
  · rintro ⟨ff, es⟩
    refine ⟨fun h => (ff _ h.here).1, LocalDiagramEquiv.ff_iff.mpr
        (fun h => (ff _ h.here).2.marked s), ?_⟩
    intro X hx
    obtain ⟨_, _, he, hi⟩ := es _ hx
    exact ⟨_, _, (he.isLocal s).inverts, hi⟩

lemma param_localDiagramEquiv [Finality C] (s : n.CompatibleJoin)
    (h : LocalDiagramEquiv C W n.entries u) (K : Type)
    [SmallCategory K] : LocalDiagramEquiv (K ⥤ C) W n.entries u := by
  let : PointwiseConservative (K ⥤ C) := shift_detects
  let : ExtendsLeft (K ⥤ C) := shift_extends_left
  let : Finality (K ⥤ C) := shift_finality
  have a := ((localDiagramEquiv_iff s).mp h).1
  rw [localDiagramEquiv_iff s]
  constructor
  · intro Y hy
    rw [param_isLocal] at hy
    rw [param_inverts, param_reflectedLan s]
    exact ⟨fun k => (a _ (hy k)).1, fun k => by rw [HoAction.id]; exact (a _ (hy k)).2⟩
  · intro X hx
    obtain ⟨_, _, he⟩ := n.reflectedLan_exists u X
    refine ⟨_, _, he, ?_⟩
    rw [param_iso_iff]
    rw [param_inverts] at hx
    rw [param_reflectedLan s] at he
    exact fun k => h.isIso (hx k) ((he k).marked s)

attribute [local instance] shift_finality

omit [ExtendsLeft C] [PointwiseConservative C] [Saturated C] in
lemma reflectedLan_id_iff_iso {Y Z : J ⥤ C} (n : PrismAction J) (u : I ⥤ J)
    (e : DerivedHom Y Z) [IsIso e] :
    n.ReflectedLan u (Y := Y) (𝟙 _) ↔ n.ReflectedLan u (Y := Z) (𝟙 _) := by
  constructor
  · intro h
    have t := (h.post e).pre (inv (res u e))
    simpa only [id_comp, IsIso.inv_hom_id] using t
  · intro h
    have t := (h.post (inv e)).pre (inv (res u (inv e)))
    simpa only [id_comp, IsIso.inv_hom_id] using t

variable [HasLocalPresheafModels C]

namespace LocalSpaceEquiv

variable (h : n.LocalSpaceEquiv W u) (s : n.CompatibleJoin)
include h s

lemma transfer : LocalDiagramEquiv C W n.entries u := by
  rw [localDiagramEquiv_iff s]
  constructor
  · intro Y hy
    obtain ⟨R, T, d, e, hR, hd, he⟩ := HasLocalPresheafModels.presheafModel hy.inverts
    obtain ⟨hr, cm⟩ := ((localDiagramEquiv_iff s).mp (param_localDiagramEquiv s h Jᵒᵖ)).1 _ hR.here
    rw [reflectedLan_id_iff_iso _ _ e]
    have t := cm.whisker hd
    rw [HoAction.id] at t
    exact ⟨(inverts_iso_iff W (res u e)).mpr (hr.post d), t⟩
  · intro X hx
    obtain ⟨R, T, d, e, hR, hd, he⟩ := HasLocalPresheafModels.presheafModel hx
    obtain ⟨_, _, cm, hi⟩ := ((localDiagramEquiv_iff s).mp (param_localDiagramEquiv s h Iᵒᵖ)).2 _ hR
    exact ⟨_, _, (cm.whisker hd).pre e, by infer_instance⟩

end LocalSpaceEquiv

end PrismAction

end

end OAI.CategoryTheory.DG

/-! ## Weight tests -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open Homotopical

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {A B : Type} [SmallCategory A] [SmallCategory B]
  {C : Type u} [Category.{v} C] [Relative C]
  {X : I ⥤ C} {Y Z : J ⥤ C}
  {m : PrismAction I} {n : PrismAction J} {u : I ⥤ J}
  {l : A ⥤ J} {r : B ⥤ J} {k : A ⥤ B}

lemma computesOn_iso (α : l ⟶ k ⋙ r) (e : DerivedHom Y Z) [iso : IsIso e] :
    ComputesOn k r α Y ↔ ComputesOn k r α Z := by
  unfold ComputesOn
  erw [← HocolimEquiv.pre_iff _ _ (res l e), res_natural, res_comp]
  exact (HocolimEquiv.post_iff _ _ _).symm

lemma IsLan.computes [HasPresheafModels C] [ExtendsLeft C] [PointwiseConservative C]
    {f : DerivedHom X (u ⋙ Y)}
    (hf : IsLan u f) (α : l ⟶ k ⋙ r)
    (h : ∀ i, ComputesOn k r α (discreteCorepresentable (u.obj i))) :
    ComputesOn k r α Y := by
  obtain ⟨_, _, a, hk⟩ := HasPresheafModels.link X
  obtain ⟨_, g, hg⟩ := lan_exists u (discreteYoneda I)
  obtain ⟨b, _⟩ := hk.link_lan a hg hf
  apply computes_link _ _ _ b hk
  rw [computes_param]
  rintro ⟨i⟩
  have hl := discreteCorepresentable.lan u i
  have hi := (param_Lan_iff _ _).mp hg ⟨i⟩
  have := hl.isIso_desc hi
  exact (computesOn_iso α _ (iso := this)).mp (h i)

namespace PrismAction

open _root_.CategoryTheory.Prod

variable [ExtendsLeft C] [PointwiseConservative C]

lemma PrismReflection.computes_iff [Finality C] {e : DerivedHom Y Z} (he : n.PrismReflection e)
    (α : l ⟶ k ⋙ r) :
    ComputesOn k r α Z ↔
      ComputesOn (k.prod (𝟭 _)) (n.alongAction r) (n.widen k α) Y := by
  obtain ⟨f, hf, _⟩ := he
  unfold ComputesOn
  rw [← (hf.fst_res l).hocolimEquiv.then_iff k,
    ← (hf.fst_res r).hocolimEquiv.before_iff (k.prod (𝟭 _))]

  erw [res_ho, ← res_comp, res_natural (α.prod (𝟙 (𝟭 Topology.Prismᵒᵖ))) f]
  rfl

lemma ReflectedLan.computes [Finality C] [HasPresheafModels C] {f : DerivedHom X (u ⋙ Y)}
    (hf : n.ReflectedLan u f) (α : l ⟶ k ⋙ r)
    (h : ∀ i, n.WeightTest (u.obj i) k α) :
    ComputesOn k r α Y := by
  obtain ⟨_, _, _, hg, he, _⟩ := hf
  rw [he.computes_iff]
  exact hg.computes _ h

lemma weightTest_iff {x : J} {Y : J ⥤ SmallSSet} {e : DerivedHom (discreteCorepresentable x) Y}
    (he : n.PrismReflection e)
    (α : l ⟶ k ⋙ r) :
    n.WeightTest x k α ↔ ComputesOn k r α Y :=
  (he.computes_iff α).symm

lemma weightFF_iff (m : PrismAction I) (u : I ⥤ J) :
    m.WeightFF u ↔ ∀ x, m.FiberHocolimIso (ho (discreteCorepresentable.push u x)) := by
  simp only [FiberHocolimIso, res_ho]
  rfl

namespace WeightFF

variable [HasPresheafModels C]

/-- The raw unit is a local equivalence, before target reflection. -/
lemma unit (h : m.WeightFF u) {f : DerivedHom X (u ⋙ Y)} (hf : IsLan u f) :
    m.FiberHocolimIso f := by
  obtain ⟨T, d, e, hd, he⟩ := HasPresheafModels.factor X
  obtain ⟨Z, g, hg⟩ := lan_exists u (discreteYoneda I)
  have hr : m.FiberHocolimIso g := by
    rw [param_fiberHocolimIso]
    rintro ⟨i⟩
    have hl := discreteCorepresentable.lan u i
    have hi := (param_Lan_iff _ _).mp hg ⟨i⟩
    have := hl.isIso_desc hi

    let g' : DerivedHom (discreteCorepresentable i) (u ⋙ (Z ⋙ (evaluation _ _).obj ⟨i⟩)) :=
      (homotopical_eval (Opposite.op i)).post g
    change m.FiberHocolimIso g'
    rw [← hl.fac g']
    exact (((weightFF_iff m u).mp h) i).comp (.iso _)
  have ht := (hd.lan hg).pre e
  have := ht.isIso_desc hf
  rw [← ht.fac f]
  exact ((FiberHocolimIso.iso e).comp (hr.whisker hd)).comp (.iso _)

variable [Finality C] [Saturated C]

omit [Saturated C] in
lemma reflectedLan_unit (h : m.WeightFF u) (c : m.Commutes n u) (t : m.CompatibleJoin)
    {f : DerivedHom X (u ⋙ Y)} (hf : n.ReflectedLan u f) : m.FiberHocolimIso f := by
  obtain ⟨_, _, _, hg, he, rfl⟩ := hf
  exact (h.unit hg).comp ((he.res c).fiberHocolimIso t)

lemma reflectedLan_prismReflection (h : m.WeightFF u) (c : m.Commutes n u) (t : m.CompatibleJoin)
    {f : DerivedHom X (u ⋙ Y)} (hf : n.ReflectedLan u f) : m.PrismReflection f := by
  apply (h.reflectedLan_unit c t hf).prismReflection
  obtain ⟨_, _, _, _, he, _⟩ := hf
  exact (he.res c).isLocal t

lemma reflectedLan_iso (h : m.WeightFF u) (c : m.Commutes n u) (t : m.CompatibleJoin)
    {f : DerivedHom X (u ⋙ Y)} (hf : n.ReflectedLan u f) (hx : m.IsLocal X) : IsIso f :=
  (h.reflectedLan_prismReflection c t hf).isIso hx

lemma localDiagramEquiv (h : m.WeightFF u) (c : m.Commutes n u) (t : m.CompatibleJoin)
    (s : n.CompatibleJoin)
    (detect : ∀ {Y Z : J ⥤ C}, n.IsLocal Y → n.IsLocal Z → ∀ f : DerivedHom Y Z,
      IsIso (res u f) → IsIso f) :
    LocalDiagramEquiv C m.entries n.entries u := by
  apply LocalDiagramEquiv.of_marked (fun hy => (hy.here.res c).inverts)
    (fun hy hz => detect hy.here hz.here)
  intro X hx
  obtain ⟨_, _, hf⟩ := n.reflectedLan_exists u X
  exact ⟨_, _, hf.marked s, h.reflectedLan_iso c t hf hx.here⟩

end WeightFF

/-! ## Locality of tests -/

/-- Inverted by all `SmallSSet`-valued `IsLocal` diagrams. -/
def locallyInverted (m : PrismAction I) : MorphismProperty I :=
  fun _ _ f => ∀ ⦃X : I ⥤ SmallSSet⦄, m.IsLocal X → WeakEq (X.map f)

lemma Commutes.locallyInverted (c : m.Commutes n u) {i j : I} {f : i ⟶ j}
    (h : m.locallyInverted f) : n.locallyInverted (u.map f) :=
  fun _ hy => h (hy.res c)

end PrismAction

namespace discreteCorepresentable

def step {i j : I} (f : i ⟶ j) : discreteCorepresentable j ⟶ discreteCorepresentable i :=
  whiskerRight (coyoneda.map f.op) (const _)

private abbrev T := Discrete Unit

private abbrev dot (i : I) := (const T).obj i

private abbrev constMap {i j : I} (f : i ⟶ j) : dot i ⟶ dot j := (const T).map f

private abbrev seed (i : I) := push (dot i) (Discrete.mk ())

private lemma seed_step {i j : I} (f : i ⟶ j) :
    seed j ≫ whiskerLeft (dot j) (step f) =
    seed i ≫ whiskerRight (constMap f) (discreteCorepresentable i) := by
  ext x n g
  exact (comp_id f).trans (id_comp f).symm

/-- Yoneda action on maps to a target sees inversion. -/
lemma step_bijective {i j : I} (f : i ⟶ j) (X : I ⥤ SmallSSet) (hX : WeakEq (X.map f)) :
    Function.Bijective (fun a : DerivedHom (discreteCorepresentable i) X => ho (step f) ≫ a) := by
  let p (k : I) (a : DerivedHom (discreteCorepresentable k) X) := ho (seed k) ≫ res (dot k) a
  have bij (k) : Function.Bijective (p k) :=
    ⟨fun _ _ h => (lan _ _).ext h, (lan _ _).exists_desc⟩
  let b := ho (whiskerRight (constMap f) X)
  have : WeakEq (whiskerRight (constMap f) X) := fun _ => hX
  have : IsIso b := this.isIso
  rw [← (bij j).of_comp_iff']
  have : p j ∘ (fun a => ho (step f) ≫ a) =
      ((Iso.refl _).homCongr (asIso b)) ∘ p i := by
    funext a
    change ho (seed j) ≫ res (dot j) _ = _
    rw [HoAction.comp, res_ho, ← ho_comp_assoc, seed_step, ho_comp,
      assoc, ← res_natural]

    rw [← assoc]
    exact (id_comp _).symm
  rw [this]
  exact (Equiv.bijective _).comp (bij i)

end discreteCorepresentable

namespace PrismAction

lemma locallyInverted.match {i j : I} {f : i ⟶ j} (hf : m.locallyInverted f) (t : m.CompatibleJoin) :
    m.FiberHocolimIso (ho (discreteCorepresentable.step f)) :=
  (fiberHocolimIso_iff t _).mpr (fun hx => discreteCorepresentable.step_bijective _ _ (hf hx))

lemma locallyInverted.weightTest_iff {x x' : J} {f : x ⟶ x'} (hf : n.locallyInverted f)
    (s : n.CompatibleJoin)
    (α : l ⟶ k ⋙ r) :
    n.WeightTest x k α ↔ n.WeightTest x' k α := by
  obtain ⟨_, e, he⟩ := n.prismReflection_exists (discreteCorepresentable x)
  rw [PrismAction.weightTest_iff he, PrismAction.weightTest_iff (((hf.match s).prismReflection_pre_iff s e).mpr he)]

end PrismAction

end

end OAI.CategoryTheory.DG
