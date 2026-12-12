import OAI.CategoryTheory.DG.CartesianModules
import OAI.CategoryTheory.DG.DGModule.ExternalExtension

/-!
Limits and colimits of DG modules over a varying base are computed by transporting the diagram to a
common fiber.
-/

namespace OAI.CategoryTheory.DG.TotalRepOver

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open RepLift DGModule

variable {D : Type*} [Category* D] {Q : D ⥤ DG.DGCat} {X Y : TotalRepOver Q} {d d' : D}

abbrev pushArrow (Q : D ⥤ DG.DGCat) (u : d ⟶ d') (M : DGModule (Q.obj d)) :
    (TotalRepOver.fiber Q d).obj M ⟶ (TotalRepOver.fiber Q d').obj ((push (Q.map u)).obj M) :=
  ⟨u, (pushPullAdj (Q.map u)).unit.app M⟩

private theorem cocartesian_show {A B : DG.DGCat} (u : A ⟶ B) (M : DGModule A) :
    Cocartesian forgetRep (pushArrow (𝟭 DG.DGCat) u M) := by
  rintro Z ⟨k, h⟩ v e
  change u ≫ v = k at e
  subst k
  let eq := (pushPullAdj u).homEquiv M (restrict v Z.rep)
  refine ⟨⟨v, eq.symm h⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact TotalRepOver.Hom.ext rfl (heq_of_eq (eq.apply_symm_apply h))
  · rintro ⟨w, g⟩ ⟨e, f⟩
    change w = v at e
    subst w
    have p : eq g = h := eq_of_heq (Hom.mk.inj f).2
    exact TotalRepOver.Hom.ext rfl (heq_of_eq (eq.eq_symm_apply.mpr p))

theorem cocartesian_pushArrow (u : d ⟶ d') (M : DGModule (Q.obj d)) :
    Cocartesian (π Q) (pushArrow Q u M) :=
  cocartesian_of_total (cocartesian_show (Q.map u) M)

def pushed (f : X ⟶ Y) :
    (push (Q.map f.base)).obj X.rep ⟶ Y.rep :=
  ((pushPullAdj _).homEquiv _ _).symm f.hom

theorem push_factor (f : X ⟶ Y) :
    pushArrow Q f.base X.rep ≫ (TotalRepOver.fiber Q _).map (pushed f) = f := by
  apply hom_ext_of_total (comp_id _)
  rw [Functor.map_comp, total_fiber_map]
  exact TotalRepOver.Hom.ext rfl (heq_of_eq (((pushPullAdj _).homEquiv _ _).apply_symm_apply f.hom))

theorem cocartesian_iff (f : X ⟶ Y) :
    Cocartesian (π Q) f ↔ IsIso (pushed f) := by
  rw [← fiber_isIso_iff (Q := Q)]
  constructor
  · intro h
    rw [← push_factor f] at h
    exact ((cocartesian_pushArrow _ _).cancel h).isIso (inferInstanceAs (IsIso (𝟙 Y.base)))
  · intro h
    rw [← push_factor f]
    exact (cocartesian_pushArrow _ _).comp (Cocartesian.ofIso _)

end

end OAI.CategoryTheory.DG.TotalRepOver

/-! Limits and colimits of `TotalRepOver` Q by (co)cartesian transport. -/

namespace OAI.CategoryTheory.DG.TotalRepOver

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits
open RepLift
open DGModule hiding assoc
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

universe v u
variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat} {J : Type} [SmallCategory J]

variable {F : J ⥤ TotalRepOver Q}

/-- Colimiting relative to the base cocone. -/
def IsFiberColimit (c : Cocone F) : Prop :=
  ∀ (M : DGModule (Q.obj c.pt.base))
    (a : ∀ j, F.obj j ⟶ (TotalRepOver.fiber Q c.pt.base).obj M),
    (∀ j, (a j).base = (c.ι.app j).base) →
    (∀ ⦃i j⦄ (f : i ⟶ j), F.map f ≫ a j = a i) →
    ∃! g : c.pt.rep ⟶ M,
      ∀ j, c.ι.app j ≫ (TotalRepOver.fiber Q c.pt.base).map g = a j

theorem IsFiberColimit.desc {c : Cocone F} (h : IsFiberColimit c)
    (hc : IsColimit ((π Q).mapCocone c))
    (s : Cocone F) :
    ∃! g : c.pt ⟶ s.pt, ∀ j, c.ι.app j ≫ g = s.ι.app j := by
  let u : c.pt.base ⟶ s.pt.base := hc.desc ((π Q).mapCocone s)
  have hu (j) : (c.ι.app j).base ≫ u = (s.ι.app j).base := hc.fac _ j
  have ht := cartesian_pullArrow (Q := Q) u s.pt.rep
  choose a ba ha using (fun j => (ht _ _ (hu j)).exists)
  obtain ⟨g, hg, ug⟩ := h _ a ba fun i j f =>
    ht.ext ((π Q|>.map_comp ..).trans (by rw [ba, ba]; exact congrArg Hom.base (c.w f)))
      (by rw [_root_.CategoryTheory.Category.assoc, ha, ha, s.w])
  change ∀ _, _ at hg
  refine ⟨(TotalRepOver.fiber Q _).map g ≫ pullArrow Q u s.pt.rep,
    fun j => by rw [← _root_.CategoryTheory.Category.assoc,hg,ha], fun k hk => ?_⟩
  have bk : k.base = u := hc.uniq ((π Q).mapCocone s) k.base (fun j => congrArg Hom.base (hk j))
  obtain ⟨l, bl, rfl⟩ := (ht k (𝟙 _) ((id_comp _).trans bk.symm)).exists
  obtain ⟨g', rfl⟩ := fiber_exists l bl
  congr 2
  apply ug
  intro j
  refine ht.ext ((comp_id _).trans (ba j).symm) ?_
  rw [_root_.CategoryTheory.Category.assoc, ha, hk]

noncomputable def IsFiberColimit.isColimit {c : Cocone F} (h : IsFiberColimit c)
    (hc : IsColimit ((π Q).mapCocone c)) : IsColimit c :=
  ⟨fun s => (h.desc hc s).exists.choose, fun s => (h.desc hc s).exists.choose_spec,
    fun s _ hm => (h.desc hc s).unique hm (h.desc hc s).exists.choose_spec⟩

lemma cocartesian_vertical {d : D} {X : TotalRepOver Q} {M N : DGModule (Q.obj d)}
    {f : X ⟶ (TotalRepOver.fiber Q d).obj M} (hf : Cocartesian (π Q) f)
    (g : X ⟶ (TotalRepOver.fiber Q d).obj N) (e : f.base = g.base) :
    ∃ h, f ≫ (TotalRepOver.fiber Q d).map h = g := by
  obtain ⟨k, bk, rfl⟩ := (hf g (𝟙 _) ((comp_id _).trans e)).exists
  obtain ⟨h, rfl⟩ := fiber_exists k bk
  exact ⟨h, rfl⟩

lemma cocartesian_ext {d : D} {X : TotalRepOver Q} {M N : DGModule (Q.obj d)}
    {f : X ⟶ (TotalRepOver.fiber Q d).obj M} (hf : Cocartesian (π Q) f)
    {h k : M ⟶ N} (e : f ≫ (TotalRepOver.fiber Q d).map h = f ≫ (TotalRepOver.fiber Q d).map k) :
      h = k :=
  fiber_injective (hf.ext rfl e)

/-- Build a tight cocone above any base cocone. -/
theorem isFiberColimit_above (c : Cocone (F ⋙ π Q)) :
    ∃ b : Cocone F, IsFiberColimit b ∧ (π Q).mapCocone b = c := by
  let G := TotalRepOver.fiber Q c.pt
  let p j := (push (Q.map (c.ι.app j))).obj (F.obj j).rep
  let t (j) : F.obj j ⟶ G.obj (p j) := pushArrow Q _ _
  have u (j) : Cocartesian (π Q) (t j) := cocartesian_pushArrow _ _
  choose m hm using fun {i j} (f : i ⟶ j) =>
    cocartesian_vertical (u i) (F.map f ≫ t j) (c.w f).symm

  let R : J ⥤ DGModule (Q.obj c.pt) := {
    obj := p
    map := m
    map_id := fun i => cocartesian_ext (u i) (by rw [hm, F.map_id, G.map_id, comp_id, id_comp])
    map_comp := fun f g => cocartesian_ext (u _) (by rw [map_comp, ← _root_.CategoryTheory.Category.assoc, hm, hm, _root_.CategoryTheory.Category.assoc, hm, map_comp, _root_.CategoryTheory.Category.assoc])
  }
  let a := colimit.cocone R
  have hr {i j} (f : i ⟶ j) : t i ≫ G.map (R.map f) = F.map f ≫ t j := hm f
  let b : Cocone F := ⟨G.obj a.pt,
    { app := fun j => t j ≫ G.map (a.ι.app j)
      naturality := fun _ _ f => by
        rw [← _root_.CategoryTheory.Category.assoc, ← hr, _root_.CategoryTheory.Category.assoc, ← map_comp, a.w, const_obj_map]; erw [comp_id] }⟩
  have bb (j) : (b.ι.app j).base = c.ι.app j := comp_id _
  refine ⟨b, ?_, ?_⟩
  · intro M k bk hk
    choose l hl using fun i => cocartesian_vertical (u i) (k i) ((bk i).trans (bb i)).symm
    let s : Cocone R := ⟨M,
      { app := l
        naturality := fun i _ f => cocartesian_ext (u i) (by
          rw [map_comp, ← _root_.CategoryTheory.Category.assoc, hr, _root_.CategoryTheory.Category.assoc, hl, hk, const_obj_map]; erw [comp_id, hl]) }⟩
    refine ⟨colimit.desc R s, fun j => ?_, fun m hm => (colimit.isColimit R).uniq s m fun j =>
      cocartesian_ext (u j) ((by rw [map_comp,← _root_.CategoryTheory.Category.assoc]; exact (hm j).trans (hl j).symm))⟩

    change (t j ≫ G.map (colimit.ι R j)) ≫ G.map _ = _
    rw [_root_.CategoryTheory.Category.assoc, ← map_comp, colimit.ι_desc]
    exact hl j
  · change Cocone.mk c.pt _ = Cocone.mk c.pt c.ι
    exact congrArg _ (NatTrans.ext (funext bb))

instance [HasColimitsOfShape J D] : HasColimitsOfShape J (TotalRepOver Q) where
  has_colimit F := by
    obtain ⟨b, h, e⟩ := isFiberColimit_above (colimit.cocone (F ⋙ π Q))
    exact ⟨⟨b, h.isColimit (e.symm ▸ colimit.isColimit _)⟩⟩

instance [HasColimitsOfSize.{0, 0} D] : HasColimitsOfSize.{0, 0} (TotalRepOver Q) :=
  ⟨fun _ _ => inferInstance⟩

open scoped ZeroObject

section
variable {X Y : TotalRepOver Q}

lemma ext_of_src (hX : IsZero X.rep) {f g : X ⟶ Y} (e : f.base = g.base) : f = g := by
  rcases f with ⟨a, f⟩; rcases g with ⟨b, g⟩
  change a = b at e; obtain rfl := e
  cases hX.eq_of_src f g; rfl

lemma ext_of_tgt (hY : IsZero Y.rep) {f g : X ⟶ Y} (e : f.base = g.base) : f = g := by
  rcases f with ⟨a, f⟩; rcases g with ⟨b, g⟩
  change a = b at e; obtain rfl := e
  cases ((pull (Q.map a)).map_isZero hY).eq_of_tgt f g
  rfl

variable (Q)

noncomputable def zeroSection : D ⥤ TotalRepOver Q where
  obj d := ⟨d, 0⟩
  map f := ⟨f, 0⟩
  map_id _ := ext_of_src (isZero_zero _) rfl
  map_comp _ _ := ext_of_src (isZero_zero _) rfl

noncomputable def zeroLeftAdj : zeroSection Q ⊣ π Q where
  unit := 𝟙 (𝟭 D)
  counit :=
    { app := fun _ => ⟨𝟙 _, 0⟩
      naturality := fun _ _ _ =>
        ext_of_src (isZero_zero _) ((comp_id _).trans (id_comp _).symm) }
  left_triangle_components _ := ext_of_src (isZero_zero _) (comp_id _)
  right_triangle_components _ := id_comp _

noncomputable def zeroRightAdj : π Q ⊣ zeroSection Q where
  unit :=
    { app := fun _ => ⟨𝟙 _, 0⟩
      naturality := fun _ _ _ =>
        ext_of_tgt (isZero_zero _) ((comp_id _).trans (id_comp _).symm) }
  counit := 𝟙 (𝟭 D)
  left_triangle_components _ := comp_id _
  right_triangle_components _ := ext_of_tgt (isZero_zero _) (id_comp _)

instance : (π Q).IsLeftAdjoint := (zeroRightAdj Q).isLeftAdjoint

instance : (π Q).IsRightAdjoint := (zeroLeftAdj Q).isRightAdjoint

instance : (zeroSection Q).IsLeftAdjoint := (zeroLeftAdj Q).isLeftAdjoint

instance : (zeroSection Q).IsRightAdjoint := (zeroRightAdj Q).isRightAdjoint

end

lemma isFiberColimit_of_isColimit {c : Cocone F} (h : IsColimit c) : IsFiberColimit c := by
  intro M a b ha
  let s : Cocone F := ⟨_,
    { app := a
      naturality := fun _ _ f => (ha f).trans (comp_id _).symm }⟩
  obtain ⟨g, e⟩ := fiber_exists (M := c.pt.rep) (N := M) (h.desc s)
    ((isColimitOfPreserves (π Q) h).hom_ext fun j =>
      ((congrArg Hom.base (h.fac s j)).trans (b j)).trans (comp_id _).symm)
  exact ⟨g, by dsimp only; rw [e]; exact h.fac s, fun _ t =>
    fiber_injective ((h.uniq s _ t).trans e.symm)⟩

lemma IsFiberColimit.total {c : Cocone F} (h : IsFiberColimit c) :
    IsFiberColimit ((total Q).mapCocone c) := by
  intro M a b ha
  let t j : F.obj j ⟶ (TotalRepOver.fiber Q c.pt.base).obj M :=
    lift (c.ι.app j).base (a j) (b j).symm
  have e (j) : (TotalRepOver.total Q).map (t j) = a j := total_lift ..
  have n ⦃i j⦄ (f : i ⟶ j) : F.map f ≫ t j = t i :=
    hom_ext_of_total (by have := congrArg Hom.base (c.w f); exact this) (by rw [map_comp, e, e]; exact ha f)
  obtain ⟨g, hg, ug⟩ := h M t (fun _ => rfl) n
  change ∀ _, _ at hg
  refine ⟨g, fun j => ?_, fun k hk => ug k fun j => hom_ext_of_total (comp_id _) ?_⟩
  · rw [← e, ← hg, map_comp, total_fiber_map]
    rfl
  · rw [map_comp, total_fiber_map, e]
    exact hk j

instance [PreservesColimitsOfShape J Q] :
    PreservesColimitsOfShape J (total Q) :=
  ⟨@fun _ => ⟨fun h =>
    ⟨(isFiberColimit_of_isColimit h).total.isColimit
      (isColimitOfPreserves Q (isColimitOfPreserves (π Q) h))⟩⟩⟩

lemma isFiberColimit_fiber {d : D} {R : J ⥤ DGModule (Q.obj d)} {c : Cocone R}
    (h : IsColimit c) : IsFiberColimit ((TotalRepOver.fiber Q d).mapCocone c) := by
  intro M a b ha
  choose m e using fun j => fiber_exists (a j) (b j)
  let s : Cocone R := ⟨M,
    { app := m
      naturality := fun _ _ f => by
        erw [const_obj_map, comp_id]
        exact fiber_injective (by dsimp only; rw [map_comp,e,e]; exact ha f) }⟩
  exact ⟨h.desc s, fun j => ((map_comp ..).symm.trans (congrArg _ (h.fac s j))).trans (e j),
    fun _ k => h.uniq s _ (fun j => fiber_injective ((map_comp ..).trans
      ((k j).trans (e j).symm)))⟩

instance {d : D} : (TotalRepOver.fiber Q d).Faithful := ⟨fun h => fiber_injective h⟩

instance {d : D} [IsConnected J] : PreservesColimitsOfShape J (TotalRepOver.fiber Q d) :=
  ⟨@fun _ => ⟨fun h => ⟨(isFiberColimit_fiber h).isColimit (isColimitConstCocone J d)⟩⟩⟩

instance {d : D} : (TotalRepOver.fiber Q d).ReflectsIsomorphisms :=
  ⟨fun f => (fiber_isIso_iff f).mp inferInstance⟩

/-- Limiting relative to the base cone. -/
def IsFiberLimit (c : Cone F) : Prop :=
  ∀ (M : DGModule (Q.obj c.pt.base))
    (a : ∀ j, (TotalRepOver.fiber Q c.pt.base).obj M ⟶ F.obj j),
    (∀ j, (a j).base = (c.π.app j).base) →
    (∀ ⦃i j⦄ (f : i ⟶ j), a i ≫ F.map f = a j) →
    ∃! g : M ⟶ c.pt.rep,
      ∀ j, (TotalRepOver.fiber Q c.pt.base).map g ≫ c.π.app j = a j

theorem IsFiberLimit.lifting {c : Cone F} (h : IsFiberLimit c)
    (hc : IsLimit ((π Q).mapCone c))
    (s : Cone F) :
    ∃! g : s.pt ⟶ c.pt, ∀ j, g ≫ c.π.app j = s.π.app j := by
  let u : s.pt.base ⟶ c.pt.base := hc.lift ((π Q).mapCone s)
  have hu (j) : u ≫ (c.π.app j).base = (s.π.app j).base := hc.fac _ j
  have ht := cocartesian_pushArrow (Q := Q) u s.pt.rep
  choose a ba ha using (fun j => (ht _ _ (hu j)).exists)
  obtain ⟨g, hg, ug⟩ := h _ a ba fun i j f =>
    ht.ext (((π Q).map_comp ..).trans (by rw [ba, ba]; exact congrArg Hom.base (c.w f)))
      (by rw [← _root_.CategoryTheory.Category.assoc, ha, ha, s.w])

  change ∀ _, _ at hg
  refine ⟨pushArrow Q u s.pt.rep ≫ (TotalRepOver.fiber Q _).map g,
    fun j => by rw [_root_.CategoryTheory.Category.assoc,hg,ha], fun k hk => ?_⟩
  have bk : k.base = u := hc.uniq ((π Q).mapCone s) k.base (fun j => congrArg Hom.base (hk j))
  obtain ⟨l, bl, rfl⟩ := (ht k (𝟙 _) ((comp_id _).trans bk.symm)).exists
  obtain ⟨g', rfl⟩ := fiber_exists l bl
  congr 2
  apply ug
  intro j
  refine ht.ext ((id_comp _).trans (ba j).symm) ?_
  rw [← _root_.CategoryTheory.Category.assoc, ha, hk]

noncomputable def IsFiberLimit.isLimit {c : Cone F} (h : IsFiberLimit c)
    (hc : IsLimit ((π Q).mapCone c)) : IsLimit c :=
  ⟨fun s => (h.lifting hc s).exists.choose, fun s => (h.lifting hc s).exists.choose_spec,
    fun s _ hm => (h.lifting hc s).unique hm (h.lifting hc s).exists.choose_spec⟩

lemma cartesian_vertical {d : D} {X : TotalRepOver Q} {M N : DGModule (Q.obj d)}
    {f : (TotalRepOver.fiber Q d).obj M ⟶ X} (hf : Cartesian (π Q) f)
    (g : (TotalRepOver.fiber Q d).obj N ⟶ X) (e : f.base = g.base) :
    ∃ h, (TotalRepOver.fiber Q d).map h ≫ f = g := by
  obtain ⟨k, bk, rfl⟩ := (hf g (𝟙 _) ((id_comp _).trans e)).exists
  obtain ⟨h, rfl⟩ := fiber_exists k bk
  exact ⟨h, rfl⟩

lemma cartesian_ext {d : D} {X : TotalRepOver Q} {M N : DGModule (Q.obj d)}
    {f : (TotalRepOver.fiber Q d).obj M ⟶ X} (hf : Cartesian (π Q) f)
    {h k : N ⟶ M} (e : (TotalRepOver.fiber Q d).map h ≫ f = (TotalRepOver.fiber Q d).map k ≫ f) :
      h = k :=
  fiber_injective (hf.ext rfl e)

theorem isFiberLimit_above (c : Cone (F ⋙ π Q)) :
    ∃ b : Cone F, IsFiberLimit b ∧ (π Q).mapCone b = c := by
  let G := TotalRepOver.fiber Q c.pt
  let p j := restrict (Q.map (c.π.app j)) (F.obj j).rep
  let t (j) : G.obj (p j) ⟶ F.obj j := pullArrow Q _ _
  have u (j) : Cartesian (π Q) (t j) := cartesian_pullArrow _ _
  choose m hm using fun {i j} (f : i ⟶ j) =>
    cartesian_vertical (u j) (t i ≫ F.map f) (c.w f).symm
  let R : J ⥤ DGModule (Q.obj c.pt) := {
    obj := p
    map := m
    map_id := fun i => cartesian_ext (u i) (by rw [hm, F.map_id, G.map_id, id_comp, comp_id])
    map_comp := fun f g => cartesian_ext (u _) (by rw [map_comp, _root_.CategoryTheory.Category.assoc, hm, hm, ← _root_.CategoryTheory.Category.assoc, hm, map_comp, _root_.CategoryTheory.Category.assoc])
  }
  let a := limit.cone R
  have hr {i j} (f : i ⟶ j) : G.map (R.map f) ≫ t j = t i ≫ F.map f := hm f

  let b : Cone F := ⟨G.obj a.pt,
    { app := fun j => G.map (a.π.app j) ≫ t j
      naturality := fun _ _ f => by
        erw [const_obj_map, id_comp]
        rw [_root_.CategoryTheory.Category.assoc, ← hr, ← _root_.CategoryTheory.Category.assoc, ← map_comp, a.w] }⟩
  have bb (j) : (b.π.app j).base = c.π.app j := id_comp _
  refine ⟨b, ?_, ?_⟩
  · intro M k bk hk
    choose l hl using fun i => cartesian_vertical (u i) (k i) ((bk i).trans (bb i)).symm
    let s : Cone R := ⟨M,
      { app := l
        naturality := fun _ j f => cartesian_ext (u j) (by
          erw [const_obj_map, id_comp]
          rw [map_comp, _root_.CategoryTheory.Category.assoc, hr, ← _root_.CategoryTheory.Category.assoc, hl, hl, hk]) }⟩
    refine ⟨limit.lift R s, fun j => ?_, fun m hm => (limit.isLimit R).uniq s m fun j =>
      cartesian_ext (u j) (by rw [map_comp,_root_.CategoryTheory.Category.assoc]; exact (hm j).trans (hl j).symm)⟩
    change G.map _ ≫ G.map (limit.π R j) ≫ t j = _
    rw [← _root_.CategoryTheory.Category.assoc, ← map_comp, limit.lift_π]
    exact hl j
  · change Cone.mk c.pt _ = Cone.mk c.pt c.π
    exact congrArg _ (NatTrans.ext (funext bb))

instance [HasLimitsOfShape J D] : HasLimitsOfShape J (TotalRepOver Q) where
  has_limit F := by
    obtain ⟨b, h, e⟩ := isFiberLimit_above (limit.cone (F ⋙ π Q))
    exact ⟨⟨b, h.isLimit (e.symm ▸ limit.isLimit _)⟩⟩

instance [HasLimitsOfSize.{0, 0} D] : HasLimitsOfSize.{0, 0} (TotalRepOver Q) :=
  ⟨fun _ _ => inferInstance⟩

end

end OAI.CategoryTheory.DG.TotalRepOver
