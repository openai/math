module
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex

/-! Local contractibility and pullback squares of topological spaces. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Topology Filter Function
namespace BSD.Plate

/-- Open local contractibility: basis of open contractible neighborhoods. -/
class OpenLC (X : Type) [TopologicalSpace X] : Prop where
  basis (x : X) :
    (𝓝 x).HasBasis (fun s : Set X ↦ x ∈ s ∧ IsOpen s ∧ ContractibleSpace s) id

variable {X Y Z P : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace P]

theorem OpenLC.of_forall
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ s ⊆ U, x ∈ s ∧ IsOpen s ∧ ContractibleSpace s) :
    OpenLC X where
  basis x := ⟨fun U ↦
    ⟨fun hU ↦ (h x U hU).imp fun _ hs ↦ ⟨hs.2, hs.1⟩,
     fun ⟨_, ⟨hx, hs, _⟩, hU⟩ ↦ mem_of_superset (hs.mem_nhds hx) hU⟩⟩

instance (priority := low) [OpenLC X] : StronglyLocallyContractibleSpace X :=
  .of_bases OpenLC.basis fun _ _ h ↦ h.2.2

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Topology.IsOpenEmbedding.openLC [OpenLC Y] {f : X → Y}
    (hf : IsOpenEmbedding f) : OpenLC X := by
  apply OpenLC.of_forall
  intro x U hU
  obtain ⟨s, ⟨hx, hs, hc⟩, h⟩ :=
    (OpenLC.basis (f x)).mem_iff.mp (hf.image_mem_nhds.mpr hU)
  change s ⊆ f '' U at h
  refine ⟨f ⁻¹' s, ?_, hx, hs.preimage hf.continuous,
    (hf.toIsEmbedding.homeomorphOfSubsetRange (h.trans (image_subset_range ..))).contractibleSpace⟩
  exact (preimage_mono h).trans_eq (preimage_image_eq _ hf.injective)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Homeomorph.openLC [OpenLC Y] (e : X ≃ₜ Y) : OpenLC X :=
  e.isOpenEmbedding.openLC

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsOpen.openLC [OpenLC X] {s : Set X} (hs : IsOpen s) : OpenLC s :=
  hs.isOpenEmbedding_subtypeVal.openLC

theorem OpenLC.local (h : ∀ x : X, ∃ s : Set X, x ∈ s ∧ IsOpen s ∧ OpenLC s) :
    OpenLC X := by
  apply OpenLC.of_forall
  intro x U hU
  obtain ⟨s,hx,hs,hc⟩ := h x
  obtain ⟨t, ⟨ht, ht', ht''⟩, hu⟩ :=
    (OpenLC.basis (⟨x,hx⟩ : s)).mem_iff.mp (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  exact ⟨_, image_subset_iff.mpr hu, ⟨_,ht,rfl⟩, hs.isOpenMap_subtype_val _ ht',
    (IsEmbedding.subtypeVal.homeomorphImage t).symm.contractibleSpace⟩

instance [OpenLC X] [OpenLC Y] : OpenLC (X × Y) := by
  apply OpenLC.of_forall
  rintro ⟨x,y⟩ U hU
  rw [nhds_prod_eq] at hU
  obtain ⟨⟨s,t⟩, ⟨⟨hx,hs,hc⟩,⟨hy,ht,hd⟩⟩, h⟩ :=
    ((OpenLC.basis x).prod (OpenLC.basis y)).mem_iff.mp hU
  exact ⟨_, h, ⟨hx,hy⟩, hs.prod ht, (Homeomorph.Set.prod s t).contractibleSpace⟩

instance (priority := low) {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    OpenLC E := by
  apply OpenLC.of_forall
  intro x U hU
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨_, h, Metric.mem_ball_self hr, Metric.isOpen_ball,
    (convex_ball x r).contractibleSpace (Metric.nonempty_ball.mpr hr)⟩

instance (priority := low) [DiscreteTopology X] : OpenLC X :=
  .of_forall fun x _ hU ↦
    ⟨{x}, singleton_subset_iff.mpr (mem_of_mem_nhds hU), rfl,
      isOpen_discrete _, inferInstance⟩

/-- A pullback square of topological spaces.
```
 P --a--> X
 b        p
 Y --f--> Z
```
-/
structure TopPB (a : P → X) (b : P → Y) (p : X → Z) (f : Y → Z) : Prop where
  continuous_fst : Continuous a
  continuous_snd : Continuous b
  continuous_right : Continuous p
  continuous_bottom : Continuous f
  w (u) : p (a u) = f (b u)
  exists_lift (x y) : p x = f y → ∃ u, a u = x ∧ b u = y
  ext {u v} : a u = a v → b u = b v → u = v
  continuous {A : Type} [TopologicalSpace A] {g : A → P} :
    Continuous (a ∘ g) → Continuous (b ∘ g) → Continuous g

namespace TopPB

variable {a : P → X} {b : P → Y} {p : X → Z} {f : Y → Z}
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def lift (h : TopPB a b p f) (x y) (w : p x = f y) : P :=
  (h.exists_lift x y w).choose

theorem lift_fst (h : TopPB a b p f) (x y) (w : p x = f y) :
    a (h.lift x y w) = x :=
  (h.exists_lift x y w).choose_spec.1

theorem lift_snd (h : TopPB a b p f) (x y) (w : p x = f y) :
    b (h.lift x y w) = y :=
  (h.exists_lift x y w).choose_spec.2

theorem continuous_iff (h : TopPB a b p f) {g : A → P} :
    Continuous g ↔ Continuous (a ∘ g) ∧ Continuous (b ∘ g) :=
  ⟨fun hg ↦ ⟨h.continuous_fst.comp hg, h.continuous_snd.comp hg⟩, fun w ↦ h.continuous w.1 w.2⟩

theorem continuous_lift (h : TopPB a b p f)
    {x : A → X} {y : A → Y} (hx : Continuous x) (hy : Continuous y)
    (w : ∀ t, p (x t) = f (y t)) : Continuous (fun t ↦ h.lift (x t) (y t) (w t)) :=
  h.continuous (hx.congr fun _ ↦ (h.lift_fst ..).symm) (hy.congr fun _ ↦ (h.lift_snd ..).symm)

theorem flip (h : TopPB a b p f) : TopPB b a f p where
  continuous_fst := h.continuous_snd
  continuous_snd := h.continuous_fst
  continuous_right := h.continuous_bottom
  continuous_bottom := h.continuous_right
  w _ := (h.w _).symm
  exists_lift y x e := (h.exists_lift x y e.symm).imp fun _ g ↦ g.symm
  ext s t := h.ext t s
  continuous s t := h.continuous t s

theorem refl (hp : Continuous p) : TopPB id p p id where
  continuous_fst := continuous_id
  continuous_snd := hp
  continuous_right := hp
  continuous_bottom := continuous_id
  w _ := rfl
  exists_lift x _ e := ⟨x, rfl, e⟩
  ext e _ := e
  continuous e _ := e

theorem paste_horiz {c : A → P} {d : A → B} {g : B → Y}
    (h₁ : TopPB c d b g) (h₂ : TopPB a b p f) :
    TopPB (a ∘ c) d p (f ∘ g) where
  continuous_fst := h₂.continuous_fst.comp h₁.continuous_fst
  continuous_snd := h₁.continuous_snd
  continuous_right := h₂.continuous_right
  continuous_bottom := h₂.continuous_bottom.comp h₁.continuous_bottom
  w u := (h₂.w _).trans (congrArg _ (h₁.w u))
  exists_lift x y e := by
    obtain ⟨v,hv,hv'⟩ := h₂.exists_lift x (g y) e
    obtain ⟨u,hu,hu'⟩ := h₁.exists_lift v y hv'
    exact ⟨u, (congrArg a hu).trans hv, hu'⟩
  ext e e' := h₁.ext (h₂.ext e (by rw [h₁.w, h₁.w, e'])) e'
  continuous e e' := h₁.continuous
    (h₂.continuous e ((h₁.continuous_bottom.comp e').congr fun _ ↦ (h₁.w _).symm)) e'

theorem paste_vert {c : A → B} {d : A → P} {g : B → X}
    (h₁ : TopPB c d g a) (h₂ : TopPB a b p f) :
    TopPB c (b ∘ d) (p ∘ g) f :=
  (h₁.flip.paste_horiz h₂.flip).flip

theorem of_right {c : A → P} {d : A → B} {g : B → Y}
    (h : TopPB (a ∘ c) d p (f ∘ g)) (h₂ : TopPB a b p f)
    (hg : Continuous g) (w : ∀ u, b (c u) = g (d u)) : TopPB c d b g where
  continuous_fst := h₂.continuous h.continuous_fst
    ((hg.comp h.continuous_snd).congr fun _ ↦ (w _).symm)
  continuous_snd := h.continuous_snd
  continuous_right := h₂.continuous_snd
  continuous_bottom := hg
  w := w
  exists_lift v y e := by
    obtain ⟨u,hu,hu'⟩ := h.exists_lift (a v) y ((h₂.w _).trans (congrArg _ e))
    exact ⟨u, h₂.ext hu (by rw [w,hu',e]), hu'⟩
  ext e := h.ext (congrArg a e)
  continuous e := h.continuous (h₂.continuous_fst.comp e)

theorem of_bot {c : A → B} {d : A → P} {g : B → X}
    (h : TopPB c (b ∘ d) (p ∘ g) f) (h₂ : TopPB a b p f)
    (hg : Continuous g) (w : ∀ u, g (c u) = a (d u)) : TopPB c d g a :=
  (h.flip.of_right h₂.flip hg fun u ↦ (w u).symm).flip

theorem bijOn (h : TopPB a b p f) (y : Y) : BijOn a (b ⁻¹' {y}) (p ⁻¹' {f y}) :=
  ⟨fun _ e ↦ (h.w _).trans (congrArg _ e), fun _ e _ e' d ↦ h.ext d (e.trans e'.symm),
   fun x e ↦ (h.exists_lift x y e).imp fun _ z ↦ z.symm⟩

/-- Fiber identification for pullback. -/
def fiber (h : TopPB a b p f) (y : Y) : (b ⁻¹' {y}) ≃ₜ (p ⁻¹' {f y}) where
  toFun u := ⟨a u, (h.bijOn y).mapsTo u.prop⟩
  invFun x := ⟨h.lift x y x.prop, h.lift_snd ..⟩
  left_inv u := by
    apply Subtype.ext
    dsimp
    apply h.ext
    · rw [h.lift_fst]
    · rw [h.lift_snd]
      exact u.prop.symm
  right_inv x := Subtype.ext (h.lift_fst _ _ x.prop)
  continuous_toFun := (h.continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (h.continuous_lift continuous_subtype_val continuous_const _).subtype_mk _

@[simp] theorem coe_fiber (h : TopPB a b p f) (y : Y) (u : b ⁻¹' {y}) :
    (h.fiber y u : X) = a u := rfl

theorem of_bijOn (hp : Continuous p) (hf : Continuous f)
    (hi : IsInducing fun u ↦ (a u, b u))
    (h : ∀ y, BijOn a (b ⁻¹' {y}) (p ⁻¹' {f y})) : TopPB a b p f where
  continuous_fst := hi.continuous.fst
  continuous_snd := hi.continuous.snd
  continuous_right := hp
  continuous_bottom := hf
  w u := (h (b u)).mapsTo (by exact rfl)
  exists_lift _ y e := ((h y).surjOn e).imp fun _ z ↦ z.symm
  ext {u v} e e' := (h (b v)).injOn e' (show v ∈ _ from rfl) e
  continuous e e' := hi.continuous_iff.mpr (e.prodMk e')

private theorem inducing_of_continuous {g : A → B} (hg : Continuous g)
    (h : ∀ {T : Type} [TopologicalSpace T] {u : T → A},
      Continuous (g ∘ u) → Continuous u) : IsInducing g := by
  constructor
  apply le_antisymm (continuous_iff_le_induced.mp hg)
  have : Continuous[TopologicalSpace.induced g inferInstance, _] (id : A → A) :=
    @h A (TopologicalSpace.induced g inferInstance) _ continuous_induced_dom
  exact continuous_id_iff_le.mp this

theorem embedding (h : TopPB a b p f) : IsEmbedding fun u ↦ (a u, b u) where
  injective _ _ e := h.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  toIsInducing := inducing_of_continuous (h.continuous_fst.prodMk h.continuous_snd)
    fun hc ↦ h.continuous hc.fst hc.snd

theorem injective_fst (h : TopPB a b p f) (hf : Injective f) : Injective a :=
  fun _ _ e ↦ h.ext e (hf (by rw [← h.w, ← h.w, e]))

theorem range_fst (h : TopPB a b p f) : range a = p ⁻¹' range f := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨b u, (h.w u).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨_, h.lift_fst _ _ hy.symm⟩

theorem surjective_fst (h : TopPB a b p f) (hf : Surjective f) : Surjective a := by
  rw [← range_eq_univ, h.range_fst, hf.range_eq]
  rfl

theorem isInducing_fst (h : TopPB a b p f) (hf : IsInducing f) : IsInducing a :=
  inducing_of_continuous h.continuous_fst fun hc ↦
    h.continuous hc (hf.continuous_iff.mpr
      ((h.continuous_right.comp hc).congr fun _ ↦ h.w _))

theorem isEmbedding_fst (h : TopPB a b p f) (hf : IsEmbedding f) : IsEmbedding a :=
  ⟨h.isInducing_fst hf.isInducing, h.injective_fst hf.injective⟩

theorem isOpenEmbedding_fst (h : TopPB a b p f) (hf : IsOpenEmbedding f) :
    IsOpenEmbedding a :=
  ⟨h.isEmbedding_fst hf.isEmbedding,
   h.range_fst.symm ▸ hf.isOpen_range.preimage h.continuous_right⟩

theorem isClosedEmbedding_fst (h : TopPB a b p f) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding a :=
  ⟨h.isEmbedding_fst hf.isEmbedding,
   h.range_fst.symm ▸ hf.isClosed_range.preimage h.continuous_right⟩

theorem isOpenMap_fst (h : TopPB a b p f) (hf : IsOpenMap f) : IsOpenMap a := by
  apply IsOpenMap.of_nhds_le
  intro u s hs
  rw [mem_map, h.embedding.nhds_eq_comap, mem_comap] at hs
  obtain ⟨t,ht,hst⟩ := hs
  rw [nhds_prod_eq, mem_prod_iff] at ht
  obtain ⟨v,hv,w,hw,hvw⟩ := ht
  have hm : f '' w ∈ 𝓝 (p (a u)) := (h.w u).symm ▸ hf.image_mem_nhds hw
  apply mem_of_superset (inter_mem hv
    (h.continuous_right.continuousAt.preimage_mem_nhds hm))
  rintro x ⟨hx, y, hy, e⟩
  obtain ⟨z,rfl,rfl⟩ := h.exists_lift x y e.symm
  exact @hst z (hvw ⟨hx,hy⟩)

/-- Standard pullback. -/
abbrev Obj (p : X → Z) (f : Y → Z) := {z : X × Y // p z.1 = f z.2}

def fst (p : X → Z) (f : Y → Z) (u : Obj p f) : X := u.1.1
def snd (p : X → Z) (f : Y → Z) (u : Obj p f) : Y := u.1.2

theorem obj (hp : Continuous p) (hf : Continuous f) :
    TopPB (fst p f) (snd p f) p f where
  continuous_fst := continuous_subtype_val.fst
  continuous_snd := continuous_subtype_val.snd
  continuous_right := hp
  continuous_bottom := hf
  w u := u.2
  exists_lift x y e := ⟨⟨(x,y),e⟩,rfl,rfl⟩
  ext e e' := Subtype.ext (Prod.ext e e')
  continuous e e' := continuous_induced_rng.mpr (e.prodMk e')

theorem restrictPreimage (hp : Continuous p) (s : Set Z) :
    TopPB Subtype.val (s.restrictPreimage p) p Subtype.val where
  continuous_fst := continuous_subtype_val
  continuous_snd := hp.restrictPreimage
  continuous_right := hp
  continuous_bottom := continuous_subtype_val
  w _ := rfl
  exists_lift x y e := ⟨⟨x, show p x ∈ s from e.symm ▸ y.prop⟩, rfl, Subtype.ext e⟩
  ext e _ := Subtype.ext e
  continuous e _ := continuous_induced_rng.mpr e

theorem isHomeomorph_fst (h : TopPB a b p f) (hf : IsHomeomorph f) :
    IsHomeomorph a :=
  ⟨h.continuous_fst, h.isOpenMap_fst hf.isOpenMap,
    h.injective_fst hf.injective, h.surjective_fst hf.surjective⟩

theorem of_isHomeomorph (hp : Continuous p) (ha : IsHomeomorph a) (hf : IsHomeomorph f)
    (w : ∀ u, p (a u) = f (b u)) : TopPB a b p f where
  continuous_fst := ha.continuous
  continuous_snd := hf.isInducing.continuous_iff.mpr ((hp.comp ha.continuous).congr w)
  continuous_right := hp
  continuous_bottom := hf.continuous
  w := w
  exists_lift x y e := by
    obtain ⟨u,rfl⟩ := ha.surjective x
    exact ⟨u,rfl,hf.injective ((w u).symm.trans e)⟩
  ext e _ := ha.injective e
  continuous e _ := ha.isInducing.continuous_iff.mpr e

/-- Factor horizontal arrow when the bottom arrow factors through
the bottom arrow of a second pullback. -/
theorem factor (h : TopPB a b p f) {c : A → X} {d : A → B}
    {g : B → Z} (h₂ : TopPB c d p g) {i : Y → B}
    (hi : Continuous i) (w : ∀ y, f y = g (i y)) :
    ∃ j, TopPB j b d i ∧ ∀ u, a u = c (j u) := by
  have hf : f = g ∘ i := funext w
  subst f
  let j u := h₂.lift _ _ (h.w u)
  have w' : ∀ u, a u = c (j u) := fun u ↦ (h₂.lift_fst _ _ (h.w u)).symm
  exact ⟨j, of_right ((show a = c ∘ j from funext w') ▸ h) h₂ hi
    (fun u ↦ h₂.lift_snd _ _ (h.w u)), w'⟩

/-- Product square. -/
theorem prod (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopPB Prod.fst Prod.snd (fun _ : X ↦ ()) (fun _ : Y ↦ ()) where
  continuous_fst := _root_.continuous_fst
  continuous_snd := _root_.continuous_snd
  continuous_right := continuous_const
  continuous_bottom := continuous_const
  w _ := rfl
  exists_lift x y _ := ⟨(x,y),rfl,rfl⟩
  ext := Prod.ext
  continuous e e' := e.prodMk e'

theorem factor_isHomeomorph (h : TopPB a b p f) {c : A → X} {d : A → Y}
    (h₂ : TopPB c d p f) {i : P → A} (w₁ : ∀ u, c (i u) = a u)
    (w₂ : ∀ u, d (i u) = b u) : IsHomeomorph i :=
  (of_right (show TopPB (c ∘ i) b p (f ∘ id) from
      (show c ∘ i = a from funext w₁) ▸ h) h₂ continuous_id w₂).isHomeomorph_fst .id

theorem prodMk (ha : IsHomeomorph fun u ↦ (a u, b u)) :
    TopPB a b (fun _ ↦ ()) (fun _ ↦ ()) :=
  (of_isHomeomorph (_root_.continuous_snd (X := X) (Y := Y)) ha
    IsHomeomorph.id (fun _ ↦ rfl)).paste_horiz (prod X Y)

theorem isHomeomorph_prodMk (h : TopPB a b (fun _ ↦ ()) (fun _ ↦ ())) :
    IsHomeomorph fun u ↦ (a u, b u) :=
  h.factor_isHomeomorph (prod X Y) (fun _ ↦ rfl) (fun _ ↦ rfl)

end TopPB

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
