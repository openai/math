module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Cropping a column

Given a subobject P in Hᵈ, truncate the complex through d keeping
at d the cycles over P. Constructed as the preimage of P in opcycles,
then characterized by a lifting property. Includes functoriality and
the criterion for quasi-isomorphisms between such columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Layers

open BSDSpec.Laurent BSDSpec.Laurent.Layers Impact Subobject

variable {D : Type 1} [LargeCategory D] [Abelian D]

structure Crop (d : ℤ) {Y : Cpx D} (P : Subobject (Y.homology d)) where
  sub : Cpx D
  inc : sub ⟶ Y
  isCrop : IsCrop d P inc


namespace Crop

variable (d : ℤ) {Y : Cpx D} (P : Subobject (Y.homology d))

def slots (i : ℤ) : Subobject (Y.X i) :=
  if h : d = i then
    h ▸ (P.push (Y.homologyι d)).pull (Y.pOpcycles d)
  else
    if i < d then ⊤ else ⊥

lemma mid : slots d P d = (P.push (Y.homologyι d)).pull (Y.pOpcycles d) := by simp [slots]
lemma low {i} (h : i < d) : slots d P i = ⊤ := by simp [slots, h.ne', h]
lemma high {i} (h : d < i) : slots d P i = ⊥ := by simp [slots, h.ne, h.not_gt]

lemma forms : Y.IsSub (slots d P) := by
  apply IsSub.mkUp
  intro i
  rcases lt_trichotomy i d with lt|eq|gt
  · rcases lt_or_eq_of_le (show i+1 ≤ d by omega) with lt'|rfl
    · rw [low _ _ lt']; exact .top _ _
    · rw [mid, ← MapsTo.comp_pull, d_pOpcycles]
      exact .zero _ _
  · subst i
    rw [mid, ← Y.p_fromOpcycles]
    apply (MapsTo.pull _ _).comp
    rw [← MapsTo.comp_push, homologyι_comp_fromOpcycles]
    exact .zero _ _
  · rw [high _ _ gt]; exact .bot _ _

lemma high_zero {i} (hi : d < i) :
    IsZero ((forms d P).complex.X i) := by
  change IsZero (slots d P i : D)
  rw [high _ _ hi]
  exact .of_mono_eq_zero (⊥ : Subobject (Y.X i)).arrow (by simp)

lemma low_iso {i} (hi : i < d) :
    IsIso ((forms d P).ι.f i) := by
  change IsIso (slots d P i).arrow
  rw [low _ _ hi]
  infer_instance

lemma low_exact {i} (hi : i < d) :
    IsZero ((forms d P).quotient.homology i) := by
  apply ExactAt.isZero_homology
  apply ExactAt.of_isZero
  change IsZero (cokernel (slots d P i).arrow)
  rw [low _ _ hi]
  exact isZero_cokernel_of_epi _

lemma mono (i) : Mono (homologyMap (forms d P).ι i) := by
  rcases le_or_gt i d with hi | hi
  · exact ((forms d P).isSES.exact₁' (i-1) i (by omega)).mono_iff.mpr
      ((low_exact d P (by omega)).eq_of_src _ _)
  · exact (ExactAt.of_isZero (high_zero d P hi)).isZero_homology.mono _

lemma iso {i} (hi : i < d) : IsIso (homologyMap (forms d P).ι i) := by
  have := mono d P i
  have := ((forms d P).isSES.exact₂ i).epi_iff.mpr ((low_exact d P hi).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma push_square {X : Cpx D} (f : X ⟶ Y) (h : IsZero (X.X (d+1))) :
    (imageSubobject (homologyMap f d)).push (Y.homologyι d) =
      (imageSubobject (f.f d)).push (Y.pOpcycles d) := by
  have := X.isIso_homologyι d (d+1) (by simp) (h.eq_of_tgt _ _)
  rw [← Subobject.image_comp, ← Subobject.image_comp, homologyι_naturality,
    ← p_opcyclesMap, Subobject.image_comp, Subobject.image_comp,
    image_eq_top_iff.mpr (inferInstance : Epi (X.homologyι d)),
    image_eq_top_iff.mpr (inferInstance : Epi (X.pOpcycles d))]

lemma image_mid : imageSubobject (homologyMap (forms d P).ι d) = P := by
  apply push_injective (Y.homologyι d)
  rw [push_square _ _ (high_zero _ _ (by omega))]
  change (imageSubobject (slots d P d).arrow).push _ = _
  rw [imageSubobject_mono, mk_arrow, mid, push_pull_of_epi]

lemma factor_mid {X : Cpx D} (f : X ⟶ Y) (h : IsZero (X.X (d+1)))
    (hf : imageSubobject (homologyMap f d) ≤ P) :
    (slots d P d).Factors (f.f d) := by
  rw [← image_le_iff, mid, ← push_le_iff_le_pull, ← push_square _ _ h]
  exact push_mono _ hf

lemma works : IsCrop d P (forms d P).ι where
  zero _ := high_zero d P
  mono := inferInstance
  low _ := low_iso d P
  hmono := mono d P
  hlow _ := iso d P
  image := image_mid d P
  exists_lift f h hf := by
    refine ⟨_, (forms d P).lift_ι f ?_⟩
    intro i
    rcases lt_trichotomy i d with lt|rfl|gt
    · rw [low _ _ lt, ← image_le_iff]
      exact le_top
    · exact factor_mid _ P f (h _ (by omega)) hf
    · rw [(h _ gt).eq_of_src (f.f i) 0]
      rw [← image_le_iff, image_eq_bot_iff.mpr rfl]; exact bot_le

instance : Nonempty (Crop d P) :=
  ⟨⟨_,_,works d P⟩⟩

end Crop

def crop (d : ℤ) {Y : Cpx D} (P : Subobject (Y.homology d)) : Crop d P :=
  Classical.ofNonempty

end BSD.P3.Layers

namespace BSDSpec.Laurent.Layers.IsCrop
open Impact Subobject

variable {D : Type 1} [LargeCategory D] [Abelian D] {d : ℤ}
  {X Y X' Y' T : Cpx D} {P : Subobject (Y.homology d)} {P' : Subobject (Y'.homology d)}
  {ι : X ⟶ Y} {ι' : X' ⟶ Y'}
  (h : IsCrop d P ι) (h' : IsCrop d P' ι')

include h

lemma zero_homology (i) (hi : d < i) : IsZero (X.homology i) :=
  (ExactAt.of_isZero (h.zero i hi)).isZero_homology

lemma iso_of_top (hp : P = ⊤) (i) (hi : i ≤ d) :
    IsIso (homologyMap ι i) := by
  rcases hi.lt_or_eq with hi|rfl
  · exact h.hlow i hi
  · have := image_eq_top_iff.mp (h.image.trans hp)
    have := h.hmono i
    exact isIso_of_mono_of_epi _

def lift (f : T ⟶ Y) (hT : ∀ i, d < i → IsZero (T.X i))
    (hf : imageSubobject (homologyMap f d) ≤ P) : T ⟶ X :=
  (h.exists_lift f hT hf).choose

@[reassoc]
lemma lift_inc (f : T ⟶ Y) (hT hf) :
    h.lift f hT hf ≫ ι = f :=
  (h.exists_lift f hT hf).choose_spec

def map (f : Y ⟶ Y') (hf : P.push (homologyMap f d) ≤ P') : X ⟶ X' :=
  h'.lift (ι ≫ f) h.zero (by rw [homologyMap_comp, Subobject.image_comp, h.image]; exact hf)

include h'

@[reassoc]
lemma map_inc (f : Y ⟶ Y') (hf : P.push (homologyMap f d) ≤ P') :
    h.map h' f hf ≫ ι' = ι ≫ f :=
  h'.lift_inc ..

lemma quasi (f : Y ⟶ Y') (g : X ⟶ X') (sq : g ≫ ι' = ι ≫ f)
    (low : ∀ i, i < d → IsIso (homologyMap f i))
    (top : Mono (homologyMap f d))
    (hp : P.push (homologyMap f d) = P') :
    QuasiIso g := by
  refine ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap ..).mpr ?_⟩
  have s := homologyMap_square sq i
  rcases lt_trichotomy i d with lt|rfl|gt
  · have := h.hlow i lt
    have := h'.hlow i lt
    have := low i lt
    rw [← isIso_comp_right_iff _ (homologyMap ι' i), s]
    infer_instance
  · have := h.hmono i
    have := h'.hmono i
    have hm : Mono (homologyMap g i) := mono_of_mono_fac s
    have ep : Epi (homologyMap g i) := by
      rw [← image_eq_top_iff]
      apply push_injective (homologyMap ι' i)
      rw [← Subobject.image_comp, s, Subobject.image_comp, h.image, hp, push_top, h'.image]
    exact isIso_of_mono_of_epi _
  · exact (h.zero_homology i gt).isIso (h'.zero_homology i gt) _

end BSDSpec.Laurent.Layers.IsCrop

namespace BSD.P3.Layers
open BSDSpec.Laurent.Layers Subobject Replay

/-! ### Wing functoriality -/

variable {V : Type} {E : Type 1} [LargeCategory E] [Preadditive E]
  {D : Type 1} [LargeCategory D] [Abelian D]

abbrev Tops (X : Wing V E D) (d : ℤ) :=
  (a : (Leg V)ᵒᵖ) → (x : E) → Subobject (((X.obj a).obj x).homology d)

variable {X Y : Wing V E D} {d : ℤ}

structure Stable (P : Tops X d) : Prop where
  horiz (a) {x y : E} (f : x ⟶ y) :
    MapsTo (homologyMap ((X.obj a).map f) d) (P a x) (P a y)
  vert {a b} (u : a ⟶ b) (x) :
    MapsTo (homologyMap ((X.map u).app x) d) (P a x) (P b x)

namespace Stable

variable {P : Tops X d} (p : Stable P) (c : ∀ a x, Crop d (P a x))

def piece (a : (Leg V)ᵒᵖ) : E ⥤ CochainComplex D ℤ where
  obj x := (c a x).sub
  map {x y} f := (c a x).isCrop.map (c a y).isCrop _ (p.horiz a f)
  map_id x := by
    have := (c a x).isCrop.mono
    rw [← cancel_mono (c a x).inc, IsCrop.map_inc, (X.obj a).map_id, Category.comp_id,
      Category.id_comp]
  map_comp {x y z} f g := by
    have := (c a z).isCrop.mono
    rw [← cancel_mono (c a z).inc, IsCrop.map_inc, Category.assoc, IsCrop.map_inc,
      IsCrop.map_inc_assoc, Functor.map_comp]

def link {a b} (u : a ⟶ b) : p.piece c a ⟶ p.piece c b where
  app x := (c a x).isCrop.map (c b x).isCrop _ (p.vert u x)
  naturality x y f := by
    dsimp only [piece]
    have := (c b y).isCrop.mono
    rw [← cancel_mono (c b y).inc, Category.assoc, IsCrop.map_inc, IsCrop.map_inc_assoc,
      Category.assoc, IsCrop.map_inc, IsCrop.map_inc_assoc, (X.map u).naturality]

def row : Wing V E D where
  obj := p.piece c
  map := p.link c
  map_id a := NatTrans.ext (funext fun x ↦ by
    dsimp only [link, piece, NatTrans.id_app]
    have := (c a x).isCrop.mono
    rw [← cancel_mono (c a x).inc, IsCrop.map_inc, X.map_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp])
  map_comp {a b t} u v := NatTrans.ext (funext fun x ↦ by
    dsimp only [link, piece, NatTrans.comp_app]
    have := (c t x).isCrop.mono
    rw [← cancel_mono (c t x).inc, IsCrop.map_inc, Category.assoc, IsCrop.map_inc,
      IsCrop.map_inc_assoc, X.map_comp, NatTrans.comp_app])

lemma ready (h : Ready X) : Ready (p.row c) where
  add a := ⟨by
    intro x y f g
    dsimp +instances only [row, piece]
    have := (c a y).isCrop.mono
    have := h.add a
    rw [← cancel_mono (c a y).inc, IsCrop.map_inc, Preadditive.add_comp, IsCrop.map_inc,
      IsCrop.map_inc, (X.obj a).map_add, Preadditive.comp_add]⟩
  late a x i hi := by
    have := (c a x).isCrop.mono
    change IsZero ((c a x).sub.X i)
    exact .of_mono ((c a x).inc.f i) (h.late a x i hi)

def clip (p : Stable P) (h : Ready X) : Clip X d P :=
  let c := fun a x ↦ crop d (P a x)
  { cut := p.row c
    ready := p.ready c h
    inc := {
      app := fun a ↦ {
        app := fun x ↦ (c a x).inc
        naturality := fun x y f ↦
          (c a x).isCrop.map_inc (c a y).isCrop _ (p.horiz a f) }
      naturality := fun a b u ↦ NatTrans.ext (funext fun x ↦
        (c a x).isCrop.map_inc (c b x).isCrop _ (p.vert u x)) }
    crop := fun a x ↦ (c a x).isCrop }

omit [Preadditive E] in
lemma top : Stable (X := X) (d := d) (fun _ _ ↦ ⊤) where
  horiz _ := fun _ ↦ .top _ _
  vert _ _ := .top _ _

end Stable

namespace Pair

variable {F : V → Type 1} [∀ v, LargeCategory (F v)] {res : ∀ v, E ⥤ F v}
  {art pg : Side res D} {e : Route art pg}

omit [Preadditive E] in
lemma stable (e : Route art pg) (d : ℤ) : Stable (e.wingImage d) where
  horiz a x y f := by
    rw [MapsTo, Route.wingImage, Route.wingImage, ← Subobject.image_comp,
      ← homologyMap_square ((e.wing.app a).naturality f), Subobject.image_comp]
    exact push_le_image _ _
  vert u x := by
    rw [MapsTo, Route.wingImage, Route.wingImage, ← Subobject.image_comp,
      ← homologyMap_square (NatTrans.congr_app (e.wing.naturality u) x), Subobject.image_comp]
    exact push_le_image _ _

variable (A : Clip art.wing d (fun _ _ ↦ ⊤)) (B : Clip pg.wing d (e.wingImage d))

def atSlot (a : (Leg V)ᵒᵖ) (x : E) : (A.cut.obj a).obj x ⟶ (B.cut.obj a).obj x :=
  (A.crop a x).map (B.crop a x) ((e.wing.app a).app x) (push_top _).le

@[reassoc]
lemma square (a : (Leg V)ᵒᵖ) (x : E) :
    atSlot A B a x ≫ (B.inc.app a).app x =
      (A.inc.app a).app x ≫ (e.wing.app a).app x :=
  (A.crop a x).map_inc ..

lemma natural {a b : (Leg V)ᵒᵖ} {x y : E} {u v}
    {r : (A.cut.obj a).obj x ⟶ (A.cut.obj b).obj y}
    {s : (B.cut.obj a).obj x ⟶ (B.cut.obj b).obj y}
    (hr : r ≫ (A.inc.app b).app y = (A.inc.app a).app x ≫ u)
    (hs : s ≫ (B.inc.app b).app y = (B.inc.app a).app x ≫ v)
    (h : u ≫ (e.wing.app b).app y = (e.wing.app a).app x ≫ v) :
    r ≫ atSlot A B b y = atSlot A B a x ≫ s := by
  have := (B.crop b y).mono
  rw [← cancel_mono ((B.inc.app b).app y), Category.assoc, square, ← Category.assoc,
    hr, Category.assoc, h, Category.assoc, hs, square_assoc]

def pack (h : Low e d) : Cutaway e d where
  src := A
  pages := B
  map := {
    app := fun a ↦ {
      app := atSlot A B a
      naturality := fun _ _ f ↦ natural A B ((A.inc.app a).naturality f)
        ((B.inc.app a).naturality f) ((e.wing.app a).naturality f) }
    naturality := fun _ _ u ↦ NatTrans.ext (funext fun x ↦ natural A B
      (NatTrans.congr_app (A.inc.naturality u) x) (NatTrans.congr_app (B.inc.naturality u) x)
      (NatTrans.congr_app (e.wing.naturality u) x)) }
  square := NatTrans.ext (funext fun a ↦ NatTrans.ext (funext (square A B a)))
  quasi a x := (A.crop a x).quasi (B.crop a x) _ _ (square A B a x)
    (by rcases a with ⟨_|v⟩; exact h.center_low x; exact h.zone_low v _)
    (by rcases a with ⟨_|v⟩; exact h.center_top x; exact h.zone_top v _)
    (push_top _)

def cutaway (ha : Ready art.wing) (hb : Ready pg.wing) (h : Low e d) : Cutaway e d :=
  pack (Stable.top.clip ha) ((stable e d).clip hb) h

end Pair

end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
