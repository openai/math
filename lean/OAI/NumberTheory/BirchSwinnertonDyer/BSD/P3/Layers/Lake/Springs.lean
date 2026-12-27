module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake.Spray
import OAI.NumberTheory.BirchSwinnertonDyer.Crop


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open BSDSpec.Laurent Impact BSDSpec.Laurent.Layers Replay Opposite

variable {C D : Type 1} [LargeCategory C] [LargeCategory D]
  [Abelian C] [Abelian D]

/-- Functorial cropping available (the only operation on cropped
objects we need to supply). -/
lemma pruner {J : Type 1} [LargeCategory J] (X : J ⥤ Cpx D)
    (P : (j : J) → Subobject ((X.obj j).homology 2))
    (h : ∀ {j k : J} (f : j ⟶ k), (P j).push (homologyMap (X.map f) 2) ≤ P k) :
    ∃ (Z : J ⥤ Cpx D) (u : Z ⟶ X), ∀ j, IsCrop 2 (P j) (u.app j) := by
  -- Reuse piece of stable clip on a constant wing.
  let Y : Wing Empty J D := (Functor.const _).obj X
  have p : Stable (X := Y) (d := 2) (fun _ ↦ P) := {
    horiz _ := h
    vert := fun _ j ↦ by
      change (P j).push (homologyMap (𝟙 _) 2) ≤ P j
      rw [homologyMap_id, Subobject.push_id]
  }
  let c (j) := crop 2 (P j)
  exact ⟨p.piece (fun _ ↦ c) (op .star), ⟨fun j ↦ (c j).inc,
    fun j k f ↦ (c j).isCrop.map_inc (c k).isCrop _ (h f)⟩, fun j ↦ (c j).isCrop⟩

section
variable {J : Type 1} [LargeCategory J] {X Y Z : J ⥤ Cpx D} {d : ℤ}

lemma pruneLift (P : (j : J) → Subobject ((Y.obj j).homology d)) (i : Z ⟶ Y)
    (hi : ∀ j, IsCrop d (P j) (i.app j)) (g : X ⟶ Y)
    (zero : ∀ j n, d < n → IsZero ((X.obj j).X n))
    (image : ∀ j, imageSubobject (homologyMap (g.app j) d) ≤ P j) :
    ∃ h, h ≫ i = g := by
  choose a ha using fun j ↦ (hi j).exists_lift _ (zero j) (image j)
  let h : X ⟶ Z := {
    app := a
    naturality {j k} f := by
      have := (hi k).mono
      rw [← cancel_mono (i.app k), Category.assoc, Category.assoc, i.naturality,
        ha, ← Category.assoc, ha, g.naturality]
  }
  exact ⟨h,NatTrans.ext (funext ha)⟩

lemma pruneAim (g : X ⟶ Y) (hg : ∀ j, Spray (g.app j)) :
    ∃ (Z : J ⥤ Cpx D) (i : Z ⟶ Y) (h : X ⟶ Z),
    (∀ j, IsCrop 2 (imageSubobject (homologyMap (g.app j) 2)) (i.app j)) ∧
    h ≫ i = g ∧ ∀ j, QuasiIso (h.app j) := by
  obtain ⟨Z,i,hi⟩ := pruner Y (fun j ↦ imageSubobject (homologyMap (g.app j) 2)) (by
    intro j k f
    rw [← Subobject.image_comp, ← homologyMap_comp, ← g.naturality, homologyMap_comp]
    exact imageSubobject_comp_le ..)
  obtain ⟨h,fac⟩ := pruneLift _ i hi g (fun j ↦ (hg j).zero) (fun _ ↦ le_rfl)
  exact ⟨Z,i,h,hi,fac, fun j ↦ (hg j).quasi (.of_crop (hi j))
    (hi j).image.symm (NatTrans.congr_app fac j)⟩

end


section

variable {V : Type} {E : Type 1} [LargeCategory E]
  {F : V → Type 1} [∀ v, LargeCategory (F v)] {res : ∀ v, E ⥤ F v}
variable {J : Type 1} [LargeCategory J] {p : J ⥤ E}

/-- Local conditions in a side (as maps of complexes). -/
structure Springs (p : J ⥤ E) (Y : Side res C) where
  water (v : V) : J ⥤ Cpx C
  send (v : V) : water v ⟶ p ⋙ res v ⋙ Y.zone v
  spray (v j) : Spray ((send v).app j)

variable {Y : Side res C} (u : Springs p Y)

abbrev Springs.inlet (v) : u.water v ⟶ p ⋙ Y.center :=
  u.send v ≫ Functor.whiskerLeft p (Y.hook v)

variable (D p) in
/-- Focus on the compact column, over the ticket category J. -/
abbrev beam (V : Type) : Wing V E D ⥤ J ⥤ Cpx D :=
  (evaluation _ _).obj (op .star) ⋙ (Functor.whiskeringLeft _ _ _).obj p

end

variable {V : Type} [Finite V] {E : Type 1} [LargeCategory E]
  [Preadditive E] {F : V → Type 1} [∀ v, LargeCategory (F v)] [∀ v, Preadditive (F v)]
  {res : ∀ v, E ⥤ F v}
  {S : Finset Nat.Primes} {Q : Type} [Group Q] [TopologicalSpace Q]
  {R : V → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
  {loc : ∀ v, R v →ₜ* Q}
  {t : Tableau S loc} {r : Rack S loc res} {art pg : Side res D}
  {e : Route art pg} {d : ℤ}
  (s : Stage t r e d) (hd : 2 ≤ d)
variable {J : Type 1} [LargeCategory J] {p : J ⥤ E}

variable (u : Springs p art)

/-- Allowed conditions sent into raw shifted-local pages. -/
abbrev aim (e : Route art pg) (v) : u.water v ⟶ p ⋙ res v ⋙ pg.zone v :=
  u.send v ≫ Functor.whiskerLeft p (Functor.whiskerLeft (res v) (e.zone v))

def goal (e : Route art pg) (v : V) (j : J) :=
  imageSubobject (homologyMap ((aim u e v).app j) 2)

/-- Incoming arrows and comparison of the conditions. -/
structure Course (s : Stage t r e d) (u : Springs p art) where
  pages : Springs p pg
  crop (v j) : IsCrop 2 (goal u e v j) ((pages.send v).app j)
  flow (v) : u.water v ⟶ pages.water v
  delivered (v) : flow v ≫ pages.send v = aim u e v
  quasi (v j) : QuasiIso ((flow v).app j)
  left (v) : u.water v ⟶ (beam D p V).obj s.cut.src.cut
  right (v) : pages.water v ⟶ (beam D p V).obj s.cut.pages.cut
  left_fac (v) : left v ≫ (beam D p V).map s.cut.src.inc = u.inlet v
  right_fac (v) : right v ≫ (beam D p V).map s.cut.pages.inc = pages.inlet v
  square (v) : left v ≫ (beam D p V).map s.cut.map = flow v ≫ right v

include hd

/-- Incoming arrows, built by cropping page-wise and lifting
to the compact truncations. -/
theorem course : Nonempty (Course s u) := by
  choose Z i flow hi delivered quasi using fun v ↦
    pruneAim (aim u e v) (fun j ↦ (u.spray v j).zone s hd)
  let w : Springs p pg := ⟨Z,i,fun v j ↦ .of_crop (hi v j)⟩

  let B := beam D p V
  have hflow (v) :
      u.inlet v ≫ B.map e.wing = flow v ≫ w.inlet v := by
    change (u.send v ≫ _) ≫ Functor.whiskerLeft p e.center =
      flow v ≫ i v ≫ Functor.whiskerLeft p (pg.hook v)
    rw [← Category.assoc (flow v), delivered, aim, Category.assoc, Category.assoc,
      ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, e.hook]

  choose left hl using fun v ↦
    pruneLift (d := d) (fun _ ↦ ⊤) (B.map s.cut.src.inc)
      (fun j ↦ s.cut.src.crop (op .star) (p.obj j)) (u.inlet v)
      (fun j n hn ↦ (u.spray v j).zero n (hd.trans_lt hn)) (fun _ ↦ le_top)

  have hc (j : J) :
      IsCrop d (imageSubobject (homologyMap ((B.map e.wing).app j) d))
        ((B.map s.cut.pages.inc).app j) :=
    s.cut.pages.crop (op .star) (p.obj j)
  choose right hr using fun v ↦
    pruneLift _ _ hc (w.inlet v)
      (fun j n hn ↦ (w.spray v j).zero n (hd.trans_lt hn))
      (fun j ↦ incoming_image (f := (u.inlet v).app j) (a := (flow v).app j)
        (NatTrans.congr_app (hflow v) j) _)
  refine ⟨⟨w,hi,flow,delivered,quasi,left,right,hl,hr,fun v ↦ ?_⟩⟩
  have : Mono (B.map s.cut.pages.inc) := by
    have h := fun j ↦ (hc j).mono
    exact NatTrans.mono_of_mono_app _
  rw [← cancel_mono (B.map s.cut.pages.inc), Category.assoc, Category.assoc, hr,
    ← B.map_comp, s.cut.square, B.map_comp, ← Category.assoc, hl]
  exact hflow v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
