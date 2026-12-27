module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TripCuff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Bracket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pulse.Audit

/-!
# Warp

Show the endpoint compatibility in Bracket. By ribbon compatibility,
stacking on the active unary system, restricting and reading to the
square arch slot amounts to first reading on the active unary
arch slot. Apply to rectangular grades (both plain and padded).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log Couple

variable {R : Realization} {q : Couple} [R.World] {ℓ : Nat.Primes}
    (t : q.Sight R ℓ)

namespace Couple.Sight

section
variable {A A' : Rooms t.SX} {B B' : Rooms t.SY} {C C₀ C' : t.Halls}
  {X X' : RawOver (q.left R)} {Y Y' : RawOver (q.right R)}
  {a a' b b' : Pole} {d d' : STw ℓ Bool}

abbrev lane {U : Sense R ℓ Unit} (M : Rooms U) (a : Pole) :=
  (Γ M).obj (STw.path ℓ a)

def saddle (s : t.StackOf A B C) (i : C ≅ C₀) (h : d = shape ℓ a b) :
    t.tensor.day.obj (lane A a) (lane B b) ≅ (Γ C₀).obj d :=
  s.app _ _ ≪≫ (Γ C).mapIso (eqToIso (t.join_eq h)) ≪≫
    (sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj _).mapIso i

variable {s : t.StackOf A B C} {s' : t.StackOf A' B' C'}
    (i : C ≅ C₀) (h : d = shape ℓ a b) (h' : d' = shape ℓ a' b')
    (u : t.δx.obj X ≅ lane A' a') (v : t.δy.obj Y ≅ lane B' b')
    {α : A ⟶ A'} {β : B ⟶ B'} {γ : C₀ ⟶ C'}
    (r : s.NatRel s' α β (i.hom ≫ γ))
    (j : a ≤ a') (k : b ≤ b') (l : d ≤ d')

abbrev legMap {U : Sense R ℓ Unit} {M N : Rooms U}
    (f : M ⟶ N) (j : a ≤ a') : lane M a ⟶ lane N a' :=
  (Γmap f).app _ ≫ (Γ _).go ((STw.path ℓ).monotone' j)

include r
@[reassoc]
lemma saddle_read :
    (t.saddle s i h).hom ≫ (Γmap γ).app _ ≫ (Γ C').go l ≫
      (t.display s' u v h').inv ≫ (t.cleave X Y).hom =
    t.tensor.day.map (legMap α j ≫ u.inv) (legMap β k ≫ v.inv) := by
  cases t.join_eq h
  cases t.join_eq h'
  rw [display_join, saddle]
  simp only [eqToIso_refl, CategoryTheory.Functor.mapIso_refl, Iso.refl_trans,
    touch, Iso.trans_hom,Iso.trans_inv, BiAdd.iso_inv, Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  let H := sectionsFunctor Bool (STw ℓ Bool) (Obj t.S.P) ⋙ (evaluation _ _).obj (t.joinAt a b)
  have e : H.map i.hom ≫ (Γmap γ).app _ = (Γmap (i.hom ≫ γ)).app _ := (H.map_comp _ _).symm
  erw [← Category.assoc (H.map i.hom),e, ← r.comm_assoc,
    ← s'.naturality_assoc (((STw.path ℓ).monotone' j))
      (((STw.path ℓ).monotone' k)),Iso.hom_inv_id_assoc,
    ← BiAdd.map_comp, ← BiAdd.map_comp]
  rfl


include j k
lemma saddle_map
    {C₁ : t.Halls} {γ₁ : C₀ ⟶ C₁} {γ₂ : C₁ ⟶ C'}
    (c : γ₁ ≫ γ₂ = γ)
    (x : X ⟶ X') (y : Y ⟶ Y')
    {f g}
    (hf : legMap α j ≫ u.inv ≫ t.δx.map x = f)
    (hg : legMap β k ≫ v.inv ≫ t.δy.map y = g) :
    (t.saddle s i h).hom ≫
      ((Γmap γ₁).app _ ≫ (Γmap γ₂).app _ ≫ (Γ C').go l ≫
        (t.display s' u v h').inv ≫ t.δ.map ((q.K R).map x y)) ≫
      (t.cleave X' Y').hom =
    t.tensor.day.map f g := by
  have e : (Γmap γ₁).app d ≫ (Γmap γ₂).app d = (Γmap γ).app d := by
    rw [← c]
    exact ((sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj d).map_comp _ _).symm
  simp only [Category.assoc]
  rw [← Category.assoc ((Γmap γ₁).app d),e,t.cleave_hom,t.saddle_read_assoc i h h' u v r j k l,
    ← BiAdd.map_comp, ← hf, ← hg]
  simp only [legMap,Category.assoc]

end

abbrev loom :=
  t.SX.stack xE yE t.xSub t.ySub t.sep

lemma loomX (x : Wrd Unit) {P Q} (h : Q = step false P) :
    (t.loom x 1).Descends [P] [] [Q] :=
  t.SX.stack_descends _ _ _ _ _ _ _
    (Sense.regular_one _ _ _) (QSlot.regular_nil _) (Sense.regular_one _ _ _)
    (show ∀ l, l ∈ [Q] ↔ l ∈ [step false P] by simp [h])

lemma loomY (y : Wrd Unit) {P Q} (h : Q = step true P) :
    (t.loom 1 y).Descends [] [P] [Q] :=
  t.SX.stack_descends _ _ _ _ _ _ _
    (QSlot.regular_nil _) (Sense.regular_one _ _ _) (Sense.regular_one _ _ _)
    (show ∀ l, l ∈ [Q] ↔ l ∈ [step true P] by simp [h])

end Couple.Sight

open Sense Couple.Sight
variable {i : Bool} (T : Primary) (S : Sense R ℓ Unit)

namespace Port

abbrev taste (p : Port i) (k : T.obj.ι) :=
  S.π (p.script T) [p.slitK ℓ] ≫ S.prismR [p.slitK ℓ] (p.script T) () k


lemma spectator_leg (a : Pole) {Y} (f : (R.sWire S.dir).obj a ⟶ Y) :
    legMap (S.π 1 [] ≫ 𝟙 _) (le_refl a) ≫ (S.breeze.app a).inv ≫
      (Obj.toReps S.breezeOver).map f =
    ((S.breeze.app a).inv ≫ (Obj.toReps S.breezeOver).map f) ≫ 𝟙 _ := by
  erw [Category.comp_id,legMap,Category.comp_id,π,QSlot.π_nil,Γmap,
    CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp]
  simp
  exact Category.id_comp _

lemma reel (a : Pole) {Y} (f : (R.sWire S.dir).obj a ⟶ Y) (g : Y ⟶ _)
    (e : g ≫ f = 𝟙 _) :
    ((Obj.toReps S.breezeOver).map g ≫ (S.breeze.app a).hom) ≫
      ((S.breeze.app a).inv ≫ (Obj.toReps S.breezeOver).map f) = 𝟙 _ := by
  rw [Category.assoc,Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,e,
    CategoryTheory.Functor.map_id]

namespace Good
variable {p : Port i} (h : p.Good)
include h

lemma rise : p.D i ≤ p.boosted i := by
  rw [boosted_i]
  exact le_add_of_nonneg_right h.pad_nn

lemma bound :
    t.S.ArchBound [h.halt.guardK ℓ] i (widthCut (p.s i) (p.t i)) := by
  have e : h.halt.guardK ℓ = STw.ordPin ℓ i
      (WKey.duration (.infinite ()) (widthCut (p.s i) (p.t i))) := by
    apply Subtype.ext
    rw [h.step_eq, Files.step_val p.slit_files, slit, AP, Pane.band_depth]
    exact STw.ofTT_unary ..
  rw [e]
  exact fun _ => QSlot.Restr.refl _ _

abbrev risePair := (xyRay ℓ).monotone' h.halt.le

lemma taste_leg (k : T.obj.ι) :
    legMap (p.taste T S k) h.rise ≫ (S.breeze.flashIso p.slit_files).inv ≫
      (Obj.toReps S.breezeOver).map (𝟙 _) = 𝟙 _ ≫ p.weft T S k := by
  have e : (Γ (S.slot 1 [p.slitK ℓ])).go ((STw.path ℓ).monotone' h.rise) ≫
      (S.breeze.flashIso p.slit_files).inv = (p.aperture S).inv := by
    apply (cancel_epi (p.aperture S).hom).mp
    erw [Iso.hom_inv_id, ← Category.assoc, aperture, Through.flashIso_hom,
      S.breeze.flash_go p.slit_plain p.slit_files h.rise,
      ← S.breeze.flashIso_hom p.slit_files,Iso.hom_inv_id]
  erw [Category.id_comp,CategoryTheory.Functor.map_id,Category.comp_id,
    legMap,Category.assoc,e,taste,Γmap,CategoryTheory.Functor.map_comp,NatTrans.comp_app,
    Category.assoc]
  rfl

end Good

lemma entryX (p : Port false) :
    xyRay ℓ p.halt.d = shape ℓ (p.D false) (p.boosted true) := by
  rw [show p.boosted true = p.D true from p.boosted_spec]
  exact xy_boost ..

lemma entryY (p : Port true) :
    xyRay ℓ p.halt.d = shape ℓ (p.boosted false) (p.D true) := by
  rw [show p.boosted false = p.D false from p.boosted_spec]
  exact xy_boost ..

namespace Good

lemma warpX {p : Port false} (h : p.Good) :
    h.WarpX t T := by
  let i := t.S.ribbonIso [] (.rUnit ((p.script T).reaxis xE))
  let u := t.saddle (t.loom (p.script T) 1) i p.entryX
  let r := p.rd R q.y true
  have e := reel t.SY _ r _ ((h.clear true).retrace R q.y)
  refine Duet.tensor t.tensor.day (p.weft T t.SX) (fun _ => 𝟙 _) u _ _ _ _
    (Category.id_comp (𝟙 _)) e ?_
  intro k
  have n := t.SX.prism_square_left xE yE t.xSub t.ySub t.sep (unary_axes (p.script T)) k
    (t.SX.arch_bound p.slit_files) (h.bound t)
    (t.loomX _ h.step_eq) (t.loomX _ h.step_eq) (t.descX h.step_eq)
  have z := t.saddle_map i p.entryX p.entry (t.SX.breeze.flashIso p.slit_files) (t.SY.breeze.app _)
    n h.rise le_rfl h.risePair rfl (𝟙 _) r (h.taste_leg T t.SX k) (spectator_leg t.SY _ r)
  exact z

lemma warpY {p : Port true} (h : p.Good) :
    h.WarpY t T := by
  let i := t.S.ribbonIso [] (.lUnit ((p.script T).reaxis yE))
  let u := t.saddle (t.loom 1 (p.script T)) i p.entryY
  let r := p.rd R q.x false
  have e := reel t.SX _ r _ ((h.clear false).retrace R q.x)
  refine Duet.tensor t.tensor.day (fun _ => 𝟙 _) (p.weft T t.SY) u _ _ _ _
    e (Category.id_comp (𝟙 _)) ?_
  intro k
  have n := t.SX.prism_square_right xE yE t.xSub t.ySub t.sep (unary_axes (p.script T)) k
    (t.SY.arch_bound p.slit_files) (h.bound t)
    (t.loomY _ h.step_eq) (t.loomY _ h.step_eq) (t.descY h.step_eq)
  have z := t.saddle_map i p.entryY p.entry (t.SX.breeze.app _) (t.SY.breeze.flashIso p.slit_files)
    n le_rfl h.rise h.risePair rfl r (𝟙 _) (spectator_leg t.SX _ r) (h.taste_leg T t.SY k)
  exact z

end Port.Good

lemma warps : Warps t T :=
  ⟨Port.Good.warpX t T,Port.Good.warpY t T⟩

/-! ## Final transfer results -/

variable (R)

theorem Square.post_impl : Square.Post R T := by
  intro I b q m h
  let Q := fun i => (q i).toCouple
  obtain ⟨f,xf,v⟩ := tickets (b := b) R Q (m.outward m.t m.u) (fun i => (h i).quick_good)
  obtain ⟨F,xF,w⟩ := tickets (b := b) R Q (m.outward m.t' m.u') (fun i => (h i).full_good)
  obtain ⟨g,xg,r⟩ := tickets (b := b) R Q m.inward (fun i => (h i).inward_good)
  exact ⟨fun i =>
    { f := f i
      F := F i
      g := g i
      short := (h i).shorten (v i) (w i)
      there := (w i).can_go (fun _ t => warps t T)
      back := (r i).can_return (fun _ t => warps t T)
      cancel := fun M => (h i).cancel_ticket M (w i) (r i) },
    xf,xF,xg⟩

theorem Pulse.post_impl : Pulse.Post R T := by
  intro I b q m h
  obtain ⟨g,xg,r⟩ := tickets (b := b) R (fun i => (q i).toCouple) m.spur (fun i => (h i).spur_good)
  exact ⟨fun i =>
    { g := g i
      back := (r i).can_return (fun _ t => warps t T)
      error := fun p n => (h i).bound_eye ((q i).sight R p n) (r i) },
    xg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
