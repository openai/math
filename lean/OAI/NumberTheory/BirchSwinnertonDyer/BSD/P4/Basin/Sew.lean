module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.WakeSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trine.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Leaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.OpticAccessor

/-!
# Splicing the bundled cone to the arithmetic port
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

attribute [local instance] Abelian.hasFiniteBiproducts

lemma pipAB4 : AB4StarOfSize.{0} (PIP C) := AB4Star.of_AB5Star _

attribute [local instance] pipAB4

lemma binary_seam {A B X Y : C} {f : X ⟶ A} {g : X ⟶ B} {i : A ⟶ Y} {j : B ⟶ Y}
    (h : BinarySES f g i j) (s : BinSum A B) :
    Seam f g i j :=
  (Seam.iff_via _ _ _ _ s.inl_fst s.inl_snd s.inr_fst s.inr_snd s.total
    (s.lift_fst f g) (s.lift_snd f g) (s.inl_desc i j) (s.inr_desc i j)).mpr (h s)

lemma reel_additive [HasLimitsOfSize.{0,0} C] : (B.reel (C := C)).Additive := by
  apply Functor.additive_of_preserves_binary_products

attribute [local instance] reel_additive

lemma port_empty {p : Cfg} [fl : Flooring p] {X : Raw p C} (x : Valid X) : IsZero (x.V.obj ∅) :=
  (IsZero.iff_id_eq_zero _).mpr ((x.V_app ∅).port_ext
    (x.L.empty.eq_of_src ..) (x.R_empty.eq_of_src ..))

lemma reel_port {p : Cfg} [fl : Flooring p] {X : Raw p C} (x : Valid X) :
    IsIso (B.surject x.V) :=
  B.surject_isIso _ (port_empty x)

section
variable [fl : Flooring p.cfg]

/-- Arithmetic port on faces. -/
abbrev fabric := (B.raw J y).V

abbrev fabricMap (f : Y ⟶ Z) := (B.raw J y).vhom (B.raw J z) (B.rawMap J y z f)

abbrev cloth := FaceBig.co (Set.range B.axis) (B.fabric J y)

abbrev clothMap (f : Y ⟶ Z) : B.cloth J y ⟶ B.cloth J z :=
  (FaceBig.functor _).map (B.fabricMap J y z f)

def rollup : B.cloth J y ≅ B.reel.obj (B.fabric J y) :=
  have := B.reel_port (B.raw J y)
  asIso (B.surject (B.raw J y).V)

@[reassoc] lemma rollup_nat (f : Y ⟶ Z) :
    B.clothMap J y z f ≫ (B.rollup J z).hom =
      (B.rollup J y).hom ≫ B.reel.map (B.fabricMap J y z f) :=
  B.surject_nat _

end

variable {B J y z}
namespace Stitch

variable [fl : Flooring p.cfg]

/-- Compatibility with residue readings. -/
def Aligned (d : B.Stitch J y) : Prop :=
  (B.raw J y).GR = d.GX ≫ (B.wake J y).k

variable (d : B.Stitch J y)

lemma aligned_of_see (h : ∀ s I,
    d.gx.app s ≫ (B.ghost J y).see s I = (B.raw J y).gSee (B.play p s) I) :
    d.Aligned :=
  ((B.ghost J y).pre_read (B.foamX J y) (B.raw J y).beamer (B.raw J y).G d.gx h d.GX
    (loom_proj (B.foamG J y) (B.foamX J y) d.gx)).symm

lemma aligned_of_high (h : ∀ (s : B.Rim) I c a, (B.back.rate p).High (B.play p s) c a →
    (B.raw J y).highG (B.play p s) c a ≫ d.gx.app s ≫ (B.ghost J y).see s I =
      IP.const.map ((B.ashRaw J y).see (B.play p s) c a I)) :
    d.Aligned := by
  apply d.aligned_of_see
  intro s I
  apply (B.raw J y).highG_ext'
  filter_upwards with c
  filter_upwards [(B.back.rate p).eventually_high (B.play p s) c] with a ha
  exact (h s I c a ha).trans ((B.raw J y).highG_see _ c a I).symm

end Stitch

private lemma embed_wave {R : Context} (D : Backdrop R) (K : Fog R.R ⥤ C)
    (S : Set Nat.Primes) (Y : Primary)
    {s : Scene} (hs : Here R s.face) (I : Slab) (q : ℝ)
    {a} (h : (D.wide Y s q).High a) (k : Support S a) :
    ((flash K).map ((D.road Y hs).embed q a h (.refl _)) ≫
      (D.road Y hs).toShore.ι K q k) ≫ D.wave K S Y hs I =
        (mist K).map ((cabinAQ R.R).map (D.see Y s I q h)) := by
  rw [assoc, Backdrop.ι_wave, Rec.Ear.flash_map,
    ← Functor.map_comp, Backdrop.embed_listen]
  exact congrArg (mist K).map (id_comp _)

variable (B J y)

lemma rimEmbed_see {s c a} (h : B.paid p s c a) (I) :
    B.rimEmbed J y h ≫ (B.ghost J y).see s I =
      (B.yarnHatch J y h).hom ≫ IP.const.map ((B.ashRaw J y).see (B.play p s) c a I) := by
  rw [ghost_see]
  refine (embed_wave B.back (Air.lee J) p.S Y (B.rim_here s) I c (B.yarn_high y h)
    (yarn_support a)).trans ?_
  have he := B.back.see_perform y (s := B.play p s) (B.rim_here s) h I
  exact ((congrArg (B.yarnAQ J).map he).symm.trans ((B.yarnAQ J).map_comp _ _))

variable {B J y}

lemma Stitch.aligned [fl : Flooring p.cfg] (d : B.Stitch J y) : d.Aligned := by
  refine d.aligned_of_high fun s I c a h => ?_
  have hp : B.paid p s c a := h
  rw [← cancel_epi (B.yarnHatch J y hp).hom, ← rimEmbed_see, ← d.enter_gx, assoc, rimEnter, assoc]


namespace Stitch
variable {d : B.Stitch J y} {d' : B.Stitch J z} {f : Y ⟶ Z}

variable (d d')

@[instance_reducible] def splice [fl : Flooring p.cfg] :
    (B.wake J y).Splice (B.fabric J y) where
  G := (B.foamG J y).diagram
  S := d.foamS.diagram
  K := d.foamK.diagram
  L := (B.foamL J y).diagram
  gx := d.GX
  gs := d.GS
  sb := d.SB
  sections := by
    rewrite [wake_i_loom]
    exact d.loom_sections
  ks := d.KS
  sl := d.SL
  nl := d.NL
  bands := d.loom_bands
  gl := (B.raw J y).GL
  gr := (B.raw J y).GR
  lv := (B.raw J y).LV
  rv := (B.raw J y).RV
  port := binary_seam (B.raw J y).V_ses (B.raw J y).lr
  gl_eq := by
    rewrite [wake_j_loom]
    exact d.loom_GL
  gr_eq := d.aligned

lemma accept [fl : Flooring p.cfg] (m : Stitch.Map d d' f) :
    d.splice.Accept d'.splice (B.wakeMap J y z f) (B.fabricMap J y z f)
      m.foam ((B.raw J y).Lhom (B.raw J z) (B.rawMap J y z f)) where
  sb := by
    rewrite [wake_B_loom]
    exact m.loom_SB
  sl := by
    rewrite [Lhom_loom]
    exact m.loom_SL
  nl := by
    rewrite [wake_N_loom, Lhom_loom]
    exact m.loom_NL
  lv := (B.raw J y).LV_vhom (B.raw J z) _
  rv := (B.raw J y).RV_vhom (B.raw J z) _

open scoped TopWeight

@[reassoc] lemma spin_nat (m : Stitch.Map d d' f) :
    (B.bundleMap J y z f).map ≫ d'.splice.stitch B.reel =
      d.splice.stitch B.reel ≫ B.reel.map (B.fabricMap J y z f) :=
  (d.accept d' m).stitch B.reel

/-- Comparison from bundled cone to arithmetic unmarked complex. -/
def sew : (B.bundle J y).cone ⟶ B.cloth J y :=
  d.splice.stitch B.reel ≫ (B.rollup J y).inv

@[reassoc] lemma sew_roll :
    d.sew ≫ (B.rollup J y).hom = d.splice.stitch B.reel := by simp [sew]

@[reassoc] lemma sew_nat (m : Stitch.Map d d' f) :
    (B.bundleMap J y z f).map ≫ d'.sew = d.sew ≫ B.clothMap J y z f := by
  rw [← cancel_mono (B.rollup J z).hom, assoc, assoc, rollup_nat,
    sew_roll_assoc, sew_roll, d.spin_nat d' m]

end Stitch

section
variable {X Y : B.Rim ⥤ IP C}
variable (F : FaceLimit (X ⋙ Pro.const)) (G : FaceLimit (Y ⋙ Pro.const)) {U : IP C}
variable (x y : ∀ n, U ⟶ X.obj (B.cape n))

lemma surf_add :
    B.surf F x + B.surf F y = B.surf F (fun n => x n + y n) :=
  B.lip_ext F fun n => by rw [Preadditive.add_comp, surf_lip, surf_lip, surf_lip, Functor.map_add]

lemma surf_loom (f : X ⟶ Y) :
    B.surf F x ≫ (B.reel.map (loom F G f)).f 1 =
      B.surf G (fun n => x n ≫ f.app (B.cape n)) :=
  B.surf_map ..

@[reassoc] lemma surf_ray (n) :
    B.surf F x ≫ B.ray F.diagram n = Pro.const.map (x n) ≫ inv (B.point F n) := by
  rw [← cancel_mono (B.point F n), assoc, assoc, IsIso.inv_hom_id, comp_id]
  exact B.surf_lip ..

end

open _root_.HomologicalComplex HomologicalComplex
open scoped TopWeight

attribute [local instance_reducible] Trine.post

namespace Stitch
variable {m : Marking Y} {e : p.Admits m.E}
variable (d : B.Stitch J e)
    (u : ∀ n, B.wickLamp J ⟶ d.S.obj (B.cape n))
    (v : ∀ n, B.wickLamp J ⟶ (B.rimL J e).obj (B.cape n))

lemma surf_spin (hsb : ∀ n, u n ≫ d.sb.app _ = (B.color J m e).go (B.cape n))
    (hsl : ∀ n, u n ≫ d.sl.app _ + (B.smear J m e).go (B.cape n) ≫ d.nl.app _ = v n) :
    (B.leaf J m e).cycle ≫ (d.splice.stitch B.reel).f 1 =
      - (B.surf (B.foamL J e) v ≫ (B.reel.map (B.raw J e).LV).f 1) := by
  have w : B.surf d.foamS u ≫ (B.reel.map d.splice.sb).f 1 = (B.leaf J m e).lB :=
    (surf_loom _ _ u d.sb).trans (congrArg (B.surf _) (funext hsb))
  have z : B.surf d.foamS u ≫ (B.reel.map d.splice.sl).f 1 + (B.leaf J m e).γ ≫ (B.reel.map d.splice.nl).f 1 =
      B.surf (B.foamL J e) v := by
    change _ ≫ (B.reel.map d.SL).f 1 + _ ≫ (B.reel.map d.NL).f 1 = _
    rw [leaf_γ, Stitch.SL, Stitch.NL, surf_loom, surf_loom, surf_add]
    exact congrArg _ (funext hsl)
  rewrite [d.splice.cycle_stitch_lift _ _ w, z]
  rfl

lemma sew_mark
    (h : ∀ n, ∃ u, u ≫ d.sb.app _ = (B.color J m e).go (B.cape n) ∧
      u ≫ d.sl.app _ + (B.smear J m e).go (B.cape n) ≫ d.nl.app _ = v n) (n) :
    (B.leaf J m e).cycle ≫ d.sew.f 1 ≫
        FaceBig.ν _ (B.fabric J e) (B.axis n) (Set.mem_range_self _) =
      -(Pro.const.map (v n) ≫ inv (B.point (B.foamL J e) n) ≫ (B.raw J e).LV.app _) := by
  choose t hsb hsl using h
  have r : (B.rollup J e).hom.f 1 ≫ B.ray (B.fabric J e) n = _ := B.surject_ray ..
  rw [← r, ← assoc (d.sew.f 1), ← comp_f, sew_roll, ← assoc,
    d.surf_spin t v hsb hsl, Preadditive.neg_comp, assoc, map_ray, neg_inj]
  exact surf_ray_assoc (B.foamL J e) v n _

end Stitch

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
