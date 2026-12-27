module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PositiveOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Swatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Atrium.Atrium
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ZipOps
import OAI.NumberTheory.BirchSwinnertonDyer.Sum

/-!
# The unary hub operations
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ScriptImpl

open P2 _root_.CategoryTheory CategoryTheory SharedCat

noncomputable section

variable (C : Context) (s : Spec)

public lemma geo_exact {V Y Z : Primary} (f : V ⟶ Y) (g : Y ⟶ Z)
    (h : Coeff.Designated f.hom g.hom) (c) :
    IsSES ((hub C).beadGeo () V Y f.hom.geo c)
      ((hub C).beadGeo () Y Z g.hom.geo c) := by
  exact (hub C).ses_plus V Y Z h () (c := fun _ => c) (.const ..) (hub_light C)

/-!
## Integral splitting on the enlarged primary alphabet

We must still get a split image on a simple bead.
Strictly positive weights (including stickers) have zero ascent there,
since their ascent saves at least one full leg. On a stamp,
the quotient has pure weight zero. Thus ascent for the quotient
is an iso. We can split it off and use the result on the kernel.
See `across`.
All needed splittings are integral in families.

This allows induction over the alphabet. Arbitrary primary
here does *not* mean arbitrary bounded-weight coefficient.
-/

open Limits

section
variable {P : Type*} [Category* P] [Abelian P]

lemma across {X Y Z U W V : P}
    (i : X ⟶ Y) (p : Y ⟶ Z) (h : IsSES i p) (s : IsSplitEpi p)
    (j : W ⟶ U) (q : U ⟶ V) (k : IsSES j q)
    (c : X ⟶ W) (a : Y ⟶ U) (b : Z ⟶ V)
    (z : i ≫ a = c ≫ j) (w : p ≫ b = a ≫ q)
    (gi : HasGInv c) (iso : IsIso b) :
    HasGInv a := by
  let S := q ≫ inv b ≫ section_ p
  have zl : (𝟙 _ - a ≫ S) ≫ p = 0 := by
    unfold S
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
      IsSplitEpi.id, Category.comp_id, ← Category.assoc, ← w, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, sub_self]
  have zu : (𝟙 _ - S ≫ a) ≫ q = 0 := by
    unfold S
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ← w, Category.assoc,
      Category.assoc, ← Category.assoc (section_ p), IsSplitEpi.id, Category.id_comp,
      IsIso.inv_hom_id, Category.comp_id, sub_self]
  have zn : a ≫ k.lift _ zu = h.lift _ zl ≫ c := by
    have := k.mono
    rw [← cancel_mono j, Category.assoc, k.lift_f, Category.assoc _ c j, ← z,
      ← Category.assoc _ i, h.lift_f, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, Category.comp_id, Category.assoc a]
  obtain ⟨d,m⟩ := gi
  refine ⟨S + k.lift _ zu ≫ d ≫ i, ?_⟩
  rw [Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc _ (d ≫ i), Category.assoc d, z, ← Category.assoc a (k.lift _ zu),
    zn, Category.assoc _ c, ← Category.assoc d, ← Category.assoc c, m, ← z,
    ← Category.assoc _ i, h.lift_f, Preadditive.sub_comp, Category.id_comp,
    Category.assoc a, add_sub_cancel]

/-- Two levels and descent. -/
structure Scale (P : Type*) [Category* P] [Abelian P] where
  L : Primary → P
  U : Primary → P
  a (A) : L A ⟶ U A
  l (A B : Primary) (f : A.obj ⟶ B.obj) : L A ⟶ L B
  u (A B : Primary) (f : A.obj ⟶ B.obj) : U A ⟶ U B
  id (A) : l A A (𝟙 _) = 𝟙 _
  add (A B f g) : l A B (f + g) = l A B f + l A B g
  comp (A B D f g) : l A D (f ≫ g) = l A B f ≫ l B D g
  nat (A B f) : l A B f ≫ a B = a A ≫ u A B f
  low (A) : A.Low → HasGInv (a A)
  positive (A) : (∃ k, A.obj.DRWeights 1 k) → a A = 0
  pureWeight (A) : A.obj.DRWeights 0 0 → IsIso (a A)
  stamp (A B D : Primary) (i : A.obj ⟶ B.obj) (p : B.obj ⟶ D.obj) :
    Coeff.Stamp i p → IsSES (l A B i) (l B D p) ∧ IsSplitEpi (l B D p) ∧
      IsSES (u A B i) (u B D p)

namespace Scale
variable (S : Scale P)

def Piece (A : Primary) (e : A.obj ⟶ A.obj) : Prop :=
  ∃ g, S.a A ≫ g ≫ S.a A = S.l A A e ≫ S.a A

lemma both (A x y) (hx : S.Piece A x) (hy : S.Piece A y) :
    S.Piece A (x + y) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  exact ⟨f+g, by rw [Preadditive.add_comp, Preadditive.comp_add,
    hf, hg, S.add, Preadditive.add_comp]⟩

lemma part (A B : Primary) (f : A.obj ⟶ B.obj) (g : B.obj ⟶ A.obj)
    (h : HasGInv (S.a B)) :
    S.Piece A (f ≫ g) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨S.u A B f ≫ b ≫ S.l B A g, ?_⟩
  rw [Category.assoc, Category.assoc, ← Category.assoc (S.a A), ← S.nat,
    S.nat B A, Category.assoc, ← Category.assoc b, ← Category.assoc (S.a B),
    hb, ← S.nat, S.comp A B, Category.assoc]

lemma whole (A) (h : S.Piece A (𝟙 _)) : HasGInv (S.a A) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g, by rw [hg, S.id, Category.id_comp]⟩

lemma gInv (V : Primary) : HasGInv (S.a V) := by
  induction V using Primary.induction with
  | low V h => exact S.low V h
  | sticker V h _ => rw [S.positive V h.positive]; exact .zero
  | stamp A B D i p h ih _ =>
    obtain ⟨ses,split,upper⟩ := S.stamp _ _ _ i p h
    exact across _ _ ses split _ _ upper _ _ _ (S.nat A B i) (S.nat B D p) ih
      (S.pureWeight D h.kTrivial.drWeights)
  | sum A B a b =>
    apply S.whole
    have e : _ = 𝟙 (A.sum B).obj := Coeff.fst_inl_add_snd_inr A.obj B.obj
    rw [← e]
    exact S.both _ _ _ (S.part _ A _ _ a) (S.part _ B _ _ b)
  | iso A B e h =>
    apply S.whole
    rw [← e.inv_hom_id]
    exact S.part _ A _ _ h

end Scale
end

abbrev surface (V) (c) := desk C s (plus V c) 1

lemma psurf (V c) : (reps (hub C).vp).essImage (surface C s V c) :=
  tray_represented C s _ _ _

abbrev stair (V) : surface C s V s.lo ⟶ surface C s V s.hi :=
  deskAction C s 1 (v := plus V s.lo) (w := plus V s.hi) ((hub C).beadAsc () s V)

abbrev rung (c) (V Y : Primary) (f : V.obj ⟶ Y.obj) :
    surface C s V c ⟶ surface C s Y c :=
  deskAction C s 1 (v := plus V c) (w := plus Y c) ((hub C).beadGeo () V Y f.geo c)

lemma low_stair (V : Primary) (h : V.Low) :
    HasGInv (stair C s V) := by
  have h := Zest.Atrium.in_interval C s (w := plus V s.lo) (v := plus V s.hi)
    ((hub C).beadInverted_low (hub_light C) () s V (hub_loose C _)
      h.isLow.effective.drWeights)
    (zero_add _) (add_zero (LegTwist.base (hub C).ref)) rfl
  change HasGInv ((Γmap (QSlot.map [hubCut C s] ((hub C).beadAscSat () s V).nat)).app _)
  rw [← Sat.nat_qslot]
  exact h.hasGInv_left

lemma pure_stair (V : Primary) (w : V.obj.DRWeights 0 0) : IsIso (stair C s V) := by
  have := (hub C).beadAsc_trivial (hub_light C) () s V (hub_loose C _) w
  exact (toDesk C s 1).map_isIso ((hub C).beadAsc () s V)

lemma slices_zero
    {I : Type*} [Finite I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] [Abelian A]
    {F G : Sh I T A} {f : F ⟶ G} {ps} (d : T)
    (h : QSlot.map ps f = 0) :
    (Γmap (QSlot.map ps f)).app d = 0 := by
  rw [h]
  have : (sections I A).Additive := by
    unfold sections
    exact Functor.additive_of_preserves_binary_products _
  exact (sections I A).map_zero _ _

lemma positive_stair (V : Primary) (h : ∃ k, V.obj.DRWeights 1 k) : stair C s V = 0 := by
  obtain ⟨_,w⟩ := h
  exact slices_zero (LegTwist.base (hub C).ref)
    ((hub C).beadAsc_zero (hub_light C) () s V (hub_loose C _) w)

lemma stamp_rung (A B D : Primary) (i : A.obj ⟶ B.obj) (p : B.obj ⟶ D.obj)
    (h : Coeff.Stamp i p) (c) :
    IsSES (rung C s c A B i) (rung C s c B D p) ∧ IsSplitEpi (rung C s c B D p) := by
  have dg : Coeff.Designated i p := h.designated
  have ses : IsSES (rung C s c A B i) (rung C s c B D p) :=
    deskAction_ses C s (tray_sound ..) (tray_sound ..)
      (geo_exact C (V := A) (Y := B) (Z := D) ⟨i⟩ ⟨p⟩ dg c)
  have := ses.epi
  exact ⟨ses, Obj.splitEpi (psurf C s D c) _⟩

def scale : Scale (Obj (hub C).vp) where
  L V := surface C s V s.lo
  U V := surface C s V s.hi
  a := stair C s
  l := rung C s s.lo
  u := rung C s s.hi
  id V := by
    unfold rung
    exact (congrArg (deskAction C s 1 (v := plus V s.lo) (w := plus V s.lo))
      ((hub C).beadGeo_id (hub_light C) () V s.lo)).trans (deskAction_id ..)
  add A B f g := by
    unfold rung
    rw [← deskAction_add]
    exact congrArg _ ((hub C).beadGeo_add (hub_light C) () A B f.geo g.geo s.lo)
  comp A B D f g := by
    unfold rung
    rw [← deskAction_comp]
    exact congrArg _ ((hub C).beadGeo_comp (hub_light C) () A B D f.geo g.geo s.lo)
  nat A B f := by
    unfold rung stair
    rw [← deskAction_comp, ← deskAction_comp, WX.beadGeo_asc _ (hub_light C)]
  low := low_stair C s
  positive := positive_stair C s
  pureWeight := pure_stair C s
  stamp A B D i p h :=
    let H := stamp_rung C s A B D i p h
    ⟨(H _).1, (H _).2, (H _).1⟩

public lemma asc_gInv (V : Primary) :
    HasGInv (deskAction C s 1 (v := plus V s.lo) (w := plus V s.hi)
      ((hub C).beadAsc () s V)) :=
  (scale C s).gInv V

@[expose] public def swatch : Swatch C s where
  sound := tray_sound C s
  represented := tray_represented C s
  pmap := (hub C).beadGeo ()
  pmap_comp := (hub C).beadGeo_comp (hub_light C) ()
  pmap_id := (hub C).beadGeo_id (hub_light C) ()
  pmap_add := (hub C).beadGeo_add (hub_light C) ()
  pmap_ses := geo_exact C
  punit := (hub C).beadUnit (hub_light C) ()
  asc := (hub C).beadAsc () s
  naturality := (hub C).beadGeo_asc (hub_light C) () s
  asc_unit := (hub C).beadAsc_unit (hub_light C) () s
  asc_gInv := asc_gInv C s

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ScriptImpl
