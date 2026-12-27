module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Turning the hub calculation into a family

To construct the integral gauges and flags it suffices to work at the
level of the section observations at the hub window:

* The sections are all concentrated.
* We have certain functorialities, cutoff and coefficient arrows,
  exactness on designated sequences, and exactness in layering.
* To split the flag, on a simple bead we have a generalized
  inverse after the cutoff transition.

This file gives the exact interface `Script` and extracts from it a
`Family` with representing isomorphisms.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Limits Log P2 LegTwist SharedCat

@[expose] public noncomputable section

variable (C : Context) (s : Spec)

/-- Hub section cell at the base. -/
abbrev desk (w) (τ) := (box C s w τ).sec

/-- Cell of the simple layer. -/
abbrev shiftCell (w) :=
  ((tray C s w).box (base (hub C).ref - (hubCut C s).val)).sec

/-- The input at hub sections. -/
structure Script where
  sound (w τ d) : ((tray C s w τ).box d).Sound
  represented (w τ d) : (reps (hub C).vp).essImage (((tray C s w τ).box d).sec)
  pmap (V W : Primary) (f : Coeff.GeoMap V.obj W.obj) (c : ℝ) (τ : ℕ) :
    desk C s (plus V c) τ ⟶ desk C s (plus W c) τ
  pmap_comp (V W X) (f : Coeff.GeoMap V.obj W.obj) (g : Coeff.GeoMap W.obj X.obj) (c τ) :
    pmap V X (g.comp f) c τ = pmap V W f c τ ≫ pmap W X g c τ
  pmap_id (V c τ) : pmap V V (.id _) c τ = 𝟙 _
  pmap_add (V W) (f g : Coeff.GeoMap V.obj W.obj) (c τ) :
    pmap V W (f+g) c τ = pmap V W f c τ + pmap V W g c τ
  pmap_ses {V W X : Primary} (f : V ⟶ W) (g : W ⟶ X) (h : Coeff.Designated f.hom g.hom)
      (c τ) :
    IsSES (pmap V W f.hom.geo c τ) (pmap W X g.hom.geo c τ)
  punit (c : ℝ) (τ : ℕ) : desk C s (plus .unit c) τ ≅ desk C s 1 τ
  asc (V : Primary) (τ : ℕ) : desk C s (plus V s.lo) τ ⟶ desk C s (plus V s.hi) τ
  naturality (V W) (f : Coeff.GeoMap V.obj W.obj) (τ) :
    pmap V W f s.lo τ ≫ asc W τ = asc V τ ≫ pmap V W f s.hi τ
  asc_unit (τ) : asc .unit τ ≫ (punit s.hi τ).hom = (punit s.lo τ).hom
  short (w) : desk C s w 2 ⟶ desk C s w 1
  inc (w) : shiftCell C s w ⟶ desk C s w 2
  layers (w) : IsSES (inc w) (short w)
  asc_short (V) : asc V 2 ≫ short _ = short _ ≫ asc V 1
  asc_gInv (V) : HasGInv (asc V 1)

namespace Forge

variable {C s}

structure Face (word : Wrd Unit → ℕ → Leg → Hub C) (s : Spec) where
  rep (w τ L) {d} (hd : d = hubBase C L) :
    RepBy (((tray C s w τ).box d).sec) (word w τ L)

namespace Face

variable {word : Wrd Unit → ℕ → Leg → Hub C}

abbrev front (v : Face word s) (w τ) :
    RepBy (desk C s w τ) (word w τ 0) :=
  v.rep w τ 0 ((hub C).beadBase_zero ..).symm

abbrev back (v : Face word s) (w) :
    RepBy (shiftCell C s w) (word w 1 (-s.leg)) :=
  v.rep w 1 (-s.leg) ((hub C).beadBase_neg ..).symm

end Face
end Forge

variable {C s}

/-- Representatives and arrow agreements at the hub. -/
structure Script.Edition (S : Script C s) (F : Family C s)
    extends Forge.Face F.word s where
  pmap (V W f c τ) :
    (toFace.front (plus V c) τ).Rel (toFace.front (plus W c) τ)
      (S.pmap V W f c τ) (F.pmap V W f c τ)
  asc (V τ) :
    (toFace.front (plus V s.lo) τ).Rel (toFace.front (plus V s.hi) τ)
      (S.asc V τ) (F.asc V τ)
  unit (c τ) :
    (toFace.front (plus .unit c) τ).Rel (toFace.front 1 τ)
      (S.punit c τ).hom (F.punit c τ).hom
  short (w) : (toFace.front w 2).Rel (toFace.front w 1) (S.short w) (F.short w)
  inc (w) : (toFace.back w).Rel (toFace.front w 2) (S.inc w) (F.inc w)

end

public section

section Splits
variable {P : Type*} [Category* P] [Preadditive P] {X Y Z : P}

theorem pairExact_of_absExact {i : X ⟶ Y} {p : Y ⟶ Z}
    (hi : Mono i) (hp : Epi p) (h : AbsExact i p) : PairExact i p := by
  obtain ⟨r,j,sum⟩ := h.weak
  have hri : i ≫ r = 𝟙 X := by
    rw [← cancel_mono i]
    have e := congrArg (i ≫ ·) sum
    rw [Preadditive.comp_add, ← Category.assoc i p, h.zero, zero_comp, add_zero,
      Category.comp_id] at e
    rw [Category.assoc, ← e, Category.id_comp]
  have hjp : j ≫ p = 𝟙 Z := by
    rw [← cancel_epi p]
    have e := congrArg (· ≫ p) sum
    rw [Preadditive.add_comp, Category.assoc r, h.zero, comp_zero, zero_add,
      Category.id_comp, Category.assoc] at e
    rw [← e, Category.comp_id]
  refine ⟨j,r,hri,hjp,h.zero,?_,sum.symm⟩
  rw [← cancel_mono i, zero_comp, Category.assoc]
  have e := congrArg (j ≫ ·) sum
  rw [Preadditive.comp_add, ← Category.assoc j p, hjp, Category.id_comp,
    Category.comp_id] at e
  exact add_right_cancel (e.symm.trans (zero_add j).symm)

universe h

section
variable {Q : Type*} [Category.{h} Q] [Preadditive Q] {A B D : Obj Q} {x y z : Q}

theorem absExact_representatives (a : RepBy A x) (b : RepBy B y) (c : RepBy D z)
    {i : A ⟶ B} {p : B ⟶ D} (h : ExactPair i p) :
    AbsExact (a.send b i) (b.send c p) :=
  absExact_of_reps (h.of_iso a.iso b.iso c.iso
    (a.rel_send ..).hom.symm (b.rel_send ..).hom.symm)

theorem pairExact_representatives (a : RepBy A x) (b : RepBy B y) (c : RepBy D z)
    {i : A ⟶ B} {p : B ⟶ D} (h : IsSES i p) :
    PairExact (a.send b i) (b.send c p) :=
  letI := h.mono
  letI := h.epi
  pairExact_of_absExact inferInstance inferInstance (absExact_representatives a b c h.toExactPair)

theorem gInv_representatives (a : RepBy A x) (b : RepBy B y) {i : A ⟶ B}
    (h : HasGInv i) : HasGInv (a.send b i) := by
  obtain ⟨j,h⟩ := h
  exact ⟨b.send a j, by rw [← RepBy.send_comp, ← RepBy.send_comp, h]⟩

end
end Splits

end

namespace Forge

section Splits
variable {P : Type*} [Category* P] [Preadditive P] [IsIdempotentComplete P]
variable {X Y : P} (p : P → Prop)

omit [Preadditive P] in
private lemma split_concrete (hp : ∀ U, ∃ V, p V ∧ Nonempty (U ≅ V))
    (f : Y ⟶ Y) (h : f ≫ f = f) :
    ∃ V, p V ∧ ∃ (i : V ⟶ Y) (r : Y ⟶ V), i ≫ r = 𝟙 _ ∧ r ≫ i = f := by
  obtain ⟨U,i,r,h₁,h₂⟩ := IsIdempotentComplete.idempotents_split Y f h
  obtain ⟨V,hV,⟨e⟩⟩ := hp U
  exact ⟨V,hV,e.inv ≫ i,r ≫ e.hom,
    by rw [Category.assoc, ← Category.assoc i, h₁, Category.id_comp, Iso.inv_hom_id],
    by rw [Category.assoc, Iso.hom_inv_id_assoc, h₂]⟩

/-- A decomposition by the image of a map `f`. -/
structure Flag (f : X ⟶ Y) where
  F : P
  J : P
  fc : p F
  jc : p J
  incF : F ⟶ Y
  incJ : J ⟶ Y
  projF : Y ⟶ F
  projJ : Y ⟶ J
  lower : X ⟶ F
  lift : F ⟶ X
  split : Bipro incF incJ projF projJ
  left : lift ≫ lower = 𝟙 _
  right : lower ≫ incF = f

lemma flag (hp : ∀ U, ∃ V, p V ∧ Nonempty (U ≅ V))
    (f : X ⟶ Y) (h : HasGInv f) :
    Nonempty (Flag p f) := by
  obtain ⟨g,hg⟩ := h
  have hii : (g ≫ f) ≫ g ≫ f = g ≫ f := by rw [Category.assoc,hg]
  obtain ⟨F,hF,i,r,hir,hri⟩ := split_concrete p hp (g ≫ f) hii
  obtain ⟨J,hJ,j,q,hjq,hqj⟩ := split_concrete p hp _ (Idempotents.idem_of_id_sub_idem _ hii)
  have sum : r ≫ i + q ≫ j = 𝟙 _ := by rw [hqj,hri,add_sub_cancel]
  have hij : i ≫ q = 0 := by
    have : IsSplitMono j := .mk' ⟨q,hjq⟩
    rw [← cancel_mono j, Category.assoc, hqj, ← hri, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, hir, Category.id_comp, sub_self, zero_comp]
  have hji : j ≫ r = 0 := by
    have : IsSplitMono i := .mk' ⟨r,hir⟩
    rw [← cancel_mono i, Category.assoc, eq_sub_iff_add_eq.mpr sum,
      Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hjq, Category.id_comp,
      sub_self, zero_comp]
  refine ⟨F,J,hF,hJ,i,j,r,q,f ≫ r,i ≫ g,⟨hir,hjq,hij,hji,sum⟩,?_,?_⟩
  · rw [Category.assoc, ← Category.assoc g, ← hri, Category.assoc,
      hir, Category.comp_id, hir]
  · rw [Category.assoc,hri,hg]

end Splits

public section
variable {I : Type} {A : Type*} [Ring A] {L : Plot A}
    {b : Budget I} {S : I → Subring A}

lemma has_concrete (X : VP L b S) : ∃ Y : VP L b S, Y.IsConcrete ∧ Nonempty (X ≅ Y) :=
  ⟨_, (L.trivialization b S).isConcrete _,
    ⟨(L.trivialization b S).equiv.unitIso.app X⟩⟩

lemma has_concrete_rep {Z : Obj (VP L b S)}
    (h : (reps (VP L b S)).essImage Z) :
    ∃ X : VP L b S, X.IsConcrete ∧ Nonempty (RepBy Z X) := by
  obtain ⟨Y,⟨r⟩⟩ := RepBy.exists_repBy h
  obtain ⟨X,hX,⟨e⟩⟩ := has_concrete Y
  exact ⟨X,hX,⟨r.post e⟩⟩

end

variable {C : Context} {s : Spec} (S : Script C s)

include S in
lemma exists_face : ∃ word : Wrd Unit → ℕ → Leg → Hub C,
    (∀ w τ L, (word w τ L).IsConcrete) ∧ Nonempty (Face word s) := by
  choose X hX r using fun w τ L => has_concrete_rep (S.represented w τ (hubBase C L))
  refine ⟨X, hX, ⟨⟨fun w τ L _ hd => ?_⟩⟩⟩
  subst hd
  exact (r w τ L).some

end Forge
namespace Script

open Forge

public theorem publish {C : Context} {s : Spec} (S : Script C s) :
    ∃ F : Family C s, Nonempty (S.Edition F) := by
  obtain ⟨word,concrete,⟨x⟩⟩ := exists_face S
  let t := x.front
  have flags (V : Primary) := flag _ has_concrete _
    (gInv_representatives (t (plus V s.lo) 1) (t (plus V s.hi) 1) (S.asc_gInv V))
  let f V := (flags V).some
  have layers (w) := pairExact_representatives (x.back w) (t w 2) (t w 1) (S.layers w)
  choose lift proj split using layers
  let family : Family C s := {
    word
    word_concrete := concrete
    pmap V W g c τ := (t _ _).send (t _ _) (S.pmap V W g c τ)
    pmap_comp := fun _ _ _ _ _ _ _ => by rw [S.pmap_comp]; exact RepBy.send_comp ..
    pmap_id := fun _ _ _ => by rw [S.pmap_id]; exact RepBy.send_id ..
    pmap_add := fun _ _ _ _ _ _ => by rw [S.pmap_add]; exact RepBy.send_add ..
    pmap_exact g g' h c τ :=
      pairExact_representatives _ _ _ (S.pmap_ses g g' h c τ)
    punit c τ := (t _ _).sendIso (t _ _) (S.punit c τ)
    asc V τ := (t _ _).send (t _ _) (S.asc V τ)
    naturality := fun _ _ _ _ => by
      rw [← RepBy.send_comp, ← RepBy.send_comp, S.naturality]
    asc_unit := fun _ => by
      rw [RepBy.sendIso_hom, ← RepBy.send_comp, S.asc_unit, RepBy.sendIso_hom]
    F V := (f V).F
    J V := (f V).J
    F_concrete V := (f V).fc
    J_concrete V := (f V).jc
    incF V := (f V).incF
    incJ V := (f V).incJ
    projF V := (f V).projF
    projJ V := (f V).projJ
    lowerF V := (f V).lower
    liftF V := (f V).lift
    bipro V := (f V).split
    lift_lower V := (f V).left
    lower_inc V := (f V).right
    short w := (t _ _).send (t _ _) (S.short w)
    lift
    inc w := (x.back w).send (t _ _) (S.inc w)
    proj
    layers := split
    asc_short := fun _ => by
      rw [← RepBy.send_comp, ← RepBy.send_comp, S.asc_short] }
  refine ⟨family, ⟨x, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals intros; exact RepBy.rel_send ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Script
