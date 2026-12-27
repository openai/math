module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Whistle
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-! # Staging finite trials -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

variable {X₁ X₂ : Shore E.B.R} {a b : Shore.Caps} {s t : ℝ}

open Classical in
def flood (X : Shore E.B.R) (t a) :
    E.visor.obj ((fog E.B.R).obj (X.Γ t a)) ⟶ E.tide X :=
  if h : Support E.S a then E.turn.inv.app _ ≫ freeze E.weak X t h else 0

lemma flood_eq (h : Support E.S a) :
    E.flood X₁ s a = E.turn.inv.app _ ≫ freeze E.weak X₁ s h := by rw [flood,dite_eq_left h]

lemma flood_square {f : X₁ ⟶ X₂} (k : f.Pays s a t b) (w : f.In E.S)
    (x : Support E.S a) (y : Support E.S b) :
    E.visor.map ((fog E.B.R).map k.sectionMap) ≫ E.flood X₂ t b =
      E.flood X₁ s a ≫ E.surf w := by
  rw [E.flood_eq x,E.flood_eq y, E.turn.inv.naturality_assoc,assoc]
  congr 1
  exact (Pro.const.map_comp ..).symm.trans ((congrArg Pro.const.map
    (w.ι_merMap E.weak k x y).symm).trans (Pro.const.map_comp ..))

@[reassoc] lemma flood_raise (l : s ≤ t) (m : Shore.Below a b)
    (x : Support E.S a) (y : Support E.S b) :
    E.visor.map ((fog E.B.R).map (X₁.raise l m)) ≫ E.flood X₁ t b =
      E.flood X₁ s a := by
  rw [E.flood_eq x,E.flood_eq y,E.turn.inv.naturality_assoc]
  exact congrArg (_ ≫ ·) ((Pro.const.map_comp ..).symm.trans (congrArg _
    (X₁.raise_ι E.weak l m x y)))

private lemma ferry {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (e : F ≅ G) {U V : A} {T : B}
    {a : F.obj U ⟶ T} {b : T ⟶ F.obj V} {f : U ⟶ V} (h : a ≫ b = F.map f) :
    (e.inv.app _ ≫ a) ≫ b ≫ e.hom.app _ = G.map f := by
  rw [assoc,reassoc_of% h,e.hom.naturality]
  exact Iso.inv_hom_id_assoc (e.app _) _


@[reassoc] lemma flood_sip (x : Support E.S a) (p : X₁.QPilot) (I) :
    E.flood X₁ s a ≫ E.sip p I = E.visor.map (glance p I s a) := by
  rw [E.flood_eq x]
  exact ferry E.turn (freeze_vRead E.weak p x s I)

@[reassoc] lemma flood_shot (x : Support E.S a) {f : X₁ ⟶ X₂}
    (w : f.In E.S) (p : X₂.QPilot) (I) :
    E.flood X₁ s a ≫ E.surf w ≫ E.sip p I =
      E.visor.map (shot f p I s a) := by
  obtain ⟨_,_,y,k⟩ := w.pays s x
  rw [← assoc, ← E.flood_square k w x y,assoc,E.flood_sip y,shot_eq k,Functor.map_comp]

abbrev breakers (t p) := waves E.X t p
abbrev spraySlots (t p) := (E.breakers t p).image E.visor

def crest (t p i) :
    E.visor.obj ((E.breakers t p).term i) ⟶ E.drum.term i :=
  (E.spraySlots t p).dia E.drum (fun n => E.flood _ t (p n)) i

@[reassoc] lemma feed_crest (t p i b) :
    E.visor.map ((E.breakers t p).feed b i) ≫ E.crest t p i =
      E.flood (E.X _) t (p _) ≫ E.drum.feed b i := by
  rw [crest,Slots.map_feed, Slots.feed_dia]

variable {p q : Profile} {i : ℤ}

private lemma porter {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) (Z : Slots A) (W : Slots B)
    (f : ∀ n, F.obj (Z.lane n) ⟶ W.lane n) (g : ∀ n, G.obj (Z.lane n) ⟶ W.lane n)
    (h : ∀ n, g n = e.inv.app _ ≫ f n) (d) :
    (Z.image F).dia W f d = e.hom.app _ ≫ (Z.image G).dia W g d := by
  apply Slots.feed_ext; intro b
  rw [Slots.feed_dia, ← Slots.map_feed,e.hom.naturality_assoc, Slots.map_feed,Slots.feed_dia, h, assoc]
  exact (Iso.hom_inv_id_assoc (e.app _) _).symm


lemma push_crest (t) (hp : p.On E.S) (i) :
    slotPush E.weak E.x t hp i =
      E.turn.hom.app _ ≫ E.crest t p i := by
  exact porter E.turn (E.breakers t p) E.drum (fun n => freeze E.weak (E.X n) t (hp n))
    (fun n => E.flood _ _ _) (fun n => E.flood_eq (hp n)) i

end BSD.P4.Rec.Venue

namespace BSD.P4.Rec

open Shore

def Inland (S : Set Nat.Primes) (p : Profile) (i : ℤ) : Prop :=
  ∀ b : Rest, Support S (p (b.idx i))

open Filter

lemma eventually_support (b : Shore.Caps) :
    ∀ᶠ S : Finset Nat.Primes in atTop, Support S b := by
  have j : Function.Injective (Place.finite (K:=ℚ)) := by intro x y e; cases e; rfl
  filter_upwards [eventually_ge_atTop (b.support.preimage _ j.injOn)] with S h p hp
  by_contra w
  exact hp (h (Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr w)))

lemma eventually_inland (p i) :
    ∀ᶠ S : Finset Nat.Primes in atTop, Inland S p i :=
  eventually_all.mpr fun _ => eventually_support _

end BSD.P4.Rec

namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

abbrev delta : Blocks E.X := (E.B.pair E.Y).blocks
lemma ready (t n) : (E.delta.get t n).In E.S :=
  E.B.blocks_in E.p.guard E.y.good t n

lemma drum_d (i) : E.blue.X.blocks.d E.blue.x i =
    E.drum.beat E.drum (fun t n => E.surf (E.ready t n)) i := by
  erw [← E.drum.beat_d]
  refine Slots.beat_congr _ _ _ fun t n => ?_
  cases t <;> rfl


variable {s t : ℝ} {p q : Profile} {i : ℤ}

@[reassoc] lemma accrue_crest (l : s ≤ t) (m : Profile.Below p q)
    (x : Inland E.S p i) (y : Inland E.S q i) :
    E.visor.map (accrue E.X l m i) ≫ E.crest t q i = E.crest s p i := by
  rw [accrue,Slots.map_dia,crest,Slots.dia_dia,crest]
  apply Slots.feed_ext; intro b
  rw [Slots.feed_dia,Slots.feed_dia,E.flood_raise l _ (x b) (y b)]

abbrev tooth (i) := E.blue.cx.d i (i+1)

@[reassoc] lemma dΓ_crest (h : Admits E.delta s p t q)
    (x : Inland E.S p i) (y : Inland E.S q (i+1)) :
    E.visor.map (h.dΓ i) ≫ E.crest t q (i+1) =
      E.crest s p i ≫ E.tooth i := by
  rw [tooth,Pair.complex'_d,E.drum_d,Admits.dΓ,Slots.map_beat,crest,Slots.beat_dia,crest,Slots.dia_beat]
  apply Slots.cell_ext; intro b c
  rw [Slots.beat_cell,Slots.beat_cell,E.flood_square (h.pay ..) (E.ready (b.tag c) (b.idx i)) (x b)
    (by rw [b.tag_dst]; exact y c)]

lemma flood_below (t n) {a} (x : Support E.S a) :
    (E.cup n).Below t (E.flood (E.X n) t a ≫ (E.cup n).p) := by
  rw [E.flood_eq x,assoc]
  apply Trim.Below.pre
  rw [show (E.cup n).p = ((Rec.sonar E.weak E.S (E.L.pilot n)).scan 0).p from rfl,
    freeze_scan E.weak _ x]
  exact ((E.L.deckPanel E.weak n).vPut_below ..).pre _

lemma crest_below (t) (x : p.On E.S) (i) :
    (E.D.s i).Below t (E.crest t p i ≫ (E.D.s i).p) := by
  change (_ ≫ E.drum.dia E.gears.slot (fun n => (E.cup n).p) i) ≫
    E.gears.slot.dia E.gears.slot (fun n => (E.cup n).tail t) i = 0
  rw [crest,Slots.dia_dia,Slots.dia_dia, ← (E.spraySlots t p).dia_zero E.gears.slot]
  exact congrArg ((E.spraySlots t p).dia E.gears.slot · i) (funext fun n => (E.flood_below t n (x n)).tail)

/-- Finite portion starting at u. -/
lemma crest_tail {u} (hu : r₀.ν ≤ u) (x : Inland E.S p i) (s t) :
    E.crest t p i ≫ (E.D.s i).p ≫ (E.D.s i).tail u ≫ E.knife.view s i =
      E.visor.map (E.L.see u s t p i ≫ E.L.add u s i) := by
  rw [E.knife_tail hu, crest,Slots.dia_dia,Loom.see,Loom.add,Slots.dia_dia,Slots.map_dia]
  apply Slots.feed_ext; intro b
  rw [Slots.feed_dia,Slots.feed_dia,sound, E.flood_sip_assoc (x b),E.visor.map_comp]
  rfl

end BSD.P4.Rec.Venue

namespace BSD.P4.Rec
open SharedCat Rect Shore Filter


private lemma py_add (A : Type*) [Category* A] [Preadditive A] :
    (preadditiveYoneda (C:=A)).Additive := by
  refine ⟨fun {_ _ f g} => ?_⟩
  ext Z x
  change (show Z.unop ⟶ _ from x) ≫ (f+g) = _
  exact Preadditive.comp_add ..

@[elab_as_elim]
lemma audition {P : Basin → Primary → Prop} (B Y)
    {Q : Finset Nat.Primes → Prop} (q : ∀ᶠ S in atTop, Q S)
    (test : ∀ (C : Type 1) [Category.{1} C] [Abelian C] (E : Venue C),
      E.visor.Faithful → Q E.p.S → P E.B E.Y) : P B Y := by
  classical
  obtain ⟨S,h,g,y⟩ := (q.and (eventually_guarded.and (eventually_entry Y))).exists
  let E : Venue ((Air B.R)ᵒᵖ ⥤ AddCommGrpCat.{0}) :=
    ⟨B,Y,⟨S,g,{Y}⟩, ⟨by simp,y⟩,preadditiveYoneda, py_add _⟩
  refine test _ E ?_ h
  rw [E.visor_eq]
  have : E.J.Faithful := @faithful_preadditiveYoneda _ _ _
  exact inferInstanceAs (E.weak ⋙ PIP.const).Faithful

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
