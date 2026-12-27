module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoArrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotPort

/-!

# Blank prototype

When the scalar tower is constant, identified with the unit, then the
prototype is the Lie quotient on the horizontal constants. Its row
test becomes ordinary tangent coordinates.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Stem
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} (P : Pool C) (Y : Primary)

namespace Bare

abbrev one (C : Context) := Raw.unit C.R.A
abbrev stem (C : Context) : Stem C := hold (one C)

lemma alive : (stem C).Alive ∅ := hold_alive (Knot.simple_unit.over _)
lemma simple : Knot.Simple (one C).rational := Knot.simple_unit.push _

def cord : Knot ((stem C).q Y.height) (P.D Y).rational (P.D Y).rational :=
  Knot.belt _ _

def start : (P.D Y).rational ⟶ (stem C).prototype P Y :=
  (stem C).shot P Y (cord P Y)

def finish : (stem C).prototype P Y ⟶ (P.D Y).rational :=
  (stem C).rack P Y (cord P Y) le_rfl (fun _ => 𝟙 _)

@[reassoc]
lemma round : finish P Y ≫ start P Y = 𝟙 _ :=
  (FreshZone.empty P).rack_shot alive (simple.tightBelt _) le_rfl
    (fun _ => 𝟙 _) (fun _ _ => (simple.over _).id) (fun _ _ => Category.id_comp _)

@[reassoc]
lemma both :
    start P Y ≫ finish P Y = (P.projJ Y).rational ≫ (P.incJ Y).rational := by
  have h : P.projJ Y ≫ P.incJ Y = ∑ i : Index Y, P.chip Y i := by
    apply add_left_cancel (a := P.chip Y 0)
    rw [chip_sum_index,Pool.chip_zero,Pool.total]
  rw [start,finish,(FreshZone.empty P).shot_rack alive]
  conv_rhs =>
    unfold Proj.Hom.rational
    rw [← Functor.map_comp,h,Functor.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (Knot.belt _ _).map (Knot.belt _ _) (𝟙 (one C).rational ≫ 𝟙 _) (P.chip Y i).rational = _
  rw [Category.comp_id]
  exact simple.belt_map _

lemma cord_over : (cord P Y).Over (C.inBlockQ (∅ ∪ P.active)) := by
  rw [Set.empty_union]
  exact Knot.over_belt (D_over P Y)

lemma start_over : (start P Y).over (C.inBlockQ P.active) := by
  simpa only [Set.empty_union] using! alive.shot_over (cord_over P Y)

lemma finish_over : (finish P Y).over (C.inBlockQ P.active) := by
  simpa only [Set.empty_union] using! alive.rack_over (cord_over P Y) le_rfl
    (fun _ => 𝟙 _) (fun _ _ => (simple.over _).id)

@[reassoc]
lemma inc_proj : (P.incJ Y).rational ≫ (P.projJ Y).rational = 𝟙 _ := by
  unfold Proj.Hom.rational
  rw [← Functor.map_comp,Pool.incJ_projJ,CategoryTheory.Functor.map_id]

def iso : (P.J Y).rational ≅ (stem C).prototype P Y where
  hom := (P.incJ Y).rational ≫ start P Y
  inv := finish P Y ≫ (P.projJ Y).rational
  hom_inv_id := by rw [Category.assoc,both_assoc,inc_proj_assoc,inc_proj]
  inv_hom_id := by rw [Category.assoc, ← both_assoc, round_assoc,round]

lemma hom_over : (iso P Y).hom.over (C.inBlockQ P.active) := by
  refine Proj.Hom.over.comp (f := (P.incJ Y).rational) ?_ (start_over P Y)
  exact fun _ _ => (C.mem_inBlockQ _).mpr ((Pool.shows_incJ C Y).over P ..)

lemma inv_over : (iso P Y).inv.over (C.inBlockQ P.active) := by
  refine Proj.Hom.over.comp (g := (P.projJ Y).rational) (finish_over P Y) ?_
  exact fun _ _ => (C.mem_inBlockQ _).mpr ((Pool.shows_projJ C Y).over P ..)

lemma proj_iso : (P.projJ Y).rational ≫ (iso P Y).hom = start P Y := by
  change _ ≫ (P.incJ Y).rational ≫ _ = _
  rw [← both_assoc, round,Category.comp_id]

lemma start_row (p : Nat.Primes) {k} (hk : 0 < k) {u} (hu : Y.Silent p (k-1) u) :
    (start P Y).toFinite p ≫ (stem C).row P Y p k u = (P.jetD Y p).row u := by
  rcases lt_or_ge Y.height k with h | h
  · rw [hu.eq_zero (by omega),row_zero,Limits.comp_zero,Columns.row_zero]
  have t : Knot.Simple ((one C).finite p) := simple.push _
  rw [start,(FreshZone.empty P).shot_leads alive le_rfl hk hu,down_eq h]
  change (Knot.belt _ _).map (Knot.waist _ _)
    ((Raw.baseChange (C.R.af p)).map (𝟙 (one C).rational)) ((P.jetD Y p).row u) = _
  rw [← t.same,CategoryTheory.Functor.map_id,t.belt_map]

lemma iso_row (p : Nat.Primes) {k} (hk : 0 < k) {u} (hu : Y.Silent p (k-1) u)
    (v : Y.dR p) :
    (P.jetJ Y p).col (Y.tan p v) ≫ (iso P Y).hom.toFinite p ≫ (stem C).row P Y p k u =
      u v • 𝟙 ((one C).finite p) := by
  have eq : (P.projJ Y).finite p ≫ (iso P Y).hom.toFinite p = (start P Y).toFinite p := by
    rw [← proj_iso]; exact ((Raw.baseChange (C.R.af p)).map_comp ..).symm
  rw [← Pool.jetD_projJ,Category.assoc, (reassoc_of% eq),start_row P Y p hk hu]
  exact (P.jetD Y p).col_row v u

end Bare

variable {X : Raw C.R.A}

structure Kindle (e : X ≅ Raw.unit C.R.A) : Prop where
  hom : e.hom.over (C.inBlock ∅)
  inv : e.inv.over (C.inBlock ∅)

namespace Kindle

variable {e : X ≅ Raw.unit C.R.A} (h : Kindle e)
include h

lemma alive : (hold X).Alive ∅ := by
  have a := h.hom.comp h.inv
  rw [e.hom_inv_id] at a
  exact hold_alive a

lemma forw : e.inv.rational.over (C.inBlockQ ∅) :=
  fun _ _ => (C.mem_inBlockQ _).mpr (h.inv ..)

lemma back : e.hom.rational.over (C.inBlockQ ∅) :=
  fun _ _ => (C.mem_inBlockQ _).mpr (h.hom ..)

def changeUnit : (Bare.stem C).prototype P Y ≅ (hold X).prototype P Y where
  hom := (Bare.stem C).link (hold X) P Y (fun _ => e.inv.rational)
  inv := (hold X).link (Bare.stem C) P Y (fun _ => e.hom.rational)
  hom_inv_id := by
    have z := FreshZone.empty P
    rw [z.link_link Bare.alive h.alive _ _ _ (fun _ _ _ => h.forw), ← z.link_id Bare.alive]
    apply link_congr
    intro j _ _
    change e.inv.rational ≫ e.hom.rational = 𝟙 _
    unfold Proj.Hom.rational
    rw [← Functor.map_comp,e.inv_hom_id,CategoryTheory.Functor.map_id]
  inv_hom_id := by
    have z := FreshZone.empty P
    rw [z.link_link h.alive Bare.alive _ _ _ (fun _ _ _ => h.back), ← z.link_id h.alive]
    apply link_congr
    intro j _ _
    change e.hom.rational ≫ e.inv.rational = 𝟙 _
    unfold Proj.Hom.rational
    rw [← Functor.map_comp,e.hom_inv_id,CategoryTheory.Functor.map_id]

/-- Identification of the horizontal Lie quotient with a blank prototype. -/
def boot : (P.J Y).rational ≅ (hold X).prototype P Y :=
  Bare.iso P Y ≪≫ h.changeUnit P Y

lemma hom_over : (h.boot P Y).hom.over (C.inBlockQ P.active) := by
  have a := Bare.alive.link_over h.alive P Y (fun _ => e.inv.rational)
    (fun _ _ _ => h.forw)
  rw [Set.empty_union] at a
  exact (Bare.hom_over P Y).comp a

lemma inv_over : (h.boot P Y).inv.over (C.inBlockQ P.active) := by
  have a := h.alive.link_over Bare.alive P Y (fun _ => e.hom.rational)
    (fun _ _ _ => h.back)
  rw [Set.empty_union] at a
  exact a.comp (Bare.inv_over P Y)

lemma row (p : Nat.Primes) {k} (hk : 0 < k) {u} (hu : Y.Silent p (k-1) u)
    (v : Y.dR p) :
    (P.jetJ Y p).col (Y.tan p v) ≫ (h.boot P Y).hom.toFinite p ≫
      (hold X).row P Y p k u = u v • e.inv.finite p := by
  change _ ≫ ((Bare.iso P Y).hom ≫ (Bare.stem C).link (hold X) P Y
    (fun _ => e.inv.rational)).toFinite p ≫ _ = _
  rw [Proj.Hom.toFinite,Functor.map_comp,Category.assoc,
    (FreshZone.empty P).link_row Bare.alive h.alive _ (fun _ _ _ => h.forw) _ u]
  · rw [← Category.assoc _ ((Bare.stem C).row ..), ← Category.assoc,
      Bare.iso_row P Y p hk hu]
    change (u v • 𝟙 _) ≫ e.inv.finite p = u v • e.inv.finite p
    rw [Linear.smul_comp,Category.id_comp]
  · intro j _ _
    change e.inv.rational ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id]

lemma natural {V Y : Primary} (g : V ⟶ Y) :
    (h.boot P V).hom ≫ (hold X).hand P g =
      (P.mapJ g).rational ≫ (h.boot P Y).hom := by
  let p : Nat.Primes := default
  have z := FreshZone.empty P
  apply z.row_extQ h.alive p
  intro k l _ u hu
  unfold Proj.Hom.toFinite
  rw [Functor.map_comp, Category.assoc, z.hand_row h.alive g l hu,
    Functor.map_comp, Category.assoc]
  apply (P.jetJ V p).col_ext
  intro x
  obtain ⟨v,rfl⟩ := V.tan_surjective p x
  rw [h.row P V p l (hu.comp g), Pool.jetJ_mapJ_assoc,
    Primary.tangentMap_tan, h.row P Y p l hu]
  rfl

end Kindle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Stem
