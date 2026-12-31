module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Primary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Visibility
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix

/-!
# Flank increments for slot potentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

open Langlands.TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y : MP G ι} {x y : Cut S}
variable {C F : MP G ι}

/-- Uncovered gap. -/
def voids (A : Slots G ι S) (P : Chart G ι) (x : Cut S) (X) :=
  (A.slot P X).gap x

/-- Part of the slot covered. -/
def filled (A : Slots G ι S) (P : Chart G ι) (x : Cut S) (X) :=
  (A.obj P).size (A.slot P X ⊓ x)

namespace MDS

variable (m : A.MDS)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma split (A : Slots G ι S) (P : Chart G ι) (x : Cut S) (X) :
    A.voids P x X + A.filled P x X = (A.obj P).size (A.slot P X) := by
  rw [voids,filled,Cut.gap_def,Ivl.size,Ivl.size]
  abel

include m

lemma filled_mono (P) (x) : Monotone (A.filled P x) :=
  fun _ _ l => (A.obj P).size_mono (inf_le_inf_right _ (m.slot_mono P l))

lemma voids_mono (P) (x) : Monotone (A.voids P x) :=
  fun _ _ l => Cut.gap_mono_left (m.slot_mono P l) x

lemma filled_lip (P) (x) (le : X ≤ Y) :
    A.filled P x Y - A.filled P x X ≤ Y.mass - X.mass ∧
    A.voids P x Y - A.voids P x X ≤ Y.mass - X.mass := by
  have a := split A P x X
  have b := split A P x Y
  rw [m.size_slot] at a b
  have f := m.filled_mono P x le
  have v := m.voids_mono P x le
  have d := MP.mass_le_mass le
  rcases le_total (max P.width 0) X.mass with h|h
  · rw [min_eq_left h] at a
    have g := b.trans_le (min_le_left ..)
    constructor <;> linarith only [g,a,f,v,d]
  rw [min_eq_right h] at a
  have g := b.trans_le (min_le_right ..)
  constructor <;> linarith only [g,a,f,v]

lemma filled_potential (hx : (A.obj P).Has x) (i : ι) :
    Potential (fun g => A.filled P x (.single i g)) := by
  refine ⟨?_,fun _ _ h => m.filled_mono P x (Finsupp.single_le_single.mpr h), fun h => ?_⟩
  · rw [filled,Finsupp.single_zero,A.slot_zero,inf_of_le_left hx.1,Ivl.size_lo]
  · simpa using (m.filled_lip P x ((Finsupp.single_le_single (i := i)).mpr h)).1

lemma voids_potential (hx : (A.obj P).Has x) (i : ι) :
    Potential (fun g => A.voids P x (.single i g)) := by
  refine ⟨?_,fun _ _ h => m.voids_mono P x (Finsupp.single_le_single.mpr h), fun h => ?_⟩
  · rw [voids,Finsupp.single_zero,A.slot_zero,Cut.gap_of_le hx.1]
  · simpa using (m.filled_lip P x ((Finsupp.single_le_single (i := i)).mpr h)).2

end MDS

/-- Push to packet cut by `X`. -/
abbrev push (A : Slots G ι S) (P : Chart G ι) (X) (x : Cut S) :=
  A.slot P X ⊔ x
/-- A fitting step in a packet clear of a fixed filler slot. -/
structure Flank (A : Slots G ι S) (P : Chart G ι) (x : Cut S) (X C F : MP G ι) : Prop where
  m : A.MDS
  mobile : A.Mobile
  has : (A.obj P).Has x
  support : Supports {P.wire} x
  fit : C.mass ≤ (P.cut X).width
  clear : A.slot (P.cut X) C ⊓ A.push P X (A.slot P F) = (A.obj (P.cut X)).lo

namespace Flank

lemma make (m : A.MDS) (mob : A.Mobile)
    (hx : (A.obj P).Has x) (sx : Supports {P.wire} x)
    (Z : MP G ι) (eq : X ⊔ F = X + Z) (d : Disjoint C Z)
    (fit : C.mass + Z.mass ≤ (P.cut X).width) :
    A.Flank P x X C F := by
  refine ⟨m,mob,hx,sx,(le_add_of_nonneg_right (MP.mass_nonneg _)).trans fit, ?_⟩
  rw [push,← m.slot_sup,eq,← A.slot_cut,
    ← m.slot_inf _ ((MP.mass_sup_le_add ..).trans fit),
    show C ⊓ Z = 0 from d.eq_bot,A.slot_zero]

variable (f : A.Flank P x X C F)
include f
abbrev box (_ : A.Flank P x X C F) := A.obj (P.cut X)
abbrev cell (_ : A.Flank P x X C F) := A.slot (P.cut X) C
abbrev sand (_ : A.Flank P x X C F) := A.push P X (A.slot P F)
abbrev sea (_ : A.Flank P x X C F) := A.push P X x
abbrev wet := f.cell ⊓ f.sea

lemma bare : f.box.Bare := A.bare_obj _
lemma cell_has : f.box.Has f.cell := f.m.has_slot ..

private lemma has_push (hy : (A.obj P).Has y) : f.box.Has (A.push P X y) :=
  ⟨le_sup_left,sup_le f.box.le (hy.2.trans (f.m.isQuot P X).hi_eq.ge)⟩

lemma sand_has : f.box.Has f.sand := f.has_push (f.m.has_slot ..)
lemma sea_has : f.box.Has f.sea := f.has_push f.has
lemma wet_has : f.box.Has f.wet := f.cell_has.inf f.sea_has

lemma sb : Supports {P.wire} f.box := f.mobile.supports_obj (P.cut X)
lemma sc : Supports {P.wire} f.cell := f.mobile.supports_slot (P.cut X) C
lemma sa : Supports {P.wire} f.sand :=
  (f.mobile.supports_slot P _).supK (f.mobile.supports_slot P _)
lemma se : Supports {P.wire} f.sea :=
  (f.mobile.supports_slot P _).supK f.support
lemma sw : Supports {P.wire} f.wet := f.sc.infK f.se

lemma wet_clear : f.wet ⊓ f.sand = f.box.lo := by
  rw [wet,inf_right_comm,f.clear]
  exact inf_of_le_left f.sea_has.1

lemma size : f.box.size f.cell = C.mass := by
  rw [box,cell,f.m.size_slot,min_eq_right (f.fit.trans (le_max_left ..))]
lemma split : f.box.size f.wet + (A.voids P x (X+C) - A.voids P x X) = C.mass := by
  rw [← f.size,voids,voids,← A.slot_cut,Cut.gap_eq,Cut.gap_eq]
  change f.box.size f.wet + ((f.cell ⊔ x).rk - _ - (f.sea.rk - _)) = _
  have e : f.cell ⊔ f.sea = f.cell ⊔ x := by
    rw [sea,push, ← sup_assoc, sup_of_le_left (show A.slot P X ≤ f.cell from f.cell_has.1)]
  rw [← e,Cut.rk_sup,wet,Ivl.size,Ivl.size]
  abel

lemma wet_size : f.box.size f.wet = A.filled P x (X+C) - A.filled P x X := by
  have e := f.size
  rw [box,cell,Ivl.size_def,A.slot_cut] at e
  change (A.slot P (X+C)).rk - (A.slot P X).rk = _ at e
  have s := MDS.split A P x (X+C)
  have r := MDS.split A P x X
  rw [Ivl.size_def] at s r
  linarith only [f.split,e,s,r]
variable {T H : MP G ι} (g : A.Flank Q y Y T H) (sep : Q.wire ≠ P.wire)

abbrev test := f.box.rect g.box f.cell g.cell

/-- Filler-and-sea tests after projection. -/
abbrev both := f.box.corect g.box f.sea g.sand ⊓ f.box.corect g.box f.sand g.sea

include sep

omit f [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private lemma fresh {α β : Type*} [SMul Sym α] [SMul Sym β] {x : α} {y : β}
    (hy : Supports {Q.wire} y) (hx : Supports {P.wire} x) : Apart y x :=
  ⟨_, _, Local.singleton _, Local.singleton _, hy, hx,
   Set.disjoint_singleton.mpr sep⟩

lemma meet : f.test g ⊓ f.both g = f.box.rect g.box f.wet g.wet := by
  have d := fresh sep (g.sb.prod (g.sc.prod g.sa)) (f.sb.prod (f.sc.prod f.se))
  have e := fresh sep (g.sb.prod (g.sc.prod g.se)) (f.sb.prod (f.sw.prod f.sa))
  have c : g.cell ⊓ g.sand = g.box.lo := g.clear
  rw [test,both,← inf_assoc,
    Ivl.rect_inf_corect f.cell_has g.cell_has f.sea_has g.sand_has g.bare d,
    c, Ivl.rect_lo_right f.cell_has, sup_of_le_left (f.wet_has.rect g.cell_has).1,
    Ivl.rect_inf_corect f.wet_has g.cell_has f.sand_has g.sea_has g.bare e,
    f.wet_clear,Ivl.rect_lo_left _ g.cell_has, sup_of_le_right (f.wet_has.rect g.wet_has).1]
lemma toll : (f.test g).gap (f.both g) =
    (A.filled P x (X+C) - A.filled P x X) * (A.voids Q y (Y+T) - A.voids Q y Y)
        + T.mass * (A.voids P x (X+C) - A.voids P x X) := by
  rw [Ivl.gap_eq_size_sub_size (f.box ⊗ᵥ g.box), f.meet g sep, test,
    Ivl.size_rect f.cell_has g.cell_has g.bare (fresh sep (g.sb.prod g.sc) (f.sb.prod f.sc)),
    Ivl.size_rect f.wet_has g.wet_has g.bare (fresh sep (g.sb.prod g.sw) (f.sb.prod f.sw)),
    f.size,g.size,← f.wet_size,← f.split,← g.split]
  ring

omit sep in
lemma floor : (f.box ⊗ᵥ g.box).lo ≤ f.both g :=
  ((f.sea_has.corect g.sand_has).inf (f.sand_has.corect g.sea_has)).1

omit sep in
lemma roof :
    (A.obj P).corect (A.obj Q) x (A.slot Q H) ⊓
      (A.obj P).corect (A.obj Q) (A.slot P F) y ≤ f.both g :=
  inf_le_inf (Ivl.corect_mono _ _ le_sup_right le_sup_right)
    (Ivl.corect_mono _ _ le_sup_right le_sup_right)

end Flank
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
