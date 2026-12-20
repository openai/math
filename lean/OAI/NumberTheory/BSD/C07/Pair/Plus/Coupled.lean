module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisAction
public import OAI.NumberTheory.BSD.C07.Pair.Plus.ViewWeight
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C05.GeoMark.Defs
public import OAI.NumberTheory.BSD.FParts

/-!
# Marker data and coupled configuration

This file packages, first, the marker actions on the vertical system
(`Marks`), and second, all the configuration data for the two-part
vertical-horizontal pencil system (`Coupled`). The data is kept apart from
the hypotheses we need to prove results about those systems.
The constructions into pencil modules come later.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {G : Geo} {κ : Type} [Finite κ]

/-- The tuple of axial marker actions on the given vertical packet system.

Here `G` is the geometry parameter controlling slots and literal horizontal
packets. `E` and color `cv` determine which curve the *markers* for the
vertical variables belong to; this need not be the same as `G`.
-/
@[ext] structure Marks (pkt : PacketSys S G κ) (E : Geo) (cv : Color) where
  axes : AxisActions (geoMarkAlg E cv) pkt.W

variable {E : Geo} {cv : Color}

namespace Marks

variable {pkt : PacketSys S G κ}

instance : CoeFun (Marks pkt E cv) (fun _ => AxisActions (geoMarkAlg E cv) pkt.W) :=
  ⟨axes⟩

/-- The marker actions commute, cover, are linear, and respect packets.
Validity of the packet system itself is a separate condition. -/
structure Valid (M : Marks pkt E cv) : Prop where
  commuting : M.axes.Commuting
  mark (i : κ) : pkt.MarkValid (M i)

/-- Restrict the multi-axis action to separate actions. -/
def ofFull (pkt : PacketSys S G κ) (m : pkt.Mark (geoMarkAlg E cv)) :
    Marks pkt E cv where
  axes := m.axes

variable {m : pkt.Mark (geoMarkAlg E cv)}

@[simp] theorem axes_ofFull : (ofFull pkt m).axes = m.axes := rfl

theorem valid_ofFull (h : pkt.MarkValid m) : (ofFull pkt m).Valid where
  commuting := m.commuting_axes
  mark i := {
    linear := h.linear.axes i
    commutes := h.commutes.axes i
    cover := h.cover.axes i
    respects _ A C := h.respects _ A C
  }


/-- Admits enhancement to a valid full marker action. We use this on
a packet system valid in full mode. -/
def IsFull (M : Marks pkt E cv) : Prop :=
  ∃ m : pkt.Mark (geoMarkAlg E cv), pkt.MarkValid m ∧ M = ofFull pkt m

theorem isFull_ofFull (h : pkt.MarkValid m) : (ofFull pkt m).IsFull :=
  ⟨m,h,rfl⟩

theorem IsFull.valid {M : Marks pkt E cv} (h : M.IsFull) : M.Valid := by
  obtain ⟨_,h,rfl⟩ := h
  exact valid_ofFull h

end Marks

/--
Configuration of a vertical-horizontal system with markers.

* Vertical data: packet system (`κ` axes) with separate marker actions.
  Slot of interest: box `B`, scalar width `w`. Scope `Y` selects the
  vertical markers and freezes other widths.
* Horizontal data: geometry `G`, axes `η`. Scope `Z` gives their markers.
* `J` should be the combined scope of markers in this configuration.

Even when combining systems with different numbers of markers, or
changing the frozen vertical widths, we can keep the entire vertical
packet system and marker tuple definitionally the same.
-/
structure Coupled (S : ArithSys) (E G : Geo) (cv ch : Color)
    (κ η : Type) [Finite κ] [Finite η] (Y Z J : Scope) where
  pkt : PacketSys S G κ
  marks : Marks pkt E cv
  B : Box
  w : ℝ
  view : View κ Y
  z : η ≃ Z

namespace Coupled

variable {ch : Color} {η : Type} [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

structure Valid : Prop where
  packet : ∃ m d K, C.pkt.Valid m d K
  marker : C.marks.Valid
  view : C.view.Valid cv
  geo : G = ch.geo E
  uni : Uniform Z ch
  parts : FParts₂ Y Z J

/-- Combined diagonal width. -/
def wt (a : κ → ℚ) (c : η → ℚ) : Width :=
  C.view.wt a + diagW (c ∘ C.z.symm)

/-- Fitting coordinates: all widths positive, respecting frozen widths. -/
structure Fit (a : κ → ℚ) (c : η → ℚ) : Prop where
  vert : C.view.Fit a
  horiz : ∀ j, 0 < c j

end Coupled
end OAI.NumberTheory.BSD.C07
