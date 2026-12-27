module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Harmony
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Iris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame

/-!
# Chroma

Color-isolation for sensor slots.
A root zone picks out a corner of a marked slot.
If two natural transformations of marked slots agree after
postrestriction to this corner, their difference factors
through the source beam (increase the sheet by the zone
part of the pin).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat LegTwist Pin

variable {C : Context} (b : Cabin C) (p : Nat.Primes) (n : ℕ) (a : Spokes)
variable (v : Place ℚ) (t : ℝ) (U : Zones v)

/-- Zone pin. -/
def patchCut := b.tuneCut p (b.stamp a (part v U t))

lemma patch_le : b.patchCut p a v t U ≤ b.score p a v t :=
  (b.tuneCut p).monotone' (b.stamp_mono a (part_le v U t))

abbrev refrain := b.patchCut p a v t U :: b.lines p a

abbrev soloNotes := b.desk (b.refrain p a v t U)

lemma restrict_patch :
    (b.radio p n).Restr (b.notes p a v t) (b.soloNotes p a v t U) :=
  (b.radio p n).restr_of_le <| by
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,List.mem_cons_self,STw.plainCut.monotone' (b.patch_le ..)⟩
    · exact ⟨q, List.mem_cons.mpr (.inr h),le_rfl⟩

lemma patch_ord :
    STw.plainCut (b.patchCut p a v t U) =
      STw.ordPin p (b.axis a.root) (part v U t) :=
  STw.ofTT_cut_pinCut ..

lemma score_ord :
    STw.plainCut (b.score p a v t) =
      STw.ordPin p (b.axis a.root) (mark v t) :=
  STw.ofTT_cut_pinCut ..

lemma patch_add :
    STw.plainCut (b.patchCut p a v t U) +
      STw.plainCut (b.patchCut p a v t Uᶜ) =
        STw.plainCut (b.score p a v t) := by
  rw [score_ord,patch_ord,patch_ord,← map_add,part_add_compl]

private lemma patch_inc (w) :
    ∀ d, IsIso (QSlot.inc ((b.radio p n).slot w (b.soloNotes p a v t Uᶜ))
      (STw.plainCut (b.patchCut p a v t U)) d) :=
  (b.radio p n).iso_inc_of_acyclic w
    (a := STw.plainCut (b.patchCut p a v t Uᶜ))
    (by
      erw [patch_ord,patch_ord]
      apply Sense.acyclic_ordPin_pair
      exact part_apart disjoint_compl_left t t)
    ((b.radio p n).killed List.mem_cons_self)

/-- Note slot as a plain-slice functor. -/
abbrev stave (w : Wrd Unit) :=
  (b.radio p n).tenor (b.timbre a.root w) (b.notes p a v t)

/-- Restriction to the zone corner. -/
abbrev patchRestr (w : Wrd Unit) :
    b.stave p n a v t w ⟶
      (b.radio p n).tenor (b.timbre a.root w) (b.soloNotes p a v t U) :=
  Functor.whiskerLeft _ ((b.radio p n).res _ (b.restrict_patch p n a v t U))

variable {b p n a v t}

/-- Agreement on the corner. -/
def Unison (U : Zones v) {x y : Wrd Unit}
    (f g : b.stave p n a v t x ⟶ b.stave p n a v t y) : Prop :=
  f ≫ b.patchRestr p n a v t U y = g ≫ b.patchRestr p n a v t U y

lemma Unison.factor {U : Zones v} {x y : Wrd Unit}
    {f g : b.stave p n a v t x ⟶ b.stave p n a v t y}
    (h : Unison U f g)
    {d d' : b.bare p} (w : d ⟶ d')
    (r : d + (b.patchCut p a v t U).val = d') :
    ∃ u, f.app d - g.app d = (b.stave p n a v t x).map w ≫ u :=
  factor_slot (b.patch_add p a v t U) (b.patch_inc p n a v t U _)
    (b.restrict_patch p n a v t U _) (b.restrict_patch p n a v t Uᶜ _)
    ((LegTwist.slice 0).functor.map w) (by
      change plain d + plain _ = plain d'
      rw [← map_add,r]) (f.naturality w) (g.naturality w)
    (NatTrans.congr_app h d)

variable {U} {D E : Sheet C}

lemma Covers.chord_patch (h : b.Covers D a)
    (e : Beam D E a.root U (max t 0)) (p : Nat.Primes) (c : Ceiling) :
    b.chord p D a c + (b.patchCut p a v t U).val = b.chord p E a c := by
  change SBase.ofOrd p _ + SBase.ofOrd p _ = SBase.ofOrd p _
  rw [← map_add,top,top,b.rect_add D h.root e.center e.off,add_right_comm (b.rect D)]
  rfl

lemma Covers.afterBeam (h : b.Covers D a) (e : Beam D E a.root U t) :
    b.Covers E a := by
  refine ⟨?_,h.face,h.valid⟩
  intro j hj
  obtain rfl|ne := eq_or_ne j a.root
  · exact h.root
  apply h.room
  change D j ≠ _
  rw [← e.off j ne]; exact hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
