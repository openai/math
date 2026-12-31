module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Image
public import OAI.NumberTheory.Langlands.Prices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Mapping slots from enclosing boxes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {φ : Map R S}

section
variable (φ Q l) (X : Pennant P L G)
local notation "Y" => postPennant φ Q X

structure Loom : Prop where
  src : X.label.SlotValid X.label.slots X.label.eval X.label.boxMap
  tgt : (Y).label.SlotValid (Y).label.slots (Y).label.eval (Y).label.boxMap
  left {f} : l.SlotOK 0 f → ∀ {w}, X.label.SlotOK w f
  right {f} : l.SlotOK 0 f → ∀ {w}, (Y).label.SlotOK w f
  uses : X.tape.uses = t.uses
  slotK (B w f) : (Y).label.slotK B w f = φ.g.sub (X.label.slotK B w f)
end

namespace Loom

private theorem sat {A : R.Bundle} {x} (hx : A.Rational x) :
    φ.c.sub (A.sat x) = (φ.bundle A).sat (φ.g.sub x) := by
  have e := φ.sub_satVia (φ.bundle A) (IsoA.refl _) hx
  simp at e
  erw [(φ.bundle A).map_aid] at e
  simpa using e

variable {X : Pennant P L G} (h : Loom Q l φ X)
local notation "Y" => postPennant φ Q X
variable {B C : Box L} {f g : Profile G} {u w : ℝ}
include h

theorem box_epic (hf : l.SlotOK 0 f) (hb : f ≤ B.profile) :
    (φ.c.map (X.label.boxMap B w f)).Epic :=
  φ.exactC.map_epic (h.src.boxMap_epic B (h.left hf) hb)

theorem box_ker (hf : l.SlotOK 0 f) (hb : f ≤ B.profile) :
    (φ.c.map (X.label.boxMap B w f)).ker = ((Y).label.boxMap B w f).ker := by
  rw [← φ.exactC.sub_ker, h.src.boxMap_ker B (h.left hf) hb,
    h.tgt.boxMap_ker B (h.right hf) hb, h.slotK]
  exact sat ((h.left hf (w := w)).regular B w)

def isoBox (w) (hf : l.SlotOK 0 f) (hb : f ≤ B.profile) :
    IsoA (φ.c (X.label.slots.slot w f).obj) ((Y).label.slots.slot w f).obj :=
  (h.box_epic hf hb).iso (h.tgt.boxMap_epic B (h.right hf) hb) (h.box_ker hf hb)

theorem box (hf : l.SlotOK 0 f) (hb : f ≤ B.profile) :
    φ.c.map (X.label.boxMap B w f) ≫ₐ (h.isoBox w hf hb).hom =
      (Y).label.boxMap B w f :=
  Mor.Epic.iso_hom ..

theorem ev (hf : l.SlotOK 0 f) (hb : f ≤ B.profile) (hw : 0 ≤ w) :
    φ.c.map (X.label.eval w f) ≫ₐ (h.isoBox w hf hb).hom = (Y).label.eval w f := by
  rw [← h.src.ev_boxMap B (h.left hf) hb hw, AF.map_seq, Mor.seq_assoc, h.box]
  exact h.tgt.ev_boxMap B (h.right hf) hb hw

theorem rad (hf : l.SlotOK 0 f) (hb : f ≤ B.profile)
    {p} (hp : p ∈ X.tape.uses) (le : u ≤ w) :
    φ.c.map (X.label.slots.rad p u w f) ≫ₐ (h.isoBox w hf hb).hom =
      (h.isoBox u hf hb).hom ≫ₐ (Y).label.slots.rad p u w f := by
  apply (h.box_epic hf hb).cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq, h.src.boxMap_rad B hp (h.left hf) hb le,
    AF.map_seq, Mor.seq_assoc, h.box, ← Mor.seq_assoc _ (h.isoBox u hf hb).hom,
    h.box]
  exact (h.tgt.boxMap_rad B hp (h.right hf) hb le).symm

theorem high (hf : l.SlotOK 0 f) (hb : f ≤ B.profile) (hc : f ≤ C.profile)
    (hw : f.mass < w) :
    (h.isoBox w hf hb).hom = (h.isoBox w hf hc).hom := by
  have hw₀ := f.mass_nonneg.trans hw.le
  apply (φ.exactC.map_epic (h.src.eval_epic (h.left hf) hw)).cancel.mp
  rw [h.ev hf hb hw₀, h.ev hf hc hw₀]

theorem independent (u) (hf : l.SlotOK 0 f) (hb : f ≤ B.profile) (hc : f ≤ C.profile) :
    (h.isoBox u hf hb).hom = (h.isoBox u hf hc).hom := by
  obtain ⟨p,hp⟩ := h.src.infinite.nonempty
  obtain ⟨w,hw⟩ := exists_gt (max u f.mass)
  obtain ⟨le,mass⟩ := max_lt_iff.mp hw
  apply (h.tgt.rad_monic hp (h.right hf) le.le).cancel.mp
  rw [← h.rad hf hb hp le.le, ← h.rad hf hc hp le.le, h.high hf hb hc mass]

theorem res (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g)
    (hb : f ≤ B.profile) (le : g ≤ f) :
    φ.c.map (X.label.slots.res w f g) ≫ₐ (h.isoBox w hg (le.trans hb)).hom =
      (h.isoBox w hf hb).hom ≫ₐ (Y).label.slots.res w f g := by
  apply (h.box_epic hf hb).cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq,
    h.src.boxMap_res B ⟨h.left hg,h.left hf,le⟩ hb, h.box,
    ← Mor.seq_assoc, h.box]
  exact (h.tgt.boxMap_res B ⟨h.right hg,h.right hf,le⟩ hb).symm

omit h in
theorem enclosing (hf : l.SlotOK 0 f) : ∃ B : Box L, f ≤ B.profile :=
  hf.fits.resolve_left (not_lt.mpr f.mass_nonneg)

set_option backward.isDefEq.respectTransparency.types false in
theorem strand (w : ℝ) (f : Profile G) :
    ∃ (a : Mor (φ.c (X.slot w f).obj) ((Y).slot w f).obj)
      (b : Mor ((Y).slot w f).obj (φ.c (X.slot w f).obj)),
      ∀ hf : l.SlotOK 0 f,
        (a ≫ₐ b = aid _) ∧ (b ≫ₐ a = aid _) ∧
        ∀ (B : Box L) (hb : f ≤ B.profile),
          a = (h.isoBox (w + X.shift) hf hb).hom := by
  by_cases hf : l.SlotOK 0 f
  · obtain ⟨B,hb⟩ := enclosing hf
    refine ⟨(h.isoBox (w + X.shift) hf hb).hom,(h.isoBox (w + X.shift) hf hb).inv,
      fun _ => ⟨?_,?_,fun _ hc => h.independent _ hf hb hc⟩⟩
    · simp
    · simp
  · exact ⟨0,0,fun hh => (hf hh).elim⟩

theorem stitch : ∃ k : Patch φ Q X, Stitched l k := by
  choose a b s using h.strand
  let k : Patch φ Q X := ⟨a,b⟩
  have eq (w) {f} (hf : l.SlotOK 0 f) {B : Box L} (hb : f ≤ B.profile) :
      k.out w f = (h.isoBox (w + X.shift) hf hb).hom :=
    (s w f hf).2.2 B hb
  refine ⟨k,fun w _ hf => (s w _ hf).1,fun w _ hf => (s w _ hf).2.1,?_,?_,?_,?_⟩
  · intro B w f hf hb
    rw [eq w hf hb]
    exact h.box hf hb
  · intro w f hf hw
    obtain ⟨B,hb⟩ := enclosing hf
    rw [eq w hf hb]
    exact h.ev hf hb hw
  · intro p u w f hp le hf
    obtain ⟨B,hb⟩ := enclosing hf
    rw [eq w hf hb, eq u hf hb]
    exact h.rad hf hb (h.uses.symm ▸ hp) (by gcongr)
  · intro w f g hf hg le
    obtain ⟨B,hb⟩ := enclosing hf
    rw [eq w hg (le.trans hb), eq w hf hb]
    exact h.res _ hf hg hb le

end Loom

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
