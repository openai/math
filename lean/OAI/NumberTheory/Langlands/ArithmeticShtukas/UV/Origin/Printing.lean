module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Vera

/-!
# Printing prompt menus with URI offers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable (z : Origin l a) (x y : ℕ)
variable {Ω : Plaque S}

open Almanac Tags.String


/-- This stool can turn the given prompt into an offer **at every
eligible fare**. It also reaches to the required depth on any locked
campaign, regardless of the fare. -/
structure Print (d : Prompt (z.banner x y) z.cradle Ω) (H : ℝ) where
  seat : Stool l
  carved : seat.Carved
  label : seat.label = d.port.d
  low : ∀ s, TagSynch z.ρ (Cradle.residual S p) s →
    Synch H (z.cradle.cm d.aux s)
      (seat.cut z.cradle.nest z.cradle.ready d.aux s)
  near : ∃ δ > 0, ∀ s, TagSynch z.ρ (Cradle.residual S p) s →
    Synch δ z.root (seat.cut z.cradle.nest z.cradle.ready d.aux s)

variable {z x y}

namespace Print

variable {d : Prompt (z.banner x y) z.cradle Ω} {H : ℝ}
variable (m : z.Print x y d H)

def receipt (q : ℚ × ℚ) : Pose l × Pose l :=
  (⟨m.seat,d.aux,d.port.U,q.1⟩,⟨m.seat,d.aux,d.port.V,q.2⟩)

lemma port_receipt (q : ℚ × ℚ) : port (m.receipt q).1 (m.receipt q).2 = d.port :=
  Portico.ext m.label rfl rfl

lemma offer {q : ℚ × ℚ} (h : Fare.Fits (q.1,q.2) z.j) :
    z.Offer Ω (m.receipt q).1 (m.receipt q).2 := by
  have k : (z.banner x y).Reads (port (m.receipt q).1 (m.receipt q).2) := by
    rw [m.port_receipt]; exact d.reads
  refine ⟨⟨h.left,m.carved,k.1,m.near⟩,⟨h.right,m.carved,k.2,m.near⟩,
    rfl,rfl,h.2.2,?_⟩
  rw [m.port_receipt]
  exact d.inside

variable {I : Type} (v : I → Venue l (fun _ => a))

def centers : (z.banner x y).Centers v :=
  fun i => some (m.seat.cut z.cradle.nest z.cradle.ready d.aux ((v i).tag x))

lemma ticket_receipt (q : ℚ × ℚ) :
    z.ticket x y v (m.receipt q).1 (m.receipt q).2 =
      ⟨d.port,(q.1,q.2),m.centers v⟩ := by
  unfold ticket
  rw [m.port_receipt]
  rfl

variable {v}

lemma reaches {U : UFrame I} (h : z.Locked U x v) :
    z.cradle.Reaches (z.banner x y) U d.aux H (m.centers v) :=
  h.mono fun _ hi => ⟨_,rfl,m.low _ hi⟩

end Print

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}
variable {good : ∀ o : Outpost B, S.Scope o.p → Prop}


lemma print_exists {l : S.Scope o.p} {z : Origin l a}
    (k : Playhouse S B good) (ok : good o l) (hz : 0 < z.ρ)
    (d : Prompt (z.banner x y) z.cradle Ω) {H : ℝ} (h : 0 < H) :
    Nonempty (z.Print x y d H) := by
  obtain ⟨s,hs,e,hlo⟩ := k.carve ok d.port.d (Cradle.residual S o.p) z.ρ H
    d.aux z.cradle.nest z.cradle.ready hz
  have low : ∀ t, TagSynch z.ρ (Cradle.residual S o.p) t →
      Synch H (z.cradle.cm d.aux t) (s.cut z.cradle.nest z.cradle.ready d.aux t) := hlo
  refine ⟨s,hs,e,low,?_⟩
  obtain ⟨δ,hδ,near⟩ := d.tender
  exact ⟨min (min δ z.ρ) H, lt_min (lt_min hδ hz) h, fun t ht =>
    ((near.mono (min_le_left ..)).trans
      ((z.cradle.synch ht d.aux).mono (min_le_right ..))).mono (min_le_left ..) |>.trans
        ((low _ ht).mono (min_le_right ..))⟩

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
