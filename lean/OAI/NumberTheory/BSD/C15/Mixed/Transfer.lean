module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
import OAI.NumberTheory.BSD.AG.Widths.Pull
import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.C14.Tape.DMap

/-!
# Packet transport

* rotation (unimodular marker substitution)
* triangle, scaling

The last two are an interface for rank transfer from the plain
horizontal system. In particular we are not using a blanket
PP-rank assertion: we want specific inclusions among packets, and
our packet cuts come from compatible subfunctors.

For external-product transport see also `ManyPacket`.
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Mixed

open Horiz FMat

namespace Bank

variable [RotateAPI] [TorsAPI]
variable {X : Case} {S : ArithSys} (F : Bank X S) {s t s' t' : Shape} {A : Width}
variable {v : MarkRow}

lemma rotate_short {h : ℚ}
    (st : s.Rotates t A) (st' : s'.Rotates t' A)
    (hs : s.Step s' (h • outer v))
    (hv : WallRow s.z .E v) (P : Dyad) (hh : 0 ≤ h) :
    (F.rotate s' t' A).fiber ∘ₒ F.short s s' v P h =
      F.short t t' (A.vecMul v) P h ∘ₒ (F.rotate s t A).fiber := by
  have e : (fun D => pullM A (tors X.E .E v P h D)) = tors X.E .E (A.vecMul v) P h :=
    funext (pullM_tors X.E P h hv.row.toRatRow st.unimod.sub.toRatBlock)
  rw [short, short, F.rotateLaw.mul st st' hs (ok_tors X.E hv.row P.isOfFinAddOrder hh), e]

lemma rotate_j (st : s.Rotates t A) (hv : WallRow s.z .E v) (P : Dyad) (h : ℚ) :
    (F.rotate s t A).fiber.dmap (F.j t (A.vecMul v) P h) = F.j s v P h := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [F.j_neg hh, F.j_neg hh, Hom.dmap_bot]
  rw [F.j_eq hh, F.j_eq hh]
  have d := hv.smul st.left.unif_z.2 h
  have r := st.dec_z d
  rw [pullW_smul, pullW_outer] at r
  have sq := F.rotate_short r st (.dec st.left d) hv P hh
  have e := Hom.dmap_dcomap_eq_horiz sq
      (F.rotateIso st).fiber.surjective_dapply (F.rotateIso r).fiber.injective_dapply ⊥
  rw [Hom.dmap_bot] at e
  exact e

lemma rotate_J (st : s.Rotates t A) (hv : WallRow s.z .E v) (P : Dyad) (a : ℝ) :
    (F.rotate s t A).fiber.dmap (F.J t (A.vecMul v) P a) = F.J s v P a := by
  simp only [F.J_def, Hom.dmap_iSup, F.rotate_j st hv]

end Bank

/-- Elementary integer-linear packet relations.

For triangle all we require apart from shape/wall validity and
nonnegative depths is that doing **both input decrements** leaves a
positive marker block. In particular we don't require the decrement
for the right hand side to leave positivity.
-/
class TriangleAPI : Prop where
  j_triangle {X S} (F : Bank X S) {s : Shape} (hs : s.Valid)
      {v w} (hv : WallRow s.z .E v) (hw : WallRow s.z .E w) (P Q : Dyad)
      {m n : ℤ} (hne : m • v + n • w ≠ 0)
      {h k : ℚ} (hh : 0 ≤ h) (hk : 0 ≤ k)
      (pd : (s.dec (h • outer v + k • outer w)).Good) :
    F.j s v P h ⊓ F.j s w Q k ≤ F.j s (m • v + n • w) (m • P + n • Q) (h + k)
  j_scaling {X S} (F : Bank X S) {s : Shape} (hs : s.Valid)
      {v} (hv : WallRow s.z .E v) (P : Dyad) {m : ℤ} (hm : m ≠ 0) (h : ℚ) :
    F.j s v P h ≤ F.j s (m • v) (m • P) h

namespace Bank

export TriangleAPI (j_triangle j_scaling)

variable [TriangleAPI]
variable {X : Case} {S : ArithSys} (F : Bank X S) {s : Shape} {v : MarkRow}

lemma J_scaling (hs : s.Valid) (hv : WallRow s.z .E v)
    (P : Dyad) {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    F.J s v P a ≤ F.J s (m • v) (m • P) a :=
  F.J_le_iff.mpr fun h hh => (F.j_scaling hs hv P hm h).trans (F.j_le_J hh)

end Bank

namespace Bank

variable [MulAPI] [TorsAPI]
variable {X : Case} {S : ArithSys} (F : Bank X S) {s t : Shape} {v : MarkRow}

/-- Sign symmetry, directly from the multipliers. -/
lemma short_pair_neg {h : ℚ}
    (st : s.Step t (h • outer v))
    (hv : WallRow s.z .E v) (P : Dyad) (hh : 0 ≤ h) :
    F.short s t (-v) (-P) h = F.short s t v P h :=
  (F.mulLaw.congr st (ok_tors X.E hv.row P.isOfFinAddOrder hh)
    (tors_neg X.E hv.row.toRatRow P.isOfFinAddOrder hh).symm).symm

lemma j_pair_neg (hs : s.Valid) (hv : WallRow s.z .E v) (P : Dyad) (h : ℚ) :
    F.j s (-v) (-P) h = F.j s v P h := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [F.j_neg hh, F.j_neg hh]
  rw [F.j_eq hh, F.j_eq hh, outer_neg,
    F.short_pair_neg (.dec hs (hv.smul hs.unif_z.2 h)) hv P hh]

lemma J_pair_neg (hs : s.Valid) (hv : WallRow s.z .E v) (P : Dyad) (a : ℝ) :
    F.J s (-v) (-P) a = F.J s v P a := by
  simp only [F.J_def, F.j_pair_neg hs hv]

end Bank
end OAI.NumberTheory.BSD.Mixed
