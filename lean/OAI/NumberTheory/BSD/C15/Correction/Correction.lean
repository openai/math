module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.Cat.Joint
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.C03.Slope.Joint

/-!
# Zero-energy correction for mixed widths

PSD comparisons between two shapes, allowing correction on the right
by an auxiliary square of energy zero. Arrows preserve images of all
literal multipliers.
-/

public section

namespace OAI.NumberTheory.BSD.Mixed

open ShaFiniteness Stage Horiz FMat
open scoped ComplexOrder

variable {X : Case} {S : ArithSys} (F : Bank X S) {s t : Shape}

/-- Preservation of images. -/
structure Bank.Preserves (s t : Shape) (f : (F.obj s).fiber ⟶ₒ (F.obj t).fiber) : Prop where
  left : s.Valid
  right : t.Valid
  same : s.Same t
  map_range {d : Width} {g b} (hd : GoodWidthIn s.z d) (hg : OK X.E d g b) :
    f.map (F.mul (s.dec d) s g).range ≤ (F.mul (t.dec d) t g).range

class Correction : Prop where
  exists_correction {X : Case} {S : ArithSys} (F : Bank X S) {s t : Shape}
      (hs : s.Good) (ht : t.Valid) (hst : s.Same t)
      {v : MarkRow} (hv : GoodRowIn s.u .E v) {a : ℚ} (ha : 0 ≤ a)
      (he : energy X (a • outer v) = 0) (hle : s.w ≤ t.w + a • outer v) :
    ∃ (ι : Type) (_ : Finite ι) (f : ι → (F.obj s ⟶ᵦ F.obj t)),
      JointEpi (fun i => (f i).fiber) ∧ ∀ i, F.Preserves s t (f i).fiber

namespace Bank

export Correction (exists_correction)

lemma slopesGE_mono [Correction] (hs : s.Good) (ht : t.Valid) (hst : s.Same t)
    (hle : s.w ≤ t.w) {r : ℝ} (hr : (F.obj s).SlopesGE r) : (F.obj t).SlopesGE r := by
  obtain ⟨ι, _, f, hf, _⟩ :=
    F.exists_correction hs ht hst .zero le_rfl (by simp) (by simpa using hle)
  exact AC.Bundle.slopesGE_of_jointEpi (fun _ => hr) (fun i => (f i).integral) hf

variable [TorsAPI] {F} {f : (F.obj s).fiber ⟶ₒ (F.obj t).fiber}
  {v : MarkRow} {P : Dyad}

lemma Preserves.dmap_j (hf : F.Preserves s t f)
    (hv : WallRow s.z .E v) {a : ℚ} : f.dmap (F.j t v P a) ≤ F.j s v P a := by
  rcases lt_or_ge a 0 with ha|ha
  · rw [F.j_neg ha, f.dmap_bot]
    exact bot_le
  rw [F.j_eq ha, F.j_eq ha]
  exact (f.gc _ _).mp (hf.map_range (hv.smul hf.left.unif_z.2 a)
    (ok_tors X.E hv.row P.isOfFinAddOrder ha))

lemma Preserves.dmap_J (hf : F.Preserves s t f)
    (hv : WallRow s.z .E v) {a : ℝ} : f.dmap (F.J t v P a) ≤ F.J s v P a :=
  F.dmap_J_le _ (fun _ => hf.dmap_j hv)

end Bank
end OAI.NumberTheory.BSD.Mixed
