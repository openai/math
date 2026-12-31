module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chromatic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Traces.Trace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Trace relation transfers secure-pair axioms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R] {F G : Fabric R (Paint K)}
variable {i j : ℕ} {e e' : Seam K}

theorem BasicWeft.sparse (h : F.BasicWeft) (r : Pixel.ReceiptAPI K)
    (ne : i ≠ j) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hc : HasCompactSupport e) (hc' : HasCompactSupport e')
    (d : e.Apart 1 e') :
    ∃ q : Pin, F.Guard {seam i j e, seam i j e'} (mark j (Pole.pin K q)) := by
  have sep (z) : e z = 0 ∨ e' z = 0 := by
    by_contra! bad
    have z := d bad.1 bad.2
    norm_num at z
  obtain ⟨q, _, g⟩ := r.sparse ne he (Seam.exists_box hc) he' (Seam.exists_box hc') sep
  exact ⟨q, h.guard (.apart ne he he' hc hc' d) g⟩

theorem Weft.sparse (h : F.Weft) (r : Pixel.ReceiptAPI K)
    (ne : i ≠ j) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hc : HasCompactSupport e) (hc' : HasCompactSupport e')
    (d : e.Apart 1 e') :
    ∃ q : Pin, F.Guard {seam i j e, seam i j e'} (mark j (Pole.pin K q)) :=
  h.toBasicWeft.sparse r ne he he' hc hc' d

namespace Traces

theorem secure (t : F.Traces G) (r : Pixel.ReceiptAPI K) (h : F.BasicWeft)
    {a b g} (s : Secure a b) (f : F.Guard {a, b} g) : G.Guard {a, b} g := by
  have hm := h.monic s.symm
  cases s with
  | marks ne ha hb => exact t.marks ne ha hb f
  | seam_mark ne he ha hc => exact t.seam_mark ne he hc ha f
  | mark_seam ne ha he hc => exact t.mark_seam ne he hc ha f
  | fork n m k he he' hc hc' => exact t.triangle n m k he hc he' hc' f
  | apart ne he he' hc hc' d =>
    obtain ⟨_, v⟩ := h.sparse r ne he he' hc hc' d
    exact t.split ne he hc hm v f

theorem basicWeft (t : F.Traces G) (r : Pixel.ReceiptAPI K) (h : F.BasicWeft) : G.BasicWeft where
  monic s := t.monic s.right (h.monic s)
  guard s e := t.secure r h s (h.guard s e)

theorem weft (t : F.Traces G) (r : Pixel.ReceiptAPI K) (h : F.Weft) : G.Weft where
  toBasicWeft := t.basicWeft r h.toBasicWeft
  triangle n m k he he' g hc hc' cg tri :=
    t.triangle n m k he hc he' hc' (h.triangle n m k he he' g hc hc' cg tri)
  grip ne he hc ha hb g := t.marks ne ha hb (h.grip ne he hc ha hb g)

omit [SecondCountableTopology K] [Stabilizers K] [HasContact K] in
theorem chromatic (t : F.Traces G) (h : F.Chromatic) : G.Chromatic := by
  constructor
  intro i j ne e l u b he E S g hg
  have z := h.tint ne he E S hg
  exact ⟨z.nonneg, z.le, t.monic z.nonneg z.monic,
    t.split_mark ne (he.tint _).nonneg (he.tint _).compact z.monic z.guard⟩

end Traces
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
