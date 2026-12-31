module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Radix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
# From linked places to a radix

The pair of steps generates by coprimality. Their relative character
is additive (in fact it is the generic scalar of the link iso itself).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link

open scoped Ac

variable {R : Arith} {v w : R.Place}

private theorem isLocal_of_step {Q : R.C} {s t : ℝ} (h : s ≤ t)
    (p : Mor (v.line t) Q) (hp : p.Epic) (hz : v.step s t ≫ₐ p = 0) : v.IsLocal Q := by
  let e := v.windowProj_short h
  exact (v.isLocal_window s t).of_epic (f := e.exact.desc e.epic p hz)
    (.of_seq (f := v.windowProj s t) (by rw [e.exact.seq_desc]; exact hp))

theorem epic_steps (cp : v.Coprime w) {s t : ℝ} (h : s ≤ t)
    (e : IsoA (w.line s) (v.line s)) (d : IsoA (w.line t) (v.line t)) :
    (bip.desc (v.step s t) (e.inv ≫ₐ w.step s t ≫ₐ d.hom)).Epic := by
  let f := bip.desc (v.step s t) (e.inv ≫ₐ w.step s t ≫ₐ d.hom)
  have hz : IsZeroA f.range.quot := by
    apply cp.isZero
    · refine isLocal_of_step h _ f.range.proj_epic ?_
      simpa [f] using Mor.pre bip.inl f.exact_range.seq_eq_zero
    · refine isLocal_of_step h _ (d.hom_epic.seq f.range.proj_epic) ?_
      simpa [f] using Mor.pre (e.hom ≫ₐ bip.inr) f.exact_range.seq_eq_zero
  exact f.exact_range.epic_iff.mpr (hz.eq_to _)

variable (l : w.Link v) (h : w.weight = v.weight)

abbrev aligned (t : ℝ) : IsoA (w.line t) (v.line t) :=
  l.iso (show w.weight * t = _ by rw [h])

def character (t : ℝ) : Mor (tUnit R.G) (tUnit R.G) :=
  (w.lineBundle t).map (v.lineBundle t) (l.aligned h t).hom

theorem aligned_zero :
    w.lineUnit.inv ≫ₐ (l.aligned h 0).hom = v.lineUnit.inv := by
  apply v.lineUnit.hom_monic.cancel.mp
  rw [Mor.seq_assoc]
  have : (l.aligned h 0).hom ≫ₐ v.lineUnit.hom = _ := l.zero _
  rw [this, IsoA.inv_hom, IsoA.inv_hom]

theorem character_zero : l.character h 0 = aid _ := by
  have e := congrArg (R.unit.map (v.lineBundle 0)) (l.aligned_zero h)
  rw [Bundle.map_seq _ (w.lineBundle 0), map_lineUnit_inv, map_lineUnit_inv, Mor.aid_seq] at e
  exact e

theorem character_add (s t : ℝ) :
    l.character h (s+t) = l.character h s ≫ₐ l.character h t := by
  have m : (w.lineMul (show s + t = _ from rfl)).hom ≫ₐ (l.aligned h (s+t)).hom =
      ((l.aligned h s).hom ⊗ₐ (l.aligned h t).hom) ≫ₐ (v.lineMul rfl).hom :=
    l.mul _ _ _ _ _
  have e := congrArg (((w.lineBundle s).tensor (w.lineBundle t)).map (v.lineBundle _)) m
  rw [Bundle.map_seq _ (w.lineBundle _),
    Bundle.map_seq _ ((v.lineBundle _).tensor (v.lineBundle _)),
    map_lineMul_hom, map_lineMul_hom, Bundle.map_tensor] at e
  apply (tLUnit (tUnit R.G)).hom_epic.cancel.mp
  refine e.trans ?_
  change (l.character h s ⊗ₐ l.character h t) ≫ₐ (tLUnit _).hom = _
  rw [← wr_seq_wl, Mor.seq_assoc, tLUnit_nat, ← Mor.seq_assoc,
    ← tScalar_slide, tScalar_unit, Mor.seq_assoc]

theorem character_sub {s t : ℝ} (g : s ≤ t) :
    (v.lineBundle s).map (v.lineBundle t)
        ((l.aligned h s).inv ≫ₐ w.step s t ≫ₐ (l.aligned h t).hom) =
      l.character h (t-s) := by
  have e : (v.lineBundle s).map (w.lineBundle s) (l.aligned h s).inv ≫ₐ
      l.character h s = aid _ := by
    rw [character, ← Bundle.map_seq, IsoA.inv_hom, Bundle.map_aid]
  have d : l.character h t = l.character h s ≫ₐ l.character h (t-s) := by
    rw [← l.character_add, add_sub_cancel]
  rw [Bundle.map_seq _ (w.lineBundle s), Bundle.map_seq _ (w.lineBundle t),
    w.map_step g, Mor.aid_seq]
  change _ ≫ₐ l.character h t = _
  rw [d, ← Mor.seq_assoc, e, Mor.aid_seq]

variable (c : v.Coprime w) (hv : v.weight = 1) (hw : w.weight = 1)

/-- The radix on the *target* place of a link. -/
abbrev radix : R.Radix where
  v := v
  weight := hv
  χ := l.character (hw.trans hv.symm)
  zero := l.character_zero _
  add := l.character_add _
  steps g := ⟨_, l.character_sub _ g, epic_steps c g _ _⟩

theorem radix_step {s t : ℝ} (g : s ≤ t) :
    (l.radix c hv hw).step s t =
      (l.aligned (hw.trans hv.symm) s).inv ≫ₐ
        w.step s t ≫ₐ (l.aligned (hw.trans hv.symm) t).hom := by
  apply (v.lineBundle s).map_injective (v.lineBundle t)
  exact ((l.radix c hv hw).map_step g).trans (l.character_sub _ g).symm

theorem radix_b {t : ℝ} (g : 0 ≤ t) :
    (l.radix c hv hw).b t =
      w.lineUnit.inv ≫ₐ w.step 0 t ≫ₐ (l.aligned (hw.trans hv.symm) t).hom := by
  change v.lineUnit.inv ≫ₐ (l.radix c hv hw).step 0 t = _
  rw [l.radix_step _ _ _ g, ← l.aligned_zero (hw.trans hv.symm), Mor.seq_assoc,
    IsoA.hom_inv_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link
