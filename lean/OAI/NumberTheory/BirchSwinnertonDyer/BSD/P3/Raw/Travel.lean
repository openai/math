module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Passes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slopes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Passenger

/-!
# Depth travel fees

Sharper bounds for scalar shifts, and detection via splitting one leaf.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw
open P2 Rx P4

variable {C : Context} {D E : Sheet C} {a b : Spokes}

namespace Pass
variable {d t : ℝ} {v : Place ℚ}

/-- New-root guards old-root: pole propagation. -/
lemma allows_pole (h : Pass D E a b) (M : FAb) (ne : a.root ≠ b.root)
    (hd : 0 ≤ d) (ht : 0 ≤ t)
    (g : Guards (ofSeam (b.spoke a.root).profile)
      (ofX (d • Pole.atBase v)) (t • Pole.atBase v)) :
    ((D.shift E a b M).localMap v).Allows (-d) (-t) := by
  exact Sheet.shift_allowB M (Ribbon.scalar_allows_poles
    (D.valid h.src) (E.valid h.trg) h.star h.sheet ne hd ht g)

/-- Old-root guards new-root: depth propagation. -/
lemma allows_depth (h : Pass D E a b) (M : FAb) (ne : a.root ≠ b.root)
    (hd : 0 ≤ d) (ht : 0 ≤ t)
    (g : Guards (ofSeam (b.spoke a.root).profile.transpose)
      (ofX (t • Pole.atBase v)) (d • Pole.atBase v)) :
    ((D.shift E a b M).localMap v).Allows d t := by
  exact Sheet.shift_allowB M (Ribbon.scalar_allows_depths
    (D.valid h.src) (E.valid h.trg) h.star h.sheet ne hd ht g)

end Pass

namespace Burst
variable {i : ℝ} {c : Spokes}

/-- Detection on the two subwindows, with depth loss given by the guard. -/
lemma depth (h : Burst i a b c) (D : Sheet C)
    (ha : Valid C a) (hb : Valid C b) (hc : Valid C c)
    (M : FAb) {g : Place ℚ →₀ ℝ}
    (hg : Guards (ofSeam (b.spoke i).profile) (ofSeam (c.spoke i).profile)
      (Pole.uniform g))
    (v : Place ℚ) (d : ℝ) :
    (((D.wide b M).band v).depth d).pull ((D.shift D a b M).localMap v).mapL ⊓
    (((D.wide c M).band v).depth d).pull ((D.shift D a c M).localMap v).mapL ≤
    ((D.wide a M).band v).depth (d - g v) := by
  exact h.detect D ha hb hc M hg v d

end Burst

section Laurent

variable {v : Place ℚ} {a b c : Wheel C (.laur v)}

lemma Burst.depth_move {i} (h : Burst i a.val b.val c.val) (D : Sheet C)
    (M : FAb) {g : Place ℚ →₀ ℝ}
    (hg : Guards (ofSeam (b.val.spoke i).profile) (ofSeam (c.val.spoke i).profile)
      (Pole.uniform g)) (d : ℝ) :
    (D.depth b M d).pull ((move (le_refl D) le_rfl h.le_left).app M) ⊓
    (D.depth c M d).pull ((move (le_refl D) le_rfl h.le_right).app M) ≤
    D.depth a M (d - g v) := by
  rw [move_app, move_app]
  exact h.depth D a.valid b.valid c.valid M hg v d

end Laurent

/-! Sheet increases. -/

variable {g : Place ℚ →₀ ℝ}

lemma Inflate.isIso (h : Inflate D E a) (ha : Valid C a) (M) :
    IsIso (D.shift E a a M) := by
  exact h.iso ha M

lemma RootLift.fits (h : RootLift D E a g) (ha : Valid C a) (M) :
    (D.shift E a a M).Fits (Wide.Fee.shift (-g)) := by
  exact (h.renormalize ha M).1

lemma RootLift.inv_fits (h : RootLift D E a g) (ha : Valid C a) (M) :
    letI := h.inflate.isIso ha M
    (inv (D.shift E a a M)).Fits (Wide.Fee.shift g) := by
  let := h.inflate.isIso ha M; exact h.rise_inv_fits ha M

lemma allows_of_pin (δ : D ≤ E) (ha : Valid C a) (M)
    {v : Place ℚ} {t : ℝ} (ht : D a.root + t • Pole.atBase v ≤ E a.root) (k) :
    ((D.shift E a a M).localMap v).Allows k (k + t) := by
  have ha' : Pass D E a a := ⟨δ,le_rfl,ha,ha⟩
  rcases le_total t 0 with le|le
  · exact (ha'.strict rfl M v).le (by linarith)
  obtain ⟨F,h⟩ := exists_rootLift D ha (g := Finsupp.single v t) (by simpa)
  have δ' : F ≤ E := by
    intro i
    obtain rfl|n := eq_or_ne i a.root
    · rw [h.root, Pole.uniform_single]; exact ht
    rw [← h.off _ n]; exact δ i
  have hp : Pass D F a a := ⟨h.le,le_rfl,ha,ha⟩
  have hq : Pass F E a a := ⟨δ',le_rfl,ha,ha⟩
  rw [← hp.shift_shift hq, Wide.Hom.localMap_comp]
  exact Wide.Band.Hom.Allows.comp
    ((h.fits ha M v).allows (by simp [Wide.Toll.edge,add_comm]))
    ((hq.strict rfl M v).refl _)

lemma mono_move (δ : D ≤ E) {n} (a : Wheel C n)
    (pin : ∀ i ∈ a.val.face, (E i - D i).IsPin) (M) :
    Mono ((move δ (le_refl n) (le_refl a.val)).app M) := by
  exact mono_shift_wheel δ a pin M

lemma Inflate.isIso_move {v} {a : Wheel C (.laur v)}
    (h : Inflate D E a.val) (M) :
    IsIso ((move h.le le_rfl (le_refl a.val)).app M) := by
  rw [move_app]
  have := h.isIso a.valid M
  change IsIso ((D.shift E a.val a.val M).localMap v).mapL
  refine ⟨((inv (D.shift E a.val a.val M)).localMap v).mapL, ?_, ?_⟩ <;>
    rw [← Wide.Band.Hom.mapL_comp, ← Wide.Hom.localMap_comp] <;>
    simp

lemma RootLift.depth_move {v} {a : Wheel C (.laur v)}
    (h : RootLift D E a.val g) (M k) :
    (E.depth a M (k + g v)).pull ((move h.le le_rfl (le_refl a.val)).app M)
      = D.depth a M k := by
  rw [move_app]
  have := h.inflate.isIso a.valid M
  set m := D.shift E a.val a.val M
  let f := (m.localMap v).mapL
  let f' := ((inv m).localMap v).mapL
  have q : f ≫ f' = 𝟙 _ := by
    rw [← Wide.Band.Hom.mapL_comp, ← Wide.Hom.localMap_comp]
    simp
  apply le_antisymm
  · have le : E.depth a M (k + g v) ≤ (D.depth a M k).pull f' :=
      (((inv m).localMap v).allows_iff_depth _ _).mp
        ((h.inv_fits a.valid M v).allows (by simp [Wide.Toll.edge,add_comm]))
    simpa only [← Subobject.pull_comp,q,Subobject.pull_id] using! (Subobject.pull_mono f le)
  exact ((m.localMap v).allows_iff_depth _ _).mp
    ((h.fits a.valid M v).allows (by simp [Wide.Toll.edge,add_comm]))

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
