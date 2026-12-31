module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Buttons
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.ErasePixel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Discharge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Push

/-!
# Financing simultaneous raises

An advance on K converts an increase by a to an increase by b.
On a familiar star we can use a root marker of controlled size to
finance simultaneous raises across all the leaves. Choose rational
place freely: using a second place lets us waive raises on marked slots.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Stellar

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

structure Advance (F : Fabric R D) (K : Set D) (a b : D) : Prop where
  monic : F.Monic K a
  guard : F.Guard (insert a K) b

variable {F : Fabric R D} {K : Set D} {a b c d : D}

private lemma monic_add (ha : F.Monic K a) (hb : F.Monic K b) :
    F.Monic K (a+b) := by
  refine ⟨add_nonneg ha.nonneg hb.nonneg, fun d x y h => ?_⟩
  have e : d - (a+b) + b = d-a := by abel
  have le : d - (a+b) ≤ d-a := e ▸ le_add_of_nonneg_right hb.nonneg
  apply hb.inj_of le e.ge
  apply ha.inj
  rw [F.up_up, F.up_up]
  exact h

lemma Advance.add (h : Advance F K a b) (g : Advance F K c d) :
    Advance F K (a+c) (b+d) := by
  have m := monic_add h.monic g.monic
  refine ⟨m, add_nonneg h.guard.nonneg g.guard.nonneg, fun t => ?_⟩
  rw [F.den_insert m.nonneg]
  have f := h.guard.le t
  rw [F.den_insert h.monic.nonneg] at f
  apply f.trans (sup_le ?_ ?_)
  · have f := g.guard.le (t+b-a)
    rw [F.den_insert g.monic.nonneg] at f
    apply f.trans (sup_le ?_ ?_)
    · rw [show t+b-a+d-c = t+(b+d)-(a+c) by abel]
      exact le_sup_left
    · apply le_sup_of_le_right
      apply F.den_mono
      rw [show t+b-a+d = t+(b+d)-a by abel]
      exact sub_le_self _ h.monic.nonneg
  · apply le_sup_of_le_right
    apply F.den_mono
    rw [← add_assoc]
    exact le_add_of_nonneg_right g.guard.nonneg

lemma Advance.refl (h : F.Monic K a) : Advance F K a a :=
  ⟨h, F.guard_mem (Set.mem_insert ..) h.nonneg⟩

lemma Advance.waive (h : Advance F K a b) (crt : F.CRT c b) :
    F.Waive (insert c K) a := by
  have w : F.Waive (insert c K) b := crt.symm.waive.cut (by simp)
  have m := w.monic.by_relay h.monic.nonneg
    ((h.monic.relay_ok h.guard).cut (Set.subset_insert c K))
  apply m.waive
  exact Rudder.via (Rudder.cut h.guard (Set.insert_subset_insert (Set.subset_insert _ _)))
    (by simp) crt.guard

end

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {p : Panel K} {x y : ℕ} {s : Finset ℕ} {J : Set (HD I K)}
variable {W a b : HB I} {v w : Place ℚ}

/-- Simultaneous advance, including with further seams growing a tree. -/
structure Charge (p : Panel K) (x : ℕ) (J : Set (HD I K)) (W : HB I)
    (v : Place ℚ) (δ : HD I K) (b : HB I) : Prop where
  bill : Length W b
  laid : Laid I.all δ
  nonneg : 0 ≤ δ
  advance {R : Type} [Ring R] {F : Fabric R (HD I K)} {T J'} :
    p.Use F → LoomTree (hRoad I K) T J' → J ⊆ J' → Advance F J' δ (button x v b)

variable {δ ε : HD I K}

lemma Charge.root (ha : Length W a) : Charge p x J W v (button x v a) a where
  bill := ha
  laid := ha.button_laid
  nonneg := ha.button_nonneg
  advance use ht _ := .refl (ht.monic_mark use.loom _ (HP.tag_nonneg _ ha.nonneg))

lemma Charge.add (h : Charge p x J W v δ a) (g : Charge p x J W v ε b) :
    Charge p x J W v (δ+ε) (a+b) where
  bill := h.bill.add g.bill
  laid := h.laid.add g.laid
  nonneg := add_nonneg h.nonneg g.nonneg
  advance use ht hj := by
    rw [button_add]
    exact (h.advance use ht hj).add (g.advance use ht hj)

lemma Charge.waive (h : Charge p x J W v δ a) (hb : Length W b) (hne : w ≠ v)
    {R : Type} [Ring R] {F : Fabric R (HD I K)} {T : Finset ℕ}
    (use : p.Use F) (ht : LoomTree (hRoad I K) T J) :
    F.Waive (insert (button x w b) J) δ := by
  apply (h.advance use ht (Set.Subset.refl _)).waive
  rw [button_stamp (v := v)]
  exact use.loom.covered _ (HP.tag_inf_stamp _ _ (by simpa) hb.nonneg h.bill.nonneg)

variable (era : Pixel.EraAPI K) (hf : Fanout p x y s J) (hw : Gauge W)
include era hf hw

lemma charge (v : Place ℚ) {z : ℕ} (hz : z ∈ insert x s) (ha : Length W a) :
    ∃ b, Charge p x J W v (button z v a) b := by
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact ⟨_, .root ha⟩
  have hx : x ≠ z := by rintro rfl; exact hf.not_x hz
  obtain ⟨E, _, ⟨c,_,h,he,hc,hy⟩, hj⟩ := hf.find hz
  obtain ⟨k, _, hk, spray⟩ := Rudder.sharp_pixel era hx he.dab {v}
  have ct : h + c.back*a ≪ₙ W := by
    apply Nano.add_left ((he.dab.share_left hc hy).mono_right hw.one)
    simpa using hc.mul ha.small ha.nonneg
  have cp := add_nonneg he.dab.thick (mul_nonneg c.back_nonneg ha.nonneg)
  obtain ⟨b, hb, le⟩ := hw.bound (by simpa using hk.mul ct cp : k * (h + c.back*a) ≪ₙ W)
  have elig : HEligible (seam x z E) (button z v a) (button x v b) := by
    rw [button_stamp, button_stamp]
    exact spray ha.nonneg le
  refine ⟨b, hb, ha.button_laid, ha.button_nonneg, ?_⟩
  intro _ _ F _ _ use ht sub
  have pos := HP.tag_nonneg (K := K) (fun _ _ => v) ha.nonneg
  refine ⟨ht.monic_mark use.loom z pos,
    Rudder.cut (use.guard (.seam_mark hx he.dab.nonneg pos he.dab.short) elig) ?_⟩
  exact Set.insert_subset (Set.mem_insert_of_mem _ (sub hj)) (by simp [button])

lemma raise (hxy : x ≠ y) (v : Place ℚ) {d : HD I K} (ha : Angle p x y W s d)
    {t : HB I} (ht : t ≪ₙ W) :
    ∃ δ b, Charge p x J W v δ b ∧ Angle p x y W s (d+δ) ∧ High p x s t (d+δ) := by
  suffices ∀ S ⊆ insert x s, ∃ δ b, Charge p x J W v δ b ∧ Angle p x y W s (d+δ) ∧
      ∀ i ∈ S, t ≤ (p.bed I).w (d+δ) i from this _ (Finset.Subset.refl _)
  intro S hs
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_, _, .root hw.zero, by simpa only [button_zero,add_zero], by simp⟩
  | @insert z S hz ih =>
    obtain ⟨hzi, hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨δ,b,g,h,k⟩ := ih hs'
    have hy : y ≠ z := by
      rintro rfl
      simp [hxy.symm, hf.not_y] at hzi
    obtain ⟨a,hb,le⟩ := hw.bound (ht.sub_left (h.bound z))
    obtain ⟨_,c⟩ := charge era hf hw v hzi hb
    refine ⟨_,_,g.add c,?_,?_⟩
    · rw [← add_assoc]
      exact adjust h hzi hy hb.laid hb.abs
    · intro i hm
      rw [← add_assoc]
      rcases Finset.mem_insert.mp hm with rfl|hi
      · rwa [width_button, ← sub_le_iff_le_add']
      · rw [width_else (by rintro rfl; exact hz hi)]
        exact k i hi

end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
