module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition

/-!
# Local torsion objects

Closure properties of the objects killed by a transition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {X Y Z : R.C} {a b d : ℝ}

theorem killed_iff_trans (hd : 0 ≤ d) (h : a + d = b) :
    v.Killed d X ↔ v.trans a b X = 0 := by
  have k := v.shift_trans (zero_add a) ((add_comm d a).trans h) hd X
  constructor
  · intro hx
    apply (v.shiftMul (zero_add a) X).hom_epic.cancel.mp
    rw [← k, hx.2]
    simp
  · intro hb
    refine ⟨hd, (v.shift_faithful a).map_eq_zero.mp ?_⟩
    apply (v.shiftMul ((add_comm d a).trans h) X).hom_monic.cancel.mp
    rw [k, hb]
    simp

theorem killed_diff_iff (h : a ≤ b) :
    v.Killed (b - a) X ↔ v.trans a b X = 0 :=
  v.killed_iff_trans (sub_nonneg.mpr h) (add_sub_cancel _ _)

theorem killed_of_isZero (hd : 0 ≤ d) (hx : IsZeroA X) : v.Killed d X :=
  ⟨hd, ((v.shift _).map_isZero hx).eq_from _⟩

@[simp] theorem killed_zero_iff : v.Killed 0 X ↔ IsZeroA X :=
  ⟨fun hx => (v.shift_faithful 0).of_map_isZero ((v.trans_self ..).symm.trans hx.2),
   fun hx => v.killed_of_isZero le_rfl hx⟩

variable {v}

namespace Killed

theorem isLocal (hx : v.Killed d X) : v.IsLocal X := ⟨_, hx⟩

theorem mono (hx : v.Killed a X) (h : a ≤ b) : v.Killed b X :=
  ⟨hx.1.trans h, by rw [← v.trans_seq_trans hx.1 h, hx.2, Mor.zero_seq]⟩

theorem of_monic (hy : v.Killed d Y) {f : Mor X Y} (hf : f.Monic) : v.Killed d X := by
  refine ⟨hy.1, ((v.shift_exact d).map_monic hf).cancel.mp ?_⟩
  rw [← v.trans_nat, hy.2, Mor.seq_zero, Mor.zero_seq]

theorem of_epic (hx : v.Killed d X) {f : Mor X Y} (hf : f.Epic) : v.Killed d Y := by
  refine ⟨hx.1, ((v.shift_exact 0).map_epic hf).cancel.mp ?_⟩
  rw [v.trans_nat, hx.2, Mor.zero_seq, Mor.seq_zero]

theorem of_iso (hy : v.Killed d Y) (f : IsoA X Y) : v.Killed d X :=
  hy.of_monic f.hom_monic

theorem tensor_left (hx : v.Killed d X) (Y : R.C) : v.Killed d (Y ⊗ₒ X) := by
  refine ⟨hx.1, ?_⟩
  let e (t : ℝ) : IsoA (v.shift t (Y ⊗ₒ X)) (tLeft Y (v.shift t X)) :=
    tAssoc Y X _
  have h : v.trans 0 d (Y ⊗ₒ X) ≫ₐ (e d).hom =
      (e 0).hom ≫ₐ (tLeft Y).map (v.trans 0 d X) := v.trans_tensor 0 d Y X
  apply (e d).hom_monic.cancel.mp
  rw [h, hx.2, AF.map_zero, Mor.seq_zero, Mor.zero_seq]

theorem tensor_right (hx : v.Killed d X) (Y : R.C) : v.Killed d (X ⊗ₒ Y) :=
  (hx.tensor_left Y).of_iso (tBraid X Y)

theorem shift (hx : v.Killed d X) (t : ℝ) : v.Killed d (v.shift t X) :=
  hx.tensor_right _

theorem bip (hx : v.Killed d X) (hy : v.Killed d Y) : v.Killed d (bip X Y) := by
  refine ⟨hx.1, ?_⟩
  rw [← Mor.seq_aid (v.trans ..), ← (v.shift d).map_bip_total, Mor.seq_add,
    ← Mor.seq_assoc, ← v.trans_nat, hx.2, Mor.seq_zero, Mor.zero_seq, zero_add,
    ← Mor.seq_assoc, ← v.trans_nat, hy.2, Mor.seq_zero, Mor.zero_seq]

theorem ext_width (hx : v.Killed b X) (hz : v.Killed a Z)
    {i : Mor X Y} {p : Mor Y Z} (h : ExactA i p) :
    v.Killed (a + b) Y := by
  refine ⟨add_nonneg hz.1 hx.1, ?_⟩
  rw [← v.trans_seq_trans hz.1 (le_add_of_nonneg_right hx.1)]
  apply Mor.ext
  intro y
  have hp : (v.shift a).map p (v.trans 0 a Y y) = 0 := by
    rw [← Mor.seq_apply, ← v.trans_nat, hz.2, Mor.seq_zero, Mor.zero_apply]
  obtain ⟨x, hx'⟩ := ((v.shift_exact a).map_exact h _).mp hp
  have hi : v.trans a (a + b) X = 0 := (v.killed_iff_trans hx.1 rfl).mp hx
  rw [Mor.seq_apply, ← hx', ← Mor.seq_apply, v.trans_nat, hi, Mor.zero_seq]
  simp

end Killed

variable (v)

theorem isLocal_zero : v.IsLocal 0 :=
  (v.killed_zero_iff.mpr (IsZeroA.zero _)).isLocal

theorem isIso_generic_step (h : a ≤ b) : (R.η.map (v.step a b)).IsIso := by
  refine .of_seq_left ?_ (v.lineBundle b).iso.hom_isIso
  have w : R.η.map (v.step a b) ≫ₐ (v.lineBundle b).iso.hom =
      (v.lineBundle a).iso.hom :=
    ((Bundle.map_eq_iff (v.lineBundle a) (v.lineBundle b)).mp (v.map_step h)).trans (Mor.seq_aid _)
  rw [w]
  exact IsoA.hom_isIso _

theorem isIso_generic_trans (h : a ≤ b) (X : R.C) :
    (R.η.map (v.trans a b X)).IsIso := by
  change (R.η.map (X ◁ₐ v.step a b)).IsIso
  refine .of_seq_right ?_ (R.ηT.mul X (v.line a)).hom_isIso
  rw [← R.ηT.mul_nat, AF.map_aid]
  refine Mor.IsIso.seq ?_ (IsoA.hom_isIso _)
  exact (tLeft _).map_isIso (v.isIso_generic_step h)

variable {v}

namespace IsLocal

theorem of_monic (hy : v.IsLocal Y) {f : Mor X Y} (hf : f.Monic) : v.IsLocal X :=
  hy.elim fun _ h => (h.of_monic hf).isLocal

theorem of_epic (hx : v.IsLocal X) {f : Mor X Y} (hf : f.Epic) : v.IsLocal Y :=
  hx.elim fun _ h => (h.of_epic hf).isLocal

theorem of_iso (hy : v.IsLocal Y) (f : IsoA X Y) : v.IsLocal X :=
  hy.of_monic f.hom_monic

theorem tensor_left (hx : v.IsLocal X) (Y : R.C) : v.IsLocal (Y ⊗ₒ X) :=
  hx.elim fun _ h => (h.tensor_left Y).isLocal

theorem tensor_right (hx : v.IsLocal X) (Y : R.C) : v.IsLocal (X ⊗ₒ Y) :=
  hx.elim fun _ h => (h.tensor_right Y).isLocal

theorem shift (hx : v.IsLocal X) (t : ℝ) : v.IsLocal (v.shift t X) :=
  hx.tensor_right _

theorem of_exact (hx : v.IsLocal X) (hz : v.IsLocal Z)
    {i : Mor X Y} {p : Mor Y Z} (h : ExactA i p) :
    v.IsLocal Y :=
  hx.elim fun _ hX => hz.elim fun _ hZ => (hX.ext_width hZ h).isLocal

theorem bip (hx : v.IsLocal X) (hy : v.IsLocal Y) : v.IsLocal (bip X Y) :=
  hx.of_exact hy (bip.short_inl ..).exact

theorem isTorsion (hx : v.IsLocal X) : IsTorsion X := by
  obtain ⟨d, h⟩ := hx
  have hz : IsZeroA (R.η (v.shift 0 X)) := by
    change aid _ = 0
    apply (v.isIso_generic_trans h.1 X).monic.cancel.mp
    rw [Mor.aid_seq, Mor.zero_seq, h.2, AF.map_zero]
  exact ⟨hz.of_iso (R.η.iso (v.shiftUnit X).symm)⟩

end IsLocal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
