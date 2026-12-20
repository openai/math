module
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.Slot.Extra
import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Subbands in crossings

The subbox cuts at a place agree with the specialization of generic slot cuts.
Hence crossings transport specialization of a source subband to the
corresponding shifted target subband (by inclusion). This observation will
let us transport subband cuts under crossings followed by an insertion
followed by crossings back.
-/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual

namespace OAI.NumberTheory.BSD

variable {B C D E : Box} {I J : Band} {t : ℝ} {i : ℤ}

namespace CrossAt

variable {p : Nat.Primes}

theorem shift_subband (hc : CrossAt p i t B C) (h : I ≤ B.band) :
    I.shift (i * logp p) ≤ C.band := by
  rw [hc.band, Band.shift_le_shift]
  exact h

theorem subband (hc : CrossAt p i t B C) (h : I ≤ B.band) (e : J = I.shift (i * logp p)) :
    CrossAt p i t {B with band := I} {C with band := J} := by
  subst J
  exact ⟨rfl, hc.lt, hc.le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_min (Band.lower_anti h) (Band.lower_anti (hc.shift_subband h))) (logp_pos p).le)
      (sub_nonneg.mpr hc.lt.le))⟩

theorem round_band (hc : CrossAt p i t B C) (hd : CrossAt p (-i) t C D) :
    D.band = B.band := by rw [hd.band, hc.band]; simp

end CrossAt

namespace BDiag.Pre
open AC

variable [SlotAPI] {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
  {X : RDiag A pr} (hx : X.Pre V) {p : pr}

include hx

theorem spec_slotCut (p : pr) (h : C ≤ B) (w t : ℝ) :
    (V.place p).spec t _ (ofDual (X.slotCut B w C)) =
      ((X.res h w).red (V.place p) t).ker := by
  rw [X.slotCut_eq h, ofDual_toDual, ← Hom.comap_bot,
    (V.place p).spec_comap_of_surjective t _ (hx.res_fiber_surjective h w)
      (hx.res_red_surjective p h w t),
    Place.spec_bot, Hom.comap_bot]

theorem cross_spec_slotCut (h : D ≤ B) (k : E ≤ C)
    (hc : X.HasCross (V.place p) t B C) (hd : X.HasCross (V.place p) t D E) (w : ℝ) :
    (V.place p).spec t _ (ofDual (X.slotCut B w D)) ≤
      (X.cross (V.place p) t B C w).comap
        ((V.place p).spec t _ (ofDual (X.slotCut C w E))) := by
  rw [hx.spec_slotCut p h, hx.spec_slotCut p k, ← Hom.ker_comp,
    hx.cross_res_sq h k hc hd, Hom.ker_comp]
  exact Hom.ker_le_comap ..

theorem cross_subband (hc : CrossAt p i t B C) (w : ℝ) (h : I ≤ B.band)
    (e : J = I.shift (i * logp p)) :
    (V.place p).spec t _ (ofDual (X.slotCut B w {B with band := I})) ≤
      (X.cross (V.place p) t B C w).comap
        ((V.place p).spec t _ (ofDual (X.slotCut C w {C with band := J}))) :=
  hx.cross_spec_slotCut (B := B) (C := C) (D := {B with band := I}) (E := {C with band := J})
    ⟨h, le_rfl⟩ ⟨e ▸ hc.shift_subband h, le_rfl⟩
    (hx.hasCross p hc.spec) (hx.hasCross p (hc.subband h e).spec) w

end BDiag.Pre
end OAI.NumberTheory.BSD
