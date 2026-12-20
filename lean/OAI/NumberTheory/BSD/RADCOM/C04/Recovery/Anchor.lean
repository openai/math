module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.PetalMaps
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt

/-!
# Local anchors

On reductions at p. To study a fixed scalar width w we use a
high-width tape as source. Evaluate into high-width slots, then
return to w by a second-prime radix (invertible here). This gives
the "anchor" arrow. It respects all the relations on slots and pulls
threads back to their tape representatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Coh Arr Filter

variable {W : Coh} [W.Here]

abbrev anchorRad (F : W.C.RF) (Ps : GoodSet) (p : Nat.Primes)
    (z w : ℝ) (B : Box) (u : ℝ) : W.C.Arr :=
  (W.place p).redArr z ((F.slot B).rad (Ps.exists_mem_ne p).choose w u)

/-- Arrow from tape at u to slot at w, on reductions. -/
abbrev anchor (F : W.C.RF) (Ps : GoodSet) (p : Nat.Primes)
    (z w : ℝ) (B : Box) (u : ℝ) : W.C.Arr :=
  (F.anchorRad Ps p z w B u).inv ⊚ (W.place p).redArr z (F.eval B u)

variable {F : W.C.RF} {Ps : GoodSet} {p : Nat.Primes} {z w u : ℝ} {B : Box}

namespace IsRF
variable (h : F.IsRF Ps) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h

lemma anchor_on (p : Nat.Primes) (z w : ℝ) (B : Box) (u : ℝ) :
    F.anchor Ps p z w B u :ₒ (W.place p).red z (F.T u) ⟶
      (W.place p).red z (F.S B w) := by wt

include hp hz

lemma anchorIso (le : w ≤ u) (B : Box) : (F.anchorRad Ps p z w B u).Iso :=
  h.other B hp (Ps.exists_mem_ne p).choose_spec.1
    (Ps.exists_mem_ne p).choose_spec.2.symm le z hz

lemma rad_anchor (le : w ≤ u) (B : Box) :
    F.anchorRad Ps p z w B u ⊚ F.anchor Ps p z w B u =
      (W.place p).redArr z (F.eval B u) := by
  rwₒ [anchor, ← comp_assoc, (h.anchorIso hp hz le B).comp_inv, id_comp]

lemma anchor_epi (w : ℝ) (B : Box) : ∀ᶠ u in atTop, (F.anchor Ps p z w B u).Epi := by
  filter_upwards [eventually_ge_atTop w, h.eventually_epi_red_eval hp B hz] with u le e
  exact (h.anchorIso hp hz le B).inv.epi.comp e (by wt)

lemma anchor_hom {A : Box} (le : w ≤ u) {m} (hm : F.IsCross p z B A m) :
    m w ⊚ F.anchor Ps p z w B u = F.anchor Ps p z w A u := by
  apply (h.anchorIso hp hz le A).mono.cancel (by wt) (by wt)
  rwₒ [h.rad_anchor hp hz le, ← comp_assoc, anchorRad, ← hm.rad, comp_assoc,
    h.rad_anchor hp hz le, hm.eval]

lemma anchor_res {A : Box} (le : w ≤ u) (hab : A ≤ B) :
    (W.place p).redArr z (F.res B A w) ⊚ F.anchor Ps p z w B u =
      F.anchor Ps p z w A u :=
  h.anchor_hom hp hz le (h.isCross_res p z hab)

lemma anchor_cross {A : Box} (le : w ≤ u) (c : Box.Cross p z B A) :
    F.cross p z B A w ⊚ F.anchor Ps p z w B u = F.anchor Ps p z w A u :=
  h.anchor_hom hp hz le (h.isCross hp hz c)

lemma anchor_nat {G : W.C.RF} (h' : G.IsRF Ps)
    {m} (hm : F.IsHom G m) (le : w ≤ u) (B : Box) :
    (W.place p).redArr z (m (.slot B w)) ⊚ F.anchor Ps p z w B u =
      G.anchor Ps p z w B u ⊚ (W.place p).redArr z (m (.tape u)) := by
  apply (h'.anchorIso hp hz le B).mono.cancel (by wt) (by wt)
  rwₒ [← comp_assoc _ (G.anchor ..), h'.rad_anchor hp hz le,
    ← comp_assoc, anchorRad, ← Place.redArr_comp, ← (hm.slot B).rad,
    Place.redArr_comp, comp_assoc, h.rad_anchor hp hz le, ← Place.redArr_comp,
    hm.eval, Place.redArr_comp]

end IsRF

lemma Thread.anchor_pull {x X} (hx : F.Thread Ps B x X)
    (h : F.IsRF Ps) (hp : p ∈ Ps) (hz : 0 ≤ z) (w : ℝ) :
    ∀ᶠ u in atTop,
      (F.anchor Ps p z w B u).comap ((W.place p).spec z (F.S B w) (x w)) =
        (W.place p).spec z (F.T u) (X u) := by
  filter_upwards [eventually_ge_atTop w, h.eventually_epi_red_eval hp B hz,
    hx.pull] with u le e pull
  rwₒ [anchor, comap_comp, (h.anchorIso hp hz le B).comap_inv, anchorRad,
    ← ((hx.reg w).dom _).spec_map_of_mono hz (h.bundle_S B u)
      ((h.valid.slot B).rad ..) (h.anchorIso hp hz le B).mono,
    hx.map_eq (Ps.exists_mem_ne p).choose_spec.1 le,
    ← ((hx.reg u).dom _).spec_comap_of_epi hz (h.bundle_T u) (h.valid.eval ..) e, pull]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {p : Nat.Primes} {z d : ℝ}
variable [W.Zonal]

section
variable (D)

abbrev window (p : Nat.Primes) (z : ℝ) (B : Box) (w : ℝ) : W.C.Ob :=
  (W.place p).red z (D.fam.S B w)

abbrev spec (p : Nat.Primes) (z : ℝ) (B : Box) (w : ℝ) : W.G.Cut → W.C.Cut :=
  (W.place p).spec z (D.fam.S B w)

abbrev stain (Ps : GoodSet) (v : QRow ℕ) (p : Nat.Primes) (z : ℝ)
    (P : E.Point KB) (β t : ℝ) (B : Box) (w : ℝ) : W.C.Cut :=
  D.spec p z B w (D.rib Ps v P β t B w)

abbrev tint (Ps : GoodSet) (v : QRow ℕ) (p : Nat.Primes) (z : ℝ)
    (P : E.Point KB) (d : ℝ) (B : Box) (w : ℝ) : W.C.Cut :=
  D.spec p z B w (D.petal Ps v P d B w)

end

attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h hz

lemma stain_le (hP : P ∈ E.labels) (hβ : 0 < β) (t : ℝ) (B : Box) (w : ℝ) :
    D.stain Ps v p z P β t B w ≤ (D.window p z B w).full :=
  (((h.rib_thread hP hβ t B).reg w).dom _).spec_le hz

lemma tint_le (hP : P ∈ E.labels) (d : ℝ) (B : Box) (w : ℝ) :
    D.tint Ps v p z P d B w ≤ (D.window p z B w).full :=
  ((h.petal_reg hP d B w).dom _).spec_le hz

lemma tint_anti (hP : P ∈ E.labels) {d'} (le : d ≤ d') (B : Box) (w : ℝ) :
    D.tint Ps v p z P d' B w ≤ D.tint Ps v p z P d B w :=
  ((h.petal_reg hP d' B w).dom _).mono hz ((h.petal_reg hP d B w).dom _)
    (h.petal_anti hP le B w)

lemma tint_le_stain (hP : P ∈ E.labels) (hβ : 0 < β) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    D.tint Ps v p z P d B w ≤ D.stain Ps v p z P β (β*d) B w :=
  ((h.petal_reg hP d B w).dom _).mono hz
    (((h.rib_thread hP hβ _ B).reg w).dom _) (petal_le_inner hβ hd w)

lemma stain_le_tint (hP : P ∈ E.labels) (hβ : 0 < β) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    D.stain Ps v p z P β (B.h + β*d) B w ≤ D.tint Ps v p z P d B w :=
  (((h.rib_thread hP hβ _ B).reg w).dom _).mono hz
    ((h.petal_reg hP d B w).dom _) (h.outer_le_petal hP hβ hd B w)

lemma red_le (hP : P ∈ E.labels) (hβ : 0 < β) (T : Box) :
    ∀ᶠ u in atTop, D.red p z v P β T u ≤ ((W.place p).red z (D.fam.T u)).full := by
  filter_upwards [(h.profile hP).reg T hβ] with u ru using (ru.dom _).spec_le hz

include hp

lemma anchor_stain (hP : P ∈ E.labels) (hβ : 0 < β) (t : ℝ) (B : Box) (w : ℝ) :
    ∀ᶠ u in atTop, (D.fam.anchor Ps p z w B u).map (D.red p z v P β (B.band.box t) u)
      ≤ D.stain Ps v p z P β t B w := by
  filter_upwards [(h.rib_thread hP hβ t B).anchor_pull h.rf hp hz w,
    (h.profile hP).reg (B.band.box t) hβ, h.red_le (p:=p) hz hP hβ (B.band.box t)]
    with u pull reg hi
  rwₒ [Arr.map_le_iff_le_comap, stain, spec, pull]
  exact (reg.dom _).mono hz (((h.rf.reg_evalKer B u).sup reg).dom _) le_sup_right

lemma anchor_pull (hP : P ∈ E.labels) (hβ : 0 < β) (ht : t ≤ B.h) (w : ℝ) :
    ∀ᶠ u in atTop,
      (D.fam.anchor Ps p z w B u).comap (D.stain Ps v p z P β t B w)
        = D.red p z v P β (B.band.box t) u := by
  filter_upwards [(h.rib_thread hP hβ t B).anchor_pull h.rf hp hz w,
    (h.profile hP).ker (B.band.box t) hβ] with u pull ker
  rw [stain, spec, pull, tooth, sup_of_le_right
    ((h.rf.evalKer_anti (Box.band_box_le ht) u).trans ker)]
  rfl

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
