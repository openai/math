module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.PetalFan
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic

/-!
# Stripe calculus

Prefix kernels and packets. On reductions, restrictions map a packet
onto the corresponding packet by fan theory. Prefix and packet
intersect exactly under specialization; this gives the reduced
prefix barrier comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Dom

open Sheet OAI.NumberTheory.HeckeWeil.AR

lemma spec_inf_eq_of_sup {W : Coh} [W.Strict] {v : W.Place}
    {A : W.C.Ob} {x y : W.G.Cut} (dx : v.Dom A x) {z} (hz : 0 ≤ z) (dy : v.Dom A y)
    (e : v.spec z A (x ⊔ y) = v.spec z A x ⊔ v.spec z A y) :
    v.spec z A (x ⊓ y) = v.spec z A x ⊓ v.spec z A y := by
  have st : StrictMonoOn W.charge (Set.Iic (v.red z A).full) := (v.tor_red hz A).strict
  apply (dx.spec_inf_le hz dy).eq_of_not_lt
  intro lt
  have c := st ((dx.inf dy).spec_le hz) (Set.mem_Iic.mpr (inf_le_of_left_le (dx.spec_le hz))) lt
  have m := W.charge.val (v.spec z A x) (v.spec z A y)
  rw [← e, (dx.sup dy).charge_spec hz, dx.charge_spec hz, dy.charge_spec hz,
    ← mul_add, ← len_val, mul_add] at m
  rw [(dx.inf dy).charge_spec hz] at c
  exact (add_right_cancel m).not_gt c

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Dom

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {p : Nat.Primes} {z d : ℝ}

variable [W.Zonal]

abbrev rr (D : Deck W E) (p : Nat.Primes) (z : ℝ) (B A : Box) (w : ℝ) : W.C.Arr :=
  (W.place p).redArr z (D.fam.res B A w)

abbrev stripe (D : Deck W E) (p : Nat.Primes) (z : ℝ) (B : Box) (s w : ℝ) : W.C.Cut :=
  D.spec p z B w (D.pref B s w)

attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h

variable {s w : ℝ}

lemma pref_reg (B : Box) (s w : ℝ) : W.Reg (D.fam.S B w) (D.pref B s w) := by
  rw [pref, ← Arr.comap_bot]
  exact (h.rf.bundle_S ..).reg_bot.comap (h.rf.bundle_S ..) (h.rf.valid.res ..)


lemma pref_anti (hst : s ≤ t) (ht : t ≤ B.h) (w : ℝ) :
    D.pref B t w ≤ D.pref B s w := by
  rwₒ [pref, pref, ← h.rf.res_comp (Box.band_box_le ht)
    (Box.box_le_box le_rfl hst), W.η.arr_compT, ker_comp]
  apply ker_le_comap

lemma pref_end (B : Box) (w : ℝ) : D.pref B B.h w = ⊥ := by
  rw [pref, B.box_h, h.rf.res_self, W.η.arr_idT, Ob.ker_id]

lemma pref_codim (hs : s ≤ B.h) (w : ℝ) :
    (D.slot B w).codim (D.pref B s w) = D.rank (B.band.box s) := by
  rw [pref, ← Arr.comap_bot, slot, (W.η.arr_on (h.rf.valid.res ..)).codim_comap
    (h.rf.epi_eta_res (Box.band_box_le hs) w) bot_le, Ob.codim_bot]
  exact h.len_slot ..

lemma pref_zero (B : Box) (w : ℝ) : D.pref B 0 w = (D.slot B w).full := by
  apply (Ob.codim_eq_zero_iff (h.pref_reg B 0 w).le).mp
  rw [← slot, h.pref_codim B.h_nonneg, rank, Box.mass]
  simp

lemma pref_retract (hs : s ≤ B.h) (hP : P ∈ E.labels) (d w : ℝ) :
    D.pref B s w ⊔ D.petal Ps v P d B w =
      (W.η.arr (D.fam.res B (B.band.box s) w)).comap
        (D.petal Ps v P d (B.band.box s) w) := by
  have hi := (h.petal_reg hP d B w).le
  rwₒ [← h.petal_res_eq hP d (Box.band_box_le hs) rfl, Arr.comap_map, inf_of_le_left]
  rfl

lemma pref_pair_codim (hs : s ≤ B.h) (hP : P ∈ E.labels) (d w : ℝ) :
    (D.slot B w).codim (D.pref B s w ⊔ D.petal Ps v P d B w) =
      (D.slot B w).codim (D.pref B s w) * clip01 (d/a) := by
  rw [h.pref_codim hs, h.pref_retract hs hP, slot,
    (W.η.arr_on (h.rf.valid.res ..)).codim_comap
      (h.rf.epi_eta_res (Box.band_box_le hs) w) petal_le]
  exact h.petal_codim hP d _ w

include hz

lemma stripe_le (p : Nat.Primes) (B : Box) (s w : ℝ) :
    D.stripe p z B s w ≤ (D.window p z B w).full :=
  ((h.pref_reg B s w).dom _).spec_le hz

lemma stripe_zero (p : Nat.Primes) (B : Box) (w : ℝ) :
    D.stripe p z B 0 w = (D.window p z B w).full := by
  rw [stripe, h.pref_zero]
  exact (W.place p).spec_full hz (h.rf.bundle_S ..)

lemma tint_res_le (p : Nat.Primes) (hP : P ∈ E.labels) (d : ℝ) (B A : Box) (w : ℝ) :
    (D.rr p z B A w).map (D.tint Ps v p z P d B w) ≤ D.tint Ps v p z P d A w :=
  ((h.petal_reg hP d B w).dom _).map_spec hz ((h.petal_reg hP d A w).dom _)
    (h.rf.valid.res ..) (h.petal_res hP d B A w)

include hp

lemma stripe_ker (hs : s ≤ B.h) (w : ℝ) :
    D.stripe p z B s w = (D.rr p z B (B.band.box s) w).ker := by
  rw [stripe, spec, pref, ← Arr.comap_bot,
    ((h.rf.bundle_S ..).dom_bot _).spec_comap_of_epi hz (h.rf.bundle_S ..)
      (h.rf.valid.res ..) (h.rf.localEpi_res hp (Box.band_box_le hs) w z hz),
    (W.place p).spec_bot hz (h.rf.bundle_S ..), Arr.comap_bot]

variable (good : E.Good p)
include good

lemma tint_res_eq (hP : P ∈ E.labels) (d : ℝ) {A} (hab : A ≤ B) (w : ℝ) :
    (D.rr p z B A w).map (D.tint Ps v p z P d B w) = D.tint Ps v p z P d A w := by
  have f := FanMap.mk ((W.place p).redArr_on z (h.rf.valid.res B A w))
    (h.tint_translates hp hz good hP B w) (h.tint_translates hp hz good hP A w)
    (fun g t => h.tint_res_le hz p (E.labels.add_mem hP (E.dyadic_labels g.property)) t B A w)
  simpa using f.map_of_epi (h.rf.localEpi_res hp hab w z hz) 0 d

lemma stripe_retract (hs : s ≤ B.h) (hP : P ∈ E.labels) (d w : ℝ) :
    D.stripe p z B s w ⊔ D.tint Ps v p z P d B w =
      (D.rr p z B (B.band.box s) w).comap (D.tint Ps v p z P d (B.band.box s) w) := by
  have hi := h.tint_le (p := p) hz hP d B w
  rwₒ [h.stripe_ker hp hz hs, ← h.tint_res_eq hp hz good hP d (Box.band_box_le hs),
    Arr.comap_map, inf_of_le_left]

lemma exact_pref (hs : s ≤ B.h) (hP : P ∈ E.labels) (d w : ℝ) :
    D.spec p z B w (D.pref B s w ⊔ D.petal Ps v P d B w) =
      D.stripe p z B s w ⊔ D.tint Ps v p z P d B w := by
  rw [h.pref_retract hs hP, h.stripe_retract hp hz good hs hP]
  exact ((h.petal_reg hP d _ w).dom _).spec_comap_of_epi hz (h.rf.bundle_S ..)
    (h.rf.valid.res ..) (h.rf.localEpi_res hp (Box.band_box_le hs) w z hz)

lemma stripe_barrier (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t) (ht' : t ≤ B.h)
    (hs : 0 ≤ s) (hs' : s ≤ B.h) (hd : 0 ≤ d) (cmp : (t-s)/β ≤ d) (w : ℝ) :
    D.stripe p z B s w ⊓ D.tint Ps v p z P d B w ≤ D.stain Ps v p z P β t B w := by
  have ax := (h.pref_reg B s w).dom (W.place p)
  have ay := (h.petal_reg hP d B w).dom (W.place p)
  exact (ax.spec_inf_eq_of_sup hz ay (h.exact_pref hp hz good hs' hP d w)).ge.trans
    ((ax.inf ay).mono hz (((h.rib_thread hP hβ t B).reg w).dom _)
      (h.petal_escape hP hβ ht ht' hs hs' hd cmp w))

lemma rr_stripe_inf {A} (hab : A ≤ B) (band : A.band = B.band)
    (hs : s ≤ A.h) (hP : P ∈ E.labels) (d w : ℝ) :
    (D.rr p z B A w).map (D.stripe p z B s w ⊓ D.tint Ps v p z P d B w) =
      D.stripe p z A s w ⊓ D.tint Ps v p z P d A w := by
  have e : D.stripe p z B s w = (D.rr p z B A w).comap (D.stripe p z A s w) := by
    rwₒ [h.stripe_ker hp hz (hs.trans hab.2), h.stripe_ker hp hz hs, ← band,
      ← ker_comp, rr, rr, rr, ← (W.place p).redArr_comp,
      h.rf.res_comp hab (Box.band_box_le hs)]
  rw [e, inf_comm, map_inf_comap, h.tint_res_eq hp hz good hP d hab, inf_comm]

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
