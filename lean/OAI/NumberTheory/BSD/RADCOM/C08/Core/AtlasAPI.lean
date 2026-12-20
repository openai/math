module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible

/-!
# Sequences, atlas pins, discrepancy

API derived from the atlas lattice laws. Discrepancy is both
excess meet gap and excess join gap; shortening preserves joins
and cannot increase the discrepancy.
-/

public section
set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {A B : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

namespace Rotor

section
variable {C : Sheet} [C.Length]

@[simp] lemma ulen_const (u : Ultrafilter ℝ) (X : C.Cut) :
    ulen u (fun _ => X) = len X :=
  tendsto_const_nhds.limUnder_eq

@[simp] lemma ugap_const (u : Ultrafilter ℝ) (X Y : C.Cut) :
    ugap u (fun _ => X) (fun _ => Y) = gap X Y :=
  congrArg₂ (· - ·) (ulen_const u X) (ulen_const u (X ⊓ Y))

/-- Ultralimit of distances. -/
@[expose] def udist (u : Ultrafilter ℝ) (x y : ℝ → C.Cut) : ℝ :=
  ugap u x y + ugap u y x

@[simp] lemma udist_const (u : Ultrafilter ℝ) (X Y : C.Cut) :
    udist u (fun _ => X) (fun _ => Y) = dist X Y := by
  rw [udist, ugap_const, ugap_const]
  rfl

end

end Rotor

namespace Coh
open Rotor

lemma Visible.seq (h : W.Visible A X) : W.VisibleSeq A (fun _ => X) :=
  fun _ => h

namespace VisibleSeq
variable (hx : W.VisibleSeq A x)
include hx

lemma bundle : W.Bundle A := (hx 0).bundle

lemma le : x ≤ fun _ => (W.η.ob A).full :=
  fun n => (hx n).le

lemma inf (hy : W.VisibleSeq A y) : W.VisibleSeq A (x ⊓ y) :=
  fun n => (hx n).inf (hy n)

lemma sup (hy : W.VisibleSeq A y) : W.VisibleSeq A (x ⊔ y) :=
  fun n => (hx n).sup (hy n)

lemma cyl [W.Strict] (hy : W.VisibleSeq B y) :
    W.VisibleSeq (A * B) (cylSeq W A B x y) :=
  fun n => ((hx n).mul hy.bundle.visible_full).sup (hx.bundle.visible_full.mul (hy n))

lemma tendsto_ulen (u : Ultrafilter ℝ) :
    Tendsto (fun n => len (x n)) u.toFilter (𝓝 (ulen u x)) := by
  obtain ⟨_, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc 0 (W.r A))
    (u.map fun n => len (x n))
    (show ∀ᶠ n in u.toFilter, len (x n) ∈ Set.Icc 0 (W.r A) from
      .of_forall fun n => ⟨Cut.len_nonneg _, len_mono (hx.le n)⟩)
  have ht : Tendsto (fun n => len (x n)) u.toFilter _ := h
  rwa [ulen, ht.limUnder_eq]

lemma tendsto_ugap (hy : W.VisibleSeq A y) (u : Ultrafilter ℝ) :
    Tendsto (fun n => gap (x n) (y n)) u.toFilter (𝓝 (ugap u x y)) :=
  (hx.tendsto_ulen u).sub ((hx.inf hy).tendsto_ulen u)

lemma tendsto_udist (hy : W.VisibleSeq A y) (u : Ultrafilter ℝ) :
    Tendsto (fun n => dist (x n) (y n)) u.toFilter (𝓝 (udist u x y)) :=
  (hx.tendsto_ugap hy u).add (hy.tendsto_ugap hx u)

lemma ulen_nonneg (u : Ultrafilter ℝ) : 0 ≤ ulen u x :=
  ge_of_tendsto' (hx.tendsto_ulen u) fun _ => Cut.len_nonneg _

lemma ulen_le (u : Ultrafilter ℝ) : ulen u x ≤ W.r A :=
  le_of_tendsto' (hx.tendsto_ulen u) fun n => len_mono (hx.le n)

lemma ugap_eq_sup (hy : W.VisibleSeq A y) (u : Ultrafilter ℝ) :
    ugap u x y = ulen u (x ⊔ y) - ulen u y :=
  tendsto_nhds_unique ((hx.tendsto_ugap hy u).congr fun n => gap_eq_sup (x n) (y n))
    (((hx.sup hy).tendsto_ulen u).sub (hy.tendsto_ulen u))

end VisibleSeq
end Coh

namespace Rotor.Atlas
variable [R.Atlas] (g : R.rotation.Germ) {b : ℝ} (hb : 0 < b)
include hb

lemma shorter_mono {L : ℝ} (h : b ≤ L) (a : W.Bundle A) :
    Monotone (shorter b : Lat g L A → _) :=
  fun _ _ huv => le_of_gap ((gap_shorter hb h a ..).trans_eq (gap_of_le huv))

lemma pin_bot (a : W.Bundle A) :
    pin g b A (fun _ => ⊥) = ⊥ := by
  rw [← len_eq_zero, len_pin g hb a.visible_bot.seq, ulen_const,
    Cut.len_bot, mul_zero]

lemma len_pin_const (hx : W.Visible A X) :
    len (pin g b A (fun _ => X)) = b * len X := by
  rw [len_pin g hb hx.seq, ulen_const]

variable (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
include hx hy

lemma pin_inf_le : pin g b A (x ⊓ y) ≤ pin g b A x ⊓ pin g b A y :=
  le_inf (pin_mono g hb (hx.inf hy) hx inf_le_left)
         (pin_mono g hb (hx.inf hy) hy inf_le_right)

lemma le_pin_sup : pin g b A x ⊔ pin g b A y ≤ pin g b A (x ⊔ y) :=
  sup_le (pin_mono g hb hx (hx.sup hy) le_sup_left)
         (pin_mono g hb hy (hx.sup hy) le_sup_right)

lemma dist_pin : dist (pin g b A x) (pin g b A y) = R.miss g b A x y := by
  rw [dist_eq_d1, d1_eq, gap_pin g hb hx hy, gap_pin g hb hy hx, miss]

lemma disc_eq_gap_inf :
    R.disc g b A x y =
    gap (pin g b A x ⊓ pin g b A y) (pin g b A (x ⊓ y)) := by
  rw [gap_of_ge (pin_inf_le g hb hx hy), disc,
    ← gap_pin g hb hx hy, gap_eq,
    ugap, len_pin g hb hx, len_pin g hb (hx.inf hy)]
  ring

lemma disc_eq_gap_sup :
    R.disc g b A x y =
    gap (pin g b A (x ⊔ y)) (pin g b A x ⊔ pin g b A y) := by
  rw [gap_of_ge (le_pin_sup g hb hx hy), disc,
    ← gap_pin g hb hx hy, gap_eq_sup,
    hx.ugap_eq_sup hy, len_pin g hb hy, len_pin g hb (hx.sup hy)]
  ring

lemma disc_comm :
    R.disc g b A x y = R.disc g b A y x := by
  rw [disc_eq_gap_inf g hb hx hy, disc_eq_gap_inf g hb hy hx, inf_comm, inf_comm x y]

lemma disc_nonneg : 0 ≤ R.disc g b A x y := by
  rw [disc_eq_gap_inf g hb hx hy]
  exact gap_nonneg ..

lemma disc_mono {L : ℝ} (h : b ≤ L) :
    R.disc g b A x y ≤ R.disc g L A x y := by
  rw [disc_eq_gap_sup g hb hx hy, disc_eq_gap_sup g (hb.trans_le h) hx hy,
    ← shorter_pin g hb h (hx.sup hy), ← shorter_pin g hb h hx,
    ← shorter_pin g hb h hy, ← shorter_sup hb h hx.bundle]
  exact gap_shorter hb h hx.bundle ..

lemma pin_inf (e : R.disc g b A x y = 0) :
    pin g b A (x ⊓ y) = pin g b A x ⊓ pin g b A y := by
  rw [disc_eq_gap_inf g hb hx hy, gap_eq_zero] at e
  exact le_antisymm (pin_inf_le g hb hx hy) e

lemma pin_sup (e : R.disc g b A x y = 0) :
    pin g b A (x ⊔ y) = pin g b A x ⊔ pin g b A y := by
  rw [disc_eq_gap_sup g hb hx hy, gap_eq_zero] at e
  exact le_antisymm e (le_pin_sup g hb hx hy)

lemma leak_nonneg : 0 ≤ R.leak g b A x y := by
  rw [← gap_pin g hb hx hy]
  exact gap_nonneg ..

lemma leak_le_miss : R.leak g b A x y ≤ R.miss g b A x y :=
  le_add_of_nonneg_right (leak_nonneg g hb hy hx)

lemma leak_le : R.leak g b A x y ≤ b * ugap g.U x y :=
  sub_nonneg.mp (disc_nonneg g hb hx hy)

lemma miss_le : R.miss g b A x y ≤ b * udist g.U x y := by
  rw [udist, mul_add]
  exact add_le_add (leak_le g hb hx hy) (leak_le g hb hy hx)

lemma gap_pin_le : gap (pin g b A x) (pin g b A y) ≤ b * ugap g.U x y :=
  (gap_pin g hb hx hy).trans_le (leak_le g hb hx hy)

lemma dist_pin_le : dist (pin g b A x) (pin g b A y) ≤ b * udist g.U x y :=
  (dist_pin g hb hx hy).trans_le (miss_le g hb hx hy)

lemma pin_eq_of_close
    (h : Tendsto (fun n => dist (x n) (y n)) g.U.toFilter (𝓝 0)) :
    pin g b A x = pin g b A y := by
  have hh := dist_pin_le g hb hx hy
  rw [tendsto_nhds_unique (hx.tendsto_udist hy g.U) h, mul_zero] at hh
  exact dist_le_zero.mp hh

lemma disc_eq_of_close {x' y'} (hx' : W.VisibleSeq A x') (hy' : W.VisibleSeq A y')
    (ex : Tendsto (fun n => dist (x n) (x' n)) g.U.toFilter (𝓝 0))
    (ey : Tendsto (fun n => dist (y n) (y' n)) g.U.toFilter (𝓝 0)) :
    R.disc g b A x y = R.disc g b A x' y' := by
  rw [disc_eq_gap_inf g hb hx hy, disc_eq_gap_inf g hb hx' hy',
    pin_eq_of_close g hb hx hx' ex, pin_eq_of_close g hb hy hy' ey,
    pin_eq_of_close g hb (hx.inf hy) (hx'.inf hy')]
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_inf_le (x n) (y n) (x' n) (y' n))
  simpa using ex.add ey

lemma dist_pin_le_of_bound {d : ℝ}
    (h : ∀ᶠ n in g.U.toFilter, dist (x n) (y n) ≤ d) :
    dist (pin g b A x) (pin g b A y) ≤ b * d :=
  (dist_pin_le g hb hx hy).trans <| mul_le_mul_of_nonneg_left
    (le_of_tendsto (hx.tendsto_udist hy g.U) h) hb.le

omit hx hy

lemma tendsto_pin_const {ι : Type*} {l : Filter ι} {v : ι → W.G.Cut}
    (hv : ∀ i, W.Visible A (v i)) (hX : W.Visible A X) (ht : Tendsto v l (𝓝 X)) :
    Tendsto (fun i => pin g b A (fun _ => v i)) l (𝓝 (pin g b A (fun _ => X))) := by
  have h i := dist_pin_le g hb (hv i).seq hX.seq
  simp only [udist_const] at h
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  exact squeeze_zero (fun _ => dist_nonneg) h (by simpa using ht.const_mul b)

lemma tendsto_disc_const {ι : Type*} {l : Filter ι} {v w : ι → W.G.Cut}
    (hv : ∀ i, W.Visible A (v i)) (hw : ∀ i, W.Visible A (w i))
    (hX : W.Visible A X) (hY : W.Visible A Y) (tv : Tendsto v l (𝓝 X)) (tw : Tendsto w l (𝓝 Y)) :
    Tendsto (fun i => R.disc g b A (fun _ => v i) (fun _ => w i)) l
      (𝓝 (R.disc g b A (fun _ => X) (fun _ => Y))) := by
  rw [disc_eq_gap_inf g hb hX.seq hY.seq]
  apply Tendsto.congr (fun i => (disc_eq_gap_inf g hb (hv i).seq (hw i).seq).symm)
  exact ((tendsto_pin_const g hb hv hX tv).inf_nhds (tendsto_pin_const g hb hw hY tw)).gap
    (tendsto_pin_const g hb (fun i => (hv i).inf (hw i)) (hX.inf hY) (tv.inf_nhds tw))

section Audit
variable [R.Audit]

lemma pin_const_inf (hX : W.Visible A X) (hY : W.Visible A Y) :
    pin g b A (fun _ => X ⊓ Y) = pin g b A (fun _ => X) ⊓ pin g b A (fun _ => Y) :=
  pin_inf g hb hX.seq hY.seq (Audit.disc_const g hb hX hY)

lemma pin_const_sup (hX : W.Visible A X) (hY : W.Visible A Y) :
    pin g b A (fun _ => X ⊔ Y) = pin g b A (fun _ => X) ⊔ pin g b A (fun _ => Y) :=
  pin_sup g hb hX.seq hY.seq (Audit.disc_const g hb hX hY)

omit [R.Atlas] in
lemma leak_const (hX : W.Visible A X) (hY : W.Visible A Y) :
    R.leak g b A (fun _ => X) (fun _ => Y) = b * gap X Y := by
  have h := Audit.disc_const g hb hX hY
  rw [disc, ugap_const, sub_eq_zero] at h
  exact h.symm

lemma gap_pin_const (hX : W.Visible A X) (hY : W.Visible A Y) :
    gap (pin g b A (fun _ => X)) (pin g b A (fun _ => Y)) = b * gap X Y :=
  (gap_pin g hb hX.seq hY.seq).trans (leak_const g hb hX hY)

omit [R.Atlas] in
lemma disc_cheap (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    (a : W.Neutral A) (cx : W.Cheap A atTop x) (cy : W.Cheap A atTop y) :
    R.disc g b A x y = 0 :=
  Audit.disc_cheap g hb a hx hy
    (Tendsto.mono_left cx g.U_le)
    (Tendsto.mono_left cy g.U_le)

end Audit
end Rotor.Atlas
end OAI.NumberTheory.BSD.RADCOM
