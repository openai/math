module

import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Split
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Couple

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap

private theorem Mask.triple {α : Type*} [Lattice α] (M : Mask α)
    {a b c W V x y z : α}
    (xa : x ≤ a) (yb : y ≤ b) (zc : z ≤ c)
    (xw : x ≤ W) (yv : y ≤ V) (zv : z ≤ V) :
    M.low x + M.low y + M.low z - M.low (x ⊓ b) - M.low (W ⊔ V) ≤
      M.low (c ⊓ (a ⊔ b)) := by
  apply le_trans _ (M.mono_low (inf_le_inf zc (sup_le_sup xa yb)))
  have sum : z ⊔ (x ⊔ y) ≤ W ⊔ V :=
    sup_le (zv.trans le_sup_right) (sup_le_sup xw yv)
  linarith only [M.mono_low sum, M.mono_low (inf_le_inf (le_refl x) yb),
    M.sup_low x y, M.sup_low z (x ⊔ y)]

namespace Scene

variable {W : Coh} [W.Here] {s : Scene W}
  {I : Band} {H w : ℝ} {m mν : Band → ℝ} {M : Mask (s.L w)}

namespace Fits

private theorem scale_mul {r q u v : ℝ} (le : r*u ≤ q*v) (J : Band) :
    r*J.nuLo*u ≤ q*J.nuLo*v := by
  rw [mul_right_comm, mul_right_comm q]
  exact mul_le_mul_of_nonneg_right le J.nuLo_pos.le

/-- Hull of two triangles in one flag when hypotenuses cross at width T. -/
theorem hull {z r q t u T : ℝ}
    (f : s.Fits I z r t H) (g : s.Fits I z q u H)
    (mass : I.Weighted m mν) (law : s.Laws M m I z H)
    (rq : r ≤ q) (cross : r*(t-T) = q*(u-T))
    (nT : 0 ≤ T) (Tu : T ≤ u) (ut : u ≤ t) (tH : t ≤ H) :
    M.low (s.tri I z r t H w ⊔ s.tri I z q u H w) ≤
      r * mν I * area t t + q * mν I * area u T - r * mν I * area t T := by
  have Tt := Tu.trans ut
  have TH := Tt.trans tH
  have left : s.tri I z r t T w ≤ s.tri I z q u T w := by
    refine tri_le_iff.mpr fun J h ↦ cap_le_iff.mpr fun y hy yt lt ↦
      g.enter TH h hy yt (yt.trans Tu) (dur_nonneg (f.sub h).lo lt) (scale_mul ?_ J)
    linarith only [cross, mul_le_mul_of_nonneg_right rq (sub_nonneg.mpr yt)]
  have right : s.tri I z q u H w ≤ s.tri I z r t H w ⊔ s.tri I z q u T w := by
    refine tri_le_iff.mpr fun J h ↦ cap_le_iff.mpr fun y hy yH yu ↦ ?_
    rcases le_total y T with le|le
    · exact ((rect_le_cap hy le yu).trans (cap_le_tri h)).trans le_sup_right
    · refine (f.enter le_rfl h hy yH (yu.trans ut) (dur_nonneg (g.sub h).lo yu)
        (scale_mul ?_ J)).trans le_sup_left
      linarith only [cross, mul_le_mul_of_nonneg_right rq (sub_nonneg.mpr le)]
  apply (M.mono_low (sup_le le_sup_left right)).trans
  have a := f.has_full mass law (nT.trans Tt) tH
  have b := g.has mass law TH nT Tu
  rw [← a.1, ← b.1, ← (f.has mass law TH nT Tt).1, a.tight.val b.tight,
    le_sub_iff_add_le]
  exact add_le_add le_rfl (M.mono_low (le_inf (tri_mono le_rfl TH) left))

end Fits

namespace Couple
variable {a b c : ℝ}

local notation "l" => s.lip
local notation "p" => s.ratio
local notation "q" => (l*p)
local notation "z" => (l+l)
local notation "A" => s.pkt (I.translate 0) a w
local notation "B" => s.pkt (I.translate l) b w
local notation "C" => s.pkt (I.translate z) c w

theorem triple (k : s.Couple I a b H)
    (mid : s.Fits I l q H H) (high : s.Fits I z q H H)
    (cn : 0 ≤ c) (tH : a+b+c ≤ H)
    (mass : I.Weighted m mν)
    (lowLaw : s.Laws M m I 0 H)
    (midLaw : s.Laws M m I l H)
    (highLaw : s.Laws M m I z H) :
    l*mν I*(a+p*b)*c ≤ M.low (C ⊓ (A ⊔ B)) := by
  let T := b+c
  let t := a+b+c
  have t_eq : t = a+T := add_assoc ..
  have rq : l ≤ q := le_mul_of_one_le_right s.pos.le s.one_lt.le
  have pos := zero_lt_one.trans s.one_lt
  obtain ⟨u,Tu,ut,cross⟩ : ∃ u, T ≤ u ∧ u ≤ t ∧ l*(t-T) = q*(u-T) := by
    rw [t_eq]
    refine ⟨a/p+T, le_add_of_nonneg_left (div_nonneg k.an pos.le),
      add_le_add_left (div_le_self k.an s.one_lt.le) _, ?_⟩
    rw [add_sub_cancel_right, add_sub_cancel_right, mul_assoc,
      mul_div_cancel₀ _ pos.ne']
  have early : a+b ≤ t := le_add_of_nonneg_right cn
  have bu : b ≤ u := (le_add_of_nonneg_right cn).trans Tu
  have cu : c ≤ u := (le_add_of_nonneg_left k.bn).trans Tu
  have uH := ut.trans tH
  have cH := cu.trans uH
  have low := k.lo.earlier tH
  have first := k.mid.earlier tH
  have second := mid.earlier uH
  have last := high.earlier uH
  refine le_trans ?_ (M.triple (low.pkt_bound k.ah) (second.pkt_bound k.bh)
    (last.pkt_bound cH) ((tri_mono le_rfl k.ah).trans (k.whole tH).le)
    (tri_mono le_rfl k.bh)
    ((tri_mono le_rfl cH).trans (second.cross last k.weak rfl le_rfl uH k.nh).ge))
  rw [(low.has mass lowLaw k.ah k.an (k.asum.trans early)).1,
    (second.has mass midLaw k.bh k.bn bu).1, (last.has mass highLaw cH cn cu).1,
    k.intersection mass lowLaw midLaw early tH]
  refine le_trans ?_ (sub_le_sub le_rfl (first.hull second mass midLaw rq cross
    (add_nonneg k.bn cn) Tu ut tH))
  apply le_of_eq
  unfold area
  dsimp only [T,t]
  ring

end Couple
end Scene

/-! ## In a weak RF -/

open Coh Sheet Table

variable {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
  (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ)

include h hp

private def scene (M : Box) {D : ℝ} (nn : 0 ≤ D) : Scene W :=
  ⟨inferInstance,F,P,h.toPeriodRF,p,hp,
   (fun B _ _ le ↦ (h.sharp B hp le).lower),
   (fun B u v _ ↦ (h.hasRate_slot B u v).le),
   M,D,nn⟩

theorem pairOverlap : F.PairOverlap p w := by
  rintro I _ rfl M D a b ha hb fit i j y d hy hd le
  rw [mul_comm] at fit
  have nn : 0 ≤ D := (mul_nonneg
    (mul_nonneg (logPrime_pos p).le I.nuHi_pos.le) (add_nonneg ha hb)).trans fit
  let s := scene h hp M nn
  have k : s.Couple I a b (a+b) :=
    ⟨h, ⟨s.pos.le,fit,.inr ⟨h, by rw [Band.translate_zero]; exact i⟩⟩,
      ⟨s.pos.le,fit,.inr ⟨h,j⟩⟩, ha,hb,le_rfl⟩
  exact Scene.L.le_iff.mp (k.prefix_le (w := w) hy hd le)

theorem threeCollision : F.ThreeCollision p w := by
  rintro I _ _ rfl rfl M D a b c H ha hb hc room fit i j k m mν mass L U col law
  rw [Band.translate_translate] at k ⊢
  have ab := (le_add_of_nonneg_right hc).trans room
  have n := (add_nonneg ha hb).trans ab
  have nn : 0 ≤ D := (mul_nonneg n
    (mul_nonneg (logPrime_pos p).le (Band.nuHi_pos _).le)).trans fit
  let s := scene h hp M nn
  have large : s.lip*s.ratio*I.nuHi*H ≤ D := by
    rw [mul_comm, mul_right_comm s.lip, mul_assoc s.lip]
    rw [Band.nuHi_translate] at fit
    exact fit
  have le := le_mul_of_one_le_right s.pos.le s.one_lt.le
  have q := s.pos.le.trans le
  have small := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le I.nuHi_pos.le) n).trans large
  have pair : s.Couple I a b H :=
    ⟨h, ⟨s.pos.le,small,.inr ⟨h, by rw [Band.translate_zero]; exact i⟩⟩,
      ⟨s.pos.le,small,.inr ⟨h,j⟩⟩, ha,hb,ab⟩
  let mask : Mask (s.L w) := {
    low x := L x.cut
    high x := U x.cut
    le x := col.le x.le
    mono_low := fun x _ t ↦ col.anti_L t x.le
    mono_high := fun x _ t ↦ col.anti_U t x.le
    sup_low x y := (col.super_L x.le y.le).trans (add_comm ..).le
    sup_high x y := (add_comm ..).le.trans (col.sub_U x.le y.le)
  }
  have laws (r : ℕ) (hr : r ≤ 2) : s.Laws mask m I (r*s.lip) H :=
    fun J le y hy yH d hd ld ↦ law r hr J le y ⟨hy,yH⟩ d ⟨hd,ld⟩
  have main := pair.triple (M := mask)
    ⟨q,large,.inr ⟨h,j⟩⟩ ⟨q,large,.inr ⟨h,k⟩⟩ hc room mass
    (by simpa using laws 0 (by decide))
    (by simpa using laws 1 (by decide))
    (by simpa [two_mul] using laws 2 le_rfl)
  rw [Band.translate_zero] at main
  rw [← exp_logPrime]
  exact main

end OAI.NumberTheory.BSD.RADCOM.C04.Overlap
