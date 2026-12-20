module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Cone
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C07.Local.Cube.Relabel
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Scaling ray and relabeling
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet OrderDual
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}
variable [RFClosed] {κ : Type} [Finite κ]
variable (b : Beacon S E p ω) (D : Kit S E ⊤ κ) (v : Veil κ)

section
variable (p0 : Nat.Primes) {B : Box} {l e : ℝ}

def triLift (k : TriIdx B l e) :
    TriIdx (B.shift (logp p0)) (p0.val*l) (p0.val*e) where
  b := k.b.shift (logp p0)
  sub := (Box.shift_le_shift _).mpr k.sub
  d := k.d
  k := p0.val*k.k
  hd := k.hd
  hk := mul_nonneg (Nat.cast_nonneg _) k.hk
  bound := by
    rw [Box.shift_h, Box.shift_band, Band.shift_upper, exp_logp]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left k.bound (Nat.cast_nonneg _))

omit [RFClosed] in
theorem surj_triLift : Function.Surjective (triLift p0 (B := B) (l := l) (e := e)) := by
  rintro ⟨C,hC,d,k,hd,hk,bound⟩
  have hb : ∃ C' : Box, C'.shift (logp p0) = C := ⟨C.shift (-logp p0), by simp⟩
  obtain ⟨C',rfl⟩ := hb
  have pos : 0 < (p0.val : ℝ) := Nat.cast_pos.mpr p0.2.pos
  obtain ⟨k,rfl⟩ : ∃ k', (p0.val : ℝ)*k' = k :=
    ⟨k / p0.val, mul_div_cancel₀ _ pos.ne'⟩
  refine ⟨⟨C',(Box.shift_le_shift _).mp hC,d,k,hd,
    nonneg_of_mul_nonneg_right hk pos,?_⟩, rfl⟩
  apply le_of_mul_le_mul_left _ pos
  rw [Box.shift_h, Box.shift_band, Band.shift_upper, exp_logp] at bound
  exact le_trans (le_of_eq (by ring)) bound

end

namespace Beacon

abbrev lowerLabel := dyadFrob E b.e

def skew (r : Ray) : Ray where
  l := p.val.val*r.l
  e := p.val.val*r.e
  τ := b.lowerLabel.symm r.τ

omit [RFClosed] in
theorem lowerLabel_offset (g : Dyad) (r : Ray) :
    b.lowerLabel (g + (b.skew r).τ) = b.lowerLabel g + r.τ := by
  simp [skew]

variable [SlotAPI]

theorem pitBox_self (q) : b.pitBox D v q v.B = ⊥ := by
  have box := (D.pkt.pre (v.width q)).boxLaw_dspec b.good v.B v.w
  open scoped HeckeWeil.AR.DualLen in exact congrArg ofDual box.self

theorem pitBox_ker (q) {C} (hc : C ≤ v.B) :
    b.pitBox D v q C = (b.pt.map ((D.pkt.R (v.width q)).res hc v.w)).ker :=
  congrArg ofDual ((D.pkt.pre (v.width q)).dspec_slotCut b.good hc v.w)

theorem step_box (q) {C} (hc : C ≤ v.B) :
    (v.step b D q).hom.map (b.pitBox D v q C) =
      b.pitBox D (v.shift p) q (C.shift (logp p)) := by
  rw [pitBox_ker _ _ _ _ hc, pitBox_ker _ _ _ _ ((Box.shift_le_shift _).mpr hc)]
  exact Sq.w_ker (r := b.r.step (D.pkt.pre _) C v.w)
    ⟨b.r.step_res (D.pkt.pre (v.width q)) hc v.w⟩

theorem step_vertical {K} (h : D.Valid K) {q} (hq : 0 < q) (g d) :
    (v.step b D q).hom.map (b.pitV D v q (b.lowerLabel g) d) =
      b.pitV D (v.shift p) q g d :=
  b.r.step_packet (D.pkt.pre _) (h.pkt.packet (v.pd hq) v.col)
    b.support v.B v.w g d

end Beacon
end OAI.NumberTheory.BSD.C07.Local
