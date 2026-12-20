module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableTask
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Flow
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Testing rank via high crossings: upper-bound test and sum compatibility
-/
namespace OAI.NumberTheory.BSD.RADCOM.Renew.StableProof
noncomputable section
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {p : Nat.Primes} {d h : ℝ} {B A : Box}
  {C : W.C.Ob} {F : PhaseRF W S G} {Y : Z G → W.G.Cut} {U : Box → ℝ → W.G.Cut}


/-- Image in the high box after reduction and crossing. -/
@[expose] public def N (L : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box) (w : ℝ)
    (X : W.G.Cut) : W.C.Cut :=
  (L.cross p d B A w).map ((W.place p).spec d (L.S B w) X)

open Arr Place
variable {L : W.C.RF} {w : ℝ}
local notation "v" => W.place p
local notation "q" => W.charge

public theorem N_le (X : W.G.Cut) :
    N L p d B A w X ≤ ((W.place p).red d (L.S A w)).full := by
  unfold N
  wt

private theorem defect {D : W.C.Ob} {X Z : W.G.Cut} (hd : 0 ≤ d)
    {f : W.C.Arr} (hf : f :ₒ D ⟶ L.S B w) (hx : W.Reg D X) (hz : W.Reg (L.S B w) Z) (A) :
    q (N L p d B A w ((W.η.arr f).map X ⊔ Z)) -
      q (((L.cross p d B A w).map (((v).redArr d f).map ((v).spec d D X))) ⊔ N L p d B A w Z) ≤
      W.cutLoss f X Z := by
  apply le_trans _ ((v).cutDefect_le_loss hd hf hx hz)
  have k := (v).cutDefect_sup_le hd hf (hx.dom v) (hz.dom v)
  have K := (hz.dom v).spec_le hd
  unfold N
  rwₒ [(v).cutDefect_eq_sup hd hf (hx.dom _) (hz.dom _), ← map_sup,
    ← (q).gap_of_ge k, ← (q).gap_of_ge (map_mono (L.cross p d B A w) k)]
  exact ((v).tor_red hd (L.S B w)).strict.gap_map_le _
    ((((hx.dom v).map hz.bundle hf).sup (hz.dom v)).spec_le hd) _

section
variable (rf : L.WeakRF S) (hp : p ∈ S) (hd : 0 ≤ d) (ha : Box.Cross p d B A)
include rf hp hd ha

private theorem upper {x y : ℝ → W.G.Cut}
    (hx : (L.slot B).Stable S x) (hy : (L.slot B).Stable S y) (hle : y ≤ x)
    (w) {t} (ht : 0 ≤ t) (high : d ≤ A.lowDepth p t) :
    q (N L p d B A w (x w)) - q (N L p d B A w (y w)) ≤
      B.nuHi * (len (x w) - len (y w)) * t := by
  let u := w - t
  have e : w - u = t := sub_sub_cancel _ _
  have hu : u ≤ w := sub_le_self _ ht
  have fl := rf.flowsIn B
  rw [← e] at high
  have hf := (fl.sharp hp hu).on
  have k := defect (p := p) hd hf (hx.reg u) (hy.reg w) A
  rw [← map_comp, (rf.isCross hp hd ha).rad, (rf.sharp A hp hu).redArr_zero hd high,
    zero_comp, Ob.map_zero_arr, bot_sup_eq, W.cutLoss_eq hf,
    hx.map_eq hp hu, fl.comap_eq hy hp hu,
    sup_eq_left.mpr (hle w), inf_eq_right.mpr (hle u)] at k
  apply k.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (fl.rate_interval hy hx hle w).2 ht)
  rw [← e, sub_mul, ← fl.hasRate_deg hx, ← fl.hasRate_deg hy]
  exact le_of_eq (by ring)

private theorem upper_bot {x} (hx : (L.slot B).Stable S x) (w)
    {t} (ht : 0 ≤ t) (high : d ≤ A.lowDepth p t) :
    q (N L p d B A w (x w)) ≤ B.nuHi * len (x w) * t := by
  have e : N L p d B A w ⊥ = ⊥ := by rw [N, (v).spec_bot hd (rf.bundle_S ..), map_bot]
  simpa only [e, (q).zero, Cut.len_bot, sub_zero] using
    upper rf hp hd ha hx (rf.flow B).stable_bot (fun _ => bot_le) w ht high

private theorem upper_sum {x y} (hx : (L.slot B).Stable S x) (hy : (L.slot B).Stable S y) (w)
    {t} (ht : 0 ≤ t) (high : d ≤ A.lowDepth p t) :
    d * W.r (L.S A w) - q (N L p d B A w (x w) ⊔ N L p d B A w (y w)) ≤
      B.nuHi * (W.r (L.S B w) - len (x w ⊔ y w)) * t +
      W.cutLoss (L.S B w).id (x w) (y w) := by
  have fl := rf.flow B
  have k := upper rf hp hd ha fl.stable_full (fl.stable_sup hx hy)
    (fun w => sup_le (hx.reg w).le (hy.reg w).le) w ht high
  have s := defect (p := p) (L := L) (B := B) (w := w) (D := L.S B w)
    (f := (L.S B w).id) hd ⟨rfl,rfl⟩ (hx.reg w) (hy.reg w) A
  have hxle := (hx.reg w).le
  have := ((hx.reg w).dom v).spec_le hd
  rwₒ [W.η.arr_idT, Ob.map_id, redArr_id, Ob.map_id, inf_eq_left.mpr hxle, inf_eq_left.mpr this] at s
  rwₒ [N, (v).spec_full hd (rf.bundle_S ..), map_full, (rf.epi_cross hp hd ha w).im,
    (L.cross_on ..).tgt, ← Coh.d, (v).d_red hd (rf.bundle_S ..), W.place_weight, one_mul] at k
  exact (sub_add_sub_cancel _ _ _).symm.trans_le (add_le_add k s)

private theorem cylinder (hc : W.Neutral C) {X} (hx : W.Reg (L.S B w) X) :
    N (L.right C) p d B A w (X * (W.η.ob C).full) = N L p d B A w X * C.full := by
  have := (hx.dom v).spec_le hd
  rwₒ [N, N, Table.S_right, (hx.dom _).spec_mul_full hd hc.bundle,
    rf.cross_right hc hp hd ha w, map_mul_id]

omit hp hd ha in
private theorem stable_cylinder (hc : W.Bundle C) {x} (hx : (L.slot B).Stable S x) :
    ((L.right C).slot B).Stable S (fun w => x w * (W.η.ob C).full) where
  reg w := (hx.reg w).mul hc.reg_full
  map_eq hp u w le := by
    have := (hx.reg u).le
    rwₒ [Table.slot_right, Table.rad_right, W.η.arr_mulT, W.η.arr_idT, map_mul_id, hx.map_eq hp le]
end

variable {x : ℝ → W.G.Cut} {ε : ℝ}

public theorem nonneg (hc : CutSystem F C h Y U) : 0 ≤ W.r C - h := by
  rw [← hc.len_Y 1]
  exact sub_nonneg.mpr (len_mono (hc.reg 1).le)

local notation "L₀" => F.fam.S B w
local notation "H" => d * W.r (F.fam.S A w)
local notation "Z₀" => N F.fam p d B A w (x w)
local notation "X₀" => x w * Ob.full (W.η.ob C)

/-- Comparing crossing estimates. Assumption `highGap` is the high-box
mask leakage bound. `cutLoss` in conclusion depends only on low box
and cuts and is independent of crossing parameters. -/
public theorem compare (rf : F.fam.WeakRF S) (hc : CutSystem F C h Y U) (hx : F.Stable B x)
    (hp : p ∈ S) (hd : 0 ≤ d) (ha : Box.Cross p d B A)
    {t} (ht : 0 ≤ t) (high : d ≤ A.lowDepth p t)
    (highGap : (q).gap ((v).spec d (F.fam.S A w * C) (U A w)) (Z₀ * C.full) ≤
      (H - q Z₀) * h + ε * H) :
    H * (W.r C - h - ε) ≤
      B.nuHi * (W.r L₀ * W.r C - len (U B w ⊔ X₀) + (W.r C - h) * len (x w)) * t +
      W.cutLoss (L₀ * C).id (U B w) X₀ := by
  have hx' := stable_cylinder rf hc.coeff.bundle hx.toStable
  have k := upper_sum (rf.right hc.coeff) hp hd ha (hc.stable B) hx' w ht high
  rw [cylinder rf hp hd ha hc.coeff (hx.reg w), N, Table.S_right, Table.S_right,
    hc.cross hp hd ha w, W.r_mul, W.r_mul] at k
  have hZ : Z₀ ≤ ((v).red d (F.fam.S A w)).full := N_le _
  rw [(q).gap_eq_sup, W.charge_mul_full hZ hc.coeff.bundle,
    ((v).tor_red hd _).cut hZ, Cut.len_bot, zero_mul, zero_add] at highGap
  have dx := upper_bot rf hp hd ha hx.toStable w ht high
  have := nonneg hc
  linear_combination k + highGap + (W.r C - h) * dx

end
end OAI.NumberTheory.BSD.RADCOM.Renew.StableProof
