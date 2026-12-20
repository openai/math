module

public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.WindowPNT
import OAI.NumberTheory.BSD.C04.Slot.Refine
import OAI.NumberTheory.BSD.C04.Slot.Global

/-! Transfer from the high-width local tape; conclusion of SlotAPI. -/

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof

variable {A : AC} {pr : Set Nat.Primes}

namespace Film

variable [A.Tensor] (f : Film A pr)

private theorem change_drop (B : Box) {a b x y : ℝ}
    (h : a ≤ b) (h' : x ≤ y) (hx : a ≤ x) (he : b-a = y-x) :
    (f.X.srad B f.p h).drop f.v f.D = (f.X.srad B f.p h').drop f.v f.D := by
  obtain ⟨q,hq⟩ := f.V.exists_ne f.p
  have hy : b ≤ y := by linarith only [he, hx]
  have sq := Bundle.Hom.red_sq f.v f.D (show
      f.X.srad B q hy ∘ᵦ f.X.srad B f.p h = f.X.srad B f.p h' ∘ᵦ f.X.srad B q hx
    from (f.hx.slot_law B).rad_comm f.p q h hy hx h' he)
  have hx' := srad_red_bijective f.hx B hq hx f.D
  have hy' := srad_red_bijective f.hx B hq hy f.D
  unfold Bundle.Hom.drop
  rw [ker_sq sq hy'.1, ← A.dlen_map_of_injective hx'.1,
    Hom.map_comap_of_surjective hx'.2]

variable [A.TorsionComplete]

theorem drop_loss (B : Box) {a b : ℝ} (h : a ≤ b)
    (hD : B.depthHi f.p (b-a) ≤ f.D) :
    (f.X.srad B f.p h).drop f.v f.D =
      (f.X.slot B b).mass - (f.X.slot B a).mass := by
  let s := (b-a) / f.P
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr h) f.P_pos.le
  have he : b-a = s*f.P := (div_mul_cancel₀ _ f.P_pos.ne').symm
  have hd : f.U B.band * (B.h + s) ≤ f.D :=
    le_trans (by rw [he, Box.depthHi, U, P]; apply le_of_eq; ring) hD
  let u := max (a / f.P) (B.h + s)
  have hu : B.h + s ≤ u := le_max_right ..
  have hx : a ≤ u*f.P := (div_le_iff₀ f.P_pos).mp (le_max_left ..)
  have hw : u ≤ u+s := le_add_of_nonneg_right hs
  have hw' : b-a = (u+s)*f.P - u*f.P := by rw [he]; ring
  rw [f.change_drop B h (f.scale hw) hx hw', f.loss B a b s he,
    ← f.drop hw B ((le_add_of_nonneg_right hs).trans hu)]
  exact f.kernel_eq hw (by ring) B.pos hu hd

theorem tape_kernel {B C : Box} (hs : C.band = B.band.shift f.P)
    (hD : f.U B.band * (B.h + C.h) ≤ f.D)
    {Z : Box} (hz : Z.band = B.band ∨ Z.band = C.band)
    {t} (ht : t ≤ f.F B.band * (B.h + C.h - Z.h)) (hle : t ≤ f.D)
    {w} (hw : 2*(B.h+C.h) ≤ w) (hwz : Z.h ≤ w) :
    ((f.ev w B).red f.v f.D).ker ⊓ ((f.ev w C).red f.v f.D).ker ≤
      (((f.ev w Z).red f.v t).comp (f.v.shorter hle _)).ker := by
  rw [hs] at hz
  have h := f.overlap_rect B.pos C.pos.le hw hD hz ht
  rw [← hs, f.E_box Z, f.E_box B, f.E_box C, Film.Z,
    evalRect_eq f.v f.D (f.eval_epi Z hwz) hle] at h
  exact h

end Film

section

variable {X : RDiag A pr} {v : A.BarePlace} {W Z : Box}
  {t a b : ℝ} {q : pr} {h : a ≤ b}

/-- If x in common slot has tape lift y at larger width, so does
its image under any crossing. -/
private theorem lift_cross (hc : X.HasCross v t W Z)
    {x y} (e : (X.eval W b).red v t y = (X.srad W q h).red v t x) :
    (X.eval Z b).red v t y = (X.srad Z q h).red v t (X.cross v t W Z a x) := by
  rw [← hc.eval, Hom.comp_apply, e, ← Hom.comp_apply, hc.rad, Hom.comp_apply]

private theorem lift_kernel (hc : X.HasCross v t W Z)
    {x y} (e : (X.eval W b).red v t y = (X.srad W q h).red v t x)
    (hx : x ∈ (X.cross v t W Z a).ker) :
    y ∈ ((X.eval Z b).red v t).ker := by
  rw [Hom.mem_ker, lift_cross hc e, Hom.mem_ker.mp hx, map_zero]

private theorem lift_shorter {s} (hs : s ≤ t)
    {x y} (e : (X.eval W b).red v t y = (X.srad W q h).red v t x) :
    (X.eval W b).red v s (v.shorter hs _ y) =
      (X.srad W q h).red v s (v.shorter hs _ x) :=
  (DFunLike.congr_fun (v.shorter_natural hs (X.eval W b).obj).symm y).trans
    ((congrArg (v.shorter hs _) e).trans
      (DFunLike.congr_fun (v.shorter_natural hs (X.srad W q h).obj) x))

end

variable [A.Tensor] {V : PlaceEnv A pr} {X : RDiag A pr} (hx : X.Pre V)
include hx

theorem depth
    [A.TorsionComplete] (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (X.srad B p h).Depth (V.place p) (B.depthLo p (b-a)) (B.depthHi p (b-a)) := by
  have hd := (B.depthHi_pos p (sub_nonneg.mpr h)).le
  let f : Film A pr := ⟨V, X, hx, p, _, hd⟩
  exact ⟨hx.sharp B p h, hd, hx.lower B p h, f.drop_loss B h le_rfl⟩

theorem hermite
    [A.TorsionComplete] (p : pr) {B C : Box}
    (hs : C.band = B.band.shift (logp p))
    {D : ℝ} (hD : logp p * B.band.upper * (B.h + C.h) ≤ D)
    {Z : Box} (hz : Z.band = B.band ∨ Z.band = C.band)
    {t : ℝ} (ht : t ≤ logp p * B.band.lower * (B.h + C.h - Z.h)) (hle : t ≤ D)
    {W : Box} (hb : X.HasCross (V.place p) D W B) (hc : X.HasCross (V.place p) D W C)
    (hz' : X.HasCross (V.place p) t W Z)
    (w : ℝ) :
    (X.cross (V.place p) D W B w).ker ⊓ (X.cross (V.place p) D W C w).ker ≤
      ((X.cross (V.place p) t W Z w).comp ((V.place p).shorter hle _)).ker := by
  have hp := logp_pos p
  have hd : 0 ≤ D := (mul_nonneg (mul_nonneg hp.le B.band.upper_pos.le)
    (add_nonneg B.pos.le C.pos.le)).trans hD
  let f : Film A pr := ⟨V, X, hx, p, D, hd⟩
  obtain ⟨q,hq⟩ := V.exists_ne p
  let u := max (max (2*(B.h+C.h)) Z.h) (max W.h (w / logp p))
  have ⟨⟨hbc,hzu⟩,⟨hwu,hwu'⟩⟩ :
      (2*(B.h+C.h) ≤ u ∧ Z.h ≤ u) ∧ W.h ≤ u ∧ w / logp p ≤ u := by
    simpa only [max_le_iff] using (show max _ _ ≤ u from le_rfl)
  let v : A.BarePlace := V.place p
  let w' := u * logp p
  have h : w ≤ w' := (div_le_iff₀ hp).mp hwu'
  have ker :
      ((X.eval B w').red v D).ker ⊓ ((X.eval C w').red v D).ker ≤
        (((X.eval Z w').red v t).comp (v.shorter hle _)).ker :=
    f.tape_kernel hs hD hz ht hle hbc hzu
  rintro x ⟨hxb,hxc⟩
  obtain ⟨y,e⟩ := eval_red_surjective hx p (B := W)
    (mul_le_mul_of_nonneg_right hwu hp.le) D ((X.srad W q h).red v D x)
  have hz0 := ker ⟨lift_kernel hb e hxb, lift_kernel hc e hxc⟩
  rw [Hom.mem_ker, Hom.comp_apply]
  apply (srad_red_bijective hx Z hq h t).1
  rw [map_zero, ← lift_cross hz' (lift_shorter hle e)]
  exact Hom.mem_ker.mp hz0

theorem rate_sub_rate_bounds
    [A.TorsionComplete]
    {p q : pr} (hpq : p ≠ q)
    {B : Box} {U W : ∀ w, (X.slot B w).Cut}
    (hu : ∀ w, (X.slot B w).Good (U w)) (hw : ∀ w, (X.slot B w).Good (W w))
    (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
    (hwp : (X.slotRad B).Follows p W) (hwq : (X.slotRad B).Follows q W)
    (a : ℝ) (h : U a ≤ W a) :
    (X.slotRad B).rate W - (X.slotRad B).rate U ∈
      Set.Icc ((len (W a) - len (U a)) * B.band.lower)
        ((len (W a) - len (U a)) * B.band.upper) :=
  ⟨lower_rate_sub hx hpq hu hw hp hq hwp hwq a h,
    upper_rate_sub hx hpq hu hw hp hq hwp hwq a h (fun _ hab => depth hx B p hab)⟩

theorem rate_bounds
    [A.TorsionComplete]
    {p q : pr} (hpq : p ≠ q)
    {B : Box} {U : ∀ w, (X.slot B w).Cut}
    (hu : ∀ w, (X.slot B w).Good (U w))
    (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
    (a : ℝ) :
    (X.slotRad B).rate U ∈
      Set.Icc (len (U a) * B.band.lower) (len (U a) * B.band.upper) := by
  simpa only [rate_bot, Cut.len_bot, sub_zero] using
    rate_sub_rate_bounds hx hpq (fun _ => Bundle.good_bot _) hu follows_bot follows_bot hp hq a bot_le

end SlotProof

public theorem slotAPI [WindowPNT] : SlotAPI where
  jointFiber_rk := fun hx => SlotProof.jointFiber_rk hx
  jointFiber_injective := fun hx => SlotProof.jointFiber_injective hx
  jointFiber_surjective := fun hx => SlotProof.jointFiber_surjective hx
  eval_rk := fun hx => SlotProof.eval_rk hx
  eval_fiber_injective := fun hx => SlotProof.eval_fiber_injective hx
  eval_fiber_surjective := fun hx => SlotProof.eval_fiber_surjective hx
  jointRed_surjective := SlotProof.jointRed_surjective
  eval_red_surjective := SlotProof.eval_red_surjective
  srad_red_bijective := SlotProof.srad_red_bijective
  res_fiber_surjective := SlotProof.res_fiber_surjective
  res_red_surjective := SlotProof.res_red_surjective
  jointRes_fiber_surjective := SlotProof.jointRes_fiber_surjective
  jointRes_red_surjective := SlotProof.jointRes_red_surjective
  jointRes_fiber_bijective := SlotProof.jointRes_fiber_bijective
  jointRes_red_bijective := SlotProof.jointRes_red_bijective
  hasCross_iff := SlotProof.hasCross_iff
  hasCross := SlotProof.hasCross
  hasCross_mono := SlotProof.hasCross_mono
  hasCross_res := SlotProof.hasCross_res
  cross_surjective := SlotProof.cross_surjective
  cross_eq := SlotProof.cross_eq
  cross_res := SlotProof.cross_res
  cross_comp := SlotProof.cross_comp
  shorter_cross := SlotProof.shorter_cross
  natural_cross := SlotProof.natural_cross
  slot_mass := SlotProof.slot_mass
  evalLoss_nonneg := fun hx => SlotProof.evalLoss_nonneg hx
  slot_price_le_mass := fun hx => SlotProof.slot_price_le_mass hx
  slot_quot_lower := fun hx => SlotProof.slot_quot_lower hx
  depth := SlotProof.depth
  hermite := SlotProof.hermite
  len_le_sum := SlotProof.len_le_sum
  gain_le_sum := SlotProof.gain_le_sum
  gain_eq_sum := SlotProof.gain_eq_sum
  follows_res := SlotProof.follows_res
  rate_eq_sum := SlotProof.rate_eq_sum
  rate_uniform := SlotProof.rate_uniform
  rate_sub_rate_bounds := SlotProof.rate_sub_rate_bounds
  rate_bounds := SlotProof.rate_bounds
  hom_ext := SlotProof.hom_ext
  res_surjective := SlotProof.res_surjective
  extend_tape := SlotProof.extend_tape
  extend_tape_slot := SlotProof.extend_tape_slot

end OAI.NumberTheory.BSD
