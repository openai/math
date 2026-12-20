module
public import OAI.NumberTheory.BSD.C05.Var.Border.Art
public import OAI.NumberTheory.BSD.C05.Var.Border.Press
public import OAI.NumberTheory.BSD.C05.Var.Border.Lane
import OAI.NumberTheory.BSD.C04.Herm.Block

/-!
# The spectator injection yields variation

Over `Presses`, the matrix comparison and stabilization laws turn
into the fraction bound, Drop, and Tilt.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Setting

open Term Paints Plot Plot.Lot Variation Filter HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
    {κ : Bool → Type} [∀ b, Fintype (κ b)] {S : Setting W κ}
    {s : S.Lot} {b : Bool} {n : ℕ} {p : Spoke κ b} {X : DWidth κ}
    {i : S.Lane} {U : S.Cut}

local notation "pal" => Paint.pair κ
local notation "fac" => factor (P := pal)
local notation "N" => copies n
local notation "Y" => X + p.jump
local notation "α" => s.wing Y (p.src N)
local notation "β" => s.wing X (p.dst N)
local notation "evalW" => Hatch.w (s.hatch b)

variable (ax : Axial W)

section
include ax

theorem stainWing (hx : S.Good X) {r : Spoke κ b} (hr : 0 < s.fee X r) (hu : U.Here s) :
    S.stain X U = (s.wing X r).μ * len (U.val (evalW (s.wing X r).A)) :=
  (stain_eq ax hx hu).trans (ax.wing_ink _ hu hr).symm

theorem stainDraw (hx : S.Good X) {e : s.Annex b} {d}
    (ed : e.draw X = d) (hu : U.Here e.t) :
    S.stain X U = d.μ * len (U.val (evalW d.A)) := by
  rw [← ed, stain_eq ax hx hu]
  exact ax.annex_ink e hu X

variable (h : s.Can X p (copies n))
include h

theorem scaleSrc (hu : U.Here s) :
    p.2 * S.stain Y U = (β).μ * (N * len (U.val (evalW (α).A))) := by
  rw [stainWing ax h.src h.fee' hu, ← mul_assoc, ← h.ratio, mul_assoc]

theorem roomOf (hx : S.Valid X) (hy : S.Valid Y) (hl : p.2 * fac (S.g i) Y ≤ fac (S.g i) X) :
    S.Room s b n (α).A (β).A i := by
  have hu := S.piece_here {i} s
  have k : p.2 * S.stain Y (S.piece {i}) ≤ S.stain X (S.piece {i}) := by
    rw [hx.lane, hy.lane, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (S.w_pos i).le
  rw [scaleSrc ax h hu, stainWing ax hx.good h.fee hu] at k
  simpa [Room, piece_val, len_stripe_singleton] using
    le_of_mul_le_mul_left k (wing_pos hx.good h.fee)

theorem laneBound (P : S.Press s b n)
    (hx : S.Valid X) (hy : S.Valid Y) (hl : p.2 * fac (S.g i) Y ≤ fac (S.g i) X)
    (hu : U.Here s) (k : U ≤ S.piece {i}) :
    p.2 * S.stain Y U ≤ S.stain X U := by
  rw [scaleSrc ax h hu, stainWing ax hx.good h.fee hu]
  exact mul_le_mul_of_nonneg_left
    (P.lane h.width hu k (roomOf ax h hx hy hl))
    (wing_pos hx.good h.fee).le

end

omit [C.Tensor] in
theorem eventualFee (s : S.Lot) (X : DWidth κ) (p : Spoke κ b) :
    ∀ᶠ k in atTop, 0 < s.fee X (p.dst (copies k)) := by
  simpa only [dst_fee_pos] using copies_top.eventually (eventually_gt_atTop (s.threshold X p))

include ax in
theorem fraction (press : S.Presses) (k : U ≤ S.piece {i}) (y : κ b → ℝ)
    {Z} (hx : S.Valid X) (hz : S.Valid Z) (eq_ : Z = X + (pal).probe b y) :
    S.stain Z U / fac (S.g i) Z ≤ S.stain X U / fac (S.g i) X := by
  let L := fac (S.g i) X / fac (S.g i) Z
  have hL : 0 < L := div_pos (hx.pos i) (hz.pos i)
  let q : Spoke κ b := (Real.sqrt L • y, L)
  have eq : X + q.jump = Z := by
    rw [eq_]
    change X + L⁻¹ • (pal).probe b (Real.sqrt L • y) = _
    rw [Paint.probe_smul, Real.sq_sqrt hL.le, inv_smul_smul₀ hL.ne']
  have ht : S.Valid (X + q.jump) := eq.symm ▸ hz
  obtain ⟨t,hu⟩ := U.exists_here
  obtain ⟨a,ha,hf⟩ := ((eventually_gt_atTop 0).and (eventualFee t X q)).exists
  obtain ⟨P⟩ := press t b a ha
  rw [le_div_iff₀ (hx.pos i), mul_comm, ← mul_div_assoc, ← div_mul_eq_mul_div]
  change q.2 * S.stain Z U ≤ _
  rw [← eq]
  exact laneBound ax ⟨hL, hx.good, ht.good, hf⟩ P hx ht
    (by rw [eq]; exact (div_mul_cancel₀ _ (hz.pos i).ne').le) hu k

/-- One effective comparison. -/
structure Applied (P : S.Press s b n) (z : DWidth κ) (q : Spoke κ b) : Prop where
  can : s.Can z q N
  inj : Function.Injective
    (P.row (s.wing (z + q.jump) (q.src N)).A (s.wing z (q.dst N)).A)

namespace Press

def moment (P : S.Press s b n) (z : DWidth κ) (q : Spoke κ b) (V : S.Cut) : ℝ :=
  let a := s.wing (z + q.jump) (q.src N)
  let d := s.wing z (q.dst N)
  d.μ * Stamp.overlap (P.row a.A d.A) (V.val (evalW d.A))

end Press

namespace Applied

variable {P : S.Press s b n} (h : Applied P X p)
include h ax

omit ax in
theorem pos : 0 < (β).μ := wing_pos h.can.dst h.can.fee

/-- Total moment. -/
theorem top : P.moment X p ⊤ = p.2 * S.stain Y ⊤ := by
  rw [scaleSrc ax h.can (Cut.top_here s)]
  simp only [Press.moment, Cut.val_top, Pi.top_apply, Stamp.overlap_top _ h.inj, card_copies]

/-- Bound below by shifted mass. -/
theorem lower (hu : U.Here s) :
    p.2 * S.stain Y U ≤ P.moment X p U := by
  rw [scaleSrc ax h.can hu]
  simpa only [card_copies, Press.moment] using mul_le_mul_of_nonneg_left
    (Stamp.le_overlap _ h.inj (P.respect h.can.width hu)) h.pos.le

variable {V : S.Cut} {e : s.Annex b}

/-- Draw the push at target, preserving mass up to the factor L. -/
theorem drop (ed : e.draw X = β) (hu : U.Here s) (hv : V.Here e.t)
    (im : V.val (evalW (β).A) = Stamp.push (P.row (α).A (β).A) (U.val (evalW (α).A))) :
    S.stain X (V ⊓ U) = p.2 * S.stain Y U := by
  rw [stainDraw ax h.can.dst ed (hv.inf (hu.ge e.le)), scaleSrc ax h.can hu,
    Cut.val_inf, Pi.inf_apply, im, inf_eq_left.mpr (P.respect h.can.width hu),
    Stamp.len_push _ h.inj, card_copies]

/-- Draw the range at target. -/
theorem realize (ed : e.draw X = β) (hu : U.Here s) (hv : V.Here e.t)
    (im : V.val (evalW (β).A) = Stamp.push (P.row (α).A (β).A) ⊤) :
    P.moment X p U = S.stain X (V ⊓ U) := by
  rw [stainDraw ax h.can.dst ed (hv.inf (hu.ge e.le)), Cut.val_inf, Pi.inf_apply,
    im, Stamp.push_top]
  rfl

/-- Draw the pull at source. -/
theorem reverse (ed : e.draw Y = α) (hv : V.Here e.t)
    (im : V.val (evalW (α).A) = Stamp.pull (P.row (α).A (β).A) (U.val (evalW (β).A))) :
    P.moment X p U ≤ p.2 * S.stain Y V := by
  rw [stainDraw ax h.can.src ed hv, ← mul_assoc, ← h.can.ratio, mul_assoc, im]
  simpa only [Press.moment, card_copies] using mul_le_mul_of_nonneg_left
    (Stamp.overlap_le (P.row (α).A (β).A) (U.val (evalW (β).A))) h.pos.le

end Applied

theorem zero_block {ι : Bool → Type} (T : DWidth ι) (m : ℝ) :
    T.advance b 0 m = T.block (m⁻¹ • (DOne.wall b 0).cost) := by
  change T.pad .inl + DWidth.tick ι b m⁻¹ = _
  rw [← DPlus.wall_tick _ _ _ 0, DPlus.wall, DWall.cost_pad, ← DWidth.pad_smul]
  exact funext fun _ => (Herm.block_eq_pad_add_pad ..).symm

omit [C.Tensor] in
theorem srcFlat (hp : p.1 = 0) : ∃ T R, (α).A = DWidth.block T R := by
  have he : (p.src N).1 = 0 := by simp [Spoke.src, hp]
  simp only [wing, Spot.advance, he, Cell.strand_zero]
  exact ⟨_, _, zero_block ..⟩

variable [C.TensorVol]

structure Kit (S : Setting W κ) : Prop where
  capacity : Capacity W
  axial : Axial W
  laws : MassLaws W S.toPlot
  press : S.Presses

namespace Kit
variable (k : Kit S)

abbrev palette (k : Kit S) : S.Palette where
  dom := {z | S.Valid z}
  dom_nhds := S.valid_near k.capacity k.axial
  r := S.stain
  r_bot h := stain_bot k.axial (Valid.good h)
  r_mono h := stain_mono k.axial (Valid.good h)
  r_split h := stain_split k.axial (Valid.good h)
  d := S.tint
  deriv := deriv_stain k.laws
  r_lane h := Valid.lane h
  fraction _ {_} le _ y {_ _} hx hy := fraction k.axial k.press le y hx hy

abbrev canvas (k : Kit S) := k.palette.canvas

variable {k}
variable (P : S.Press s b n)

theorem applied (h : k.canvas.Fits (i := b) p X)
    (fee : 0 < s.fee X (p.dst N)) : Applied P X p := by
  have hx : S.Valid X := h.target
  have hy : S.Valid Y := h.source
  have c : s.Can X p N := ⟨h.pos,hx.good,hy.good,fee⟩
  exact ⟨c, P.injective c.width (fun i => roomOf k.axial c hx hy (h.lane i))⟩

theorem applied' (h : k.canvas.Fits (i := b) p X)
    (fee : 0 < s.fee 0 (p.dst N)) : Applied P X p :=
  applied P h (fee_pos (Valid.good h.target) fee)

variable (k)

theorem drop : k.canvas.Drop := by
  intro j q _ V
  change Spoke κ j at q
  change S.Cut at V
  obtain ⟨t,hv⟩ := V.exists_here
  obtain ⟨a,ha,hf⟩ := ((eventually_gt_atTop 0).and (eventualFee t 0 q)).exists
  obtain ⟨P⟩ := k.press t j a ha
  obtain ⟨e,ed⟩ := wing_exists hf
  obtain ⟨T,ht,push⟩ := P.push e hv
  refine ⟨T ⊓ V, inf_le_right, ?_⟩
  intro z hz
  have h := applied' P hz hf
  exact h.drop k.axial (ed _ h.can.dst) hv ht (push h.can.width)

variable {P}

include k in
omit [C.TensorVol] in
theorem realize {q : Spoke κ b}
    (hq : Applied P 0 q) (hp : Applied P X p) (a : κ b → ℝ)
    (he : shear (P := pal) (i := b) p X a = q) :
    ∃ V, ∀ U : S.Cut, U.Here s →
      P.moment 0 q U = S.stain 0 (V ⊓ U) ∧ P.moment X p U = S.stain X (V ⊓ U) := by
  obtain ⟨e,ed⟩ := sweep_exists hq.can.fee a
  obtain ⟨V,hv,push⟩ := P.push e (Cut.top_here s)
  refine ⟨V, fun U hu => ⟨hq.realize k.axial ?_ hu hv (push hq.can.width),
    hp.realize k.axial ?_ hu hv (push hp.can.width)⟩⟩
  · rw [ed _ hq.can.dst, Spoke.sweep_zero_left]
  · have hr : (q.dst N).sweep X a = p.dst N := by subst q; exact p.sweep_dst ..
    rw [ed _ hp.can.dst, hr]

theorem cut_eq {e : s.Annex b} {V : S.Cut}
    (hu : U.Here e.t) (hv : V.Here e.t)
    (h : V.val (evalW (e.draw 0).A) = U.val (evalW (e.draw 0).A)) :
    k.canvas.cut V = k.canvas.cut U := by
  apply k.canvas.cut_eq_of
  · change S.stain 0 V = S.stain 0 U
    rw [stainDraw k.axial S.good_zero rfl hv, stainDraw k.axial S.good_zero rfl hu, h]
  · change S.stain 0 (V ⊓ U) = S.stain 0 V
    rw [stainDraw k.axial S.good_zero rfl (hv.inf hu), stainDraw k.axial S.good_zero rfl hv,
      Cut.val_inf, Pi.inf_apply, h, inf_idem]

variable (P)
include k in
theorem appliedFlat (hn : 0 < n)
    (hf : p.1 = 0) (hl : 0 < p.2) (hs : p.2 ≤ 1) :
    Applied P 0 p := by
  have j : jump (P := pal) (i := b) p = 0 := p.jump_flat hf
  have c : s.Can 0 p N := can_flat S.good_zero hf hl (hs.trans_lt (copies_gt hn))
  refine applied (k := k) P ⟨hl, hs, k.canvas.zero_mem, ?_, ?_⟩ c.fee
  · rw [j, add_zero]; exact k.canvas.zero_mem
  · intro i
    rw [j, add_zero, factor_zero, mul_one]
    exact hs

open scoped Matrix

theorem reverse (hn : 0 < n) (hp : Applied P X p)
    (room : k.canvas.Room (i := b) p X) (hu : U.Here s) :
    ∃ V : S.Cut, k.canvas.cut V = k.canvas.cut U ∧ P.moment X p U ≤ p.2 * S.stain Y V := by
  obtain ⟨z,hz,h⟩ := room.room
  let L := p.2⁻¹ - z ⬝ᵥ ((Y b).mat *ᵥ z)
  have hL : 1 < L := h
  let q : Spoke κ b := (0, L⁻¹)
  have hf : q.1 = 0 := rfl
  have hq := k.appliedFlat P hn hf (inv_pos.mpr (zero_lt_one.trans hL)) (inv_le_one_of_one_le₀ hL.le)
  have j : 0 + q.jump = 0 := by rw [q.jump_flat hf, add_zero]
  have fee := hq.can.fee'
  rw [j] at fee
  obtain ⟨e,ed⟩ := sweep_exists fee (N • z)
  obtain ⟨V,hv,pull⟩ := P.pull e hu
  refine ⟨V, k.cut_eq (hu.ge e.le) hv ?_, hp.reverse k.axial ?_ hv (pull hp.can.width)⟩
  · have r : e.draw 0 = s.wing (0 + q.jump) (q.src N) := by
      rw [ed 0 S.good_zero, Spoke.sweep_zero_left, j]
    rw [r, pull hq.can.width, P.split hq.can.width hq.inj (srcFlat hf) hu]
  · have r : (q.src N).sweep Y (N • z) = p.src N :=
      p.sweep_src N Y z hz L⁻¹ (inv_inv _)
    rw [ed Y hp.can.src, r]

theorem tilt : k.canvas.Tilt := by
  intro j z K T _ hK hT _ room
  change Set (Spoke κ j) at K
  change Set S.Cut at T
  obtain ⟨t,ht⟩ := Cut.exists_here_set hT
  obtain ⟨a,ha,hf⟩ := ((eventually_gt_atTop 0).and
    (hK.eventually_all.mpr fun q _ => eventualFee t 0 q)).exists
  obtain ⟨P⟩ := k.press t j a ha
  have h₀ (q) (hq : q ∈ K) := applied P (room q hq).start (hf q hq)
  have h₁ (q) (hq : q ∈ K) := applied' P (room q hq).finish (hf q hq)
  refine ⟨P.moment 0, P.moment z, ?_⟩
  constructor
  · intro q hq; rw [← zero_add (jump _)]
    exact (h₀ q hq).top k.axial
  · exact fun hq => (h₁ _ hq).top k.axial
  · intro q V hq hv; rw [← zero_add (jump _)]
    exact (h₀ q hq).lower k.axial (ht V hv)
  · exact fun hq hv => (h₁ _ hq).lower k.axial (ht _ hv)
  · intro r q hr hq v he
    obtain ⟨V,hv⟩ := k.realize (h₀ q hq) (h₁ r hr) v he
    exact ⟨V,fun U hu => hv U (ht _ hu)⟩
  · exact fun hq hv => k.reverse P ha (h₁ _ hq) (room _ hq) (ht _ hv)

end Kit

public theorem art_of_presses (c : Capacity W) (a : Axial W)
    (m : MassLaws W S.toPlot) (p : S.Presses) : Nonempty S.Art :=
  let k : Kit S := ⟨c,a,m,p⟩
  ⟨{
    toPalette := k.palette
    drop := k.drop
    tilt := k.tilt
    center_eq := fun _ _ hu => (stain_zero a hu).symm
    intercept_eq := fun _ _ hu => tint_intercept a m hu
    deriv_mass := fun _ _ hu _ => tint_straight a m hu
    ap_bead := S.ap_bead c a
  }⟩

end OAI.NumberTheory.BSD.C05.Setting
