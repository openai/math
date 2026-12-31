module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemory
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemoryAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Estimates for the memory addend (EPacket, frame)

We already have the gear bounds in `MemoryAPI`; here we combine with the reading
estimates, keeping exact linearity on the natural class.
The first section (single-tick estimates) will also be used in `Wake`.

Then we prove `FrameSpec` (accounting for exponential weights) for interior
inversion; public results `frameSpec` and `frameBand`. This includes an
anchor estimate: for large positive rates we can even bound the frame
itself from control on jumps, by the one-step recurrence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open scoped Price Tactic.Generic

-- begin internal

namespace Axle
open scoped Dominance

open Fourth.I Source ER Set

/-! ## A single tick of the memory -/

section
variable [Epoch]

/-- Samples used between stamps `i-1` and `i`. -/
def clicks [Cur] (i : ℤ) : Set (X 4) :=
  {x | ∃ t ∈ stretch i, x ∈ readSamples t}

structure Run (C : ℝ) : Prop where
  gear : Ev (Gear C)
  basic : Ev Basic
  window : Ev (printTime false ∈ Icc 0 Δ)

/-- Fee (in powers of K) for reading the tape. -/
def tax : ℝ := ((cfg.N : ℝ) + 2) * z

/-- One tick bound. -/
structure ReadOK (i : ℋ ℤ) (w : ℋ ℝ) (f : ℋ TenF) (M : ℋ (ℤ → ℝ)) : Prop where
  reg : Ev (ContinuousOn f (clicks i))
  val (x : ℋ (X 4)) : Ev (x ∈ clicks i) → K.g.Dom (f x) w
  scale : K.g.Dom (M (i-1)) w

end

theorem run : Usually (∃ C : ℝ, Run C) := by
  generic e =>
    obtain ⟨C, H⟩ := demand% gears
    obtain ⟨_, _, w⟩ := demand% ink_good
    refine ⟨C, H, (demand% supply).basic, ?_⟩
    evt [w] with w
    have h := w.window false
    exact ⟨h.1.le, h.2.le.trans (sub_le_self _ zero_le_one)⟩

variable [Epoch]

section

-- Tactic uses Ladder even for nonnegativity.

lemma tax_nn [Ladder] : 0 ≤ tax :=
  mul_nonneg (by positivity) (by price only)

variable [Ladder]

lemma tax_le : tax ≤ 1 := by
  simp only [tax, cfg]
  price only
lemma tax_band : tax ≤ 0.0001 * b := by
  simp only [tax, cfg]
  price only
lemma tax_anchor : tax ≤ 0.1 * s * p := by
  simp only [tax, cfg]
  price only
end

lemma reel_dom [Ladder] {t : ℋ ℝ} {h : ℋ TenF} {w : ℋ ℝ}
    (s : K.g.Sym ⊤ h (axle t) (fun _ => K.val ^ z) w) :
    K.g.Dom (tape (cfg.N+2) h (axle t)) (w * K.val ^ tax) := by
  apply Gauge.Dom.pi
  intro j
  refine (s.bound_iso j.val le_top).trans ?_
  have n : (j.val.length : ℝ) * z ≤ tax :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast j.property) (by price only)
  dominance only [n]

lemma package_dom {x : ℋ (Low cfg)} {y w : ℋ ℝ} (hx : K.g.Dom x w) (hy : K.g.Dom y w) :
    K.g.Dom (FVec.mk x y) w :=
  (hx.prodMk hy).clm (FVec.coords.symm.toLinearMap.toContinuousLinearMap)

variable {C : ℝ} (R : Run C)
variable {i : ℋ ℤ} {f g : ℋ TenF} {M N : ℋ (ℤ → ℝ)}

lemma at_click {t : ℋ ℝ} (ht : Ev (t ∈ stretch i))
    (c : Ev (ContinuousOn f (clicks i))) :
    Ev (ContinuousOn f (readSamples (axle t 0))) := by
  evt [ht, c] with ht c
  exact c.mono (fun _ h => ⟨t, ht, h⟩)

section
variable [IsEar]

lemma axis (t : ℋ ℝ) : Ev (axle t ∈ readZone) :=
  readZone_axis.mono fun h => h t

include R in
/-- Apply the packet reader estimate then the winder and short integral estimates. -/
lemma earn [Ladder] {w : ℋ ℝ} (h : ReadOK i w f M) :
    K.g.Dom (addDrive f M i) (w * K.val ^ tax) := by
  refine package_dom (send_dom R.gear ?_) (h.scale.trans (by dominance only [tax_nn]))
  intro t ht
  refine wind_dom R.gear (reel_dom (packetRead_sym (axis t) (at_click ht h.reg) ?_))
  intro x hx
  apply h.val
  evt [ht, hx] with ht hx
  exact ⟨t, ht, hx⟩

lemma read_reg (c : Ev (ContinuousOn f (clicks i))) {t : ℋ ℝ}
    (ht : Ev (t ∈ stretch i)) :
    Ev (CAt (↑(cfg.N+2)) (packetRead f) (axle t)) := by
  evt [packetRead_cAt (E := Ten ℝ) (cfg.N+2), axis t, at_click ht c] with a b c
  exact a b c

include R

lemma cont (c : Ev (ContinuousOn f (clicks i))) :
    Ev (ContinuousOn (torque (packetRead f)) (stretch i)) := by
  have h : Ev (∀ t ∈ stretch i, CAt (↑(cfg.N+2)) (packetRead f) (axle t)) :=
    Ev.forall_imp.mpr fun _ ht => read_reg c ht
  evt [h, R.basic, R.gear] with h A G
  exact torque_cont G A.axle_cont h

lemma drive_add (cf : Ev (ContinuousOn f (clicks i)))
    (cg : Ev (ContinuousOn g (clicks i))) :
    Ev (addDrive (f+g) (M+N) i = addDrive f M i + addDrive g N i) := by
  have h : Ev (∀ t ∈ stretch i, torque (packetRead (f+g)) t =
      torque (packetRead f) t + torque (packetRead g) t) := by
    refine Ev.forall_imp.mpr fun t ht => ?_
    evt [packetRead_add (E := Ten ℝ), axis t, at_click ht cf, at_click ht cg,
      read_reg cf ht, read_reg cg ht] with a b c d e f
    unfold torque
    rw [tape_congr (a b c d), ← map_add]
    exact congrArg _ (tape_add e f)
  evt [h, R.gear, cont R cf, cont R cg] with h G cf cg
  exact FVec.coords.injective (Prod.ext
    ((send_congr (fun _ ht => h _ ht)).trans (send_add G cf cg)) rfl)

omit R in
lemma drive_smul (cf : Ev (ContinuousOn f (clicks i))) (d : ℋ ℝ) :
    Ev (addDrive (d • f) (d • M) i = d • addDrive f M i) := by
  have h : Ev (∀ t ∈ stretch i, torque (packetRead (d • f)) t = d • torque (packetRead f) t) := by
    refine Ev.forall_imp.mpr fun t ht => ?_
    evt [packetRead_smul (E := Ten ℝ), axis t, at_click ht cf, read_reg cf ht] with a b c e
    unfold torque
    rw [tape_congr (a b c d), ← map_smul]
    exact congrArg _ (tape_clm (d • ContinuousLinearMap.id ℝ _) e)

  evt [h] with h
  exact FVec.coords.injective (Prod.ext
    ((send_congr (fun _ ht => h _ ht)).trans (send_smul d)) rfl)

end

lemma tape_shift (t : ℝ) (h : TenF) (x : X 4) :
    tape (cfg.N+2) (shift t h) x = tape (cfg.N+2) h (x + X.cons t 0) := by
  exact funext fun j => congrFun (pds_comp_add_right j.1 h _) x

include R in
lemma drive_shift [IsEar] (k : ℋ ℤ) :
    Ev (addDrive (shift (mark k) f) (fun j => M (j+k)) i = addDrive f M (i+k)) := by
  evt [R.basic, R.gear, packetRead_shift (E := Ten ℝ)] with A G S
  unfold addDrive sendTorque
  rw [show i+k-1 = i-1+k by abel]
  congr 1
  have stamp (j : ℤ) : earlyTime (j+k) = earlyTime j + mark k := by
    rw [earlyTime, earlyTime, mark_add, add_assoc]
  rw [S, stamp, stamp, ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [G.belt_shift, torque, torque,
    Basic.axle_shift (d := mark k) (A.pp.int_mul k), tape_shift, show winder (t + mark k) = winder t
    from G.wind_periodic.int_mul k t]

section

/-- Geometry of sampled points; in particular causality wrt the memory time stamp. -/
structure Heard (i : ℋ ℤ) (x : ℋ (X 4)) : Prop where
  near : nearSlot x
  wedge : Ev (x ∈ wedge 20)
  work : Ev (x ∈ work 20)
  after : Ev (x 0 ≤ earlyTime i)
  time : Ev (|x 0 - mark i| ≤ Δ+1)

end

variable {x : ℋ (X 4)}

include R in
lemma heard [IsEar] [Ladder] (hx : Ev (x ∈ clicks i)) : Heard i x := by
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp hx
  have n := readSamples_near (s := t) (x := x) (ht.mono fun a => a.2)
  refine ⟨n, ?_, nearSlot_work n, ?_, ?_⟩
  · evt [readSamples_geom, ht] with h a
    exact (h t).2 a.2
  · evt [ht] with a
    exact (sub_nonneg.mp (le_trans (by
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg K.pos.le _)) a.2.1.1)).trans a.1.2
  · evt [ht, R.window] with a w
    have d := span i
    have lo := a.2.1.1
    have hi := a.2.1.2
    have st : earlyTime i = printTime false + mark i := rfl
    have rlow := Real.rpow_nonneg K.pos.le (-z)
    have rhigh := Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le
      (by price only : -z ≤ 0)
    exact abs_le.mpr ⟨by linarith only [d, hi, st, rhigh, a.1.1, w.1],
      by linarith only [lo, st, rlow, a.1.2, w.2]⟩

/-! ## Weighted estimates -/

def jump [Cur] (u : XState) :=
  frameJump u.h u.F u.M

def Tag (γ t : ℋ ℝ) (a : ℝ) : ℋ ℝ := Real.exp (γ*t) * K.val ^ a

def Quiet (i : ℋ ℤ) (u : ℋ XState) := Ev (ContinuousOn u.h (clicks i))

/-- Input control for one weighted drive. -/
structure Input (γ : ℋ ℝ) (a : ℝ) (i : ℋ ℤ) (u : ℋ XState) : Prop where
  reg : Quiet i u
  h : ∀ x : ℋ (X 4), Ev (x ∈ clicks i) → K.g.Dom (u.h x) (Tag γ (x 0) a)
  M : K.g.Dom (u.M (i-1)) (Tag γ (mark (i-1)) a)

/-- Input and frame control for one weighted jump. -/
structure Budget (γ : ℋ ℝ) (a : ℝ) (i : ℋ ℤ) (u : ℋ XState) : Prop extends Input γ a i u where
  F : K.g.Dom (u.F i) (Tag γ (mark i) a)
  prev : K.g.Dom (u.F (i-1)) (Tag γ (mark (i-1)) a)

variable {γ γ' : ℋ ℝ} {u v : ℋ XState} {a d : ℝ}

lemma previous (i : ℋ ℤ) : Ev (|mark (i-1) - mark i| ≤ Δ+1) :=
  .all (by
    intro
    rw [mark_sub, sub_sub_cancel_left, abs_neg, mark, Int.cast_one, one_mul, abs_of_pos Δ_pos]
    exact le_add_of_nonneg_right zero_le_one)

lemma compare (w : Weight γ) {t s : ℋ ℝ} (near : Ev (|t-s| ≤ Δ+1)) :
    K.g.Dom (Tag γ t a) (Tag γ s a) := by
  refine Gauge.Dom.mul_right ?_ _
  obtain ⟨A, ha⟩ := w.bounded
  refine Gauge.Dom.of_const (C := Real.exp (A * (Δ+1))) ?_
  evt [ha, w.nonneg, near] with h g n
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    rw [← sub_le_iff_le_add, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (abs_le.mp n).2 g).trans
      (mul_le_mul_of_nonneg_right h (by linarith only [Δ_pos])))

section
variable [Ladder] [IsEar]
include R

lemma Input.drive (w : Weight γ) (h : Input γ a i u) (hd : a + tax ≤ d) :
    K.g.Dom (addDrive u.h u.M i) (Tag γ (mark i) d) := by
  have r : ReadOK i (Tag γ (mark i) a) u.h u.M :=
    ⟨h.reg, fun x hx => (h.h x hx).trans (compare w (heard R hx).time),
      h.M.trans (compare w (previous i))⟩
  refine (earn R r).trans ?_
  unfold Tag
  dominance only [hd]

lemma Budget.bound (w : Weight γ) (h : Budget γ a i u) (hd : a + tax ≤ d) :
    K.g.Dom (jump u i) (Tag γ (mark i) d) := by
  have s : K.g.Dom (Tag γ (mark i) a) (Tag γ (mark i) d) := by
    unfold Tag
    dominance only [hd, tax_nn]
  have p := (h.prev.trans (compare w (previous i))).trans s
  refine ((h.F.trans s).sub ?_).sub (Input.drive R w h.toInput hd)
  refine (p.norm.const_mul (rent C)).mono_left ?_
  evt [R.gear] with g
  exact ((carry 1).le_of_opNorm_le (rent_carry g) _).trans (le_abs_self _)

lemma nice {n : ℕ} (h : (wedS 20 γ).Band n 2 a u) : Budget γ a i u := by
  have c : Quiet i u := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    exact ((h.h.low x (heard R hx).wedge).uc.continuous).mono
      fun h => h.continuousWithinAt
  exact ⟨⟨c, fun x hx => h.h.bd x (heard R hx).wedge, h.M _ trivial⟩,
    h.F _ trivial, h.F _ trivial⟩

variable {t : ℋ ℝ}

lemma reg (h : (wedS 20 γ).Cap 2 u) : Quiet i u :=
  let ⟨_, e⟩ := h
  (nice R e).reg

omit R [IsEar] [Ladder] in
lemma before (ht : Ev (earlyTime i ≤ t)) : Ev (earlyTime (i-1) ≤ t) := by
  evt [ht] with h
  exact (sub_nonneg.mp (by rw [span i]; exact Δ_pos.le)).trans h

omit [IsEar] [Ladder] in
lemma beforeM (ht : Ev (earlyTime i ≤ t)) : Ev (scaleStamp (i-1) ≤ t) := by
  evt [R.window, ht] with w h
  refine le_trans ?_ h
  rw [scaleStamp, mark_sub, earlyTime, show mark 1 = Δ by simp [mark]]
  linarith only [w.1]

lemma vanish (h : (wedS 20 γ).Cap 2 u) (ht : Ev (earlyTime i ≤ t))
    (h0 : ((listens γ).through t).Null u) :
    Budget γ a i u := by
  refine ⟨⟨reg R h, ?_, h0.M a _ ⟨trivial, beforeM R ht⟩⟩,
    h0.F a _ ⟨trivial, ht⟩, h0.F a _ ⟨trivial, before ht⟩⟩
  intro x hx
  have k := heard R hx
  refine h0.h.bd a x ⟨⟨k.wedge, k.near⟩, ?_⟩
  evt [ht, k.after] with ht hx
  exact hx.trans ht

end

/-! ## Compatibility with addition and modulation -/

lemma quiet_smul (h : Quiet i u) (r : ℋ ℝ) : Quiet i (r • u) := by
  evt [h] with h
  exact continuousOn_const.smul h

section

variable [IsEar]
include R

lemma jump_add (hu : Quiet i u) (hv : Quiet i v) :
    Ev (jump (u+v) i = jump u i + jump v i) := by
  evt [drive_add R (M := u.M) (N := v.M) hu hv] with e
  change u.F i + v.F i - carry 1 (u.F _ + v.F _) - addDrive (u.h + v.h) (u.M + v.M) i = _
  unfold jump frameJump
  rw [e, map_add]
  abel

lemma jump_sub (hu : Quiet i u) (hv : Quiet i v) :
    Ev (jump (u-v) i = jump u i - jump v i) := by
  have c : Quiet i (u-v) := by
    evt [hu, hv] with a b
    exact a.sub b
  evt [jump_add R c hv] with h
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit R in
lemma jump_smul (hu : Quiet i u) (r : ℋ ℝ) :
    Ev (jump (r • u) i = r • jump u i) := by
  evt [drive_smul (M := u.M) hu r] with e
  change r • u.F i - carry 1 (r • u.F _) - addDrive (r • u.h) (r • u.M) i = _
  rw [jump, frameJump, e, map_smul, smul_sub, smul_sub]

lemma jump_shift (k : ℋ ℤ) :
    Ev (jump (shiftState k u) i = jump u (i+k)) := by
  evt [drive_shift R (i := i) (f := u.h) (M := u.M) k] with e
  change u.F (i+k) - carry 1 (u.F (i-1+k)) -
    addDrive (shift (mark k) u.h) (fun j => u.M (j+k)) i = _
  rw [e, sub_add_eq_add_sub]
  rfl

end

section

variable {m : ℋ (ℝ → ℝ)}

lemma mod_quiet (hm : Modulator (γ' - γ) m) (h : Quiet i u) :
    Quiet i (modState m u) := by
  obtain ⟨_, hcap⟩ := hm.cap
  have c : Ev (∀ x : X 4, ContinuousAt (fun x => m (x 0)) x) :=
    Ev.forall_iff.mpr fun x => (hcap.low x trivial).uc.continuous
  evt [c, h] with c h
  exact (continuous_iff_continuousAt.mpr c).continuousOn.smul h

/-- Modulation may be frozen at the mark with negligible error. -/
lemma tweak {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : Modulator (γ' - γ) m)
    {t : ℋ ℝ} (ht : Ev (|t - mark i| ≤ Δ+1))
    {x : ℋ E} (hx : K.g.Dom x (Tag γ t a)) :
    K.g.Dom (m t • x - m (mark i) • x) (Tag γ' t d) := by
  have h : K.g.Dom (m t - m (mark i)) (Tag (γ' - γ) t (d-a)) := by
    refine (hm.near (mark i) 1).bd (d-a) (X.cons t 0) ⟨trivial, ?_⟩
    evt [ht, K.large (Real.exp (Δ+1))] with ht k
    rw [one_mul]
    exact ht.trans ((Real.le_log_iff_exp_le K.pos).mpr k)
  simp only [← sub_smul]
  refine (h.smul hx).congr_right (.all ?_)
  intro
  unfold Tag
  rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.rpow_add K.pos]
  rw [sub_add_cancel]
  congr 2
  ring

include R in
lemma modulated [Ladder] [IsEar] (w : Weight γ') (hm : Modulator (γ' - γ) m)
    (h : (wedS 20 γ).Cap 2 u) :
    (streamV γ').Tiny (jump (modState m u) - modStream m (jump u)) := by
  intro d i _
  have s : Quiet i u := reg R h
  have c := mod_quiet hm s
  have e := quiet_smul s (m (mark i))
  obtain ⟨a, ha⟩ := h
  have b : Budget γ a i u := nice R ha
  have n : Budget γ' (d-tax) i (modState m u - m (mark i) • u) := by
    -- Small difference at all sample points and the frame and message stamps.
    have ht : Ev (|mark i - mark i| ≤ Δ+1) :=
      Ev.all (by intro; rw [sub_self, abs_zero]; linarith only [Δ_pos])
    -- Split off these bounds first to pin the arguments to tweak;
    -- expected types here are expensive defeqs.
    have p := tweak (d := d-tax) hm ht b.F
    have p' := tweak (d := d-tax) hm (previous i) b.prev
    have q := tweak (d := d-tax) hm (previous i) b.M
    refine ⟨⟨?_, ?_, q⟩, p, p'⟩
    · evt [c, e] with c e
      exact c.sub e
    · intro x hx
      have v := tweak (d := d-tax) hm (heard R hx).time (b.h x hx)
      exact v
  refine (Budget.bound R w n (sub_add_cancel d tax).le).congr ?_
  evt [jump_sub R c e, jump_smul s (m (mark i))] with sub smul
  rw [sub, smul]
  rfl

end

/-! ## Positive-rate frame estimate

For large positive exponential rates the one-step recurrence for the
stored data is a contraction. Test near a max of normalized size.
-/

section

def floorRate (C : ℝ) := 4 * rent C / Δ
def amp [Cur] (u : XState) (γ : ℝ) (i : ℤ) := ‖u.F i‖ / Real.exp (γ * mark i)
def resid [Cur] (u : XState) (i : ℤ) := u.F i - carry 1 (u.F (i-1))

omit [Epoch] in
lemma peak {P : ℤ → Prop} {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {A : ℝ} (hb : ∀ i, f i ≤ A) (hp : ∃ i, P i) :
    ∃ j, P j ∧ ∀ i, P i → f i ≤ 2 * f j := by
  let s := f '' Set.ofPred P
  have b : BddAbove s := ⟨A, by rintro _ ⟨i, _, rfl⟩; exact hb i⟩
  have n : s.Nonempty := (show (Set.ofPred P).Nonempty from hp).image _
  have k : ∀ i, P i → f i ≤ sSup s := fun i hi => le_csSup b ⟨i, hi, rfl⟩
  rcases le_or_gt (sSup s) 0 with h|h
  · obtain ⟨j, hj⟩ := hp
    exact ⟨j, hj, fun i hi => le_trans ((k i hi).trans h) (mul_nonneg (by norm_num) (hf j))⟩
  obtain ⟨_, ⟨j, hj, rfl⟩, hj'⟩ := exists_lt_of_lt_csSup n (half_lt_self h)
  exact ⟨j, hj, fun i hi => (k i hi).trans (by linarith only [hj'])⟩

lemma cap_peak (h : (wedS 20 γ).Cap 2 u) {t : ℋ ℝ} (hi : Ev (earlyTime i ≤ t)) :
    Ev (∃ j, earlyTime j ≤ t ∧ ∀ n, earlyTime n ≤ t → amp u γ n ≤ 2 * amp u γ j) := by
  obtain ⟨c, e⟩ := h
  obtain ⟨A, _, b⟩ := Gauge.Dom.uniform (x := u.F)
    (p := fun _ => True) (a := fun n => Real.exp (γ * mark n) * K.val ^ c) (fun i _ => e.F i trivial)
  evt [b, hi] with b hi
  refine peak (A := A * K.val ^ c) (fun n => div_nonneg (norm_nonneg _) (Real.exp_pos _).le) ?_
    ⟨i, hi⟩
  intro n
  have h := b.2 n trivial
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos K.pos _))] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (h.trans_eq (by ring))

lemma contract [Cur] (G : Gear C) {γ : ℝ} (high : floorRate C ≤ γ)
    {u : XState} {j : ℤ} (hp : amp u γ (j-1) ≤ 2 * amp u γ j) :
    ‖u.F j‖ ≤ 2 * ‖resid u j‖ := by
  have e : 4 * ‖carry 1‖ ≤ Real.exp (γ * Δ) :=
    calc
      _ ≤ 4 * rent C := mul_le_mul_of_nonneg_left (rent_carry G) (by norm_num)
      _ ≤ γ * Δ := (div_le_iff₀ Δ_pos).mp high
      _ ≤ _ := by linarith only [Real.add_one_le_exp (γ * Δ)]

  have h : Real.exp (γ * Δ) * ‖u.F (j-1)‖ ≤ 2 * ‖u.F j‖ := by
    unfold amp at hp
    rw [mark_sub, show mark 1 = Δ by simp [mark], mul_sub, Real.exp_sub, div_div_eq_mul_div,
      ← mul_div_assoc] at hp
    rw [mul_comm]
    exact (div_le_div_iff_of_pos_right (Real.exp_pos _)).mp hp
  have b := mul_le_mul_of_nonneg_right e (norm_nonneg (u.F (j-1)))
  unfold resid
  linarith only [norm_sub_norm_le (u.F j) (carry 1 (u.F (j-1))),
    (carry 1).le_opNorm (u.F (j-1)), b, h]

lemma normalize {f : ℋ FVec} {w : ℋ ℝ} :
    K.g.Dom f (Tag γ w a) ↔ K.g.Dom (‖f‖ / Real.exp (γ * w)) (K.val ^ a) := by
  rw [show K.g.Dom f (Tag γ w a) ↔ K.g.Dom ‖f‖ (Tag γ w a) from
    ⟨fun h => h.norm, fun h => .of_norm h⟩]
  unfold Tag
  constructor
  · intro h
    simp only [div_eq_mul_inv]
    refine (h.mul_right _).congr_right (.all ?_)
    intro
    field_simp
  · intro h
    refine (h.mul_left _).congr (.all ?_)
    intro
    field_simp

include R in
lemma anchor_step {t : ℋ ℝ} (high : Ev (floorRate C ≤ γ))
    (h : (wedS 20 γ).Cap 2 u) (force : ∀ j : ℋ ℤ, Ev (earlyTime j ≤ t) →
      K.g.Dom (resid u j) (Tag γ (mark j) a)) (hi : Ev (earlyTime i ≤ t)) :
    K.g.Dom (u.F i) (Tag γ (mark i) a) := by
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp (cap_peak h hi)
  have ht := hj.mono fun h => h.1
  have b : K.g.Dom (u.F j) (Tag γ (mark j) a) := by
    refine ((force j ht).norm.const_mul 2).mono_left ?_
    evt [hj, before ht, R.gear, high] with p t g h
    exact (contract g h (p.2 _ t)).trans (le_abs_self _)
  rw [normalize] at b ⊢
  refine (b.const_mul 2).mono_left ?_
  evt [hi, hj] with t p
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  exact (p.2 i t).trans (le_abs_self _)

include R in
lemma anchor [Ladder] [IsEar] (w : Weight γ) (high : Ev (floorRate C ≤ γ))
    (h : (wedS 20 γ).Cap 2 u) {t : ℋ ℝ}
    (tiny : ((streamV γ).stampThrough earlyTime t).Tiny (jump u))
    (hh : ((wed 20 γ).through t).Bd a u.h)
    (hm : ((streamV γ).stampThrough scaleStamp t).Bd a u.M) :
    ((streamV γ).stampThrough earlyTime t).Bd (a + 0.1 * s * p) u.F := by
  intro i hi
  refine anchor_step R high h ?_ hi.2
  intro j hj
  have k : Input γ a j u := by
    refine ⟨reg R h, fun x hx => ?_, hm _ ⟨trivial, beforeM R hj⟩⟩
    have e := heard R hx
    refine hh x ⟨e.wedge, ?_⟩
    evt [e.after, hj] with t j
    exact t.trans j
  have jmp : K.g.Dom (jump u j) (Tag γ (mark j) (a + 0.1 * s * p)) :=
    tiny _ j ⟨trivial, hj⟩
  refine (jmp.add (Input.drive R w k (by linarith only [tax_anchor]))).congr (.all ?_)
  intro
  rw [jump, frameJump, sub_add_cancel]
  rfl

end

include R in
lemma spec [Ladder] [IsEar] : FrameSpec jump where
  band := by
    intro _ w _ _ h i _
    exact Budget.bound R w (nice R (i := i) h) (add_le_add le_rfl tax_band)
  prefix_tiny := by
    intro _ w _ h _ h0 c _ hi
    exact Budget.bound R w (vanish R h hi.2 h0) (sub_add_cancel c tax).le

  add := by
    intro γ w u v hu hv c i _
    refine Gauge.Dom.zero.congr ?_
    evt [jump_add R (i := i) (reg R hu) (reg R hv)] with e
    exact (sub_eq_zero.mpr e).symm
  modulate := by
    intro _ _ _ w _ hm _ h
    exact modulated R w hm h
  shift := by
    intro u _ k c i _
    refine Gauge.Dom.zero.congr ?_
    evt [jump_shift R (u := u) (i := i) k] with e
    exact (sub_eq_zero.mpr e).symm
  anchor := by
    refine ⟨floorRate C, ?_⟩
    intro _ w high _ h _ tiny _ hh hm
    exact anchor R w high h tiny hh hm

end Axle
open Axle

-- end internal

/-- The memory-jump operator meets the frame specification for interior inversion. -/
public theorem frameSpec : Usually
    (Fourth.I.FrameSpec (fun u : XState => frameJump u.h u.F u.M)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : IsEar := demand% isEar
    obtain ⟨_, R⟩ := demand% run
    exact spec R

open Fourth.I Source ER

/-- Companion bound trading a different loss; also for low-order input. -/
public theorem frameBand : Usually
    (∀ {γ : ℋ ℝ}, Weight γ → ∀ {u : ℋ XState} {c : ℝ} {n : ℕ},
      (wedS 20 γ).Band n 2 c u →
      (streamV γ).Bd (c + 0.0001) (frameJump u.h u.F u.M)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : IsEar := demand% isEar
    obtain ⟨_, R⟩ := demand% run
    have t : tax ≤ 0.0001 := by
      simp only [tax, cfg]
      price only
    intro _ w _ _ _ h i _
    exact Budget.bound R w (nice R (i := i) h) (add_le_add le_rfl t)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
