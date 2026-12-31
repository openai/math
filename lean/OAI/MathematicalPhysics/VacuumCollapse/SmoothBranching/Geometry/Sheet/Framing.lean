module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonSolverSolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Ray arrows for graph transform

A joint input with auxiliary parameters for persistence and parameter dependence:
projective flow comparison, locator, decay hypotheses. The parameter lives on
a compact retract (`B`). The model and locators are independent of the parameter;
in pin applications no auxiliary parameter is needed. `Match` gives an input
for long-block contraction tests; `Film` adds the higher regularity input to solve.
We verify the GGT hypotheses then exhibit ordinary invariant rays through the
constructed state.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Framing

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions

open Bichar Ultra _root_.Filter _root_.Set ContinuousLinearMap GGT
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Normed

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

abbrev X (D : Type) := V 3 × D
abbrev Y := ℝ × V 3

lemma pos {x : V 3} (hx : rad x = 1) : 0 < rad x :=
  hx.symm ▸ zero_lt_one

lemma nz {x : V 3} (hx : rad x = 1) : x ≠ 0 := rad_pos_iff.mp (pos hx)

def lift (B : Retract D) : Retract (X D) where
  K := {x | rad x = 1} ×ˢ B.K
  compact := (isCompact_rad_eq 1).prod B.compact
  r x := (angle x.1, B.r x.2)
  mem _ := ⟨rad_angle _, B.mem _⟩
  fix hx := Prod.ext (angle_eq hx.1) (B.fix hx.2)
  smooth hx := ((contDiffAt_angle (nz hx.1)).comp _ contDiffAt_fst).prodMk
    ((B.smooth hx.2).comp _ contDiffAt_snd)

def point : Retract Unit where
  K := univ
  compact := isCompact_univ
  r := id
  mem _ := mem_univ _
  fix _ := rfl
  smooth _ := contDiffAt_id

/-- Radial factor for shell extension. -/
def scale (x : V 3) : ℝ := if 0 < rad x then rad x else 1

lemma scale_pos (x) : 0 < scale x := by unfold scale; split; assumption; exact zero_lt_one

lemma scale_one {x : V 3} (hx : rad x = 1) : scale x = 1 :=
  (ite_eq_left (pos hx)).trans hx

lemma cd_scale {x : V 3} (hx : rad x = 1) (k : ℕ∞ω) : ContDiffAt ℝ k scale x :=
  (contDiffAt_rad (nz hx)).congr_of_eventuallyEq
    ((continuous_rad.continuousAt.eventually (lt_mem_nhds (pos hx))).mono fun _ h => ite_eq_left h)

structure Frame (D : Type) where
  g : D → Met
  c : Corr
  loc : Sheet
  w : Sheet.Weight

def constant (D : Type) (g : Met) (c : Corr) (h : Sheet) (w : Sheet.Weight) : Frame D :=
  ⟨fun _ => g, c, h, w⟩

def output (x : X D) (e : Phase) : X D × Y :=
  ((scale x.1 • angle e.1, x.2), toState e)

namespace Frame
variable (B : Retract D) (F : Frame D)

def pc (s t : ℝ) (d : D) (e : Phase) :=
  pcRay (F.g (B.r d)) F.c s e t

def send (s t : ℝ) (z : X D × Y) : X D × Y :=
  output z.1 (F.pc B s t z.1.2 (toPhase z.1.1 z.2))

def sys : Family (X D) Y where
  G s := ⟨fun x => F.loc.state (s,x.1), fun x => F.w s x.1⟩
  A s t := ⟨fun z => (F.send B s t z).1, fun z => (F.send B s t z).2⟩

lemma total (s t : ℝ) (z) : ((F.sys B).A s t).total z = F.send B s t z := rfl

lemma send_eq (s t : ℝ) {x : X D} (hx : x ∈ (lift B).K) (z : Y) :
    ((F.sys B).A s t).total (x,z) =
      let e := pcRay (F.g x.2) F.c s (toPhase x.1 z) t
      ((angle e.1, x.2), toState e) := by
  rw [total]
  simp only [send, pc, output, B.fix hx.2, scale_one hx.1, one_smul]

lemma shell (s t) : ((F.sys B).A s t).Shell (lift B) where
  p x z := by
    simp only [sys, send, lift, pc, output, toPhase, B.fix (B.mem _), angle_angle,
      angle_smul (scale_pos _), scale_one (rad_angle _), one_smul]
  q x z := by
    simp only [sys, send, lift, pc, output, toPhase, B.fix (B.mem _), angle_angle]

structure Cycle (P : ℝ) : Prop where
  metric (d) : d ∈ B.K → Bichar.shift P (F.g d) = F.g d
  corr : F.c.shift P = F.c
  loc : F.loc.shift P = F.loc
  w : Function.Periodic F.w P

lemma periodic {P} (hp : F.Cycle B P) : (F.sys B).Periodic P := by
  refine ⟨fun s => Gauge.ext (funext fun x =>
    congrArg (fun h : Sheet => h.state (s,x.1)) hp.loc)
    (funext fun x => congrFun (hp.w s) x.1), ?_⟩
  intro s t
  have he : F.send B (s+P) (t+P) = F.send B s t := by
    funext z
    simp only [send, pc, ← pcRay_shift, hp.metric _ (B.mem _), hp.corr]
  simp only [sys, he]

end Frame

/-! ## Frozen base algebra -/

abbrev ice (D : Type) (g : Met) (h : Sheet) (w : Sheet.Weight) :=
  constant D g Corr.unit h w

def step (g : Met) (h : Sheet) (s t : ℝ) (x : X D) : X D :=
  (scale x.1 • h.step g s x.1 t, x.2)

section
variable (B : Retract D) {g : Met} {h : Sheet} {w : Sheet.Weight} {s t : ℝ}

local notation "H" => (Frame.sys B (ice D g h w))

lemma base : ((H).A s t).base ((H).G s).f = step g h s t := rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
lemma step_eq {x : X D} (hx : rad x.1 = 1) :
    step g h s t x = (h.step g s x.1 t, x.2) := by rw [step, scale_one hx, one_smul]

lemma sends (hv : h.Valid g) :
    Sends (lift B) ((H).A s t) ((H).G s).f ((H).G t).f := by
  intro x hx
  change h.state (t,(step g h s t x).1) = toState (pRay g s (h.phase s x.1) t)
  rw [step_eq hx.1, hv.invariant, hv.state_phase]

variable [RayAPI]

lemma bij (hv : h.Valid g) :
    BijOn (step g h s t) (lift B).K (lift B).K :=
  ((hv.raw.step_bijOn s t).prodMap (bijOn_id B.K)).congr
    (fun _ hx => (step_eq hx.1).symm)

lemma diff (hv : h.Valid g) {x : X D} (hx : rad x.1 = 1) :
    DifferentiableAt ℝ (step g h s t) x := by
  exact ((((cd_scale hx 1).differentiableAt one_ne_zero).comp x differentiableAt_fst).smul
    ((hv.raw.diff_step s hx t).comp x differentiableAt_fst)).prodMk differentiableAt_snd

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
lemma step_inv (hv : h.Valid g) (s t) {x : X D} (hx : 0 < rad x.1) :
    step g h t s (step g h s t x) = x := by
  have he (u : V 3) (hu : rad u = 1) :
      h.step g t (scale x.1 • u) s = h.step g t u s := by
    rw [← hv.canonical.step, angle_smul (scale_pos _), angle_eq hu]
  unfold step
  ext1
  · dsimp only
    rw [he _ (h.rad_step ..), hv.raw.step_comp, hv.raw.step_self]
    simp only [scale, ite_eq_left hx, rad_smul, rad_step, mul_one, abs_of_pos hx, rad_smul_angle]
  · rfl

lemma inv_left (hv : h.Valid g) (s t) {x : X D} (hx : x ∈ (lift B).K) :
    (fderiv ℝ (step g h t s) (step g h s t x)).comp (fderiv ℝ (step g h s t) x)
      = .id ℝ _ := by
  have hm := (bij B hv (s := s) (t := t)).mapsTo hx
  have he : step g h t s ∘ step g h s t =ᶠ[𝓝 x] _root_.id :=
    ((continuous_rad.comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (pos hx.1))).mono fun _ => step_inv hv s t
  rw [← fderiv_comp _ (diff hv hm.1) (diff hv hx.1), he.fderiv_eq, fderiv_id]

lemma inv_right (hv : h.Valid g) (s t) {x : X D} (hx : x ∈ (lift B).K) :
    (fderiv ℝ (step g h s t) x).comp (fderiv ℝ (step g h t s) (step g h s t x))
      = .id ℝ _ := by
  have him := inv_left B hv t s ((bij B hv (s := s) (t := t)).mapsTo hx)
  rwa [step_inv hv _ _ (pos hx.1)] at him

lemma inv (hv : h.Valid g) {x : X D} (hx : x ∈ (lift B).K) :
    (fderiv ℝ (step g h s t) x).IsInvertible :=
  .of_inverse (inv_right B hv _ _ hx) (inv_left B hv _ _ hx)

lemma step_proj (hv : h.Valid g) (s t) {x : X D} (hx : x ∈ (lift B).K) :
    (fderiv ℝ (step g h s t) x).comp (fderiv ℝ (lift B).r x) =
      (h.jac g s x.1 t).prodMap (fderiv ℝ B.r x.2) := by
  have ha := ((diff hv (s := s) (t := t) ((lift B).mem x).1).hasFDerivAt.comp x
    (((lift B).cd1 hx).differentiableAt one_ne_zero).hasFDerivAt)
  have he : step g h s t ∘ (lift B).r =
      Prod.map (fun y => h.step g s y t) B.r := by
    funext x
    rw [Function.comp_apply, step_eq ((lift B).mem x).1]
    exact Prod.ext (hv.canonical.step ..) rfl
  rw [(lift B).fix hx, he] at ha
  exact ha.unique ((hv.raw.diff_step s hx.1 t).hasFDerivAt.prodMap x
    ((B.cd1 hx.2).differentiableAt one_ne_zero).hasFDerivAt)

omit [RayAPI] in
lemma pm (L : V 3 →L[ℝ] V 3) (K : D →L[ℝ] D) :
    ‖L.prodMap K‖ = max ‖L‖ ‖K‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (by positivity) fun x => max_le
      ((L.le_opNorm x.1).trans (mul_le_mul (le_max_left ..) (le_max_left ..)
        (norm_nonneg _) (by positivity)))
      ((K.le_opNorm x.2).trans (mul_le_mul (le_max_right ..) (le_max_right ..)
        (norm_nonneg _) (by positivity)))
  · refine max_le (L.opNorm_le_bound (norm_nonneg _) fun x => ?_)
      (K.opNorm_le_bound (norm_nonneg _) fun x => ?_)
    · simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] using
        (show ‖L x‖ ≤ _ from (le_max_left ..).trans ((L.prodMap K).le_opNorm (x,0)))
    · simpa only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] using
        (show ‖K x‖ ≤ _ from (le_max_right ..).trans ((L.prodMap K).le_opNorm (0,x)))

omit [RayAPI] in
lemma cd (hv : h.Valid g) {x : X D} (hx : x ∈ (lift B).K) :
    ContDiffAt ℝ 1 ((H).G s).f x :=
  (hv.raw.reg_one s hx.1).comp (f := fun x : X D => (s,x.1)) x
    (contDiffAt_const.prodMk contDiffAt_fst)

lemma a (hv : h.Valid g) {x : X D} (hx : x ∈ (lift B).K)
    (hc : ContDiffAt ℝ 1 ((H).A s t).total (x, ((H).G s).f x)) :
    ((H).A s t).a (lift B) ((H).G s) x = max (h.a g s x.1 t) ‖fderiv ℝ B.r x.2‖ := by
  rw [Arrow.a, Arrow.back, Gauge.s, ← (((H).A s t).deriv (cd B hv hx) hc).1.fderiv, base,
    inverse_eq (inv_right B hv _ _ hx) (inv_left B hv _ _ hx)]
  change ‖(fderiv ℝ (step g h t s) _).comp (fderiv ℝ (lift B).r (step g h s t x))‖ = _
  rw [step_proj B hv _ _ ((bij B hv).mapsTo hx), pm, step_eq hx.1]
  rfl

lemma N (hv : h.Valid g) {x : X D} (hx : x ∈ (lift B).K)
    (hc : ContDiffAt ℝ 1 ((H).A s t).total (x, ((H).G s).f x)) :
    ((H).A s t).N ((H).G s) ((H).G t) x = h.normal g s x.1 t := by
  have hd : DifferentiableAt ℝ ((H).G t).f (((H).A s t).p (x, ((H).G s).f x)) :=
    (cd B hv ((bij B hv).mapsTo hx)).differentiableAt one_ne_zero
  have hn := ((H).A s t).dev_deriv hc hd
  have he : ((H).A s t).dev ((H).G t).f x =
      fun z => h.defect t (pRay g s (toPhase x.1 z) t) := by
    funext z
    simp only [Arrow.dev, Frame.sys, Frame.send, output, scale_one hx.1, one_smul]
    rfl
  rw [he] at hn
  exact hn.fderiv.symm

end

/-! ## Frozen score -/

def nscore (g : Met) (h : Sheet) : Score := fun s x t => ‖h.normal g s x t‖

def Pass (σ : ℝ) (g : Met) (h : Sheet) (f : Score) : Prop :=
  h.Factor g f ∧ Decay σ (nscore g h * f)

section
variable {σ : ℝ} {g : Met} {h : Sheet}

lemma Pass.sup {f k : Score} (hf : Pass σ g h f) (hk : Pass σ g h k) :
    Pass σ g h (f ⊔ k) :=
  ⟨hf.1.sup hk.1, hf.2.mul_sup hk.2 (fun _ _ _ _ => norm_nonneg _)⟩

lemma Pass.const (hf : Pass σ g h 1) {C : ℝ} (hc : 1 ≤ C) :
    Pass σ g h (fun _ _ _ => C) := by
  have hc' := lt_of_lt_of_le zero_lt_one hc
  have hd := hf.2
  rw [mul_one] at hd
  exact ⟨⟨fun _ _ _ _ => hc'.le, fun _ _ _ _ _ =>
      le_mul_of_one_le_left hc'.le hc⟩, hd.scale hc'⟩

variable [QuotientAPI] (hσ : |σ| = 1) (hv : h.Valid g)
  {P : ℝ} (hp : h.Periodic g P)
include hσ hv hp

lemma pass {f : Score} (hf : h.Tame g f)
    (ha : Decay σ (h.m g * f)) (hb : Decay σ (h.m g * h.a g * f)) :
    Pass σ g h f :=
  ⟨hf.toFactor, decay_normal hv hp hσ hf.toFactor hf.short ha hb⟩

variable [RayAPI] {n : ℕ}

lemma pass_power
    (hd : ∀ i, 0 < i → i ≤ n+1 → Decay σ (h.m g * h.a g ^ i))
    (hn : 0 < n) : Pass σ g h (h.a g ⊔ h.a g ^ n) := by
  have hh i (hi : 0 < i) (hi' : i ≤ n) : Pass σ g h (h.a g ^ i) :=
    pass hσ hv hp ((hv.raw.tame_a hp).pow _) (hd i hi (by omega)) (by
      rw [mul_assoc, ← pow_succ']
      exact hd _ (by omega) (by omega))
  have hone := hh 1 (by decide) hn
  rw [pow_one] at hone
  exact hone.sup (hh n hn le_rfl)

end

def shape (n : ℕ) (g : Met) (h : Sheet) (w : Weight) (C : ℝ) : Score :=
  fun s x t => max (w s x / w t (h.step g s x t))
    (Arrow.powers n (max (h.a g s x t) C))

lemma powers_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    Arrow.powers n (max a b) = max (Arrow.powers n a) (Arrow.powers n b) := by
  unfold Arrow.powers
  split
  · rw [max_self]
  rcases le_total a b with h|h
  · rw [max_eq_right h, max_eq_right (max_le_max h (pow_le_pow_left₀ ha h _))]
  · rw [max_eq_left h, max_eq_left (max_le_max h (pow_le_pow_left₀ hb h _))]

def Rate (B : Retract D) (n : ℕ) (σ : ℝ) (g : Met) (h : Sheet) (w : Weight) : Prop :=
  ∀ d ∈ B.K, Pass σ g h (shape n g h w ‖fderiv ℝ B.r d‖)

section
variable {σ : ℝ} {g : Met} {h : Sheet} [RayAPI] [QuotientAPI]
  (hσ : |σ| = 1) (hv : h.Valid g) {P : ℝ} (hp : h.Periodic g P) {n : ℕ}
include hσ hv hp

lemma strict (B : Retract D) (hs : h.Strict g σ (n+1)) :
    Rate B n σ g h 1 := by
  intro d _
  set C := ‖fderiv ℝ B.r d‖
  have hone : Pass σ g h 1 := pass hσ hv hp tame_one
    (by rw [mul_one]; exact hs.decay_m)
    (by simpa only [pow_one, mul_one] using hs 1 (by omega))
  by_cases hn : n = 0
  · rwa [show shape n g h 1 C = 1 by funext s x t; simp [shape, Arrow.powers, hn]]
  have he : shape n g h 1 C =
      (fun _ _ _ => max 1 (Arrow.powers n C)) ⊔ (h.a g ⊔ h.a g ^ n) := by
    funext s x t
    rw [shape, max_comm (h.a ..) C, powers_max (norm_nonneg _) (h.a_nonneg ..)]
    simp only [Pi.one_apply, div_one, Arrow.powers, ite_eq_right hn]
    rw [← max_assoc]
    rfl
  rw [he]
  exact (hone.const (le_max_left ..)).sup (pass_power hσ hv hp (fun i _ => hs i) (by omega))

lemma pin {q : ℝ → V 3} (hs : h.PinRates g σ (n+1) q) (hn : 0 < n) :
    Rate point n σ g h (pinWeight q) := by
  intro d _
  rw [show fderiv ℝ point.r d = 0 from Subsingleton.elim .., norm_zero]
  have he : shape n g h (pinWeight q) 0 = h.wRatio g q ⊔ (h.a g ⊔ h.a g ^ n) := by
    funext s x t
    rw [shape, max_eq_left (h.a_nonneg ..), Arrow.powers, ite_eq_right hn.ne']
    rfl
  rw [he]
  exact (pass hσ hv hp (hv.raw.tame_wRatio hp hs.orbit) hs.weight hs.weightInv).sup
    (pass_power hσ hv hp hs.positive hn)

end

section
variable {B : Retract D} {g : Met} {h : Sheet} {w : Weight}
  [RayAPI] {n : ℕ} {σ : ℝ} (hv : h.Valid g)

local notation "H" => (Frame.sys B (ice D g h w))

variable (hc : ∀ s t, ∀ x ∈ (lift B).K,
  ContDiffAt ℝ 1 ((Frame.sys B (ice D g h w)).A s t).total (x, h.state (s,x.1)))
include hv hc

lemma score (s t : ℝ) {x} (hx : x ∈ (lift B).K) :
    (H).score (lift B) n s x t =
      (nscore g h * shape n g h w ‖fderiv ℝ B.r x.2‖) s x.1 t := by
  rw [Family.score, Arrow.score, Arrow.factor, Arrow.ratio, N B hv hx (hc _ _ _ hx),
    a B hv hx (hc _ _ _ hx), base, step_eq hx.1]
  rfl

lemma chains (hr : Rate B n σ g h w) :
    DC.Chains (fun _ x => x ∈ (lift B).K) ((H).score (lift B) n) where
  nonneg s x t hx := by
    rw [score hv hc s t hx]
    exact (hv.raw.factor_normal.mul (hr _ hx.2).1).nonneg _ _ _ hx.1
  submul s x t hx u := by
    have hy : (h.step g s x.1 u, x.2) ∈ (lift B).K := ⟨h.rad_step .., hx.2⟩
    refine ⟨_, hy, ?_⟩
    rw [score hv hc s t hx, score hv hc s u hx, score hv hc u t hy]
    exact (hv.raw.factor_normal.mul (hr _ hx.2).1).submul _ _ _ hx.1 u

lemma block (hr : Rate B n σ g h w) (hσ : |σ| = 1) (x) (hx : x ∈ (lift B).K) :
    ∃ d, 1 ≤ σ*d ∧ (H).score (lift B) n 0 x d < 1/2 := by
  obtain ⟨T,hT⟩ := (hr _ hx.2).2 (1/4) (by norm_num)
  let d := σ * max 1 T
  have he : σ * d = max 1 T := by rw [← mul_assoc, ← abs_mul_self σ, abs_mul, hσ, one_mul, one_mul]
  refine ⟨d, he.ge.trans' (le_max_left ..), ?_⟩
  rw [score hv hc 0 d hx]
  exact (hT _ _ _ hx.1 (by rw [sub_zero, he]; exact le_max_right ..)).trans_lt (by norm_num)

end

/-! ## Rays through corrections -/

def pack (c : Corr) (s : ℝ) (e : Phase) := normed (c.dress s e)
def peel (c : Corr) := pack c.symm

def endpoint (g : Met) (c : Corr) (s t : ℝ) (e : Phase) :=
  pRay g s (peel c s e) t

structure Trip (g : Met) (c : Corr) (s t : ℝ) (e : Phase) : Prop where
  lives : Lives g s (peel c s e) t
  start : c.Fiber (tx s e.1)
  finish : c.Fiber (tx t (endpoint g c s t e).1)

section
variable {g : Met} {c : Corr} {s t : ℝ} {e : Phase}

lemma pack_unit (hf : c.Fiber (tx s e.1)) (he : e.2 ≠ 0) :
    rad (pack c s e).2 = 1 := rad_normed (hf.dress_ne he)

lemma pack_normed (hf : c.Fiber (tx s e.1)) : pack c s (normed e) = pack c s e :=
  hf.dress_normed

lemma pack_peel (hf : c.Fiber (tx s e.1)) : pack c s (peel c s e) = normed e := by
  rw [show peel c s e = normed (c.undress s e) from rfl, pack_normed (e := c.undress s e) hf]
  exact congrArg normed hf.dress_undress

lemma peel_pack (hf : c.Fiber (tx s e.1)) : peel c s (pack c s e) = normed e :=
  pack_peel hf.symm

lemma endpoint_eq : endpoint g c s t e = pRay g s (c.undress s e) t :=
  pRay_normed ..

lemma pc_eq (hf : c.Fiber (tx t (endpoint g c s t e).1)) :
    pcRay g c s e t = pack c t (endpoint g c s t e) := by
  rw [endpoint_eq] at *
  exact (pack_normed (e := ray g s (c.undress s e) t) hf).symm

namespace Trip
variable (ht : Trip g c s t e)
include ht

lemma pc : pcRay g c s e t = pack c t (endpoint g c s t e) :=
  pc_eq ht.finish

lemma rad_pc : rad (pcRay g c s e t).2 = 1 := by
  rw [ht.pc]
  exact pack_unit ht.finish (nz ht.lives.rad_pRay)

lemma peel_pc : peel c t (pcRay g c s e t) = endpoint g c s t e := by
  rw [ht.pc, peel_pack ht.finish]
  exact normed_eq ht.lives.rad_pRay

lemma comp {u} (hu : Trip g c s u e) :
    pcRay g c t (pcRay g c s e t) u = pcRay g c s e u := by
  have he : endpoint g c t u (pcRay g c s e t) = endpoint g c s u e := by
    rw [endpoint, ht.peel_pc]
    exact ht.lives.p_comp hu.lives
  rw [hu.pc, pc_eq (by rw [he]; exact hu.finish), he]

end Trip

lemma Trip.unpack (ht : Trip g c s t (pack c s e)) :
    Lives g s e t ∧ pcRay g c s (pack c s e) t = pack c t (pRay g s e t) := by
  have he := peel_pack (e := e) ht.start
  refine ⟨lives_normed.mp (by rw [← he]; exact ht.lives), ?_⟩
  rw [ht.pc, endpoint, he, pRay_normed]

end

lemma phase_back (e : Phase) : toPhase (angle e.1) (toState e) = e :=
  Prod.ext (by simp [toPhase,toState]) rfl

lemma Frame.comp (B : Retract D) (F : Frame D) {x} (hx : x ∈ (lift B).K)
    {s t u z} (ht : Trip (F.g x.2) F.c s t (toPhase x.1 z))
    (hu : Trip (F.g x.2) F.c s u (toPhase x.1 z)) :
    (F.sys B).Comp s t u (x,z) := by
  unfold Family.Comp
  rw [F.send_eq B s t hx, F.send_eq B s u hx]
  simp only
  rw [F.send_eq B t u (x := (angle _, x.2)) ⟨rad_angle _, hx.2⟩]
  simp only [phase_back, ht.comp hu]

/-! ## Input for a comparison to one model -/

abbrev PCInput (D : Type) := D × ℝ × Phase × ℝ

def Frame.centered (B : Retract D) (F : Frame D) (a : ℝ)
    (v : PCInput D) : Phase :=
  F.pc B (v.2.1+a) (v.2.2.2+a) v.1 v.2.2.1

def Frame.Tends (B : Retract D) (m : ℕ∞ω)
    (F : Hy (Frame D)) (τ : Hy ℝ) (g : Met) (h : Sheet) : Prop :=
  ∀ s x, rad x = 1 → ∀ t, ∀ d ∈ B.K,
    TendsCAt m uf (fun _ => F.centered B τ) (fun v => inputs (pRay g) v.2)
      (d, s, h.phase s x, t)

structure Frame.Pin (F : Frame D) (e : ℝ → Phase) : Prop where
  w : F.w = pinWeight (markDir e)
  marked : Marked (F.g 0) e
  loc (s) : F.loc.state (s, markDir e s) = toState (pack F.c s (e s))

def Frame.Cases (n : ℕ) (F : Hy (Frame D)) (τ : Hy ℝ)
    (g : Met) (h : Sheet) (w : Weight) : Prop :=
  (Ev (F.w = 1) ∧ w = 1) ∨
    Subsingleton D ∧ 0 < n ∧ ∃ (e : Hy (ℝ → Phase)) (q : ℝ → V 3),
      Ev (F.Pin e) ∧ w = pinWeight q ∧ h.Orbit g q ∧ Follows (markDir e) τ q

variable {B : Retract D} {n : ℕ} {σ : ℝ} {high : Prop}
  {F : Hy (Frame D)} {τ : Hy ℝ} {g : Met} {h : Sheet} {w : Weight}

section
variable (B n σ high F τ g h w)

structure Match : Prop where
  sign : |σ| = 1
  valid : h.Valid g
  can : Ev F.loc.Canonical
  loc : Locates F.loc τ h
  cases : Frame.Cases n F τ g h w
  rate : Rate B n σ g h w
  tends : Frame.Tends B 1 F τ g h
  trip {s t : Hy ℝ} {s₀ t₀ : ℝ} {x₀ : V 3} {e : Hy Phase} {d : Hy D} {d₀ : D} :
    Near (𝓝 s₀) s → Near (𝓝 t₀) t →
    rad x₀ = 1 → Near (𝓝 (h.phase s₀ x₀)) e → d₀ ∈ B.K → Near (𝓝 d₀) d →
    Ev (Trip (F.g (B.r d)) F.c (s+τ) (t+τ) e)

def Frame.EvCd : Prop :=
  ∀ s x, rad x = 1 → ∀ t, ∀ d ∈ B.K,
    ∀ v : Hy (PCInput D), Near (𝓝 (d,s,h.phase s x,t)) v →
      Ev (ContDiffAt ℝ n (F.centered B τ) v)

structure Film : Prop extends Match B n σ F τ g h w where
  higher : high → Frame.Tends B n F τ g h
  evCd : Frame.EvCd B n F τ h

end

abbrev Inp (D : Type) := Family.Input (X D) Y

def input (v : Inp D) : PCInput D :=
  (v.2.1.2, v.1.1, toPhase v.2.1.1 v.2.2, v.1.2)

lemma cd_input (v : Inp D) (hx : rad v.2.1.1 = 1) (m) :
    ContDiffAt ℝ m input v :=
  contDiffAt_snd.fst.snd.prodMk (contDiffAt_fst.fst.prodMk
    (((cd_toPhase hx v.2.2).comp (f := fun v : Inp D => (v.2.1.1,v.2.2)) v
      (contDiffAt_snd.fst.fst.prodMk contDiffAt_snd.snd)).prodMk contDiffAt_fst.snd))

lemma cd_output (x : X D) (e : Phase) (hx : rad x.1 = 1) (he : e.1 ≠ 0) (m) :
    ContDiffAt ℝ m (Function.uncurry output) (x,e) :=
  ((((cd_scale hx _).comp (x,e) (f := fun v => v.1.1) contDiffAt_fst.fst).smul
    ((contDiffAt_angle he).comp (x,e) (f := fun v => v.2.1) contDiffAt_snd.fst)).prodMk
    contDiffAt_fst.snd).prodMk ((cd_toState he).comp (x,e) contDiffAt_snd)

local notation "H" => (Frame.sys B (ice D g h w))

lemma Frame.Tends.evCd (ht : Frame.Tends B n F τ g h) : Frame.EvCd B n F τ h :=
  fun s x hx t d hd _ hn => (ht s x hx t d hd).cdnear hn

namespace Match
variable (hm : Match B n σ F τ g h w)
include hm

lemma ne (s t x) : (pRay g s (h.phase s x) t).1 ≠ 0 := by
  rw [hm.valid.invariant]
  exact hm.valid.raw.phase_ne _ _

lemma centered {m} (ht : Frame.Tends B m F τ g h)
    (s t) (x) (hx : x ∈ (lift B).K) :
    TendsCAt m uf (fun _ => (F.sys B).centered τ) (H).total
      ((s,t), x, h.state (s,x.1)) := by
  let v : Inp D := ((s,t), x, h.state (s,x.1))
  have hi := (cd_input v hx.1 m).tendsCAt.andThen (ht s x.1 hx.1 t x.2 hx.2)
  exact (tendsCAt_id.snd.fst.prodMk hi).andThen (cd_output x _ hx.1 (hm.ne s t x.1) m).tendsCAt

variable {s t : Hy ℝ} {s₀ t₀ : ℝ}

lemma legTends (ns : Near (𝓝 s₀) s) (nt : Near (𝓝 t₀) t) {x} (hx : x ∈ (lift B).K) :
    TendsCAt 1 uf (fun _ => ((F.sys B).A (s+τ) (t+τ)).total) ((H).A s₀ t₀).total
      (x, h.state (s₀,x.1)) :=
  ((tendsCAt_const (ns.tendsto.prodMk_nhds nt.tendsto)).prodMk tendsCAt_id).andThen
    (hm.centered hm.tends s₀ t₀ x hx)

lemma cd (s₁ t₁) (x) (hx : x ∈ (lift B).K) :
    ContDiffAt ℝ 1 ((H).A s₁ t₁).total (x, h.state (s₁,x.1)) :=
  (hm.legTends tendsto_const_nhds tendsto_const_nhds hx).contDiffAt

lemma slice (ns : Near (𝓝 s₀) s) :
    Slice (lift B) ((F.sys B).G (s+τ)) ((H).G s₀) where
  canon := hm.can.mono fun hc x => hc _ x.1
  canon₀ x := hm.valid.canonical _ x.1
  tends {x} hx := tendsCAt_id.fst.andThen (hm.loc s₀ s ns x.1 hx.1)

lemma voyage {x} {z : Hy (X D × Y)} (ns : Near (𝓝 s₀) s) (nt : Near (𝓝 t₀) t)
    (hx : x ∈ (lift B).K) (nz : Near (𝓝 (x,h.state (s₀,x.1))) z)
    (hz : Ev (z.1 ∈ (lift B).K)) :
    Ev (Trip (F.g z.1.2) F.c (s+τ) (t+τ) (toPhase z.1.1 z.2)) := by
  have np : Near (𝓝 (h.phase s₀ x.1)) (toPhase z.1.1 z.2) :=
    (cd_toPhase (k := 1) hx.1 _).continuousAt.tendsto.comp
      (nz.fst.fst.tendsto.prodMk_nhds nz.snd.tendsto)
  filter_upwards [hz,hm.trip ns nt hx.1 np hx.2 nz.fst.snd] with i hz ht
  rwa [B.fix hz.2] at ht

lemma leg [RayAPI] (ns : Near (𝓝 s₀) s) (nt : Near (𝓝 t₀) t) :
    Leg (lift B) n ((F.sys B).G (s+τ)) ((F.sys B).G (t+τ)) ((F.sys B).A (s+τ) (t+τ))
      ((H).G s₀) ((H).G t₀) ((H).A s₀ t₀) where
  start := hm.slice ns
  finish := hm.slice nt
  tends := hm.legTends ns nt
  shell := Ev.of_forall fun {_} => F.shell B _ _
  shell₀ := Frame.shell ..
  sends := sends B hm.valid
  bij := bij B hm.valid
  inv hx := Framing.inv B hm.valid hx
  cases := by
    rcases hm.cases with ⟨he,rfl⟩|⟨hs,hn,e,q,he,rfl,hq,hf⟩
    · have hp (u : Hy ℝ) : Ev ((F.sys B).G u).Plain :=
        he.mono fun he x => congrFun (congrFun he _) x.1
      exact .inl ⟨⟨hp _, fun _ => rfl⟩, hp _, fun _ => rfl⟩
    right
    let HH := (ice D g h (pinWeight q)).sys B
    have hz : (0 : D) ∈ B.K := (Subsingleton.elim (B.r 0) 0) ▸ B.mem 0
    have hd (x : X D) y : dist x (y,0) = dist x.1 y := by
      rw [Prod.dist_eq]
      change max (dist x.1 y) (dist x.2 0) = _
      rw [Subsingleton.elim x.2 0, dist_self, max_eq_left dist_nonneg]
    have hp {u : Hy ℝ} {u₀} (nu : Near (𝓝 u₀) u) :
        Pins (lift B) ((F.sys B).G (u+τ)) (HH.G u₀) (markDir e (u+τ),0) (q u₀,0) :=
      ⟨he.mono fun he => ⟨⟨rad_angle _,hz⟩, fun x =>
          (congrFun (congrFun he.w _) x.1).trans (hd x _).symm⟩,
        ⟨⟨hq.rad _,hz⟩, fun x => (hd x _).symm⟩,
        (hf _ _ nu).tendsto.prodMk_nhds tendsto_const_nhds⟩
    have ps := hp ns
    refine ⟨_,_,_,_,ps,hp nt,hn,?_,?_⟩
    · have nv := (hm.slice ns).tends ps.pin₀.mem
      have ntp := hm.voyage ns nt ps.pin₀.mem
        (ps.near.tendsto.prodMk_nhds (nv.uf_near ps.near).tendsto)
        (ps.pin.mono fun h => h.mem)
      filter_upwards [he, ntp] with i he ht
      have hx : (markDir e (s+τ), 0) ∈ (lift B).K := ⟨rad_angle _,hz⟩
      rw [F.send_eq B _ _ hx]
      have hb (u) : toPhase (markDir e u) (toState (pack F.c u (e u))) = _ :=
        phase_back (pack F.c u (e u))
      simp only [Frame.sys, he.loc, hb] at ht ⊢
      rw [ht.unpack.2, (he.marked _ _).2]
      rfl
    · rw [base, step_eq (hq.rad _), hq.step]

lemma scene [RayAPI] :
    Scene (lift B) n σ (F.sys B) τ H :=
  ⟨hm.leg, chains hm.valid hm.cd hm.rate, block hm.valid hm.cd hm.rate hm.sign⟩

end Match

lemma cd_absolute {R : Family (X D) Y} {s t a : ℝ} {z : X D × Y}
    (hc : ContDiffAt ℝ n (R.centered a) ((s,t),z)) :
    ContDiffAt ℝ n R.total ((s+a,t+a),z) := by
  let r (v : Inp D) : Inp D := ((v.1.1-a,v.1.2-a),v.2)
  have he : R.total = R.centered a ∘ r := by
    funext v
    simp only [Family.total, Function.comp_apply, r, Family.centered, sub_add_cancel]
  rw [he]
  apply ContDiffAt.comp
  · simpa only [r, add_sub_cancel_right] using hc
  · exact ((contDiffAt_fst.fst.sub contDiffAt_const).prodMk
      (contDiffAt_fst.snd.sub contDiffAt_const)).prodMk contDiffAt_snd

lemma Film.world [RayAPI] (hm : Film B n σ high F τ g h w) :
    GGT.World (lift B) n σ high (F.sys B) τ H where
  toScene := hm.scene
  tends ho := hm.centered (by
    rcases ho with rfl|⟨hh,rfl⟩
    · exact hm.tends
    · exact hm.higher hh)
  comp ns nt nu hx nz hz := by
    filter_upwards [hz, hm.voyage ns nt hx nz hz, hm.voyage ns nu hx nz hz] with i hz ht hu
    exact F.comp B hz ht hu
  cd {s t s₀ t₀ z x} ns nt hx nz := by
    let v := ((s₀,t₀),x,h.state (s₀,x.1))
    have nv : Near (𝓝 v) ((s,t),z) :=
      (ns.tendsto.prodMk_nhds nt.tendsto).prodMk_nhds nz.tendsto
    have hi := cd_input v hx.1 n
    have ni := hi.continuousAt.tendsto.comp nv.tendsto
    have ne := (hm.tends s₀ x.1 hx.1 t₀ x.2 hx.2).uf_near ni
    have ho := cd_output x _ hx.1 (hm.ne s₀ t₀ x.1) n
    filter_upwards [hi.tendsCAt.cdnear nv, hm.evCd s₀ x.1 hx.1 t₀ x.2 hx.2 _ ni,
      ho.tendsCAt.cdnear (nz.fst.tendsto.prodMk_nhds ne.tendsto)] with i hi hc ho
    have hj : ContDiffAt ℝ n (fun v => F.centered B τ (input v)) ((s,t),z) :=
      hc.comp (f := input) ((s,t),z) hi
    exact cd_absolute (ho.comp (f := fun v : Inp D =>
      (v.2.1,F.centered B τ (input v))) ((s,t),z) (contDiffAt_snd.fst.prodMk hj))

/-! ## Solving with these inputs -/

def Connect (g : Met) (h : Sheet) (s t : ℝ) : Prop :=
  ∀ x, rad x = 1 → Lives g s (h.phase s x) t ∧
    ∃ y, rad y = 1 ∧ pRay g s (h.phase s x) t = h.phase t y

lemma Connect.trans {s t u} (hst : Connect g h s t) (htu : Connect g h t u) :
    Connect g h s u := by
  intro x hx
  obtain ⟨hl,y,hy,he⟩ := hst x hx
  obtain ⟨hu,z,hz,he'⟩ := htu y hy
  rw [← he] at hu he'
  have hu := hl.p_iff.mp hu
  exact ⟨hu,z,hz,(hl.p_comp hu).symm.trans he'⟩

lemma connect_all {W : Set ℝ} (hw : ∃ a, W ∈ 𝓝 a)
    (hc : ∀ s t, t-s ∈ W → Connect g h s t ∧ Connect g h t s)
    (s t : ℝ) : Connect g h s t := by
  refine (isPreconnected_univ.induction₂ (fun s t => Connect g h s t ∧ Connect g h t s)
    ?_ (fun _ _ _ _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩)
    (fun _ _ _ _ => And.symm) (mem_univ s) (mem_univ t)).1
  intro x _
  obtain ⟨a,ha⟩ := target hw x
  have hx := mem_of_mem_nhds ha
  have hc' := hc a x hx
  rw [nhdsWithin_univ]
  filter_upwards [ha] with y hy
  exact ⟨hc'.2.trans (hc a y hy).1,(hc a y hy).2.trans hc'.1⟩

structure Voyage (g : Met) (h : Sheet) : Prop where
  can : h.Canonical
  pos (s x) : 0 < h.r s x
  unit (s x) : rad (h.p s x) = 1
  connect (s t) : Connect g h s t

namespace Voyage
variable (hv : Voyage g h)
include hv

lemma lives (s x t) : Lives g s (h.phase s x) t := by
  rw [← hv.can.phase]
  exact (hv.connect s t _ (rad_angle _)).1

lemma angle_phase (s x) : angle (h.phase s x).1 = angle x := by
  rw [phase_fst, angle_smul (hv.pos ..), angle_angle]

lemma invariant (s x t) : pRay g s (h.phase s x) t = h.phase t (h.step g s x t) := by
  unfold Sheet.step
  obtain ⟨y, _, he⟩ := (hv.connect s t (angle x) (rad_angle _)).2
  rw [hv.can.phase] at he
  rw [he, hv.angle_phase, hv.can.phase]

end Voyage

abbrev Sol (D : Type) := ℝ → X D → Y

def sheet (U : Sol D) (d : D) : Sheet :=
  ⟨fun v => U v.1 (v.2,d)⟩

def undo (C : Frame D) (U : Sol D) (d : D) :=
  (sheet U d).corrected C.c.symm

structure Realized (B : Retract D) (C : Frame D) (U : Sol D) : Prop where
  voyage {d} : d ∈ B.K → Voyage (C.g d) (undo C U d)
  redo {d} : d ∈ B.K → (undo C U d).corrected C.c = sheet U d
  fiber {d} : d ∈ B.K → ∀ s x, C.c.Fiber ((undo C U d).pt s x)

structure Whole (B : Retract D) (k : ℕ) (C : Frame D) (W : Set ℝ) (P : ℝ)
    (U : Sol D) : Prop extends Invariant (lift B) k (C.sys B) W P U where
  pos (s) : ∀ x ∈ (lift B).K, 0 < (U s x).1
  trip {s t} : t-s ∈ W → ∀ x ∈ (lift B).K, Trip (C.g x.2) C.c s t (toPhase x.1 (U s x))

structure Arc (C : Frame D) (U : Sol D) (d : D) (s t : ℝ) (x y : V 3) : Prop where
  x_mem : rad x = 1
  y_mem : rad y = 1
  unit : rad ((sheet U d).p t y) = 1
  fiber : C.c.Fiber ((undo C U d).pt t y)
  lives : Lives (C.g d) s ((undo C U d).phase s x) t
  prop : pRay (C.g d) s ((undo C U d).phase s x) t = (undo C U d).phase t y

namespace Whole
variable {k : ℕ} {C : Frame D} {W : Set ℝ} {P : ℝ} {U : Sol D}
  (hu : Whole B k C W P U)
include hu

lemma can {d} (hd : d ∈ B.K) : (sheet U d).Canonical := fun s x => by
  simpa only [lift, sheet, B.fix hd] using hu.canon s (x,d)

lemma out {s t} (ht : t-s ∈ W) {x} (hx : x ∈ (lift B).K) :
    ∃ y, Arc C U x.2 s t x.1 y ∧ ((C.sys B).A s t).base (U s) x = (y,x.2) := by
  let e := toPhase x.1 (U s x)
  let p := pcRay (C.g x.2) C.c s e t
  let y := angle p.1
  have ha := C.send_eq B s t hx (U s x)
  have hs := hu.sends ht x
  have hb : ((C.sys B).A s t).base (U s) x = (y,x.2) := congrArg Prod.fst ha
  rw [hb] at hs
  have hq : U t (y,x.2) = toState p := hs.trans (congrArg Prod.snd ha)
  have hp : (sheet U x.2).phase t y = p := by
    change toPhase y (U t (y,x.2)) = p
    rw [hq]
    exact phase_back p
  have hl := hu.trip ht _ hx
  have ho : (undo C U x.2).phase t y = endpoint (C.g x.2) C.c s t e := by
    rw [undo, corrected_phase, hp]
    exact hl.peel_pc
  refine ⟨y,⟨hx.1, rad_angle _,?_,?_,hl.lives,ho.symm⟩,hb⟩
  · rw [← phase_snd, hp]
    exact hl.rad_pc
  · rw [pt,ho]
    exact hl.finish

lemma incoming {s t} (ht : t-s ∈ W) {d} (hd : d ∈ B.K) {y} (hy : rad y = 1) :
    ∃ x, Arc C U d s t x y := by
  obtain ⟨x,hx,he⟩ := (hu.bij ht).surjOn (show (y,d) ∈ (lift B).K from ⟨hy,hd⟩)
  obtain ⟨z,hz,hxz⟩ := hu.out ht hx
  rw [hxz] at he
  cases he
  exact ⟨_,hz⟩

variable (hw : ∃ a, W ∈ 𝓝 a)
include hw

lemma connect {d} (hd : d ∈ B.K) (s t) :
    Connect (C.g d) (undo C U d) s t := by
  refine connect_all hw (fun s t ht => ⟨?_,?_⟩) s t
  · intro x hx
    obtain ⟨y,ha,-⟩ := hu.out ht (x := (x,d)) ⟨hx,hd⟩
    exact ⟨ha.lives, y, ha.y_mem, ha.prop⟩
  · intro y hy
    obtain ⟨x,ha⟩ := hu.incoming ht hd hy
    rw [← ha.prop]
    exact ⟨ha.lives.p_rev, x, ha.x_mem, ha.lives.p_back.trans (normed_normed _)⟩

lemma pointwise {d} (hd : d ∈ B.K) (t y) :
    0 < (sheet U d).r t y ∧ rad ((sheet U d).p t y) = 1 ∧
      C.c.Fiber ((undo C U d).pt t y) := by
  obtain ⟨s,hs⟩ := target hw t
  have ht := mem_of_mem_nhds hs
  obtain ⟨x,ha⟩ := hu.incoming (s := s) (t := t) ht hd (rad_angle y)
  rw [r, p, ← hu.can hd t y, pt, undo, ← ((hu.can hd).corrected C.c.symm).phase]
  exact ⟨hu.pos t (angle y,d) ⟨rad_angle _,hd⟩,ha.unit,ha.fiber⟩

lemma realized : Realized B C U where
  voyage {d} hd := {
    can := (hu.can hd).corrected _
    pos s x := (hu.pointwise hw hd s x).1
    unit s x := by
      obtain ⟨-,he,hf⟩ := hu.pointwise hw hd s x
      exact pack_unit (e := (sheet U d).phase s x) hf.symm (nz he)
    connect := hu.connect hw hd
  }
  redo {d} hd := Sheet.ext (by
    funext ⟨s,x⟩
    obtain ⟨-,he,hf⟩ := hu.pointwise hw hd s x
    exact Prod.ext rfl (congrArg (fun e : Phase => e.2)
      ((pack_peel (e := (sheet U d).phase s x) hf).trans (normed_eq he))))
  fiber hd s x := (hu.pointwise hw hd s x).2.2

end Whole

section
open Ultra.Extensions
variable {P : Hy ℝ}

section
variable (B n σ high F P)

structure Projection : Prop where
  sign : |σ| = 1
  cycle : Ev (F.Cycle B P)
  steady : Ev (0 < P ∨ high)
  all (τ : Hy ℝ) : ∃ g h w, Film B n σ high F τ g h w

/-- Solution output. -/
structure Result (U : Hy (Sol D)) : Prop where
  realized : Ev (Realized B F U)
  periodic : Ev (Function.Periodic U P)
  cd : Ev (∀ s, ∀ x ∈ (lift B).K, ContDiffAt ℝ n (Function.uncurry U) (s,x))
  pin : Ev (∀ s, ∀ x ∈ (lift B).K, F.w s x.1 = 0 → U s x = F.loc.state (s,x.1))
  tracks : GGT.Tracks (lift B) n σ high (F.sys B) U

end

variable [RayAPI]

lemma Projection.exact (hp : Projection B n σ high F P) :
    Exact (lift B) n σ high (F.sys B) P where
  sign := hp.sign
  periodic := hp.cycle.mono fun hc => F.periodic B hc
  steady := hp.steady
  all a := by
    obtain ⟨g,h,w,hm⟩ := hp.all a
    exact ⟨_,hm.world⟩

lemma Projection.far (hp : Projection B (n+1) σ high F P)
    {U : Hy (Sol D)} (hu : GGT.Tracks (lift B) n σ high (F.sys B) U)
    {W : Set ℝ} (hw : IsCompact W) :
    Ev (∀ s, ∀ x ∈ (lift B).K, 0 < (U s x).1 ∧
      ∀ t, t-s ∈ W → Trip (F.g x.2) F.c s t (toPhase x.1 (U s x))) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨x₀,hx₀,nx⟩ := (lift B).compact.exists_near hx
  obtain ⟨g,h,w,hm⟩ := hp.all s
  have nu : Near (𝓝 (h.state (0,x₀.1))) (U s x) := by
    have hz := (hu hm.world 1 (.inl rfl) 0 _ hx₀).uf_near
      (tendsto_const_nhds.prodMk_nhds nx.tendsto)
    simp only [zero_add] at hz
    exact hz
  refine (nu.fst.ev (lt_mem_nhds (hm.valid.pos 0 x₀.1))).and
    (ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
  obtain ⟨d,-,nd⟩ := hw.exists_near ht
  simpa only [zero_add, sub_add_cancel] using hm.voyage tendsto_const_nhds nd hx₀
    (nx.tendsto.prodMk_nhds nu.tendsto) hx

theorem Projection.solve [FiniteDimensional ℝ D] (hp : Projection B (n+1) σ high F P)
    (hn : 1 ≤ n) : ∃ U : Hy (Sol D), Result B n σ high F P U := by
  obtain ⟨T,ht,U,hu,hv⟩ := hp.exact.solve hn
  refine ⟨U,?_,hu.mono (fun h => h.periodic), hu.mono (fun h => h.cd),
    hu.mono (fun h => h.pin), hv⟩
  filter_upwards [hu, hp.far hv (laps_compact (σ := σ) (T := T))] with i hu hp'
  have hh : Whole B n F (laps σ T) P U := {
    toInvariant := hu
    pos s x hx := (hp' s x hx).1
    trip h x hx := (hp' _ x hx).2 _ h
  }
  exact hh.realized (laps_inside hp.sign ht)

lemma Result.tends {U : Hy (Sol D)} (hr : Result B n σ high F P U)
    (hm : Film B (n+1) σ high F τ g h w) {m} (ho : Order high n m)
    (s x) (hx : x ∈ (lift B).K) :
    TendsCAt m uf (fun _ (v : ℝ × X D) => U (v.1+τ) v.2)
      (fun v => h.state (v.1,v.2.1)) (s,x) :=
  hr.tracks hm.world _ ho s x hx

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Framing
