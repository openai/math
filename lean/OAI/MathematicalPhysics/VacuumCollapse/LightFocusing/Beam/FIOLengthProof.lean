module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOLength
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOLengthPowers
import OAI.MathematicalPhysics.VacuumCollapse.BeamFIOProject
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferGlue

/-!
# Construction of the elliptic order shift

We start with the square of

  `W(1/2) − W(−1/2)/2`,

where `W(p)` is Weyl quantization of the p'th power of the length
(with the standard origin cutoff). We compress that square to both
the projection and its complement, and add the identity. This gives
exact positivity against the identity while achieving the desired
two orders on packed states.

Then take the exact inverse and identify its two orders as well. The
proof file starts with an inversion lemma, then constructs the positive
operator, checks the inverse, and provides `LengthLift.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Inverse via positivity and a parametrix

Ingredient for `LengthLift`. All operators here are ordinary
(i.e., not ultrafamilies). Build an exact inverse on distributions
when there is a two-sided parametrix with errors of order −1,
assuming in addition coercivity in L². If the data are in the
atlas calculus, the inverse is there too.
-/

namespace FIO.Inversion
open SmoothBranching.Stat.Rf

/-! ### Coercive Galerkin argument

For square-summable RHS, solve first on a finite frequency set with
unknown supported there. Pass to all frequencies by weak compactness,
preserving the norm bound.
-/

section
variable {I : Type} {P : Op I I} {r : ℝ} {x y : Arr I}

theorem ball_of_pair (hx : Fits 1 x) (hy : Ball 1 y r)
    (h : (pair x x).re ≤ (pair x y).re) :
    Ball 1 x r := by
  rw [hx.pair_self, Complex.ofReal_re, sq] at h
  have k := h.trans ((Complex.re_le_norm _).trans (hx.self.pair_le_one hy))
  apply hx.self.mono
  by_cases e : 0 < wnorm 1 x
  · exact le_of_mul_le_mul_left k e
  · exact (not_lt.mp e).trans hy.nonneg

theorem solve_finite
    (hp : ∀ x, FinSupp x → (pair x x).re ≤ (pair x (P x)).re)
    (hy : Ball 1 y r) (s : Finset I) :
    ∃ x, Ball 1 x r ∧ ∀ i ∈ s, P x i = y i := by
  classical
  let extend : Op s I := LinearMap.pi fun i =>
    if h : i ∈ s then LinearMap.proj (⟨i, h⟩ : s) else 0
  have outside (v) {i} (hi : i ∉ s) : extend v i = 0 := by
    simp [extend, hi]
  let A := reindexOp (fun i : s => (i : I)) ∘ₗ P ∘ₗ extend
  have bound {v r} {z : Arr I} (hz : Ball 1 z r) (hv : A v = fun i : s => z i) :
      Ball 1 (extend v) r := by
    have hf : FinSupp (extend v) :=
      s.finite_toSet.subset fun _ h => by_contra fun hi => h (outside v hi)
    have he : pair (extend v) (P (extend v)) = pair (extend v) z := by
      unfold pair
      apply congrArg
      funext i
      by_cases hi : i ∈ s
      · rw [show P (extend v) i = z i from congrFun hv ⟨i, hi⟩]
      · simp [outside v hi]
    exact ball_of_pair (hf.fits _) hz (he ▸ hp _ hf)
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun v hv => ?_
    have he := (bound .zero hv).eq_zero
    funext i
    simpa [extend, i.prop] using congrFun he i
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj (fun i => y i)
  exact ⟨_, bound hy hv, fun i hi => congrFun hv ⟨i, hi⟩⟩

open Filter Topology in
theorem solve {w : Wt I} (hp : Maps 1 w P)
    (hpos : ∀ x, FinSupp x → (pair x x).re ≤ (pair x (P x)).re)
    (hy : Ball 1 y r) :
    ∃ x, Ball 1 x r ∧ P x = y := by
  classical
  choose x hx e using solve_finite hpos hy
  have he : Tendsto (fun s => P (x s)) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    exact (e s i (hs (Finset.mem_singleton_self _))).symm
  have hc : IsCompact (P '' {x | Ball 1 x r}) :=
    (isCompact_ball ..).image_of_continuousOn (hp.continuousOn r)
  exact hc.isClosed.mem_of_tendsto he (.of_forall fun s => ⟨_, hx s, rfl⟩)

end

/-! ### Exact left and right inverse

Algebraically choose any total left inverse on distributions. This
must coincide with the Galerkin solution on ℓ². Then the two identities

* `R = Q + R (1 − P Q)`
* `R = Q + (1 − Q P) R` (when we know `P R = 1`)

bootstrap the exact right inverse property and Sobolev bounds.
-/

variable {I : Type} {P Q R : FOp 3 I I} {x : FSeq 3 I} {s : ℝ}

def distSpace (I : Type) : Submodule ℂ (FSeq 3 I) where
  carrier := {x | ∃ s, Fits (vsob s) x}
  zero_mem' := ⟨0, .zero⟩
  add_mem' := by
    rintro _ _ ⟨_, h⟩ ⟨_, h'⟩
    exact ⟨_, (h.wmono (vsob_mono (min_le_left _ _))).add
      (h'.wmono (vsob_mono (min_le_right _ _)))⟩
  smul_mem' := by rintro _ _ ⟨_, h⟩; exact ⟨_, h.smul _⟩

theorem descend (a : ℝ) (p : ℝ → Prop) (start : ∀ s, a ≤ s → p s)
    (step : ∀ s, p (s + 1) → p s) (s : ℝ) : p s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (a - s)
  induction n generalizing s with
  | zero => exact start s (by simpa using hn.le)
  | succ n ih =>
    exact step s (ih _ (by rw [← sub_sub, sub_lt_iff_lt_add]; simpa using hn))

structure Elliptic (P Q : FOp 3 I I) : Prop where
  bound : Maps 1 (vsob (-1)) P
  pos (x : FSeq 3 I) : Fits (vsob 1) x → (pair x x).re ≤ (pair x (P x)).re
  approx (s : ℝ) : Maps (vsob s) (vsob (s + 1)) Q
  left (s : ℝ) : Maps (vsob s) (vsob (s + 1)) (.id - Q ∘ₗ P)
  right (s : ℝ) : Maps (vsob s) (vsob (s + 1)) (.id - P ∘ₗ Q)

def LeftExact (R P : FOp 3 I I) : Prop :=
  ∀ ⦃s : ℝ⦄ ⦃x : FSeq 3 I⦄, Fits (vsob s) x → R (P x) = x

namespace Elliptic

theorem trivial_kernel (h : Elliptic P Q) (hx : Fits (vsob s) x) (he : P x = 0) :
    x = 0 := by
  have h₁ : Fits (vsob 1) x := by
    refine descend 1 (fun t => Fits (vsob t) x → Fits (vsob 1) x)
      (fun _ le hx => hx.wmono (vsob_mono le))
      (fun t ih hx => ih ?_) s hx
    simpa [he] using (h.left t).ap hx
  have h₀ : Fits 1 x := by simpa using h₁.wmono (vsob_mono zero_le_one)
  exact (ball_of_pair h₀ .zero (he ▸ h.pos x h₁)).eq_zero

theorem exists_left (h : Elliptic P Q) :
    ∃ R, LeftExact R P := by
  let V := distSpace I
  have hinj : (P ∘ₗ V.subtype).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    rintro ⟨x, s, hx⟩ he
    exact Subtype.ext (h.trivial_kernel hx he)
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨V.subtype ∘ₗ R, fun {s} {x} hx => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hR ⟨x, s, hx⟩)

theorem base (h : Elliptic P Q) (e : LeftExact R P) {r : ℝ}
    (hx : Ball 1 x r) :
    Ball 1 (R x) r ∧ P (R x) = x := by
  obtain ⟨y, hy, rfl⟩ := solve h.bound (fun x hx => h.pos x (hx.fits _)) hx
  have hy' : Fits (vsob 0) y := by simpa using hy.fits
  rw [e hy']
  exact ⟨hy, rfl⟩

theorem expand (h : Elliptic P Q) (e : LeftExact R P)
    (hx : Fits (vsob s) x) :
    R x = Q x + R ((LinearMap.id - P ∘ₗ Q : FOp 3 I I) x) := by
  change R x = Q x + R (x - P (Q x))
  rw [map_sub, e ((h.approx s).ap hx), add_sub_cancel]

theorem right_exact (h : Elliptic P Q) (e : LeftExact R P) :
    LeftExact P R := by
  intro s x hx
  refine descend 0 (fun s => ∀ x, Fits (vsob s) x → P (R x) = x) ?_ ?_ s x hx
  · intro t ht x hx
    have h₀ : Fits 1 x := by simpa using hx.wmono (vsob_mono ht)
    exact (h.base e h₀.self).2
  · intro t ih x hx
    rw [h.expand e hx, map_add, ih _ ((h.right t).ap hx)]
    simp

theorem maps (h : Elliptic P Q) (e : LeftExact R P) (s : ℝ) :
    Maps (vsob s) (vsob (s + 1)) R := by
  refine descend 0 (fun s => Maps (vsob s) (vsob (s + 1)) R) ?_ ?_ s
  · intro s hs
    have h₀ : Maps (vsob 0) (vsob 0) R := by
      rw [vsob_zero]
      exact ⟨1, zero_le_one, fun hx => by simpa using (h.base e hx).1⟩
    suffices ∀ d, 0 ≤ d → Maps (vsob s) (vsob (s + 1 - d)) R by simpa using this 0 le_rfl
    refine descend (s + 1) _ (fun d hd _ =>
      h₀.wmono (vsob_mono hs) (vsob_mono (sub_nonpos.mpr hd))) ?_
    intro d ih hd
    have h₁ := (h.approx s).wmono le_rfl (vsob_mono (sub_le_self (s + 1) hd))
    have h₂ := (h.left _).comp (ih (add_nonneg hd zero_le_one))
    rw [show s + 1 - (d + 1) + 1 = s + 1 - d by abel] at h₂
    refine (h₁.add h₂).congr fun x hx => ?_
    simp [h.right_exact e hx]
  · intro s ih
    have h₁ := (ih.comp (h.right s)).wmono le_rfl (vsob_mono (le_add_of_nonneg_right zero_le_one))
    exact ((h.approx s).add h₁).congr (fun _ hx => (h.expand e hx).symm)

end Elliptic

open scoped ComplexConjugate in
theorem Elliptic.exists_left_real (h : Elliptic P Q) (hp : RealOp P) :
    ∃ R, RealOp R ∧ LeftExact R P := by
  obtain ⟨R, e⟩ := h.exists_left
  have flip (c : ℂ) (u : FSeq 3 I) : vflipConj (c • u) = conj c • vflipConj u := by
    funext i; simp [vflipConj_apply]
  let L : FOp 3 I I := {
    toFun x := vflipConj (R (vflipConj x))
    map_add' := by intros; simp only [map_add]
    map_smul' := by intros; rw [flip, map_smul, flip, starRingEnd_self_apply]; rfl
  }
  refine ⟨(2 : ℝ)⁻¹ • (R + L), fun x => ?_, fun {s} {x} hx => ?_⟩
  · change vflipConj ((2 : ℝ)⁻¹ • (R x + vflipConj (R (vflipConj x)))) =
      (2 : ℝ)⁻¹ • (R (vflipConj x) + vflipConj (R (vflipConj (vflipConj x))))
    rw [map_smul, map_add, vflipConj_vflipConj, vflipConj_vflipConj, add_comm]
  · have hf : Fits (vsob s) (vflipConj x) := hx.self.vflip.fits
    change (2 : ℝ)⁻¹ • (R (P x) + vflipConj (R (vflipConj (P x)))) = x
    rw [hp x, e hf, vflipConj_vflipConj, e hx, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

/-! ### Return to atlas calculus -/

variable [Fintype I] {Y : Mfd 3} [Pack Y] {r : Rad} {b : Budget}

omit [Fintype I] in
theorem lift_maps {A : FOp 3 I I} (h : OrdOp b (-1) A) (s : ℝ) :
    Maps (vsob s) (vsob (s + 1)) A := by
  simpa using ord_const_iff.mp h (s + 1)

variable [API]

theorem Elliptic.return_fio (h : Elliptic P Q) (e : LeftExact R P)
    (hq : FIO Y r b (-1) Q) (hr : FIO Y r b (-1) (.id - P ∘ₗ Q)) :
    FIO Y r b (-1) R := by
  apply FIO.of_approx
  refine descend (-1) _ (fun s hs => ?_) ?_
  · have ho : OrdOp b (-1) R := ord_const_iff.mpr fun t => by simpa using h.maps e (t + -1)
    exact ⟨0, .zero, by simpa using ho.mono_order hs⟩
  · rintro s ⟨S, hS, hE⟩
    refine ⟨_, hq.add ((hS.comp hr).mono_order (by norm_num)), ?_⟩
    refine ((hE.comp hr.ord).cong_order (by abel)).congr_fits fun t =>
      .of_forall fun x hx => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply]
    rw [h.expand e hx, add_sub_add_left_eq_sub]
    rfl

/-- Exact inversion on all Sobolev levels. -/
theorem positive_inverse
    (hp : FIO Y r b 1 P) (hq : FIO Y r b (-1) Q)
    (hl : FIO Y r b (-1) (.id - Q ∘ₗ P))
    (hr : FIO Y r b (-1) (.id - P ∘ₗ Q))
    (hp' : RealOp P)
    (hpos : ∀ x, Fits (vsob 1) x → (pair x x).re ≤ (pair x (P x)).re) :
    ∃ R : FOp 3 I I,
      FIO Y r b (-1) R ∧ RealOp R ∧ LeftExact R P ∧ LeftExact P R := by
  have h : Elliptic P Q :=
    ⟨by simpa using ord_const_iff.mp hp.ord (-1), hpos,
      lift_maps hq.ord, lift_maps hl.ord, lift_maps hr.ord⟩
  obtain ⟨R, hR, e⟩ := h.exists_left_real hp'
  exact ⟨R, h.return_fio e hq hr, hR, e, h.right_exact e⟩

end FIO.Inversion

/-! ## The shift -/

open SmoothBranching.Stat SmoothBranching.Stat.Rf FIO.Inversion

namespace LengthOK

variable {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I] [DecidableEq I]
variable {ℓ : PS 3 → ℝ}

local notation "half" => (1 / 2 : ℝ)
local notation "W" => lengthPower (I := I)

def root (ℓ : PS 3 → ℝ) : FOp 3 I I :=
  W ℓ half - half • W ℓ (-half)

def sqOp (ℓ : PS 3 → ℝ) : FOp 3 I I :=
  root ℓ ∘ₗ root ℓ

local notation "B" => root (I := I)
local notation "S" => sqOp (I := I)

variable [QTAPI]

theorem root_ord (h : LengthOK Y ℓ) :
    OrdOp sharp half (B ℓ) :=
  (h.power_leading half).ord.sub
    (((h.power_leading (-half)).ord.rsmul (.const half)).mono_order (by norm_num))

theorem sq_diff (h : LengthOK Y ℓ) :
    StdOp sharp (-1) ((LinearMap.id + S ℓ) - W ℓ 1) := by
  have h₁ := h.power_comp (I := I) half half
  rw [show half + half = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num] at h₁
  have h₂ := (h.power_cancel (I := I) (add_neg_cancel half)).add
    (h.power_cancel (neg_add_cancel half))
  have hw := (h.power_leading (I := I) (-half)).std
  have h₃ := (hw.comp hw).cong_order (show -half + -half = -1 by norm_num)
  have hc := (h₁.add ((h₂.mono_order (by norm_num)).rsmul (.const half))).add
    ((h₃.rsmul (.const half)).rsmul (.const half))
  refine hc.congr (.of_forall ?_)
  intro
  unfold sqOp root
  rw [LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.smul_comp,
      LinearMap.sub_comp, LinearMap.smul_comp]
  rw [sub_add_sub_comm LinearMap.id, smul_sub, ← two_smul ℝ, smul_smul,
      show half * 2 = 1 by norm_num, one_smul, smul_add, smul_sub]
  abel

local notation "σ" => lengthPowerSym (I := I)

theorem sq_top (h : LengthOK Y ℓ) :
    Leading sharp 1 (S ℓ) (σ ℓ 1) := by
  apply (h.power_leading 1).perturb
  rw [sub_self]
  have hd := ((h.sq_diff (I := I)).mono_order (show (-1 : ℝ) ≤ 0 by norm_num)).sub .id
  exact hd.congr (.of_forall (by intro; abel))

omit [QTAPI] in
theorem sq_real (h : LengthOK Y ℓ) : RealOp (S ℓ) := by
  have hb : RealOp (B ℓ) := (h.power_real half).sub fun x => by
    rw [LinearMap.smul_apply, map_smul, h.power_real _ x, LinearMap.smul_apply]
  exact hb.comp hb

theorem adj_root (h : LengthOK Y ℓ)
    {x : FSeq 3 I} {s : ℝ} (hx : Fits (vsob s) x) :
    adj (B ℓ) x = B ℓ x := by
  change adj (W ℓ half - (half : ℂ) • W ℓ (-half)) x = _
  rw [adj_sub, adj_smul, Complex.conj_ofReal,
    LinearMap.sub_apply, LinearMap.smul_apply, h.adj_power _ hx, h.adj_power _ hx]
  rfl

theorem sq_pos (h : LengthOK Y ℓ)
    {x : FSeq 3 I} (hx : Fits (vsob 1) x) :
    0 ≤ (pair x (S ℓ x)).re := by
  have hm : Maps (vsob 1) 1 (B ℓ) := by
    simpa using (ord_const_iff.mp (h.root_ord (I := I)) 0).wmono
      (vsob_mono (show 0 + half ≤ 1 by norm_num)) le_rfl
  have hy := hm.ap hx
  have e := hm.pair_adj hx (y := B ℓ x) (by simpa using hy)
  rw [h.adj_root (show Fits (vsob 0) (B ℓ x) by simpa using hy), hy.pair_self] at e
  rw [sqOp, LinearMap.comp_apply, e, Complex.ofReal_re]
  exact sq_nonneg _

/-! ### Compression -/

variable (F : PBun Y I)

def positive (ℓ : PS 3 → ℝ) : FOp 3 I I :=
  (LinearMap.id + F.proj ∘ₗ S ℓ ∘ₗ F.proj) +
    (LinearMap.id - F.proj) ∘ₗ S ℓ ∘ₗ (LinearMap.id - F.proj)

local notation "P" => positive F
local notation "E" => F.proj
local notation "N" => (LinearMap.id - F.proj : FOp 3 I I)

variable [DeliveryAPI]

omit [QTAPI] in
theorem positive_real (h : LengthOK Y ℓ) : RealOp (P ℓ) := by
  have he : RealOp E := F.proj_real
  have hn : RealOp N := RealOp.id.sub he
  exact (RealOp.id.add (he.comp (h.sq_real.comp he))).add (hn.comp (h.sq_real.comp hn))

omit [DeliveryAPI] in
theorem sq_fits (h : LengthOK Y ℓ) {x : FSeq 3 I} {s : ℝ}
    (hx : Fits (vsob s) x) :
    Fits (vsob (s - 1)) (S ℓ x) :=
  (ord_const_iff.mp h.sq_top.ord (s - 1)).ap (by simpa using hx)

theorem positive_pos (h : LengthOK Y ℓ)
    {x : FSeq 3 I} (hx : Fits (vsob 1) x) :
    (pair x x).re ≤ (pair x (P ℓ x)).re := by
  have hx' : Fits 1 x := by simpa using hx.wmono (vsob_mono zero_le_one)
  have he := (F.proj_maps _).ap hx
  have hn : Fits (vsob 1) (N x) := hx.sub he
  have mov {y : FSeq 3 I} (hy : Fits (vsob (1 - 1)) y) :
      pair x (E y) = pair (E x) y := by
    have m : Maps 1 1 E := by simpa using F.proj_maps 0
    rw [← F.adj_proj hy, m.pair_adj hx' (by simpa using hy)]
  change _ ≤ (pair x (x + E (S ℓ (E x)) + (S ℓ (N x) - E (S ℓ (N x))))).re
  rw [pair_add_right, pair_add_right, mov (h.sq_fits he), pair_sub_right,
    mov (h.sq_fits hn), ← pair_sub_left, Complex.add_re, Complex.add_re]
  exact (le_add_of_nonneg_right (h.sq_pos he)).trans (le_add_of_nonneg_right (h.sq_pos hn))

theorem compressed (h : LengthOK Y ℓ)
    {x : FSeq 3 I} {s : ℝ} (hx : Fits (vsob s) x) :
    P ℓ (E x) = E x + E (S ℓ (E x)) ∧
    E (P ℓ x) = E x + E (S ℓ (E x)) := by
  have he := (F.proj_maps _).ap hx
  unfold positive
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, F.proj_proj hx]
  constructor
  · rw [sub_self, map_zero, map_zero, sub_zero, add_zero]
  · rw [map_add, map_add, map_sub, F.proj_proj (h.sq_fits he),
      F.proj_proj (h.sq_fits (hx.sub he)), sub_self, add_zero]

theorem positive_proj (h : LengthOK Y ℓ)
    {x : FSeq 3 I} {s : ℝ} (hx : Fits (vsob s) x) :
    P ℓ (E x) = E (P ℓ x) :=
  (h.compressed F hx).1.trans (h.compressed F hx).2.symm

variable [FIO.API]

local notation "Good" => FIO Y Rad.core sharp
local notation "TopOp" => FTop Y Rad.core sharp

omit [FIO.API] [QTAPI] [DeliveryAPI] in
theorem synced_power (h : LengthOK Y ℓ) (p : ℝ) :
    SyncedHigh Rad.core sharp F F (σ ℓ p) :=
  .of_homCut (.of_forall (by
    intro _ i j z hz hn
    dsimp only
    rw [h.sync i j z hz hn, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]))
    (Rad.lt_one _).le

theorem positive_top (h : LengthOK Y ℓ) :
    TopOp 1 (P ℓ) (σ ℓ 1) := by
  have hs : TopOp 1 (S ℓ) (σ ℓ 1) := .of_leading h.sq_top
  have hc := hs.comm_proj (h.synced_power F 1)
  rw [sub_self] at hc
  have he : Good 0 E := FIO.proj F
  have hec := (he.comp hc).sub (hc.comp he)
  rw [add_zero] at hec
  apply hs.perturb
  rw [sub_self]
  refine (FIO.id.add hec).congr_fits fun s => .of_forall ?_
  intro _ x hx
  simp only [positive, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub, F.proj_proj hx, F.proj_proj (h.sq_fits hx)]
  abel

theorem positive_second (h : LengthOK Y ℓ) :
    Good (-1) (E ∘ₗ (P ℓ - W ℓ 1) ∘ₗ E) := by
  have he : Good 0 E := FIO.proj F
  have hd := he.comp ((FIO.of_std h.sq_diff).comp he)
  rw [add_zero, zero_add] at hd
  refine hd.congr_fits fun s => .of_forall ?_
  intro _ x hx
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_sub, map_add, (h.compressed F ((F.proj_maps _).ap hx)).2, F.proj_proj hx]

theorem positive_diff (h : LengthOK Y ℓ) :
    Good 0 (P ℓ - W ℓ 1) :=
  ((h.positive_top F).cancel (.of_leading (h.power_leading 1))).cong_order (sub_self _)

/-! ### Inversion and the second order

The inverse minus `W(-1)` is the inverse times the right parametrix
defect. Upon compression, both that defect and this difference improve
by an order. Use that projection almost commutes with the operators,
so a compression gain persists upon composition (`proj_gain_left`,
`proj_gain_right`).
-/

theorem left_defect (h : LengthOK Y ℓ) :
    Good (-1) (.id - W ℓ (-1) ∘ₗ P ℓ) := by
  have hw := (h.power_cancel (I := I) (neg_add_cancel 1)).mono_order
    (show (-2 : ℝ) ≤ -1 by norm_num)
  have hd := (FIO.of_std (h.power_leading (-1)).std).comp (h.positive_diff F).sub_symm
  simp only [LinearMap.comp_sub, add_zero] at hd
  exact (FIO.of_std hw).sub_trans hd

theorem right_defect (h : LengthOK Y ℓ) :
    Good (-1) (.id - P ℓ ∘ₗ W ℓ (-1)) := by
  have hw := (h.power_cancel (I := I) (add_neg_cancel 1)).mono_order
    (show (-2 : ℝ) ≤ -1 by norm_num)
  have hd := (h.positive_diff F).sub_symm.comp (.of_std (h.power_leading (-1)).std)
  simp only [LinearMap.sub_comp, zero_add] at hd
  exact (FIO.of_std hw).sub_trans hd

theorem right_second (h : LengthOK Y ℓ) :
    Good (-2) (E ∘ₗ (.id - P ℓ ∘ₗ W ℓ (-1)) ∘ₗ E) := by
  have he : Good 0 E := FIO.proj F
  have hw := he.comp ((FIO.of_std (h.power_cancel (add_neg_cancel 1))).comp he)
  have ht : TopOp (-1) (W ℓ (-1)) (σ ℓ (-1)) := .of_leading (h.power_leading _)
  have hd := (h.positive_diff F).proj_gain_right ht.fio
    (ht.comm_proj (h.synced_power F _)) (by simpa using h.positive_second F)
  rw [add_zero, zero_add] at hw
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc] at hd hw ⊢
  exact hw.sub_trans (hd.sub_symm.cong_order (by norm_num))

variable {R : FOp 3 I I}

omit [DeliveryAPI] [FIO.API] in
theorem inverse_sub (h : LengthOK Y ℓ) (e : LeftExact R (P ℓ))
    {x : FSeq 3 I} {s : ℝ} (hx : Fits (vsob s) x) :
    (R ∘ₗ (.id - P ℓ ∘ₗ W ℓ (-1))) x = (R - W ℓ (-1)) x := by
  have hm := ord_const_iff.mp (h.power_leading (I := I) (-1)).ord (s + 1)
  rw [add_assoc, add_neg_cancel, add_zero] at hm
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    e (hm.ap hx)]

theorem inverse_top (h : LengthOK Y ℓ)
    (e : LeftExact R (P ℓ)) (hR : Good (-1) R) :
    TopOp (-1) R (σ ℓ (-1)) := by
  refine (Lead.of_leading (h.power_leading _)).perturb ?_
  exact ((hR.comp (h.right_defect F)).cong_order (by norm_num)).congr_fits
    (fun _ => .of_forall (fun _ hx => h.inverse_sub F e hx))

theorem inverse_second (h : LengthOK Y ℓ)
    (e : LeftExact R (P ℓ)) (hR : Good (-1) R) :
    Good (-3) (E ∘ₗ (R - W ℓ (-1)) ∘ₗ E) := by
  have hc := (h.inverse_top F e hR).comm_proj (h.synced_power F _)
  have hd := hR.proj_gain_left (h.right_defect F) hc
    ((h.right_second F).cong_order (by norm_num))
  refine (hd.cong_order (by norm_num)).congr_fits (fun s => .of_forall ?_)
  intro _ x hx
  exact congrArg E (h.inverse_sub F e ((F.proj_maps s).ap hx))

theorem inverse_proj (h : LengthOK Y ℓ)
    (e : LeftExact R (P ℓ)) (e' : LeftExact (P ℓ) R) (hR : Good (-1) R)
    {x : FSeq 3 I} {s : ℝ} (hx : Fits (vsob s) x) :
    R (E x) = E (R x) := by
  have hy : Fits (vsob (s + 1)) (R x) :=
    (ord_const_iff.mp hR.ord _).ap (by simpa using hx)
  exact (congrArg R (show E x = P ℓ (E (R x)) by
    rw [h.positive_proj F hy, e' hx])).trans (e ((F.proj_maps _).ap hy))

omit [DecidableEq I] in
theorem build (h : LengthOK Y ℓ) : Nonempty (LengthLift ℓ F) := by
  let d := Classical.typeDecidableEq I
  obtain ⟨R, hR, hr, e, e'⟩ := positive_inverse (h.positive_top F).fio
    (.of_std (h.power_leading (-1)).std) (h.left_defect F) (h.right_defect F)
    (h.positive_real F) (fun _ => h.positive_pos F)
  refine ⟨⟨P ℓ, R, h.positive_real F, hr, fun hx => e' hx, fun hx => e hx,
    fun hx => h.positive_proj F hx, fun hx => h.inverse_proj F e e' hR hx,
    ?_, ?_, ?_, ?_⟩⟩
  all_goals
    intro d'
    have eq : d' = d := Subsingleton.elim _ _
    subst d'
  · simpa only [lengthPowerSym, Real.rpow_one] using h.positive_top F
  · simpa only [lengthPowerSym, Real.rpow_neg_one] using h.inverse_top F e hR
  · simpa only [lengthPower, lengthPowerSym, Real.rpow_one] using h.positive_second F
  · simpa only [lengthPower, lengthPowerSym, Real.rpow_neg_one] using h.inverse_second F e hR

end LengthOK

public theorem lengthLiftAPI [QTAPI] [DeliveryAPI] [FIO.API] : LengthLift.API :=
  ⟨fun hl F => hl.build F⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.lengthLiftAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
