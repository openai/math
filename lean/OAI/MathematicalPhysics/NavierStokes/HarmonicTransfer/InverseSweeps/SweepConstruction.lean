module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweepsStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
import OAI.Analysis.AsymptoticField.CIWidth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Constructing the sweeps

**Flat.** Retarded integration along straight rays. To see that the
frequency cap is respected, we should parametrize the integral by
*time lag*, not by the running time: varying the endpoint in time
then doesn't stretch derivatives by the (possibly very large)
transport speed. The price is that the rays may exit at the starting
time, so we need a harmless early-time extension. We'll just clamp
the time argument smoothly very close to the start.

We also give the gain from sweeping through a spatially
localized source (Paper II, sweeping integrals); this is an absolute
integration bound, no detuning needed.

**Drifted.** Obtain the raw sweep at speed `p + j` from the flat sweep at speed `p`
by conjugation with a shift. `j` need not be small compared with `p`;
here it only matters that its derivatives are small.

The forward shift (`p` frame to drifted frame, mapping rays to rays)
is built by solving `D_p a = j(x+a)` with retarded boundary condition
by contraction.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.InverseSweeps

open AsymptoticField Set Filter Topology HarmonicTransfer.Frame TrigonometricField

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

section

namespace Back
open Time

/-! ## Held ray integration -/

def lo : 𝓡 := start - (emissionTimescale + stop)

lemma lo_neg : lo < 0 :=
  sub_neg.mpr (start_neg.trans (add_pos (cpowN_pos _) stop_pos))

lemma norm_lo : ‖lo‖ ≤ ‖emissionTimescale‖ := by
  unfold lo
  trop [norm_start, norm_stop]

lemma add_lo_le {q : 𝓡} (hq : q ∈ timeTile.dom) : q + lo ≤ start := by
  have h : q - stop ≤ emissionTimescale := by
    rcases le_total q stop with h | h
    · exact (sub_nonpos.mpr h).trans (cpowN_pos _).le
    exact le_of_not_gt fun h' => radius_lt.not_ge <|
      (AsymptoticField.norm_mono (cpowN_pos _).le h'.le).trans (Time.right hq h)
  rwa [lo, add_comm, sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left,
    ← sub_le_iff_le_add]

lemma norm_lag {s : 𝓡} (hs : s ∈ Icc lo 0) : ‖s‖ ≤ ‖emissionTimescale‖ := by
  have h := AsymptoticField.norm_mono (neg_nonneg.mpr hs.2) (neg_le_neg hs.1)
  rw [norm_neg, norm_neg] at h
  exact h.trans norm_lo

variable [Frame X] {p : TrigonometricField b} {x : X} {s : 𝓡}

def slide (p : TrigonometricField b) (x : X) (s : 𝓡) : X :=
  x + (waitTime (t x + s) - t x) • et + (s * cre (p x)) • ez

lemma t_slide (p : TrigonometricField b) (x : X) (s : 𝓡) :
    t (slide p x s) = waitTime (t x + s) := by simp [slide]

lemma slide_reg (p : TrigonometricField b) :
    RegularOn (fun y : X × 𝓡 => slide p y.1 y.2) (b.dom ×ˢ univ) := by
  let := b.model
  let := b.finite
  let S := b.dom ×ˢ (univ : Set 𝓡)
  have hf : RegularOn Prod.fst S := RegularOn.id.fst
  have hs : RegularOn Prod.snd S := RegularOn.id.snd
  have ht := hf.clm t
  have hp := p.reg.comp hf (fun _ hy => hy.1)
  exact (hf.add (((regular_waitTime.after (ht.add hs)).sub ht).smul (.const et))).add
    ((hs.mul hp.cre).smul (.const ez))

variable [Panel b]

lemma slide_mem (p : TrigonometricField b) (hx : x ∈ b.dom) (hs : waitTime (t x + s) ∈ timeTile.dom) :
    slide p x s ∈ b.dom :=
  Panel.step_ez_mem (Panel.setT_dom hx hs) _

lemma slide_map (hp : Flat p) (hs : s ∈ uIcc lo 0) : b.Maps b (fun x => slide p x s) := by
  let := b.model
  let := b.finite
  rw [uIcc_of_le lo_neg.le] at hs
  apply Tile.Maps.of_cjetMap (fun _ hx => slide_mem p hx
    (wait_mem_of_le (Panel.t_dom hx) (add_le_of_nonpos_right hs.2)))
  · exact (slide_reg p).comp (.prod .id (.const s)) (fun _ hx => ⟨hx, trivial⟩)
  intro x hx
  have jt : PositiveOrderJetBound b.cap t x timeTile.cap :=
    .of_clm _ timeTile.zero_mem_cap (fun _ hv => Panel.t_cap hv)
  have jh := (jet_waitTime _).comp (jt.add_const s) (by
    intro a ha c hc
    rw [Time.mem_cap] at ha hc ⊢
    trop [ha, hc])
  have ja : PositiveOrderJetBound b.cap (fun y => waitTime (t y + s) - t y) x timeTile.cap := by
    refine jh.sub jt ?_
    intro a ha c hc
    rw [Time.mem_cap] at ha hc ⊢
    trop [ha, hc]
  have jp := jet_cre hx (r := (‖emissionTimescale‖ * ‖K‖)⁻¹)
    (by trop []) (fun v hv => (hp.small v hv).le)
  have jb : PositiveOrderJetBound b.cap (fun y => s * cre (p y)) x timeTile.cap := by
    refine jp.const_smul s ?_
    rintro a (ha : ‖a‖ ≤ _)
    rw [Time.mem_cap]
    trop [ha, norm_lag hs]
  exact jet_shift (jet_shift (.id b.zero_mem_cap .rfl) ja add_et_cap) jb add_ez_cap

variable (hp : Flat p)

def sweep : Sweep b b lo 0 :=
  Sweep.pull (slide p) (fun _ hs => slide_map hp hs)
    ((slide_reg p).ni.mono (fun _ hy => ⟨hy.1, trivial⟩))

variable {f : TrigonometricField b}

lemma solver_formula (hf : Still f) (hx : x ∈ b.dom) :
    (sweep hp).run f x = intervalIntegral start (t x) (fun s => f (ray p x s)) := by
  let g s := f (slide p x s)
  let h s := f (ray p x s)
  let u s := t x + s
  let c := start - t x
  have hu : Monotone u := fun _ _ => add_le_add le_rfl
  have h₀ : u c = start := add_sub_cancel _ _
  have h₁ : u 0 = t x := add_zero _
  have hd : uIcc (u c) (u 0) ⊆ timeTile.dom :=
    Time.ordConnected.uIcc_subset (h₀ ▸ start_mem) (h₁ ▸ Panel.t_dom hx)
  -- Undo the hold near the start: any discrepancy vanishes by Still.
  have he : EqOn g (h ∘ u) (uIcc c 0) := by
    intro s hs
    have hm := hd (hu.mapsTo_uIcc hs)
    change f (slide p x s) = f (ray p x (t x + s))
    rcases wait_plain (t x + s) with he | he
    · rw [slide, he, ray, add_sub_cancel_left]
    · rw [hf _ (slide_mem p hx (wait_mem_of_le hm le_rfl)) (by rw [t_slide]; exact he.1),
        hf _ (ray_mem p hx hm) (by rw [t_ray]; exact he.2)]
  -- Extra early-time piece of the held ray also contributes zero.
  have hz (s : 𝓡) (hs : s ∈ uIcc lo c) : g s = 0 := by
    have hl : lo ≤ c := le_sub_iff_add_le'.mpr (add_lo_le (Panel.t_dom hx))
    rw [uIcc_of_le hl] at hs
    have hle : t x + s ≤ start := (hu hs.2).trans h₀.le
    apply hf _ (slide_mem p hx (wait_mem_of_le start_mem hle))
    rw [t_slide, wait_left hle]
    exact plain_start
  have hn : NearlyInternalOn h (uIcc (u c) (u 0)) := (ray_ni p f hx).mono hd
  have h₂ : NearlyInternalOn g (uIcc lo c) := (NearlyInternalOn.const 0).congr (fun _ hs => hz _ hs)
  have h₃ := (hn.comp (.add (.const _) .id) hu.mapsTo_uIcc).congr he
  calc
    (sweep hp).run f x = intervalIntegral lo 0 g := Sweep.run_pull _ _ _ _ hx
    _ = intervalIntegral c 0 g := by rw [← intervalIntegral_add_adjacent h₂ h₃,
      intervalIntegral_eq_zero_of_uIcc hz, zero_add]
    _ = intervalIntegral (u c) (u 0) h := (intervalIntegral_congr he).trans
      (intervalIntegral_comp_add_left hn)
    _ = _ := by rw [h₀, h₁]

lemma propagate (hf : Still f) (P : 𝓡 → Prop) (hb : P start)
    (hm : ∀ {r s}, P r → s ≤ r → P s)
    (h : ∀ x ∈ b.dom, P (t x) → f x = 0)
    (x) (hx : x ∈ b.dom) (ht : P (t x)) :
    (sweep hp).run f x = 0 := by
  rw [solver_formula hp hf hx]
  have hd := Time.ordConnected.uIcc_subset start_mem (Panel.t_dom hx)
  refine intervalIntegral_eq_zero_of_uIcc fun s hs => h _ (ray_mem p hx (hd hs)) ?_
  rw [t_ray]
  exact (le_max_iff.mp hs.2).elim (hm hb) (hm ht)

lemma solves : Solves p (sweep hp).run where
  norm f := ((sweep hp).norm_run_le f).trans (by trop [norm_lo])
  star_eq f := ((sweep hp).run_star f (fun _ _ _ _ => star_one _)).symm
  still hf := propagate hp hf Plain plain_start Plain.mono hf
  pre hf := propagate hp hf.still Early early_start Early.mono hf
  adv_apply hf := hp.adv_of_formula (fun _ hx => solver_formula hp hf hx)
  adv_left hf := TrigonometricField.ext fun _ hx =>
    (solver_formula hp (hf.adv p) hx).trans (hp.by_ray hf hx).symm

end Back

variable [Frame X] [Panel b] {p f : TrigonometricField b} {x : X}

public theorem Flat.solves (hp : Flat p) : Solves p (fld p) := (Back.solves hp).fld

public theorem Flat.formula (hp : Flat p) (hf : Still f) (hx : x ∈ b.dom) :
    fld p f x = intervalIntegral Time.start (t x) (fun s => f (ray p x s)) := by
  have h := hp.by_ray (hp.solves.still hf) hx
  rwa [hp.solves.adv_apply hf] at h

/-! ## Sweeping gain -/

public section
namespace Flat
variable (hp : Flat p)
include hp

/-- Retarded gain by decay along the ray. Use two centers for time integration:
the source region is centered at zero in space (ray time `c`),
or the sweep pays no more than duration `‖T‖`. -/
theorem weighted_ray (hf : Still f) (hx : x ∈ b.dom)
    (hv : 1 ≤ ‖p x‖) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc Time.start (t x),
      min (‖emissionTimescale‖ * ‖p x‖) ‖z (ray p x s)‖ * ‖f (ray p x s)‖ ≤ M) :
    ‖p x‖ * ‖fld p f x‖ ≤ M := by
  rcases le_total (t x) Time.start with ht | ht
  · rw [hp.solves.still hf x hx (plain_start.mono ht), norm_zero, mul_zero]
    exact hM
  rw [hp.formula hf hx]
  rw [← norm_cre_eq hp.real] at hv h ⊢
  rw [mul_comm, ← le_div_iff₀ (zero_lt_one.trans_le hv)]
  let c := t x - z x / cre (p x)
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hv)
  have hd := Time.ordConnected.uIcc_subset Time.start_mem (Panel.t_dom hx)
  refine norm_intervalIntegral_le_of_centers ((ray_ni p f hx).mono hd) {0, c} fun s hs => ?_
  have hs' := Time.norm_le (hd hs)
  rw [uIcc_of_le ht] at hs
  have h' := h s hs
  rcases le_total (‖emissionTimescale‖ * ‖cre (p x)‖) ‖z (ray p x s)‖ with hl | hl
  · exact ⟨0, by simp, by rw [sub_zero]; trop [h', hs', hl, hv]⟩
  · refine ⟨c, by simp, ?_⟩
    have hz : z (ray p x s) = (s - c) * cre (p x) := by
      unfold c
      rw [z_ray, sub_sub_eq_add_sub, add_sub_right_comm, add_mul, div_mul_cancel₀ _ hn, add_comm]
    rw [min_eq_right hl, hz, norm_mul] at h'
    trop [h', hv]

theorem ray_bound (hf : Still f) (hx : x ∈ b.dom)
    (hv : 1 ≤ ‖p x‖) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc Time.start (t x),
      min ‖emissionTimescale‖ ‖z (ray p x s)‖ * ‖f (ray p x s)‖ ≤ M) :
    ‖fld p f x‖ ≤ M := by
  have hm : 0 ≤ M * ‖p x‖ := mul_nonneg hM (norm_nonneg _)
  have hh := weighted_ray hp hf hx hv hm (fun s hs => by trop [h s hs, hv])
  trop [hv, hh, hM]

open scoped FastPack

theorem law : FlatLaw p where
  toLaw := hp.solves.law (dz_small hp.small)
  dz hf := Pack.ext fun i => hp.solves.pd_comm hp.dz (hf i).still
  ray_bound hf _ hx hv := hp.ray_bound hf hx hv

end Flat
end
end

@[expose] public section

open scoped FastPack
variable [Frame X]

omit [Scale] in
/-- Fixed point on a closed locus through zero, with the map defined only there. -/
lemma solve {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y] {P : Y → Prop}
    (hc : IsClosed {y | P y}) (h0 : P 0) {k : ℝ} (hk : k < 1)
    (φ : ∀ y, P y → Y) (hm : ∀ y hy, P (φ y hy))
    (h : ∀ x hx y hy, ‖φ x hx - φ y hy‖ ≤ k * ‖x - y‖) :
    ∃ y hy, y = φ y hy := by
  classical
  let g y := if h : P y then φ y h else 0
  have ge (y) (hy : P y) : g y = φ y hy := dite_eq_left hy
  obtain ⟨y, hy, e, -⟩ := exists_fix_norm (f := g) hc.isComplete h0
    (fun y hy => ge y hy ▸ hm y hy) hk
    (fun x hx y hy => by rw [ge x hx, ge y hy]; exact h _ hx _ hy)
  exact ⟨y, hy, e.symm.trans (ge _ hy)⟩

/-! ## Axial shifts -/

/-- The axial part of the panel condition. -/
class Axial (b : Tile X) : Prop where
  line {x} : x ∈ b.dom → ∀ s : 𝓡, x + s • ez ∈ b.dom
  cap {v s} : v ∈ b.cap → ‖(s : 𝓡)‖ ≤ ‖K‖⁻¹ → v + s • ez ∈ b.cap

instance [Panel b] : Axial b where
  line := Panel.step_ez_mem
  cap := add_ez_cap

def move (a : TrigonometricField b) (x : X) := x + cre (a x) • ez

@[simp]
theorem t_move (a : TrigonometricField b) (x) : t (move a x) = t x := by simp [move]

/-- Admissible axial displacement: tiny cap derivatives, no size restriction here. -/
def Shift (a : TrigonometricField b) : Prop :=
  star a = a ∧ ∀ v ∈ b.cap, ‖pd v a‖ ≤ ‖K‖⁻¹

variable {a c : TrigonometricField b} {x : X}

section

omit [Frame X]

lemma Shift.zero : Shift (0 : TrigonometricField b) :=
  ⟨star_zero _, fun v _ => by rw [map_zero, norm_zero]; trop []⟩

lemma Shift.neg (ha : Shift a) : Shift (-a) :=
  ⟨by rw [star_neg, ha.1], fun v hv => by simpa using ha.2 v hv⟩

lemma closed_shift : IsClosed {a : TrigonometricField b | Shift a} := by
  simp only [Shift, ofPred_and, ofPred_forall]
  exact (isClosed_eq (continuous_star) continuous_id).inter (isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_le (pd v).continuous.norm continuous_const)

end

lemma dirDerivWithin_move (a : TrigonometricField b) (v : X) (hx : x ∈ b.dom) :
    dirDerivWithin univ v (move a) x = v + cre (pd v a x) • ez := by
  let L := (ContinuousLinearMap.toSpanSingleton 𝓡 (ez : X)).comp cre
  have h := (hasFDerivAt_id x).add (L.hasFDerivAt.comp x (a.diff hx).hasFDerivAt)
  rw [pd_apply _ _ hx]
  simp only [dirDerivWithin, fderivWithin_univ]
  exact DFunLike.congr_fun h.fderiv v

section
variable [Axial b]

theorem move_mem (a : TrigonometricField b) (hx : x ∈ b.dom) : move a x ∈ b.dom := Axial.line hx _

namespace Shift

lemma maps (ha : Shift a) : b.Maps b (move a) := by
  let := b.model
  refine .of_cjetMap (fun _ hx => move_mem a hx) ?_ fun x hx => ?_
  · exact .add .id (a.reg.cre.smul (.const ez))
  · exact jet_shift (.id b.zero_mem_cap .rfl) (jet_cre hx (by trop []) ha.2) Axial.cap

def act (ha : Shift a) : TrigonometricField b →L[𝓒] TrigonometricField b := pull ha.maps

variable (ha : Shift a) {f : TrigonometricField b}

theorem app (f : TrigonometricField b) (hx : x ∈ b.dom) :
    ha.act f x = f (move a x) := pull_apply ha.maps f hx

theorem norm_act (f : TrigonometricField b) : ‖ha.act f‖ ≤ ‖f‖ := norm_pull_le ha.maps f

theorem mul_act (f g : TrigonometricField b) : ha.act (f * g) = ha.act f * ha.act g := rfl

theorem star_act (f : TrigonometricField b) : ha.act (star f) = star (ha.act f) := rfl

private theorem off {P : 𝓡 → Prop} (hf : ZeroOn {x | P (t x)} f) :
    ZeroOn {x | P (t x)} (ha.act f) := by
  intro x hx he
  rw [ha.app f hx]
  exact hf _ (move_mem a hx) (by simpa using he)

theorem pre_act (hf : f.Silent) : (ha.act f).Silent :=
  ha.off (P := Early) hf

theorem still_act (hf : Still f) : Still (ha.act f) :=
  ha.off (P := Plain) hf

theorem pd_act (v : X) (f : TrigonometricField b) :
    pd v (ha.act f) = ha.act (pd v f) + pd v a * ha.act (dz f) := by
  refine TrigonometricField.ext fun x hx => ?_
  rw [TrigonometricField.add_apply, TrigonometricField.mul_apply,
    ha.app _ hx, ha.app _ hx, act, pd_pull_apply _ _ _ hx,
    dirDerivWithin_move _ _ hx, pd_add_dir, TrigonometricField.add_apply,
      pd_smul_dir, TrigonometricField.smul_apply,
    Algebra.smul_def, ofReal_cre_apply (pd_real ha.1 v)]

lemma pd_cap_act {M : ℝ} (hf : ∀ v ∈ b.cap, ‖pd v f‖ ≤ M) (v) (hv : v ∈ b.cap) :
    ‖pd v (ha.act f)‖ ≤ M := by
  refine TrigonometricField.norm_le fun x hx => ?_
  rw [act, pd_pull_apply _ _ _ hx]
  exact (norm_apply_le _ _).trans (hf _ (ha.maps.cds_mem x hx [v] (by simp) (by simp [hv])))

theorem shift_act (hc : Shift c) : Shift (ha.act c) :=
  ⟨by rw [← ha.star_act, hc.1], ha.pd_cap_act hc.2⟩

theorem dz (ha : Shift a) : ‖dz a‖ ≤ 1 := by
  have hv : K⁻¹ • ez ∈ b.cap := by
    simpa only [zero_add] using Axial.cap b.zero_mem_cap (norm_inv K).le
  rw [norm_pd_ez]
  trop [ha.2 _ hv]

theorem dz_act (f : TrigonometricField b) :
    ‖TrigonometricField.dz (ha.act f)‖ ≤ ‖TrigonometricField.dz f‖ := by
  rw [ha.pd_act]
  trop [ha.dz, ha.norm_act (TrigonometricField.dz f)]

lemma lip_act (hc : Shift c) (f : TrigonometricField b) :
    ‖ha.act f - hc.act f‖ ≤ ‖TrigonometricField.dz f‖ * ‖a - c‖ := by
  refine TrigonometricField.norm_le fun x hx => ?_
  rw [TrigonometricField.sub_apply, ha.app f hx, hc.app f hx]
  apply (line_bound f x ez (fun s _ => Axial.line hx s)).trans
  rw [mul_comm, ← map_sub]
  exact mul_le_mul_of_nonneg_left ((norm_cre_le _).trans ((a - c).norm_apply_le x)) (norm_nonneg _)

/-- Conjugation of transport equations. -/
lemma adv_act {p d : TrigonometricField b} (h : adv p a = ha.act d - p) (f : TrigonometricField b) :
    adv p (ha.act f) = ha.act (adv d f) := by
  have hv : dt a + (p + p * TrigonometricField.dz a) = ha.act d := by
    rw [add_comm p, ← add_assoc, ← adv_eq, h, sub_add_cancel]
  rw [adv_eq, ha.pd_act, ha.pd_act, add_assoc, mul_add, ← mul_assoc, ← add_mul,
    ← add_mul, hv, ← ha.mul_act, ← map_add, ← adv_eq]

end Shift

/-! ## Inverse shift -/

lemma move_inj (hs : ‖dz a‖ < 1) : InjOn (move a) b.dom := by
  intro x hx y _ h
  let s := cre (a x) - cre (a y)
  have e : x + s • ez = y := by
    rw [sub_smul, ← add_sub_assoc]
    exact sub_eq_of_eq_add h
  have hm := line_bound a x ez (a := s) (b' := 0) (fun _ _ => Axial.line hx _)
  rw [zero_smul, add_zero, e, zero_sub, norm_neg] at hm
  have hn : ‖s‖ ≤ ‖a x - a y‖ := by simpa only [map_sub] using norm_cre_le (a x - a y)
  have hz : ‖s‖ = 0 := by trop [hm, hn, hs]
  rwa [norm_eq_zero.mp hz, zero_smul, add_zero] at e

structure Inverse (a c : TrigonometricField b) : Prop where
  forth : Shift a
  back : Shift c
  forth_back (x : X) : x ∈ b.dom → move a (move c x) = x
  back_forth (x : X) : x ∈ b.dom → move c (move a x) = x

namespace Inverse

omit [Axial b] in
theorem symm (h : Inverse a c) : Inverse c a :=
  ⟨h.back, h.forth, h.back_forth, h.forth_back⟩

variable (h : Inverse a c)

theorem back_forth_act (f : TrigonometricField b) : h.back.act (h.forth.act f) = f := by
  refine TrigonometricField.ext fun _ hx => ?_
  rw [h.back.app _ hx, h.forth.app _ (move_mem c hx), h.forth_back _ hx]

theorem forth_back_act (f : TrigonometricField b) : h.forth.act (h.back.act f) = f :=
  h.symm.back_forth_act f

lemma adv_back {p d : TrigonometricField b}
    (ha : adv p a = h.forth.act d - p) (f : TrigonometricField b) :
    adv d (h.back.act f) = h.back.act (adv p f) := by
  rw [← h.back_forth_act (adv d _), ← h.forth.adv_act ha, h.forth_back_act]

theorem transfer {p d : TrigonometricField b}
    {L : TrigonometricField b →L[𝓒] TrigonometricField b} (hp : Solves p L)
    (ha : adv p a = h.forth.act d - p) :
    Solves d (h.back.act.comp (L.comp h.forth.act)) where
  norm f :=
    (h.back.norm_act _).trans ((hp.norm _).trans
      (mul_le_mul_of_nonneg_left (h.forth.norm_act f) (norm_nonneg _)))
  star_eq f := by
    simp only [ContinuousLinearMap.comp_apply, ← Shift.star_act, hp.star_eq]
  pre hf := h.back.pre_act (hp.pre (h.forth.pre_act hf))
  still hf := h.back.still_act (hp.still (h.forth.still_act hf))
  adv_apply hf := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      h.adv_back ha, hp.adv_apply (h.forth.still_act hf), h.back_forth_act]
  adv_left hf := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← h.forth.adv_act ha, hp.adv_left (h.forth.still_act hf), h.back_forth_act]

end Inverse

theorem Shift.inverse (ha : Shift a) (hs : ‖TrigonometricField.dz a‖ < 1) : ∃ c, Inverse a c := by
  obtain ⟨c, hc, e⟩ := solve closed_shift Shift.zero hs
    (fun _ hc => -hc.act a) (fun _ hc => (hc.shift_act ha).neg)
    (fun _ hx _ hy => by rw [← neg_sub', norm_neg]; exact hx.lip_act hy a)
  have he (x) (hx : x ∈ b.dom) : move a (move c x) = x := by
    rw [move, ← hc.app a hx, move, add_assoc, ← add_smul, ← map_add, ← TrigonometricField.add_apply,
      eq_neg_iff_add_eq_zero.mp e, TrigonometricField.zero_apply, map_zero, zero_smul, add_zero]
  exact ⟨c, ha, hc, he, fun x hx =>
    move_inj hs (move_mem c (move_mem a hx)) hx (he _ (move_mem a hx))⟩

end

/-! ## Constructing the conjugacy -/

variable [Panel b] {p d : TrigonometricField b}

/-- Forward conjugation of the material derivatives. The displacement can
be large; its cap derivatives, and especially its axial derivative, are small. -/
theorem OK.chart (h : OK p d) :
    ∃ a c, ∃ i : Inverse a c, adv p a = i.forth.act d - p := by
  have hp := h.toFlat.solves
  let step (a : TrigonometricField b) (ha : Shift a) := fld p (ha.act (d - p))
  have small := InverseSweeps.dz_small h.drift.small
  have shrinks (a) (ha : Shift a) : ‖TrigonometricField.dz (step a ha)‖ < 1 := by
    rw [hp.pd_comm h.dz (ha.pre_act h.drift.pre).still]
    trop [hp.norm (TrigonometricField.dz (ha.act (d - p))), ha.dz_act (d - p), small]
  have maps (a) (ha : Shift a) : Shift (step a ha) := by
    constructor
    · rw [hp.star_eq, ← ha.star_act, h.drift.real]
    intro v hv
    rw [hp.pd_apply v (ha.pre_act h.drift.pre).still]
    apply (hp.norm _).trans
    trop [ha.pd_cap_act (fun v hv => (h.drift.small v hv).le) v hv, h.small v hv, shrinks a ha]
  obtain ⟨a, ha, e⟩ := solve closed_shift Shift.zero small step maps (fun a ha c hc => by
    rw [← map_sub]
    apply (hp.norm _).trans
    trop [ha.lip_act hc (d - p)])
  obtain ⟨c, hi⟩ := ha.inverse (by rw [e]; exact shrinks a ha)
  refine ⟨a, c, hi, ?_⟩
  have he : ha.act p = p :=
    TrigonometricField.ext fun _ hx => (ha.app p hx).trans (h.add_ez hx _)
  rw [show adv p a = _ from congrArg (adv p) e, hp.adv_apply (ha.pre_act h.drift.pre).still,
    map_sub, he]

theorem OK.solves (h : OK p d) : Solves d (fld d) := by
  obtain ⟨_, _, hi, e⟩ := h.chart
  exact (hi.transfer h.toFlat.solves e).fld

/-! ## Sharper retarded bounds -/

variable {g : TrigonometricField b} {M : ℝ}

lemma Flat.sweep_bound (hp : Flat p) (hg : Still g) (hx : x ∈ b.dom) (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc Time.start (t x), ‖adv p g (ray p x s)‖ ≤ M) :
    ‖g x‖ ≤ ‖emissionTimescale‖ * M := by
  rcases le_total (t x) Time.start with ht | ht
  · rw [hg x hx (plain_start.mono ht), norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  rw [hp.by_ray hg hx]
  have hd := Time.ordConnected.uIcc_subset Time.start_mem (Panel.t_dom hx)
  apply (norm_intervalIntegral_le ((ray_ni p _ hx).mono hd) (by rwa [uIcc_of_le ht])).trans
  trop [Time.norm_start, Time.norm_le (Panel.t_dom hx), hM]

theorem OK.retarded (hk : OK p d) (hg : Still g)
    (hx : x ∈ b.dom) (hM : 0 ≤ M)
    (h : ∀ y ∈ b.dom, t y ≤ t x → ‖adv d g y‖ ≤ M) :
    ‖g x‖ ≤ ‖emissionTimescale‖ * M := by
  obtain ⟨a, c, hc, e⟩ := hk.chart
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ b.dom, move a y = x :=
    ⟨_, move_mem c hx, hc.forth_back x hx⟩
  rw [← hc.forth.app g hy]
  refine hk.sweep_bound (hc.forth.still_act hg) hy hM (fun s hs => ?_)
  have hz := ray_mem p hy (Time.ordConnected.out Time.start_mem (Panel.t_dom hy) hs)
  rw [hc.forth.adv_act e, hc.forth.app _ hz]
  exact h _ (move_mem a hz) (by simpa using hs.2)

end

end HarmonicTransfer.InverseSweeps

end

end OAI.MathematicalPhysics.NavierStokes
