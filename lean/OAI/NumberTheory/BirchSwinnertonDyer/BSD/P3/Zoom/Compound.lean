module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology ENNReal

namespace BSD.P3.Zoom

open Probe Probe.RAb Vol

variable {P : Probe.{0}} {L : P.RAb}

def Ratio (a b : Scale) (p : ℕ → ℤ) (x : ℝ) : Prop :=
  Tendsto (fun i => p i * (a i : ℝ) / b i) F (𝓝 x)

namespace Ratio

variable {a b c : Scale} {p q : ℕ → ℤ} {x y r s : ℝ}

lemma add (hp : Ratio a b p x) (hq : Ratio a b q y) :
    Ratio a b (p+q) (x+y) :=
  (Tendsto.add hp hq).congr fun i => by simp [add_mul, add_div]

lemma sub (hp : Ratio a b p x) (hq : Ratio a b q y) :
    Ratio a b (p-q) (x-y) :=
  (Tendsto.sub hp hq).congr fun i => by simp [sub_mul, sub_div]

lemma mul (hp : Ratio a b p x) (hq : Ratio b c q y) :
    Ratio a c (p*q) (x*y) :=
  (Tendsto.mul hp hq).congr fun i => by
    simp only [Pi.mul_apply, Int.cast_mul]
    have := b.cast_pos i
    field_simp

lemma extend (hp : Ratio a b p x) (s : Scale) :
    Ratio (a*s) (b*s) p x :=
  (Tendsto.congr (fun i => by
    simp only [mul_apply, Nat.cast_mul, ← mul_assoc, mul_div_mul_right _ _ (s.cast_pos i).ne']) hp)

lemma denominator (a q : Scale) :
    Ratio a (a*q) (fun i => q i) 1 :=
  tendsto_const_nhds.congr fun i => by
    have := a.cast_pos i
    have := q.cast_pos i
    simp only [Int.cast_natCast, mul_apply, Nat.cast_mul]
    field

def num (x : ℝ) (i : ℕ) : ℤ := ⌊x * τ i⌋

lemma numerator (a : Scale) (x : ℝ) : Ratio a (a*τ) (num x) x := by
  have t : Tendsto (fun i => (1:ℝ) / τ i) F (𝓝 0) := tendsto_const_nhds.div_atTop large
  have lower := t.const_sub x
  rw [sub_zero] at lower
  unfold Ratio num
  simp_rw [mul_apply, Nat.cast_mul, show ∀ i, (a i:ℝ) * τ i = τ i * (a i:ℝ) from fun _ => mul_comm ..,
    mul_div_mul_right _ _ (a.cast_pos _).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun i => ?_)
    fun i => (div_le_iff₀ (τ.cast_pos i)).mpr (Int.floor_le _)
  rw [le_div_iff₀ (τ.cast_pos i), sub_mul, div_mul_cancel₀ _ (τ.cast_pos i).ne']
  exact (Int.sub_one_lt_floor _).le

lemma cut_image (N : Net L) (z : ℤ) (hr : 0 ≤ r) :
    (N.cut r).image (z • 𝟙 L) ≤ N.cut (r * |(z:ℝ)|) := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg z
  · simpa using N.cut_image_nsmul hr n
  simp
  exact (Part.neg_mono (N.cut_image_nsmul hr n)).trans_eq (N.neg _)

def pay (L : P.RAb) (p : ℕ → ℤ) : Star L ⟶ Star L :=
  transferMap fun i => p i • 𝟙 L

lemma pay_nat (q : Scale) :
    pay L (fun i => q i) = stretch L q := by
  simp only [pay, stretch, natCast_zsmul]

variable (N : Net L)

lemma cut (hp : Ratio a b p x) (hr : 0 ≤ r) (hs : |x| * r < s) :
    ((N.zoom a).cut r).image (pay L p) ≤ (N.zoom b).cut s := by
  rw [Net.cut_zoom, pay, transfer, transferMap, ← Part.star_image]
  apply Part.star_mono_eventually
  unfold Ratio at hp
  filter_upwards [(hp.abs.mul_const r).eventually (gt_mem_nhds hs)] with i hi
  have ha := a.cast_pos i
  have hb := b.cast_pos i
  change |(p i:ℝ) * _ / _| * r < _ at hi
  rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hb, div_mul_eq_mul_div,
    div_lt_iff₀ hb] at hi
  refine (cut_image N _ (mul_nonneg hr ha.le)).trans (N.mono ?_)
  exact (le_of_eq (by ring)).trans hi.le

lemma on_hull (hp : Ratio a b p x) :
    Subobject.MapsTo (pay L p) (N.zoom a).hull (N.zoom b).hull := by
  rw [Subobject.MapsTo, ← Subobject.part_le_iff, Subobject.part_push,
    (N.zoom a).hull_part, Part.image_iSup]
  refine iSup_le fun r => ?_
  rcases le_total r 0 with hr|hr
  · rw [(N.zoom a).nonpos hr, Part.image_bot]
    exact bot_le
  exact (hp.cut N hr (lt_add_one _)).trans ((N.zoom b).cut_le _)

def lift (hp : Ratio a b p x) : (N.zoom a).D ⟶ (N.zoom b).D :=
  (hp.on_hull N).restrict

@[reassoc] lemma left (hp : Ratio a b p x) :
    hp.lift N ≫ (N.zoom b).inc = (N.zoom a).inc ≫ pay L p :=
  (hp.on_hull N).restrict_arrow

lemma contraction (hp : Ratio a b p x) (hr : 0 ≤ r) :
    (((N.zoom a).balls.ball r).preimage (N.zoom a).π).image (hp.lift N) ≤
      ((N.zoom b).balls.ball (|x| * r)).preimage (N.zoom b).π := by
  rw [(N.zoom b).pre (mul_nonneg (abs_nonneg _) hr)]
  refine le_iInf₂ fun s hs => ?_
  have lim : Tendsto id (𝓝[>] r) (𝓝 r) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, e⟩ := ((show ∀ᶠ t in 𝓝[>] r, r < t from self_mem_nhdsWithin).and
    ((lim.const_mul |x|).eventually (gt_mem_nhds hs))).exists
  refine (Part.image_mono _ ((N.zoom a).pre_le hr ht)).trans ?_
  conv_rhs => rw [Net.slice]
  rw [← Part.image_le_iff_le_preimage, ← Part.image_comp, hp.left,
    Part.image_comp, Net.image_slice]
  exact hp.cut N (hr.trans (le_of_lt ht)) e

lemma on_tiny (hp : Ratio a b p x) :
    Subobject.MapsTo (hp.lift N) (N.zoom a).tiny (N.zoom b).tiny := by
  rw [Subobject.MapsTo, ← Subobject.part_le_iff, Subobject.part_push]
  simpa [Net.ker] using hp.contraction N (le_refl 0)

/-- Paying ratio p, at scale b this represents a factor x. -/
def step (hp : Ratio a b p x) : (N.zoom a).X ⟶ (N.zoom b).X :=
  (hp.on_tiny N).quot

@[reassoc] lemma right (hp : Ratio a b p x) :
    (N.zoom a).π ≫ hp.step N = hp.lift N ≫ (N.zoom b).π :=
  (hp.on_tiny N).proj_quot

lemma ball (hp : Ratio a b p x) (hr : 0 ≤ r) :
    (N.zoom a).balls.ball r ≤ ((N.zoom b).balls.ball (|x| * r)).preimage (hp.step N) := by
  rw [← Part.preimage_le_preimage_iff (N.zoom a).π, ← Part.preimage_comp, hp.right,
    Part.preimage_comp, ← Part.image_le_iff_le_preimage]
  exact hp.contraction N hr

lemma step_zero (hp : Ratio a b p x) (hx : x = 0) :
    hp.step N = 0 := by
  suffices e : (⊤ : (N.zoom a).X.Part) ≤ Part.preimage ⊥ (hp.step N) by
    ext U t
    exact e (show (⊤ : (N.zoom a).X.Part) t from trivial)
  rw [← (N.zoom a).balls.exhaust]
  refine iSup_le fun r => ?_
  rcases le_total 0 r with hr | hr
  · subst x
    simpa using hp.ball N hr
  rw [Balls.ball_nonpos _ hr]
  exact bot_le

lemma step_add (hp : Ratio a b p x) (hq : Ratio a b q y) :
    (hp.add hq).step N = hp.step N + hq.step N := by
  have e : pay L (p+q) = pay L p + pay L q := by
    simp only [pay, transferMap, Pi.add_apply, add_smul, starMap_add]
  have e' : (hp.add hq).lift N = hp.lift N + hq.lift N := by
    rw [← cancel_mono (N.zoom b).inc, Preadditive.add_comp, left, left, left, e,
      Preadditive.comp_add]
  rw [← cancel_epi (N.zoom a).π, Preadditive.comp_add, right, right, right, e',
    Preadditive.add_comp]

lemma step_congr (hp : Ratio a b p x) (hq : Ratio a b q y) (e : p = q) (e' : x = y) :
    hp.step N = hq.step N := by subst_vars; rfl

/-- Steps giving the same factor are equal, even without growth assumptions. -/
lemma step_eq (hp : Ratio a b p x) (hq : Ratio a b q y) (e : x = y) :
    hp.step N = hq.step N := by
  rw [hp.step_congr N ((hp.sub hq).add hq) (sub_add_cancel _ _).symm
      (sub_add_cancel _ _).symm,
    (hp.sub hq).step_add N hq, (hp.sub hq).step_zero N (sub_eq_zero.mpr e), zero_add]

lemma step_mul (hp : Ratio a b p x) (hq : Ratio b c q y) :
    (hp.mul hq).step N = hp.step N ≫ hq.step N := by
  have e : pay L (p*q) = pay L p ≫ pay L q := by
    unfold pay transferMap
    rw [← starMap_comp]
    simp [← smul_assoc, mul_comm]
  have e' : (hp.mul hq).lift N = hp.lift N ≫ hq.lift N := by
    rw [← cancel_mono (N.zoom c).inc, Category.assoc, left, left, left_assoc, e]
  rw [← cancel_epi (N.zoom a).π, right, right_assoc, right, e', Category.assoc]

end Ratio

namespace Net

variable (N : Net L) (a q : Scale)

/-- Scale change by the positive integral factor q. -/
def denom : (N.zoom a).X ⟶ (N.zoom (a*q)).X := (Ratio.denominator a q).step N

variable {N}

lemma Homog.denom (hN : N.Homog) {r : ℝ} (hr : 0 ≤ r) :
    ((N.zoom (a*q)).balls.ball r).preimage (N.denom a q) = (N.zoom a).balls.ball r := by
  have H {s : ℝ} (hs : 0 < s) :
      ((N.zoom (a*q)).cut s).preimage (stretch L q) = (N.zoom a).cut s := by
    rw [cut_zoom, cut_zoom]
    unfold transfer stretch transferMap
    rw [← Part.star_preimage]
    congr 1
    funext i
    rw [mul_apply, Nat.cast_mul, ← mul_assoc, hN _ (q.pos i) (mul_pos hs (a.cast_pos i))]
  have inj : Function.Injective (fun A => Part.preimage A (N.zoom a).π) :=
    (show Function.LeftInverse (fun X => Part.image X (N.zoom a).π) _ from
      fun _ => Part.image_preimage_of_epi ..).injective
  apply inj
  dsimp only
  rw [Net.denom, ← Part.preimage_comp,
    Ratio.right, Part.preimage_comp, pre _ hr, pre _ hr]
  simp only [Part.preimage_iInf]
  refine iInf_congr fun _ => iInf_congr fun hs => ?_
  rw [slice, ← Part.preimage_comp, Ratio.left, Ratio.pay_nat, Part.preimage_comp, H (hr.trans_lt hs)]
  rfl

lemma Homog.mono_denom (hN : N.Homog) : Mono (N.denom a q) := by
  have H := hN.denom a q (le_refl 0)
  simp at H
  rw [← Subobject.kernel_eq_bot_iff]
  apply Subobject.part_injective
  rw [Subobject.part_kernel, Subobject.part_bot]
  exact H

lemma Profile.epi_denom (g : N.Profile) (ha : a.Large) :
    Epi (N.denom a q) := by
  let M := N.zoom a
  let T := N.zoom (a*q)
  let hp := Ratio.denominator a q
  have lift : (⊤ : T.D.Part) ≤
      (Part.preimage ⊥ T.π) + Part.image ⊤ (hp.lift N) := by
    rw [← T.exhaust]
    refine iSup_le fun r => ?_
    rcases le_or_gt r 0 with hr|hr
    · rw [T.slice_nonpos hr]
      exact bot_le
    rw [← Part.image_le_image_iff T.inc, T.image_slice, Part.image_add]
    have d := g.divide ha q hr
    rw [N.tight_zoom _ (le_refl 0), Balls.ball_zero] at d
    refine d.trans (add_le_add le_rfl ?_)
    rw [← Part.image_comp, hp.left, Ratio.pay_nat, Part.image_comp]
    exact Part.image_mono _ (M.cut_le _)
  have l := Part.image_mono T.π lift
  rw [Part.image_top, Part.image_add, Part.image_preimage_of_epi, ← Part.image_comp,
    ← hp.right, Part.image_comp, Part.image_top, Part.bot_eq_zero, zero_add] at l
  rw [← Subobject.image_eq_top_iff]
  apply Subobject.part_injective
  rw [Subobject.part_image, Subobject.part_top]
  exact top_unique l

namespace Profile

variable {a q} (g : N.Profile) (ha : a.Large)

include g ha

lemma iso_denom (q : Scale) : IsIso (N.denom a q) := by
  have := g.homog.mono_denom a q
  have := g.epi_denom a q ha
  exact isIso_of_mono_of_epi _

/-- Scalar multiplication, by representing over internal fractions and
then using the invertibility of the denominator. -/
def act (x : ℝ) : (N.zoom a).X ⟶ (N.zoom a).X :=
  letI := g.iso_denom ha τ
  (Ratio.numerator a x).step N ≫ inv (N.denom a τ)

lemma act_spec (x : ℝ) : g.act ha x ≫ N.denom a τ = (Ratio.numerator a x).step N := by
  have := g.iso_denom ha τ
  simp [act]

/-- The fraction prescription. In particular take `hp` representing a
denominator into the new scale `c` (`y=1`); then `hq` has to represent the
desired factor x. Pass to a common denominator to prove the formula. -/
lemma pay {c : Scale} {p q : ℕ → ℤ} {x y z : ℝ}
    (hp : Ratio a c p y) (hq : Ratio a c q z) (e : x*y = z) :
    g.act ha x ≫ hp.step N = hq.step N := by
  have := g.homog.mono_denom c τ
  have square : hp.step N ≫ N.denom c τ = N.denom a τ ≫ (hp.extend τ).step N := by
    rw [denom, denom, ← Ratio.step_mul, ← Ratio.step_mul]
    exact Ratio.step_eq _ _ _ (mul_comm _ _)
  rw [← cancel_mono (N.denom c τ), Category.assoc, square, ← Category.assoc,
    g.act_spec, denom, ← Ratio.step_mul, ← Ratio.step_mul]
  exact Ratio.step_eq _ _ _ (by rw [mul_one, e])

def scalars : Scalars ℝ (N.zoom a).X where
  toFun := g.act ha
  zero' := by
    have := g.iso_denom ha τ
    rw [← cancel_mono (N.denom a τ), g.act_spec, zero_comp]
    exact Ratio.step_zero _ _ rfl
  one' := by
    have := g.iso_denom ha τ
    rw [← cancel_mono (N.denom a τ), g.act_spec, Category.id_comp, denom]
    exact Ratio.step_eq _ _ _ rfl
  add' x y := by
    have := g.iso_denom ha τ
    rw [← cancel_mono (N.denom a τ), Preadditive.add_comp, act_spec, act_spec, act_spec,
      ← Ratio.step_add]
    exact Ratio.step_eq _ _ _ rfl
  mul' x y := by
    have := g.iso_denom ha τ
    rw [← cancel_mono (N.denom a τ), act_spec, Category.assoc, act_spec]
    exact (g.pay ha _ _ (mul_comm _ _)).symm

/-- Real realization. -/
@[instance_reducible]
def ban : Ban ℝ P.up where
  obj := (N.zoom a).X
  gauge := {
    toGauge := N.gauge a
    rightCont := (N.zoom a).right
    scalar := g.scalars ha
    scalar_ball := by
      intro x r
      change (N.zoom a).balls.ball r ≤
        ((N.zoom a).balls.ball (|x| * r)).preimage (g.act ha x)
      rcases le_total r 0 with hr|hr
      · rw [Balls.ball_nonpos _ hr]
        exact bot_le
      rw [← g.homog.denom a τ (mul_nonneg (abs_nonneg _) hr),
        ← Part.preimage_comp, act_spec]
      exact Ratio.ball _ _ hr
  }

end Profile
end Net
end BSD.P3.Zoom

end OAI.NumberTheory.BirchSwinnertonDyer
