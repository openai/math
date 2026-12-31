module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Asym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd

/-!
# Splitting rigidity

Sense.3–4. The algebraic heart of dark probe detection.

* `Frame.linear`, `Frame.quadratic`: testing tensors on a small null patch.
* `Readout.single`: split-comparison equations imply common affine readings.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer

set_option autoImplicit false

open scoped Dominance Est Price VDom
open Poly Mat
open scoped EstAuto Accelerate FastAdditive

attribute [local simp] Mat.bil_add_left Mat.bil_add_right Mat.bil_sub_left Mat.bil_sub_right

/-! ## Polynomial preliminaries -/
section
variable {d : ℕ}

private def nodes (d : ℕ) (i : Fin (d+1)) : ℝ := i.val

private lemma nodes_inj : Function.Injective (nodes d) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)

/-- Complement to `Poly.extrapolate`, for *small* arguments: bound
the gain on the difference from the value at zero. -/
private lemma extrapolate_small
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Scale} {a b : ℝ}
    {f : ℋ (ℝ → E)} {z : Fin (d + 1) → ℝ} (hf : Ev (Uni d f))
    (hz : Function.Injective z) (h : ∀ j, J.Bd b (f (z j)))
    {t : ℋ ℝ} (ht : J.Bd a t) (ha : a ≤ 0) :
    J.Bd (a+b) (f t - f 0) := by
  have he : Ev ((∑ j, (weight z t j - weight z 0 j) • f (z j)) = f t - f 0) := by
    evt [hf]
    simp only [sub_smul, Finset.sum_sub_distrib, ← hf.interp hz]
  refine Scale.Bd.congr (Scale.Bd.sum _ fun j _ => Scale.Bd.smul ?_ (h j)) he
  simp only [weight, ← Finset.sum_sub_distrib, ← sub_mul]
  refine Scale.Bd.sum _ fun i _ => ((Scale.Bd.mul ?_ (J.const_bd _)).mono (add_zero a).le)
  by_cases hi : i.val = 0
  · simpa [hi] using Scale.Bd.zero (K := J) (b := a) (E := ℝ)
  simp only [zero_pow hi, sub_zero]
  have h1 : (1 : ℝ) ≤ i.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi)
  exact (ht.pow _).mono (by simpa using mul_le_mul_of_nonpos_left h1 ha)

private def form (B : Mat 4) : X 4 →ₗ[ℝ] X 4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ B.bil (by simp) (by simp) (by simp) (by simp)

private lemma lin_poly (B : Mat 4) (v : X 4) : Map 1 (fun y => B.bil v y) :=
  Map.id.linear (form B v)

private lemma quad_poly (B : Mat 4) : Map 2 (fun y => B.bil y y) :=
  Map.id.bilinear Map.id (form B)

private lemma quad (B : ℋ (Mat 4)) : Ev (Map 2 (fun y => B.bil y y)) := by
  evt []; exact quad_poly _

end

variable [Epoch]

/-! ## Continuation

Covectors live in the same fixed coordinate space; `m` pairs them
(the inverse metric). Three sides `i` have beam covectors `A i`. We
first give the polynomial continuation off a tiny null patch.
-/

/-- Near-central test covectors. -/
structure Patch (m : ℋ (Mat 4)) (p y : ℋ (X 4)) : Prop where
  dist : K.Bd (-2*j) (y-p)
  null : Ev (m.bil y y = 0)

/-- Tame points of the plane orthogonal to the beam covector. -/
structure On (m : ℋ (Mat 4)) (A x : ℋ (X 4)) : Prop where
  bd : K.Bd 0 x
  orth : Ev (m.bil A x = 0)

/-- Central ray and three beam covectors in nondegenerate position. -/
structure Frame (m : ℋ (Mat 4)) (p : ℋ (X 4)) (A : ℋ (Fin 3 → X 4)) : Prop where
  bd : K.Bd 0 m
  symm : Ev m.Symm
  center : On m p p
  beam (i) : On m (A i) (A i)
  gap (i) : K.Lo 0 (m.bil (A i) p)
  cross {i k : Fin 3} (hne : i ≠ k) : K.Lo 0 (m.bil (A i) (A k))

variable {m : ℋ (Mat 4)} {A : ℋ (Fin 3 → X 4)}
  {p x y : ℋ (X 4)} {i k : Fin 3} {d : ℕ} {e : ℝ}

namespace On
omit [Epoch]
variable {B : ℋ (X 4)}

lemma zero : On m B 0 := ⟨.zero, Ev.all (Mat.bil_zero_right ..)⟩

lemma add (hx : On m B x) (hy : On m B y) : On m B (x+y) := by
  refine ⟨hx.bd.add hy.bd, ?_⟩
  evt [hx.orth, hy.orth] with a b
  simp [a, b]

lemma sub (hx : On m B x) (hy : On m B y) : On m B (x-y) := by
  refine ⟨hx.bd.sub hy.bd, ?_⟩
  evt [hx.orth, hy.orth] with a b
  simp [a, b]

lemma smul (hx : On m B x) {r : ℋ ℝ} (hr : K.Bd 0 r) : On m B (r • x) := by
  refine ⟨(hr.smul hx.bd).mono (by simp), ?_⟩
  evt [hx.orth] with a
  simp [a]

end On

lemma Patch.bd (hy : Patch m p y) (hp : K.Bd 0 p) : K.Bd 0 y := by
  have hj : 0 < j := Epoch.tiny_pos _
  vdom [hy.dist, hp, hj]

/-- The exponent after polynomial continuation. -/
@[expose, price_unfold] def loss (d : ℕ) (e : ℝ) : ℝ := 2*j*((3*d : ℕ) : ℝ) + e

/-- A tame null up to which all polynomial tests can be continued. -/
private structure Reach (m : ℋ (Mat 4)) (p y : ℋ (X 4)) : Prop extends On m y y where
  test {d : ℕ} {e : ℝ} {F : ℋ (X 4 → ℝ)} : Ev (Map d F) →
    (∀ z : ℋ (X 4), Patch m p z → K.Bd e (F z)) →
    K.Bd (loss d e) (F y)

/-- Continue along a cubic curve on the null cone by univariate extrapolation. -/
private lemma reach_curve (c : ℋ (ℝ → X 4))
    (hc : Ev (Uni 3 c))
    (on : ∀ t : ℋ ℝ, K.Bd 0 t → On m (c t) (c t)) (start : Ev (c 0 = p))
    (endpt : Ev (c 1 = y)) :
    Reach m p y := by
  have hy := on 1 (K.const_bd _)
  refine ⟨⟨hy.bd.congr endpt, by evt [endpt, hy.orth] with he hh; rwa [← he]⟩, ?_⟩
  intro d e F hp hF
  let r : ℋ ℝ := K.val ^ (-2*j)
  have hr : K.Mag (-2*j) r := K.pow_mag _
  have hu : Ev (Uni (3*d) (fun t => F (c (r*t)))) := by
    evt [hp, hc]
    exact hp (hc.comp (Uni.id.const_smul r))
  have hi : K.Bd (2*j) r⁻¹ := by dominance only [hr]
  have hj : 0 < j := Epoch.tiny_pos _
  have hn : -2*j ≤ 0 := by linarith only [hj]
  have h (t : ℋ ℝ) (ht : K.Bd (-2*j) t) : Patch m p (c t) := by
    refine ⟨?_, (on _ (ht.mono hn)).orth⟩
    refine ((extrapolate_small hc nodes_inj
      (fun _ => (on _ (K.const_bd _)).bd) ht hn).mono (add_zero _).le).congr ?_
    evt [start]; rw [start]
  refine (extrapolate hu nodes_inj (fun i => hF _ (h _ (by vdom [hr]))) hi (by positivity)).congr ?_
  evt [endpt, hr.2.ne_zero] with endpt hn
  rw [mul_inv_cancel₀ hn, endpt]

/-- Quadratic projection to the null cone from beam `a`. -/
private def cone (m : Mat 4) (a x : X 4) : X 4 :=
  m.bil a x • x + m.bil x x • ((-2⁻¹ : ℝ) • a)

/-- Core continuation lemma. In cone parameters, interpolate by a
segment from the patch center to the desired point. -/
private lemma Frame.reach (H : Frame m p A) (i : Fin 3)
    (hx : K.Bd 0 x) {r : ℋ ℝ} (hr : K.Bd 0 r) (hy : Ev (r • cone m (A i) x = y)) :
    Reach m p y := by
  let s : ℋ ℝ := (m.bil (A i) p)⁻¹
  refine reach_curve (fun t => (s+t*(r-s)) • cone m (A i) (p+t • (x-p))) ?_ ?_ ?_ ?_
  · evt []
    have hc : Map 2 (cone m (A i)) :=
      ((lin_poly m _).smul .id).add ((quad_poly m).smul_const _)
    exact ((Uni.const s).add (Uni.id.smul_const _)).smul (hc.line ..)
  · intro t ht
    constructor
    · have hp := H.center.bd
      have ha := (H.beam i).bd
      have hm := H.bd
      have hg := H.gap i
      have hs : K.Bd 0 s := by unfold s; est
      have hv : K.Bd 0 (p+t • (x-p)) := by est
      unfold cone; est
    · evt [H.symm, (H.beam i).orth] with hm ha
      generalize p+t • (x-p) = v
      have : m.bil (cone m (A i) v) (cone m (A i) v) = 0 := by
        simp only [cone, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
          smul_eq_mul, hm.bil v (A i), ha]
        ring
      simp [this]
  · evt [H.center.orth, (H.gap i).ne_zero] with hp hn
    simp [cone, hp, s, smul_smul, hn]
  · simpa

private lemma Frame.reach_beam (H : Frame m p A) (i : Fin 3) {r : ℋ ℝ} (hr : K.Bd 0 r) :
    Reach m p (r • A i) := by
  obtain ⟨k, hk⟩ := exists_ne i
  have hg := H.cross hk
  refine H.reach k (H.beam i).bd (r := r / m.bil (A k) (A i)) (by est) ?_
  evt [hg.ne_zero, (H.beam i).orth] with h hn
  simp [cone, hn, smul_smul, h]

/-- Reachable by sliding along a beam. -/
private lemma Frame.nullify (H : Frame m p A) (i : Fin 3) (hx : K.Bd 0 x)
    (hix : K.Lo 0 (m.bil (A i) x)) :
    ∃ b : ℋ ℝ, K.Bd 0 b ∧ Reach m p (x+b • A i) := by
  have hm := H.bd
  have hr : K.Bd 0 (m.bil (A i) x)⁻¹ := by est
  refine ⟨(m.bil (A i) x)⁻¹ * (m.bil x x * -2⁻¹), by est, H.reach i hx hr ?_⟩
  evt [hix.ne_zero] with hn
  simp [cone, smul_add, smul_smul, hn]

omit [Epoch] in
private lemma gap_remove {f : ℋ (ℝ → ℝ)} {a b : ℋ ℝ} (hb : K.Lo 0 b)
    (hf : Ev (Uni d f))
    (h : ∀ t : ℝ, K.Lo 0 (a+t*b) → K.Bd e (f t)) : K.Bd e (f 0) := by
  by_cases ha : K.Lo 0 a
  · exact h 0 (by simpa)
  have hn : Function.Injective (fun i => nodes d i + 1) :=
    fun _ _ hi => nodes_inj (add_right_cancel hi)
  refine (extrapolate hf hn (fun i => h _ ?_) (a := 0) .zero le_rfl).mono (by simp)
  have : nodes d i + 1 ≠ 0 := by unfold nodes; positivity
  vdom [hb, ha, K.const_mag this]

/-- Slide trick. To estimate a polynomial at a tame point, we can assume
the point `y` being tested admits a slide to a reachable null: `y + b • B`
for some tame `b`, with `B` a specified beam. Also works when testing only
on the plane of another beam.

Proof: by interpolation along that other beam, we may test just at points
with unit pairing with `B`. -/
private lemma Frame.slide (H : Frame m p A) (hne : i ≠ k)
    {F : ℋ (X 4 → ℝ)} (hF : Ev (Map d F)) (hx : K.Bd 0 x)
    (h : ∀ y : ℋ (X 4), K.Bd 0 y → (On m (A i) x → On m (A i) y) →
      ∀ b : ℋ ℝ, K.Bd 0 b → Reach m p (y+b • A k) → K.Bd e (F y)) :
    K.Bd e (F x) := by
  have hf : Ev (Uni d (fun t => F (x + t • A i))) := by
    evt [hF]
    exact hF.line _ _
  suffices K.Bd e (F (x + (0 : ℝ) • A i)) by simpa
  refine gap_remove (a := m.bil (A k) x) (H.cross hne.symm) hf ?_
  intro t ht
  have hz := (H.beam i).smul (K.const_bd t)
  have hy := hx.add hz.bd
  obtain ⟨b, hb, hr⟩ := H.nullify k hy (by simpa)
  exact h _ hy (fun hx => hx.add hz) b hb hr

private lemma Frame.reach_self (H : Frame m p A) (i : Fin 3) : Reach m p (A i) := by
  simpa using H.reach_beam i (r := 1) (by est)

/-! ## Tensor testing -/
namespace Frame

variable (H : Frame m p A) {B : ℋ (Mat 4)}
include H

/-- Linear test small on the patch is small everywhere. -/
lemma linear {v : ℋ (X 4)}
    (h : ∀ y : ℋ (X 4), Patch m p y → K.Bd e (B.bil v y))
    (hx : K.Bd 0 x) :
    K.Bd (loss 1 e) (B.bil v x) := by
  have hp : Ev (Map 1 (fun y => B.bil v y)) := by evt []; exact lin_poly ..
  refine H.slide (by decide : (1 : Fin 3) ≠ 0) hp hx ?_
  intro y _ _ b hb hr
  simpa using (hr.test hp h).sub ((H.reach_beam 0 hb).test hp h)

variable (hs : Ev B.Symm) (h : ∀ y : ℋ (X 4), Patch m p y → K.Bd e (B.bil y y))
include hs h

/-- Testing at two reachable nulls. -/
private lemma delta {b : ℋ ℝ} (hb : K.Bd 0 b) (hr : Reach m p (x+b • A i)) :
    K.Bd (loss 2 e) (B.bil x x + 2*b * B.bil (A i) x) := by
  refine ((hr.test (quad B) h).sub ((H.reach_beam i hb).test (quad B) h)).congr ?_
  evt [hs]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
    smul_eq_mul, hs.bil x (A i)]
  ring

/-- After eliminating the slide parameter. -/
private def debt (m B : Mat 4) (v x : X 4) : ℝ :=
  m.bil v x * B.bil x x - m.bil x x * B.bil v x

private lemma cubic (i : Fin 3) (hx : K.Bd 0 x) :
    K.Bd (loss 2 e) (debt m B (A i) x) := by
  have hD : Ev (Map 3 (debt m B (A i))) := by
    evt []
    exact ((lin_poly ..).mul (quad_poly ..)).sub ((quad_poly ..).mul (lin_poly ..))
  obtain ⟨k, hk⟩ := exists_ne i
  refine H.slide hk hD hx ?_
  intro y hy _ b hb hr
  have ha := H.bd.bil (H.beam i).bd hy
  refine ((ha.mul (H.delta hs h hb hr)).mono (by simp)).congr ?_
  evt [H.symm, (H.beam i).orth, hr.orth] with hm ha hr
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
    smul_eq_mul, hm.bil y (A i), ha] at hr
  unfold debt
  linear_combination (B.bil (A i) y) * hr

variable (hne : i ≠ k) (hzero : Ev (B.bil (A i) (A k) = 0))
include hne hzero

/-- Polarize debt for beam i: take the linear-in-x part around beam k.
By the zero cross test this isolates the k-slot, modulo the already controlled
self-test on beam k. -/
private lemma slot (hx : K.Bd 0 x) :
    K.Bd (loss 2 e) (B.bil (A k) x) := by
  have hk := (H.reach_self k).test (quad B) h
  have hp₁ := H.cubic hs h i ((H.beam k).bd.add hx)
  have hp₂ := H.cubic hs h i ((H.beam k).bd.sub hx)
  have hp₃ := H.cubic hs h i hx
  have hp₄ := (H.bd.bil (H.beam i).bd hx).mul hk
  suffices K.Bd (loss 2 e) (4 * m.bil (A i) (A k) * B.bil (A k) x) by
    vdom [this, H.cross hne]
  have hr := hp₃.add (hp₄.mono (by simp))
  refine ((hp₁.sub hp₂).sub (hr.add hr)).congr ?_
  evt [hs, hzero, (H.beam k).orth] with hs hz hn
  simp only [debt, bil_add_left, bil_add_right, bil_sub_left, bil_sub_right,
    hs.bil x (A k), hn, hz]
  ring

private lemma diag (hx : K.Bd 0 x) :
    K.Bd (loss 2 e) (B.bil x x) := by
  refine H.slide hne (F := fun y => B.bil y y) (quad B) hx ?_
  intro y hy _ b hb hr
  vdom [H.delta hs h hb hr, H.slot hs h hne hzero hy, hb]

/-- Quadratic tensor tested on null patch. Its multiple of
the pairing has been subtracted off by making a cross test zero. -/
lemma quadratic (hx : K.Bd 0 x) (hy : K.Bd 0 y) :
    K.Bd (loss 2 e) (B.bil x y) := by
  have hd := H.diag hs h hne hzero (hx.add hy)
  suffices K.Bd (loss 2 e) (2 * B.bil x y) by vdom [this]
  refine ((hd.sub (H.diag hs h hne hzero hx)).sub (H.diag hs h hne hzero hy)).congr ?_
  evt [hs]
  simp only [bil_add_left, bil_add_right, hs.bil y x]
  ring

end Frame

/-! ## Splitting rigidity -/

/-- `y=s+t`, with each summand orthogonal to its side. -/
structure Split (m : ℋ (Mat 4)) (A : ℋ (Fin 3 → X 4)) (y : ℋ (X 4))
    (i k : Fin 3) (s t : ℋ (X 4)) : Prop where
  ne : i ≠ k
  fst : On m (A i) s
  snd : On m (A k) t
  sum : Ev (s+t = y)

omit [Epoch] in
lemma Split.swap {s t : ℋ (X 4)} (hs : Split m A y i k s t) : Split m A y k i t s :=
  ⟨hs.ne.symm, hs.snd, hs.fst, by evt [hs.sum] with h; rwa [add_comm]⟩

/-- For any two splits summing to this wave covector, the read sums agree. -/
@[expose] def Balanced (m : ℋ (Mat 4)) (A : ℋ (Fin 3 → X 4))
    (F : ℋ (Fin 3 → X 4 → ℝ)) (e : ℝ) (y : ℋ (X 4)) : Prop :=
  ∀ ⦃i k i' k' : Fin 3⦄ ⦃s t s' t' : ℋ (X 4)⦄, Split m A y i k s t → Split m A y i' k' s' t' →
    K.Bd e (F i s + F k t - (F i' s' + F k' t'))

/-- Polynomial readouts passing the patch tests. -/
structure Readout (m : ℋ (Mat 4)) (p : ℋ (X 4)) (A : ℋ (Fin 3 → X 4))
    (F : ℋ (Fin 3 → X 4 → ℝ)) (d : ℕ) (e : ℝ) : Prop extends Frame m p A where
  poly (i : Fin 3) : Ev (Map d (F i))
  balanced (y : ℋ (X 4)) : Patch m p y → Balanced m A F e y

/-- Fixed linear split, right summand. -/
@[expose] def right (m : Mat 4) (a b : X 4) : X 4 →ₗ[ℝ] X 4 where
  toFun y := (m.bil a y * (m.bil a b)⁻¹) • b
  map_add' := by simp [add_mul, add_smul]
  map_smul' := by simp [mul_assoc, smul_smul]

@[expose] def left (m : Mat 4) (a b : X 4) : X 4 →ₗ[ℝ] X 4 :=
  LinearMap.id - right m a b

/-- Read sum on the fixed split for pair 0,1. Centered by its value at zero. -/
@[expose] def testLin (m : Mat 4) (A : Fin 3 → X 4) (F : Fin 3 → X 4 → ℝ)
    (x : X 4) : ℝ :=
  F 0 (left m (A 0) (A 1) x) + F 1 (right m (A 0) (A 1) x) - (F 0 0 + F 1 0)

/-- The vector field from the split fit (here at a single event). -/
@[expose] def fit (m : Mat 4) (A : Fin 3 → X 4) (F : Fin 3 → X 4 → ℝ) : X 4 :=
  fun n => testLin m A F (axis _ n)

section
omit [Epoch]

lemma right_apply (m : Mat 4) (a b y : X 4) :
    right m a b y = (m.bil a y * (m.bil a b)⁻¹) • b := rfl

lemma left_apply (m : Mat 4) (a b y : X 4) : left m a b y = y - right m a b y := rfl

lemma Frame.split (H : Frame m p A) (hne : i ≠ k) (hy : K.Bd 0 y) :
    Split m A y i k (left m (A i) (A k) y) (right m (A i) (A k) y) := by
  have hr : On m (A k) (right m (A i) (A k) y) := by
    have hb := H.bd.bil (H.beam i).bd hy
    exact (H.beam k).smul (by dominance only [hb, H.cross hne])
  refine ⟨hne, ⟨hy.sub hr.bd, ?_⟩, hr, Ev.all (sub_add_cancel ..)⟩
  evt [(H.cross hne).ne_zero] with hn
  simp [left_apply, right_apply, hn]

private lemma Split.shift {s t : ℋ (X 4)} (hs : Split m A x i k s t)
    (H : Frame m p A) (hy : K.Bd 0 y) :
    Split m A y i k (s + left m (A i) (A k) (y-x)) (t + right m (A i) (A k) (y-x)) := by
  have hx : K.Bd 0 x := (hs.fst.bd.add hs.snd.bd).congr hs.sum
  have h := H.split hs.ne (hy.sub hx)
  refine ⟨hs.ne, hs.fst.add h.fst, hs.snd.add h.snd, ?_⟩
  evt [hs.sum, h.sum] with h₁ h₂
  rw [add_add_add_comm, h₁, h₂, add_sub_cancel]

private lemma read_poly {F G : X 4 → ℝ} (m : Mat 4) (a b x s t : X 4)
    (hf : Map d F) (hg : Map d G) :
    Map d (fun y => F (s + left m a b (y-x)) + G (t + right m a b (y-x))) := by
  have hp := Map.id.sub (Map.const x)
  have h₁ := hf.comp ((Map.const s).add (hp.linear (left m a b)))
  have h₂ := hg.comp ((Map.const t).add (hp.linear (right m a b)))
  simpa using h₁.add h₂

/-- Decompose y on beam plane i into pieces, still on plane i, belonging
to planes k and l respectively. Use a dual to the last beam. -/
private lemma Frame.decompose (H : Frame m p A) {l : Fin 3} (hil : i ≠ l)
    (hkl : k ≠ l) (hy : K.Bd 0 y) :
    ∃ z : ℋ (X 4), On m (A i) z ∧ On m (A k) z ∧ On m (A l) (y-z) := by
  let z : ℋ (X 4) :=
    (m.bil (A l) y / (2*m.bil (A i) (A l)*m.bil (A k) (A l))) •
      (m.bil (A k) (A l) • A i + m.bil (A i) (A l) • A k - m.bil (A i) (A k) • A l)
  have ha := H.cross hil
  have hb := H.cross hkl
  have hz : K.Bd 0 z := by
    have hm := H.bd
    have hi := (H.beam i).bd
    have hk := (H.beam k).bd
    have hl := (H.beam l).bd
    unfold z
    est
  refine ⟨z, ⟨hz, ?_⟩, ⟨hz, ?_⟩, hy.sub hz, ?_⟩
  · evt [(H.beam i).orth] with hi
    simp [z, hi, mul_comm]
  · evt [H.symm, (H.beam k).orth] with hs hk
    simp [z, hk, hs.bil (A k) (A i), mul_comm]
  · evt [H.symm, (H.beam l).orth, ha.ne_zero, hb.ne_zero] with hs hd ha hb
    simp only [z, bil_sub_right, bil_smul_right, bil_add_right, smul_eq_mul,
      hs.bil (A l) (A i), hs.bil (A l) (A k), hd]
    field_simp
    ring

end

namespace Readout
variable {F : ℋ (Fin 3 → X 4 → ℝ)} (H : Readout m p A F d e)
include H

/-- Continue balance: extend each split affinely, and test the resulting polynomial. -/
private lemma extend (hx : Reach m p x) :
    Balanced m A F (loss d e) x := by
  intro i k i' k' s t s' t' hs hs'
  have h (y : ℋ (X 4)) (hy : Patch m p y) :=
    H.balanced y hy (hs.shift H.toFrame (hy.bd H.center.bd))
      (hs'.shift H.toFrame (hy.bd H.center.bd))
  let R : ℋ (Fin 3 → Fin 3 → X 4 → X 4 → X 4 → ℝ) := fun a b u v y =>
    F a (u + left m (A a) (A b) (y-x)) + F b (v + right m (A a) (A b) (y-x))
  have hp : Ev (Map d (fun y => R i k s t y - R i' k' s' t' y)) := by
    evt [H.poly i, H.poly k, H.poly i', H.poly k'] with h₁ h₂ h₃ h₄
    exact (read_poly _ _ _ _ _ _ h₁ h₂).sub (read_poly _ _ _ _ _ _ h₃ h₄)
  simpa [R] using hx.test hp h

/-- Translation by a vector transverse to both sides.
After sliding along side k, test at nulls `x + b A_k` and `b A_k`.
Translate `(x,t) ↦ (x+y,t−y)` at the first and likewise at the second. -/
private lemma shift (hne : i ≠ k) (hx : On m (A i) x)
    (hy : On m (A i) y) (hy' : On m (A k) y) :
    K.Bd (loss d e) (F i (x+y) - F i x - F i y + F i 0) := by
  refine H.toFrame.slide hne (d := d) (F := fun x => F i (x+y) - F i x - F i y + F i 0)
    ?_ hx.bd ?_
  · evt [H.poly i] with hp
    have h : Map d (fun x => F i (x+y)) := by
      simpa using hp.comp (Map.id.add (.const y))
    exact ((h.sub hp).sub (.const _)).add (.const _)
  intro z _ hz b hb hr
  have hx := hz hx
  have hu := (H.beam k).smul hb
  have hv := hu.sub hy'
  have h₁ := H.extend hr ⟨hne, hx.add hy, hv, by evt []; abel⟩ ⟨hne, hx, hu, Ev.all rfl⟩
  have h₂ := H.extend (H.toFrame.reach_beam k hb)
    ⟨hne, hy, hv, Ev.all (add_sub_cancel ..)⟩ ⟨hne, On.zero, hu, Ev.all (zero_add _)⟩
  exact (h₁.sub h₂).congr (by evt []; ring)

omit H [Epoch] in
private lemma third (i k : Fin 3) : ∃ l, i ≠ l ∧ k ≠ l := by
  revert i k
  decide

/-- Centered readings are additive to the target accuracy. -/
private lemma add (hx : On m (A i) x) (hy : On m (A i) y) :
    K.Bd (loss d e) (F i (x+y) - F i x - F i y + F i 0) := by
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨l, hl, hkl⟩ := third i k
  obtain ⟨z, hi, hk', hl'⟩ := H.toFrame.decompose hl hkl hy.bd
  have h₁ := H.shift hk.symm hx hi hk'
  have h₂ := H.shift hl (hx.add hi) (hy.sub hi) hl'
  have h₃ := H.shift hl hi (hy.sub hi) hl'
  refine ((h₁.add h₂).sub h₃).congr ?_
  evt []
  rw [add_assoc x, add_sub_cancel]
  ring

omit [Epoch] H in
/-- An additive polynomial is linear, also for approximate identities. -/
private lemma linearize {f : ℋ (X 4 → ℝ)} (hp : Ev (Map d f))
    (ha : ∀ {x y : ℋ (X 4)}, K.Bd 0 x → K.Bd 0 y → K.Bd e (f (x+y) - f x - f y))
    (hx : K.Bd 0 x) :
    K.Bd e (f x - x ⬝ᵥ (fun i => f (axis _ i))) := by
  have hz : K.Bd e (f 0) := by simpa using (ha .zero .zero).neg
  have hs (i : Fin 4) :
      K.Bd e (f (x i • axis _ i) - x i * f (axis _ i)) := by
    let v := axis (X 4) i
    have hu : Ev (Uni (d+1) (fun t => f (t • v) - t * f v)) := by
      evt [hp]
      refine Uni.sub ?_ ((Uni.id.smul_const (f v)).mono (by omega))
      simpa using (hp.line 0 v).mono (Nat.le_succ d)
    have hn (n : ℕ) : K.Bd e (f ((n : ℝ) • v) - n * f v) := by
      induction n with
      | zero => simpa
      | succ n ih =>
        refine ((ha (x := (n : ℝ) • v) (y := v) (by est) (by est)).add ih).congr ?_
        evt []
        rw [Nat.cast_succ, add_smul, one_smul]
        ring
    exact (extrapolate hu nodes_inj (fun k => hn k.val) (hx.coord i) le_rfl).mono (by simp)
  have ht (s : Finset (Fin 4)) :
      K.Bd e (f (∑ i ∈ s, x i • axis _ i) - ∑ i ∈ s, x i * f (axis _ i)) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have h := ha (x := x i • axis _ i) (y := ∑ i ∈ s, x i • axis _ i) (by est) (by est)
      exact ((h.add (hs i)).add ih).congr (by evt []; ring)
  refine (ht Finset.univ).congr ?_
  evt []
  have h : ∑ i, x i • axis (X 4) i = x := by funext i; simp
  rw [h]; rfl

/-- Apply to the fixed split read sum. -/
private lemma linear (hx : K.Bd 0 x) :
    K.Bd (loss d e) (testLin m A F x - x ⬝ᵥ fit m A F) := by
  refine linearize (d := d) (f := testLin m A F) ?_ ?_ hx
  · evt [H.poly 0, H.poly 1] with hi hk
    have hl := hi.comp (Map.id.linear (left m (A 0) (A 1)))
    have hr := hk.comp (Map.id.linear (right m (A 0) (A 1)))
    unfold testLin
    simpa using (hl.add hr).sub (Map.const (F 0 0 + F 1 0))
  · intro y z hy hz
    have h := H.toFrame.split (by decide : (0 : Fin 3) ≠ 1) hy
    have g := H.toFrame.split (by decide : (0 : Fin 3) ≠ 1) hz
    refine ((H.add h.fst g.fst).add (H.add h.snd g.snd)).congr ?_
    evt []
    simp only [testLin, map_add]
    ring

variable {s t : ℋ (X 4)}

private lemma pair_reached (hr : Reach m p x) (hs : Split m A x i k s t) :
    K.Bd (loss d e) (F i s + F k t - (F 0 0 + F 1 0 + x ⬝ᵥ fit m A F)) := by
  have hu := H.toFrame.split (by decide : (0 : Fin 3) ≠ 1) hr.bd
  refine ((H.extend hr hs hu).add (H.linear hr.bd)).congr ?_
  evt []
  unfold testLin
  ring

/-- Common affine form. We can now read on the slid null via the fixed
split sum; then subtract the reading on the slide itself. -/
lemma single (hx : On m (A i) x) :
    K.Bd (loss d e) (F i x - (F 0 0 + x ⬝ᵥ fit m A F)) := by
  obtain ⟨k, hk, hk'⟩ := third i 0
  refine H.toFrame.slide hk (F := fun x => F i x - (F 0 0 + x ⬝ᵥ fit m A F))
    (d := d+1) ?_ hx.bd ?_
  · evt [H.poly i] with hp
    have h : Map 1 (fun x => x ⬝ᵥ fit m A F) :=
      (Map.id.linear ((dotProductBilin ℝ ℝ).flip (fit m A F)) :)
    exact (hp.mono (by omega)).sub ((Map.const _).add (h.mono (by omega)))
  intro y _ hy b hb hr
  have hz := (H.beam k).smul hb
  have h := H.pair_reached hr ⟨hk, hy hx, hz, Ev.all rfl⟩
  have h' := H.pair_reached (H.toFrame.reach_beam k hb) ⟨hk', On.zero, hz, Ev.all (zero_add _)⟩
  refine (h.sub h').congr ?_
  evt []
  rw [add_dotProduct]
  ring

lemma affine (hs : Split m A x i k s t) :
    K.Bd (loss d e) (F i s + F k t - (2*F 0 0 + x ⬝ᵥ fit m A F)) := by
  refine ((H.single hs.fst).add (H.single hs.snd)).congr ?_
  evt [hs.sum] with h
  rw [← h, add_dotProduct]
  ring

end Readout

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer
