module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegKEll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.ScalarKAPI

/-!
# Recovering widths by the equation

Local step in ADS qecho: restoring full analytic widths in the core
and at the rim. The two cases admit a common treatment using coordinates
on the sphere obtained by dropping one ambient coordinate.

For the bootstrap we work entirely in local coordinates, normalized to a unit disc
(time and each space direction can have different scalings). This disc
can be cut by lower bounds on coordinates. Use:

1. Analytic along one direction ⇒ all derivatives, even transverse
   ones, analytic along it (by inward differences and pointwise limits).
2. The rescaled wave equation is of a particularly simple type, stable
   under differentiation. Given widths of the forcing and of the solution
   along good directions (core time or rim tangentials), we bootstrap
   **one price bound, unchanged** through arbitrarily many derivatives,
   using normal noncharacteristicity (rim) or elliptic gain (core).
3. Such price bounds give analyticity, by Taylor approximations and FTC.

Compare `KEll` (interior estimates); we also need to work right up to
the true boundary here. Then we show how to recognize the operator:
in such local coordinates the scalar wave operator is of the form
used in the bootstrap. Finally, put such charts on `isoDisc`s and see
that the good lines are controlled precisely by the hue conclusions
(core temporal or rim slice).

Compare ADS qecho, “Restriction of the ordinary fields to refined
boxes”, normal-equation option there. We use this idea systematically:
the palette maintains one-sided low bounds, with scales depending
on location, so e.g. it is possible to compare on refined boxes, but
the wave propagation estimate by itself only gives weaker control
(hue). This file implements the missing step to actually maintain
those bounds. In the core we can even leave *all three* spatial
directions to be recovered after propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Wave

variable [Request] [Design] [Block] [Loom]

/-- Analytic restoration step, at one charge. -/
public class RestoreTheory : Prop where
  restore {P : Plan} {ν k v g} : P.Hue ν v → P.Valid k →
    SmoothZ v KESU.half → SmoothZ g KESU.half → P.Paint ν g →
    Set.EqOn (ChimeK.wave v) g KESU.half → P.Paint ν v

end

section
namespace Recovery
open ZoomCalc Set Filter

abbrev I := Fin 3
abbrev Ix := Option I

variable [Zoom]

abbrev X := Ix → K
abbrev F := X → KC

variable {f g : F} {x : X} {p q : ℝ}

def e (i : Ix) : X := Pi.single i 1

def D (i : Ix) (f : F) : F := fun x => difZ f x (e i)

/-! ## Inward tests -/

def halfDisc (l : X) : Set X := {x | High 0 x ∧ l ≤ x}
def pad (l : X) : Set X := {x | ∀ i, x i ∈ Icc (max (-1) (l i)) 1}

theorem compact_pad [GenericAPI.CompactTheory] (l : X) : CompactZ (pad l) :=
  CompactZ.pi (fun _ => KModel.compactZ_Icc ..)

theorem abs_le_one {a : K} (h : High 0 a) : |a| ≤ 1 := by
  simpa only [mon_zero] using h.abs_lt_mon.le

variable {l : X}

theorem halfDisc_pad : halfDisc l ⊆ pad l := fun _ hx i =>
  let h := abs_le.mp (abs_le_one (hx.1.apply i))
  ⟨max_le h.1 (hx.2 i), h.2⟩

theorem price_pad (h : x ∈ pad l) : Price 0 x := fun i =>
  (Price.one (A := K)).of_abs_le (by
    rw [abs_one]
    exact abs_le.mpr ⟨(le_max_left ..).trans (h i).1, (h i).2⟩)

theorem step (h : x ∈ halfDisc l) (i) {t : K} (ht : t ∈ delta) :
    x + t^2 • e i ∈ halfDisc l := by
  have ht' : High 0 (t^2) := by
    simpa only [mul_zero] using (mem_delta.mp ht).pow (show 0 < 2 from Nat.zero_lt_succ _)
  have hp : Price 0 (e i) := by
    intro j
    rw [e, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  refine ⟨h.1.add (by simpa only [add_zero] using ht'.smul_price hp), fun j => ?_⟩
  refine (h.2 j).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ?_))
  rw [e, Pi.single_apply]
  exact ite_nonneg zero_le_one le_rfl

def Line (l : X) (f : F) (i : Ix) : Prop :=
  ∀ x ∈ halfDisc l, Arc (fun t => f (x + t^2 • e i))

theorem line_of_hol (h : Hol f (halfDisc l)) (i) : Line l f i :=
  fun _ hx => h (.add (.const _) (.smul (.pow .id _) (.const _))) (fun _ ht => step hx i ht)

theorem germ {s} (hf : SmoothZ f s) (hx : x ∈ s) : HolAt f x :=
  let ⟨_, h⟩ := hf
  ⟨_, h.hol _ hx⟩

section

variable [ArcTheory] {i : Ix}

private theorem sample (hf : HolAt f x) (i : Ix) :
    LimZ atTop (fun r => (mon r ^ 2)⁻¹ • (f (x + mon r ^ 2 • e i) - f x)) (D i f x) := by
  intro q
  obtain ⟨p, hp⟩ := hf.hasDifZ (e i) q
  filter_upwards [eventually_ge_atTop (p/2)] with r hr
  exact hp _ (((Price.mon r).pow 2).mono (by push_cast; linarith only [hr]))
    (pow_ne_zero _ (mon_pos _).ne')

theorem D_congr (he : EqOn f g (halfDisc l)) (hx : x ∈ halfDisc l)
    (hf : HolAt f x) (hg : HolAt g x) (i) :
    D i f x = D i g x := by
  refine LimZ.uniq ((sample hf i).congr ?_) (sample hg i)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [he (step hx i ((Price.mon r).high hr)), he hx]

theorem Line.der (h : Line l f i) (hf : SmoothZ f (halfDisc l)) (j) :
    Line l (D j f) i := by
  intro x hx
  refine arc_of_limZ ?_ (fun t ht => sample (germ hf (step hx i ht)) j)
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine .smul (.const _) (.sub ?_ (h x hx))
  simp only [add_right_comm x _ (_ • e j)]
  exact h _ (step hx j ((Price.mon r).high hr))

theorem Line.price (h : Line l f i) (hp : ∀ y ∈ halfDisc l, Price p (f y))
    (hx : x ∈ halfDisc l) (hf : HolAt f x) : Price p (D i f x) := by
  let b (t : K) := f (x + t ^ 2 • e i)
  have ha : Arc b := h x hx
  have hz : shiftZ b 0 = 0 := by
    rw [shiftZ, slopeZ_zero]
    have ds : HasDifZ (fun t : K => x + t^2 • e i) 0 1 0 := by
      simpa using ((HasDifZ.const x).add
        (((HasDifZ.id (x := (0:K)) (v := 1)).pow 2).smul (.const (e i))))
    exact (ds.comp (by simpa using hf)).difZ.trans (difZ_dir_zero ..)
  refine (sample hf i).price ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have n := (mon_pos r).ne'
  have w := ha.shift.price_shift
    (ha.price_shift (fun t ht => hp _ (step hx i ht))) _ ((Price.mon r).high hr)
  rw [shiftZ, slopeZ_of_ne _ _ _ n, hz, sub_zero, smul_eq_mul, mul_one, zero_add, shiftZ,
    slopeZ_of_ne _ _ _ n, smul_eq_mul, mul_one, zero_add, smul_smul] at w
  rw [← inv_pow, sq ((mon r)⁻¹)]
  have hb : b 0 = f x := by simp [b]
  rwa [hb] at w

end

/-! ## Taylor recovery using one price bound -/

private theorem price_unit {t : K} (ht : t ∈ unitZ.set) : Price 0 t := by
  rw [unitZ_set_k] at ht
  exact Price.one.of_le ht.1 ht.2

private theorem star (hl : l ≤ 0) (hx : x ∈ halfDisc l) {t : K} (ht : t ∈ unitZ.set) :
    t • x ∈ halfDisc l := by
  refine ⟨by simpa only [zero_add] using (price_unit ht).smul_high hx.1, fun i => ?_⟩
  rw [unitZ_set_k] at ht
  have h : l i ≤ t * l i := by
    simpa only [one_mul] using mul_le_mul_of_nonpos_right ht.2 (hl i)
  exact h.trans (mul_le_mul_of_nonneg_left (hx.2 i) ht.1)

private def rad (d : Ix → F) (x : X) (t : K) : KC :=
  ∑ i, x i • d i (t • x)

private theorem lifts_rad (hl : l ≤ 0) {d : Ix → F}
    (hd : ∀ i, LiftsOn (d i) (halfDisc l)) (hx : x ∈ halfDisc l) :
    LiftsOn (rad d x) unitZ.set :=
  .sum fun i _ => .smul (.const _) ((hd i).comp (.smul .id (.const _)) fun _ => star hl hx)

section

variable [ArcTheory]

theorem dif_sum (hf : HolAt f x) (v : X) :
    difZ f x v = ∑ i, v i • D i f x := by
  simp only [D, ← hf.difZ_dir_smul, ← hf.difZ_dir_sum, e, ← Pi.single_smul,
    smul_eq_mul, mul_one]
  congr 1
  ext
  rw [Finset.sum_apply, Finset.sum_pi_single, ite_eq_left (Finset.mem_univ _)]

variable [IntegrationTheory]

private theorem radial (hl : l ≤ 0) (hf : SmoothZ f (halfDisc l))
    (hd : ∀ i, LiftsOn (D i f) (halfDisc l)) (hx : x ∈ halfDisc l) :
    integralZ unitZ (rad (fun i => D i f) x) = f x - f 0 := by
  have e : uIcc (0:K) 1 = unitZ.set := by rw [unitZ_set_k, uIcc_of_le zero_le_one]
  have e' : (boxZ (0:K) 1) = unitZ := by rfl
  rw [← e', integralZ_eq_sub (f := fun t => f (t • x)), zero_smul, one_smul]
  · rw [e]
    exact hf.liftsOn.comp (.smul .id (.const _)) fun _ => star hl hx
  · rw [e]
    exact lifts_rad hl hd hx
  · intro t ht
    have ht' : t ∈ unitZ.set := by
      rw [← e]
      exact ⟨ht.1.le, ht.2.le⟩
    have g := germ hf (star hl hx ht')
    have dh : HasDifZ (fun t : K => t • x) t 1 x := by
      simpa only [one_smul, smul_zero, add_zero] using
        (HasDifZ.id (x := t) (v := 1)).smul (.const x)
    rw [rad, ← dif_sum g x]
    exact dh.comp g

/-- An invariant closed under differentiation with one fixed price bound
implies full width. -/
theorem recover [GenericTheory] (hl : l ≤ 0)
    {ok : F → Prop} (smooth : ∀ f, ok f → SmoothZ f (halfDisc l))
    (priced : ∀ f, ok f → ∀ x ∈ halfDisc l, Price p (f x))
    (derive : ∀ f, ok f → ∀ i, ok (D i f)) (hf : ok f) :
    Hol f (halfDisc l) := by
  have app (n : ℕ) :
      ∃ g : F, Hol g (halfDisc l) ∧ LiftsOn g (halfDisc l) ∧
        ∀ x ∈ halfDisc l, ∀ q, Price q x → Price (p+n*q) (g x - f x) := by
    induction n generalizing f with
    | zero =>
      refine ⟨fun _ => 0, .const _, .const _, fun x hx q _ => ?_⟩
      simpa only [Nat.cast_zero, zero_mul, add_zero, zero_sub] using (priced _ hf x hx).neg
    | succ n ih =>
      choose d hol lift hp using (fun i => ih (derive _ hf i))
      refine ⟨fun x => integralZ unitZ (rad d x) + f 0, .add ?_ (.const _),
        .add ?_ (.const _), fun x hx q hq => ?_⟩
      · intro x ha hm
        refine arc_integralZ_finite (fun t ht => ?_) (fun _ hs => lifts_rad hl lift (hm hs))
        exact .sum fun i _ => .smul (ha.apply i)
          (hol i (.smul (.const t) ha) (fun _ hs => star hl (hm hs) ht))
      · apply LiftsOn.integralZ_finite
        change LiftsOn (fun z => ∑ i, z.1 i • d i (z.2 • z.1))
          (halfDisc l ×ˢ (unitZ : MeasureZ K).set)
        exact .sum fun i _ => .smul (LiftsOn.id.fst.apply i)
          ((lift i).comp (LiftsOn.id.snd.smul LiftsOn.id.fst)
            (fun _ hs => star hl hs.1 hs.2))
      · have ld (i) := (smooth _ (derive _ hf i)).liftsOn
        rw [← sub_sub_eq_add_sub, ← radial hl (smooth _ hf) ld hx, ← integralZ_sub]
        rw [show p + ↑(n+1)*q = 0 + (q + (p+n*q)) by push_cast; ring]
        refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
          ((lifts_rad hl lift hx).sub (lifts_rad hl ld hx)) (fun t ht => ?_)
        rw [rad, rad, ← Finset.sum_sub_distrib]
        refine .sum fun i _ => ?_
        rw [← smul_sub]
        exact (hq.apply i).smul (hp i _ (star hl hx ht) q
          (by simpa only [zero_add] using (price_unit ht).smul hq))
  choose g hol _ hp using app
  intro x ha hm
  refine arc_of_convs (fun n => hol n ha hm) (fun t ht r => ?_)
  obtain ⟨q, pos, hq⟩ := (hm ht).1
  obtain ⟨n, hn⟩ := Archimedean.arch (r-p) pos
  rw [nsmul_eq_mul] at hn
  filter_upwards [eventually_ge_atTop n] with m hm'
  exact (hp m _ (hm ht) q hq).mono (sub_le_iff_le_add'.mp
    (hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm') pos.le)))

end

/-! ## Equation and commutation

`L u` is a spatial trace with constant coefficients. The operator with
variable coefficients `H c` is an Euler derivative plus constant; it
intertwines each spatial derivative with a shift of `c`. `T` is an
additional quadratic polynomial in the time derivative.
-/

structure Form where
  ρ : I → K
  b : K
  w : I → K
  τ : K
  t : KC
  a : K

namespace Form

variable (S : Form)

def W (i : I) (x : X) : K := S.w i + S.b * x (some i)

def bump : Ix → K
  | none => 0
  | some _ => S.b

def L (f : F) (x : X) : KC :=
  ∑ i, S.ρ i ^ 2 • D (some i) (D (some i) f) x

def H (c : K) (f : F) (x : X) : KC :=
  c • f x + ∑ i, S.W i x • D (some i) f x

def T (f : F) (x : X) : KC :=
  S.τ • D none (D none f) x + S.t * D none f x + S.a • f x

def op (c : K) (f : F) (x : X) : KC :=
  S.H c (S.H c f) x + S.T f x - S.L f x

variable [ArcTheory]

theorem regular_D (hf : HolAt f x) (i) : HolAt (D i f) x :=
  hf.holAt_difZ_const _

theorem D_swap (hf : HolAt f x) (i j) : D i (D j f) x = D j (D i f) x :=
  hf.difZ_comm ..

private theorem dh (hf : HolAt f x) (k) : HasDifZ f x (e k) (D k f x) :=
  hf.hasDifZ _

private theorem dh' (hf : HolAt f x) (k i) :
    HasDifZ (D i f) x (e k) (D i (D k f) x) := by
  rw [D_swap hf]
  exact dh (regular_D hf _) k

private theorem dh'' (hf : HolAt f x) (k i) :
    HasDifZ (D i (D i f)) x (e k) (D i (D i (D k f)) x) := by
  have e' : D i (D i (D k f)) x = D i (D k (D i f)) x :=
    difZ_congr (hf.eventually.mono fun _ hy => D_swap hy i k) _
  rw [e']
  exact dh' (regular_D hf i) k i

theorem regular_H (hf : HolAt f x) (c) : HolAt (S.H c f) x :=
  .add (.smul (.const c) hf) (.sum fun _ _ => .smul
    (.add (.const _) (.mul (.const _) (HolAt.id.apply _))) (regular_D hf _))

theorem regular_op (hf : HolAt f x) (c) : HolAt (S.op c f) x :=
  .sub (.add (S.regular_H (S.regular_H hf _) _) (.add (.add
    (.smul (.const _) (regular_D (regular_D hf _) _)) (.mul (.const _) (regular_D hf _)))
    (.smul (.const _) hf))) (.sum fun _ _ => .smul (.const _) (regular_D (regular_D hf _) _))

theorem D_H (hf : HolAt f x) (c k) :
    D k (S.H c f) x = S.H (c + S.bump k) (D k f) x := by
  have dw (i) : HasDifZ (S.W i) x (e k) (if some i = k then S.b else 0) := by
    simpa [e, Pi.single_apply] using! ((HasDifZ.const (S.w i)).add ((HasDifZ.const S.b).mul
      ((HasDifZ.id (x := x) (v := e k)).apply (some i))))
  have ds : S.bump k • D k f x =
      ∑ i, (if some i = k then S.b else 0) • D (some i) f x := by
    cases k <;> simp [bump, ite_smul]
  rw [H, add_smul, add_assoc, ds, ← Finset.sum_add_distrib]
  exact HasDifZ.difZ (.add ((dh hf k).const_smul c)
    (.sum fun i _ => (dw i).smul (dh' hf k (some i))))

theorem D_op (hf : HolAt f x) (c k) :
    D k (S.op c f) x = S.op (c + S.bump k) (D k f) x := by
  have hh : S.H (c+S.bump k) (S.H (c+S.bump k) (D k f)) x =
      D k (S.H c (S.H c f)) x := by
    rw [S.D_H (S.regular_H hf c)]
    unfold H
    congr 1
    · exact congrArg _ (S.D_H hf c k).symm
    · exact Finset.sum_congr rfl fun i _ =>
        congrArg (S.W i x • ·) (difZ_congr
          (hf.eventually.mono fun _ hy => (S.D_H hy c k).symm) _)
  have dt : HasDifZ (fun y => S.t * D none f y) x (e k) (S.t * D none (D k f) x) := by
    simpa only [zero_mul, zero_add] using (HasDifZ.const S.t).mul (dh' hf k none)
  rw [op, hh]
  exact HasDifZ.difZ (.sub (.add (dh (S.regular_H (S.regular_H hf c) _) k)
    (.add (.add ((dh'' hf k none).const_smul _) dt) ((dh hf k).const_smul _)))
    (.sum fun i _ => (dh'' hf k (some i)).const_smul _))

/-- Expansion for use in recognizing the operator in coordinates. -/
theorem HH (hf : HolAt f x) (c) :
    S.H c (S.H c f) x = c^2 • f x +
      (c + (c + S.b)) • (∑ i, S.W i x • D (some i) f x) +
      ∑ i, ∑ j, (S.W i x * S.W j x) • D (some i) (D (some j) f) x := by
  rw [H]
  simp_rw [S.D_H hf, H, bump]
  rw [smul_add, add_smul, sq, ← mul_smul, ← add_assoc,
      add_assoc _ ((c + S.b) • _) _]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add, smul_comm, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_smul, D_swap hf]

end Form

/-! ## The derivative invariant -/

structure Form.Balanced (S : Form) (B : Finset I) : Prop where
  ρ (i) : Price 0 (S.ρ i)
  axis (i) : i ∈ B → S.ρ i = 1
  b : High 0 S.b
  w (i) : Price 0 (S.w i)
  thin (i) : i ∈ B → High 0 (S.w i)
  τ : Price 0 S.τ
  t : Price 0 S.t
  a : Price 0 S.a

/-- A direction in which input width is required. -/
def Clear (B : Finset I) : Ix → Prop
  | none => True
  | some i => i ∉ B

structure Stage (S : Form) (B : Finset I) (l : X) (p : ℝ) (f : F) : Prop where
  smooth : SmoothZ f (halfDisc l)
  lines (i) : Clear B i → Line l f i
  val (x : X) : x ∈ halfDisc l → Price p (f x)
  grad (i) (x : X) : x ∈ halfDisc l → Price p (D i f x)
  eqn : ∃ c g, Price 0 c ∧ EqOn (S.op c f) g (halfDisc l) ∧
    SmoothZ g (halfDisc l) ∧ (∀ i, Line l g i) ∧ ∀ x ∈ halfDisc l, Price p (g x)

variable {S : Form} {B : Finset I}

open Form

private theorem sm {a : K} {v : KC} (ha : Price 0 a) (hv : Price p v) :
    Price p (a • v) := by simpa only [zero_add] using ha.smul hv

private theorem sq0 {a : K} (ha : Price 0 a) : Price 0 (a^2) := by
  simpa only [mul_zero] using ha.pow 2

namespace Form.Balanced

theorem price_W (h : S.Balanced B) (hx : x ∈ halfDisc l) (i) : Price 0 (S.W i x) :=
  (h.w i).add (by simpa only [zero_add] using h.b.price.mul (hx.1.apply (some i)).price)

theorem uniform (h : S.Balanced B) (l : X) :
    ∃ q, 0 < q ∧ ∀ x ∈ halfDisc l, ∀ i ∈ B, Price q (S.W i x) := by
  have hi : High 0 (fun i : B => S.w i) := high_pi_iff.mpr fun i => h.thin i i.2
  obtain ⟨q, hq, hb, hw⟩ := h.b.pair hi
  exact ⟨q, hq, fun x hx i hi => (hw ⟨i, hi⟩).add
    (by simpa only [add_zero] using hb.mul (hx.1.apply (some i)).price)⟩

end Form.Balanced

namespace Stage
variable [ArcTheory]

theorem clear (h : Stage S B l p f) (hx : x ∈ halfDisc l) {i} (hi : Clear B i) (k) :
    Price p (D i (D k f) x) :=
  ((h.lines i hi).der h.smooth k).price (h.grad k) hx (regular_D (germ h.smooth hx) k)

theorem either (h : Stage S B l p f) (hx : x ∈ halfDisc l) {i k}
    (hi : Clear B i ∨ Clear B k) : Price p (D i (D k f) x) :=
  hi.elim (fun a => h.clear hx a k)
    (fun a => by rw [D_swap (germ h.smooth hx)]; exact h.clear hx a i)

/-- Improvement for the trace in the bad directions, relative to the
second jet. -/
theorem gain (h : Stage S B l p f) (hb : S.Balanced B) (hx : x ∈ halfDisc l)
    (hq : ∀ i ∈ B, Price q (S.W i x)) {r : ℝ}
    (hr : ∀ i ∈ B, ∀ j ∈ B, Price r (D (some i) (D (some j) f) x)) :
    Price (min p (q+r)) (∑ i ∈ B, D (some i) (D (some i) f) x) := by
  obtain ⟨c, g, hc, eqn, _, _, hg⟩ := h.eqn
  have hh : Price (min p (q+r)) (S.H c (S.H c f) x) := by
    rw [S.HH (germ h.smooth hx)]
    refine .add (((sm (sq0 hc) (h.val x hx)).add (sm (hc.add (hc.add hb.b.price))
      (.sum fun i _ => sm (hb.price_W hx i) (h.grad _ x hx)))).mono (min_le_left ..))
      (.sum fun i _ => .sum fun j _ => ?_)
    rw [mul_smul]
    by_cases hij : i ∈ B ∧ j ∈ B
    · exact ((hq i hij.1).smul (sm (hb.price_W hx j) (hr i hij.1 j hij.2))).mono
        (min_le_right ..)
    · exact (sm (hb.price_W hx i) (sm (hb.price_W hx j)
        (h.either (i := some i) (k := some j) hx (not_and_or.mp hij)))).mono (min_le_left ..)
  have ht : Price p (S.T f x) :=
    .add (.add (sm hb.τ (h.clear (i := none) hx trivial none))
      (by simpa only [zero_add] using hb.t.mul (h.grad none x hx))) (sm hb.a (h.val x hx))
  have hl : Price (min p (q+r)) (S.L f x) := by
    have eq := eqn hx
    rw [op] at eq
    rw [← sub_sub_self (S.H c (S.H c f) x + S.T f x) (S.L f x), eq]
    exact (hh.add (ht.mono (min_le_left ..))).sub ((hg _ hx).mono (min_le_left ..))
  have htail : Price p (∑ i ∈ Bᶜ, S.ρ i ^ 2 • D (some i) (D (some i) f) x) :=
    .sum fun i hi => sm (sq0 (hb.ρ i)) (h.clear (i := some i) hx (Finset.mem_compl.mp hi) _)
  have m := hl.sub (htail.mono (min_le_left p (q+r)))
  rw [L, ← Finset.sum_add_sum_compl B, add_sub_cancel_right] at m
  refine (congrArg (Price (min p (q+r))) ?_).mp m
  exact Finset.sum_congr rfl fun i hi => by rw [hb.axis i hi, one_pow, one_smul]

theorem step [KCartDiff] (h : Stage S B l p f) (hb : S.Balanced B)
    (hess : ∀ x ∈ halfDisc l, ∀ i ∈ B, ∀ j ∈ B, Price p (D (some i) (D (some j) f) x))
    (k) : Stage S B l p (D k f) where
  smooth := h.smooth.difZ_self (.const _)
  lines i hi := (h.lines i hi).der h.smooth k
  val := h.grad k
  grad i x hx := by
    by_cases hi : Clear B i ∨ Clear B k
    · exact h.either hx hi
    · cases i with
      | none => exact (hi (.inl trivial)).elim
      | some i =>
        cases k with
        | none => exact (hi (.inr trivial)).elim
        | some k =>
          simp only [Clear, not_or, not_not] at hi
          exact hess x hx i hi.1 k hi.2
  eqn := by
    obtain ⟨c, g, hc, eqn, hg, line, hp⟩ := h.eqn
    have m (i) : Price 0 (S.bump i) := by
      cases i
      · exact .zero
      · exact hb.b.price
    refine ⟨c+S.bump k, D k g, hc.add (m k), ?_, hg.difZ_self (.const _),
      fun i => (line i).der hg k, fun _ hx => (line k).price hp hx (germ hg hx)⟩
    intro x hx
    rw [← S.D_op (germ h.smooth hx)]
    exact D_congr eqn hx (S.regular_op (germ h.smooth hx) c) (germ hg hx) k

theorem normal (h : Stage S B l p f) (hb : S.Balanced B) {i} (hi : B = {i})
    (x) (hx : x ∈ halfDisc l) :
    ∀ j ∈ B, ∀ k ∈ B, Price p (D (some j) (D (some k) f) x) := by
  obtain ⟨q, hq, w⟩ := hb.uniform l
  subst B
  have gain := fun r => h.gain hb hx (w x hx) (r := r)
  simp only [Finset.sum_singleton, Finset.mem_singleton, forall_eq] at gain ⊢
  by_cases he : D (some i) (D (some i) f) x = 0
  · rw [he]
    exact .zero
  obtain ⟨r, hr⟩ := exists_exact he
  refine hr.price.mono (le_of_not_gt fun h => hr.low ((gain r hr.price).high ?_))
  exact lt_min h (lt_add_of_pos_left _ hq)

end Stage

/-! ## Core: use interior elliptic gain -/

private def cut (x : X) (y : KV 3) : X := x +
  fun | none => 0 | some i => y i

private theorem cut_D (f : F) (x : X) (i : I) :
    Cal.D i (fun y => f (cut x y)) = fun y => D (some i) f (cut x y) := by
  funext y
  rw [Cal.D_zoom]
  refine difZ_congr_line (.of_forall fun t => congrArg f ?_)
  ext (_|j) <;> simp [cut, e, Pi.single_apply, add_assoc]

private theorem cut_maps (x : X) (y : KV 3) (p) :
    MapsTo (cut x) (disc p y) (disc p (cut x y)) := by
  intro z hz
  rw [mem_disc, cut, cut, add_sub_add_left_eq_sub, high_pi_iff]
  rintro (_|j)
  · change High p ((0:K) - 0)
    rw [sub_self]
    exact .zero
  · exact (mem_disc.mp hz).apply j

open Ext.Ell SmoothBranching.Reg Ext.Ell.Reg

theorem Stage.core [ArcTheory] [KEllTheory]
    (h : Stage S Finset.univ l p f) (hb : S.Balanced Finset.univ)
    (hl : ∀ y : X, High 0 y → l ≤ y)
    (x) (hx : x ∈ halfDisc l) (i j) :
    Price p (D (some i) (D (some j) f) x) := by
  have cut0 : cut x 0 = x := by ext (_|k) <;> simp [cut]
  have map : MapsTo (cut x) (disc 0 0) (halfDisc l) := by
    intro y hy
    have m := cut_maps x 0 0 hy
    rw [cut0, mem_disc] at m
    have m := m.add hx.1
    rw [sub_add_cancel] at m
    exact ⟨m, hl _ m⟩
  suffices jet : JetPrice 0 p (fun y => f (cut x y)) 0 by
    simpa only [mul_zero, sub_zero, cut_D, cut0] using jet.dd i j
  refine jetPrice_gain KSPD.one ?_ ?_ (fun _ hy => h.val _ (map hy)) ?_
  · exact h.smooth.liftsOn.comp
      (.add (.const x) (.pi fun | none => .const _ | some _ => LiftsOn.id.apply _)) map
  · obtain ⟨w, hw⟩ := h.smooth
    exact ⟨w, fun y hy a ha hm => hw.hol _ (map hy)
      (.add (.const x) (fun | none => .const _ | some j => ha j))
      (fun _ ht => cut_maps x y w (hm ht))⟩
  · obtain ⟨q, hq, w⟩ := hb.uniform l
    refine fun r hr => ⟨q, hq, fun y hy s _ hj => ?_⟩
    have m := map (disc_anti hr.le hy)
    rw [kLap_one]
    simp_rw [cut_D]
    exact (h.gain hb m (w _ m) (r := s - 2*r)
      (fun i _ j _ => by simpa only [cut_D] using hj.dd i j)).mono
        (le_min ((sub_le_self _ (mul_nonneg (by norm_num) hr.le)).trans (min_le_left ..))
          (by rw [← add_sub_assoc, add_comm q]; exact sub_le_sub_right (min_le_right ..) _))

/-- The two supported modes: all spatial directions are bad, on a full
disc; or exactly one bad direction, on a possibly cut disc. -/
def Mode (B : Finset I) (l : X) : Prop :=
  (B = Finset.univ ∧ ∀ y : X, High 0 y → l ≤ y) ∨ ∃ i, B = {i}

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KEllTheory] [KCartDiff]

/-- Local analytic restoration on the disc. -/
theorem restore (hl : l ≤ 0) (hm : Mode B l) (hb : S.Balanced B)
    (hf : SmoothZ f (pad l)) (hg : SmoothZ g (pad l))
    (eqn : EqOn (S.op S.b f) g (halfDisc l))
    (lines : ∀ i, Clear B i → Line l f i)
    (hol : Hol g (halfDisc l)) :
    Hol f (halfDisc l) := by
  have hd (i) : LiftsOn (D i f) (pad l) :=
    (hf.difZ_self (.const _)).liftsOn
  obtain ⟨p, hp⟩ := (compact_pad l).exists_price_image
    ((hf.liftsOn.pair (.pi hd)).pair hg.liftsOn)
  have starts : Stage S B l p f :=
    ⟨hf.mono halfDisc_pad, lines,
      fun _ hx => (hp _ (halfDisc_pad hx)).1.1,
      fun _ _ hx => (hp _ (halfDisc_pad hx)).1.2 _,
      S.b, g, hb.b.price, eqn, hg.mono halfDisc_pad, line_of_hol hol,
      fun _ hx => (hp _ (halfDisc_pad hx)).2⟩
  refine recover hl (fun _ => Stage.smooth) (fun _ => Stage.val)
    (fun _ h => h.step hb ?_) starts
  rcases hm with ⟨rfl, hfull⟩ | ⟨i, hi⟩
  · exact fun x hx i _ j _ => h.core hb hfull x hx i j
  · exact h.normal hb hi

end Recovery
end

section
namespace Recovery

/-! ## Recognizing the operator in projection coordinates -/

open ZoomCalc Filter
open scoped Matrix

variable [Zoom]

namespace Frame

def left (p : KV 4) : KV 4 →ₗ[K] KV 4 where
  toFun := kmulQ p
  map_add' x y :=
    let hp := Reads.rep p
    let hx := Reads.rep x
    let hy := Reads.rep y
    (hp.mulQ (hx.add hy)).eq ((hp.mulQ hx).add (hp.mulQ hy)) (.of_forall (mulQ_add ..))
  map_smul' c x :=
    let hp := Reads.rep p
    let hx := Reads.rep x
    let hc := Reads.rep c
    (hp.mulQ (hc.smul hx)).eq (hc.smul (hp.mulQ hx)) (.of_forall (mulQ_smul ..))

theorem neg (p q : KV 4) : kmulQ (-p) q = -kmulQ p q :=
  let hp := Reads.rep p
  let hq := Reads.rep q
  (hp.neg.mulQ hq).eq (hp.mulQ hq).neg (.of_forall (neg_mulQ ..))

theorem dot (p q : KV 4) (z : KS3) :
    kmulQ p z.1 ⬝ᵥ kmulQ q z.1 = p ⬝ᵥ q := by
  have hp := Reads.rep p
  have hq := Reads.rep q
  have hz := Reads.rep z.1
  rw [((hp.mulQ hz).kdot (hq.mulQ hz)).eq ((hp.kdot hq).mul (hz.kdot hz))
    (.of_forall (dot_mulQ_right ..)), z.2, mul_one]

def unit (i : I) : KV 4 := packQ (Pi.single i 1) 0

theorem twice (i : I) (z : KS3) : left (unit i) (kQframe i z) = -z.1 := by
  have c : kconjQ (unit i) = -(unit i) := by
    simp only [unit, kconjQ, reQ_packQ, imQ_packQ]
    ext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact (neg_zero).symm
  have m : unit i ⬝ᵥ unit i = 1 := by simp [unit, dot_packQ]
  apply neg_injective
  change -kmulQ _ (kmulQ (unit i) z.1) = - -z.1
  rw [← neg, ← c, ← kmulQ_assoc, kconj_mulQ, m, neg_neg]
  exact kone_mulQ _

theorem perp (z : KS3) (i : I) : z.1 ⬝ᵥ kQframe i z = 0 := by
  rw [← kone_mulQ z.1, kQframe, KS3.basisAt, dot]
  simp [koneQ, dot_packQ]

theorem span (z : KS3) (i j) :
    ∑ a, kQframe a z i * kQframe a z j =
      (if i = j then 1 else 0) - z.1 i * z.1 j := by
  let row : Fin 4 → KV 4 := Fin.cases z.1 (fun a => kQframe a z)
  let m := Matrix.of row
  have h : m * mᵀ = 1 := by
    ext a b
    rw [Matrix.one_apply]
    change row a ⬝ᵥ row b = _
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [row, z.2, perp, Ne.symm (Fin.succ_ne_zero _)]
    · exact (dotProduct_comm ..).trans (perp z _)
    · simp [kQframe, KS3.basisAt, dot, dot_packQ, Pi.single_apply, eq_comm]
  have g := Matrix.ext_iff.mpr (mul_eq_one_comm.mp h) i j
  rw [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ] at g
  simpa only [m, row, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    using (eq_sub_iff_add_eq'.mpr g)

variable [KGeom]

theorem normHol (z : KS3) : HolAt (fun x => (KSph.toSph x).1) z.1 :=
  ⟨0, fun _ ha hm => (tightZ_toSph _).hol ha
    (fun _ ht => ⟨_, exactPrice_ksph_val z, hm ht⟩)⟩

theorem tangent [ArcTheory] (z : KS3) {v : KV 4} (hv : z.1 ⬝ᵥ v = 0) :
    difZ (fun x => (KSph.toSph x).1) z.1 v = v := by
  have r : HolAt krad z.1 :=
    ⟨0, (tightZ_krad _).hol.mono (fun _ hx => ⟨_, exactPrice_ksph_val z, hx⟩)⟩
  let d := HasDifZ.id (x := z.1) (v := v)
  have zero : HasDifZ (fun x => krad x * krad x) z.1 v 0 := by
    simp_rw [← sq, krad_sq]
    have e : (0:K) = v ⬝ᵥ z.1 + z.1 ⬝ᵥ v := by rw [dotProduct_comm v, hv, zero_add]
    rw [e]
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    exact .sum fun i _ => (d.apply i).mul (d.apply i)
  have a := (r.hasDifZ v)
  have m := (a.mul a).difZ.symm.trans zero.difZ
  rw [KSph.krad_val, mul_one, one_mul, ← two_mul] at m
  have n := (a.smul ((normHol z).hasDifZ v)).difZ
  rw [(mul_eq_zero.mp m).resolve_left two_ne_zero, zero_smul, zero_add, KSph.krad_val,
    one_smul] at n
  simpa only [KSph.krad_smul_toSph, difZ_id] using n.symm

end Frame

/-- Projection coordinates scaled by `b` in time, `d i` in space. -/
structure Chart where
  skip : Fin 4
  center : KESU
  b : K
  d : I → K
  nz : b ≠ 0
  widths (i) : d i ≠ 0

namespace Chart

variable (C : Chart)

def j (i : I) : Fin 4 := C.skip.succAbove i

def read (y : KESU) : X
  | none => C.b⁻¹ * (y.1 - C.center.1)
  | some i => (C.d i)⁻¹ * (y.2.1 (C.j i) - C.center.2.1 (C.j i))

def form : Form where
  ρ i := C.b / C.d i
  b := C.b
  w i := C.b / C.d i * C.center.2.1 (C.j i)
  τ := 1
  t := C.b • (4 * KC.I)
  a := -(4 * C.b^2)

theorem W_read (y) (i) :
    C.form.W i (C.read y) = C.form.ρ i * y.2.1 (C.j i) := by
  simp only [Form.W, read, form, div_eq_mul_inv, ← mul_assoc, mul_sub]
  rw [add_sub_cancel]

def vel (k : I) (y : KESU) (i : I) : K :=
  C.form.ρ i * kQframe k y.2 (C.j i)

theorem hol_read {s} : Hol C.read s :=
  fun _ h _ => fun
    | none => .mul (.const _) (.sub h.fst (.const _))
    | some i => .mul (.const _) (.sub (h.snd (C.j i)) (.const _))

private abbrev ambient (y : KESU) := (y.1, y.2.1)

private abbrev proj (z : K × KV 4) : KESU := (z.1, KSph.toSph z.2)

private theorem proj_ambient (y) : proj (ambient y) = y :=
  Prod.ext rfl (KSph.toSph_val_self _)

private abbrev atE (y : KESU) (k : Fin 4) {A : Type} [Sub A] [SMul K A] [Prices A]
    (f : KESU → A) (v : A) : Prop :=
  HasDifZ (fun z => f (proj z)) (ambient y) (C.b • kEframe k y) v

variable {y : KESU} {f : F}

private theorem scale {k g} {a : KC} (h : C.atE y k g a) :
    C.b • kEderiv k g y = a := by
  have m := (h.dir_smul C.b⁻¹).difZ
  rw [inv_smul_smul₀ C.nz] at m
  exact (congrArg (C.b • ·) m).trans (smul_inv_smul₀ C.nz a)

private theorem scale2 {k g} {a : KC} (h : C.atE y k (fun z => C.b • kEderiv k g z) a) :
    C.b ^ 2 • kEderiv k (kEderiv k g) y = a := by
  have m := h.const_smul C.b⁻¹
  simp only [inv_smul_smul₀ C.nz] at m
  rw [sq, mul_smul, C.scale m, smul_inv_smul₀ C.nz]

variable [ArcTheory] [KGeom]

private theorem persists (hf : HolAt f (C.read y)) :
    ∀ᶠ z in nhdsZ (ambient y), HolAt f (C.read (proj z)) := by
  have h := ((C.hol_read (s := kBall 0 y)).pull_kesu_at.contAtZ.tendsto)
  change Tendsto _ _ (nhdsZ (C.read (proj (ambient y)))) at h
  rw [proj_ambient] at h
  exact h.eventually hf.eventually

private theorem view (y : KESU) (k) : C.atE y k ambient (C.b • kEframe k y) := by
  apply HasDifZ.dir_smul
  let id' := HasDifZ.id (x := ambient y) (v := kEframe k y)
  have ort : y.2.1 ⬝ᵥ (kEframe k y).2 = 0 := by
    cases k using Fin.cases <;> simp [kEframe, Frame.perp]
  exact id'.fst.pair ((id'.snd.comp (Frame.normHol y.2)).congr_value (Frame.tangent y.2 ort))

private theorem chain (hf : HolAt f (C.read y)) (k : Fin 4) (v : X)
    (time : C.b⁻¹ * (C.b • kEframe k y).1 = v none)
    (space : ∀ i, (C.d i)⁻¹ * (C.b • kEframe k y).2 (C.j i) = v (some i)) :
    C.atE y k (fun z => f (C.read z)) (difZ f (C.read y) v) := by
  have g : C.atE y k C.read v := by
    apply hasDifZ_pi_iff.mpr
    rintro (_ | i)
    · refine (((C.view y k).fst.sub (.const C.center.1)).const_smul C.b⁻¹).congr_value ?_
      rw [sub_zero]
      exact time
    · refine ((((C.view y k).snd.apply (C.j i)).sub (.const (C.center.2.1 (C.j i)))).const_smul
        (C.d i)⁻¹).congr_value ?_
      rw [sub_zero]
      exact space i
  exact (g.comp (by rwa [proj_ambient])).congr_value (by rw [proj_ambient])

private theorem clock (hf : HolAt f (C.read y)) :
    C.atE y 0 (fun z => f (C.read z)) (D none f (C.read y)) :=
  C.chain hf 0 (e none) (by simp [e, kEframe, C.nz]) (by simp [e, kEframe])

private theorem clock2 (hf : HolAt f (C.read y)) :
    C.b ^ 2 • kEderiv 0 (kEderiv 0 fun z => f (C.read z)) y =
      D none (D none f) (C.read y) :=
  C.scale2 ((C.clock (Form.regular_D hf none)).congr ((C.persists hf).mono fun _ hg =>
    (C.scale (C.clock hg)).symm))

private theorem drift (hf : HolAt f (C.read y)) (k : I) :
    C.atE y k.succ (fun z => f (C.read z))
      (∑ i, C.vel k y i • D (some i) f (C.read y)) := by
  let v : X := fun | none => 0 | some i => C.vel k y i
  refine (C.chain hf k.succ v (by simp [v, kEframe]) (fun i => ?_)).congr_value ?_
  · simp [v, kEframe, vel, form, div_eq_mul_inv, ← mul_assoc, mul_comm _ C.b]
  · rw [dif_sum hf, Fintype.sum_option]
    simp [v]

private theorem dvel (y) (k : I) (i) :
    C.atE y k.succ (fun z => C.vel k z i) (-(C.b * C.form.W i (C.read y))) := by
  have h : C.atE y k.succ (fun z => kQframe k z.2) (C.b • -y.2.1) := by
    refine ((C.view y k.succ).snd.linear (Frame.left (Frame.unit k))).congr_value ?_
    rw [Prod.smul_snd, map_smul, kEframe, Fin.cases_succ, Frame.twice]
  refine ((h.apply _).const_smul (C.form.ρ i)).congr_value ?_
  simp only [C.W_read, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

private theorem drift2 (hf : HolAt f (C.read y)) (k : I) :
    C.b ^ 2 • kEderiv k.succ (kEderiv k.succ fun z => f (C.read z)) y =
      -(C.b • ∑ i, C.form.W i (C.read y) • D (some i) f (C.read y)) +
      ∑ i, ∑ j, (C.vel k y i * C.vel k y j) • D (some i) (D (some j) f) (C.read y) := by
  apply C.scale2
  let g z := ∑ i, C.vel k z i • D (some i) f (C.read z)
  refine HasDifZ.congr (f := fun z => g (proj z)) ?_
    ((C.persists hf).mono fun _ hg => (C.scale (C.drift hg k)).symm)
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine .sum fun i _ =>
    ((C.dvel y k i).smul (C.drift (Form.regular_D hf (some i)) k)).congr_value ?_
  rw [proj_ambient, neg_smul, mul_smul, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [← mul_smul, Form.D_swap hf])

omit [ArcTheory] [KGeom] in
private theorem vel_mul (y) (i j) :
    ∑ k, C.vel k y i * C.vel k y j =
      (if i = j then C.form.ρ i ^ 2 else 0) - C.form.W i (C.read y) * C.form.W j (C.read y) := by
  have e : (C.j i = C.j j) = (i = j) :=
    propext Fin.succAbove_right_injective.eq_iff
  calc
    _ = (C.form.ρ i * C.form.ρ j) * (∑ k, kQframe k y.2 (C.j i) * kQframe k y.2 (C.j j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
    _ = _ := by
      rw [Frame.span, C.W_read, C.W_read, mul_sub, mul_mul_mul_comm _ (C.form.ρ j) _
        (y.2.1 (C.j j))]
      congr 1
      simp only [e]
      split
      · rename_i h
        rw [h, mul_one, sq]
      · rw [mul_zero]

omit [ArcTheory] [KGeom] in
private theorem contract (y) (d : I → I → KC) :
    ∑ k, ∑ i, ∑ j, (C.vel k y i * C.vel k y j) • d i j =
      (∑ i, C.form.ρ i ^ 2 • d i i) -
      ∑ i, ∑ j, (C.form.W i (C.read y) * C.form.W j (C.read y)) • d i j := by
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, vel_mul, sub_smul, ite_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem lap (hf : HolAt f (C.read y)) :
    C.b ^ 2 • (∑ k : I, kEderiv k.succ (kEderiv k.succ fun z => f (C.read z)) y) =
      C.form.L f (C.read y) + C.b ^ 2 • f (C.read y) -
      C.form.H C.b (C.form.H C.b f) (C.read y) := by
  simp_rw [Finset.smul_sum, C.drift2 hf]
  rw [Finset.sum_add_distrib, C.contract y (fun i j => D (some i) (D (some j) f) (C.read y)),
    C.form.HH hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [show C.form.b = C.b from rfl, add_smul, add_smul, Form.L]
  abel

open ChimeK

theorem transform (hf : HolAt f (C.read y)) :
    C.b ^ 2 • wave (fun z => f (C.read z)) y = C.form.op C.b f (C.read y) := by
  have ht : C.b ^ 2 • ((4 * KC.I) • TT.kJet (fun z => f (C.read z)) y 0) =
      C.form.t * D none f (C.read y) := by
    rw [sq, mul_smul, smul_comm C.b (4 * KC.I), TT.kJet, C.scale (C.clock hf),
      ← smul_assoc]
    rfl
  rw [wave, D2.wave, smul_sub, smul_sub, smul_add, ht, C.clock2 hf, C.lap hf, Form.op,
    Form.T, show C.form.τ = 1 from rfl, show C.form.a = -(4 * C.b ^ 2) from rfl,
    one_smul, neg_smul, mul_smul, smul_comm (C.b ^ 2) (3:KC), ofNat_smul_eq_nsmul,
    ofNat_smul_eq_nsmul (R := K)]
  abel

end Chart

theorem wave_congr [KSphCalc] {v w : ChimeK.Voice} {x r}
    (h : Set.EqOn v w (kBall r x)) : ChimeK.wave v x = ChimeK.wave w x := by
  unfold ChimeK.wave
  congr 1
  · exact h mem_kBall
  · exact funext fun _ => WidthOp.congr h mem_kBall
  · exact funext fun _ => funext fun _ => WidthOp.congr (WidthOp.congr h) mem_kBall

theorem Chart.balanced (C : Chart) (hb : High 0 C.b) {B}
    (hr : ∀ i, Price 0 (C.b / C.d i))
    (ha : ∀ i ∈ B, C.d i = C.b ∧ High 0 (C.center.2.1 (C.j i))) :
    C.form.Balanced B where
  ρ := hr
  axis i hi := by simp [Chart.form, (ha i hi).1, C.nz]
  b := hb
  w i := by
    have hz := KSph.price_iff.mp (KSph.price_zero C.center.2)
    simpa only [zero_add] using! (hr i).mul (hz (C.j i))
  thin i hi := by simpa only [zero_add] using! (hr i).mul_high (ha i hi).2
  τ := .one
  t := by
    have h : Price 0 KC.I := .I
    simpa only [zero_add] using! hb.price.smul ((Price.ofNat 4).mul h)
  a := by
    simpa only [mul_zero, zero_add] using! ((Price.ofNat 4).mul (hb.price.pow 2)).neg

end Recovery
end

section
namespace Recovery
open ZoomCalc Set

/-! ## Inverting the chart -/

namespace Chart

variable [Zoom] (C : Chart)

abbrev c := C.center.2.1 C.skip

def base (x : X) (i : I) := C.center.2.1 (C.j i) + C.d i * x (some i)

def top (x : X) := (1 - ∑ i, C.base x i ^ 2) * (C.c ^ 2)⁻¹

def lift (x : X) : KV 4 :=
  Fin.insertNth (α := fun _ : Fin (3+1) => K) C.skip
    (C.c * (C.top x).sqrt) (C.base x)

def write (x : X) : KESU :=
  (C.center.1 + C.b * x none, KSph.toSph (C.lift x))

theorem lift_skip (x) : C.lift x C.skip = C.c * (C.top x).sqrt :=
  Fin.insertNth_apply_same ..

theorem lift_j (x) (i) : C.lift x (C.j i) = C.base x i :=
  Fin.insertNth_apply_succAbove ..

theorem dot (v : KV 4) :
    v ⬝ᵥ v = v C.skip ^ 2 + ∑ i, v (C.j i) ^ 2 := by
  simp only [dotProduct, sq]
  exact Fin.sum_univ_succAbove ..

theorem sphere (q : KS3) :
    1 - ∑ i, q.1 (C.j i) ^ 2 = q.1 C.skip ^ 2 :=
  sub_eq_of_eq_add (q.2.symm.trans (C.dot _))

theorem base_read (y i) : C.base (C.read y) i = y.2.1 (C.j i) := by
  rw [base, read, mul_inv_cancel_left₀ (C.widths i), add_sub_cancel]

theorem write_time (x : X) (a : K) :
    (C.write (x + a • e none)).2 = (C.write x).2 := by
  have h : C.base (x + a • e none) = C.base x := by
    ext
    simp [base, e]
  simp only [write, lift, top, h]

structure Small : Prop where
  unit : ExactPrice 0 C.c
  high (i) : High 0 (C.d i)

private theorem nonneg {v : K} (h : High 0 (v - 1)) : 0 ≤ v := by
  simpa only [neg_add_cancel] using le_sub_iff_add_le.mp (abs_le.mp (abs_le_one h)).1

namespace Small

variable {C : Chart} (h : C.Small) {x : X}
include h

theorem write_read {y : KESU} (hy : High 0 (y.2.1 - C.center.2.1)) :
    C.write (C.read y) = y := by
  have g : C.lift (C.read y) = y.2.1 := by
    refine funext (Fin.succAboveCases C.skip ?_ fun i => (C.lift_j _ i).trans (C.base_read y i))
    have hp : High 0 (y.2.1 C.skip / C.c - 1) := by
      rw [div_sub_one h.unit.ne_zero]
      exact h.unit.div_high_zero_iff.mpr (hy.apply _)
    simp only [lift_skip, top, base_read, sphere, ← div_eq_mul_inv, ← div_pow]
    rw [K.sqrt_sq (nonneg hp), mul_div_cancel₀ _ h.unit.ne_zero]
  rw [write, g, KSph.toSph_val_self, read, mul_inv_cancel_left₀ C.nz, add_sub_cancel]

variable {p : ℝ}

private theorem top_high (hp : 0 ≤ p) (hd : ∀ i, High p (C.d i * x (some i))) :
    High p (C.top x - 1) := by
  have hc : ExactPrice 0 (C.c ^ 2) := by simpa only [mul_zero] using h.unit.pow 2
  rw [top, ← div_eq_mul_inv, div_sub_one hc.ne_zero, hc.div_high_iff, add_zero,
    show C.c ^ 2 = _ from (C.sphere C.center.2).symm, sub_sub_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  have hj := KSph.price_iff.mp (KSph.price_zero C.center.2) (C.j i)
  rw [sq_sub_sq, base, sub_add_eq_sub_sub, sub_self, zero_sub]
  simpa only [zero_add] using (hj.add (hj.add ((hd i).mono hp).price)).mul_high (hd i).neg

private theorem loosens (hx : Price 0 x) (i) : High 0 (C.d i * x (some i)) := by
  simpa only [zero_add] using (h.high i).mul_price (hx _)

theorem top_one (hx : Price 0 x) : High 0 (C.top x - 1) :=
  h.top_high le_rfl (h.loosens hx)

theorem sphere_lift (hx : Price 0 x) : C.lift x ⬝ᵥ C.lift x = 1 := by
  simp only [C.dot, lift_j, lift_skip, mul_pow, K.sq_sqrt (nonneg (h.top_one hx))]
  rw [top, ← div_eq_mul_inv, mul_div_cancel₀ _ (pow_ne_zero _ h.unit.ne_zero), sub_add_cancel]

theorem val_write (hx : Price 0 x) : (C.write x).2.1 = C.lift x :=
  congrArg Subtype.val (KSph.toSph_val_self ⟨_, h.sphere_lift hx⟩)

theorem write_j (hx : Price 0 x) (i) : (C.write x).2.1 (C.j i) = C.base x i := by
  rw [h.val_write hx, lift_j]

theorem read_write (hx : Price 0 x) : C.read (C.write x) = x := by
  funext i
  cases i with
  | none => exact (congrArg _ (add_sub_cancel_left ..)).trans (inv_mul_cancel_left₀ C.nz _)
  | some i => rw [read, h.write_j hx, base, add_sub_cancel_left, inv_mul_cancel_left₀ (C.widths i)]

theorem write_high (hp : 0 ≤ p) (hx : Price 0 x)
    (hd : ∀ i, High p (C.d i * x (some i))) :
    High p ((C.write x).2.1 - C.center.2.1) := by
  rw [high_pi_iff, h.val_write hx]
  refine Fin.succAboveCases C.skip ?_ fun i => ?_
  · have gl : Low 0 ((C.top x).sqrt + 1) := ExactPrice.one.low.of_abs_le
      (by rw [abs_one]; exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
    have g := (h.top_high hp hd).div gl
    have sq := sq_sub_sq (C.top x).sqrt 1
    rw [K.sq_sqrt (nonneg (h.top_one hx)), one_pow] at sq
    rw [sub_zero, sq, mul_div_cancel_left₀ _ gl.ne_zero] at g
    rw [Pi.sub_apply, lift_skip]
    simpa only [zero_add, mul_sub, mul_one] using! h.unit.price.mul_high g
  · rw [Pi.sub_apply, ← j, lift_j, base, add_sub_cancel_left]
    exact hd i

theorem write_close (hx : Price 0 x) : High 0 ((C.write x).2.1 - C.center.2.1) :=
  h.write_high le_rfl hx (h.loosens hx)

theorem hol_write [ElemTheory] : Hol C.write {x | Price 0 x} := by
  intro a ha m
  have base (i) : Arc (fun t => C.base (a t) i) := .add (.const _) (.mul (.const _) (ha _))
  have top : Arc (fun t => C.top (a t)) :=
    .mul (.sub (.const _) (.sum fun i _ => (base i).pow _)) (.const _)
  refine .pair (.add (.const _) (.mul (.const _) (ha none))) (KSph.arc_iff.mpr ?_)
  apply Arc.congr (f := fun t => C.lift (a t)) _ (fun _ ht => (h.val_write (m ht)).symm)
  refine Fin.succAboveCases C.skip ?_ fun i => (base i).congr (fun _ _ => (C.lift_j _ i).symm)
  simp only [lift_skip]
  exact .mul (.const _) (hol_sqrt ExactPrice.one.low top (fun _ ht => h.top_one (m ht)))

theorem lifts_write : LiftsOn C.write {x | Price 0 x} := by
  let s := {x : X | Price 0 x}
  have base (i) : LiftsOn (fun x => C.base x i) s :=
    .add (.const _) (.mul (.const _) (LiftsOn.id.apply _))
  have top : LiftsOn C.top s :=
    .mul (.sub (.const _) (.sum fun i _ => (base i).pow _)) (.const _)
  refine .pair (.add (.const _) (.mul (.const _) (LiftsOn.id.apply none)))
    (liftsOn_ksph_iff.mpr ?_)
  apply LiftsOn.congr (f := C.lift) _ (fun _ ht => (h.val_write ht).symm)
  refine .pi (Fin.succAboveCases C.skip ?_ fun i => (base i).congr
    (fun _ _ => (C.lift_j _ i).symm))
  simp only [lift_skip]
  exact .mul (.const _) top.sqrt

theorem smooth_write [ElemTheory] (l) : SmoothZ C.write (pad l) := by
  have subs {x y} (hx : x ∈ pad l) (hy : y ∈ kBall 0 x) : Price 0 y :=
    (price_pad hx).also (show High 0 (y - x) from hy).price
  exact ⟨0, h.lifts_write.mono (by rintro _ ⟨_, hx, hy⟩; exact subs hx hy),
    fun _ hx => h.hol_write.mono (fun _ => subs hx)⟩

theorem write_χ {i} (hi : C.j i = 3) {y} (hx : Price 0 x) (hy : Price 0 y)
    (e : x (some i) = y (some i)) : Rays.χ (C.write x) = Rays.χ (C.write y) := by
  apply KS3.chi_eq (KS3.chi_mem (C.write y).2)
  rw [KS3.cos_chi]
  change (C.write x).2.1 3 = (C.write y).2.1 3
  rw [← hi, h.write_j hx, h.write_j hy, base, base, e]

end Small

variable {r : ℝ} {x : X}

theorem read_clock (hb : ExactPrice r C.b) {y} (h : High r (y.1 - C.center.1)) :
    High 0 (C.read y none) :=
  hb.inv_smul_high_zero_iff.mpr h

theorem write_clock (hb : Price r C.b) (hx : High 0 x) :
    High r ((C.write x).1 - C.center.1) := by
  simpa only [write, add_sub_cancel_left, add_zero] using hb.mul_high (hx.apply none)

theorem read_space {i} (hd : ExactPrice r (C.d i)) {y}
    (h : High r ((y.2.1 - C.center.2.1) (C.j i))) :
    High 0 (C.read y (some i)) :=
  hd.inv_smul_high_zero_iff.mpr h

theorem write_width (h : C.Small) (hr : 0 ≤ r) (hd : ∀ i, Price r (C.d i))
    (hx : High 0 x) :
    High r ((C.write x).2.1 - C.center.2.1) := by
  refine h.write_high hr hx.price fun i => ?_
  simpa only [add_zero] using (hd i).mul_high (hx.apply (some i))

/-! ### A disc cut by the rim -/

variable {i : I}

def lo (i : I) (k : Ix) : K :=
  if k = some i then -KESU.z C.center / C.d i else -1

theorem lo_le (hc : C.center ∈ KESU.half) (hd : 0 < C.d i) : C.lo i ≤ 0 := by
  intro k
  rw [lo, Pi.zero_apply]
  split
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hd.le
  · exact neg_nonpos.mpr zero_le_one

theorem write_half (hs : C.Small) (hi : C.j i = 3) (hd : 0 < C.d i)
    (hx : Price 0 x) (hle : C.lo i ≤ x) : C.write x ∈ KESU.half := by
  change 0 ≤ (C.write x).2.1 3
  rw [← hi, hs.write_j hx, base, hi]
  have h := hle (some i)
  rw [lo, ite_eq_left rfl, div_le_iff₀' hd] at h
  exact neg_le_iff_add_nonneg'.mp h

theorem read_half (hi : C.j i = 3) (hd : 0 < C.d i)
    {y} (hy : y ∈ KESU.half) (hr : High 0 (C.read y)) :
    C.read y ∈ halfDisc (C.lo i) := by
  refine ⟨hr, fun k => ?_⟩
  rw [lo]
  split
  · subst k
    rw [read, hi, div_le_iff₀' hd, mul_inv_cancel_left₀ hd.ne', le_sub_iff_add_le]
    exact (neg_add_cancel _).trans_le hy
  · exact (abs_le.mp (abs_le_one (hr.apply k))).1

/-- Width estimate on χ: compare on the vertical axis. -/
theorem χ_width (hs : C.Small) (hr : 0 ≤ r) (hi : C.j i = 3)
    (hd : Price r (C.d i)) (hx : High 0 x) :
    High r (Rays.χ (C.write x) - Rays.χ C.center) := by
  let y k := if k = some i then x k else 0
  have hy : Price 0 y := fun k => by
    unfold y
    split
    · exact hx.price k
    · exact .zero
  have h : High r ((C.write y).2.1 - C.center.2.1) := by
    refine hs.write_high hr hy fun j => ?_
    by_cases e : j = i
    · subst j
      simpa only [add_zero, y, ↓reduceIte] using hd.mul_high (hx.apply (some i))
    · rw [show y (some j) = 0 from ite_eq_right (mt Option.some.inj e), mul_zero]
      exact .zero
  rw [hs.write_χ hi hx.price hy (ite_eq_left rfl).symm]
  obtain ⟨_, hp, h⟩ := h
  exact h.chi_sub.high hp

end Chart

open Rays in
theorem high_n [Zoom] {p : ℝ} {q y : KESU} (hs : ExactPrice 0 (Rays.s q))
    (hy : High p (y.2.1 - q.2.1)) : High p (n y - n q) := by
  obtain ⟨_, hp, hy⟩ := hy
  refine Price.high ?_ hp
  have h := (price_s_sub (x := y) (y := q) hy.chi_sub).smul (price_n y)
  rw [add_zero, sub_smul, s_smul_n] at h
  rw [← inv_smul_smul₀ hs.ne_zero (n y - n q), hs.inv_smul_price_iff, add_zero,
    smul_sub, s_smul_n]
  have g := Price.sub (show Price _ (KS3.xyz y.2 - KS3.xyz q.2) from hy.imQ) h
  rwa [sub_sub_sub_cancel_left] at g

/-! ## Applying local recovery -/

open Wave Rays ChimeK

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {ν : Phase} {k : ℝ}

structure Fits (P : Plan) (C : Chart) (l : X) (B : Finset I) : Prop where
  center : C.center ∈ KESU.half
  small : C.Small
  le : l ≤ 0
  maps : MapsTo C.write (pad l) KESU.half
  into : MapsTo C.write (halfDisc l) (P.isoDisc C.center)
  fromDisc : MapsTo C.read (P.isoDisc C.center) (halfDisc l)
  mode : Mode B l
  balanced : C.form.Balanced B

structure Problem (P : Plan) (ν : Phase) (k : ℝ) (v g : Voice) : Prop where
  valid : P.Valid k
  smooth : SmoothZ v KESU.half
  force : SmoothZ g KESU.half
  hue : P.Hue ν v
  paints : P.Paint ν g
  solves : EqOn (wave v) g KESU.half

namespace Fits

variable [BasicPaletteTheory] {C : Chart} {l : X} {B : Finset I} (h : Fits P C l B)
variable {v g : Voice}
include h

theorem close (hP : P.Valid k) : P.isoDisc C.center ⊆ kBall 0 C.center :=
  fun _ hy => Box.strict_ball hP.strip.width (Box.strict_mono hP.pos.le
    (hP.isoDisc_strict h.center hy))

omit [BasicPaletteTheory] in
theorem write_read {y} (hy : y ∈ kBall 0 C.center) : C.write (C.read y) = y :=
  h.small.write_read (mem_kBall_prod.mp hy).2

variable [ElemTheory]

omit [BasicPaletteTheory] in
theorem hol_write : Hol C.write (halfDisc l) :=
  h.small.hol_write.mono (fun _ hx => hx.1.price)

/-- It suffices to verify good-direction widths. -/
theorem run [ArcTheory] [GenericTheory] [IntegrationTheory] [Ext.Ell.KEllTheory] [KmanTheory]
    (H : Problem P ν k v g)
    (lines : ∀ i, Clear B i → Line l (fun x => v (C.write x)) i) :
    Hol v (P.isoDisc C.center) := by
  suffices hv : Hol (fun x => v (C.write x)) (halfDisc l) from
    (hv.comp C.hol_read h.fromDisc).congr (fun _ hy => congrArg _ (h.write_read
      (h.close H.valid hy)))
  have hv := H.smooth.comp (h.small.smooth_write l) (compact_pad l) h.maps
  have hg := H.force.comp (h.small.smooth_write l) (compact_pad l) h.maps
  have hol := H.paints.hol_isoDisc H.valid H.force.liftsOn h.center
  refine restore h.le h.mode h.balanced hv (.smul (.const (C.b ^ 2)) hg) ?_ lines
    (.smul (.const _) (hol.comp h.hol_write h.into))
  intro x hx
  have e := h.small.read_write hx.1.price
  have w := C.transform (y := C.write x) (germ hv (e.symm ▸ halfDisc_pad hx))
  rw [e] at w
  have hw := h.into hx
  exact w.symm.trans (congrArg _ ((wave_congr (r := 0) (fun _ hy =>
    congrArg v (h.write_read (kBall_trans hy (h.close H.valid hw))))).trans (H.solves hw.2)))

omit [ElemTheory] in
theorem adj (hP : P.Valid k) {x} (hx : x ∈ halfDisc l) :
    Adj P.s.L P.p C.center (C.write x) :=
  Box.strict_adj (hP.isoDisc_strict h.center (h.into hx))

omit [BasicPaletteTheory] in
theorem arc {x} (hx : x ∈ halfDisc l) (i) :
    Arc (fun t => C.write (x + t^2 • e i)) :=
  h.hol_write (.add (.const _) (.smul (.pow .id _) (.const _))) (fun _ ht => step hx i ht)

omit [ElemTheory] in
theorem move (hP : P.Valid k) {x y} (hx : x ∈ halfDisc l) (hy : y ∈ halfDisc l) :
    C.write y ∈ P.isoDisc (C.write x) := by
  rw [hP.isoDisc_eq h.center (h.into hx)]
  exact h.into hy

theorem core_line (H : Problem P ν k v g) (hc : Core P.s.L C.center) :
    Line l (fun x => v (C.write x)) none := by
  intro x hx
  have hw := (h.into hx).2
  have hc' := (h.adj H.valid hx).core_right H.valid.strip.width H.valid.pos hc
  refine (H.hue.temporal _ hw hc' (h.arc hx none).fst ?_).congr
    (fun _ _ => congrArg v (Prod.ext rfl (C.write_time _ _).symm))
  exact fun _ ht => ((Box.strict_core_iff hc').mp (H.valid.isoDisc_strict hw
    (h.move H.valid hx (step hx none ht)))).1

theorem rim_line (H : Problem P ν k v g) (hr : Rim P.s.L P.p C.center)
    {i} (hi : C.j i = 3) {j} (hj : some i ≠ j) :
    Line l (fun x => v (C.write x)) j := by
  intro x hx
  have hw := (h.into hx).2
  have hr' := (h.adj H.valid hx).rim_right H.valid.strip.width H.valid.pos hr
  refine H.hue.hol_slice H.valid H.smooth.liftsOn hw hr' (h.arc hx j) ?_
  intro t ht
  have hy := step hx j ht
  exact ⟨Box.strict_mono (H.valid.rimWidth_le_rate hw) (h.move H.valid hx hy).1,
    h.small.write_χ hi hy.1.price hx.1.price (by simp [e, hj])⟩

end Fits

/-! ## Fitting a chart at the core -/

variable [BasicPaletteTheory] {q : KESU}

theorem core_chart (hP : P.Valid k) (hq : q ∈ KESU.half) (hc : Core P.s.L q) :
    ∃ C : Chart, C.center = q ∧ Fits P C (fun _ => -1) Finset.univ := by
  have w := hP.strip.width
  obtain ⟨a, ha⟩ := w.exactAt q.1
  let r := P.rate q + a
  have hr : 0 < r := add_pos_of_pos_of_nonneg (hP.pos.trans_le (hP.rate_lower hq))
    ((w.price _).le ha.low)
  have ne := (mon_pos r).ne'
  let C : Chart := ⟨Fin.last 3, q, mon r, fun _ => mon r, ne, fun _ => ne⟩
  have hb : ExactPrice r C.b := .mon r
  have hz := hc.exact_z w
  have hs : C.Small := ⟨hz, fun _ => hb.price.high hr⟩
  have maps {x} (hx : Price 0 x) : C.write x ∈ KESU.half := by
    have d : High 0 (KESU.z (C.write x) - KESU.z q) := (hs.write_close hx).apply 3
    have e := d.abs_lt hz.low
    rw [abs_of_nonneg (show 0 ≤ KESU.z q from hq)] at e
    exact (neg_add_cancel _).symm.trans_le (le_sub_iff_add_le.mp (abs_le.mp e.le).1)
  have lo {x : X} (hx : High 0 x) (i) := (abs_le.mp (abs_le_one (hx.apply i))).1
  refine ⟨C, rfl, hq, hs, lo .zero, (fun _ hx => maps (price_pad hx)),
    ?_, ?_, .inl ⟨rfl, fun _ => lo⟩, ?_⟩
  · exact fun _ hx => ⟨(Box.strict_core_iff hc).mpr
      ⟨ha.div_high_iff.mpr (C.write_clock hb.price hx.1),
        ha.inv_smul_high_iff.mpr (C.write_width hs hr.le (fun _ => hb.price) hx.1)⟩,
      maps hx.1.price⟩
  · intro y hy
    have h := (Box.strict_core_iff hc).mp hy.1
    have high : High 0 (C.read y) := high_pi_iff.mpr fun
      | none => C.read_clock hb (ha.div_high_iff.mp h.1)
      | some i => C.read_space hb ((ha.inv_smul_high_iff.mp h.2).apply (C.j i))
    exact ⟨high, lo high⟩
  · refine C.balanced (hb.price.high hr) (fun _ => ?_) (fun i _ => ⟨rfl, ?_⟩)
    · simpa only [C, div_self ne] using (Price.one (A := K))
    · have hx := hc.high_s_zero w
      rw [s_eq, high_krad_iff] at hx
      rw [Chart.j, show C.skip = _ from rfl, Fin.succAbove_last_apply]
      exact hx.apply i

/-! ## Fitting a chart at the rim -/

theorem rim_chart (hP : P.Valid k) (hq : q ∈ KESU.half) (hc : Rim P.s.L P.p q) :
    ∃ (C : Chart) (i : I),
      C.center = q ∧ C.j i = 3 ∧ Fits P C (C.lo i) {i} := by
  have w := hP.strip.width
  have hz := (hc.price_z_base w).high hP.pos
  have ex := KSph.exactPrice_val q.2
  obtain ⟨skip, u⟩ := not_forall.mp (mt high_pi_iff.mpr ex.low)
  have ne : (3 : Fin 4) ≠ skip := fun e => u (by rw [← e]; exact hz)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ne
  obtain ⟨a, ha⟩ := w.exactAt (mid q)
  let p := P.rate q
  have hp : 0 < p := hP.pos.trans_le (hP.rate_lower hq)
  let r := p + a
  have le : p ≤ r := le_add_of_nonneg_right ((w.price _).le ha.low)
  have hr := hp.trans_le le
  let width j := if j = i then r else p
  have low (j) : p ≤ width j := by unfold width; split; exact le; exact le_rfl
  have upper (j) : width j ≤ r := by unfold width; split; exact le_rfl; exact le
  let C : Chart := ⟨skip, q, mon r, fun j => mon (width j), (mon_pos _).ne',
    fun _ => (mon_pos _).ne'⟩
  change C.j i = 3 at hi
  have hb : ExactPrice r C.b := .mon _
  have hd (j) : ExactPrice (width j) (C.d j) := .mon _
  have d : C.d i = C.b := congrArg mon (ite_eq_left rfl)
  have hd' (j) : Price p (C.d j) := (hd j).price.mono (low j)
  have pos : 0 < C.d i := mon_pos _
  have hs : C.Small := ⟨⟨ex.price _, u⟩, fun j => (hd' j).high hp⟩
  refine ⟨C, i, rfl, hi, hq, hs, C.lo_le hq pos, ?_, ?_, ?_, .inr ⟨i, rfl⟩, ?_⟩
  · exact fun _ hx => C.write_half hs hi pos (price_pad hx) fun j =>
      (le_max_right ..).trans (hx j).1
  · exact fun _ hx => ⟨(Box.strict_rim_iff w hP.pos hc).mpr
      ⟨ha.div_high_iff.mpr (C.write_clock hb.price hx.1),
        ha.div_high_iff.mpr (C.χ_width hs hr.le hi (d.symm ▸ hb.price) hx.1),
        high_n (hc.exact_s w hP.pos) (C.write_width hs hp.le hd' hx.1)⟩,
      C.write_half hs hi pos hx.1.price hx.2⟩
  · intro y hy
    have h := (Box.strict_rim_iff w hP.pos hc).mp hy.1
    refine C.read_half hi pos hy.2 (high_pi_iff.mpr fun
      | none => C.read_clock hb (ha.div_high_iff.mp h.1)
      | some j => C.read_space (hd j) ?_)
    unfold width
    split
    · subst j
      rw [hi]
      obtain ⟨_, hlt, g⟩ := ha.div_high_iff.mp h.2.1
      exact (price_z_sub g).high hlt
    · have g : High p (y.2.1 - q.2.1) := (mem_kBall_prod.mp (Box.strict_ball w hy.1)).2
      exact g.apply _
  · refine C.balanced (hb.price.high hr)
      (fun j => (hd j).div_price_zero_iff.mpr (hb.price.mono (upper j))) ?_
    intro j hj
    obtain rfl : j = i := Finset.mem_singleton.mp hj
    rw [hi]
    exact ⟨d, hz⟩

/-! ## Restoration theorem -/

theorem Problem.restore [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    [Ext.Ell.KEllTheory] [KmanTheory]
    {v g} (H : Problem P ν k v g) : P.Paint ν v := by
  apply H.hue.paint H.valid H.smooth.liftsOn
  rintro q hq (hc|hr)
  · obtain ⟨C, rfl, h⟩ := core_chart H.valid hq hc
    exact h.run H fun
      | none, _ => h.core_line H hc
      | some j, hj => (hj (Finset.mem_univ _)).elim
  · obtain ⟨C, i, rfl, hi, h⟩ := rim_chart H.valid hq hr
    exact h.run H fun _ hj => h.rim_line H hr hi (by
      rintro rfl; exact hj (Finset.mem_singleton_self _))

end Recovery
end

open ZoomCalc Wave
variable [Request] [Design] [Block] [Loom]

public theorem makeRestore [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [Ext.Ell.KEllTheory] [KmanTheory] [BasicPaletteTheory] : RestoreTheory where
  restore h p s f g e := Recovery.Problem.restore ⟨p, s, f, h, g, e⟩

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.makeRestore

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
