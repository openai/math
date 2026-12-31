module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Construct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Adia
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Reversal across a spacelike edge

See CLK S7. We have data a(s) along a curve y=b(s) with
d=q−b' positive; we need data for a new patch with constant
edge y-coordinate. With shift T, speed v=T' and boost B=d/v,
`Sample.flip` gives the matching samples. We verify the constraints
directly (no need to construct a collar chart change). At this seam
there is no singular gas behavior: the model q is positive.

It is useful to control the rate of change of the boost *without*
any estimates on time derivatives of the metric. Here we choose T
using a simple tracking ODE. If Q is the frozen reference for q and
W the frozen reference for s−T(s), set

  T' = (d/Q) · (1 + T − s + W)

with exact final data. Since d/Q is close to 1 the error equation
is stable backwards. This gives good tracking of s−T and the needed
slow variation and regularity of B.

`Schedule.reverse` gives the new slow path, entry data for the E
patch, and matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

open scoped FilterAll RealArith
open Ultra

/-! ## Sample transformation -/

namespace Sample

private def flip (a : Sample) (v B B' τ : ℝ) : Sample where
  q := B/v
  k := (-B'/B - a.k)/v
  R := Real.exp (-τ)*a.R
  l := a.P/B
  P := B*a.l
  gas u := Real.exp τ * (4*B^2/u^2) * a.gas (4*B^2/u)

variable {a : Sample} {v B B' τ : ℝ}

private def amp (a : Sample) (z : ℝ) := z^2*a.gas (z^2)

private lemma amp_flip (z : ℝ) :
    (a.flip v B B' τ).amp z = Real.exp τ * a.amp (2*B/z) := by
  by_cases h : z = 0
  · simp [amp,h]
  simp only [amp, flip, div_pow, mul_pow, show (2:ℝ)^2 = 4 by norm_num]
  field_simp

private lemma vacuum (h : ∀ u, u ≤ 0 → a.gas u = 0) {u : ℝ} (hu : u ≤ 0) :
    (a.flip v B B' τ).gas u = 0 := by
  simp only [flip, h _ (div_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*B^2) hu), mul_zero]

open MeasureTheory

private lemma moment_flip (h : 0 < B) (i : ℕ) (hi : i ≤ 2) :
    (a.flip v B B' τ).moment i =
      (Real.exp τ^2*(4*B^2)^i/(4*B^2))*a.moment (2-i) := by
  let k := 4*B^2
  have p : 0 < k := by unfold k; positivity
  have inv : Function.Involutive (fun u => k/u) := fun _ => div_div_cancel₀ p.ne'
  let S := ({0} : Set ℝ)ᶜ
  have im : (fun u => k/u) '' S = S := Subset.antisymm
    (image_subset_iff.mpr fun _ hx => div_ne_zero p.ne' hx)
    (fun _ hx => ⟨_, div_ne_zero p.ne' hx, inv _⟩)
  have d : ∀ u ∈ S, HasDerivWithinAt (fun x => k/x) (-(k/u^2)) S u :=
    fun u hu => (((hasDerivAt_const u k).div (hasDerivAt_id' u) hu).congr_deriv
      (by simp [neg_div])).hasDerivWithinAt
  have ae : ∀ᵐ u ∂volume, u ∈ S := by simp [ae_iff,S]
  have eq := integral_image_eq_integral_abs_deriv_smul (measurableSet_singleton 0).compl d
    inv.injective.injOn (fun u => u^i * (a.flip v B B' τ).gas u ^ 2)
  rw [im, Measure.restrict_eq_self_of_ae_mem ae] at eq
  unfold moment Pulse.moment
  rw [eq, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae.mono fun u hu => ?_)
  change u ≠ 0 at hu
  change |-(k/u^2)| * ((k/u)^i * (Real.exp τ * (k/(k/u)^2) * a.gas (k/(k/u)))^2) =
    (Real.exp τ^2*k^i/k) * (u^(2-i)*a.gas u^2)
  rw [div_div_cancel₀ p.ne', abs_neg, abs_of_pos (by positivity), div_pow k u i,
    pow_sub₀ u hu hi]
  field_simp

private lemma stress (h : 0 < B) :
    let c := a.flip v B B' τ
    c.D = a.U/(4*B^2) ∧ c.U = 4*B^2*a.D ∧ c.pd = a.pd := by
  simp only [D,U,pd,A,Sample.C]
  rw [moment_flip h 0 (by decide), moment_flip h 2 (by decide), moment_flip h 1 (by decide)]
  simp only [flip, Real.exp_neg, Nat.reduceSub]
  refine ⟨?_,?_,?_⟩ <;> field_simp

private lemma identities (hv : 0 < v) (hb : 0 < B) :
    let c := a.flip v B B' τ
    (-(v-1)*Real.exp (-τ)*a.R + Real.exp (-τ)*a.dR (v*B)) * v⁻¹ = c.dR c.q ∧
    ((a.dP (v*B)*B - a.P*B')/B^2)*v⁻¹ = c.dl c.q ∧
    (B'*a.l + B*a.dl (v*B))*v⁻¹ = c.dP c.q := by
  dsimp only [dR, dl, dP]
  rw [(stress hb).1, (stress hb).2.1, (stress hb).2.2]
  simp only [flip]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> rarith

end Sample

/-! ## Reversal of curve data -/

private def gap (b : ℝ → ℝ) (a : ℝ → Sample) (s : ℝ) :=
  (a s).q - deriv b s

private structure Clock where
  T : ℝ ≃o ℝ
  B : ℝ → ℝ

namespace Clock

private def v (c : Clock) := deriv c.T

private def τ (c : Clock) (s : ℝ) := c.T s - s

private def reverse (c : Clock) (a : ℝ → Sample) (s : ℝ) :=
  (a s).flip (c.v s) (c.B s) (deriv c.B s) (c.τ s)

private structure Good (c : Clock) (m : ℕ) (d : ℝ → ℝ) : Prop where
  nz : (m : ℕ∞ω) ≠ 0
  T : ContDiff ℝ (m+1) c.T
  B : ContDiff ℝ (m+1) c.B
  speed : ∀ s, c.v s ∈ Ioo (1/2) 2
  pos : ∀ s, 0 < c.B s
  law : ∀ s, c.v s * c.B s = d s

namespace Good

variable {c : Clock} {m : ℕ} {b d : ℝ → ℝ} {a : ℝ → Sample}
variable (h : c.Good m d)
include h

private lemma vpos (s : ℝ) : 0 < c.v s := lt_trans (by norm_num) (h.speed s).1

private lemma cd : ContDiff ℝ m c.T := h.T.of_le le_self_add

private lemma cdv : ContDiff ℝ m c.v := h.T.deriv'

private lemma cdb : ContDiff ℝ m c.B := h.B.of_le le_self_add

private lemma cdt : ContDiff ℝ m c.τ := h.cd.sub contDiff_id

private lemma dt (s : ℝ) : HasDerivAt c.T (c.v s) s :=
  (h.cd.differentiable h.nz s).hasDerivAt

private lemma db (s : ℝ) : HasDerivAt c.B (deriv c.B s) s :=
  (h.cdb.differentiable h.nz s).hasDerivAt

private lemma inv : ContDiff ℝ m c.T.symm :=
  c.T.toHomeomorph.contDiff_symm_deriv (fun _ => (h.vpos _).ne') h.dt h.cd

private lemma dinv (s : ℝ) : HasDerivAt c.T.symm (c.v (c.T.symm s))⁻¹ s :=
  (h.dt _).of_local_left_inverse h.inv.continuous.continuousAt (h.vpos _).ne'
    (.of_forall c.T.apply_symm_apply)

private lemma varies (reg : Varies m a) {Z : ℝ} (supp : ∀ s u, (a s).gas u ≠ 0 → u ∈ Ioo 0 Z) :
    Varies m (c.reverse a) where
  q := h.cdb.div h.cdv (fun _ => (h.vpos _).ne')
  k := ((h.B.deriv'.neg.div h.cdb (fun _ => (h.pos _).ne')).sub reg.k).div
    h.cdv (fun _ => (h.vpos _).ne')
  R := h.cdt.neg.exp.mul reg.R
  l := reg.P.div h.cdb (fun _ => (h.pos _).ne')
  P := h.cdb.mul reg.l
  gas := by
    refine contDiff_iff_contDiffAt.mpr ?_
    rintro ⟨s,u⟩
    let k (t : ℝ × ℝ) := 4*c.B t.1^2
    have kp t : 0 < k t := by unfold k; have := h.pos t.1; positivity
    have ck : ContDiff ℝ m k := contDiff_const.mul ((h.cdb.comp contDiff_fst).pow 2)
    by_cases hn : u = 0
    · subst u
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_const.mul continuous_snd).continuousAt.eventually_lt
        ck.continuous.continuousAt (show Z*0 < k (s,0) by simpa using kp (s,0)))] with t ht
      have : (a t.1).gas (k t/t.2) = 0 := by
        by_contra pop
        obtain ⟨p,r⟩ := supp _ _ pop
        have pos : 0 < t.2 := by
          by_contra! neg
          exact p.not_ge (div_nonpos_of_nonneg_of_nonpos (kp t).le neg)
        exact ht.not_gt ((div_lt_iff₀ pos).mp r)
      exact mul_eq_zero_of_right _ this
    · exact (((h.cdt.exp.comp contDiff_fst).contDiffAt).mul (ck.contDiffAt.div
        (contDiffAt_snd.pow 2) (pow_ne_zero _ hn))).mul (reg.gas.contDiffAt.comp (s,u)
          (contDiffAt_fst.prodMk (ck.contDiffAt.div contDiffAt_snd hn)))

private lemma log (s : ℝ) :
    -(deriv c.B s)/c.B s =
      deriv c.v s/c.v s - deriv d s/d s := by
  have dx := (((h.cdv.differentiable h.nz s).hasDerivAt).mul (h.db s)).deriv
  rw [← show c.v * c.B = d from funext h.law, dx, Pi.mul_apply]
  have := h.vpos s
  have := h.pos s
  field_simp
  rarith

omit h in
private lemma constrained (h : c.Good m (gap b a)) (ha : Constrained b a) (x : ℝ) :
    Constrained (fun _ => x) (c.reverse a ∘ c.T.symm) := by
  intro t
  rw [deriv_const', sub_zero]
  let s := c.T.symm t
  have z : Tangential a s (c.v s*c.B s) := h.law s ▸ ha s
  have ids := Sample.identities (a := a s) (τ := c.τ s) (B' := deriv c.B s)
    (h.vpos s) (h.pos s)
  have e : HasDerivAt (fun r => Real.exp (-c.τ r)) (-(c.v s-1)*Real.exp (-c.τ s)) s :=
    (((h.dt s).sub (hasDerivAt_id' s)).neg.exp).congr_deriv (mul_comm ..)
  exact ⟨((e.mul z.R).comp t (h.dinv t)).congr_deriv ids.1,
    ((z.P.div (h.db s) (h.pos s).ne').comp t (h.dinv t)).congr_deriv ids.2.1,
    (((h.db s).mul z.l).comp t (h.dinv t)).congr_deriv ids.2.2⟩

omit h in
private lemma seam {i e : Leg} (h : c.Good m (gap i.edge a))
    (hi : take i.p i.edge = a)
    (he : take e.p e.edge = c.reverse a ∘ c.T.symm)
    (s : ℝ) : Pair.Match ⟨i,e,c.T⟩ s := by
  subst a
  let j : Pair := ⟨i,e,c.T⟩
  let u := read i.p (j.onI s)
  have eq : read e.p (j.onE s) = u.flip (c.v s) (c.B s) (deriv c.B s) (c.τ s) :=
    (congrFun he (c.T s)).trans (congrArg _ (c.T.symm_apply_apply s))
  have dv : deriv j.shift = c.v := rfl
  have law : c.v s*c.B s = j.d s := h.law s
  have vp := h.vpos s
  have bp := h.pos s
  change j.Match s
  constructor
  · change (c.v s)^2 * (read e.p _).q = _
    rw [eq, ← law]
    simp only [Sample.flip]
    field_simp
  · change c.v s * (read e.p _).k + u.k = _
    rw [eq]
    simp only [Sample.flip]
    exact (by rw [mul_div_cancel₀ _ vp.ne', sub_add_cancel] : _ = _).trans (h.log s)
  · change (read e.p _).R = Real.exp (s - c.T s) * u.R
    rw [eq, ← neg_sub (c.T s)]
    rfl
  · change (read e.p _).l = c.v s/j.d s * u.P
    rw [eq, ← law]
    simp only [Sample.flip]
    field_simp
  · change (read e.p _).P = j.d s/c.v s * u.l
    rw [eq, ← law]
    simp only [Sample.flip]
    field_simp
  · intro z p
    rw [dv, ← law, show 2*(c.v s*c.B s)/(c.v s*z) = 2*c.B s/z by field_simp,
      Pulse.f, ite_eq_left (by positivity), Pulse.f, ite_eq_left p]
    change (read e.p _).amp _ = Real.exp (c.τ s) * u.amp z
    rw [eq, Sample.amp_flip, div_div_cancel₀ (by positivity)]

end Good
end Clock

/-! ## Frozen identification -/

private lemma band_flip {q z : ℝ} (hq : 0 < q) (b : Band q z) :
    Band q (2*q/z) := by
  have p := b.pos hq.ne'
  have eq : Radial.energy q (2*q/z) = -Radial.energy q z := by
    unfold Radial.energy
    field_simp
    rarith
  rwa [Band.energy_iff (by positivity), eq, abs_neg, ← Band.energy_iff p]

private lemma frozen_amp {r : Radial} {y z : ℝ} (p : 0 < z) :
    (frozen r y).amp z = r.f y z := (r.f_eq_pulse_gas (0,y) p).symm

private lemma frozen_flip {f : Shot} {y x : ℝ}
    (h : f.Match y x) (hq : 0 < f.I.q y) :
    (frozen f.I y).flip 1 (f.I.q y) 0 (-f.w y) = frozen f.E x := by
  apply Sample.ext
  · exact (div_one _).trans h.q.symm
  · simp only [Sample.flip, neg_zero, zero_div, zero_sub, div_one]; exact h.k.symm
  · simp only [Sample.flip, neg_neg]; exact h.R.symm
  · exact h.l.symm
  · change f.I.q y * f.I.l y = 1 - f.E.q x * f.E.l x
    rw [h.q,h.l, mul_div_cancel₀ _ hq.ne', Radial.P]
    rarith
  · let a := (frozen f.I y).flip 1 (f.I.q y) 0 (-f.w y)
    have e (z) (p : 0 < z) : a.amp z = (frozen f.E x).amp z := by
      unfold a
      rw [Sample.amp_flip, frozen_amp (by positivity), frozen_amp p, ← h.f _ (by positivity),
        div_div_cancel₀ (by positivity)]
    funext u
    rcases le_or_gt u 0 with n|p
    · exact (Sample.vacuum (fun _ => Radial.pulse_vacuum _ _) n).trans
        (Radial.pulse_vacuum _ _ n).symm
    · have z := e _ (Real.sqrt_pos.mpr p)
      rw [Sample.amp, Sample.amp, Real.sq_sqrt p.le] at z
      exact mul_left_cancel₀ p.ne' z

private lemma Follows.flip {r r' : Radial} {x y : ℝ} {a : Hy Sample}
    (h : Follows r x a) (p : 0 < r.q x) {w : ℝ}
    (e : (frozen r x).flip 1 (r.q x) 0 w = frozen r' y)
    {v B B' τ : Hy ℝ} (hv : Near (𝓝 1) v) (hb : Near (𝓝 (r.q x)) B)
    (hd : Near (𝓝 0) B') (ht : Near (𝓝 w) τ) :
    Follows r' y (a.flip v B B' τ) := by
  have pb := hb.ev_pos p
  have same : r'.q y = r.q x := (congrArg Sample.q e).symm.trans (div_one _)
  constructor
  · change Near (𝓝 (frozen r' y).q) _; rw [← e]
    exact hb.div hv one_ne_zero
  · change Near (𝓝 (frozen r' y).k) _; rw [← e]
    exact ((hd.neg.div hb p.ne').sub h.k).div hv one_ne_zero
  · change Near (𝓝 (frozen r' y).R) _; rw [← e]
    exact ht.neg.expR.mul h.R
  · change Near (𝓝 (frozen r' y).l) _; rw [← e]
    exact h.P.div hb p.ne'
  · change Near (𝓝 (frozen r' y).P) _; rw [← e]
    exact hb.mul h.l
  have band (z : Hy ℝ) (hz : Ev (0 < z)) (pop : Ev ((a.flip v B B' τ).gas (z^2) ≠ 0)) :
      ∃ z₀, Near (𝓝 z₀) z ∧ Band (r'.q y) z₀ := by
    let z' : Hy ℝ := 2*B/z
    have hz' : Ev (0 < z') := filter_all _ => div_pos (mul_pos (by norm_num) ¡pb) ¡hz
    obtain ⟨u,hu,b⟩ := h.tracks.band z' hz' (filter_all _ => by
      intro e
      apply ¡pop
      simp only [z', div_pow, mul_pow, show (2:ℝ)^2 = 4 by norm_num] at e
      simp only [Sample.flip, e, mul_zero])
    rw [same]
    exact ⟨_, (((Near.const 2).mul hb).div hu (b.pos p.ne').ne').congr
      (filter_all _ => div_div_cancel₀ (mul_ne_zero (by norm_num) (¡pb).ne')), band_flip p b⟩
  refine ⟨?_, filter_all _ => fun u => Sample.vacuum ¡h.tracks.vacuum, band, ?_, ?_⟩
  · filter_upwards [h.tracks.nonneg] with _ n u
    exact mul_nonneg (by positivity) (n _)
  · intro z₀ pz z nz
    change Near _ ((a.flip v B B' τ).amp z)
    rw [← frozen_amp pz, ← e, Sample.amp_flip, frozen_amp (by positivity)]
    exact (ht.expR.mul (h.tracks.amplitude (by positivity)
      (((Near.const 2).mul hb).div nz pz.ne'))).congr (.of_forall (Sample.amp_flip _).symm)
  · intro z hz nz
    have vac : Ev ((a.flip v B B' τ).gas (z^2) = 0) := by
      by_contra pop
      obtain ⟨_,n,b⟩ := band z hz (ev_not.mpr pop)
      rw [same] at b
      exact (b.pos p.ne').ne' (n.unique nz)
    exact (Near.const 0).congr (filter_all _ => by simp [¡vac])

/-! ## Backwards tracking -/

private lemma primitive {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) (H : ℝ) :
    ContDiff ℝ (m+1) (fun s => ∫ x in H..s, f x) := by
  have d s := (hf.continuous.integral_hasStrictDerivAt H s).hasDerivAt
  rw [contDiff_succ_iff_deriv]
  exact ⟨fun s => (d s).differentiableAt, by simp,
    by rw [show deriv (fun s => ∫ x in H..s, f x) = f from funext fun s => (d s).deriv]; exact hf⟩

/-- Stable backwards scalar filter. -/
private lemma filter_ode {m : ℕ} {r g : ℝ → ℝ}
    (hr : ContDiff ℝ m r) (hg : ContDiff ℝ m g)
    (late : ∀ᶠ s in atTop, g s = 0) :
    ∃ E : ℝ → ℝ, ContDiff ℝ (m+1) E ∧
      (∀ s, HasDerivAt E (r s*E s + g s) s) ∧ (∀ᶠ s in atTop, E s = 0) ∧
      ∀ δ : ℝ, 0 < δ → (∀ s, |g s| ≤ δ*r s) → ∀ s, |E s| ≤ δ := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp late
  let w s := Real.exp (-(∫ t in H..s, r t))
  have p s : 0 < w s := Real.exp_pos _
  have cw := (primitive hr H).neg.exp
  have dw s : HasDerivAt w (w s * -r s) s :=
    (hr.continuous.integral_hasStrictDerivAt H s).hasDerivAt.neg.exp
  let E s := (∫ t in H..s, w t*g t) / w s
  have l s (hs : H ≤ s) : E s = 0 := by
    have e := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
      (show EqOn (fun t => w t*g t) (fun _ => 0) (uIcc H s)
      from fun t ht => by rw [uIcc_of_le hs] at ht; dsimp; rw [hH t ht.1, mul_zero])
    simp [E, e]
  have c : ContDiff ℝ m (fun t => w t*g t) := (cw.of_le le_self_add).mul hg
  refine ⟨E, (primitive c H).div cw (fun s => (p s).ne'), ?_,
    eventually_atTop.mpr ⟨H, l⟩, ?_⟩
  · intro s
    have := p s
    refine (((c.continuous.integral_hasStrictDerivAt H s).hasDerivAt).div (dw s)
      this.ne').congr_deriv ?_
    dsimp only [E]
    field_simp
    rarith
  · intro δ hd b s
    rcases le_total H s with hs|hs
    · simpa [l s hs] using hd.le
    unfold E
    rw [abs_div, abs_of_pos (p s), div_le_iff₀ (p s), intervalIntegral.integral_symm, abs_neg]
    have int : IntervalIntegrable (fun t => w t * (δ*r t)) MeasureTheory.volume s H :=
      (cw.continuous.mul (continuous_const.mul hr.continuous)).intervalIntegrable ..
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le hs
      (.of_forall fun t _ => ?_) int) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p t)]
      exact mul_le_mul_of_nonneg_left (b t) (p t).le
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -δ*w t)
        (fun t _ => ((dw t).const_mul _).congr_deriv (by rarith)) int]
      rarith [hd * p H]

private lemma iso {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hp : ∀ s, 1/2 < deriv f s) :
    ∃ T : ℝ ≃o ℝ, (T : ℝ → ℝ) = f := by
  have m := strictMono_of_deriv_pos (fun s => (hp s).trans' (by norm_num))
  have o : Function.Surjective f := by
    intro y
    let r := 2*|y-f 0|
    have n : 0 ≤ r := by unfold r; positivity
    have l := abs_le.mp (le_refl |y-f 0|)
    have mv s := mvt f (deriv f) 0 s (fun x _ => (hd x).hasDerivAt)
    obtain ⟨u,_,e⟩ := mv (-r)
    obtain ⟨v,_,e'⟩ := mv r
    obtain ⟨x,_,h⟩ := intermediate_value_Icc (by rarith [n] : -r ≤ r) hd.continuous.continuousOn
      (show y ∈ Icc (f (-r)) (f r) from
        ⟨by rarith [e,n * hp u,l,show r = 2*|y-f 0| from rfl],
          by rarith [e',n * hp v,l,show r = 2*|y-f 0| from rfl]⟩)
    · exact ⟨x,h⟩
  exact ⟨m.orderIsoOfSurjective _ o,rfl⟩

/-! ## Scheduling the seam -/

@[expose] public section

structure Schedule where
  route : Route
  ε : ℝ
  safe : route.Safe ε

namespace Schedule

variable (S : Schedule)

def b : ℝ := S.route.final.h + S.ε

def edge (x : ℝ) := S.route.top x - S.ε

def patch (r : Region) : Patch := ⟨S.route,r,S.ε⟩

def profile := S.route.profile .I

lemma edge_eq (x : ℝ) : S.edge x = (S.route.path x).Y - S.b := by
  unfold edge Route.top b; rarith

lemma zone (x : ℝ) : S.route.Zone .I x (S.edge x) :=
  sub_lt_self _ S.safe.pos

lemma gt (x : ℝ) : S.route.root .I x < S.edge x := by
  unfold edge; rarith [S.safe.gap x,S.safe.pos]

lemma safe_patch (r : Region) : (S.patch r).Safe := S.safe

/-- Data from the I solution. -/
structure Outgoing (p : Hy (ℝ → ℝ)) (a : Hy (ℝ → Sample)) : Prop where
  slow : Slow S.route.m p
  cd : Ev (ContDiff ℝ (S.route.m + 1) p)
  varies : Ev (Varies S.route.m a)
  follows {s : Hy ℝ} {x} : Near (𝓝 x) (p s) → Follows (S.profile x) (S.edge x) (a s)
  constrained : Ev (Constrained (S.edge ∘ p) a)
  start : Ev (∀ᶠ s in atBot, ∀ u, (a s).gas u = 0)
  late : Ev (∀ᶠ s in atTop, a s = frozen (S.profile 1) (S.edge 1))

/-- Matching conclusion. -/
structure Matches (p : ℝ → ℝ) (a a' : ℝ → Sample) (T : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ S.route.m T
  speed : ∀ s, deriv T s ∈ Ioo (1/2) 2
  onto : Function.Surjective T
  late : ∀ᶠ s in atTop, T s = s - S.route.final.w (S.route.final.Y - S.b)
  seam (i e : Leg) : i.edge = S.edge ∘ p →
    take i.p i.edge = a → take e.p e.edge = a' → ∀ s, Pair.Match ⟨i,e,T⟩ s

lemma order : (S.route.m : ℕ∞ω) + 1 ≤ S.route.n := by
  exact_mod_cast Nat.le_trans (by omega : S.route.m + 1 ≤ S.route.m + 2) S.route.order

lemma cd_edge : ContDiff ℝ (S.route.m+1) S.edge :=
  (S.route.cd_top.sub contDiff_const).of_le S.order

end Schedule
end

namespace Schedule
variable (S : Schedule)

private def q (x : ℝ) := (S.profile x).q (S.edge x)
private def w (x : ℝ) := (S.route.path x).w (S.edge x)

private lemma qpos (x : ℝ) : 0 < S.q x := (S.zone x).q_pos (S.gt x)

private lemma cdq : ContDiff ℝ (S.route.m+1) S.q :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (((S.zone x).regular (S.gt x).ne').q.of_le S.order).comp
      (f := fun x => (x,S.edge x)) x (contDiffAt_id.prodMk S.cd_edge.contDiffAt)

private lemma cdw : ContDiff ℝ (S.route.m+1) S.w :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (((S.route.roll.low x).w _ (S.gt x) (S.zone x).topI).of_le S.order).comp
      (f := fun x => (x,S.edge x)) x (contDiffAt_id.prodMk S.cd_edge.contDiffAt)

private lemma id_flip (x : ℝ) :
    (frozen (S.profile x) (S.edge x)).flip 1 (S.q x) 0 (-S.w x) =
      frozen (S.route.profile .E x) S.b := by
  apply frozen_flip _ (S.qpos x)
  have e := (S.route.roll.frozen x).matching _ (S.gt x) (S.zone x).topI
  rwa [show (S.route.path x).Y - S.edge x = S.b from by rarith [S.edge_eq x]] at e

namespace Outgoing

variable {S} {p : Hy (ℝ → ℝ)} {a : Hy (ℝ → Sample)} (h : S.Outgoing p a)
include h

local notation "Q" => S.q ∘ p
local notation "W" => S.w ∘ p
local notation "D" => gap (S.edge ∘ p) a

private structure Timed (S : Schedule) (p : Hy (ℝ → ℝ)) (a : Hy (ℝ → Sample)) (c : Hy Clock) :
    Prop where
  good : Ev (c.Good S.route.m (gap (S.edge ∘ p) a))
  late : Ev (∀ᶠ s in atTop, c.v s = 1 ∧ c.B s = S.q 1 ∧ c.τ s = -S.w 1)
  speed (s : Hy ℝ) : Near (𝓝 1) (c.v s)
  near {s : Hy ℝ} {x} : Near (𝓝 x) (p s) → Near (𝓝 (S.q x)) (c.B s) ∧
    Near (𝓝 0) (deriv c.B s) ∧ Near (𝓝 (-S.w x)) (c.τ s)

omit h in
private lemma late_deriv (f : ℝ → ℝ) (x : ℝ) (hf : ∀ᶠ s in atTop, f s = x) :
    ∀ᶠ s in atTop, deriv f s = 0 := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_gt_atTop b] with s hs
  exact ((hasDerivAt_const s x).congr_of_eventuallyEq
    ((eventually_ge_nhds hs).mono hb)).deriv

private lemma timed : ∃ c : Hy Clock, Timed S p a c := by
  have one : 1 ≤ (S.route.m : ℕ∞ω)+1 := le_add_self
  have nz : (S.route.m : ℕ∞ω)+1 ≠ 0 := (zero_lt_one.trans_le one).ne'
  let r : Hy (ℝ → ℝ) := fun s => D s / (Q) s
  let g : Hy (ℝ → ℝ) := fun s => r s - 1 + deriv (W) s
  have cq : Ev (ContDiff ℝ (S.route.m+1) (Q)) := filter_all _ => S.cdq.comp ¡h.cd
  have cw : Ev (ContDiff ℝ (S.route.m+1) (W)) := filter_all _ => S.cdw.comp ¡h.cd
  have cr : Ev (ContDiff ℝ S.route.m r) := filter_all _ =>
    ((¡h.varies).q.sub (S.cd_edge.comp ¡h.cd).deriv').div ((¡cq).of_le le_self_add)
      (fun _ => (S.qpos _).ne')
  have cg : Ev (ContDiff ℝ S.route.m g) := filter_all _ =>
    ((¡cr).sub contDiff_const).add (¡cw).deriv'
  have nr (s : Hy ℝ) : Near (𝓝 1) (r s) := by
    obtain ⟨x,n⟩ := h.slow.near s
    have nd : Near (𝓝 (S.q x)) (D s) := by
      rw [← sub_zero (S.q x)]
      exact (h.follows n).q.sub (h.slow.deriv_comp S.route.m_ne S.cd_edge one s)
    rw [← div_self (S.qpos x).ne']
    exact nd.div (n.map_nhds S.cdq.continuous.continuousAt) (S.qpos x).ne'
  have ng (s : Hy ℝ) : Near (𝓝 0) (g s) := by
    simpa only [zero_add] using! ((nr s).sub0R (.const _)).add
      (h.slow.deriv_comp S.route.m_ne S.cdw one s)
  have lr : Ev (∀ᶠ s in atTop, r s = 1) := by
    filter_upwards [h.late, h.slow.stop] with _ l st
    filter_upwards [l, st, late_deriv (S.edge ∘ p) _ (st.mono fun _ => congrArg S.edge)]
      with s ha hp hd
    dsimp only [r,gap]
    rw [ha, hd, sub_zero, Function.comp_apply, hp]
    exact div_self (S.qpos 1).ne'
  have lg : Ev (∀ᶠ s in atTop, g s = 0) := by
    filter_upwards [lr, h.slow.stop] with _ l st
    filter_upwards [l, late_deriv (W) _ (st.mono fun _ => congrArg S.w)] with s hr hd
    dsimp only [g]
    rw [hr,hd]; rarith
  obtain ⟨E,hE⟩ := ev_exists.mp (filter_all _ => filter_ode ¡cr ¡cg ¡lg)
  have nE (s : Hy ℝ) : Near (𝓝 0) (E s) := by
    refine Metric.tendsto_nhds.mpr fun δ hp => ?_
    have pn := half_pos hp
    have b : Ev (∀ t, |g t| ≤ δ/2 * r t) :=
      ev_forall.mpr fun t => filter_all _ =>
        (¡((ng t).absR.ev_lt ((Near.const _).mul (nr t)) (by simpa))).le
    exact filter_all _ => by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt ((¡hE).2.2.2 _ pn ¡b s) (half_lt_self hp)
  have n1 (s : Hy ℝ) : Near (𝓝 1) (1+E s) := by simpa using (Near.const 1).add (nE s)
  have pos : Ev (∀ s, 0 < 1+E s) := ev_forall.mpr fun s => (n1 s).ev_pos zero_lt_one
  let f : Hy (ℝ → ℝ) := fun s => s - (W) s + E s
  let B : Hy (ℝ → ℝ) := fun s => (Q) s / (1+E s)
  have cf : Ev (ContDiff ℝ (S.route.m+1) f) := filter_all _ =>
    (contDiff_id.sub ¡cw).add (¡hE).1
  have df : Ev (∀ s, deriv f s = r s * (1+E s)) := by
    filter_upwards [cw,hE] with _ cw e s
    have de := e.2.1 s
    exact ((((hasDerivAt_id' s).sub ((cw.differentiable nz s).hasDerivAt)).add de).congr_deriv
      (by dsimp only [g]; rarith)).deriv
  have nd (s : Hy ℝ) : Near (𝓝 1) (deriv f s) := by
    rw [← one_mul (1:ℝ)]
    exact ((nr s).mul (n1 s)).congr (filter_all _ => ((¡df) s).symm)
  have sp : Ev (∀ s, deriv f s ∈ Ioo (1/2) 2) :=
    ev_forall.mpr fun s => (nd s).open isOpen_Ioo (by constructor <;> norm_num)
  obtain ⟨T,hT⟩ := ev_exists.mp (filter_all _ =>
    iso ((¡cf).differentiable nz) (fun s => ((¡sp) s).1))
  let c : Hy Clock := ⟨T,B⟩
  have ev : Ev (c.v = deriv f) := filter_all _ => congrArg deriv ¡hT
  have et : Ev (∀ s, c.τ s = E s - (W) s) := by
    filter_upwards [hT] with _ ht s
    change T s - s = _
    rw [ht]; dsimp only [f]; rarith
  refine ⟨c, ?_, ?_, fun s => (nd s).congr (filter_all _ => by rw [¡ev]), ?_⟩
  · filter_upwards [cf,hT,cq,hE,pos,ev,df,sp] with _ cf ht cq e pos ev df sp
    refine ⟨S.route.m_ne, ht.symm ▸ cf,
      cq.div (contDiff_const.add e.1) (fun s => (pos s).ne'),
      by rwa [ev], fun s => div_pos (S.qpos _) (pos s), fun s => ?_⟩
    rw [ev,df]
    change D s / S.q (p s) * (1+E s) * (S.q (p s)/(1+E s)) = _
    have := S.qpos (p s); have := pos s
    field_simp
  · filter_upwards [ev,et,df,lr,h.slow.stop,hE] with _ ev et df lr st e
    filter_upwards [lr,st,e.2.2.1] with s hr hp he
    rw [ev, df, et]
    simp [c,B, hr, hp, he]
  · intro s x n
    have nq := n.map_nhds S.cdq.continuous.continuousAt
    have dq := h.slow.deriv_comp S.route.m_ne S.cdq one s
    refine ⟨by simpa only [div_one] using! nq.div (n1 s) one_ne_zero, ?_, ?_⟩
    · have nt := ((dq.mul (n1 s)).sub (nq.mul (((nr s).mul (nE s)).add (ng s)))).div
        ((n1 s).pow 2) (by norm_num)
      rw [mul_zero, zero_add, mul_zero, zero_mul, sub_zero, zero_div] at nt
      exact nt.congr (filter_all _ => ((((¡cq).differentiable nz s).hasDerivAt).div
        (((¡hE).2.1 s).const_add 1) ((¡pos) s).ne').deriv.symm)
    · rw [← zero_sub]
      exact ((nE s).sub (n.map_nhds S.cdw.continuous.continuousAt)).congr
        (filter_all _ => ((¡et) s).symm)

variable {c : Hy Clock} (hc : Timed S p a c)
include hc

private lemma slow' : Slow S.route.m (p ∘ c.T.symm) where
  cd := filter_all _ => (¡h.slow.cd).comp (¡hc.good).inv
  range := filter_all _ => fun _ => (¡h.slow.range) _
  start := filter_all _ => c.T.symm.tendsto_atBot.eventually ¡h.slow.start
  stop := filter_all _ => c.T.symm.tendsto_atTop.eventually ¡h.slow.stop
  deriv_near t := by
    let s : Hy ℝ := c.T.symm t
    have n := (h.slow.deriv_near s).mul ((hc.speed s).inv one_ne_zero)
    rw [zero_mul] at n
    exact n.congr (filter_all _ => ((((¡h.slow.cd).differentiable S.route.m_ne _).hasDerivAt).comp t
      ((¡hc.good).dinv t)).deriv.symm)

omit h hc in
private lemma comp {m : ℕ} {A : ℝ → Sample} {t : ℝ → ℝ}
    (v : Varies m A) (ct : ContDiff ℝ m t) : Varies m (A ∘ t) :=
  ⟨v.q.comp (f := t) ct, v.k.comp (f := t) ct, v.R.comp (f := t) ct, v.l.comp (f := t) ct,
    v.P.comp (f := t) ct, v.gas.comp ((ct.comp contDiff_fst).prodMk contDiff_snd)⟩

private lemma entry : (S.patch (.strip .E)).Entry (p ∘ c.T.symm) (c.reverse a ∘ c.T.symm) where
  slow := h.slow' hc
  varies := by
    have supp : Ev (∀ s u, (a s).gas u ≠ 0 → u ∈ Ioo 0 (10000^2)) := by
      refine ev_forall.mpr fun s => ?_
      obtain ⟨x,n⟩ := h.slow.near s
      exact (h.follows n).tracks.support (S.zone x).q_le
    exact filter_all _ => comp ((¡hc.good).varies ¡h.varies ¡supp) (¡hc.good).inv
  follows {t x} n := by
    let s : Hy ℝ := c.T.symm t
    change Near _ (p s) at n
    obtain ⟨b,d,w⟩ := hc.near n
    exact (h.follows n).flip (S.qpos _) (S.id_flip x) (hc.speed s) b d w
  constrained := filter_all _ => (¡hc.good).constrained ¡h.constrained S.b
  core := by intro e; cases e
  start := by
    filter_upwards [h.start] with _ st
    filter_upwards [c.T.symm.tendsto_atBot.eventually st] with t n u
    exact mul_eq_zero_of_right _ (n _)
  late := by
    filter_upwards [hc.late,h.late] with _ l eq
    suffices r : ∀ᶠ s in atTop, c.reverse a s = frozen (S.route.profile .E 1) S.b from
      c.T.symm.tendsto_atTop.eventually r
    filter_upwards [l,eq,late_deriv c.B (S.q 1) (l.mono fun _ t => t.2.1)] with s e eq d
    rw [Clock.reverse, eq, d, e.1, e.2.1, e.2.2]
    exact S.id_flip _
  limited := by intro e; cases e

omit h in
private lemma matching : Ev (S.Matches p a (c.reverse a ∘ c.T.symm) c.T) := by
  filter_upwards [hc.good,hc.late] with _ g l
  refine ⟨g.cd, g.speed, c.T.surjective, ?_, ?_⟩
  · filter_upwards [l] with s hs
    rw [← S.route.path_one, ← S.edge_eq]
    have e := hs.2.2
    unfold Clock.τ Schedule.w at e
    rarith [e]
  · intro i e eq
    exact Clock.Good.seam (by rw [eq]; exact g)

end Outgoing

public theorem reverse {S} {p : Hy (ℝ → ℝ)} {a : Hy (ℝ → Sample)}
    (h : Outgoing S p a) :
    ∃ (p' : Hy (ℝ → ℝ)) (a' : Hy (ℝ → Sample)) (T : Hy (ℝ → ℝ)),
      (S.patch (.strip .E)).Entry p' a' ∧ Ev (S.Matches p a a' T) := by
  obtain ⟨_,c⟩ := h.timed
  exact ⟨_, _, _, h.entry c, Outgoing.matching c⟩

end Schedule

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia
