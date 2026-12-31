module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusRestoration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.CornerPinion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

/-!
# Physical column bounds and diagonal

[V] K3. Conic/far-zone estimates for physical columns and the
compactification of the Helmholtz correction.
We use conormal
estimates on the rim R≥1; rapid decrease absorbs exponential
oscillations of moderately growing phases.

Outline:
* Point, At, Flat, Kind, Fresh: conormal bounds on the rim,
  plus Core bounds and internal smoothness.
* Origin for zeroth-order phase, fixed profile at large radius.
  `cancel`: phase cancellation on the caps.
* Terminal: properties of the correction read from its phase
  and compactification as provided by `Quartic.Correction`.
* Setup (ordinary): remodulation is valid; at any nonzero harmonic,
  physical metric = 1/R times turn times signal.
* View (ordinary, includes caps through all terms and Origin):
  signal of polynomial growth, rapid off-caps; demodulate on
  either full hemisphere with conormal rapid errors in signal.
  Conic estimates for use with optical correction.
* Desk (nonstandard): rapid errors of the physical equation (`fault`)
  and conic control. Here input is `Draft` for a new column.
* Sweep: closure through the physical equation of tone-by-tone
  properties (including vanishing requirements).
* Physical diagonal: source at nonzero tick on removing metric
  coefficient. It is this source that will have the necessary
  band limitation.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys

noncomputable section
open scoped Price

set_option autoImplicit false
open scoped Accelerate
set_option synthInstance.maxSize 512

section

open ER Veil Focus Focus.Rows Filter Topology Quartic

/-! ## Conormal rates -/

abbrev rim (h : Hub) := Face.inner.rim h

structure Point (G : Gauge) (h : Hub) where
  x : ℋ Pt
  mem : Ev (x ∈ rim h)

variable {G : Gauge} {h : Hub} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : Point G h} {d e : ℝ}

namespace Point
variable (p : Point G h)

theorem unit : Ev (1 ≤ rad p.x) := p.mem.mono fun h => h.2
theorem pos : Ev (0 < rad p.x) := p.unit.mono fun h => zero_lt_one.trans_le h

/-- Conormal order d at a sequence of rim points. -/
def At (d : ℝ) (u : ℋ (Pt → F)) : Prop :=
  G.Sym ⊤ u p.x (cost p.x) (rad p.x ^ d)

/-- Conormal rapid decrease. -/
def Flat (u : ℋ (Pt → F)) : Prop := ∀ d, p.At d u

end Point

open Gauge

namespace Point.At
variable {u v : ℋ (Pt → F)}

theorem mono (hu : p.At d u) (he : d ≤ e) : p.At e u := by
  apply Sym.mono hu
  apply Dom.of_le
  evt [p.unit]; price +logs

theorem congr (hu : p.At d u) (hv : Ev (v =ᶠ[𝓝 p.x] u)) : p.At d v :=
  Sym.congr hu hv

theorem zero : p.At d (0 : ℋ (Pt → F)) := Sym.const Dom.zero

theorem const (a : F) : p.At 0 (fun _ => a) := by
  unfold At; simp only [Real.rpow_zero]
  exact Sym.const (Dom.const _)

theorem add (hu : p.At d u) (hv : p.At d v) : p.At d (u + v) :=
  Sym.add hu hv

theorem sub (hu : p.At d u) (hv : p.At d v) : p.At d (u - v) :=
  Sym.sub hu hv

theorem clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : p.At d u) (L : F →L[ℝ] E) : p.At d (fun x => L (u x)) :=
  Sym.clm hu L

theorem mul {u v : ℋ W} (hu : p.At d u) (hv : p.At e v) :
    p.At (d+e) (u * v) := by
  apply (Sym.mul hu hv).mono
  apply Dom.of_le
  evt [p.pos]; price +logs

theorem mul0 {u v : ℋ W} (hu : p.At 0 u) (hv : p.At d v) :
    p.At d (u * v) := by simpa using hu.mul hv

theorem cb (hu : p.At d u) : G.Sym ⊤ u p.x (fun _ => 1) (rad p.x ^ d) :=
  Sym.cost hu fun i => Dom.of_le (by evt [p.unit]; unfold cost; split <;> price)

end Point.At

namespace Point.Flat

variable {u v : ℋ (Pt → F)}

theorem zero : p.Flat (0 : ℋ (Pt → F)) := fun _ => .zero

theorem add (hu : p.Flat u) (hv : p.Flat v) : p.Flat (u + v) :=
  fun d => (hu d).add (hv d)

theorem sub (hu : p.Flat u) (hv : p.Flat v) : p.Flat (u - v) :=
  fun d => (hu d).sub (hv d)

theorem congr (hu : p.Flat u) (hv : Ev (v =ᶠ[𝓝 p.x] u)) : p.Flat v :=
  fun d => (hu d).congr hv

theorem vanishes (hu : Ev (u =ᶠ[𝓝 p.x] 0)) : p.Flat u := zero.congr hu

theorem times {u v : ℋ W} (hu : p.Flat v) (h : p.At d u) : p.Flat (u * v) :=
  fun e => by simpa using h.mul (hu (e-d))

theorem sum {ι : Type} {s : Finset ι} {u : ℋ (ι → Pt → F)}
    (hu : ∀ i ∈ s, p.Flat (u i)) : p.Flat (∑ i ∈ s, u i) := by
  simp_rw [Finset.sum_fn]
  exact fun d => Sym.sum _ fun i hi => hu i hi d

-- Temporarily enlarge the cost by a power. This pushes the drift
-- bound on the phase down to order zero, and Flat doesn't change.

private def fat (p : Point G h) (d : ℝ) : ℋ (Fin 4 → ℝ) :=
  fun i => rad p.x ^ d * cost p.x i

private theorem fatter (p : Point G h) (hd : 0 ≤ d) (i : Fin 4) :
    G.Dom (cost p.x i) (fat p d i) := by
  apply Dom.of_le
  evt [p.unit]; unfold fat; price +logs

private theorem shrink (hs : ∀ d : ℝ, G.Sym ⊤ u p.x (fat p e) (rad p.x ^ d)) :
    p.Flat u := by
  intro d
  refine ⟨(hs 0).uc, fun w hw _ => ?_⟩
  apply ((hs (d-e*w.length)).bound w hw).congr_right
  evt [p.pos] with hp
  unfold fat
  rw [List.prod_map_mul, List.map_const', List.prod_replicate, ← mul_assoc,
    ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, sub_add_cancel]

private theorem drift (hu : p.At d u) (hd : 0 ≤ d) :
    G.Drift ⊤ u p.x (fat p d) 1 := by
  refine ⟨(Sym.drift hu).uc, fun w hw h _ => ?_⟩
  apply (Sym.bound hu w h).trans
  cases w with
  | nil => exact (hw rfl).elim
  | cons i w =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, one_mul]
    exact Dom.refl.mul (Dom.list_prod _ fun j _ => fatter p hd j)

theorem timesExp {u v : ℋ W} (hv : p.Flat v) (hu : p.At d u)
    (him : Ev ((u p.x).re = 0)) :
    p.Flat (fun x => Complex.exp (u x) * v x) := by
  have h := (drift (hu.mono (le_max_left d 0)) (le_max_right _ _)).cexp
    (s := 1) (Dom.of_le (by evt [him] with h; simp [Complex.norm_exp, h]))
  apply shrink (e := max d 0)
  intro e
  simpa only [one_mul] using h.mul (Sym.cost (hv e) (fatter _ (le_max_right d 0)))

end Point.Flat

/-- Conormal bounds allowing some polynomial growth, on the inner rim. -/
def Kind (G : Gauge) (h : Hub) (u : ℋ W) : Prop :=
  ∃ d : ℝ, ∀ p : Point G h, p.At d u

namespace Kind
variable {u v : ℋ W}

theorem add (hu : Kind G h u) (hv : Kind G h v) : Kind G h (u+v) :=
  let ⟨d, hu⟩ := hu; let ⟨e, hv⟩ := hv
  ⟨max d e, fun p => ((hu p).mono (le_max_left _ _)).add ((hv p).mono (le_max_right _ _))⟩

theorem mul (hu : Kind G h u) (hv : Kind G h v) : Kind G h (u*v) :=
  let ⟨d, hu⟩ := hu; let ⟨e, hv⟩ := hv
  ⟨d+e, fun p => (hu p).mul (hv p)⟩

theorem const (a : ℂ) : Kind G h (fun _ => a) := ⟨0, fun _ => .const _⟩

theorem zero : Kind G h (0 : ℋ W) := const 0

theorem sum {ι : Type*} {s : Finset ι} {u : ℋ (ι → W)}
    (hu : ∀ i ∈ s, Kind G h (u i)) : Kind G h (∑ i ∈ s, u i) :=
  seq_sum_induction (Kind G h) add zero hu

end Kind

theorem Point.Flat.byKind {u v : ℋ W} (hv : p.Flat v) (hu : Kind G h u) : p.Flat (u*v) :=
  let ⟨_, h⟩ := hu
  hv.times (h p)

variable {u v : ℋ W} {n : ℕ}

theorem Point.At.rim_eq (hu : p.At d u) (hv : Ev (COn ⊤ v (rim h)))
    (e : Ev (Set.EqOn u v (rim h))) : p.At d v :=
  rim_sym_congr hu p.mem e hv

theorem Point.Flat.rim_eq (hu : p.Flat u) (hv : Ev (COn ⊤ v (rim h)))
    (e : Ev (Set.EqOn u v (rim h))) : p.Flat v :=
  fun _ => (hu _).rim_eq hv e

theorem Point.of_rate (p : Point G h) (hu : Rate G h .inner (-4*d) u) :
    p.At d u := by
  have := hu p.x p.mem
  rw [show d = Face.inner.slope * (-4*d) by unfold Face.slope; ring]
  simpa only [Face.w_pow] using! this

theorem kind (hh : h.Good) (hu : PH G h .inner n u) :
    Kind G h u :=
  ⟨n+1, fun p => p.of_rate (hu.expansion.rate hh (by price))⟩

theorem Point.of_rapid (p : Point G h) (hh : h.Good) (hu : Rapid G h .inner u) :
    p.Flat u := fun _ => p.of_rate (hu.rate hh _)

theorem Point.off (p : Point G h) (hh : h.Good) (hu : PH G h .inner n u)
    (off : Ev (∀ j, term h .inner n u j =ᶠ[𝓝 p.x] 0)) : p.Flat u := by
  intro d
  obtain ⟨j, hj⟩ := exists_nat_gt ((n : ℝ) - 4*d)
  apply (p.of_rate (hu.expansion.tail hh j (by price))).congr
  evt [off]
  have e : below j (term h .inner n u) =ᶠ[𝓝 p.x] 0 := by
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [below_succ]; simpa using ih.add (off j)
  filter_upwards [e] with x ex
  simp [ex]

/-! ## From the rim to the whole cylinder -/

abbrev core (h : Hub) := {x ∈ h.cyl | rad x ≤ 1}

structure Fresh (G : Gauge) (h : Hub) (u : ℋ W) : Prop where
  smooth : Ev (COn ⊤ u h.cyl)
  core : Regular G (core h) u

theorem freshPH (hu : PH G h .inner n u) : Fresh G h u :=
  ⟨hu.expansion.smooth, hu.expansion.core rfl, hu.full.mono fun a => Expansion.core a rfl⟩

theorem freshReg (hu : Regular G h.cyl u) : Fresh G h u :=
  ⟨hu.cOn, hu.restrict fun _ h => h.1⟩

theorem freshSmooth {u : W} (hu : ∀ x, CAt ⊤ u x) : Fresh G h u :=
  ⟨Ev.all fun x _ => hu x, .inside (fun _ a => h.barrel_mem a.1 a.2)
    (h.compact_barrel 1) (fun x _ => hu x)⟩

namespace Fresh

theorem std (hu : Fresh G h u) : Ev ((fun v : W => Fresh ordinary h v) u) := by
  evt [hu.smooth, hu.core.smooth] with a b
  exact ⟨Ev.all a, b.regular⟩

theorem rim (hu : Fresh G h u) : Ev (COn ⊤ u (rim h)) :=
  hu.smooth.mono fun a x b => a x b.1

theorem mul (hu : Fresh G h u) (hv : Fresh G h v) : Fresh G h (u*v) :=
  ⟨by evt [hu.smooth, hv.smooth] with a b; exact fun x h => (a x h).mul (b x h),
   hu.core.mul hv.core⟩

theorem sub (hu : Fresh G h u) (hv : Fresh G h v) : Fresh G h (u-v) :=
  ⟨by evt [hu.smooth, hv.smooth] with a b; exact fun x h => (a x h).sub (b x h),
   hu.core.sub hv.core⟩

private theorem evenly_exp (hu : Evenly G (Phys.core h) u)
    (hi : Ev (∀ x ∈ h.cyl, (u x).re = 0)) :
    Evenly G (Phys.core h) (fun x => Complex.exp (u x)) :=
  fun x hx => (hu x hx).drift.cexp (Dom.of_le (by
    evt [hi, hx]; simp [Complex.norm_exp, hi _ hx.1]))

theorem exp (hu : Fresh G h u) (hi : Ev (∀ x ∈ h.cyl, (u x).re = 0)) :
    Fresh G h (fun x => Complex.exp (u x)) := by
  refine ⟨hu.smooth.mono fun a x h => (a x h).cexp, evenly_exp hu.core.estimates hi, ?_⟩
  evt [hu.core.smooth, hi] with a hi
  exact evenly_exp a (.all hi)

theorem expansion (hu : Fresh G h u) (weak : ∀ p : Point G h, p.Flat u) :
    Expansion G h .inner 0 u 0 := by
  refine ⟨hu.smooth, fun _ => hu.core.estimates, fun _ => .zero, ?_⟩
  intro j x hx
  simp only [approx, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
  exact weak ⟨x, hx⟩ _

theorem isRapid (hu : Fresh G h u) (weak : ∀ p : Point G h, p.Flat u) :
    IsRapid G h.times u := by
  intro n x hx
  have ne : Ev ((1 + rad x)^n ≠ 0) :=
    .all (pow_ne_zero _ (by price [rad_nonneg x]))
  rcases Ev.or_iff.mp (.all (le_total 1 (rad x))) with e | e
  · apply (weak ⟨x, hx.and e⟩ (-(n : ℝ))).cb.mono
    have g : G.Dom (1 + rad x) (rad x) :=
      (Dom.of_le (by evt [e]; price)).add .refl
    simpa only [Real.rpow_neg (rad_nonneg _), Real.rpow_natCast] using! (g.pow n).inv_real ne
  · apply (hu.core.estimates x (hx.and e)).mono
    have g : G.Dom (1 + rad x) 1 :=
      Dom.refl.add (Dom.of_le (by evt [e]; price [rad_nonneg x]))
    simpa only [one_pow, inv_one] using! (g.pow n).inv_real ne

end Fresh

/-! ## Far phase -/

/-- Multiplication by the inner zeroth-order phase exponential. -/
def turn (k : ℝ) (ψ : W) : W :=
  fun x => Complex.exp (Complex.I * k * ψ x)

@[simp] theorem turn_ne (k : ℝ) (ψ : W) (x : Pt) : turn k ψ x ≠ 0 :=
  Complex.exp_ne_zero _

@[simp] theorem turn_neg (k : ℝ) (ψ : W) (x : Pt) : turn (-k) ψ x = (turn k ψ x)⁻¹ := by
  simp [turn, Complex.exp_neg]

def angle (h : Hub) : W :=
  fun x => rad x * ((selector h x : ℂ) + selector h x - 1)

/-- Conditions on the inner zeroth-order phase. -/
structure Origin (G : Gauge) (h : Hub) (ψ : ℋ W) : Prop extends Fresh G h ψ where
  reality : Ev (∀ x ∈ h.cyl, (ψ x).im = 0)
  angle_eq : Ev (Set.EqOn (angle h) ψ (rim h))

def R : W := fun x => rho x
def ri : W := fun x => (rho x : ℂ)⁻¹
theorem R_ne (x : Pt) : R x ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos x).ne'
@[simp] theorem R_ri (x : Pt) : R x * ri x = 1 := mul_inv_cancel₀ (R_ne x)

theorem smooth_R (x : Pt) : CAt ⊤ R x :=
  CAt.chain (f := rho) (g := Complex.ofReal) Complex.ofRealCLM.contDiff.contDiffAt cat_rho
theorem freshR : Fresh G h R := freshSmooth smooth_R
theorem freshRi : Fresh G h ri := freshSmooth (fun x => (smooth_R x).inv (R_ne x))

namespace Point

variable (p : Point G h)
theorem radial : p.At 1 (fun x => (rad x : ℂ)) := by
  refine At.clm ?_ Complex.ofRealCLM
  unfold At; simpa only [Real.rpow_one] using! sym_rad p.pos

theorem radius : p.At 1 R := p.radial.congr (p.unit.mono fun a =>
  (rho_germ a).mono fun _ eq => congrArg Complex.ofReal eq)

theorem inverse : p.At (-1) ri := by
  have q : p.At (-1) (fun x => rad x ^ (-1 : ℝ)) := sym_rad_pow p.pos _
  apply (q.clm Complex.ofRealCLM).congr
  evt [p.unit] with a
  filter_upwards [rho_germ a] with x e
  simp [ri, e, Real.rpow_neg_one]

theorem angular : p.At 1 (angle h) := by
  have q : p.At 0 (selector h) := by
    unfold At; simp only [Real.rpow_zero]
    exact sym_selector p.pos
  have v := q.clm Complex.ofRealCLM
  simpa only [add_zero] using! p.radial.mul ((v.add v).sub (.const 1))

variable {p}

theorem Flat.turn (hu : p.Flat u) (k : ℝ) (hv : p.At d v) (him : Ev ((v p.x).im = 0)) :
    p.Flat (turn k v * u) :=
  hu.timesExp (At.mul0 (.const (Complex.I*k)) hv) (by evt [him]; simp [him])

end Point

theorem Fresh.turn (hu : Fresh G h u) (k : ℝ) (hi : Ev (∀ x ∈ h.cyl, (u x).im = 0)) :
    Fresh G h (turn k u) :=
  ((freshReg (.fixed (Complex.I*k))).mul hu).exp (by
    evt [hi]; intro x hx; simp [hi _ hx])

namespace Origin
variable {ψ : ℋ W}

theorem std (o : Origin G h ψ) : Ev ((fun v : W => Origin ordinary h v) ψ) := by
  evt [o.toFresh.std, o.reality, o.angle_eq] with a b c
  exact ⟨a, .all b, .all (fun h => c h)⟩

theorem turning (o : Origin G h ψ) (k : ℝ) : Fresh G h (turn k ψ) :=
  o.toFresh.turn k o.reality

theorem order (o : Origin G h ψ) (p : Point G h) : p.At 1 ψ :=
  p.angular.rim_eq o.toFresh.rim o.angle_eq

theorem spinning (o : Origin G h ψ) (k : ℝ) (hu : p.Flat u) :
    p.Flat (turn k ψ * u) :=
  hu.turn k (o.order p) (by evt [o.reality, p.mem] with a b; exact a _ b.1)

end Origin

/-- Absorption of a net phase: it cancels near the cap; off the cap
it only costs powers. -/
theorem cancel (hh : h.Good) (p : Point G h) (k : ℝ) (B : Branch)
    (eq : Ev (Set.EqOn (turn k (angle h) * (turn (k*B.sgn) R * u)) v (rim h)))
    (sm : Ev (COn ⊤ (v-u) (rim h)))
    (off : Ev (1/4 < h.aperture B p.x) → p.Flat u) :
    p.Flat (v-u) := by
  suffices p.Flat (turn k (angle h) * (turn (k*B.sgn) R * u) - u) from
    this.rim_eq sm (eq.mono fun e _ hx => congrArg (· - _) (e hx))
  rcases Ev.or_iff.mp (.all (lt_or_ge (1/4) (h.aperture B p.x))) with e | e
  · exact (((off e).turn _ p.radius (by simp [R])).turn _ p.angular (by simp [angle])).sub (off e)
  apply Point.Flat.vanishes
  evt [p.pos, p.unit, e] with a b e
  filter_upwards [hh.selector_germ B a (by price), rho_germ b] with x sel r
  have z : Complex.I * k * angle h x + Complex.I * (k * B.sgn) * R x = 0 := by
    cases B <;> simp [angle, sel, R, r, Branch.sgn]
  simp only [Pi.sub_apply, Pi.mul_apply, turn, Complex.ofReal_mul]
  rw [← mul_assoc, ← Complex.exp_add, z]
  simp

/-! ## The compactification of the outgoing correction

In [V] K3, a rapid inner residual is corrected by Helmholtz
convolution. `Quartic.Correction` provides estimates and
a far compactification of the outgoing radiation amplitude.
Here we use these to prove that the correction, after
demodulation, has the polyhomogeneity and caps needed to
return to `Coil` good form.
-/

/-- Division in the sky coordinate preserves a zero jet. -/
private theorem diff_flat {a : Sky → ℂ} {x : Pt} (ha : JEq (0, x) ⊤ a (fun _ => 0)) :
    JEq (0, x) ⊤ (Sky.diff a) (fun _ => 0) := by
  let f p t := pd Sky.first a (Sky.shrink p t)
  have hp := ha.pd Sky.first (m := ⊤) le_top
  rw [show pd Sky.first (fun _ : Sky => (0 : ℂ)) = fun _ => 0 from
    funext fun _ => pd_const ..] at hp
  have h (t : ℝ) : JEq ((0, x), t) ⊤ (Function.uncurry f) (fun _ => 0) := by
    refine JEq.pre (f := pd Sky.first a) (g := fun _ => 0)
      (p := Function.uncurry Sky.shrink) ?_ ?_
    · simpa [Sky.shrink] using hp
    · unfold CAt Sky.shrink Function.uncurry
      fun_prop
  refine ⟨cAt_intervalIntegral (f := f) (fun t _ => (h t).left), .const _, fun w hw => ?_⟩
  have q (t : ℝ) : pds w (fun p => f p t) (0, x) = 0 :=
    (((h t).pre (p := fun p => (p, t)) (by unfold CAt; fun_prop)).jets w hw).trans (pds_zero w)
  exact (pds_intervalIntegral (f := f) (fun t _ => (h t).left) w hw).trans (by simp [q, pds_zero])

private theorem diff_zero {a : Sky → ℂ} {x : Pt} (ha : CAt ⊤ a (0, x))
    (hz : ∀ w, pds w a (0, x) = 0) (n : ℕ) :
    Sky.diff^[n] a (0, x) = 0 := by
  suffices JEq (0, x) ⊤ (Sky.diff^[n] a) (fun _ => 0) from this.value
  induction n with
  | zero => exact ⟨ha, .const _, fun w _ => (hz _).trans (pds_zero w).symm⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact diff_flat ih

/-- Properties of a demodulated outgoing correction field. -/
structure Terminal (G : Gauge) (h : Hub) (k : ℝ) (u : ℋ W) : Prop where
  ph : PH G h .inner 0 u
  lead : Ev (∀ x ∈ h.cone, term h .inner 0 u 0 x = term h .inner 0 u 0 (hat x))
  mean : k = 0 → Ev (∀ x ∈ h.cone, term h .inner 0 u 0 x = 0)
  caps : k ≠ 0 → ∀ e : ℝ, h.b < e →
    Ev (∀ x ∈ h.cone, e < h.aperture .outgoing x → ∀ j, term h .inner 0 u j x = 0)

/-- Passing the outgoing correction from physical to corner representation. -/
def lower (k : ℝ) (ψ w : W) : W :=
  if k = 0 then w else turn (-k) ψ * (R * w)

variable {k : ℝ} {ψ : ℋ W}

/-- If v matches signal u on-cap after changing phase, with u outgoing-supported
throughout its series, v-u is rapid. -/
private theorem lowered (hh : h.Good) (o : Origin G h ψ)
    (hu : PH G h .inner 0 u) (hv : Fresh G h v)
    (caps : Ev (∀ x ∈ h.cone, 1/4 < h.aperture .outgoing x →
      ∀ j, term h .inner 0 u j x = 0))
    (eq : Ev (Set.EqOn (turn k ψ * (turn k R * u)) v (rim h))) :
    Expansion G h .inner 0 (v-u) 0 := by
  have fr := hv.sub (freshPH hu)
  apply fr.expansion
  intro p
  apply cancel hh p k .outgoing _ fr.rim
  · intro e
    apply p.off hh hu
    evt [caps, p.mem, e] with caps a e
    intro j
    have c := Face.cone a
    filter_upwards [h.open_cone.mem_nhds c, (Hub.ap_cont _ c.2).eventually
      (lt_mem_nhds e)] with y hy he
    exact caps y hy he j
  · evt [o.angle_eq, eq] with t e
    intro x hx
    rw [← e hx]
    simp [Branch.sgn, turn, t hx]

private theorem Terminal.change (termU : Terminal G h k u)
    (hh : h.Good) (hk : k ≠ 0) (o : Origin G h ψ) (hv : Fresh G h v)
    (eq : Ev (Set.EqOn (turn (-k) ψ * (turn (-k) R * u)) v (rim h))) :
    Terminal G h k v := by
  have hc := termU.caps hk (1/4) (by price only [hh.b_small, hh.small])
  have rapid : Series G h .inner 0 (v-u) 0 := by
    refine ⟨lowered hh o termU.ph hv hc eq, ?_⟩
    evt [o.std, termU.ph.plain, hv.std, hc, eq] with b p v s e
    exact lowered hh b p.series.ph v (.all s) (.all (fun h => e h))
  have w : Series G h .inner 0 v (term h .inner 0 u) := by
    simpa using rapid.add termU.ph.series
  refine ⟨w.ph, ?_, fun hk' => (hk hk').elim, ?_⟩
  · evt [termU.lead, w.terms] with a b; rwa [b]
  · intro _ e he
    evt [termU.caps hk e he, w.terms] with a b; rwa [b]

private theorem Terminal.of_sky (hh : h.Good) (hu : Fresh G h u)
    {a : ℋ (Sky → ℂ)} (ha : Regular G (Face.inner.sky h) a)
    (eq : Ev (∀ x ∈ rim h, u x = a (Face.inner.view x)))
    (mean : k = 0 → Ev (∀ x ∈ h.unit, a (0, x) = 0))
    (caps : k ≠ 0 → ∀ e : ℝ, h.b < e → Ev (∀ x ∈ h.unit,
      e ≤ h.aperture .outgoing x → ∀ w, pds w a (0, x) = 0)) :
    Terminal G h k u := by
  have s := Sky.inner ha hh hu.smooth hu.core eq
  refine ⟨s.ph, ?_, ?_, ?_⟩
  · evt [s.terms] with t
    intro x hx
    have y := Hub.hat_unit hx
    rw [t, Sky.at_zero, chop_mem hx, chop_mem ⟨y.1, by rw [y.2]; norm_num⟩]
    exact congrArg (fun y => a (0, y)) (hat_of_unit y.2).symm
  · intro hk
    evt [mean hk, s.terms] with m t
    intro x hx
    rw [t, Sky.at_zero, chop_mem hx]
    exact m _ (Hub.hat_unit hx)
  intro hk e he
  evt [caps hk e he, s.terms, ha.cOn] with c t sa
  intro x hx p j
  have y := Hub.hat_unit hx
  have q : e ≤ h.aperture .outgoing (hat x) := by
    rw [← Hub.ap_dilate _ hx.2, dilate_hat]
    exact p.le
  rw [t, thin]
  split
  · rw [Sky.block, chop_mem hx]
    simp [diff_zero (sa _ (Face.skyZero y)) (c _ y q)]
  · exact rfl

theorem terminal (hh : h.Good) (o : Origin G h ψ)
    {f : ℋ W} {a : ℋ (Sky → ℂ)}
    (cor : Correction G h.times h.d h.b k u f a) :
    Terminal G h k (lower k ψ (helm4 k f)) := by
  have hf := freshReg (show Regular G h.cyl (helm4 k f) from ⟨cor.bd, cor.bd_ev⟩)
  have ha : Regular G (Face.inner.sky h) a := ⟨cor.amp, cor.amp_ev⟩
  unfold lower
  by_cases hk : k = 0
  · subst k
    simp only [ite_true]
    have reg : Regular G (Face.inner.sky h) (fun x => x.1) :=
      .inside (Face.skySub hh) (isCompact_Icc.prod h.compact_unitBarrel)
        (fun _ _ => contDiffAt_fst)
    apply Terminal.of_sky hh hf (reg.smul ha)
    · evt [cor.eval] with e
      intro x hx
      simp [e x hx.1 hx.2, cis, Face.view, hat]
    · intro _; evt []; simp
    · exact fun hk => (hk rfl).elim
  simp only [hk, ite_false]
  have mid : Terminal G h k (turn k R * (R * helm4 k f)) := by
    apply Terminal.of_sky hh ((freshR.turn k (by simp [R])).mul (freshR.mul hf)) ha
    · evt [cor.eval] with e
      intro x hx
      have rn : (rad x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Face.pos hx).ne'
      simp [e x hx.1 hx.2, turn, cis, R, rho_germ hx.2 |>.self_of_nhds,
        Face.view, hat, Complex.real_smul, Complex.exp_neg, mul_assoc, rn]
    · exact fun z => (hk z).elim
    intro _ e he
    evt [cor.flat hk e he] with i
    simpa [Hub.unit, Hub.ap_out] using! i
  apply mid.change hh hk o ((o.turning (-k)).mul (freshR.mul hf))
  evt []
  intro x hx
  simp

private theorem logs_even {d : ℝ} (hu : Logs G h d u) : Evenly G h.unit u := by
  intro x hx
  have a : Ev (x ∈ h.cone) := hx.mono fun p => ⟨p.1, by rw [p.2]; norm_num⟩
  have b : Ev (rad x = 1) := hx.mono fun p => p.2
  have s := hu.slack a one_ne_zero (by evt [b]; simp [b])
  refine (s.cost fun i => ?_).mono ?_
  · apply Dom.of_le
    evt [b]; simp [cost, b]
  · apply Dom.of_le
    evt [b]; simp [b]

theorem Terminal.reg (hu : Terminal G h k u) :
    Regular G h.unit (term h .inner 0 u 0) := by
  refine ⟨logs_even (hu.ph.expansion.allowed 0).logs, ?_⟩
  evt [hu.ph.full] with a
  exact logs_even (Expansion.allowed a 0).logs

end

section
open ER Veil Focus Focus.Rows Filter Topology Quartic

/-! ## Physical signal

Ordinary lemmas below: apply to each entry of the sequence.
-/

def base (h : Hub) (c : Coil) : W := coef 0 (c.offset h)
def gleam (h : Hub) (c : Coil) (i : Tone) : Sheet :=
  expCut (c.offset h - C (base h c)) (i.n+1) i.k

/-- Demodulated amplitude in the physical column (remodulation
restores the exponential of the zeroth-order phase). -/
def signal (h : Hub) (c : Coil) (i : Tone) (l : IdS) : W :=
  coef i (gleam h c i * c.amp .inner l)

/-- Basic smoothness and PH setup; no need of the cap conditions yet. -/
structure Setup (h : Hub) (z : Tick) (c : Coil) : Prop extends Sharp h .inner z c where
  good : h.Good

variable {h : Hub} {z : Tick} {c : Coil} {x : Pt} {i : Tone}

namespace Setup
variable (s : Setup h z c)
include s

theorem det (hx : x ∈ h.cyl) : c.slowDet x = h.innerDet x :=
  congrArg Raw.det (funext fun l => s.slow0 l hx)

theorem ph_slow (l : IdS) : Row h .inner z (c.slow .inner l) :=
  (s.read s.good (.bg (.bulk l))).add (s.front (.sing l))

theorem remod (hx : x ∈ h.cyl) : c.RemodOK h z x := by
  have slow {u : Sheet} (hu : Slow h.cyl z u) : SlowTo z x u :=
    fun i hi hk => eq_germ (fun _ => hu i hi hk _) h.open_cyl hx
  have sm {u : Sheet} (hu : Soft h.cyl z u) : SmoothTo z x u :=
    fun i hi => hu i hi x hx
  exact
    { smooth_rho := cat_rho
      time_rho := funext pd_rho_time
      ne_rho := (rho_pos _).ne'
      smooth_mix := sm (s.soft s.good .mix)
      slow_mix := slow (s.mhush s.good)
      smooth_g := fun l => sm (s.ph_slow l).soft
      slow_g := fun l => slow (s.ghush s.good l)
      smooth_amp := fun l => sm (s.front (.amp l)).soft
      slow_port := fun l => slow ((s.bhush (.port l)).lift .inner)
      smooth_B := fun i j => sm (s.soft s.good (.atom (.B i j)))
      slow_B := fun i j => slow ((atom_twin s.good (.B i j)).calm .inner z).slow
      det := by rw [s.det hx]; exact s.good.innerDet_ne hx }

theorem smooth (l : IdS) : Soft h.cyl z (c.physical h l) :=
  fun i hi _ hx => (s.remod hx).smooth_physical l i hi

theorem mean (hi : i.tick ≤ z) (hk : i.k = 0) (l : IdS) :
    Set.EqOn (coef i (c.physical h l)) (coef i (c.slow .inner l)) h.cyl := by
  intro x hx
  rw [Coil.physical, coef_rotate_mean hk, coef_add, Face.p, Face.const, coef_C_mul]
  simp [s.ahush l i hi hk x hx]

theorem constant (l : IdS) :
    Set.EqOn (coef 0 (c.physical h l)) (h.innerMetric l) h.cyl :=
  (s.mean bot_le rfl l).trans (s.slow0 l)

end Setup

-- Signal bounds start by packaging growth for the formal exponential.

structure Spark (h : Hub) (z : Tick) (u : Sheet) : Prop where
  soft : Soft h.cyl z u
  slow : Slow h.cyl z u
  growth (i : Tone) : i.tick ≤ z → Kind ordinary h (coef i u)

theorem slow_mul (hh : h.Good) {u v : Sheet} (hu : Slow h.cyl z u)
    (hv : Slow h.cyl z v) : Slow h.cyl z (u*v) :=
  (mute_pass hh (f := .inner) h.open_cyl Set.Subset.rfl).mul
    (u := fun _ => u) (v := fun _ => v) hu hv

namespace Spark
variable {u v : Sheet}

theorem add (hu : Spark h z u) (hv : Spark h z v) : Spark h z (u+v) where
  soft := hu.soft.add hv.soft
  slow := by
    intro i hi hk x hx
    simp [hu.slow i hi hk _ hx, hv.slow i hi hk _ hx]
  growth i hi := (hu.growth i hi).add (hv.growth i hi)

theorem mul (hu : Spark h z u) (hv : Spark h z v) (hh : h.Good) :
    Spark h z (u*v) where
  soft := hu.soft.mul hv.soft
  slow := slow_mul hh hu.slow hv.slow
  growth i hi := by
    simp only [coef_mul]
    apply Kind.sum
    intro t ht
    have e := Tone.mem_splits.mp ht
    exact (hu.growth _ (e.le_left.trans hi)).mul (hv.growth _ (e.le_right.trans hi))

theorem atom {a : W} (sm : COn ⊤ a h.cyl) (ha : Kind ordinary h a) :
    Spark h z (C a) where
  soft := by
    intro i _; rw [coef_C]; split
    · exact sm
    · exact fun _ _ => contDiffAt_const
  slow := by
    intro i _ hk x _
    rw [coef_C, ite_eq_right (by rintro rfl; exact hk rfl)]; rfl
  growth := by
    intro i _
    simp only [coef_C]
    by_cases hi : i = 0
    · simpa [hi] using ha
    · simp_rw [ite_eq_right hi]; exact .zero

theorem const (a : ℂ) : Spark h z (C (fun _ => a)) :=
  .atom (fun _ _ => contDiffAt_const) (.const _)

theorem remove (hu : Spark h z u) (hh : h.Good) : Spark h z (u-C (coef 0 u)) := by
  have q := atom (z := z) (hu.soft 0 bot_le) (hu.growth 0 bot_le)
  rw [sub_eq_add_neg, ← neg_one_mul]
  exact hu.add (mul (by rw [← map_one C, ← map_neg]; exact const (-1)) q hh)

theorem pow (hu : Spark h z u) (hh : h.Good) (n : ℕ) : Spark h z (u^n) := by
  induction n with
  | zero => rw [pow_zero, ← map_one C]; exact const 1
  | succ _ ih => rw [pow_succ]; exact ih.mul hu hh

theorem expCut (hu : Spark h z u) (hh : h.Good) (n : ℕ) (k : ℤ) :
    Spark h z (expCut u n k) := by
  unfold Rows.expCut
  generalize n+1 = j
  induction j with
  | zero => rw [Finset.sum_range_zero, ← map_zero C]; exact const 0
  | succ j ih =>
    rw [Finset.sum_range_succ, Algebra.smul_def]
    exact ih.add ((const _).mul (hu.pow hh j) hh)

end Spark

theorem coef_gleam (h : Hub) (c : Coil) (i : Tone) :
    coef 0 (gleam h c i) = 1 :=
  base_expCut (c.offset h) ..

theorem p_eq : Face.inner.p = C ri := by
  simp [Face.p, Face.const]; rfl

theorem rotor_eq (h : Hub) (c : Coil) (i : Tone) :
    rotor (c.offset h) i.k = turn i.k (base h c) := by
  funext x; simp [turn, base, rotor]

namespace Setup
variable (s : Setup h z c)
include s

theorem spark : Spark h z (c.offset h) := by
  have r := s.read s.good .mix
  exact Spark.mul
    (.atom (a := R) (fun x _ => smooth_R x) ⟨1, fun p => p.radius⟩)
    ⟨r.soft, s.mhush s.good, fun i hi => kind s.good (r i hi).series.ph⟩ s.good

theorem gleams (i : Tone) : Spark h z (gleam h c i) :=
  (s.spark.remove s.good).expCut s.good _ _

theorem fast (hi : i.tick ≤ z) (hk : i.k ≠ 0) (l : IdS) :
    Set.EqOn (coef i (c.physical h l))
      (turn i.k (base h c) * (ri * signal h c i l)) h.cyl := by
  intro x hx
  rw [Coil.physical, coef_rotate, rotor_eq, p_eq]
  let U := gleam h c i
  change _ * coef i (U * (_ + _) : Sheet) _ = _
  have a := slow_mul s.good (s.gleams i).slow (s.ghush s.good l) i hi hk x hx
  rw [mul_add, mul_left_comm U (C ri), coef_add, Pi.add_apply, a, zero_add, coef_C_mul]
  rfl

theorem signal_smooth (hi : i.tick ≤ z) (l : IdS) : COn ⊤ (signal h c i l) h.cyl :=
  (s.gleams i).soft.mul (s.front (.amp l)).soft i hi

theorem signal_kind (hi : i.tick ≤ z) (l : IdS) :
    Kind ordinary h (signal h c i l) := by
  simp only [signal, coef_mul]
  apply Kind.sum
  intro t ht
  have e := Tone.mem_splits.mp ht
  exact ((s.gleams i).growth _ (e.le_left.trans hi)).mul
    (kind s.good (s.front (.amp l) _ (e.le_right.trans hi)).series.ph)

variable {e : ℝ}

theorem amp_flat (m : Dim h e z c) (hi : i.tick ≤ z) (l : IdS)
    {p : Point ordinary h} (dark : Ev (p.x ∈ h.dark e)) :
    p.Flat (coef i (c.amp .inner l)) := by
  apply p.off s.good (s.front (.amp l) _ hi).series.ph
  evt [dark]
  intro j
  filter_upwards [Hub.open_dark.mem_nhds dark] with x hx
  exact m i hi l x hx j

theorem signal_flat (m : Dim h e z c) (hi : i.tick ≤ z) (l : IdS)
    {p : Point ordinary h} (dark : Ev (p.x ∈ h.dark e)) :
    p.Flat (signal h c i l) := by
  simp only [signal, coef_mul]
  apply Point.Flat.sum
  intro t ht
  have e := Tone.mem_splits.mp ht
  exact (s.amp_flat m (e.le_right.trans hi) l dark).byKind
    ((s.gleams i).growth _ (e.le_left.trans hi))

end Setup

theorem signal_of_first (h : Hub) {l : IdS}
    (a : ∀ j : Tone, j.tick < i.tick → coef j (c.amp .inner l) x = 0) :
    signal h c i l x = coef i (c.amp .inner l) x := by
  rw [signal, leading_mul _ _ a, coef_gleam, Pi.one_apply, one_mul]

theorem Setup.silent (s : Setup h z c) (hi : i.tick ≤ z) (hk : i.k ≠ 0)
    (hx : x ∈ h.cyl) {l : IdS}
    (a : ∀ j : Tone, j.tick ≤ i.tick → coef j (c.amp .inner l) x = 0) :
    coef i (c.physical h l) x = 0 := by
  rw [s.fast hi hk l hx, Pi.mul_apply, Pi.mul_apply,
    signal_of_first _ (fun j h => a j h.le), a i le_rfl]
  simp

/-! ### Hemispheres and the conic estimates -/

/-- Demodulate on the whole hemisphere of a branch. -/
def echo (h : Hub) (c : Coil) (B : Branch) (i : Tone) (l : IdS) : W :=
  fun x => cis (i.k * B.sgn * rad x) * coef i (c.physical h l) x

/-- Also multiply by radius. -/
def receive (h : Hub) (c : Coil) (B : Branch) (i : Tone) (l : IdS) : W :=
  fun x => rad x * echo h c B i l x

def Half (h : Hub) (B : Branch) (x : Pt) : Prop := h.aperture B x ≤ 3/2

theorem chord (hh : h.Good) {d : X 3} (hd : d ∈ shell 3) :
    len (d - h.d)^2 = 2 - 2 * (h.d ⬝ᵥ d) := by
  have e : len (d - h.d)^2 = (d-h.d) ⬝ᵥ (d-h.d) := by rw [len_sq]; simp [dotProduct, sq]
  rw [e, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_of_mem_shell hd,
    dotProduct_comm d h.d, dot_of_mem_shell (show h.d ∈ shell 3 from hh.label)]
  ring

theorem half (hh : h.Good) {B : Branch} (hx : x ∈ h.cone)
    (hd : 0 ≤ (B.sgn • h.d) ⬝ᵥ X.tail x) : Half h B x := by
  have l : 0 ≤ h.d ⬝ᵥ X.tail (edge B x) := by
    have p := mul_nonneg (inv_nonneg.mpr hx.2.le) hd
    rw [edge_tail, dir, ang, dotProduct_smul, dotProduct_smul]
    rw [smul_dotProduct] at p
    simp only [smul_eq_mul, rad] at *
    rwa [mul_left_comm]
  have y : X.tail (edge B x) ∈ shell 3 := (edge_unit B hx).2
  unfold Half Hub.aperture
  price only [l, chord hh y]

theorem half_cover (hh : h.Good) (hx : x ∈ h.cone) :
    Half h .incoming x ∨ Half h .outgoing x := by
  rcases le_total (h.d ⬝ᵥ X.tail x) 0 with h | h
  · left; exact half hh hx (by simpa [Branch.sgn])
  · right; exact half hh hx (by simpa [Branch.sgn])

variable {e : ℝ} {B : Branch}

theorem Half.separate (near : Half h B x) (hh : h.Good) {C : Branch} (ne : C ≠ B) :
    1/4 < h.aperture C x := by
  unfold Half at near
  price only [near, hh.sep (x := x) ne]

theorem Half.dark (near : Half h B x) (hh : h.Good) (hx : x ∈ h.cone)
    (off : 1/4 < h.aperture B x) (he : e ≤ 1/4) :
    x ∈ h.dark e := by
  refine ⟨hx, fun a => ?_⟩
  obtain ⟨C, j⟩ := Hub.angles_ap.mp a
  by_cases eq : C = B
  · rw [eq] at j; exact off.not_ge (j.trans he)
  exact (near.separate hh eq).not_ge (j.trans he)

/-- Ordinary input for the conic estimates. -/
structure View (h : Hub) (z : Tick) (e : ℝ) (c : Coil) : Prop extends Setup h z c where
  origin : Origin ordinary h (base h c)
  dim : Dim h e z c
  narrow : e ≤ 1/4

theorem rad_cplx (hx : x ∈ rim h) : CAt ⊤ (fun x => (rad x : ℂ)) x :=
  CAt.chain (g := Complex.ofReal) Complex.ofRealCLM.contDiff.contDiffAt (cat_rad (Face.pos hx))

namespace View
variable (s : View h z e c)
include s

/-- Far readback on each hemisphere: `receive` (scaled demodulated
physical column) differs from the signal only by a rapid error. -/
theorem received (hi : i.tick ≤ z) (hk : i.k ≠ 0) (l : IdS)
    (p : Point ordinary h) (near : Ev (Half h B p.x)) :
    p.Flat (receive h c B i l - signal h c i l) := by
  apply cancel s.good p i.k B
  · evt [s.origin.angle_eq] with a
    intro x hx
    have b := s.fast hi hk l hx.1
    simp [receive, echo, b, cis, turn, a hx, ri, R, (rho_germ hx.2).self_of_nhds, mul_assoc]
    have : (rad x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Face.pos hx).ne'
    field_simp
  · evt []
    intro x hx
    refine ContDiffAt.sub ?_ (s.signal_smooth hi l x hx.1)
    apply (rad_cplx hx).mul
    apply ContDiffAt.mul _ (s.smooth l i hi x hx.1)
    unfold cis
    exact ((CAt.const _).mul (CAt.chain (g := Complex.ofReal)
      Complex.ofRealCLM.contDiff.contDiffAt
      ((CAt.const _).mul (cat_rad (Face.pos hx))))).cexp
  intro off
  exact s.signal_flat s.dim hi l (by
    evt [p.mem, near, off] with a b c
    exact b.dark s.good (Face.cone a) c s.narrow)

theorem echo_kind (hi : i.tick ≤ z) (hk : i.k ≠ 0) (l : IdS) (B : Branch) :
    ∃ d : ℝ, ∀ p : Point ordinary h, Ev (Half h B p.x) →
      p.At d (echo h c B i l) := by
  obtain ⟨d, f⟩ := s.signal_kind hi l
  refine ⟨-1+d, fun p near => ?_⟩
  have a : p.At d (receive h c B i l) := by
    simpa using (s.received hi hk l p near d).add (f p)
  apply (p.inverse.mul a).congr
  evt [p.unit] with h
  filter_upwards [rho_germ h] with y e
  simp [receive, ri, ← e, (rho_pos y).ne']

omit s in
theorem sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∃ B : Branch, σ = -B.sgn := by
  rcases hσ with rfl | rfl
  · exact ⟨.incoming, by norm_num [Branch.sgn]⟩
  · exact ⟨.outgoing, rfl⟩

theorem conic (hi : i.tick ≤ z) {ε : ℝ} (he : e < ε) (l : IdS) :
    IsConic h.times h.d i.k ε (coef i (c.physical h l)) := by
  refine ⟨s.smooth l i hi, ?_⟩
  simp only [Int.cast_eq_zero]
  split
  · rename_i hk
    obtain ⟨d, f⟩ := kind s.good (s.ph_slow l i hi).series.ph
    obtain ⟨n, hn⟩ := exists_nat_ge d
    refine ⟨n, fun x hx => ?_⟩
    simp only [← Real.rpow_natCast]
    exact ((f ⟨x, hx⟩).mono hn).congr (hx.mono fun a => eq_germ (s.mean hi hk l) h.open_cyl a.1)
  rename_i hk
  constructor
  · intro σ hσ
    obtain ⟨B, rfl⟩ := sign hσ
    obtain ⟨d, f⟩ := s.echo_kind hi hk l B
    obtain ⟨n, hn⟩ := exists_nat_ge d
    refine ⟨n, fun x hx => ?_⟩
    let p : Point ordinary h := ⟨x, hx.mono fun a => ⟨a.1, a.2.1⟩⟩
    have near : Ev (Half h B x) := by
      evt [hx]
      have b := hx.2.2.trans (show (1 : ℝ)/4 ≤ 3/2 by norm_num)
      cases B <;> simpa [Branch.sgn, Half, sub_eq_add_neg] using b
    simp only [neg_mul_neg, ← Real.rpow_natCast]
    exact (f p near).mono hn
  · intro n x hx
    let p : Point ordinary h := ⟨x, hx.mono fun a => ⟨a.1, a.2.1⟩⟩
    have d : Ev (x ∈ h.dark e) :=
      hx.mono fun a => ⟨Face.cone (f := .inner) ⟨a.1, a.2.1⟩,
        fun | .inl b => he.not_ge (a.2.2.2.trans b) | .inr b => he.not_ge (a.2.2.1.trans b)⟩
    have f := s.origin.spinning i.k ((s.signal_flat s.dim hi l (p := p) d).times p.inverse)
    have a : p.Flat (coef i (c.physical h l)) :=
      f.congr (p.mem.mono fun a => eq_germ (s.fast hi hk l) h.open_cyl a.1)
    simpa only [Real.rpow_neg (rad_nonneg _), Real.rpow_natCast] using! (a (-(n : ℝ))).cb

end View

/-! ## Conversion of rapid errors -/

/-- Negative physical wave residual, scaled to match the Helmholtz operator. -/
def fault (h : Hub) (c : Coil) (i : Tone) (l : IdS) : W :=
  fun x => -(coef i (c.physicalWave h l) x * h.pitch (x 0))

theorem reinst_zero (l : IdS) :
    coef i (c.read h .inner (.reinst l)) x = 0 ↔ coef i (c.innerWave h l) x = 0 := by
  rw [Coil.reinst_inner]
  simp [(rho_pos x).ne']

namespace Setup
variable (s : Setup h z c) (lo : SolvedBefore h z c)
include s

theorem fault_zero (hx : x ∈ h.cyl) (i : Tone) (l : IdS) :
    fault h c i l x = 0 ↔ coef i (c.physicalWave h l) x = 0 := by
  have p : h.pitch (x 0) ≠ 0 := s.good.pitch_ne hx
  simp [fault, p]

include lo

theorem bridge (hi : i.tick ≤ z) (l : IdS) (hx : x ∈ h.cyl) :
    turn i.k (base h c) x * coef i (c.innerWave h l) x =
      h.innerDet x * R x^2 * coef i (c.physicalWave h l) x := by
  rw [← s.det hx, ← rotor_eq]
  exact (s.remod hx).relation (fun j a => (reinst_zero l).mp (lo j a l x hx)) hi

theorem exact (hi : i.tick ≤ z) (l : IdS) (hx : x ∈ h.cyl) :
    fault h c i l x = 0 ↔ coef i (c.read h .inner (.reinst l)) x = 0 := by
  rw [s.fault_zero hx, reinst_zero]
  simpa [s.good.innerDet_ne hx, R_ne] using
    congrArg (· = 0) (s.bridge lo hi l hx).symm

theorem low (hi : i.tick < z) (l : IdS) : Set.EqOn (fault h c i l) 0 h.cyl :=
  fun _ hx => (s.exact lo hi.le l hx).mpr (lo _ hi l _ hx)

theorem size (hi : i.tick ≤ z) (l : IdS) (hx : x ∈ h.cyl) :
    fault h c i l x = (-h.pitch (x 0) * (h.innerDet x)⁻¹) *
      (turn i.k (base h c) * (ri * coef i (c.read h .inner (.reinst l)))) x := by
  simp only [fault, Pi.mul_apply, Coil.reinst_inner, Complex.ofReal_inv]
  have a := s.bridge lo hi l hx
  have d := s.good.innerDet_ne hx
  have r : (rho x : ℂ) ≠ 0 := R_ne x
  unfold R at a
  unfold ri
  field_simp
  linear_combination h.pitch (x 0) * a

end Setup

theorem base_value (h : Hub) (c : Coil) (x : Pt) :
    base h c x = rho x * (Face.inner.cut h x * coef 0 (c.chi .inner .incoming) x +
      (1-(Face.inner.cut h x : ℂ)) * coef 0 (c.chi .inner .outgoing) x) := by
  simp [base, Coil.offset, Coil.mix, Face.const, coef_one]

variable {G : Gauge}

def Resonant (h : Hub) (c : Coil) (B : Branch) :=
  RealTone h.cyl (c.chi .inner B) 0 ∧
  ∀ x ∈ h.cyl, 1 ≤ rad x → coef 0 (c.chi .inner B) x = -B.sgn

theorem Resonant.real {B : Branch} (r : Resonant h c B) (hx : x ∈ h.cyl) :
    (coef 0 (c.chi .inner B) x).im = 0 := by
  have := congrArg Complex.im (r.1 x hx)
  simp at this
  price

section
variable {d : ℋ Coil}

theorem origin (hh : h.Good) (f : Fabric G h .inner z d)
    (r : ∀ B, Ev (Resonant h d B)) : Origin G h (base h d) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [base, Coil.offset, Face.const, coef_C_mul]
    exact freshR.mul (freshPH (f.read hh .mix 0 bot_le))
  · evt [r .incoming, r .outgoing] with a b
    intro x hx
    simp [base_value, a.real hx, b.real hx]
  · evt [r .incoming, r .outgoing] with a b
    intro x hx
    simp only [angle, base_value, a.2 x hx.1 hx.2, b.2 x hx.1 hx.2, Branch.sgn,
      (rho_germ hx.2).self_of_nhds, (cut_germ hx.2).self_of_nhds,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring

open Gauge

theorem pitch_even (hh : h.Good) : Evenly G h.cyl (fun x => h.pitch (x 0)) := by
  intro x hx
  have d : G.Drift ⊤ (fun y => y 0) x (fun _ => 1) 1 :=
    Drift.of_linear (Axes.coord 0) (by intro; simp only [one_mul]; exact .const _)
  exact Sym.comp ((hh.pitch_reg G).estimates (x 0) hx) d.fits_one

theorem fault_bound (hh : h.Good) (hi : i.tick ≤ z) (l : IdS)
    (s : Ev (Setup h z d)) (lo : Ev (SolvedBefore h z d))
    (o : Origin G h (base h d))
    (u : Rapid G h .inner (coef i (d.read h .inner (.reinst l)))) :
    IsRapid G h.times (fault h d i l) := by
  have w := ((o.turning i.k).mul (freshRi.mul (freshPH (u.series hh 0).ph))).isRapid
    (fun p => o.spinning _ ((p.of_rapid hh u).times p.inverse))
  have b := (pitch_even (G := G) hh).neg.mul (hh.innerDetReg G).estimates
  intro n x hx
  have a := (b x hx).mul (w n x hx)
  simp only [one_mul] at a
  apply a.congr
  evt [hx, s, lo]
  filter_upwards [h.open_cyl.mem_nhds hx] with y hy
  exact s.size lo hi l hy

end

/-- Draft column through z. -/
structure Desk (h : Hub) (K : Scale) (z : Tick) (d : ℋ Coil) : Prop extends Draft h K z d where
  good : h.Good
  positive : 0 < z.n

namespace Desk
variable {K : Scale} {d : ℋ Coil}
variable (D : Desk h K z d)
include D

theorem setup : Ev (Setup h z d) := D.sharp.mono fun p => ⟨p, D.good⟩

theorem origin : Origin K.g h (base h d) :=
  Phys.origin D.good D.fabric D.resonant

theorem conic (hi : i.tick ≤ z) (l : IdS) (ε : ℝ) (he : h.b < ε) :
    Ev (IsConic h.times h.d i.k ε (coef i (d.physical h l))) := by
  obtain ⟨e, b, p⟩ := exists_between (lt_min he (by
    show h.b < 1/4
    price only [D.good.b_small, D.good.small]))
  evt [D.setup, D.origin.std, D.dim e b] with s o m
  exact View.conic ⟨s, o, m, (lt_min_iff.mp p).2.le⟩ hi (lt_min_iff.mp p).1 l

theorem residual (hi : i.tick ≤ z) (l : IdS) :
    Rapid K.g h .inner (coef i (d.read h .inner (.reinst l))) := by
  rcases hi.lt_or_eq with lt | eq
  · exact Rapid.zero.congr (D.lower.mono fun a x hx => (a i lt l x hx).symm)
  exact Rapid.of_series D.good (D.fabric.read D.good _ i hi).series (D.reinst i eq l)

theorem rapid (hi : i.tick ≤ z) (l : IdS) :
    IsRapid K.g h.times (fault h d i l) :=
  fault_bound D.good hi l D.setup D.lower D.origin (D.residual hi l)

theorem rapid_std (hi : i.tick ≤ z) (l : IdS) :
    Ev (StdRapid h.times (fault h d i l)) := by
  evt [D.setup, D.lower, D.origin.std, (D.residual hi l).classic] with s lo o p
  exact fault_bound D.good hi l (.all s) (.all lo) o p

end Desk
end

section
open ER Focus Focus.Rows Filter Topology Quartic

/-! ## Sweeping a tone-wise property through the physical wave operator -/

variable {h : Hub} {z : Tick} {i j t : Tone}

/-- Terms strictly below z. -/
def freeze (z : Tick) (u : Sheet) : Sheet :=
  ⟨fun j => if j.tick < z then coef j u else 0⟩

theorem coef_freeze (i : Tone) (z : Tick) (u : Sheet) :
    coef i (freeze z u) = if i.tick < z then coef i u else 0 := rfl

/-- Equation with the new metric coefficient set to zero. -/
def force (h : Hub) (c : Coil) (i : Tone) (l : IdS) : W :=
  coef i (field h (fun l => freeze i.tick (c.physical h l)) c.physicalPorts l)

def feed (c : Coil) (l : Port) : Sheet := inset (c.port l)

variable {ι : Type}

def Through (P : Tone → (ι → W) → Prop) (z : Tick) (u : ι → Sheet) : Prop :=
  ∀ i : Tone, i.tick ≤ z → P i (fun a => coef i (u a))

structure Sweep (h : Hub) (P : Tone → (ι → W) → Prop) : Prop where
  zero {i : Tone} : P i (fun _ => 0)
  const {i : Tone} : i.k = 0 → i.δ = false → ∀ c : ℂ, P i (fun _ _ => c)
  jac (j : Fin 3) (s : Fin 4) (i : Tone) : P i (fun _ => coef i (Face.inner.B h j s))
  add {i : Tone} {u v} : P i u → P i v → P i (fun a => u a + v a)
  mul {i j t : Tone} {u v} : Tone.Mix i j t → P i u → P j v → P t (fun a => u a * v a)
  pd' {i : Tone} {u} : P i u → ∀ s, P i (fun a => pd s (u a))

namespace Sweep
variable {P : Tone → (ι → W) → Prop} (p : Sweep h P)
  {u v : ι → Sheet}
include p

theorem sum {J : Type} {s : Finset J} {f : ι → J → W}
    (hf : ∀ j ∈ s, P i (fun a => f a j)) :
    P i (fun a => ∑ j ∈ s, f a j) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => p.add) p.zero hf

theorem single (hk : i.k = 0) (hd : i.δ = false) (c : ℂ) :
    Through P z (fun _ => oneAt i (fun _ => c)) := by
  intro j _
  simp only [coef_oneAt]
  split
  · subst j; exact p.const hk hd _
  · exact p.zero

theorem product (hu : Through P z u) (hv : Through P z v) :
    Through P z (fun a => u a * v a) := by
  intro i hi
  simp only [coef_mul]
  refine p.sum fun _ ht => ?_
  have m := Tone.mem_splits.mp ht
  exact p.mul m (hu _ (m.le_left.trans hi)) (hv _ (m.le_right.trans hi))

def map (z : Tick) : PolyRel ι Sheet ℚ where
  rel _ u _ := Through P z u
  zero _ _ _ := p.zero
  rat _ := p.single (i := 0) rfl rfl _
  add a b i hi := p.add (a i hi) (b i hi)
  mul := p.product

theorem period' : Through P z (fun _ => period) :=
  p.single (i := fourth) rfl rfl _

theorem ang (hu : Through P z u) : Through P z (fun a => angDer (u a)) :=
  fun i hi => p.mul (Tone.mix_zero_left.mpr rfl) (p.const (i := 0) rfl rfl _) (hu i hi)

theorem diff (hu : Through P z u) (s : Fin 4) : Through P z (fun a => Focus.sdiff s (u a)) :=
  fun i hi => p.pd' (hu i hi) s

theorem derivative (hu : Through P z u) (s : Fin 4) :
    Through P z (fun a => naturalD h s (u a)) := by
  intro i hi
  simp only [naturalD, coef_add, coef_sum]
  apply p.add
  · split
    · simp only [coef_add]
      exact p.add (p.product p.period' (p.diff hu 0) i hi) (p.ang hu i hi)
    exact p.zero
  exact p.sum fun j _ =>
    p.product (u := fun _ => Face.inner.B h j s) (fun _ _ => p.jac j s _) (p.diff hu j.succ) i hi

theorem wave (m : ι → Ten Sheet) (q : ι → Ports Sheet)
    (hm : ∀ l, Through P z (fun a => m a l))
    (hq : ∀ l, Through P z (fun a => q a l)) (l : IdS) :
    Through P z (fun a => field h (m a) (q a) l) := by
  refine driven.polyrel (p.map z) (fun a => input h (m a) (q a)) 0 ?_
    (fun a l => q a (.drive l)) 0 (fun l => hq _) l
  intro j
  cases j with
  | g _ => exact hm _
  | p s _ => exact p.derivative (hm _) s
  | q s t _ => exact p.derivative (p.derivative (hm _) t) s
  | data _ => exact hq _

variable {c : ι → Coil}

theorem ports (l : Port) (hq : Through P z (fun a => feed (c a) l)) :
    Through P z (fun a => (c a).physicalPorts l) :=
  p.product ((p.map z).pow (a := 0) (d := 0) l.weight p.period') hq

theorem full (hm : ∀ l, Through P z (fun a => (c a).physical h l))
    (hq : ∀ l, Through P z (fun a => feed (c a) l)) (l : IdS) :
    Through P z (fun a => (c a).physicalWave h l) :=
  p.wave _ _ hm (fun l => p.ports l (hq l)) l

theorem force_ok
    (hm : ∀ l j, j.tick < i.tick → P j (fun a => coef j ((c a).physical h l)))
    (hq : ∀ l, Through P i.tick (fun a => (c a).physicalPorts l)) (l : IdS) :
    P i (fun a => force h (c a) i l) := by
  refine p.wave (fun a l => freeze i.tick ((c a).physical h l)) _ ?_ hq l i le_rfl
  intro l j _
  simp only [coef_freeze]
  split
  · exact hm _ _ (by assumption)
  · exact p.zero

end Sweep

theorem softSweep (hh : h.Good) :
    Sweep h (fun _ (u : Unit → W) => COn ⊤ (u ()) h.cyl) where
  zero := fun _ _ => contDiffAt_const
  const _ _ _ := fun _ _ => contDiffAt_const
  jac j k i := (Row.atom (f := .inner) hh (.B j k)).soft i le_rfl
  add a b x hx := (a x hx).add (b x hx)
  mul _ a b x hx := (a x hx).mul (b x hx)
  pd' a _ x hx := (a x hx).pd _ le_top

/-- A vanishing requirement at selected tones. -/
def Suppress (m : Tone → Prop) (S : Set Pt) (i : Tone) (u : W) : Prop :=
  m i → Set.EqOn u 0 S

structure MaskLaw (m : Tone → Prop) : Prop where
  excited {i : Tone} : m i → excited i.k i.δ
  split {i j t : Tone} : Tone.Mix i j t → m t → m i ∨ m j

variable {m : Tone → Prop} {O : Set Pt}

namespace Suppress
variable {u v : W}

theorem add (a : Suppress m O i u) (b : Suppress m O i v) : Suppress m O i (u+v) :=
  fun h _ hx => by simp [a h hx, b h hx]

theorem mul (hm : MaskLaw m) (mix : Tone.Mix i j t)
    (a : Suppress m O i u) (b : Suppress m O j v) : Suppress m O t (u*v) := by
  intro h x hx
  rcases hm.split mix h with h | h
  · simp [a h hx]
  · simp [b h hx]

theorem diff (a : Suppress m O i u) (o : IsOpen O) (s : Fin 4) :
    Suppress m O i (pd s u) :=
  fun h _ hx => by rw [pd_congr s (eq_germ (a h) o hx)]; simp [pd]

theorem jac (hh : h.Good) (hm : MaskLaw m) (sub : O ⊆ h.cyl) (j : Fin 3) (s : Fin 4) :
    Suppress m O i (coef i (Face.inner.B h j s)) :=
  fun h _ hx => (((atom_twin hh (.B j s)).calm .inner _).hush i le_rfl
    (hm.excited h)) _ (sub hx)

end Suppress

theorem muteSweep (hh : h.Good) (hm : MaskLaw m) (o : IsOpen O) (sub : O ⊆ h.cyl) :
    Sweep h (fun i (u : Unit → W) => Suppress m O i (u ())) where
  zero _ _ _ := rfl
  const hk hd _ e := (by simpa [excited, hk, hd] using hm.excited e : False).elim
  jac j s _ := Suppress.jac hh hm sub j s
  add := Suppress.add
  mul := Suppress.mul hm
  pd' p := Suppress.diff p o

def high (i : Tone) := i.k ≠ 0

theorem highLaw : MaskLaw high where
  excited := Or.inl
  split mix h := or_iff_not_imp_left.mpr fun a b => h (by rw [← mix.k, not_not.mp a, b, zero_add])

theorem pure_left (q : Tick) (le : i.tick ≤ q) (d : q.δ = false) : i.δ = false :=
  le_bot_iff.mp (le.2.trans d.le)

theorem primal_either (mix : Tone.Mix i j t) : i.δ = false ∨ j.δ = false := by
  have d := mix.d
  revert d
  cases i.δ <;> cases j.δ <;> cases t.δ <;> decide

def variation (i : Tone) := i.δ = true

theorem variationLaw : MaskLaw variation where
  excited := Or.inr
  split mix h := by
    simpa [variation, ← mix.joint_eq, Tone.joint] using h

theorem Setup.feed_mute {c : Coil} (s : Setup h z c) (hi : i.tick ≤ z) (l : Port) :
    Suppress high h.cyl i (coef i (feed c l)) :=
  fun h _ => ((s.bhush (.port l)).lift .inner) i hi h _

end

open ER Focus Focus.Rows Filter Topology Quartic

/-! ## Physical column diagonal

`field` evaluates the physical wave operator on an arbitrary
series for the metric and physical ports. At a new tick it
changes by the diagonal Helmholtz operator on metric
changes (if the ports are unchanged).
-/

variable {h : Hub} {i : Tone} {z : Tick} {c : Coil} {x : Pt}

theorem period_change (hh : h.Good) : Change h.cyl i period period 0 0 :=
  .self (softSweep hh).period' (by rw [period, coef_oneAt, ite_eq_right]; decide)

theorem shift_derivative {u v : Sheet} {a b : W} (hh : h.Good)
    (hi : i ≠ 0) (cu : Change h.cyl i u v a b) (s : Fin 4) :
    Change h.cyl i (naturalD h s u) (naturalD h s v)
      (h.light 0 s a) (h.light i.k s b) := by
  unfold naturalD Hub.light
  apply Change.add
  · split
    · simpa using ((period_change hh).mulleft (cu.pd' 0 h.open_cyl) hi).add cu.ang
    exact .zero
  exact Change.sum fun j =>
    (Change.jac hh (f := .inner) Set.Subset.rfl j s).mulleft (cu.pd' j.succ h.open_cyl) hi

theorem field_diagonal (hh : h.Good) (hi : i ≠ 0)
    {m n : Ten Sheet} {p : Ports Sheet} {w : Ten W}
    (cm : ∀ l, Change h.cyl i (m l) (n l) (h.innerMetric l) (w l))
    (cp : ∀ l, Change h.cyl i (p l) (p l) 0 0) (l : IdS)
    (hx : x ∈ h.cyl) :
    (coef i (field h n p l) x - coef i (field h m p l) x) * h.pitch (x 0) =
      hel4 i.k (w l) x := by
  -- Read the change law at light-input dual numbers.
  let inp := withVar (h.lightInput 0 h.innerMetric) (h.lightInput i.k w)
  have e : Change h.cyl i (field h m p l) (field h n p l)
      (driven inp 0 l).fst (driven inp 0 l).snd := by
    refine driven.polyrel (Change.poly h.cyl hi)
      (fun b => input h (if b then n else m) p) inp ?_
      (fun _ l => p (.drive l)) 0 (fun l => cp (.drive l)) l
    intro j
    cases j with
    | g l => exact cm l
    | p s l => exact shift_derivative hh hi (cm l) s
    | q s t l => exact shift_derivative hh hi (shift_derivative hh hi (cm l) t) s
    | data l => exact cp (.setting l)
  rw [← Pi.sub_apply, e.delta hx]
  refine hh.light_pitch i.k (fun l x hx => ?_) l hx
  exact (((cm l).new i le_rfl x hx).sub ((cm l).old i le_rfl x hx)).congr_of_eventuallyEq
    (eq_germ (cm l).delta h.open_cyl hx).symm

theorem power_one_or_two (l : Port) : l.weight = 1 ∨ l.weight = 2 := by
  cases l with
  | setting l => cases l <;> simp [Port.weight, IdD.weight]
  | drive _ => exact .inr rfl

theorem period_low (u : Sheet) (hi : i.n < 4) :
    coef i (period * u) = 0 := by
  rw [coef_mul]
  apply Finset.sum_eq_zero
  intro t ht
  have m : t.1.n ≤ i.n := (Tone.mem_splits.mp ht).le_left.1
  rw [period, coef_oneAt, ite_eq_right _, zero_mul]
  intro e
  rw [e] at m
  exact hi.not_ge m

theorem ports_low (c : Coil) (hi : i.n < 4) (l : Port) :
    coef i (c.physicalPorts l) = 0 := by
  unfold Coil.physicalPorts Ports.scale
  rcases power_one_or_two l with e | e
  · rw [e, pow_one]; exact period_low _ hi
  rw [e, sq, mul_assoc]
  exact period_low _ hi

theorem Setup.ports (s : Setup h z c) (hi : i.tick ≤ z) (l : Port) :
    Change h.cyl i (c.physicalPorts l) (c.physicalPorts l) 0 0 :=
  have a := (softSweep s.good).ports (c := fun _ => c) l (s.soft s.good (.bg (.port l)))
  Change.self (fun _ hj => a _ (hj.trans hi)) (ports_low c (by decide) l)

theorem Setup.source (s : Setup h z c) (hi : i.tick ≤ z) (ne : i ≠ 0)
    (l : IdS) (hx : x ∈ h.cyl) :
    hel4 i.k (coef i (c.physical h l)) x + fault h c i l x =
      -(force h c i l x * h.pitch (x 0)) := by
  have m l : Change h.cyl i (freeze i.tick (c.physical h l)) (c.physical h l)
      (h.innerMetric l) (coef i (c.physical h l)) := by
    refine ⟨fun j hj => ?_, fun j hj => s.smooth l j (hj.trans hi), ?_, s.constant l, ?_⟩
    · rw [coef_freeze]
      split
      · exact s.smooth l j (hj.trans hi)
      · exact fun _ _ => contDiffAt_const
    · intro j hj; rw [coef_freeze, ite_eq_left hj]; exact fun _ _ => rfl
    · rw [coef_freeze, ite_eq_right (lt_irrefl _), sub_zero]; exact fun _ _ => rfl
  have a := field_diagonal s.good ne m (s.ports hi) l hx
  change (coef i (c.physicalWave h l) x - force h c i l x) * _ = _ at a
  rw [← a, fault]; ring

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys
