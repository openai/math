module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Gear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycSym

/-!
# Tools for WKB: background circle and slow transport

Here we do some of the integral and transport work for using the
launch algebra. Later files use this in the algebraic recursions for
the phase and amplitude.
See [V] M3.

In particular:
* `Germ`: circle calculus (including three-index `Bill` rules).
* `Engine.evolve`: lifting a transport solve into the algebra.
* `Gear.Sound`: data in scope for the recursions, including rate
  `δ`. `roll` and `carrier`: the exact transport solves needed for
  phase and amplitude; `opened`: the launch multiplier.
* Elementary algebraic properties of the operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Est

open Set Filter Topology
open Ink
variable {B : Book} {P : Patch} {G : Gauge}

/-!
## Circle operations

We use the canonical projection onto the `Slow` subring. The complementary
projection `osc` is onto the image of `wheel`. `anti` gives a
partial inverse for `wheel`. This can all be done canonically,
preserving bounds and localization.

We lift the phase-circle calculus `Cyc`, in particular a ramp
convolution `prim`, a primitive of the oscillating projection.
Once we have the direct sum decomposition, properties of the
projections (e.g. commuting with all derivatives) follow algebraically.
-/

namespace Germ
variable {a b : Germ P}

private theorem fine_prim (a : Germ P) : Fine P (Cyc.prim a.rep) := by
  constructor
  · intro n
    evt [a.rep_reg n] with h
    intro x hx
    apply cAt_intervalIntegral
    intro t _
    exact ((contDiffAt_snd.div_const _).sub contDiffAt_const).smul
      ((h (x.1, x.2+t) hx).comp (x, t)
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add contDiffAt_snd)))
  · evt [a.fine.rigid] with h
    intro y hy s d hd
    exact intervalIntegral.integral_congr fun t _ => by rw [add_right_comm, h y hy _ d hd]

private def prim (a : Germ P) : Germ P := wrap (fine_prim a)

private theorem prim_rep (a : Germ P) : (prim a).Holds (Cyc.prim a.rep) := wrap_eq _

private theorem prim_off {S : ℋ (Set Base)} (ha : Off S a) : Off S (prim a) := by
  apply (prim_rep _).off
  evt [ha]
  intro x hx hs
  exact (intervalIntegral.integral_congr fun t _ => by
    rw [ha (x.1, x.2+t) hx hs, smul_zero]).trans intervalIntegral.integral_zero

private theorem fibers (a : Germ P) :
    Ev (∀ y ∈ P.dom, Function.Periodic (fun t => a.rep (y, t)) (2 * Real.pi) ∧
      Continuous (fun t => a.rep (y, t))) := by
  evt [a.fine.rigid, a.rep_der] with p h
  exact fun y hy => ⟨fun t => p y hy t _ (.inl rfl),
    continuous_iff_continuousAt.mpr fun t => (h y hy t).continuousAt⟩

/-- Oscillating projection. Use primitive-of-circle-derivative so we
already isolate the pure tail term before integrating. -/
def osc (a : Germ P) := prim (wheel a)

private theorem osc_rep (a : Germ P) : (osc a).Holds (Cyc.osc a.rep) := by
  refine (prim_rep _).congr ?_
  evt [a.rep_der, fibers a, fibers (wheel a)] with h p c
  exact fun _ hx => Cyc.prim_of_deriv (h _ hx) (p _ hx).1 (c _ hx).2 _

private theorem diff_prim (a : Germ P) : wheel (prim a) = osc a := by
  symm
  apply (osc_rep _).eq
  evt [(prim a).rep_der, prim_rep a, fibers a] with h p q
  rintro ⟨y, t⟩ hy
  have e := funext (fun t => p (y, t) hy)
  exact (h y hy t).unique (by rw [e]; exact Cyc.prim_deriv (q y hy).2 (q y hy).1 t)

@[simp] theorem osc_wheel (a : Germ P) : osc (wheel a) = wheel a := by
  refine (osc_rep _).eq ?_
  evt [a.rep_der, fibers a, fibers (wheel a)] with h p c
  intro x hx
  rw [Cyc.osc, Cyc.mean_of_deriv (h _ hx) (p _ hx).1 (c _ hx).2, sub_zero]

/-- Circle average (complementary projection). -/
def avg (a : Germ P) := a - osc a

/-- Invert `wheel` on oscillations. -/
def anti (a : Germ P) := prim (osc a)

@[simp] theorem osc_osc (a : Germ P) : osc (osc a) = osc a := by
  rw [← diff_prim a, osc_wheel]

theorem wheel_anti (a : Germ P) : wheel (anti a) = osc a := by rw [anti, diff_prim, osc_osc]

@[est] theorem slow_avg (a : Germ P) : Slow (avg a) := by
  rw [Slow, avg, wheel, dif_sub]
  exact sub_eq_zero.mpr ((diff_prim (wheel a)).trans (osc_wheel a)).symm

-- Uniqueness in the splitting into kernel and image of `wheel`.

private theorem project (h : Slow (a - b)) (c : Germ P) (e : wheel c = b) : osc a = b := by
  subst b
  rw [Slow, wheel, dif_sub, sub_eq_zero] at h
  rw [osc, wheel, h]
  exact osc_wheel c

theorem osc_add (a b : Germ P) : osc (a+b) = osc a + osc b := by
  refine project ?_ (anti a + anti b) ?_
  · rw [add_sub_add_comm]
    exact (slow_avg a).add (slow_avg b)
  · exact (dif_add ..).trans (congrArg₂ _ (wheel_anti a) (wheel_anti b))

theorem osc_dif (a : Germ P) (i : Ix) : osc (dif i a) = dif i (osc a) := by
  refine project ?_ (dif i (anti a)) ?_
  · rw [← dif_sub]
    exact (slow_avg a).dif i
  · exact (dif_comm ..).trans (congrArg _ (wheel_anti a))

theorem osc_scale (ha : Slow a) (b : Germ P) : osc (a*b) = a * osc b := by
  refine project ?_ (a * anti b) ?_
  · rw [← mul_sub]
    exact ha.mul (slow_avg b)
  · rw [← wheel_anti b]
    unfold Slow wheel at ha
    rw [wheel, dif_mul, ha, zero_mul, zero_add]

private def endo : Germ P →+ Germ P := AddMonoidHom.mk' osc osc_add

@[simp] theorem osc_zero : osc (0 : Germ P) = 0 := map_zero endo
theorem osc_neg (a : Germ P) : osc (-a) = -osc a := map_neg endo a
theorem osc_sub (a b : Germ P) : osc (a-b) = osc a - osc b := map_sub endo a b

theorem Slow.osc_null (ha : Slow a) : osc a = 0 := by
  rw [← @osc_zero P, osc, osc, ha, wheel, dif_zero]

theorem anti_wheel (a : Germ P) : anti (wheel a) = osc a := by
  rw [anti, osc_wheel]; rfl

theorem osc_eq (a : Germ P) : osc a = a - avg a := by simp [avg]

theorem Slow.avg_eq (ha : Slow a) : avg a = a := by rw [avg, ha.osc_null, sub_zero]

@[simp] theorem avg_wheel (a : Germ P) : avg (wheel a) = 0 := by simp [avg]

theorem avg_scale (ha : Slow a) (b : Germ P) : avg (a*b) = a * avg b := by
  rw [avg, osc_scale ha, avg, mul_sub]

theorem avg_scale' (a : Germ P) (hb : Slow b) : avg (a*b) = avg a * b := by
  rw [mul_comm, avg_scale hb, mul_comm]

theorem avg_dif (a : Germ P) (i : Ix) : avg (dif i a) = dif i (avg a) := by
  rw [avg, avg, osc_dif, dif_sub]

theorem avg_dx (a : Germ P) (i : Fin 4) : avg (dx i a) = dx i (avg a) := avg_dif ..

@[simp] theorem osc_avg (a : Germ P) : osc (avg a) = 0 := (slow_avg a).osc_null
@[simp] theorem avg_osc (a : Germ P) : avg (osc a) = 0 := by rw [← wheel_anti, avg_wheel]
@[simp] theorem avg_avg (a : Germ P) : avg (avg a) = avg a := (slow_avg a).avg_eq

theorem avg_add (a b : Germ P) : avg (a+b) = avg a + avg b := by
  simp [avg, osc_add, add_sub_add_comm]

private def endo₂ : Germ P →+ Germ P := AddMonoidHom.mk' avg avg_add

@[simp] theorem avg_zero : avg (0 : Germ P) = 0 := map_zero endo₂
theorem avg_neg (a : Germ P) : avg (-a) = -avg a := map_neg endo₂ a
theorem avg_sub (a b : Germ P) : avg (a-b) = avg a - avg b := map_sub endo₂ a b
theorem avg_sum {I : Type} (s : Finset I) (f : I → Germ P) :
    avg (∑ i ∈ s, f i) = ∑ i ∈ s, avg (f i) := map_sum endo₂ _ _

variable {S : ℋ (Set Base)}

theorem Off.osc (h : Off S a) : Off S (osc a) := by
  apply prim_off
  apply (rep_dif _ _).off
  evt [h]
  rintro ⟨y, t⟩ hy hs
  exact no_spin (fun t u => (h (y, t) hy hs).trans (h (y, u) hy hs).symm) t

theorem Off.avg (h : Off S a) : Off S (avg a) := h.sub h.osc
theorem Off.anti (h : Off S a) : Off S (anti a) := prim_off h.osc

theorem osc_still (a : Germ P) : Off P.still (osc a) := prim_off (wheel_still a)
theorem anti_still (a : Germ P) : Off P.still (anti a) := prim_off (osc_still a)

/-! Estimates, preserving the family order and split order — in fact
`osc` and `anti` capture pure tail terms. -/

private theorem prim_edge {a : B.R} {p m : ℝ} (h : Edge B a.rep p m G) :
    Edge B (prim a).rep p m G := by
  refine Edge.congr ?_ (prim_rep a)
  exact fun x hx => Cyc.sym_prim (fun t => h (x.1, t) hx) x.2

private theorem prim_wisp {a : B.R} {p m : ℝ} (h : Wisp B a.rep p m G) :
    Wisp B (prim a).rep p m G :=
  ⟨prim_edge h.edge, prim_off (S := B.low) h.low, (prim a).fine.rigid⟩

end Germ
open Pinned.Germ Filter.Germ

namespace Bill
variable {a : B.R} {p m r : ℝ} (h : Bill G a p m r)
include h

@[est] theorem osc : Bill G (osc a) p m m :=
  (prim_wisp h.circle).over

@[est] theorem avg : Bill G (avg a) p m r := by
  have t := (h.tail.pd (.inr ())).congr (rep_dif (.inr ()) a)
  simp only [Book.charge, sub_zero] at t
  exact h.sub ⟨prim_edge t, h.osc.split⟩

@[est] theorem anti : Bill G (anti a) p m m :=
  (prim_wisp (prim_wisp h.circle)).over

end Bill

/-! ## Slow profiles -/

variable {p m : ℝ}
variable {I : Type} [Fintype I]

namespace Germ
variable {a : Germ P} {f : ℋ (Base → ℂ)}

theorem Slow.rep (ha : Slow a) :
    Ev (∀ y ∈ P.dom, ∀ s t, a.rep (y, s) = a.rep (y, t)) := by
  have h := a.rep_der
  rw [ha] at h
  evt [h, @rep_zero P] with h z
  intro y hy
  exact is_const_of_deriv_eq_zero (fun t => (h y hy t).differentiableAt)
    (fun t => (h y hy t).deriv.trans (z _ hy))

theorem Slow.holds (ha : Slow a) :
    a.Holds (fun y => a.rep (y.1, 0)) :=
  ha.rep.mono fun h _ hx => h _ hx _ _

theorem Holds.slow (h : a.Holds (f ∘ Prod.fst)) : Slow a := by
  exact (h.dif _).eq (rep_zero.congr (Ev.all fun _ _ => (no_spin (fun _ _ => rfl) _).symm))

theorem Reads.slow {f : ℋ (Base → ℝ)} (h : a.Reads (f ∘ Prod.fst)) : Slow a :=
  h.holds.slow (f := fun y => Complex.ofReal (f y))

end Germ

namespace Ink.Line
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Base → E)}
  (h : Line B (f ∘ Prod.fst) p m G)
include h

theorem base_diff : Ev (∀ y ∈ B.core, DifferentiableAt ℝ f y) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  evt [(h.uc (y := (y, 0)) hy).diff le_top] with k
  exact k.comp (f := fun y => (y, 0)) y (differentiableAt_id.prodMk (differentiableAt_const _))

theorem base_der (L : E →L[ℝ] ℂ) {a : B.R} (e : a.Holds (fun x => L (f x.1))) (i) :
    (dif (.inl i) a).Holds (fun x => L (StableAttractors.pd i f x.1)) := by
  refine (e.dif _).congr ?_
  evt [h.base_diff] with k
  intro x hx
  exact pd_of _ (L.hasFDerivAt.comp _ ((k _ hx).hasFDerivAt.comp x hasFDerivAt_fst))

end Ink.Line

namespace Engine
variable {B : Engine}

private def matrix : (I → I → ℂ) →L[ℝ] (I → ℂ) →L[ℝ] (I → ℂ) :=
  ((Matrix.mulVecBilin ℝ ℝ).comp (Matrix.ofLinearEquiv ℝ).toLinearMap).toContinuousBilinearMap

/-- Lift transport: to apply `Band.Transport` we remove the circle,
assembling the entries of the slow matrix and vector to single
CLM-valued and vector-valued functions. The traces are on the launch
diagonal. -/
theorem evolve
    {b : ℋ (Base → X 4)} {v : Fin 4 → B.R}
    {a : I → I → B.R} {f : I → B.R} {d : ℋ (I → X 4 → ℂ)}
    (h : B.Transport G m b B.dark)
    (hm : 0 ≤ m)
    (hv : ∀ i, (v i).Reads fun y => b y.1 i)
    (ha : ∀ i j, Slow (a i j)) (hA : ∀ i j, Bill ordinary (a i j) 0 (m-1) 0)
    (hf : ∀ i, Slow (f i)) (hF : ∀ i, Bill G (f i) p (m-1) 0)
    (hd : ∀ i, B.Data G (B.ε p) (d i))
    (hz : ∀ i, Ev (EqOn (d i) 0 (B.diag ∩ start ⁻¹' B.dark))) :
    ∃ z : I → B.R,
      (∀ i, Slow (z i)) ∧ (∀ i, Bill G (z i) p m 0) ∧
      (∀ i, (∑ j, v j * dx j (z i)) + (∑ n, a i n * z n) = f i) ∧
      (∀ i, B.Trace (z i) (d i)) ∧
      ((∀ i, Off B.dark (f i)) → ∀ i, Off B.dark (z i)) := by
  let A : ℋ (Base → I → I → ℂ) := fun y i j => (a i j).rep (y, 0)
  let F : ℋ (Base → I → ℂ) := fun y i => (f i).rep (y, 0)
  have e i j : (a i j).Holds (fun y => A y.1 i j) := (ha i j).holds
  have u i : (f i).Holds (fun y => F y.1 i) := (hf i).holds
  have ca : Line B.toBook (fun y i j => (a i j).rep y) 0 (m-1) :=
    .pi fun i => .pi fun j => (hA i j).split
  have c : B.Split ordinary 1 (m-1) (matrix ∘ A) := by
    simpa only [Book.ε_zero] using! (ca.clm matrix).restrict
  have fs : Line B.toBook (fun y i => (f i).rep y) p (m-1) G := .pi fun i => (hF i).split
  have hd' : Ev (EqOn (fun x i => d i x) 0 (B.diag ∩ start ⁻¹' B.dark)) := by
    have hd' : Ev (∀ i, EqOn (d i) 0 (B.diag ∩ start ⁻¹' B.dark)) := eventually_all.mpr hz
    exact hd'.mono fun h _ hx => funext fun i => h i hx
  obtain ⟨w, cw, op, diag, van⟩ :=
    h _ _ _ F _ c fs.restrict (fun x hx => .pi fun i => hd i x hx) hd'
  -- Lift back up to the algebra.
  have k := of_split cw
  let wi i := k.apply i
  let z i := wrap (wi i).fine
  have lift i : (z i).Holds (fun y => w y.1 i) := wrap_eq _
  refine ⟨z, fun i => (lift i).slow (f := fun y => w y i),
    fun i => (wi i).bill_aux ((wi i).edge hm) (lift i), ?_, ?_, ?_⟩
  · intro i
    have hder (j : Fin 4) : (dx j (z i)).Holds (fun y => pd (.inr j) w y.1 i) := by
      exact k.base_der (.proj i) (lift i) _
    symm
    apply (u i).eq
    let lhs := (Holds.sum (fun j => (hv j).holds.mul (hder j)) Finset.univ).add
      (Holds.sum (fun j => (e i j).mul (lift j)) Finset.univ)
    apply lhs.congr
    evt [op]
    intro x hx
    rw [← op hx, Band.drift, Pi.add_apply, Finset.sum_apply]
    rfl
  · intro i
    evt [lift i, diag] with l d
    exact fun x hx t => (l _ hx).trans (congrFun (d hx) i)
  · intro hi i
    have he : Ev (EqOn F 0 (B.core ∩ B.dark)) := by
      have hh : Ev (∀ i, ∀ x ∈ B.page.area, x.1 ∈ B.dark → (f i).rep x = 0) :=
        eventually_all.mpr hi
      exact hh.mono fun h y hy => funext fun j => h j (y, 0) hy.1 hy.2
    exact (lift i).off ((van he).mono fun e x hx hy => congrFun (e ⟨hx, hy⟩) i)

/-! ## Launch traces -/

namespace Trace
variable {f g : ℋ (X 4 → ℂ)} {a b : B.R}

theorem congr (h : B.Trace a f) (e : Ev (EqOn f g B.diag)) : B.Trace a g := by
  evt [h, e]
  exact fun x hx t => (h x hx t).trans (e hx)

theorem zero : B.Trace 0 (fun _ => 0) :=
  rep_zero.mono fun h _ hx _ => h _ hx

theorem ofOff {S : ℋ (Set Base)} (ha : Off S a) (hs : Ev (B.diag ⊆ start ⁻¹' S)) :
    B.Trace a (fun _ => 0) := by
  evt [ha, hs]
  exact fun x hx t => ha _ hx (hs hx)

theorem add (ha : B.Trace a f) (hb : B.Trace b g) :
    B.Trace (a+b) (fun x => f x + g x) := by
  evt [ha, hb, rep_add a b] with ha hb h
  intro x hx t
  rw [h _ hx, ha x hx, hb x hx]

theorem sub (ha : B.Trace a f) (hb : B.Trace b g) :
    B.Trace (a-b) (fun x => f x - g x) := by
  evt [ha, hb, rep_sub a b] with ha hb h
  intro x hx t
  rw [h _ hx, ha x hx, hb x hx]

theorem mul (ha : B.Trace a f) (hb : B.Trace b g) :
    B.Trace (a*b) (fun x => f x * g x) := by
  evt [ha, hb, rep_mul a b] with ha hb h
  intro x hx t
  rw [h _ hx, ha x hx, hb x hx]

theorem cc (ha : B.Trace a f) : B.Trace (cc a) (fun x => star (f x)) := by
  evt [ha, rep_cc a] with ha h
  intro x hx t
  rw [h _ hx, ha x hx]; rfl

end Trace

end Engine

/-! ## For the WKB recursions -/

namespace Gear
variable (B : Gear)

/-- Common hypothesis and two choices (the reference matrix,
the strictly positive smallness exponent). -/
class Sound where
  principal : X 4 → Mat 4
  δ : ℝ
  stock : B.Stock
  geom : ∃ area, B.ride.Geometry B.K principal B.r B.level area
  a₀ (i j) : (B.a₀ i j).Reads ((fun y : Base => principal y.2 i j) ∘ Prod.fst)
  old : B.old.Reads (B.ψ ∘ Prod.fst)
  φ (i) : (B.φ i).Reads ((fun y : Base => pd i B.Φ y.2) ∘ Prod.fst)
  cost (i) : Bill B.G (B.φ i) 0 (-B.wt i) (-B.wt i)
  burst : B.r.Fast B.K
  a_symm (i j) : B.a i j = B.a j i
  rate : δ ∈ Ioc 0 (1/8)
  small : B.G.Dom B.r.b (B.ε δ)

export Sound (principal δ stock geom burst a_symm rate small)

theorem sound {L k area} (h : B.Floor L k area) (s : B.Stock) (g : B.Reference) :
    Nonempty B.Sound := by
  obtain ⟨M, _, geom, ma⟩ := g
  obtain ⟨c, hc, hw⟩ := Scale.not_lo_iff.mp h.burst.wave
  let d := min (-c) (1/8)
  have s₀ : B.G.Dom B.r.b (B.ε (-c)) := by simpa only [Book.ε, neg_neg] using hw.dom
  exact ⟨M, d, s, ⟨_, geom⟩, ma, h.old, h.dphi, h.cost, h.burst, h.symm,
    ⟨lt_min (neg_pos.mpr hc) (by norm_num), min_le_right ..⟩,
    s₀.trans (Book.ε_dom (min_le_left ..))⟩

variable [B.Sound]

/-! Register the stock bounds for automated use via `cash`.
The wrappers are convenient here: some estimates (especially
of reference transport coefficients) need the ordinary gauge;
others will use such bound in another gauge. We can state the
rules parametrically. Priority 1100 to recognize certain
expressions (e.g. wheel derivative of a specific coefficient)
before applying general rules. -/

@[est] theorem bill_a (i j) :
    Bill G (B.a i j) 0 (B.level+3) (max (B.wt i+B.wt j-1) 0) := by
  have h := (B.stock.a i j).raise
  rw [min_eq_right (by ledger)] at h
  exact h.ordinary

@[est 1100] theorem bill_near (i j) :
    Bill G (B.a i j - B.a₀ i j) (1/8) (B.level+3) 0 :=
  (B.stock.near i j).ordinary

@[est] theorem bill_a₀ (i j) : Bill G (B.a₀ i j) 0 (B.level+3) 0 := by
  rw [← sub_sub_cancel (B.a i j) (B.a₀ i j)]
  cash

@[est] theorem bill_b : Bill B.G B.b B.δ (B.level+100) 0 :=
  .const (B.small.clm Complex.ofRealCLM)

@[est] theorem bill_φ (i) : Bill B.G (B.φ i) 0 (-B.wt i) (-B.wt i) := Sound.cost i

@[est 1100] theorem bill_tick (i j) :
    Bill G (wheel (B.a i j)) (1+1/8) (B.level+3) (B.level+3) :=
  (B.stock.tick i j).ordinary

@[est] theorem bill_drift (i n m) :
    Bill G (B.drift i n m) 0 (B.level+2) 0 :=
  (B.stock.drift i n m).ordinary

@[est 1100] theorem bill_tickDrift (i n m) :
    Bill G (wheel (B.drift i n m)) (1/8) (B.level+2) 0 :=
  (B.stock.tickDrift i n m).ordinary

@[est] theorem bill_mass (n m) :
    Bill G (B.charge0 n m) 0 (B.level+1) 0 :=
  (B.stock.mass n m).ordinary

@[est] theorem bill_hum (n) :
    Bill G (B.hum n) (1/8) (B.level+3) (B.level+3) :=
  (B.stock.hum n).ordinary

@[est] theorem bill_β (m) :
    Bill G (B.β m) 0 (-2) (-2) :=
  (B.stock.β m).ordinary

@[est 1100] theorem bill_tickβ (m) :
    Bill G (wheel (B.β m)) 1 (-2) (-2) :=
  (B.stock.tickβ m).ordinary

@[est 1100] theorem bill_shift (n) :
    Bill G (B.op B.hum n) (1/8) B.level B.level :=
  (B.stock.shift n).ordinary

@[est] theorem bill_defect :
    Bill G B.defect 1 (-1) (-1) :=
  B.stock.defect.ordinary

@[est] theorem bill_key :
    Bill G B.key 0 1 1 :=
  B.stock.key.ordinary

@[est] theorem slow_a₀ (i j) : Slow (B.a₀ i j) :=
  (Sound.a₀ (B := B) i j).slow
@[est] theorem slow_old : Slow B.old := (Sound.old (B := B)).slow
@[est] theorem slow_key : Slow B.key := B.stock.slow
@[est] theorem slow_φ (i) : Slow (B.φ i) := (Sound.φ (B := B) i).slow

theorem key_turns {z : B.R} (h : Off B.still z) :
    B.key * B.gap * z = z := by
  have e := h.either B.stock.turns
  rw [mul_comm, sub_mul, one_mul] at e
  exact sub_eq_zero.mp e

/-! ### The reference phase and launch multiplier -/

private theorem split :
    Line B.toBook (B.ψ ∘ Prod.fst) 0 (B.level+2) := by
  apply of_split
  obtain ⟨_, g⟩ := B.geom
  simpa only [Book.ε_zero] using! g.split

@[est] theorem bill_old : Bill G B.old 0 (B.level+2) 0 := by
  exact (B.split.bill₀ (by ledger) Sound.old).ordinary

@[est] theorem slow_velocity (i) : Slow (B.velocity i) := by unfold velocity; cash
@[est] theorem slow_gap : Slow B.gap := by unfold gap; cash

@[est] theorem bill_velocity (i) : Bill G (B.velocity i) 0 (B.level+1) 0 := by
  unfold velocity
  cash

theorem oldpd (i) :
    (dif (.inl i) B.old).Reads (pd i B.ψ ∘ Prod.fst) := by
  exact B.split.base_der Complex.ofRealCLM Sound.old i

theorem bend (i) :
    (B.velocity i).Reads (fun y => B.ride.bend B.principal y.1 i) := by
  exact Reads.two.mul (Reads.sum fun j => (Sound.a₀ i j).mul (B.oldpd (.inr j)))

theorem null :
    (∑ i, ∑ j, B.a₀ i j * dx i B.old * dx j B.old) = 0 := by
  refine Reads.eq ?_ Reads.zero
  refine (Reads.sum (fun i => Reads.sum (fun j =>
    ((Sound.a₀ i j).mul (B.oldpd (.inr i))).mul (B.oldpd (.inr j))))).congr ?_
  obtain ⟨_, g⟩ := B.geom
  exact g.null.mono fun h _ hx => h _ hx

theorem plane : B.Trace B.old (fun x => Complex.ofReal (B.r.p ⬝ᵥ x)) := by
  obtain ⟨_, g⟩ := B.geom
  evt [(Sound.old (B := B)).holds, g.plane] with o h
  exact fun _ hx _ => (o _ hx).trans (congrArg Complex.ofReal (h _ hx))

/-- The uncorrected leading boundary multiplier. -/
@[expose] def lock := ds B.old + B.velocity 0

@[est] theorem bill_lock : Bill G B.lock 0 (B.level+1) 0 := by
  unfold lock
  cash

private def launch : X 4 →L[ℝ] Base :=
  (ContinuousLinearMap.proj 0).prod (.id ℝ _)

private theorem normal {ψ : Base → ℝ} {x p : X 4}
    (h : (fun x => ψ (start x)) =ᶠ[𝓝 x] (fun x => p ⬝ᵥ x))
    (hd : DifferentiableAt ℝ ψ (start x)) :
    pd (.inl ()) ψ (start x) = p 0 - pd (.inr 0) ψ (start x) := by
  let f := dotCLM _ p
  have e := (hd.hasFDerivAt.comp x launch.hasFDerivAt).unique
    (f.hasFDerivAt.congr_of_eventuallyEq h)
  have hf : f (axis (X 4) 0) = p 0 := by
    change p ⬝ᵥ Pi.single 0 1 = _
    simp
  rw [eq_sub_iff_add_eq, pd, pd, ← map_add, ← hf, ← e, ContinuousLinearMap.comp_apply]
  congr 1
  change ((1, 0) : Base) + (0, axis (X 4) 0) = ((Pi.single 0 1 : X 4) 0, axis (X 4) 0)
  simp

/-- Launch multiplier from the geometry, with the `i` factor. -/
def door [Cur] : X 4 → ℂ := fun x =>
  Complex.I * B.ride.door B.principal B.r x

/-- On the diagonal, differentiate the exact plane condition to
identify the multiplier. -/
theorem opened : B.Trace (ι * B.lock) B.door := by
  obtain ⟨_, g⟩ := B.geom
  have h := (rep_c Complex.I).mul ((B.oldpd (.inl ())).add (B.bend 0))
  have hd := B.split.base_diff
  evt [h, hd, g.plane, B.valid.core] with h hd p o
  intro x hx t
  have op := o.preimage launch.continuous
  have h₀ : pd (.inl ()) B.ψ (start x) = B.r.p 0 - B.ride.dψ (start x) 0 :=
    normal ((op.eventually_mem hx).mono p) (hd _ hx)
  rw [door, Ride.door, ← h₀]
  exact h _ hx

theorem traced (a : B.R) :
    B.Trace a (fun x => a.rep (start x, 0)) := by
  evt [a.fine.rigid, B.stock.diag] with h d
  intro x hx t
  simpa using h _ hx 0 t (.inr (d hx))

/-- Estimate data on the diagonal; there we have room, so can work
without radius losses. -/
theorem trace_bill {a : B.R} {f : ℋ (X 4 → ℂ)}
    (h : Bill G a p m 0) (htr : B.Trace a f) :
    B.Data G (B.ε p) f := by
  intro x hx
  let y : ℋ Point := (start x, 0)
  have hy : Ev (y ∈ B.page.area) := hx
  suffices G.Sym ⊤ a.rep y 1 (B.ε p) by
    have hf : G.Fits ⊤ (fun x => (start x, (0 : ℝ))) x 1 1 :=
      (Gauge.Fits.id.drift_one.clm (launch.prod (0 : X 4 →L[ℝ] ℝ))).fits_one
    apply (this.comp (x := x) (f := fun x => (start x, (0 : ℝ))) hf).congr
    evt [htr, B.valid.core, hx] with htr o hx
    exact ((o.preimage launch.continuous).eventually_mem hx).mono fun x hx =>
      (htr x hx 0).symm
  by_cases hl : Ev (y.1 ∈ B.low)
  · exact h.split.low hy hl
  have ht : Ev (y.1 ∈ B.tail) := hy.and (Ev.not_iff.mpr hl)
  have th := h.tail y ht
  simp only [size₀] at th
  obtain ⟨_, g⟩ := B.geom
  obtain ⟨c, hc, rm⟩ := g.room
  refine th.cost (fun i => Gauge.Dom.trans ?_ (Gauge.Dom.const (c ^ (-B.charge i))))
  apply Gauge.Dom.of_le
  evt [rm, ht]
  have lo : c ≤ B.rad y.1 := rm _ ht
  rw [Book.cost, Real.norm_of_nonneg (Real.rpow_nonneg (hc.le.trans lo) _)]
  exact (Real.rpow_le_rpow_of_nonpos hc lo (neg_nonpos.mpr (Book.charge_mem i).1)).trans
    (le_abs_self _)

private theorem gap_door : ∃ c > 0, Ev (∀ x ∈ B.diag, c ≤ ‖B.door x‖) := by
  obtain ⟨_, g⟩ := B.geom
  obtain ⟨c, hc, lo⟩ := g.door
  exact ⟨c, hc, by simpa [door] using! lo⟩

theorem door_ne : Ev (∀ x ∈ B.diag, B.door x ≠ 0) := by
  obtain ⟨c, hc, lo⟩ := B.gap_door
  exact lo.mono fun h _ hx => norm_pos_iff.mp (hc.trans_le (h _ hx))

theorem door_data {f : ℋ (X 4 → ℂ)} (h : B.Data G (B.ε p) f) :
    B.Data G (B.ε p) (fun x => f x / B.door x) := by
  have tr : B.Data G (B.ε 0) B.door :=
    B.trace_bill (m := 0) (by cash) B.opened
  intro x hx
  have td := tr x hx
  simp only [Book.ε_zero] at td
  have hn : Ev (B.door x ≠ 0) := (B.door_ne.and hx).mono fun ⟨h, hx⟩ => h _ hx
  have dom : G.Dom (1 : ℋ ℝ) ‖B.door x‖ := by
    obtain ⟨c, hc, lo⟩ := B.gap_door
    apply Gauge.Dom.of_const (C := c⁻¹)
    evt [lo, hx]
    rw [norm_one, abs_norm, one_le_inv_mul₀ hc]
    exact lo _ hx
  simpa only [div_one] using (h x hx).div td dom hn

/-! ### Two uses of transport in WKB -/

open Engine

/-- For phase corrections; transport with zero launch data. -/
theorem roll {f : B.R} (hf : Slow f) (h : Bill B.G f p B.level 0) :
    ∃ g, Slow g ∧ Bill B.G g p (B.level+1) 0 ∧
      (∑ i, B.velocity i * dx i g) = f ∧ B.Trace g (fun _ => 0) := by
  obtain ⟨_, geom⟩ := B.geom
  obtain ⟨z, s, t, e, w, _⟩ := evolve (I := Unit) (f := fun _ => f)
    (a := fun _ _ => 0) (d := fun _ _ => 0) geom.phase
    (by ledger) B.bend (fun _ _ => .zero) (fun _ _ => .zero)
    (fun _ => hf) (fun _ => h.mono le_rfl (by ledger) le_rfl)
    (fun _ _ _ => .zero) (fun _ => Ev.all fun _ => rfl)
  exact ⟨_, s (), t (), by simpa using e (), w ()⟩

/-- For amplitude corrections. Solve for the slow forcing `avg f` and
prescribe the trace after multiplication by the boundary multiplier. -/
theorem carrier
    {M : I → I → B.R} {f : I → B.R} {d : ℋ (I → X 4 → ℂ)}
    (hM : ∀ i j, Slow (M i j)) (hMo : ∀ i j, Bill ordinary (M i j) 0 (B.level-1) 0)
    (hf : ∀ i, Bill B.G (f i) p (B.level-1) 0)
    (hd : ∀ i, B.Data B.G (B.ε p) (d i))
    (hz : ∀ i, Off B.dark (f i)) (hw : ∀ i, Ev (EqOn (d i) 0 (B.diag ∩ start ⁻¹' B.dark))) :
    ∃ z : I → B.R, (∀ i, Slow (z i)) ∧ (∀ i, Bill B.G (z i) p B.level 0) ∧
      (∀ i, Off B.dark (z i)) ∧
      (∀ i, ι * ((∑ j, B.velocity j * dx j (z i)) + (∑ n, M i n * z n)) = avg (f i)) ∧
      (∀ i, B.Trace (ι * B.lock * z i) (d i)) := by
  obtain ⟨_, geom⟩ := B.geom
  let a : ℋ (I → X 4 → ℂ) := fun i x => d i x / B.door x
  have ha (i) : Ev (EqOn (a i) 0 (B.diag ∩ start ⁻¹' B.dark)) := by
    evt [hw i] with e
    intro x hx
    simp [a, e hx]
  obtain ⟨z, s, t, e, w, off⟩ := evolve (f := fun i => -ι * avg (f i)) (d := a) (p := p)
    geom.amplitude (by ledger) B.bend hM hMo (fun i => by cash) (fun i => by cash)
    (fun i => B.door_data (hd i)) ha
  refine ⟨z, s, t, off (fun i => (hz i).avg.mul_left _), ?_, ?_⟩
  · intro i
    rw [e, ← mul_assoc]; simp
  · intro i
    apply (B.opened.mul (w i)).congr
    evt [B.door_ne] with k
    exact fun _ hx => mul_div_cancel₀ _ (k _ hx)

end Gear

/-! ## Basic algebra with the fast derivative -/

namespace Engine
variable (B : Engine) (i : Fin 4) (x y : B.R)

theorem D_add : B.D i (x+y) = B.D i x + B.D i y := by
  simp only [D, dx, wheel, dif_add, mul_add]; abel

theorem D_mul : B.D i (x*y) = B.D i x * y + x * B.D i y := by
  simp only [D, dx, wheel, dif_mul]; ring

private def dir : B.R →+ B.R := AddMonoidHom.mk' (B.D i) (B.D_add i)

theorem D_zero : B.D i 0 = 0 := map_zero (B.dir i)
theorem D_neg : B.D i (-x) = -B.D i x := map_neg (B.dir i) _
theorem D_sub : B.D i (x-y) = B.D i x - B.D i y := map_sub (B.dir i) _ _
theorem D_sum {ι : Type} (s : Finset ι) (f : ι → B.R) :
    B.D i (∑ j ∈ s, f j) = ∑ j ∈ s, B.D i (f j) := map_sum (B.dir i) _ _

theorem D_slow {x : B.R} (hx : Slow x) : B.D i x = dx i x := by
  rw [D, hx, mul_zero, add_zero]

theorem D_c (z : ℋ ℂ) : B.D i (c z) = 0 := by simp [D, wheel, dx]

variable (p : B.R) (z w : B.Vec)

theorem wave_add : B.wave (z+w) = B.wave z + B.wave w := by
  funext n
  simp only [wave, Pi.add_apply, D_add, mul_add, Finset.sum_add_distrib]
  abel

theorem driftOp_add : B.driftOp p (z+w) = B.driftOp p z + B.driftOp p w := by
  funext n
  simp only [driftOp, Pi.add_apply, D_add, mul_add, Finset.sum_add_distrib]
  abel

theorem W_add : B.W p (z+w) = B.W p z + B.W p w := by
  funext n
  simp only [W, wave_add, driftOp_add, Pi.add_apply, mul_add]
  abel

theorem edge_add : B.edge p (z+w) = B.edge p z + B.edge p w := by
  funext n
  simp only [edge, Pi.add_apply, ds, dif_add, D_add, mul_add, Finset.sum_add_distrib]
  abel

private def mapW : B.Vec →+ B.Vec := AddMonoidHom.mk' _ (B.W_add p)

theorem W_zero : B.W p 0 = 0 := map_zero (B.mapW p)
theorem W_sub : B.W p (z-w) = B.W p z - B.W p w := map_sub (B.mapW p) z w

private def mapedge : B.Vec →+ B.Vec := AddMonoidHom.mk' _ (B.edge_add p)

theorem edge_zero : B.edge p 0 = 0 := map_zero (B.mapedge p)
theorem edge_sub : B.edge p (z-w) = B.edge p z - B.edge p w := map_sub (B.mapedge p) z w

end Engine

namespace Gear
open Engine
variable (B : Gear) [B.Sound] (i : Fin 4) (x : B.R)

theorem avg_D : avg (B.D i x) = dx i (avg x) := by
  rw [D, avg_add, avg_dx, avg_scale (by cash), avg_wheel, mul_zero, add_zero]

theorem wheel_D : wheel (B.D i x) = B.D i (wheel x) := by
  have h : dif (.inr ()) (B.k * B.φ i) = 0 := B.slow_k.mul (B.slow_φ i)
  rw [wheel, D, dif_add, dif_mul, h, zero_mul, zero_add, dx, dif_comm]
  rfl

theorem cc_D : cc (B.D i x) = B.D i (cc x) := by
  have e := (Sound.φ (B := B) i).real
  rw [D, D, cc_add, cc_mul, cc_mul, e, Book.cc_k]
  simp only [dx, wheel, dif_cc]

theorem open_dark : Ev (IsOpen B.dark) := B.geom.choose_spec.dark

theorem D_off {x : B.R} (hx : Off B.dark x) : Off B.dark (B.D i x) :=
  (hx.dif B.open_dark _).add ((hx.dif B.open_dark _).mul_left _)

attribute [local estimate a] Off
attribute [local est] Off.add Off.sum Off.mul_left D_off Off.dif

variable (p : B.R) {z : B.Vec} (hz : ∀ n, Off B.dark (z n))
include hz

@[local est]
theorem wave_off (n) : Off B.dark (B.wave z n) := by unfold wave; est_core

theorem W_off (n) : Off B.dark (B.W p z n) := by
  unfold W driftOp
  est_core

theorem edge_off (n) : Off B.dark (B.edge p z n) := by
  unfold edge ds
  est_core
  exact B.open_dark

end Gear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
