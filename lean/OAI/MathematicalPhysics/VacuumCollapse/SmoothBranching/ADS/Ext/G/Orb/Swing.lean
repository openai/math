module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Swing estimates

For the stationary photon normalization in the exterior. When using
the arc calculus, in addition to widths we'll need two derivatives
specially controlled (roughly in a latitude-amplitude dilation
direction). Here we build the basic calculus: an estimate on an arc,
consisting of a price and improved prices (according to the
`Tempo`) on the derivatives at zero of order one and two.

* `Swing.bind`: analytic composition via the second order chain rule
* `Swing.limit`: stability under pointwise convergence (arc limit,
  and Taylor to see convergence of derivatives too)
* `Swing.Family`: a second, analytic, parameter varying on the unit
  disc. We can differentiate and take differences in it for free by
  Schwarz estimates, applied also to the arc derivatives.
* `Swing.integrate`: finite measure, also allows a weight estimated
  by the caller
* Tactic `swing` for propagation through expressions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

/-- Improvements in price for first and second derivative. -/
structure Tempo where
  one : ℝ
  two : ℝ
  le : two ≤ one + one

instance : Zero Tempo := ⟨⟨0, 0, by norm_num⟩⟩

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-- First derivative at zero in direction 1. -/
def d1 (f : K → A) : A := difZ f 0 1

/-- Second derivative at zero in direction 1. -/
def d2 (f : K → A) : A := d1 (fun i => difZ f i 1)

structure Swing (k : Tempo) (p : ℝ) (f : K → A) : Prop where
  arc : Arc f
  bound : ∀ i ∈ delta, Price p (f i)
  one : Price (p + k.one) (d1 f)
  two : Price (p + k.two) (d2 f)

namespace Swing
variable {k l : Tempo} {p q r : ℝ} {f g : K → A}

omit [Cart A] in
theorem front (h : Swing k p f) : Price p (f 0) := h.bound _ zero_mem_delta

omit [Cart A] in
theorem mono (h : Swing k p f) (le : q ≤ p) : Swing k q f :=
  ⟨h.arc, fun _ i => (h.bound _ i).mono le, h.one.mono (by price [le]), h.two.mono (by price [le])⟩

omit [Cart A] in
theorem slow (h : Swing k p f) (o : l.one ≤ k.one) (t : l.two ≤ k.two) : Swing l p f :=
  ⟨h.arc, h.bound, h.one.mono (by price [o]), h.two.mono (by price [t])⟩

theorem congr (h : Swing k p f) (e : EqOn f g delta) : Swing k p g := by
  have d := iterZ_congr (e.eventuallyEq_of_mem (WideZ.delta.near zero_mem_delta))
  have a : d1 f = d1 g := d 1 (fun _ => 1)
  have b : d2 f = d2 g := d 2 (fun _ => 1)
  exact ⟨h.arc.congr e, fun i u => e u ▸ h.bound i u, a ▸ h.one, b ▸ h.two⟩

variable [ArcTheory]

private theorem derivative_arc (a : Arc f) : Arc (fun t => difZ f t 1) :=
  (a.hol.hol_difZ_const .delta 1) .id (fun _ i => i)

private theorem derivative_bound (a : Arc f) (b : ∀ i ∈ delta, Price p (f i)) :
    ∀ i ∈ delta, Price p (difZ f i 1) := by
  have h := a.hol
  rw [delta_eq_disc] at *
  intro i hi
  simpa only [add_zero, sub_zero] using h.price_difZ_disc b hi (Price.one (A := K))

theorem rest (a : Arc f) (b : ∀ i ∈ delta, Price p (f i)) : Swing 0 p f :=
  ⟨a, b, (derivative_bound a b _ zero_mem_delta).mono (add_zero p).le,
    (derivative_bound (derivative_arc a) (derivative_bound a b) _ zero_mem_delta).mono
      (add_zero p).le⟩

theorem first (a : Arc f) (b : ∀ i ∈ delta, Price p (f i)) (d : Price (p + k.one) (d1 f))
    (e : k.two ≤ 0) : Swing k p f :=
  ⟨a, b, d, (rest a b).two.mono (add_le_add_right e p)⟩

theorem germ (h : Swing k p f) : HolAt f 0 := h.arc.atZ zero_mem_delta

theorem moves (h : Swing k p f) (i : K) (hi : i ∈ delta) : High p (f i - f 0) :=
  h.arc.high_sub_zero (fun _ i => (h.bound _ i).sub h.front) hi

theorem maps (h : Swing k p f) : MapsTo f delta (disc p (f 0)) := fun i hi => h.moves i hi

omit [ArcTheory] in
theorem const {x : A} (h : Price p x) : Swing k p (fun _ => x) := by
  refine ⟨.const _, fun _ _ => h, ?_, ?_⟩ <;> simp [d1, d2]

omit [ArcTheory] in
theorem zero : Swing k p (fun _ => (0 : A)) := const .zero

theorem pair {F : K → B} (h : Swing k p f) (u : Swing k p F) : Swing k p (fun i => (f i, F i)) := by
  have a : d1 (fun i => (f i, F i)) = (d1 f, d1 F) := h.germ.iterZ_pair u.germ 1 (fun _ => 1)
  have b : d2 (fun i => (f i, F i)) = (d2 f, d2 F) := h.germ.iterZ_pair u.germ 2 (fun _ => 1)
  exact ⟨h.arc.pair u.arc, fun _ i => (h.bound _ i).pair (u.bound _ i),
    a.symm ▸ h.one.pair u.one, b.symm ▸ h.two.pair u.two⟩

variable {F : A → B}

theorem difZ_pair_split {P : A × B → C} {a : A} {b : B} (h : HolAt P (a, b)) (v : A) (w : B) :
    difZ P (a, b) (v, w) = difZ (fun x => P (x, b)) a v + difZ (fun y => P (a, y)) b w := by
  rw [show (v, w) = (v, 0) + (0, w) from by simp, h.difZ_dir_add]
  congr 1 <;> apply difZ_congr_line <;> filter_upwards <;> simp

theorem d2_comp (a : HolAt f 0) (b : HolAt F (f 0)) :
    d2 (fun i => F (f i)) = iterZ 2 F (f 0) (fun _ => d1 f) + difZ F (f 0) (d2 f) := by
  have h := b.holAt_difZ (difZ f 0 1)
  have d := a.holAt_difZ_const 1
  calc
    _ = difZ (fun i => difZ F (f i) (difZ f i 1)) 0 1 := by
      unfold d2 d1
      refine difZ_congr ?_ _
      filter_upwards [a.eventually,
        a.contAtZ.tendsto.eventually b.eventually] with i c g using g.difZ_comp c _
    _ = difZ (fun z : A × A => difZ F z.1 z.2) (f 0, difZ f 0 1) (difZ f 0 1, d2 f) := by
      rw [← show difZ (fun i => (f i, difZ f i 1)) 0 1 = (difZ f 0 1, d2 f) from a.difZ_pair d 1]
      exact HolAt.difZ_comp (f := fun i => (f i, difZ f i 1)) h (a.pair d) 1
    _ = _ := by
      rw [difZ_pair_split h]
      apply congrArg (iterZ 2 F (f 0) (fun _ => d1 f) + ·)
      exact (HasDifZ.id.linear b.difZLinear).difZ

theorem bind (h : Swing k p f) (a : Hol F (disc p (f 0))) (b : ∀ x ∈ disc p (f 0), Price q (F x)) :
    Swing k q (fun i => F (f i)) := by
  refine ⟨a h.arc h.maps, fun _ i => b _ (h.maps i), ?_, ?_⟩
  · rw [d1, (a.at_disc mem_disc_self).difZ_comp h.germ]
    exact (a.price_difZ_disc b mem_disc_self h.one).mono (by price [])
  · rw [d2_comp h.germ (a.at_disc mem_disc_self)]
    apply Price.add
    · apply (a.price_iterZ_disc b mem_disc_self 2 (q := fun _ => p + k.one) (fun _ => h.one)).mono
      simp only [Fin.sum_univ_two]; price [k.le]
    · exact (a.price_difZ_disc b mem_disc_self h.two).mono (by price [])

theorem act (h : Swing k p f) (a : Hol F univ) (b : ∀ x, Price p x → Price q (F x)) :
    Swing k q (fun i => F (f i)) :=
  h.bind (a.mono (subset_univ _)) fun _ i => b _ (by zprice [h.front, i])

theorem scale (h : Swing k p f) (r : ℝ) : Swing k (p + r) (fun i => mon r • f i) :=
  h.act (F := fun x => mon r • x) ((Hol.const _).smul .id) (by intros x hx; zprice [hx])

theorem act₂ {G : A → B → C} {g : K → B} (h : Swing k p f) (u : Swing k q g)
    (a : Hol (fun z : A × B => G z.1 z.2) univ) (b : ∀ x y,
      Price p x → Price q y → Price r (G x y)) : Swing k r (fun i => G (f i) (g i)) := by
  let c := mon (p - q)
  have hp : Swing k p (fun i => c • g i) := (u.scale (p - q)).mono (by price [])
  have aa : Hol (fun z : A × B => G z.1 (c⁻¹ • z.2)) univ := a.comp_univ
    (f := fun z : A × B => (z.1, c⁻¹ • z.2)) (.pair Hol.id.fst ((Hol.const _).smul Hol.id.snd))
  refine ((h.pair hp).act aa (fun x hx => b _ _ hx.fst (by unfold c; zprice [hx]))).congr ?_
  intro i _
  exact congrArg _ (inv_smul_smul₀ (by unfold c; zprice []) _)

theorem neg (h : Swing k p f) : Swing k p (fun i => -f i) :=
  h.act Hol.id.neg (fun _ hx => hx.neg)

theorem add (h : Swing k p f) (u : Swing k p g) : Swing k p (fun i => f i + g i) :=
  (h.pair u).act (Hol.id.fst.add Hol.id.snd) (fun _ hx => hx.fst.add hx.snd)

theorem sub (h : Swing k p f) (u : Swing k p g) : Swing k p (fun i => f i - g i) :=
  (h.pair u).act (Hol.id.fst.sub Hol.id.snd) (fun _ hx => hx.fst.sub hx.snd)

theorem smul {a : K → K} (h : Swing k p a) (u : Swing k q f) :
    Swing k (p + q) (fun i => a i • f i) :=
  h.act₂ (G := fun x y => x • y) u (Hol.id.fst.smul Hol.id.snd)
    (by intros; exact Price.smul ‹_› ‹_›)

theorem mul {a b : K → K} (h : Swing k p a) (u : Swing k q b) : Swing k
    (p + q) (fun i => a i * b i) := h.smul u

theorem pow {a : K → K} (h : Swing k p a) (n : ℕ) : Swing k (n * p) (fun i => a i ^ n) :=
  h.act (Hol.id.pow n) (fun _ hx => hx.pow n)

theorem inv {a : K → K} (h : Swing k p a) (l : Low p (a 0)) : Swing k (-p) (fun i => (a i)⁻¹) := by
  have e : ∀ x ∈ disc p (a 0), ExactPrice p x := by intros x hx; zprice [hx, h.front, l]
  exact h.bind (Hol.id.inv e) (fun _ hx => (e _ hx).low.inv)

theorem div {a b : K → K} (h : Swing k p a) (u : Swing k q b) (l : Low q (b 0)) :
    Swing k (p - q) (fun i => a i / b i) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]; exact h.mul (u.inv l)

theorem fst {f : K → A × B} (h : Swing k p f) : Swing k p (fun i => (f i).1) :=
  h.act Hol.id.fst (fun _ hx => hx.fst)

theorem snd {f : K → A × B} (h : Swing k p f) : Swing k p (fun i => (f i).2) :=
  h.act Hol.id.snd (fun _ hx => hx.snd)

variable {ι : Type} [Finite ι] {family : K → ι → A}

theorem apply (h : Swing k p family) (j : ι) : Swing k p (fun i => family i j) :=
  h.act (Hol.id.apply _) (fun _ hx => hx.apply j)

theorem pi (h : ∀ j, Swing k p (fun i => family i j)) : Swing k p family := by
  have a : Arc family := arc_pi_iff.mpr (fun j => (h j).arc)
  refine ⟨a, fun i hi => price_pi_iff.mpr (fun j => (h j).bound i hi),
    price_pi_iff.mpr (fun j => ?_), price_pi_iff.mpr (fun j => ?_)⟩
  · have e : d1 (fun i => family i j) = d1 family j :=
      (a.atZ zero_mem_delta).iterZ_apply j 1 (fun _ => 1)
    rw [← e]; exact (h j).one
  · have e : d2 (fun i => family i j) = d2 family j :=
      (a.atZ zero_mem_delta).iterZ_apply j 2 (fun _ => 1)
    rw [← e]; exact (h j).two

section
variable [ElemTheory] {a : K → K}

theorem sqrt (h : Swing k p a) (l : Low p (a 0)) : Swing k (p / 2) (fun i => K.sqrt (a i)) :=
  h.bind (hol_sqrt l) (fun _ hx => by zprice [hx, h.front])

theorem log (h : Swing k p a) (l : Low p (a 0)) : Swing k 0 (fun i => K.log (a i)) :=
  h.bind (hol_log l) (fun _ _ => Price.log _)

theorem cos (h : Swing k p a) (l : 0 ≤ p) : Swing k 0 (fun i => K.cos (a i)) :=
  (h.mono l).bind (hol_cos _) (fun _ _ => Price.cos _)

theorem sin (h : Swing k p a) (l : 0 ≤ p) : Swing k p (fun i => K.sin (a i)) := by
  refine h.bind ((hol_sin _).mono (fun _ hx => (mem_disc.mp hx).mono l)) ?_
  intro x hx
  simpa using (show Price p (x - 0) from by zprice [h.front, hx]).sin_sub
end

open Filter

variable {I : Type} {L : Filter I} [L.NeBot] [L.IsCountablyGenerated]
  {U : I → K → A}

private theorem half_limit
    (a : ∀ᶠ i in L, Arc (U i))
    (b : ∀ᶠ i in L, ∀ x ∈ delta, Price p (U i x))
    (h : ∀ x ∈ delta, LimZ L (fun i => U i x) (f x)) :
    ∀ x ∈ delta, LimZ L (fun i => difZ (U i) x 1) (difZ f x 1) := by
  have af := arc_of_limZ a h
  have bf : ∀ x ∈ delta, Price p (f x) := fun _ hx => (h _ hx).price (b.mono fun _e hi => hi _ hx)
  intro x hx q
  obtain ⟨r, r0, rq⟩ : ∃ r, 0 < r ∧ q ≤ p + r := ⟨max 1 (q - p), by price [], by price []⟩
  have d : disc 0 x = delta := by rw [delta_eq_disc] at hx ⊢; exact disc_eq hx
  have j : x + mon r ∈ disc 0 x := add_mem_disc (by zprice [r0])
  filter_upwards [a, b, h x hx (q + r), h (x + mon r) (d ▸ j) (q + r)] with i ai bi l m
  have g : Hol (fun y => U i y - f y) (disc 0 x) := d.symm ▸ (ai.sub af).hol
  have e := g.price_sub_difZ_disc (p := p) (fun _ hy => (bi _ (d ▸ hy)).sub (bf _ (d ▸ hy))) j
    (q := r) (by rw [add_sub_cancel_left]; zprice [])
  rw [add_sub_cancel_left, (g.at_disc mem_disc_self).difZ_eq_smul,
    (ai.atZ hx).difZ_sub (af.atZ hx)] at e
  zprice [rq, e, l, m]

theorem limit (a : ∀ᶠ i in L, Swing k p (U i)) (h : ∀ x ∈ delta, LimZ L (fun i => U i x) (f x)) :
    Swing k p f := by
  have A' := a.mono (fun _ z => z.arc)
  have H := half_limit A' (a.mono fun _ z => z.bound) h
  have HH := half_limit (A'.mono (fun _ z => derivative_arc z))
    (a.mono fun _ z => derivative_bound z.arc z.bound) H
  exact ⟨arc_of_limZ A' h, fun _ hx => (h _ hx).price (a.mono fun _ z => z.bound _ hx),
    (H _ zero_mem_delta).price (a.mono fun _ z => z.one),
    (HH _ zero_mem_delta).price (a.mono fun _ z => z.two)⟩

/-- Families, turning the values with parameter fixed
to arcs, with a swing estimate uniform in the parameter. -/
structure Family (k : Tempo) (p : ℝ) (S : K → K → A) : Prop where
  atZ : ∀ t ∈ delta, Swing k p (fun i => S i t)
  arc : ∀ i ∈ delta, Arc (S i)

namespace Family
variable {S : K → K → A}

private theorem arc_d {S : K → K → A} (a : ∀ i ∈ delta, Arc (S i))
    (b : ∀ t ∈ delta, Arc (fun i => S i t)) :
    ∀ i ∈ delta, Arc (fun t => difZ (fun j => S j t) i 1) := by
  intro i hi
  apply arc_difZ
  · intro t ht; simp only [smul_eq_mul, mul_one]
    exact (b t ht).hol ((Arc.const i).add .id) (fun _ hu => by zprice [hi, hu])
  · intro u hu; simp only [smul_eq_mul, mul_one]
    exact a _ (by zprice [hi, hu])

theorem diff (h : Family k p S) {t u : K} (ht : t ∈ delta) (hu : u ∈ delta) (e : Price q (t - u)) :
    Swing k (p + q) (fun i => S i t - S i u) := by
  have m := h.atZ _ ht
  have n := h.atZ _ hu
  have b := fun t ht => (h.atZ t ht).arc
  have x := arc_d h.arc b
  have y := arc_d x (fun t ht => derivative_arc (b t ht))
  refine ⟨m.arc.sub n.arc,
    fun i hi => (h.arc i hi).price_sub (fun _ ht => (h.atZ _ ht).bound i hi) ht hu e, ?_, ?_⟩
  · change Price _ (iterZ 1 _ _ (fun _ => 1))
    rw [m.germ.iterZ_sub n.germ]
    exact ((x _ zero_mem_delta).price_sub (fun _ ht => (h.atZ _ ht).one) ht hu e).mono (by price [])
  · change Price _ (iterZ 2 _ _ (fun _ => 1))
    rw [m.germ.iterZ_sub n.germ]
    exact ((y _ zero_mem_delta).price_sub (fun _ ht => (h.atZ _ ht).two) ht hu e).mono (by price [])

theorem shift (h : Family k p S) : Family k p (fun i => shiftZ (S i)) := by
  have step : ∀ t ∈ delta, t ≠ 0 → Swing k p (fun i => shiftZ (S i) t) := by
    intro t ht ne
    obtain ⟨q, hq⟩ := exists_exact ne
    simp only [shiftZ, slopeZ_of_ne _ _ _ ne, smul_eq_mul, mul_one, zero_add]
    exact ((Swing.const hq.low.inv).smul
      (h.diff ht zero_mem_delta (by simpa only [sub_zero] using hq.price))).mono (by price [])
  refine ⟨?_, fun i hi => (h.arc i hi).shift⟩
  intro t ht
  by_cases ne : t = 0; swap; exact step t ht ne
  subst t
  apply Swing.limit (L := puncturedZ (0 : K)) (U := fun t i => shiftZ (S i) t)
  · filter_upwards [eventually_ne_puncturedZ,
      puncturedZ_le (WideZ.delta.near zero_mem_delta)] with t ne g using step _ g ne
  · intro i hi
    exact (limZ_iff.mpr ((h.arc i hi).shift.atZ zero_mem_delta).contAtZ.tendsto).mono puncturedZ_le

theorem dif (h : Family k p S) : Swing k p (fun i => d1 (S i)) := by
  simpa only [d1, shiftZ, slopeZ_zero] using h.shift.atZ _ zero_mem_delta

theorem taylor (h : Family k p S) {t : K} (ht : t ∈ delta) (e : Price q t) : Swing k (p + 2 * q)
    (fun i => S i t - S i 0 - t • d1 (S i)) := by
  refine (((Swing.const e).smul
    (h.shift.diff ht zero_mem_delta (by simpa only [sub_zero] using e))).mono (by price [])).congr ?_
  intro i _
  simp only [d1, shiftZ, smul_sub, smul_slopeZ, slopeZ_zero, smul_eq_mul, mul_one, zero_add]

end Family

section
variable {α R S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [Reps α R] {μ : MeasureZ α} [μ.Finite] [IntegrationTheory] {T : K → α → A}

theorem integrate {w : α → ℝ}
    (h : ∀ x ∈ μ.set, Swing k (w x) (fun i => T i x))
    (g : ∀ i ∈ delta, LiftsOn (T i) μ.set)
    (gain : ∀ {r : ℝ} {f : α → A},
      LiftsOn f μ.set → (∀ x ∈ μ.set, Price (w x + r) (f x)) → Price (p + r) (integralZ μ f)) :
    Swing k p (fun i => integralZ μ (T i)) := by
  have a := fun x hx => (h x hx).arc
  have b := fun i hi => (g i hi).integrableZ
  have a' := fun x hx => derivative_arc (a x hx)
  have b' := fun i hi => integrableZ_difZ_arc (t := i) 1 a b hi
  have e := fun i hi => (hasDifZ_integralZ_arc 1 a b (t := i) hi).difZ
  refine ⟨arc_integralZ a b, fun i hi => ?_, ?_, ?_⟩
  · rw [← add_zero p]; exact gain (g i hi) (fun x hx => by rw [add_zero]; exact (h x hx).bound i hi)
  · rw [d1, e _ zero_mem_delta]
    exact gain (b' _ zero_mem_delta).lifts (fun x hx => (h x hx).one)
  · unfold d2 d1
    rw [difZ_congr ((show EqOn _ _ delta from fun i => e i).eventuallyEq_of_mem
      (WideZ.delta.near zero_mem_delta)),
      (hasDifZ_integralZ_arc 1 a' b' zero_mem_delta).difZ]
    exact gain (integrableZ_difZ_arc 1 a' b' zero_mem_delta).lifts (fun x hx => (h x hx).two)

theorem integral [GenericTheory]
    (h : ∀ x ∈ μ.set, Swing k p (fun i => T i x))
    (g : ∀ i ∈ delta, LiftsOn (T i) μ.set)
    (m : Price 0 μ.mass) :
    Swing k p (fun i => integralZ μ (T i)) := by
  apply integrate (w := fun _ => p) h g
  intro r f l b
  simpa only [zero_add] using price_integralZ_finite m l b
end

/-! ## Syntax-directed tactic -/

theorem addₘ (h : Swing k p f) (u : Swing k q g) : Swing k (min p q) (fun i => f i + g i) :=
  (h.mono (min_le_left ..)).add (u.mono (min_le_right ..))

theorem subₘ (h : Swing k p f) (u : Swing k q g) : Swing k (min p q) (fun i => f i - g i) :=
  (h.mono (min_le_left ..)).sub (u.mono (min_le_right ..))

theorem pairₘ {g : K → B} (h : Swing k p f) (u : Swing k q g) : Swing k (min p q)
    (fun i => (f i, g i)) := (h.mono (min_le_left ..)).pair (u.mono (min_le_right ..))

omit [ArcTheory] in
theorem mon_swing : Swing k p (fun _ => mon p) := const (by zprice [])

omit [ArcTheory] in
theorem fixed {x : A} (h : Price 0 x) : Swing k 0 (fun _ => x) := const h

omit [ArcTheory] in
theorem enter (k' : Tempo) {x : A} (h : Price p x) : Swing k' p (fun _ => x) := const h

omit [Cart A] [ArcTheory] in
theorem price_move (h : Swing k p f) (e : p = q) : Swing k q f := e ▸ h

end Swing

end

end

meta section
namespace Rule
open Lean Meta Elab Tactic ZoomCalc

abbrev Key := Name × Nat
abbrev Table := Std.HashMap Key Name

/-- Try to derive the table key from the conclusion of an inference rule. -/
def keyOf (thm : Name) : CoreM Key := do
  let t := (← getConstInfo thm).type.getForallBody
  unless t.isAppOf ``Swing && t.isApp do throwError "expected Swing"
  let f := t.appArg!.consumeMData
  unless f.isLambda do throwError "expected lambda"
  let e := f.bindingBody!.consumeMData
  let some k := e.getAppFn.constName? | throwError "expected constant head"
  return (k, e.getAppNumArgs)

initialize rules : SimpleScopedEnvExtension (Key × Name) Table ←
  registerSimpleScopedEnvExtension {
    initial := ∅
    addEntry := fun r e => r.insert e.1 e.2
  }

/-- Register a rule for `swing`, e.g.
`Swing k p f → 0 ≤ p → Swing k p (fun i => op (f i))`.
Indexed by head and arity, last registration wins; assumes normal
application patterns. Subgoals with head `Swing` recursively inferred
(price parameter output); others sent to `zprice`. -/
scoped syntax (name := swingRule) &"swing_rule" : attr
attribute [macro swingRule] Attributes.qualified

initialize Attributes.register {
  name := ``swingRule
  descr := "register structural rule for swing"
  add := fun thm _ kind => do rules.add (← keyOf thm, thm) kind
}

structure State where
  cleaner : Simp.Context
  table : Table
  zeroPrice : Expr
  hashes : Std.HashMap Expr UInt64 := {}
  hits : Std.HashMap UInt64 (Array (Expr × Expr)) := {}
  sides : Array MVarId := #[]
  extra : Array Expr := #[]

abbrev M := StateRefT State MetaM

def table : CoreM Table := do
  let mut t := rules.getState (← getEnv)
  for n in #[``Swing.addₘ, ``Swing.neg, ``Swing.subₘ, ``Swing.mul, ``Swing.smul, ``Swing.pow,
             ``Swing.div, ``Swing.inv, ``Swing.pairₘ, ``Swing.fst, ``Swing.snd, ``Swing.cos,
             ``Swing.sin, ``Swing.log, ``Swing.sqrt, ``Swing.mon_swing] do
    let k ← keyOf n
    unless t.contains k do t := t.insert k n
  return t

/-- A syntactic filter like the one in zprice, to avoid defeq tests. -/
partial def stamp (x : Expr) : M UInt64 := withIncRecDepth do
  if let some k := (← get).hashes[x]? then return k
  checkSystem "swing stamp"
  let e := x.headBeta.consumeMData
  let f := e.getAppFn
  let mut k := hash f
  let mut t := mkSort .zero
  if let some n := f.constName? then t := (← getConstInfo n).type
  for a in e.getAppArgs do
    if !t.isForall || t.binderInfo.isExplicit then k := mixHash k (← stamp a)
    if t.isForall then t := t.bindingBody!
  modify fun s => {s with hashes := s.hashes.insert x k}
  return k

/-- Body as a function of the arc argument (loose bvar). -/
def body (t : Expr) : Expr :=
  (t.appArg!.beta #[mkBVar 0]).consumeMData

def hit (key : UInt64) (t pf : Expr) : M Unit :=
  modify fun s => {s with hits := s.hits.alter key fun a => some ((a.getD #[]).push (t,pf))}

def enter (k h : Expr) : M Unit := do
  let t := (← instantiateMVars (← inferType h)).headBeta.consumeMData
  if t.isAppOf ``Swing then
    hit (← stamp (body t)) t h
    return
  modify fun s => {s with extra := s.extra.push h}
  let g ←
    if t.isAppOf ``Price then pure h
    else if t.isAppOf ``ExactPrice then mkAppM ``ExactPrice.price #[h]
    else return ()
  if let some pf ← liftM (m:=MetaM) (observing? (mkAppM ``Swing.enter #[k,g])) then
    let u ← inferType pf
    hit (← stamp (body u)) u pf

def side (g : MVarId) : M Unit := modify fun s => {s with sides := s.sides.push g}

def step (g : MVarId) (t : Expr) : M (List MVarId) := do
  let e := body t
  let rs := (← get).table
  if let some f := e.getAppFn.constName? then
    if let some thm := rs[(f, e.getAppNumArgs)]? then
      return ← g.apply (← mkConstWithFreshMVarLevels thm)
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).rawNatLit? == some 0 then
    unless ← isDefEq (t.appFn!.appArg!) (← get).zeroPrice do throwError "expected fee output"
    return ← g.apply (mkConst ``Swing.zero)
  if !e.hasLooseBVars then return ← g.apply (mkConst ``Swing.fixed)
  if e.isApp && !e.appArg!.hasLooseBVars then
    return ← g.apply (mkConst ``Swing.apply)
  throwError "swing: supply estimate for {t}"

partial def infer (g : MVarId) : M Unit := withIncRecDepth do
  checkSystem "swing"
  if ← g.isAssigned then return
  let t := (← instantiateMVars (← g.getType)).headBeta.consumeMData
  unless t.isAppOf ``Swing do
    side g
    return
  let key ← stamp (body t)
  for (u, pf) in (← get).hits.getD key #[] do
    if ← isDefEq t u then
      g.assign pf
      return
  -- Compute the fee and tidy it before sending the result up the tree.
  let p ← mkFreshExprMVar (mkConst ``Real)
  let t' := mkApp2 t.appFn!.appFn! p t.appArg!
  let g' ← mkFreshExprMVar t'
  for h in ← step g'.mvarId! t' do infer h
  let (fee, _) ← simp (← instantiateMVars p) (← get).cleaner
  unless ← isDefEq t.appFn!.appArg! fee.expr do throwError "swing rule needs output parameter"
  if let some pf := fee.proof? then
    g.assign (← mkAppM ``Swing.price_move #[g',pf])
  else
    g.assign g'
  hit key (← instantiateMVars t) (mkMVar g)

def finish (st : State) : MetaM Unit := do
  let gs ← st.sides.filterM (fun g => return !(← g.isAssigned))
  if gs.isEmpty then return
  let ts ← gs.mapM fun g => do instantiateMVars (← g.getType)
  let mut t := ts.back!
  for x in ts.pop.reverse do t := mkAnd x t
  if t.hasMVar then throwError "swing: unresolved {t}"
  let mut h ← try ZPrice.prove t st.extra priceOptions catch e => throwError "swing pricing {t}: {e.toMessageData}"
  for g in gs.pop do
    g.assign (.proj ``And 0 h)
    h := .proj ``And 1 h
  gs.back!.assign h

def cleaner : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for n in #[``min_self, ``add_zero, ``zero_add, ``sub_zero, ``zero_sub, ``sub_self, ``neg_zero, ``mul_zero,
             ``zero_mul, ``zero_div] do
    s ← s.addConst n
  Simp.mkContext {zeta := false} #[s]

public def prove (target : Expr) (hs : Array Expr) : MetaM Expr := do
  let target := target.headBeta.consumeMData
  unless target.isAppOf ``Swing do throwError "expected Swing"
  let g ← mkFreshExprMVar target
  let act : M Unit := do
    for h in hs do enter target.appFn!.appFn!.appArg! h
    for a in ← g.mvarId!.apply (mkConst ``Swing.mono) do infer a
  let (_,st) ← withImplicit <| act.run
    {cleaner := ← cleaner, table := ← table, zeroPrice := target.appFn!.appArg!}
  finish st
  instantiateMVars g

/-- `swing [hints]`: prove Swing estimates from listed `Swing` leaves,
using syntax-directed price propagation (see `swing_rule`). Other hints
passed to `zprice`, and can include `Price`s of constant leaves.
Assumes syntactic agreement; write hints in preference order.
Fallback price 0 for constants (except syntax zero gets the original
goal price). -/
scoped elab &"swing" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `swing fun target _ => do
    let args ← hs.getElems.mapM fun h => elabTerm h none
    prove target args

end Rule
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb
