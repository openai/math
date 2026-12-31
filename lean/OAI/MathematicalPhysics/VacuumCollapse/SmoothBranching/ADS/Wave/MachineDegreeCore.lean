module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Sheaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SatDeg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Continuing satellite occupation

Reflecting proof, ADS. Here `desc` is the division operation:
pass from satellite amplitudes to occupations, removing a power fixed by
the row's dormant charge. The actual occupations are squares; the continuation
can handle negative ones too. We use this also for the continuation
of station identities through zeros (e.g. Ward and reciprocity identities).

This file:
* `Pool` of site arrays, amplitudes or occupations.
* Interpolating identities, estimates and linear conditions, particularly
  from the strictly positive on such a pool.
* Definition and uniqueness principle for division.
* Basic reinflation calculus.

Existence (of the analytic continuation that division targets) via parity
and power series is treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Set

section
variable [Request] [Design] [Block] [Loom]

/-- One scalar per site: one satellite. -/
abbrev Dose := Site → K

namespace Degree

structure Member (a : ℝ) (z : Dose) : Prop where
  lifts : Lifts z
  high : High a z

/-- Liftable arrays on an open price disc. Strict price provides
room for interpolation and differentiation. -/
abbrev Pool (a : ℝ) : Set Dose := {z | Member a z}

end Degree

/-- Domain used for satellite amplitudes. -/
abbrev ampPool := Degree.Pool (c 40)

/-- Domain used for occupations. -/
abbrev occPool := Degree.Pool (2 * (c 40 : ℝ))

namespace Degree

/-! ## Pools -/

variable {a b : ℝ} {x y : Dose} {t : K}

theorem pool_anti (hab : a ≤ b) : Pool b ⊆ Pool a :=
  fun _ h => ⟨h.lifts, h.high.mono hab⟩

@[simp] theorem zero_mem_pool : 0 ∈ Pool a := ⟨.const _, .zero⟩

theorem const_mem_pool (h : High a t) : (fun _ => t) ∈ Pool a := by
  obtain ⟨_, hb, hp⟩ := h
  exact ⟨.const _, _, hb, fun _ => hp⟩

/-- Coordinatewise nonnegative root (zero if negative). -/
def root (x : Dose) : Dose := fun i => (x i).sqrt

theorem sq_root (h : 0 ≤ x) : root x ^ 2 = x :=
  funext fun i => K.sq_sqrt (h i)

namespace Member

theorem price (hx : Member a x) : Price a x := hx.high.price

theorem mono (hx : Member b x) (hab : a ≤ b) : x ∈ Pool a := pool_anti hab hx

theorem add (hx : Member a x) (hy : y ∈ Pool a) : x + y ∈ Pool a :=
  ⟨hx.lifts.add hy.lifts, hx.high.add hy.high⟩

theorem neg (hx : Member a x) : -x ∈ Pool a := ⟨hx.lifts.neg, hx.high.neg⟩

theorem sub (hx : Member a x) (hy : y ∈ Pool a) : x - y ∈ Pool a :=
  ⟨hx.lifts.sub hy.lifts, hx.high.sub hy.high⟩

theorem mul (hx : Member a x) (hy : y ∈ Pool b) : x * y ∈ Pool (a+b) :=
  ⟨hx.lifts.mul hy.lifts, hx.high.mul hy.high⟩

theorem smul (hx : Member a x) (ht : Price b t) : t • x ∈ Pool (b+a) :=
  ⟨.smul (.const t) hx.lifts, ht.smul_high hx.high⟩

theorem sq (hx : Member a x) : x ^ 2 ∈ Pool (2*a) := by
  rw [two_mul, pow_two]
  exact hx.mul hx

theorem root (hx : Member (2*a) x) : root x ∈ Pool a := by
  obtain ⟨p,hp,g⟩ := hx.high
  exact ⟨hx.lifts.sqrt, p/2, by linarith, fun i => (g i).sqrt⟩

theorem line (hx : Member a x) (ly : Lifts y) (py : Price a y) (ht : t ∈ delta) :
    x + t • y ∈ Pool a :=
  hx.add ⟨.smul (.const t) ly, by
    simpa only [zero_add] using (mem_delta.mp ht).smul_price py⟩

end Member

omit [Block] [Loom] in
theorem gap40 : 2 * (c 40 : ℝ) < c 41 := by
  have h (n : ℕ) : 2*n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ n => rw [pow_succ]; omega
  have g := (Slot.step_spec (c 40)).tower 1 (by decide)
  exact_mod_cast ((h _).trans_lt g).trans_le
    (c_step (q := 41) (by decide) (by decide) (by decide))

theorem occ_mem (h : Lifts x) (g : Price (c 41) x) : x ∈ occPool :=
  ⟨h, g.high gap40⟩

end Degree
end

namespace Degree

/-! ## Interpolating from the positive part of an annulus

By price-uniform closure of linear combinations integral in the
valuation ring sense. This gives e.g. membership in stable linear
subspaces (to be used for tube widths).
For just price on a Cartesian output we wouldn't need this construction:
use a Gauss maximum test in the square root variable.
-/

section
variable [Zoom] [ArcTheory]
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {ι : Type} {p r : ℝ}

theorem interp_pos {f : ι → K → A} (hf : ∀ i, Arc (f i))
    (hb : ∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t))
    (hr : 0 < r) (p : ℝ) :
    ∃ (n : ℕ) (t c : Fin n → K),
      (∀ j, ExactPrice r (t j) ∧ 0 < t j) ∧
      (∀ j, Price 0 (c j)) ∧
      ∀ i, Price p (f i 0 - ∑ j, c j • f i (t j)) := by
  let g (a : ι × {x : K // Price r x}) (t : K) := f a.1 (a.2.val + t)
  have ha : ∀ a, Arc (g a) :=
    fun a => (hf _).comp (.add (.const _) .id)
      fun _ ht => (a.2.property.high hr).add ht
  have hg : ∀ t ∈ delta, ∃ q, ∀ a, Price q (g a t) := by
    rintro t ⟨s,hs,h⟩
    obtain ⟨q,hq⟩ := arc_uniform_price hf hb (lt_min hr hs)
    exact ⟨q, fun a => hq _ ((a.2.property.mono (min_le_left ..)).add
      (h.mono (min_le_right ..))) _⟩
  obtain ⟨n,u,P,hu,hP,h⟩ := arc_interp ha hg hr p
  -- translate all the samples into a positive annulus
  let x := mon r + ∑ j, |u j|
  have hx : Price r x := .add (.mon _) (.sum fun j _ => (hu j).abs)
  refine ⟨n, fun j => x + u j, fun j => (P j).eval (-x), ?_, fun j => hP j _ hx.neg, ?_⟩
  · intro j
    have hj : mon r ≤ x + u j := by
      rw [← sub_le_iff_le_add, sub_eq_add_neg]
      exact add_le_add le_rfl <| (neg_le_abs _).trans
        (Finset.single_le_sum (f := fun k => |u k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
    refine ⟨⟨hx.add (hu j), (ExactPrice.mon r).low.of_abs_le ?_⟩, (mon_pos r).trans_le hj⟩
    rw [abs_of_pos (mon_pos r)]
    exact hj.trans (le_abs_self _)
  · intro i
    simpa only [g, add_neg_cancel] using h (i,⟨x,hx⟩) _ hx.neg

theorem price_zero_of_pos {f : K → A} (hf : Arc f)
    (hr : 0 < r) (h : ∀ t, ExactPrice r t → 0 < t → Price p (f t)) :
    Price p (f 0) := by
  obtain ⟨n,t,c,ht,hc,g⟩ := interp_pos (ι := Unit) (f := fun _ => f)
    (fun _ => hf)
    (fun t _ => let ⟨_,h⟩ := exists_price (f t); ⟨_, fun _ => h⟩) hr p
  have hp : Price p (∑ j, c j • f (t j)) := .sum fun j _ => by
    simpa only [zero_add] using (hc j).smul (h _ (ht j).1 (ht j).2)
  simpa only [sub_add_cancel] using (g ()).add hp

theorem eq_at_zero_of_pos {f g : K → A} (hf : Arc f) (hg : Arc g)
    (hr : 0 < r) (h : ∀ t, ExactPrice r t → 0 < t → f t = g t) :
    f 0 = g 0 :=
  eq_of_price fun _ => price_zero_of_pos (hf.sub hg) hr fun _ ht ht' => by
    rw [h _ ht ht', sub_self]
    exact .zero

theorem close_zero_of_pos {P : (ι → A) → Prop} {f : K → ι → A}
    (hz : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (hs : ∀ (c : K) u, Price 0 c → P u → P (c • u))
    (hf : Arc f) (hb : ∀ t ∈ delta, ∃ p, Price p (f t))
    (hr : 0 < r) (h : ∀ t, ExactPrice r t → 0 < t → P (f t)) :
    ∃ g, (∀ n, P (g n)) ∧ Convs g (f 0) := by
  have hex (p : ℝ) : ∃ u, P u ∧ Price p (u - f 0) := by
    obtain ⟨_,t,c,ht,hc,g⟩ := interp_pos (arc_pi_iff.mp hf) hb hr p
    refine ⟨∑ j, c j • f (t j), ?_, .sub_symm ?_⟩
    · exact Finset.sum_induction _ P ha hz
        (fun j _ => hs _ _ (hc j) (h _ (ht j).1 (ht j).2))
    · intro i
      simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using g i
  choose g hg hg' using fun n : ℕ => hex (n : ℝ)
  refine ⟨g, hg, fun p => ?_⟩
  exact (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop p)).mono
    fun n hn => (hg' n).mono hn

end

end Degree

variable [Request] [Design] [Block] [Loom]

namespace Degree

/-! ## Lines gaining strict positivity -/

variable {a b p r : ℝ} {x y : Dose} {t : K}

/-- Fill every site, along a uniform arc. Useful also when managing
several arrays with relations among them. -/
def fill (a : ℝ) (x : Dose) (t : K) : Dose :=
  fun i => x i + t * mon a

@[simp] theorem fill_zero (a : ℝ) (x : Dose) : fill a x 0 = x :=
  funext fun _ => by rw [fill, zero_mul, add_zero]

theorem arc_fill (a : ℝ) (x : Dose) : Arc (fill a x) :=
  fun _ => .add (.const _) (.mul .id (.const _))

theorem fill_mem (hx : x ∈ Pool a) (ht : t ∈ delta) : fill a x t ∈ Pool a :=
  hx.line (y := fun _ => mon a) (.const _) (fun _ => .mon _) ht

theorem fill_pos (hx : High (r+a) x) (ht : ExactPrice r t) (ht' : 0 < t) (i : Site) :
    ExactPrice (r+a) (fill a x t i) ∧ 0 < fill a x t i := by
  have he := ht.mul (.mon a)
  refine ⟨?_, ?_⟩
  · rw [fill, add_comm (x i)]
    exact he.add (hx.apply i)
  · have hl := (hx.apply i).abs_lt he.low
    rw [abs_of_pos (mul_pos ht' (mon_pos a))] at hl
    exact neg_lt_iff_pos_add.mp (abs_lt.mp hl).1

theorem exists_gap (hx : High a x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ High (r+a) x := by
  obtain ⟨q,hq,h⟩ := hx
  obtain ⟨r,hr,g⟩ := exists_between (lt_min (sub_pos.mpr hq) hε)
  exact ⟨r,hr,g.trans_le (min_le_right ..),h.high
    (lt_sub_iff_add_lt.mp (g.trans_le (min_le_left ..)))⟩

theorem lifts_update (hx : Lifts x) (i : Site) (v : K) :
    Lifts (Function.update x i v) := by
  obtain ⟨f,hf⟩ := hx
  refine ⟨fun z => if round z = round (rep i) then rep v else f z,
    fun j hj _ hz => ?_⟩
  rw [Function.update_apply]
  exact reads_ite (Site.eq_ev hz (.rep i)) (.rep v) (hf hj hz)

theorem lifts_spikes (s : Finset Site) (v : K) :
    Lifts (fun i => if i ∈ s then v else 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using LiftsOn.const (A := Site) (U := univ) (0 : K)
  | @insert i s _ ih =>
    refine (lifts_update ih i v).congr fun j _ => ?_
    by_cases e : j = i <;> simp [e]

/-- A sparse arc in the pool based at x. On a positive annulus the
sites in x's support and the marked sites are all positive, others zero.
Useful with externally imposed vacancy conditions. -/
theorem sparse (hx : x ∈ Pool a) (s : Finset Site) :
    ∃ (r : ℝ) (g : K → Dose),
      0 < r ∧ Arc g ∧ g 0 = x ∧ MapsTo g delta (Pool a) ∧
      (∀ t i, x i = 0 → i ∉ s → g t i = 0) ∧
      (∀ t, ExactPrice r t → 0 < t → ∀ i, x i ≠ 0 ∨ i ∈ s → 0 < g t i) := by
  obtain ⟨q,hq,h⟩ := hx.high
  obtain ⟨r,hr,hlt⟩ := exists_between (sub_pos.mpr hq)
  let b := mon (a-q)
  let v (i) := if i ∈ s then mon a else 0
  let y (i) := b * |x i| + v i
  refine ⟨r, fun t i => x i + t * y i, hr, fun _ => .line ..,
    by simp, ?_, ?_, ?_⟩
  · intro t ht
    exact hx.line (y := y)
      (.add (.mul (.const b) hx.lifts.abs) (lifts_spikes ..))
      (fun i => by
        refine Price.add ?_ ?_
        · simpa only [sub_add_cancel] using (Price.mon (a-q)).mul (h i).abs
        · unfold v
          split
          · exact .mon _
          · exact .zero)
      ht
  · intro t i h0 hs
    simp [y,v,h0,hs]
  · intro t ht ht' i hi
    by_cases h0 : x i = 0
    · simpa [y,v,h0,hi.resolve_left (not_not.mpr h0)] using mul_pos ht' (mon_pos a)
    have hv : 0 ≤ v i := by
      unfold v
      split
      · exact (mon_pos _).le
      · exact le_rfl
    have hb : 1 < t * b := by
      have hl := (ht.low.mul (ExactPrice.mon (a-q)).low).mon_lt_abs
        (q := 0) (by linarith)
      rwa [mon_zero, abs_of_pos (mul_pos ht' (mon_pos _))] at hl
    have hy : |x i| < t * y i := calc
      |x i| < (t*b) * |x i| := lt_mul_of_one_lt_left (abs_pos.mpr h0) hb
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) ht'.le
    exact neg_lt_iff_pos_add.mp (abs_lt.mp hy).1

/-! ## Continuation in occupations -/

section

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g : Dose → A}

theorem price_of_pos (hf : Hol f (Pool a))
    (h : ∀ x ∈ Pool a, (∀ i, 0 < x i) → Price p (f x))
    (hx : x ∈ Pool a) : Price p (f x) := by
  obtain ⟨r,hr,_,he⟩ := exists_gap hx.high zero_lt_one
  rw [← fill_zero a x]
  refine price_zero_of_pos
    (hf.arc (arc_fill _ x) (fun _ => fill_mem hx)) hr ?_
  intro t ht ht'
  exact h _ (fill_mem hx (ht.price.high hr)) (fun i => (fill_pos he ht ht' i).2)

theorem eqOn_of_pos (hf : Hol f (Pool a)) (hg : Hol g (Pool a))
    (h : ∀ x ∈ Pool a, (∀ i, 0 < x i) → f x = g x) :
    EqOn f g (Pool a) :=
  fun _ hx => eq_of_price fun _ =>
    price_of_pos (hf.sub hg)
      (fun y hy hy' => by rw [h y hy hy', sub_self]; exact .zero) hx

theorem price_of_sq (hf : Hol f (Pool (2*a)))
    (h : ∀ z ∈ Pool a, (∀ i, 0 < z i) → Price p (f (z^2)))
    (hx : x ∈ Pool (2*a)) : Price p (f x) := by
  refine price_of_pos hf (fun y hy hy' => ?_) hx
  rw [← sq_root (fun i => (hy' i).le)]
  exact h _ hy.root (fun i => K.sqrt_pos.mpr (hy' i))

theorem eqOn_of_sq (hf : Hol f (Pool (2*a))) (hg : Hol g (Pool (2*a)))
    (h : ∀ z ∈ Pool a, (∀ i, 0 < z i) → f (z^2) = g (z^2)) :
    EqOn f g (Pool (2*a)) :=
  fun _ hx => eq_of_price fun _ =>
    price_of_sq (hf.sub hg)
      (fun z hz hz' => by rw [h z hz hz', sub_self]; exact .zero) hx

/-- Pay exactly the satellite powers removed. -/
theorem price_of_weight {i : Site} {q : ℕ} (hf : Hol f (Pool (2*a)))
    (h : ∀ z ∈ Pool a, (∀ j, 0 < z j) → Price p ((z i ^ q) • f (z^2)))
    (hx : x ∈ Pool (2*a)) : Price (p - q*a) (f x) := by
  refine Price.close fun s hs => ?_
  obtain ⟨r, hr, hr', he⟩ := exists_gap hx.high
    (div_pos (sub_pos.mpr hs) (show 0 < (q:ℝ)+1 from by positivity))
  rw [← fill_zero (2*a) x]
  refine price_zero_of_pos
    (hf.arc (arc_fill _ x) (fun _ => fill_mem hx)) hr ?_
  intro t ht ht'
  let y := fill (2*a) x t
  have hy : y ∈ Pool (2*a) := fill_mem hx (ht.price.high hr)
  have hp (j) : 0 < y j := (fill_pos he ht ht' j).2
  have hh := h _ hy.root (fun j => K.sqrt_pos.mpr (hp j))
  rw [sq_root (fun j => (hp j).le)] at hh
  have hc : Low (q * ((r+2*a)/2)) (root y i ^ q) :=
    ((fill_pos he ht ht' i).1.low.sqrt (hp i).le).pow q
  have g := hc.inv.smul hh
  rw [inv_smul_smul₀ hc.ne_zero] at g
  exact g.mono (by
    have hrq := (lt_div_iff₀ (by positivity)).mp hr'
    linarith)

theorem eqOn_of_weight {i : Site} {q : ℕ}
    (hf : Hol f (Pool (2*a))) (hg : Hol g (Pool (2*a)))
    (h : ∀ z ∈ Pool a, (∀ j, 0 < z j) →
      (z i ^ q) • f (z^2) = (z i ^ q) • g (z^2)) :
    EqOn f g (Pool (2*a)) :=
  eqOn_of_sq hf hg fun z hz hp =>
    smul_right_injective A (pow_ne_zero _ (hp i).ne') (h z hz hp)

end

/-! ## Analytic descent -/

section

structure Fits {A : Type} [SMul K A] [Arcs A]
    (i : Site) (q : ℕ) (F : Dose → A) (a : ℝ) (f : Dose → A) : Prop where
  hol : Hol f (Pool (2*a))
  inflate (z : Dose) : z ∈ Pool a → F z = (z i ^ q) • f (z^2)

/-- For Cartesian output: the unique continuation at any dose in some occupation pool admitting
such continuation. No need to refer to the domain or price parameters here. -/
@[no_expose] def desc {A : Type} [Zero A] [SMul K A] [Arcs A]
    (i : Site) (q : ℕ) (F : Dose → A) (x : Dose) : A :=
  Classical.epsilon fun v =>
    ∃ a f, Fits i q F a f ∧ x ∈ Pool (2*a) ∧ v = f x

namespace Fits

variable {A : Type} {i : Site} {q : ℕ} {F G f g : Dose → A}

section
variable [SMul K A] [Arcs A]

theorem congr (h : Fits i q F a f)
    (e : EqOn F G (Pool a)) (d : EqOn f g (Pool (2*a))) :
    Fits i q G a g :=
  ⟨h.hol.congr d, fun z hz => by rw [← e hz, ← d hz.sq, h.inflate z hz]⟩

theorem mono (h : Fits i q F a f) (hab : a ≤ b) : Fits i q F b f :=
  ⟨h.hol.mono (pool_anti (by linarith)), fun z hz => h.inflate z (hz.mono hab)⟩

end

variable [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem unique (h : Fits i q F a f) (k : Fits i q F a g) :
    EqOn f g (Pool (2*a)) :=
  eqOn_of_weight (i := i) (q := q) h.hol k.hol fun z hz _ =>
    (h.inflate z hz).symm.trans (k.inflate z hz)

theorem price (h : Fits i q F a f)
    (hp : ∀ z ∈ Pool a, Price p (F z))
    (hx : x ∈ Pool (2*a)) : Price (p - q*a) (f x) :=
  price_of_weight (i := i) h.hol
    (fun z hz _ => by rw [← h.inflate z hz]; exact hp _ hz) hx

theorem desc_eq (h : Fits i q F a f) (hx : x ∈ Pool (2*a)) :
    desc i q F x = f x := by
  have hex : ∃ v, ∃ b g, Fits i q F b g ∧ x ∈ Pool (2*b) ∧ v = g x :=
    ⟨_,a,f,h,hx,rfl⟩
  obtain ⟨_,_,k,hy,e⟩ := Classical.epsilon_spec hex
  refine e.trans ?_
  rcases le_total _ a with g | g
  · exact (k.mono g).unique h hx
  · exact k.unique (h.mono g) hy

theorem desc (h : Fits i q F a f) : Fits i q F a (desc i q F) :=
  h.congr (fun _ _ => rfl) (fun _ hx => (h.desc_eq hx).symm)

end Fits
end

end Degree

/-! ## Inflating packet coordinates -/

namespace Sheaf

/-- Restore the powers indicated by each row's charge. -/
def inflate (z : K) (x : Sheaf) : Sheaf :=
  fun w => (z ^ satDeg w) • x w

variable (z : K) (x y : Sheaf)

theorem inflate_apply (w) : x.inflate z w = (z ^ satDeg w) • x w := rfl

@[simp] theorem inflate_zero : inflate z 0 = 0 :=
  funext fun _ => smul_zero _

theorem inflate_add : inflate z (x+y) = x.inflate z + y.inflate z :=
  funext fun _ => smul_add _ _ _

theorem inflate_neg : inflate z (-x) = -x.inflate z :=
  funext fun _ => smul_neg _ _

theorem inflate_sub : inflate z (x-y) = x.inflate z - y.inflate z :=
  funext fun _ => smul_sub _ _ _

theorem inflate_smul (t : K) : inflate z (t • x) = t • x.inflate z :=
  funext fun w => smul_comm (z ^ satDeg w) t (x w)

@[simp] theorem inflate_one : x.inflate 1 = x := by
  funext w
  rw [inflate_apply, one_pow, one_smul]

theorem inflate_mul (t : K) : x.inflate (z*t) = (x.inflate t).inflate z := by
  funext w
  rw [inflate_apply, inflate_apply, inflate_apply, mul_pow, mul_smul]

theorem inflate_injective {z : K} (hz : z ≠ 0) : Function.Injective (inflate z) :=
  fun _ _ h => funext fun w =>
    smul_right_injective _ (pow_ne_zero _ hz) (congrFun h w)

theorem inflate_neutral {w : Word} (hw : w 0 = 0) : x.inflate z w = x w := by
  rw [inflate_apply, satDeg_eq_zero.mpr hw, pow_zero, one_smul]

theorem zero_inflate {w : Word} (hw : w 0 ≠ 0) : x.inflate 0 w = 0 := by
  rw [inflate_apply, zero_pow (satDeg_eq_zero.not.mpr hw), zero_smul]

theorem inflate_ne {x : Sheaf} {z : K} {w : Word} (h : x.inflate z w ≠ 0) :
    x w ≠ 0 ∧ (z ≠ 0 ∨ w 0 = 0) := by
  refine ⟨fun e => h (by rw [inflate_apply, e, smul_zero]), or_iff_not_imp_right.mpr ?_⟩
  rintro hw rfl
  exact h (zero_inflate _ hw)

theorem price_inflate {z : K} {x : Sheaf} {p : ℝ}
    (hz : Price 0 z) (hx : Price p x) : Price p (inflate z x) :=
  fun w => by
    rw [inflate_apply]
    simpa only [mul_zero, zero_add] using (hz.pow (satDeg w)).smul (hx w)

theorem arc_inflate {z : K → K} {x : K → Sheaf}
    (hz : Arc z) (hx : Arc x) : Arc (fun t => inflate (z t) (x t)) :=
  fun w s => (hz.pow (satDeg w)).smul (hx w s)

theorem hol_inflate {X : Type} [Arcs X] {U : Set X} {z : X → K} {x : X → Sheaf}
    (hz : Hol z U) (hx : Hol x U) : Hol (fun t => inflate (z t) (x t)) U :=
  fun _ h g => arc_inflate (hz h g) (hx h g)

theorem Joint.inflate {X R : Type} [Reps X R] {U : Set X} {z : X → K} {x : X → Sheaf}
    (hx : Joint x U) (hz : LiftsOn z U) :
    Joint (fun t => inflate (z t) (x t)) U :=
  (liftsOn_pow_satDeg.comp
      (.pair (hz.comp LiftsOn.id.fst (fun _ h => h.1)) LiftsOn.id.snd.fst)
      (fun _ h => h.2)).smul hx

omit [Loom] in
theorem price_pow_sub_pow {a b : K} {r : ℝ}
    (ha : Price 0 a) (hb : Price 0 b) (h : Price r (a-b)) (n : ℕ) : Price r (a^n - b^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    apply Price.sub_trans (b := b^n*a)
    · rw [← sub_mul]
      simpa only [add_zero] using ih.mul ha
    · rw [← mul_sub]
      simpa only [mul_zero, zero_add] using (hb.pow n).mul h

theorem price_inflate_sub {a b : K} {p r : ℝ} {x : Sheaf}
    (ha : Price 0 a) (hb : Price 0 b) (h : Price r (a-b)) (hx : Price p x) :
    Price (r+p) (inflate a x - inflate b x) :=
  fun w => by
    rw [Pi.sub_apply, inflate_apply, inflate_apply, ← sub_smul]
    exact (price_pow_sub_pow ha hb h _).smul (hx w)

end Sheaf

namespace Bank

/-- Restore powers at all sites. -/
def inflate (z : Dose) (x : Bank) : Bank :=
  fun i => Sheaf.inflate (z i) (x i)

variable (z : Dose) (x y : Bank)

theorem inflate_apply (i) : x.inflate z i = Sheaf.inflate (z i) (x i) := rfl

@[simp] theorem inflate_zero : inflate z 0 = 0 :=
  funext fun i => Sheaf.inflate_zero (z i)

theorem inflate_add : inflate z (x+y) = x.inflate z + y.inflate z :=
  funext fun _ => Sheaf.inflate_add _ _ _

theorem inflate_neg : inflate z (-x) = -x.inflate z :=
  funext fun _ => Sheaf.inflate_neg _ _

theorem inflate_sub : inflate z (x-y) = x.inflate z - y.inflate z :=
  funext fun _ => Sheaf.inflate_sub _ _ _

theorem inflate_smul (t : K) : inflate z (t • x) = t • x.inflate z :=
  funext fun _ => Sheaf.inflate_smul _ _ _

@[simp] theorem inflate_one : x.inflate 1 = x :=
  funext fun _ => Sheaf.inflate_one _

theorem inflate_mul (t : Dose) : x.inflate (z*t) = (x.inflate t).inflate z :=
  funext fun _ => Sheaf.inflate_mul _ _ _

theorem inflate_injective {z : Dose} (hz : ∀ i, z i ≠ 0) : Function.Injective (inflate z) :=
  fun _ _ h => funext fun i => Sheaf.inflate_injective (hz i) (congrFun h i)

theorem price_inflate {z : Dose} {x : Bank} {p : ℝ}
    (hz : Price 0 z) (hx : Price p x) : Price p (inflate z x) :=
  fun i => Sheaf.price_inflate (hz i) (hx i)

theorem price_inflate_sub {a b : Dose} {p r : ℝ} {x : Bank}
    (ha : Price 0 a) (hb : Price 0 b) (h : Price r (a-b)) (hx : Price p x) :
    Price (r+p) (inflate a x - inflate b x) :=
  fun i => Sheaf.price_inflate_sub (ha i) (hb i) (h i) (hx i)

theorem arc_inflate {z : K → Dose} {x : K → Bank}
    (hz : Arc z) (hx : Arc x) : Arc (fun t => inflate (z t) (x t)) :=
  fun i => Sheaf.arc_inflate (hz i) (hx i)

theorem hol_inflate {X : Type} [Arcs X] {U : Set X} {z : X → Dose} {x : X → Bank}
    (hz : Hol z U) (hx : Hol x U) : Hol (fun t => inflate (z t) (x t)) U :=
  fun _ h g => arc_inflate (hz h g) (hx h g)

theorem Joint.inflate {X R : Type} [Reps X R] {U : Set X} {z : X → Dose} {x : X → Bank}
    (hx : Joint x U)
    (hz : LiftsOn (fun p : X × Site => z p.1 p.2) {p | p.1 ∈ U}) :
    Joint (fun t => inflate (z t) (x t)) U :=
  (liftsOn_pow_satDeg.comp
      (.pair (hz.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.fst) (fun _ h => h.1)) LiftsOn.id.snd.snd.fst)
      (fun _ h => h.2)).smul hx

end Bank

namespace Degree

/-! ## Bank descent -/

/-- Divide out satellite powers and continue. -/
def bank (F : Dose → Bank) (lam : Dose) : Bank :=
  fun i w s => desc i (satDeg w) (fun z => F z i w s) lam

/-- Criterion for the continuation, at the standard pool sizes. -/
structure BankFits (F f : Dose → Bank) : Prop where
  hol : Hol f occPool
  inflate : ∀ z ∈ ampPool, F z = Bank.inflate z (f (z^2))

variable {F f g : Dose → Bank} {lam : Dose} {p : ℝ}

theorem bankFits_iff :
    BankFits F f ↔
      ∀ i w s, Fits i (satDeg w) (fun z => F z i w s)
        (c 40) (fun lam => f lam i w s) := by
  constructor
  · intro h i w s
    exact ⟨((h.hol.apply i).apply w).apply s, fun z hz => by rw [h.inflate _ hz]; rfl⟩
  · intro h
    refine ⟨?_, fun z hz => ?_⟩
    · exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun w =>
        hol_pi_iff.mpr fun s => (h i w s).hol
    · exact funext fun i => funext fun w => funext fun s => (h i w s).inflate z hz

variable [ArcTheory]

theorem BankFits.bank_eq (h : BankFits F f) (hx : lam ∈ occPool) :
    bank F lam = f lam :=
  funext fun i => funext fun w => funext fun s => (bankFits_iff.mp h i w s).desc_eq hx

theorem BankFits.bank (h : BankFits F f) : BankFits F (bank F) :=
  bankFits_iff.mpr fun i w s => (bankFits_iff.mp h i w s).desc

theorem price_site_of_inflate {g : Dose → Sheaf} {i : Site} (hg : Hol g occPool)
    (h : ∀ z ∈ ampPool, (∀ j, 0 < z j) → Price p (Sheaf.inflate (z i) (g (z^2))))
    (hx : lam ∈ occPool) :
    Price (p - 2 * (c 40 : ℝ)) (g lam) := by
  intro w s
  have hw : (satDeg w : ℝ) ≤ 2 := by exact_mod_cast satDeg_le w
  exact (price_of_weight (i := i) (q := satDeg w) (p := p) ((hg.apply w).apply s)
    (fun z hz hz' => h z hz hz' w s) hx).mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) _)

theorem price_of_inflate (hf : Hol f occPool)
    (h : ∀ z ∈ ampPool, (∀ i, 0 < z i) → Price p (Bank.inflate z (f (z^2))))
    (hx : lam ∈ occPool) :
    Price (p - 2 * (c 40 : ℝ)) (f lam) :=
  fun i => price_site_of_inflate (i := i) (hf.apply i)
    (fun z hz hz' => h z hz hz' i) hx

theorem BankFits.price (hf : BankFits F f)
    (h : ∀ z ∈ ampPool, Price p (F z)) (hx : lam ∈ occPool) :
    Price (p - 2 * (c 40 : ℝ)) (f lam) :=
  price_of_inflate hf.hol (fun z hz _ => by rw [← hf.inflate z hz]; exact h z hz) hx

theorem BankFits.compare_site (hf : BankFits F f) {g : Dose → Sheaf} {i : Site}
    (hg : Hol g occPool)
    (h : ∀ z ∈ ampPool, Price p (F z i - Sheaf.inflate (z i) (g (z^2))))
    (hx : lam ∈ occPool) :
    Price (p - 2 * (c 40 : ℝ)) (f lam i - g lam) := by
  apply price_site_of_inflate (i := i) (g := fun lam => f lam i - g lam) _ _ hx
  · exact hol_pi_iff.mpr fun w => hol_pi_iff.mpr fun s =>
      (((hf.hol.apply i).apply w).apply s).sub ((hg.apply w).apply s)
  · intro z hz _
    rw [Sheaf.inflate_sub, ← Bank.inflate_apply, ← hf.inflate z hz]
    exact h z hz

theorem BankFits.compare (hf : BankFits F f) (hg : Hol g occPool)
    (h : ∀ z ∈ ampPool, Price p (F z - Bank.inflate z (g (z^2))))
    (hx : lam ∈ occPool) :
    Price (p - 2 * (c 40 : ℝ)) (f lam - g lam) :=
  fun i => hf.compare_site (hg.apply i) (fun z hz => h z hz i) hx

theorem bank_eqOn_of_inflate (hf : Hol f occPool) (hg : Hol g occPool)
    (h : ∀ z ∈ ampPool, (∀ i, 0 < z i) →
      Bank.inflate z (f (z^2)) = Bank.inflate z (g (z^2))) :
    EqOn f g occPool := by
  intro lam hx
  funext i w s
  refine eqOn_of_sq (((hf.apply i).apply w).apply s) (((hg.apply i).apply w).apply s)
    (fun z hz hp => ?_) hx
  rw [Bank.inflate_injective (fun j => (hp j).ne') (h z hz hp)]

end Degree

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
