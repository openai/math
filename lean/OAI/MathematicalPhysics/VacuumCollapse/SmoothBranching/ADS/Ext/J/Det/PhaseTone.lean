module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseHits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Variation in event geometry

This file proves the regularity and derivative assertions needed in the Beam
and Hits calculus (phase functions, stationary equations and
Hessians, branch data). See those interfaces for references.

`Lento` tracks liftability, holomorphy at the fixed width of the
plane's data, and a lossless Lipschitz price rule on a given locus.
In particular, although the width parameter can be positive, many
prices referring to level zero are preserved without a loss of that
parameter. We formulate rules for the geometry functions with varying
inputs (`Lento.do...`) so they can be used on e.g. monads or event
loci, then we specialize to fixed shapes.

The eikonal function involves a primitive. Here we use its
homogeneity and the one-variable rules (primitive box integral,
mean-value theorem) to avoid any issue with parametric integration.

We first prove regularity (`Lento` and slow variation). In the
second part (`Variation`), we work out derivatives, including
curvature of the critical value with respect to action variables,
and match oscillator conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Set Beam Hits

variable [Zoom] {A R : Type} [Reps A R] [AddCommGroup A] [Prices A] [Arcs A]

/-- Regularity for slow variation on a domain. -/
structure Lento {B S : Type} [Reps B S] [AddCommGroup B] [Prices B] [Arcs B]
    (w : ℝ) (D : Set A) (f : A → B) : Prop where
  lifts : LiftsOn f D
  price {x} : x ∈ D → Price 0 (f x)
  lips {x y q} : x ∈ D → y ∈ D → Price q (x - y) → Price q (f x - f y)
  local_hol {x} : x ∈ D → Hol f (disc w x ∩ D)

namespace Lento

variable {w : ℝ} {D : Set A}

section
variable {B S : Type} [Reps B S] [AddCommGroup B] [Prices B] [Arcs B]
variable {C T : Type} [Reps C T] [AddCommGroup C] [Prices C] [Arcs C]
variable {f g : A → B}

theorem slow (hf : Lento w D f) (h : ∀ x ∈ D, disc w x ⊆ D) : Slow w f (· ∈ D) where
  lifts := hf.lifts
  price := hf.price
  hol hx := (hf.local_hol hx).mono fun _ hy => ⟨hy, h _ hx hy⟩

theorem id (h : ∀ x ∈ D, Price 0 x) : Lento w D (fun x => x) :=
  ⟨.id, fun hx => h _ hx, fun _ _ hx => hx, fun _ => .id⟩

theorem const [PriceGroup B] {b : B} (h : Price 0 b) :
    Lento w D (fun _ => b) :=
  ⟨.const b, fun _ => h, fun _ _ _ => by rw [sub_self]; exact .zero, fun _ => .const b⟩

theorem close (hf : Lento w D f) {x y : A} (hx : x ∈ D) (hy : y ∈ D)
    {q : ℝ} (h : x ∈ disc q y) : f x ∈ disc q (f y) :=
  let ⟨_, hq, hd⟩ := h
  ⟨_, hq, hf.lips hx hy hd⟩

theorem comp {U : Set B} {p : B → C} (hp : Lento w U p) (hf : Lento w D f)
    (h : MapsTo f D U) : Lento w D (fun x => p (f x)) where
  lifts := hp.lifts.comp hf.lifts h
  price hx := hp.price (h hx)
  lips hx hy hz := hp.lips (h hx) (h hy) (hf.lips hx hy hz)
  local_hol hx := (hp.local_hol (h hx)).comp (hf.local_hol hx)
    (fun _ hy => ⟨hf.close hy.2 hx hy.1, h hy.2⟩)

theorem congr (hf : Lento w D f) (e : EqOn f g D) : Lento w D g where
  lifts := hf.lifts.congr e
  price hx := by rw [← e hx]; exact hf.price hx
  lips hx hy := by rw [← e hx, ← e hy]; exact hf.lips hx hy
  local_hol hx := (hf.local_hol hx).congr (fun _ hy => e hy.2)

theorem pair {j : A → C} (hf : Lento w D f) (hj : Lento w D j) :
    Lento w D (fun x => (f x, j x)) where
  lifts := hf.lifts.pair hj.lifts
  price hx := (hf.price hx).pair (hj.price hx)
  lips hx hy hz := (hf.lips hx hy hz).pair (hj.lips hx hy hz)
  local_hol hx := (hf.local_hol hx).pair (hj.local_hol hx)

theorem fst {p : A → B × C} (hp : Lento w D p) :
    Lento w D (fun x => (p x).1) where
  lifts := hp.lifts.fst
  price hx := (hp.price hx).fst
  lips hx hy hz := (hp.lips hx hy hz).fst
  local_hol hx := (hp.local_hol hx).fst

theorem snd {p : A → B × C} (hp : Lento w D p) :
    Lento w D (fun x => (p x).2) where
  lifts := hp.lifts.snd
  price hx := (hp.price hx).snd
  lips hx hy hz := (hp.lips hx hy hz).snd
  local_hol hx := (hp.local_hol hx).snd

variable {I J : Type}

theorem pi {p : A → I → B} (hp : ∀ i, Lento w D (fun x => p x i)) : Lento w D p where
  lifts := .pi fun i => (hp i).lifts
  price hx i := (hp i).price hx
  lips hx hy hz i := (hp i).lips hx hy hz
  local_hol hx _ af h i := (hp i).local_hol hx af h

theorem matrix {p : A → Matrix I J B} (hp : ∀ i j, Lento w D (fun x => p x i j)) :
    Lento w D p := .pi fun i => .pi (hp i)

theorem apply {p : A → I → B} (hp : Lento w D p) (i : I) :
    Lento w D (fun x => p x i) where
  lifts := hp.lifts.apply i
  price hx := (hp.price hx).apply i
  lips hx hy hz := (hp.lips hx hy hz).apply i
  local_hol hx := (hp.local_hol hx).apply i

theorem entry {p : A → Matrix I J B} (hp : Lento w D p) (i : I) (j : J) :
    Lento w D (fun x => p x i j) :=
  have h : Lento w D (fun x i j => p x i j) := hp
  (h.apply i).apply j

variable [AddCommGroup S] [RepsGroup B S] [Module K B] [Cart B]

theorem add (hf : Lento w D f) (hg : Lento w D g) : Lento w D (fun x => f x + g x) where
  lifts := hf.lifts.add hg.lifts
  price hx := (hf.price hx).add (hg.price hx)
  lips hx hy hz := by
    rw [add_sub_add_comm]
    exact (hf.lips hx hy hz).add (hg.lips hx hy hz)
  local_hol hx := (hf.local_hol hx).add (hg.local_hol hx)

theorem neg (hf : Lento w D f) : Lento w D (fun x => -f x) where
  lifts := hf.lifts.neg
  price hx := (hf.price hx).neg
  lips hx hy hz := by
    rw [neg_sub_neg]
    exact (hf.lips hx hy hz).sub_symm
  local_hol hx := (hf.local_hol hx).neg

theorem sub (hf : Lento w D f) (hg : Lento w D g) : Lento w D (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum [Fintype I] {p : I → A → B} (hp : ∀ i, Lento w D (p i)) :
    Lento w D (fun x => ∑ i, p i x) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using
      (const (D := D) (w := w) (b := (0 : B)) .zero)
  | insert i s h ih => simpa only [Finset.sum_insert h] using (hp i).add ih

end

section
variable {B S : Type} [Reps B S] [AddCommGroup B] [Prices B] [Arcs B]
variable [Module K B] [Cart B] [SMul ℝ S] [RepsSMul K ℝ B S]

theorem smul {f : A → K} {g : A → B} (hf : Lento w D f) (hg : Lento w D g) :
    Lento w D (fun x => f x • g x) where
  lifts := hf.lifts.smul hg.lifts
  price hx := by simpa only [zero_add] using (hf.price hx).smul (hg.price hx)
  lips {x y q} hx hy hz := by
    rw [← sub_add_sub_cancel _ (f x • g y), ← smul_sub, ← sub_smul]
    apply Price.add
    · simpa only [zero_add] using (hf.price hx).smul (hg.lips hx hy hz)
    · simpa only [add_zero] using (hf.lips hx hy hz).smul (hg.price hy)
  local_hol hx := (hf.local_hol hx).smul (hg.local_hol hx)

end

section
variable {B S : Type} [Reps B S] [Ring B] [Prices B] [Arcs B]
variable [Algebra K B] [Cart B] [Mul S] [RepsMul B S] [PriceMul B] {f g : A → B}

theorem mul (hf : Lento w D f) (hg : Lento w D g) : Lento w D (fun x => f x * g x) where
  lifts := hf.lifts.mul hg.lifts
  price hx := by simpa only [zero_add] using (hf.price hx).mul (hg.price hx)
  lips {x y q} hx hy hz := by
    rw [← sub_add_sub_cancel _ (f x * g y), ← mul_sub, ← sub_mul]
    apply Price.add
    · simpa only [zero_add] using (hf.price hx).mul (hg.lips hx hy hz)
    · simpa only [add_zero] using (hf.lips hx hy hz).mul (hg.price hy)
  local_hol hx := (hf.local_hol hx).mul (hg.local_hol hx)

theorem pow [PriceOne B] (hf : Lento w D f) (n : ℕ) :
    Lento w D (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const .one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end

variable {f g : A → K}

theorem ofK (hf : Lento w D f) : Lento w D (fun x => (f x : KC)) := by
  refine (hf.smul (const (b := (1 : KC)) .one)).congr ?_
  intro x _
  dsimp only
  rw [Algebra.smul_def, mul_one]; rfl

section
variable [ArcTheory] {B S : Type} [Reps B S] [Field B] [Prices B] [Arcs B]
variable [Algebra K B] [Cart B] [PriceOne B] [PriceMul B] [PriceInv B]
variable [Inv S] [RepsInv B S] {u v : A → B}

theorem inv (hu : Lento w D u) (low : ∀ x ∈ D, Low 0 (u x)) :
    Lento w D (fun x => (u x)⁻¹) where
  lifts := hu.lifts.inv fun x hx => (low x hx).ne_zero
  price hx := by simpa only [neg_zero] using (low _ hx).inv
  lips hx hy hz := by
    rw [inv_sub_inv (low _ hx).ne_zero (low _ hy).ne_zero]
    simpa only [zero_add, sub_zero] using
      (hu.lips hx hy hz).sub_symm.div ((low _ hx).mul (low _ hy))
  local_hol hx := (hu.local_hol hx).inv (p := 0) (fun x h => ⟨hu.price h.2, low x h.2⟩)

theorem div [Mul S] [RepsMul B S] (hu : Lento w D u) (hv : Lento w D v)
    (low : ∀ x ∈ D, Low 0 (v x)) :
    Lento w D (fun x => u x / v x) := by
  simpa only [div_eq_mul_inv] using hu.mul (hv.inv low)

end

theorem low_mono {x y : K} {q : ℝ} (h : Low q x) (h0 : 0 ≤ x) (hxy : x ≤ y) : Low q y :=
  fun ⟨_, hq, hp⟩ => h ⟨_, hq, hp.of_le h0 hxy⟩

section
variable [ElemTheory]

theorem sqrt (hf : Lento w D f) (low : ∀ x ∈ D, Low 0 (f x)) (nn : ∀ x ∈ D, 0 ≤ f x) :
    Lento w D (fun x => (f x).sqrt) where
  lifts := hf.lifts.sqrt
  price hx := by simpa only [zero_div] using (hf.price hx).sqrt
  lips {x y q} hx hy hz := by
    have h : Low 0 ((f x).sqrt + (f y).sqrt) := by
      apply low_mono (x := (f x).sqrt) _ (K.sqrt_nonneg _)
        (le_add_of_nonneg_right (K.sqrt_nonneg _))
      simpa only [zero_div] using (low x hx).sqrt (nn x hx)
    have eq : (f x).sqrt - (f y).sqrt = (f x - f y) / ((f x).sqrt + (f y).sqrt) := by
      rw [eq_div_iff h.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt (nn x hx), K.sq_sqrt (nn y hy)]
    rw [eq]
    simpa only [sub_zero] using (hf.lips hx hy hz).div h
  local_hol hx _ a h := (hf.local_hol hx a h).sqrt (low _ (h zero_mem_delta).2)
    (fun _ ht => (hf.price (h ht).2).sub (hf.price (h zero_mem_delta).2))

theorem phase (hf : Lento w D f) : Lento w D (fun x => KC.phase (f x)) where
  lifts := hf.lifts.phase
  price _ := Price.phase _
  lips hx hy hz := (hf.lips hx hy hz).phase_sub
  local_hol hx _ a h := (hf.local_hol hx a h).phase
    (fun _ ht => (hf.price (h ht).2).sub (hf.price (h zero_mem_delta).2))

theorem abs (hf : Lento w D f) (low : ∀ x ∈ D, Low 0 (f x)) : Lento w D (fun x => |f x|) := by
  have low' : ∀ x ∈ D, Low 0 (f x ^ 2) := fun x hx => by
    simpa only [zero_add, sq] using (low x hx).mul (low x hx)
  refine ((hf.pow 2).sqrt low' (fun x _ => sq_nonneg _)).congr ?_
  intro x _
  dsimp only
  rw [← sq_abs, K.sqrt_sq (abs_nonneg _)]

end

/-! ## Coefficients in one dimension -/

section
variable [IntegrationTheory]

/-- One-dimensional price Lipschitz data over the unit price ball. -/
structure OneVar (u : K → K) : Prop where
  lifts : Lifts u
  base : Price 0 (u 0)
  dif (s : K) : ∃ a, HasDifZ u s 1 a ∧ (Price 0 s → Price 0 a)

variable {u : K → K}

theorem OneVar.lips (h : OneVar u) {x y : K} {q : ℝ} (hx : Price 0 x) (hy : Price 0 y)
    (hp : Price q (x - y)) :
    Price q (u x - u y) := by
  choose a ha pa using h.dif
  obtain ⟨s, hs, e⟩ := Plane.mean_value h.lifts ha y x
  rw [e]
  have ps : Price 0 s := by
    rcases mem_uIcc.mp hs with hs|hs
    · exact (le_max_iff.mp (abs_le_max_abs_abs hs.1 hs.2)).elim hy.of_abs_le hx.of_abs_le
    · exact (le_max_iff.mp (abs_le_max_abs_abs hs.1 hs.2)).elim hx.of_abs_le hy.of_abs_le
  simpa only [zero_add] using (pa s ps).mul hp

theorem OneVar.price (h : OneVar u) {x : K} (hx : Price 0 x) :
    Price 0 (u x) := by
  simpa only [sub_add_cancel] using (h.lips hx .zero (hx.sub .zero)).add h.base

theorem via (hf : Lento w D f) (h : OneVar u)
    (hol : ∀ x ∈ D, Hol u (disc w (f x))) :
    Lento w D (fun x => u (f x)) where
  lifts := hf.lifts.post h.lifts
  price hx := h.price (hf.price hx)
  lips hx hy hz := h.lips (hf.price hx) (hf.price hy) (hf.lips hx hy hz)
  local_hol hx := (hol _ hx).comp (hf.local_hol hx)
    (fun _ hy => hf.close hy.2 hx hy.1)

variable [ArcTheory]

theorem coeff (hf : Lento w D f) (h : UniformZ w u)
    (base : Limited (u 0)) (dif : ∀ s, Limited (difZ u s 1)) :
    Lento w D (fun x => u (f x)) :=
  hf.via ⟨h.lifts, base.price, fun s => ⟨_, (h.holAt s).hasDifZ 1, fun _ => (dif s).price⟩⟩
    (fun _ _ => h.hol _)

theorem via_six (hf : Lento w D f) (h : UniformZ w u) (b : Plane.LimitedSix u) :
    Lento w D (fun x => u (f x)) :=
  hf.coeff h (b.value 0) b.dif

theorem via_dif [TransferTheory] [FilterTheory]
    (hf : Lento w D f) (h : UniformZ w u) (b : Plane.LimitedSix u) :
    Lento w D (fun x => difZ u (f x) 1) := by
  refine hf.coeff (h.difZ_dir 1) (b.dif 0) (fun s => ?_)
  simpa only [iterZ_succ, iterZ_zero] using b.iter 2 (by decide) s

variable [PlaneTheory] {p : Plane} (hp : p.Valid w)
include hp

theorem rho (hf : Lento w D f) : Lento w D (fun x => p.ρ (f x)) :=
  hf.via_six hp.ρ_reg.uniform hp.bounds.ρ

theorem viaA (hf : Lento w D f) : Lento w D (fun x => p.A (f x)) :=
  hf.via_six hp.A_reg.uniform hp.bounds.A

theorem viaB (hf : Lento w D f) : Lento w D (fun x => p.B (f x)) :=
  hf.via_six hp.B_reg.uniform hp.bounds.B

theorem viaC (hf : Lento w D f) : Lento w D (fun x => p.C (f x)) :=
  hf.via_six hp.C_reg.uniform hp.bounds.C

theorem viad (hf : Lento w D f) : Lento w D (fun x => p.d (f x)) :=
  hf.via_six hp.calculus.d.uniform hp.bounds.d

theorem viaD (hf : Lento w D f) : Lento w D (fun x => p.D (f x)) :=
  hf.via_six hp.calculus.D_uniform hp.bounds.D

theorem viaE (hf : Lento w D f) : Lento w D (fun x => p.E (f x)) :=
  hf.via_six hp.calculus.E.uniform hp.bounds.E

theorem clock (hf : Lento w D f) : Lento w D (fun x => p.ψ (f x)) := by
  apply hf.coeff hp.calculus.ψ_uniform
  · rw [hp.calculus.ψ_odd.map_zero]; exact .zero
  · intro s
    rw [hp.calculus.ψ_dif, div_eq_mul_inv]
    exact .mul .one ((hp.bounds.ρ_unit s).pow _).inv.limited

theorem W (hf : Lento w D f) : Lento w D (fun x => p.W (f x)) := by
  apply hf.coeff hp.calculus.W_uniform
  · rw [hp.calculus.W_odd.map_zero]; exact .zero
  · intro s
    rw [hp.calculus.W_dif, div_eq_mul_inv]
    exact .sub (.mul .one ((hp.bounds.A_unit s).pow _).inv.limited)
      (.mul (hp.bounds.f.value s) (hp.bounds.ξ.value s))

theorem S (hf : Lento w D f) : Lento w D (fun x => p.S (f x)) := by
  apply hf.coeff hp.calculus.S_uniform
  · rw [hp.calculus.S_odd.map_zero]; exact .zero
  · intro s
    rw [hp.calculus.S_dif, div_eq_mul_inv]
    exact .mul (hp.bounds.B.value s) (hp.bounds.A_unit s).inv.limited

variable [TransferTheory] [FilterTheory]

theorem drho (hf : Lento w D f) : Lento w D (fun x => difZ p.ρ (f x) 1) :=
  hf.via_dif hp.ρ_reg.uniform hp.bounds.ρ

theorem difD (hf : Lento w D f) : Lento w D (fun x => difZ p.D (f x) 1) :=
  hf.via_dif hp.calculus.D_uniform hp.bounds.D

theorem difE (hf : Lento w D f) : Lento w D (fun x => difZ p.E (f x) 1) :=
  hf.via_dif hp.calculus.E.uniform hp.bounds.E

end

/-! ## Numerical helpers -/

theorem two_low : Low 0 (2 : K) :=
  ((Shadows.ofNat 2).exactPrice (by norm_num)).low

theorem low_mul {x y : K} (hx : Low 0 x) (hy : Low 0 y) : Low 0 (x * y) := by
  simpa only [zero_add] using hx.mul hy

theorem twice (hf : Lento w D f) : Lento w D (fun x => 2 * f x) :=
  (const (.ofNat 2)).mul hf

theorem half [ArcTheory] (hf : Lento w D f) : Lento w D (fun x => f x / 2) :=
  hf.div (.const (.ofNat 2)) fun _ _ => two_low

theorem halfC [ArcTheory] {f : A → KC} (hf : Lento w D f) : Lento w D (fun x => f x / 2) :=
  hf.div (.const (.ofNat 2)) fun _ _ => by simpa only [KC.ofK_ofNat] using two_low.ofK

theorem const_sgn (b) : Lento w D (fun _ => sgn b) :=
  .const (by cases b; exact .neg .one; exact .one)

section
variable {B S : Type} [Reps B S] [AddCommGroup B] [Prices B] [Arcs B]

theorem vec2 {a b : A → B} (ha : Lento w D a) (hb : Lento w D b) :
    Lento w D (fun x => ![a x, b x]) := by
  apply pi; intro i
  fin_cases i
  exact ha
  exact hb

theorem vec4 {a b c d : A → B} (ha : Lento w D a) (hb : Lento w D b)
    (hc : Lento w D c) (hd : Lento w D d) :
    Lento w D (fun x => ![a x, b x, c x, d x]) :=
  .pi <| Plane.byFour ha hb hc hd
end

/-! ## Geometry -/

variable {p : Plane} {u : A → K4} {a : A → Leg K} {z : A → Screen}

theorem q (ha : Lento w D a) : Lento w D (fun x => (a x).q) := ha.fst.fst

theorem y (ha : Lento w D a) : Lento w D (fun x => (a x).y) := ha.fst.snd.fst

theorem spin (ha : Lento w D a) : Lento w D (fun x => (a x).spin) := ha.fst.snd.snd

theorem I (ha : Lento w D a) : Lento w D (fun x => (a x).I) := ha.snd

section
variable [ArcTheory] [IntegrationTheory] [PlaneTheory] (hp : p.Valid w)
include hp

theorem div_rho (hf : Lento w D f) (hg : Lento w D g) :
    Lento w D (fun x => f x / p.ρ (g x)) :=
  hf.div (hg.rho hp) (fun _ _ => (hp.bounds.ρ_unit _).exactPrice.low)

theorem doScreen (hu : Lento w D u) : Lento w D (fun x => screen p (u x)) :=
  .vec2 ((hu.apply 2).div_rho hp (hu.apply 3)) (hu.apply 3)

theorem doShift (hu : Lento w D u) : Lento w D (fun x => shift p (u x)) :=
  (hu.apply 0).add (((hu.apply 3).viaD hp).mul ((hu.doScreen hp).apply 0))

theorem doX (hz : Lento w D z) : Lento w D (fun x => p.ρ (z x 1) * z x 0) :=
  ((hz.apply 1).rho hp).mul (hz.apply 0)

theorem doSlice (hz : Lento w D z) : Lento w D (fun x => slice p (z x)) :=
  .vec4 (.const .zero) (.const .zero) (hz.doX hp) (hz.apply 1)

theorem doZ (ha : Lento w D a) (hz : Lento w D z) :
    Lento w D (fun x => Z p (a x) (z x)) :=
  (hz.apply 0).sub (((hz.apply 1).viad hp).mul ha.y)

theorem doRad (ha : Lento w D a) (hz : Lento w D z) :
    Lento w D (fun x => rad p (a x) (z x)) :=
  ha.I.twice.sub ((ha.doZ hp hz).pow 2)

theorem doV [ElemTheory] (ha : Lento w D a) (hz : Lento w D z) (b)
    (h : ∀ x ∈ D, Interior p (a x) (z x)) :
    Lento w D (fun x => V p (a x) b (z x)) :=
  (const_sgn b).mul <|
    (ha.doRad hp hz).sqrt (fun x hx => (h x hx).gap.low) (fun x hx => (h x hx).pos.le)

theorem doCross (ha : Lento w D a) (hz : Lento w D z) :
    Lento w D (fun x => crossY p (a x) (z x)) :=
  let hs := hz.apply 1
  (ha.y.sub ((hs.viaB hp).mul (hz.doX hp))).div (hs.viaA hp)
    (fun _ _ => (hp.bounds.A_unit _).exactPrice.low)

variable [FilterTheory] [TransferTheory] {v : A → K}

theorem doShear (hu : Lento w D u) : Lento w D (fun x => shear p (u x)) :=
  let hs := hu.apply 3
  (hu.apply 1).add <|
    ((hs.drho hp).mul (hs.rho hp)).half.mul (((hu.doScreen hp).apply 0).pow 2)

theorem doPx (ha : Lento w D a) (hz : Lento w D z) (hv : Lento w D v) :
    Lento w D (fun x => px p (a x) (z x) (v x)) := by
  have hs := hz.apply 1
  exact ((hs.drho hp).mul (hz.apply 0)).add ((hv.add ((hs.viaD hp).mul ha.y)).div_rho hp hs)

theorem doPs (ha : Lento w D a) (hz : Lento w D z) (hv : Lento w D v) :
    Lento w D (fun x => ps p (a x) (z x) (v x)) :=
  let sum := ((ha.doPx hp hz hv).pow 2).add ((ha.doCross hp hz).pow 2)
  (sum.sub (((hz.apply 1).viaC hp).mul ((hz.doX hp).pow 2))).half.neg

theorem doMomentum (ha : Lento w D a) (hz : Lento w D z) (hv : Lento w D v) :
    Lento w D (fun x => momentum p (a x) (z x) (v x)) :=
  ha.q.smul (.vec4 ha.y (.const .one) (ha.doPx hp hz hv) (ha.doPs hp hz hv))

theorem doEta (ha : Lento w D a) (hz : Lento w D z) (hv : Lento w D v) :
    Lento w D (fun x => eta p (a x) (z x) (v x)) :=
  .vec4 ((ha.spin.mul ((hz.apply 1).viaA hp)).smul (.const .I))
    (.const .zero) (.const .one)
    ((ha.doPx hp hz hv).ofK.add ((ha.spin.mul (ha.doCross hp hz)).smul (.const .I))).neg

theorem doPolar (ha : Lento w D a) (hz : Lento w D z) (hv : Lento w D v) :
    Lento w D (fun x => polarization p (a x) (z x) (v x)) :=
  let one := (ha.doEta hp hz hv).apply
  .matrix fun i j => ((one i).mul (one j)).halfC

end

end Lento

namespace Beam

variable {p : Plane} {a : Leg K} {z : Screen}

theorem Interior.unit (hz : Interior p a z) (b) : ExactPrice 0 (V p a b z) := by
  have h := hz.gap.sqrt hz.pos.le
  rw [zero_div] at h
  cases b
  · simpa only [V, sgn, neg_one_mul] using h.neg
  · simpa only [V, sgn, one_mul] using h

/-- The factor in a branch amplitude outside its Maslov carrier. -/
def crumb (p : Plane) (a : Leg K) (z : Screen) (v : K) : KC :=
  KC.phase (a.spin * p.S (z 1)) /
    (2 * |a.q| * p.A (z 1) * p.ρ (z 1) * |v|).sqrt

theorem scone_eq (p : Plane) (a : Leg K) (l z v) :
    scone p a l z v = crumb p a z v * KC.phase (maslov a l v) := by
  rw [scone, KC.phase_add, crumb, div_mul_eq_mul_div]

theorem Interior.maslov_eq (hz : Interior p a z) (l b) :
    maslov a l (V p a b z) = -(a.q / |a.q| * sgn b * (K.pi * l / 2)) := by
  rw [maslov, branch_V hz.pos]

end Beam

variable {w : ℝ} {p : Plane} {D : Set A}

section
variable [ArcTheory] [IntegrationTheory] [PlaneTheory] [ElemTheory] (hp : p.Valid w)
include hp

theorem Lento.doCrumb {a : A → Leg K} {z : A → Screen} {v : A → K}
    (ha : Lento w D a) (hz : Lento w D z) (hv : Lento w D v)
    (lq : ∀ x ∈ D, Low 0 (a x).q) (lv : ∀ x ∈ D, Low 0 (v x)) :
    Lento w D (fun x => crumb p (a x) (z x) (v x)) := by
  have hs := hz.apply 1
  let f (x) := 2 * |(a x).q| * p.A (z x 1) * p.ρ (z x 1) * |v x|
  have ff : Lento w D f :=
    (((ha.q.abs lq).twice.mul (hs.viaA hp)).mul (hs.rho hp)).mul (hv.abs lv)
  have nn (x) : 0 ≤ f x :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
      (hp.A_pos _).le) (hp.ρ_pos _).le) (abs_nonneg _)
  have low (x : A) (hx : x ∈ D) : Low 0 (f x) :=
    low_mul (low_mul (low_mul (low_mul two_low (lq x hx).abs)
      (hp.bounds.A_unit _).exactPrice.low) (hp.bounds.ρ_unit _).exactPrice.low) (lv x hx).abs
  refine (ha.spin.mul (hs.S hp)).phase.div (ff.sqrt low (fun x _ => nn x)).ofK (fun x hx => ?_)
  simpa only [zero_div] using ((low x hx).sqrt (nn x)).ofK

end

/-! ## Stable domains -/

def Thick {B : Type} [Sub B] [Prices B] (D : Set B) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ∈ disc 0 x → y ∈ D

omit [Zoom] in
theorem Thick.disc {B : Type} [Sub B] [Prices B] {D : Set B} (h : Thick D)
    (hw : 0 ≤ w) (x) (hx : x ∈ D) : disc w x ⊆ D :=
  fun _ hy => h hx ((mem_disc.mp hy).mono hw)

omit [Zoom] in
theorem thick_price {B : Type} [AddCommGroup B] [Prices B] [PriceGroup B] :
    Thick {x : B | Price 0 x} := by
  intro x y hx hy
  change Price 0 y
  simpa only [sub_add_cancel] using (mem_disc.mp hy).price.add hx

theorem thick_pos_unit : Thick {x : K | 0 < x ∧ ExactPrice 0 x} := by
  rintro x y ⟨hx, hp⟩ hyd
  have hy := mem_disc.mp hyd
  have h := hy.abs_lt hp.low
  rw [abs_of_pos hx, abs_lt] at h
  exact ⟨by linarith only [h.1], thick_price hp.price hyd, by
    simpa only [add_sub_cancel] using hp.low.add hy⟩

theorem Lento.start : Lento w {x : A | Price 0 x} (fun x => x) := .id fun _ h => h

section
variable [ArcTheory] [IntegrationTheory] [PlaneTheory]
variable (hp : p.Valid w) {a : Leg K} (ha : Good a)
include hp ha

theorem thick_interior : Thick {z | Interior p a z} := by
  intro z y hz hy
  change Interior p a z at hz
  have py : Price 0 y := thick_price hz.price hy
  have cd := ((Lento.const ha.price).doRad hp .start).close py hz.price hy
  obtain ⟨pos, low⟩ := thick_pos_unit ⟨hz.pos, hz.gap⟩ cd
  exact ⟨py, pos, low⟩

theorem thick_regular : Thick {u | Regular p a u} := by
  intro u v hu hv
  have pv : Price 0 v := thick_price hu.1 hv
  exact ⟨pv, thick_interior hp ha hu.2 ((Lento.start.doScreen hp).close pv hu.1 hv)⟩

variable [ElemTheory]

theorem slow_scone (l b) :
    Slow w (fun z => scone p a l z (V p a b z)) (Interior p a) := by
  let D := {z | Interior p a z}
  have tz : Lento w D (fun z => z) := .id fun _ (hz : Interior ..) => hz.price
  have tv := (Lento.const ha.price).doV hp tz b (fun _ hz => hz)
  have tc := (Lento.const ha.price).doCrumb hp tz tv
    (fun _ _ => ha.charge.low) (fun _ (hz : Interior ..) => (hz.unit b).low)
  refine Lento.slow (D := D) ?_ ((thick_interior hp ha).disc hp.nonneg)
  refine (tc.mul (.const (.phase (-(a.q / |a.q| * sgn b * (K.pi * l / 2)))))).congr ?_
  intro z hz
  change Interior p a z at hz
  dsimp only
  rw [scone_eq, hz.maslov_eq]

end

/-! ## Scalar oscillator primitive

Positive action lets us use homogeneity for the calculus.
-/

namespace Beam

theorem lifts_integrand (I : K) : Lifts (fun z : K => (2*I - z^2).sqrt) :=
  ((LiftsOn.const _).sub (LiftsOn.id.pow 2)).sqrt

variable {I z : K}

theorem energy_scale (hI : 0 ≤ I) (t : K) : 2*I - (I.sqrt*t)^2 = I*(2 - t^2) := by
  rw [mul_pow, K.sq_sqrt hI]
  ring

theorem energy_normalized (hI : 0 < I) (z : K) :
    2 - (z / I.sqrt)^2 = (2*I - z^2) / I := by
  rw [div_pow, K.sq_sqrt hI.le, sub_div, mul_div_cancel_right₀ _ hI.ne']

variable [IntegrationTheory]

theorem primitive_unit (I z : K) :
    primitive I z = z * integralZ unitZ (fun t => (2*I - (z*t)^2).sqrt) := by
  rw [primitive, boxZ_eq_unitZ ((lifts_integrand I).mono (subset_univ _)),
    Cart.content_k]
  change (z - 0) * integralZ unitZ (fun t => (2*I - (0+(z-0)*t)^2).sqrt) = _
  simp only [sub_zero, zero_add]

theorem primitive_scale (hI : 0 ≤ I) (z : K) :
    primitive I (I.sqrt * z) = I * primitive 1 z := by
  rw [primitive_unit, primitive_unit]
  simp only [mul_assoc, energy_scale hI, K.sqrt_mul hI, mul_one, integralZ_const_mul]
  rw [mul_left_comm z, ← mul_assoc, ← sq, K.sq_sqrt hI]

theorem primitive_eq (hI : 0 < I) (z : K) :
    primitive I z = I * primitive 1 (z / I.sqrt) := by
  rw [← primitive_scale hI.le, mul_div_cancel₀ _ (K.sqrt_pos.mpr hI).ne']

theorem primitive_data : Lento.OneVar (primitive 1) where
  lifts := Plane.lifts_primitive (lifts_integrand _) _
  base := by
    rw [primitive, Plane.primitive_base (lifts_integrand _)]; exact .zero
  dif s := ⟨_, Plane.hasDif_primitive (lifts_integrand _) _ _, fun h => by
    have h2 : Price 0 (s^2) := by simpa only [mul_zero] using h.pow 2
    simpa only [mul_one, zero_div] using ((Price.ofNat 2).sub h2).sqrt⟩

theorem dif_primitive (z : K) :
    difZ (primitive 1) z 1 = (2 - z^2).sqrt := by
  have e : difZ (primitive 1) z 1 = (2*1-z^2).sqrt :=
    (Plane.hasDif_primitive (lifts_integrand 1) 0 z).difZ
  simpa only [mul_one] using e

theorem hol_primitive [ElemTheory] (hw : 0 ≤ w) (pz : Price 0 z) (low : Low 0 (2 - z^2)) :
    Hol (primitive 1) (disc w z) := by
  refine Plane.hol_primitive (lifts_integrand 1) ?_ 0
  let f (x : K) := 2*1 - x^2
  have tf : Lento w {x | Price 0 x} f :=
    .sub (.const (by rw [mul_one]; exact .ofNat _)) (Lento.start.pow 2)
  have h := (tf.slow (thick_price.disc hw)).hol (x := z) pz
  intro γ ag inside
  have price (t) (ht : t ∈ delta) : Price 0 (γ t) :=
    thick_price.disc hw z pz (inside ht)
  refine (h ag inside).sqrt (p := 0) ?_
    (fun t ht => (tf.price (price t ht)).sub (tf.price (price 0 zero_mem_delta)))
  have l : Low 0 (f z) := by simpa only [f, mul_one] using low
  have e := mem_disc.mp (tf.close (price 0 zero_mem_delta) pz (inside zero_mem_delta))
  simpa only [add_sub_cancel] using l.add (e.mono hw)

end Beam

namespace Beam.Interior

variable {a : Leg K} {z : Screen}

theorem rad_le : rad p a z ≤ 2 * a.I := sub_le_self _ (sq_nonneg _)

theorem I_pos (h : Interior p a z) : 0 < a.I :=
  pos_of_mul_pos_right (h.pos.trans_le rad_le) zero_le_two

theorem I_low (h : Interior p a z) : Low 0 a.I := by
  have l := Lento.low_mono h.gap.low h.pos.le rad_le
  have hh := l.div (Price.ofNat 2) (two_ne_zero)
  rwa [zero_sub, neg_zero, mul_div_cancel_left₀ _ two_ne_zero] at hh

theorem root_low (h : Interior p a z) : Low 0 a.I.sqrt := by
  simpa only [zero_div] using h.I_low.sqrt h.I_pos.le

theorem profile_low (h : Interior p a z) (pi : Price 0 a.I) :
    Low 0 (2 - (Z p a z / a.I.sqrt)^2) := by
  rw [energy_normalized h.I_pos]
  change Low 0 (rad p a z / a.I)
  simpa only [sub_zero] using h.gap.low.div pi h.I_pos.ne'

end Beam.Interior

section
variable [ArcTheory] [IntegrationTheory] [PlaneTheory] [ElemTheory]
variable (hp : p.Valid w) {a : A → Leg K} {z : A → Screen}
include hp

theorem Lento.primitive (ha : Lento w D a) (hz : Lento w D z)
    (hint : ∀ x ∈ D, Interior p (a x) (z x)) :
    Lento w D (fun x => Beam.primitive (a x).I (Z p (a x) (z x))) := by
  have tr := ha.I.sqrt (fun x hx => (hint x hx).I_low) (fun x hx => (hint x hx).I_pos.le)
  have tu := (ha.doZ hp hz).div tr (fun x hx => (hint x hx).root_low)
  have tp := tu.via primitive_data
    (fun x hx => hol_primitive hp.nonneg (tu.price hx) ((hint x hx).profile_low (ha.I.price hx)))
  exact (ha.I.mul tp).congr (fun x hx => (primitive_eq (hint x hx).I_pos _).symm)

theorem Lento.doEik (ha : Lento w D a) (hz : Lento w D z) (b)
    (hint : ∀ x ∈ D, Interior p (a x) (z x)) :
    Lento w D (fun x => eik p (a x) b (z x)) :=
  let hs := hz.apply 1
  let lead := (const_sgn b).mul (ha.primitive hp hz hint)
  (lead.sub (ha.I.mul (hs.clock hp))).sub
    ((ha.y.pow 2).half.mul (((hs.viad hp).mul (hs.viaD hp)).add (hs.W hp)))

theorem Lento.doStrip (ha : Lento w D a) (hz : Lento w D z) (b)
    (hint : ∀ x ∈ D, Interior p (a x) (z x)) :
    Lento w D (fun x => strip p (a x) b (z x)) :=
  ha.q.mul (ha.doEik hp hz b hint)

end

section
variable [ArcTheory] [IntegrationTheory] [PlaneTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable (hp : p.Valid w) {a : Leg K} (ha : Good a)
include hp ha

theorem ray_of_eikonal (eq : ∀ b u, Regular p a u → ∀ v,
    difZ (full p a b) u v =
      momentum p a (screen p u) (V p a b (screen p u)) ⬝ᵥ v) :
    RayFacts p w a where
  interior h := thick_interior hp ha h
  regular h := thick_regular hp ha h
  Z := ((Lento.const ha.price).doZ hp .start).slow (thick_price.disc hp.nonneg)
  rad := ((Lento.const ha.price).doRad hp .start).slow (thick_price.disc hp.nonneg)
  momentum :=
    ((Lento.const ha.price).doMomentum hp Lento.start.fst Lento.start.snd).slow
      (thick_price.disc hp.nonneg)
  polarization :=
    ((Lento.const ha.price).doPolar hp Lento.start.fst Lento.start.snd).slow
      (thick_price.disc hp.nonneg)
  velocity b := by
    refine Lento.slow ?_ ((thick_interior hp ha).disc hp.nonneg)
    exact (Lento.const ha.price).doV hp (.id fun _ hz => hz.1) b (fun _ hz => hz)
  unit b _ hz := hz.unit b
  maslov l b _ hz := hz.maslov_eq l b
  scone := slow_scone hp ha
  strip b := by
    refine Lento.slow ?_ ((thick_interior hp ha).disc hp.nonneg)
    exact (Lento.const ha.price).doStrip hp (.id fun _ hz => hz.1) b (fun _ hz => hz)
  full b := by
    refine Lento.slow ?_ ((thick_regular hp ha).disc hp.nonneg)
    let D := {u | Regular p a u}
    have hu : Lento w D (fun x => x) := .id fun _ h => h.1
    have ta : Lento w D (fun _ => a) := .const ha.price
    have ts := ta.doStrip hp (hu.doScreen hp) b (fun _ h => h.2)
    exact (ts.add (ta.q.mul (hu.doShear hp))).add ((ta.q.mul ta.y).mul (hu.doShift hp))
  eikonal b {u} := eq b u

end

/-! ## Total-phase geometry -/

open scoped Matrix

variable {N : ℕ}

namespace Lento

theorem mat₂ {f g h j : A → K} (hf : Lento w D f) (hg : Lento w D g)
    (hh : Lento w D h) (hj : Lento w D j) :
    Lento w D (fun x => !![f x, g x; h x, j x]) :=
  vec2 (vec2 hf hg) (vec2 hh hj)

theorem single {f : A → K} (hf : Lento w D f) (i j : Fin 2) :
    Lento w D (fun x => Matrix.single i j (f x)) := by
  refine matrix fun a b => ?_
  simp only [Matrix.single, Matrix.of_apply]
  split
  · exact hf
  · exact .const .zero

theorem mulVec {f : A → Square} {g : A → Screen}
    (hf : Lento w D f) (hg : Lento w D g) : Lento w D (fun x => f x *ᵥ g x) :=
  pi fun i => .sum fun j => (hf.entry i j).mul (hg.apply j)

variable {e : A → Event K N} {k : A → Shape K N} {z : A → Screen}

theorem position (he : Lento w D e) : Lento w D (fun x => (e x).X) := he.fst.fst

theorem time (he : Lento w D e) : Lento w D (fun x => (e x).s) := he.fst.snd

theorem speed (he : Lento w D e) (i) : Lento w D (fun x => (e x).V i) := he.snd.apply i

theorem doPoint (he : Lento w D e) : Lento w D (fun x => point (e x)) :=
  he.position.vec2 he.time

variable [ArcTheory] [IntegrationTheory] [PlaneTheory] (hp : p.Valid w)
include hp

theorem doRate {s : A → K} (hs : Lento w D s) : Lento w D (fun x => rate p (s x)) :=
  (const .one).div ((hs.rho hp).pow 2)
    (fun _ _ => ((hp.bounds.ρ_unit _).pow 2).exactPrice.low)

theorem doMap {s : A → K} (hs : Lento w D s) : Lento w D (fun x => Hits.map p (s x)) := by
  refine matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact .const .one
  · exact .const .zero
  · exact .const .zero
  · exact hs.doRate hp

theorem doCost {a : A → Leg K} {s v : A → K}
    (ha : Lento w D a) (hs : Lento w D s) (hv : Lento w D v) :
    Lento w D (fun x => p.dome.cost (a x) (s x) (v x)) :=
  let t := hs.viaD hp
  (ha.I.add ((t.mul ha.y).mul hv)).add <|
    (ha.y.pow 2).half.mul (((t.pow 2).add (hs.viaE hp)).sub ((hs.viad hp).pow 2))

theorem doCoeff (hk : Lento w D k) (he : Lento w D e) :
    Lento w D (fun x => Hits.coeff p (k x) (e x)) :=
  .vec2 (.sum fun i => (hk.apply i).q.mul (he.speed i))
    (.neg <| .sum fun i =>
      (hk.apply i).q.mul ((hk.apply i).doCost hp he.time (he.speed i)))

section
variable [TransferTheory] [FilterTheory]

theorem doBlock {X s y v : A → K} (hX : Lento w D X) (hs : Lento w D s)
    (hy : Lento w D y) (hv : Lento w D v) (low : ∀ x ∈ D, Low 0 (v x)) :
    Lento w D (fun x => (jet p (s x)).block (X x) (y x) (v x)) := by
  have d := hs.viad hp
  have d' := hs.viaD hp
  have r := (hs.rho hp).pow 2
  have d'' := r.mul (hs.difD hp)
  have E' := r.mul (hs.difE hp)
  have z := hX.sub (d.mul hy)
  have t := z.div hv low
  have mixed := (t.mul d').mul hy
  have c := (((d'.mul d'').add E'.half).sub (d.mul d')).mul (hy.pow 2)
  exact mat₂ (z.neg.div hv low) mixed mixed
    ((((d''.mul hy).mul hv).add (((d'.pow 2).mul (hy.pow 2)).mul t)).add c).neg

theorem doL (hk : Lento w D k) (he : Lento w D e)
    (low : ∀ x ∈ D, ∀ i, Low 0 ((e x).V i)) :
    Lento w D (fun x => (jet p (e x).s).L (k x) (e x)) :=
  .sum fun i => (hk.apply i).q.smul <|
    he.position.doBlock hp he.time (hk.apply i).y (he.speed i) (fun x hx => low x hx i)

theorem doSecond (hk : Lento w D k) (he : Lento w D e)
    (low : ∀ x ∈ D, ∀ i, Low 0 ((e x).V i)) :
    Lento w D (fun x => second p (k x) (e x)) := by
  have ht := he.time
  have m := ht.doMap hp
  have c := ((const (.neg (.ofNat 2))).mul (ht.drho hp)).div ((ht.rho hp).pow 3)
    (fun _ _ => ((hp.bounds.ρ_unit _).pow 3).exactPrice.low)
  exact ((m.mul (hk.doL hp he low)).mul m).add
    ((((hk.doCoeff hp he).apply 1).mul c).single 1 1)

end

variable [ElemTheory]

theorem doField (hk : Lento w D k) (hz : Lento w D z)
    (reg : ∀ x ∈ D, regular p (k x) (z x)) (b) :
    Lento w D (fun x => field p (k x) b (z x)) :=
  ((hz.apply 0).pair (hz.apply 1)).pair
    (.pi fun i => (hk.apply i).doV hp hz (b i) (fun x hx => reg x hx i))

theorem doPhi (hk : Lento w D k) (hz : Lento w D z)
    (reg : ∀ x ∈ D, regular p (k x) (z x)) (b) :
    Lento w D (fun x => phi p (k x) b (z x)) :=
  .sum fun i => (hk.apply i).doStrip hp hz (b i) (fun x hx => reg x hx i)

theorem doGrad (hk : Lento w D k) (hz : Lento w D z)
    (reg : ∀ x ∈ D, regular p (k x) (z x)) (b) :
    Lento w D (fun x => grad p (k x) b (z x)) :=
  ((hz.apply 1).doMap hp).mulVec (hk.doCoeff hp (hk.doField hp hz reg b))

theorem doHess [TransferTheory] [FilterTheory]
    (hk : Lento w D k) (hz : Lento w D z)
    (reg : ∀ x ∈ D, regular p (k x) (z x)) (b) :
    Lento w D (fun x => hess p (k x) b (z x)) :=
  hk.doSecond hp (hk.doField hp hz reg b)
    (fun x hx i => ((reg x hx i).unit (b i)).low)

end Lento

section
variable [ArcTheory] [IntegrationTheory] [PlaneTheory]
variable {k : Shape K N} (hp : p.Valid w) (hk : ∀ i, Good (k i))
include hp hk

theorem thick_screen : Thick {z | regular p k z} :=
  fun _ _ hz h i => thick_interior hp (hk i) (hz i) h

variable [ElemTheory] [TransferTheory] [FilterTheory]

theorem slow_total (b) :
    Slow w (phi p k b) (regular p k) ∧ Slow w (grad p k b) (regular p k) ∧
    Slow w (hess p k b) (regular p k) := by
  have th := (thick_screen hp hk).disc hp.nonneg
  let U := {z | regular p k z}
  have tk : Lento w U (fun _ => k) := .const (fun i => (hk i).price)
  have tz : Lento w U (fun x => x) := .id (fun _ hz => (hz (.inl 0)).price)
  exact ⟨(tk.doPhi hp tz (fun _ h => h) b).slow th,
    (tk.doGrad hp tz (fun _ h => h) b).slow th,
    (tk.doHess hp tz (fun _ h => h) b).slow th⟩

end

end

/-!
# Phase variation

Derivatives of junction phases (ADS, jfabric). In this part:

* Vary position, time and action on regular branches.
  For the stripped phase we get the velocity and reduced energy
  as in `Patterns`, and a "delay" (an angle variable).
* Differentiate again. In coordinates (X, ψ, I) the formulas are
  `FlowJet.block`, `FlowJet.col`, and a simple individual
  action curvature term. Later this gives the mixed critical-value
  Hessian via a Schur complement, for resolving collisions.
* Summation and time change give the calculus of `Hits`.
* Restoring all phases and differentiating in Penrose coordinates
  gives the physical null momentum (for `Beam`).
-/

namespace Variation
open scoped KArith

open ZoomCalc Beam Hits
open scoped Matrix

variable [Zoom]

-- Shortcut for algebra tactics.

local instance (priority := 3000) : CharZero K := inferInstance

/-! ## Per-leg data -/

section

variable (p : Plane) (a : Leg K) (b : Bool) (z : Screen)

/-- Eikonal clock gradient, i.e. gradient in (X, ψ). -/
def slot : Screen :=
  let v := V p a b z
  ![v, -p.dome.cost a (z 1) v]

/-- Action-column entry in clock gradient Hessian. -/
def spike : Screen :=
  (jet p (z 1)).col a.y (V p a b z)

/-- Second action derivative of eikonal. -/
def kink : K :=
  -Z p a z / (2 * a.I * V p a b z)

/-- Angular term from varying a signed primitive at fixed endpoint. -/
def angle (b : Bool) (I u v : K) : K :=
  (sgn b * primitive I u - u * v / 2) / I

/-- Action derivative (including the Floquet clock). -/
def delay : K :=
  angle b a.I (Z p a z) (V p a b z) - p.ψ (z 1)

end

/-! ## Primitive -/

variable {X : Type} [Add X] [SMul K X] {x t : X}

theorem times {g : X → K} {dg : K} (h : HasDifZ g x t dg) (c : K) :
    HasDifZ (fun x => c * g x) x t (c * dg) :=
  h.const_smul c

theorem half {g : X → K} {dg : K} (h : HasDifZ g x t dg) :
    HasDifZ (fun x => g x / 2) x t (dg / 2) := by
  simpa only [← div_eq_inv_mul] using times h (2⁻¹)

theorem squared {g : X → K} {dg : K} (h : HasDifZ g x t dg) :
    HasDifZ (fun x => g x ^ 2) x t (2 * g x * dg) := by simpa using h.pow 2

section

variable [IntegrationTheory]

theorem primitive_homogeneous (I u : K) :
    primitive I u = I * primitive 1 (u / I.sqrt) := by
  rcases lt_or_ge 0 I with h|h
  · exact primitive_eq h _
  have h0 (z : K) : (2 * I - z^2).sqrt = 0 :=
    K.sqrt_nonpos <| sub_nonpos.mpr <|
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two h).trans (sq_nonneg _)
  rw [K.sqrt_nonpos h, div_zero, primitive_unit, primitive_unit]
  simp only [h0, integralZ_zero, mul_zero, zero_mul]

theorem hasDif_profile (z : K) :
    HasDifZ (primitive 1) z 1 (2 - z^2).sqrt := by
  obtain ⟨_, h, _⟩ := primitive_data.dif z
  rwa [← dif_primitive z, h.difZ]

variable [ElemTheory] {I u : X → K} {di du : K}

theorem primitive_change (b : Bool) (hi : HasDifZ I x t di) (hu : HasDifZ u x t du)
    (h : 0 < I x) :
    let v := sgn b * (2*I x - u x^2).sqrt
    HasDifZ (fun x => sgn b * primitive (I x) (u x)) x t
      (v * du + angle b (I x) (u x) v * di) := by
  have hn := (K.sqrt_pos.mpr h).ne'
  have hw := hu.div (hi.sqrt h) hn
  dsimp only
  rw [angle, primitive_homogeneous (I x) (u x), show
        (fun x => sgn b * primitive (I x) (u x)) =
        (fun x => sgn b * (I x * primitive 1 (u x / (I x).sqrt))) from
        funext fun x => congrArg _ (primitive_homogeneous (I x) (u x))]
  refine (times (hi.mul ((hasDif_profile _).comp_k hw)) _).congr_value ?_
  have scale : 2 * I x - u x^2 = I x * (2 - (u x / (I x).sqrt)^2) := by
    rw [energy_normalized h, mul_div_cancel₀ _ h.ne']
  rw [smul_eq_mul, scale, K.sqrt_mul h.le]
  generalize primitive 1 _ = P
  generalize (2 - _ : K).sqrt = v
  have e := K.sq_sqrt h.le
  generalize (I x).sqrt = r at *
  rw [← e]
  field_simp [hn]
  karith

end

section
variable [ElemTheory] {I u : X → K} {di du : K}

theorem speed_change (b : Bool) (hi : HasDifZ I x t di) (hu : HasDifZ u x t du)
    (h : 0 < 2*I x - u x^2) :
    HasDifZ (fun x => sgn b * (2*I x - u x^2).sqrt) x t
      ((di - u x * du) / (sgn b * (2*I x - u x^2).sqrt)) := by
  refine (times (((times hi 2).sub (squared hu)).sqrt h) _).congr_value ?_
  rw [mul_assoc, ← mul_sub, mul_div_mul_left _ _ two_ne_zero]
  cases b <;> simp only [sgn, neg_one_mul, div_neg, one_mul]

variable [IntegrationTheory]

theorem angle_change (b : Bool) (hi : HasDifZ I x t di) (hu : HasDifZ u x t du)
    (h : 0 < I x) (hr : 0 < 2*I x - u x^2) :
    let v := fun x => sgn b * (2*I x - u x^2).sqrt
    HasDifZ (fun x => angle b (I x) (u x) (v x)) x t
      (du / v x + -(u x) / (2 * I x * v x) * di) := by
  intro v
  have hv : HasDifZ v x t ((di - u x * du) / v x) := speed_change b hi hu hr
  have hp : HasDifZ (fun x => sgn b * primitive (I x) (u x)) x t
      (v x * du + angle b (I x) (u x) (v x) * di) :=
    primitive_change b hi hu h
  refine ((hp.sub (half (hu.mul hv))).div hi h.ne').congr_value ?_
  have e : v x ^ 2 = 2*I x - u x^2 := by
    unfold v; rw [mul_pow, sq_sgn, one_mul, K.sq_sqrt hr.le]
  have hn : v x ≠ 0 := (sq_pos_iff.mp (e.symm ▸ hr))
  rw [angle]
  generalize (sgn b * _ - _ : K) = P
  linear_combination (norm := (field_simp [hn, h.ne']; karith))
    e * (du / (2 * I x * v x))

end

/-! ## Floquet time -/

variable {p : Plane} {w : ℝ}

theorem via [ArcTheory] {s : X → K} {ds : K} (hs : HasDifZ s x t ds)
    {u : K → K} (hu : HolAt u (s x)) :
    HasDifZ (fun x => u (s x)) x t (difZ u (s x) 1 * ds) := by
  rw [mul_comm]
  exact (hu.hasDifZ 1).comp_k hs

theorem map_zero (p : Plane) (s) (z : Screen) : (Hits.map p s *ᵥ z) 0 = z 0 := by
  simp [Hits.map, Matrix.mulVec_diagonal]

theorem map_one (p : Plane) (s) (z : Screen) : (Hits.map p s *ᵥ z) 1 = rate p s * z 1 := by
  simp [Hits.map, Matrix.mulVec_diagonal]

def potential (p : Plane) (s : K) : K := p.d s * p.D s + p.W s

def potentialDot (p : Plane) (s : K) : K := p.D s^2 + p.E s - p.d s^2

/-- Directional data for screen motion, recording derivatives in
the clock coordinates. -/
structure Clock (p : Plane) (z : X → Screen) (x t : X) (dz : Screen) : Prop where
  radius : HasDifZ (fun x => z x 0) x t (dz 0)
  time : HasDifZ (fun x => p.ψ (z x 1)) x t (dz 1)
  d : HasDifZ (fun x => p.d (z x 1)) x t (p.D (z x 1) * dz 1)
  D : HasDifZ (fun x => p.D (z x 1)) x t ((jet p (z x 1)).DDot * dz 1)
  E : HasDifZ (fun x => p.E (z x 1)) x t ((jet p (z x 1)).EDot * dz 1)
  pot : HasDifZ (fun x => potential p (z x 1)) x t (potentialDot p (z x 1) * dz 1)

section
variable [PlaneTheory] (hp : p.Valid w)
include hp

theorem chain_potential (s) :
    difZ p.d s 1 * p.D s + p.d s * difZ p.D s 1 + difZ p.W s 1 =
      potentialDot p s * rate p s := by
  rw [hp.calculus.d_dif, hp.calculus.D_dif, hp.calculus.W_dif,
    potentialDot, Plane.E, rate, Plane.d]
  field_simp [(hp.ρ_pos s).ne', (hp.A_pos s).ne']
  karith

variable [ArcTheory]

theorem potential_change (s : K) :
    HasDifZ (potential p) s 1 (potentialDot p s * rate p s) := by
  rw [← chain_potential hp]
  exact (((hp.calculus.d.holAt s).hasDifZ _).mul
    ((hp.calculus.D_uniform.holAt s).hasDifZ _)).add
    ((hp.calculus.W_uniform.holAt s).hasDifZ _)

theorem clock {z : X → Screen} {dz : Screen} (hz : HasDifZ z x t dz) :
    Clock p z x t (Hits.map p (z x 1) *ᵥ dz) := by
  have hs := hz.apply 1
  have cancel (c : K) :
      p.ρ (z x 1)^2 * c * (rate p (z x 1) * dz 1) = c * dz 1 := by
    rw [mul_comm _ c, mul_assoc, rate, ← mul_assoc _ _ (dz 1),
      mul_one_div_cancel (pow_ne_zero 2 (hp.ρ_pos _).ne'), one_mul]
  constructor
  · rw [map_zero]; exact hz.apply 0
  · rw [map_one, rate, ← hp.calculus.ψ_dif]
    exact via hs (hp.calculus.ψ_uniform.holAt _)
  · rw [map_one, ← mul_assoc, rate, ← mul_div_assoc, mul_one, ← hp.calculus.d_dif]
    exact via hs (hp.calculus.d.holAt _)
  · simp only [map_one, jet, cancel]
    exact via hs (hp.calculus.D_uniform.holAt _)
  · simp only [map_one, jet, cancel]
    exact via hs (hp.calculus.E.holAt _)
  · rw [map_one, ← mul_assoc, mul_comm _ (dz 1)]
    exact (potential_change hp _).comp_k hs

end

/-- Leg variation, with just the action changing to first order.
(Spin irrelevant.) -/
structure Slide (a : X → Leg K) (x t : X) (di : K) : Prop where
  y : HasDifZ (fun x => (a x).y) x t 0
  q : HasDifZ (fun x => (a x).q) x t 0
  I : HasDifZ (fun x => (a x).I) x t di

theorem Slide.fixed (a : Leg K) : Slide (fun _ => a) x t 0 :=
  ⟨.const _, .const _, .const _⟩

theorem right {f g : X → K} {c} (hf : HasDifZ f x t c) (hg : HasDifZ g x t 0) :
    HasDifZ (fun x => f x * g x) x t (c * g x) :=
  (hf.mul hg).congr_value (by rw [mul_zero, add_zero])

theorem left {f g : X → K} {c} (hf : HasDifZ f x t 0) (hg : HasDifZ g x t c) :
    HasDifZ (fun x => f x * g x) x t (f x * c) :=
  (hf.mul hg).congr_value (by rw [zero_mul, zero_add])

variable {a : X → Leg K} {di : K} {z : X → Screen} {dz : Screen}

theorem Slide.pitch2 (ha : Slide a x t di) :
    HasDifZ (fun x => (a x).y ^ 2 / 2) x t 0 := by
  simpa only [mul_zero, zero_div] using half (squared ha.y)

section

variable (ha : Slide a x t di) (hz : Clock p z x t dz)

include ha hz

theorem center :
    HasDifZ (fun x => Z p (a x) (z x)) x t
      (dz 0 - p.D (z x 1) * dz 1 * (a x).y) :=
  hz.radius.sub (right hz.d ha.y)

variable [ElemTheory] {b : Bool}

theorem velocity (b : Bool) (h : Interior p (a x) (z x)) :
    HasDifZ (fun x => V p (a x) b (z x)) x t
      ((di - Z p (a x) (z x) * (dz 0 - p.D (z x 1) * dz 1 * (a x).y)) / V p (a x) b (z x)) :=
  speed_change b ha.I (center ha hz) h.pos

variable [IntegrationTheory]

theorem lead (h : Interior p (a x) (z x)) :
    HasDifZ (fun x => eik p (a x) b (z x)) x t
      (slot p (a x) b (z x) ⬝ᵥ dz + delay p (a x) b (z x) * di) := by
  have h0 := primitive_change b ha.I (center ha hz) h.I_pos
  let v := V p (a x) b (z x)
  change HasDifZ _ _ _ (v * _ + angle b _ _ v * di) at h0
  refine ((h0.sub (ha.I.mul hz.time)).sub (left ha.pitch2 hz.pot)).congr_value ?_
  simp only [slot, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    delay, Dome.cost, Plane.dome]
  rw [← potentialDot]
  karith

theorem stripped (h : Interior p (a x) (z x)) :
    HasDifZ (fun x => strip p (a x) b (z x)) x t
      ((a x).q * (slot p (a x) b (z x) ⬝ᵥ dz + delay p (a x) b (z x) * di)) :=
  left ha.q (lead ha hz h)

theorem delay_change (h : Interior p (a x) (z x)) :
    HasDifZ (fun x => delay p (a x) b (z x)) x t
      (spike p (a x) b (z x) ⬝ᵥ dz + kink p (a x) b (z x) * di) := by
  have h0 : HasDifZ
      (fun x => angle b (a x).I (Z p (a x) (z x)) (V p (a x) b (z x))) x t
      ((dz 0 - p.D (z x 1) * dz 1 * (a x).y) / V p (a x) b (z x) +
        kink p (a x) b (z x) * di) :=
    angle_change b ha.I (center ha hz) h.I_pos h.pos
  refine (h0.sub hz.time).congr_value ?_
  simp only [spike, jet, FlowJet.col, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  karith

end

theorem slot_change [ElemTheory]
    (ha : Slide a x t di) (hz : Clock p z x t dz) (b) (h : Interior p (a x) (z x)) :
    HasDifZ (fun x => slot p (a x) b (z x)) x t
      ((jet p (z x 1)).block (z x 0) (a x).y (V p (a x) b (z x)) *ᵥ dz +
        di • spike p (a x) b (z x)) := by
  have hv := velocity ha hz b h
  have hm := ha.I.add ((right hz.D ha.y).mul hv)
  have hn := left ha.pitch2 (((squared hz.D).add hz.E).sub (squared hz.d))
  have hd : ∀ s, (jet p s).d = p.d s := fun _ => rfl
  have hD : ∀ s, (jet p s).D = p.D s := fun _ => rfl
  apply hasDifZ_pi_iff.mpr
  refine Fin.forall_fin_two.mpr ⟨hv.congr_value ?_, (hm.add hn).neg.congr_value ?_⟩
  all_goals
    simp only [Pi.add_apply, spike, FlowJet.block, Matrix.mulVec, Matrix.of_apply,
      dotProduct, Fin.sum_univ_two, FlowJet.col, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    simp only [FlowJet.mixed, FlowJet.tt, FlowJet.xx, hd, hD]
    rw [← Z]
    karith

/-! ## Summing in Floquet time -/

variable {N : ℕ}

/-- Total clock gradient. -/
def force (p : Plane) (k : Shape K N) (b : Branch N) (z : Screen) : Screen :=
  Hits.coeff p k (field p k b z)

theorem force_eq (p : Plane) (k : Shape K N) (b : Branch N) (z : Screen) :
    force p k b z = ∑ i, (k i).q • slot p (k i) (b i) z := by
  apply funext
  rw [Fin.forall_fin_two]
  simp only [force, Hits.coeff, Finset.sum_apply, Pi.smul_apply, slot, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, Finset.sum_neg_distrib,
    field_V, field_s, and_self]

section

variable [ElemTheory]
variable {k : X → Shape K N} {d : Quire N → K}
variable (hk : ∀ i, Slide (fun x => k x i) x t (d i))
variable (hz : Clock p z x t dz) (hr : regular p (k x) (z x))
include hk hz hr

theorem phi_change [IntegrationTheory] (b : Branch N) :
    HasDifZ (fun x => phi p (k x) b (z x)) x t
      (force p (k x) b (z x) ⬝ᵥ dz +
        ∑ i, (k x i).q * (delay p (k x i) (b i) (z x) * d i)) := by
  refine (HasDifZ.sum (fun i _ => stripped (hk i) hz (b := b i) (hr i))).congr_value ?_
  rw [force_eq]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, Finset.sum_add_distrib]

theorem force_change (b : Branch N) :
    HasDifZ (fun x => force p (k x) b (z x)) x t
      (((jet p (z x 1)).L (k x) (field p (k x) b (z x))) *ᵥ dz +
        ∑ i, (k x i).q • d i • spike p (k x i) (b i) (z x)) := by
  simp only [force_eq]
  refine (HasDifZ.sum (fun i _ =>
    (hk i).q.smul (slot_change (hk i) hz (b i) (hr i)))).congr_value ?_
  simp only [FlowJet.L, field_X, field_V, Matrix.sum_mulVec, Matrix.smul_mulVec, zero_smul,
    zero_add, smul_add, Finset.sum_add_distrib]

end

/-! ## Screen calculus -/

section
variable [ArcTheory] (hp : p.Valid w)
include hp

theorem rate_change {s : X → K} {ds} (hs : HasDifZ s x t ds) :
    HasDifZ (fun x => rate p (s x)) x t (-2 * difZ p.ρ (s x) 1 / p.ρ (s x)^3 * ds) := by
  have hd := squared (via hs (hp.ρ_reg.holAt _))
  refine ((HasDifZ.const (1 : K)).div hd (pow_ne_zero _ (hp.ρ_pos _).ne')).congr_value ?_
  rw [zero_mul, one_mul, zero_sub]
  field_simp [(hp.ρ_pos (s x)).ne']

variable [ElemTheory] [PlaneTheory]
variable {k : Shape K N} {z : Screen} (hz : regular p k z)
include hz

theorem phase_gradient [IntegrationTheory] (b : Branch N) (t) :
    HasDifZ (phi p k b) z t (grad p k b z ⬝ᵥ t) := by
  refine (phi_change (fun i => Slide.fixed (k i)) (clock hp HasDifZ.id) hz b).congr_value ?_
  simp only [mul_zero, Finset.sum_const_zero, add_zero, grad, force]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Hits.map, Matrix.diagonal_transpose]

theorem gradient_change (b : Branch N) (t) :
    HasDifZ (grad p k b) z t (hess p k b z *ᵥ t) := by
  have ff := force_change (fun i => Slide.fixed (k i))
    (clock hp (HasDifZ.id (x := z) (v := t))) hz b
  simp only [zero_smul, smul_zero, Finset.sum_const_zero, add_zero] at ff
  rw [hess, second, field_s, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  apply hasDifZ_pi_iff.mpr
  rw [Fin.forall_fin_two]
  simp only [grad, Pi.add_apply, map_zero, map_one]
  rw [Matrix.single_mulVec, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.zero_apply, add_zero]
  have hs := rate_change hp ((HasDifZ.id (x := z) (v := t)).apply 1)
  refine ⟨ff.apply 0, (hs.mul (ff.apply 1)).congr_value ?_⟩
  rw [add_comm, mul_comm _ (force _ _ _ _ _), ← mul_assoc (force _ _ _ _ _)]
  rfl

end

theorem calculus [ArcTheory] [ElemTheory] [PlaneTheory] [IntegrationTheory] [TransferTheory]
    [FilterTheory] (hp : p.Valid w) {k : Shape K N} (hk : ∀ i, Good (k i)) (b : Branch N) :
    Calculus p k w b :=
  let ⟨h1, h2, h3⟩ := slow_total hp hk b
  ⟨h1, h2, h3, fun hz t => (phase_gradient hp hz b t).difZ,
    fun hz t => (gradient_change hp hz b t).difZ⟩

/-! ## Physical phase

Undoing the clock and restoring the shear puts the stripped
reduced energy onto the physical null cone.
-/

def drift (p : Plane) (z : Screen) : K :=
  difZ p.ρ (z 1) 1 * z 0

/-- Time derivative of the shear correction, holding X fixed. -/
def accel (p : Plane) (z : Screen) : K :=
  let s := z 1
  (difZ (fun t => difZ p.ρ t 1) s 1 * p.ρ s + (difZ p.ρ s 1)^2) / 2 * (z 0)^2

def step (p : Plane) (z : Screen) (r : K4) : K :=
  (r 2 - drift p z * r 3) / p.ρ (z 1)

section
variable (hp : p.Valid w)
include hp

theorem step_eq (z : Screen) (r : K4) :
    p.ρ (z 1) * step p z r = r 2 - drift p z * r 3 :=
  mul_div_cancel₀ _ (hp.ρ_pos _).ne'

theorem px_eq (a z v) :
    px p a z v * p.ρ (z 1) = drift p z * p.ρ (z 1) + v + p.D (z 1) * a.y := by
  rw [px, add_mul, div_mul_cancel₀ _ (hp.ρ_pos _).ne', ← add_assoc]; rfl

theorem ps_eq [PlaneTheory] (a z v) (h : v^2 = rad p a z) :
    px p a z v * drift p z + ps p a z v =
      -p.dome.cost a (z 1) v * rate p (z 1) +
        accel p z + a.y * difZ p.D (z 1) 1 * z 0 := by
  have h' := eq_sub_of_add_eq (hp.width (z 1))
  simp only [ps, px, crossY, drift, Dome.cost, Plane.dome, Plane.E, accel, h',
    rate, hp.calculus.D_dif, Plane.k, Plane.f]
  change v^2 = 2 * a.I - (z 0 - p.d (z 1) * a.y)^2 at h
  rw [show a.I = (v^2 + (z 0 - p.d (z 1) * a.y)^2)/2 by karith [h]]
  field_simp [(hp.ρ_pos (z 1)).ne', (hp.A_pos (z 1)).ne']
  karith

def shearStep (p : Plane) (z : Screen) (r : K4) : K :=
  r 1 + accel p z * r 3 + drift p z * p.ρ (z 1) * step p z r

def shiftStep (p : Plane) (z : Screen) (r : K4) : K :=
  r 0 + difZ p.D (z 1) 1 * z 0 * r 3 + p.D (z 1) * step p z r

/-- Combining the radial, time, shear and shift derivatives per unit charge. -/
theorem phase_step [PlaneTheory] (a z v) (h : v^2 = rad p a z) (r : K4) :
    (v * step p z r + -p.dome.cost a (z 1) v * (rate p (z 1) * r 3)) +
      shearStep p z r + a.y * shiftStep p z r =
    ![a.y, 1, px p a z v, ps p a z v] ⬝ᵥ r := by
  simp only [dotProduct, Fin.sum_univ_four, Plane.getFour, shearStep, shiftStep, one_mul]
  karith [ps_eq hp a z v h * r 3, px_eq hp a z v * step p z r, step_eq hp z r * px p a z v]

variable [ArcTheory]

theorem drho (u r : K4) :
    HasDifZ (fun u => p.ρ (u 3)) u r (difZ p.ρ (u 3) 1 * r 3) :=
  via ((HasDifZ.id (x := u) (v := r)).apply 3) (hp.ρ_reg.holAt _)

theorem screen_change (u r : K4) :
    HasDifZ (screen p) u r ![step p (screen p u) r, r 3] := by
  have i := HasDifZ.id (x := u) (v := r)
  apply hasDifZ_pi_iff.mpr
  refine Fin.forall_fin_two.mpr ⟨?_, i.apply 3⟩
  refine ((i.apply 2).div (drho hp u r) (hp.ρ_pos _).ne').congr_value ?_
  simp only [Matrix.cons_val_zero, step, drift, screen, Matrix.cons_val_one]
  field_simp [(hp.ρ_pos (u 3)).ne']

theorem shear_change [TransferTheory] [FilterTheory] (u r : K4) :
    HasDifZ (shear p) u r (shearStep p (screen p u) r) := by
  have i := HasDifZ.id (x := u) (v := r)
  have h' := via (i.apply 3) ((hp.ρ_reg.uniform.difZ_dir 1).holAt _)
  have hd := half (h'.mul (drho hp u r))
  have hX := squared ((screen_change hp u r).apply 0)
  refine ((i.apply 1).add (hd.mul hX)).congr_value ?_
  have e : screen p u 1 = u 3 := rfl
  simp only [shearStep, accel, drift, e, Matrix.cons_val_zero]
  karith

variable [PlaneTheory]

theorem shift_change (u r : K4) :
    HasDifZ (shift p) u r (shiftStep p (screen p u) r) := by
  have i := HasDifZ.id (x := u) (v := r)
  have hD := via (i.apply 3) (hp.calculus.D_uniform.holAt _)
  refine ((i.apply 0).add (hD.mul ((screen_change hp u r).apply 0))).congr_value ?_
  rw [shiftStep, ← add_assoc, mul_right_comm]
  rfl

theorem eikonal [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
    (a b u) (h : Regular p a u) (r) :
    difZ (full p a b) u r =
      momentum p a (screen p u) (V p a b (screen p u)) ⬝ᵥ r := by
  have clk := clock hp (screen_change hp u r)
  have lead := stripped (Slide.fixed a) clk (b := b) h.2
  have shear := times (shear_change hp u r) a.q
  have shift := times (shift_change hp u r) (a.q * a.y)
  refine (((lead.add shear).add shift).congr_value ?_).difZ
  rw [momentum, smul_dotProduct, smul_eq_mul,
    ← phase_step hp a (screen p u) _ (V_sq h.2.pos.le b)]
  rw [mul_zero, add_zero, ← mul_add, mul_assoc a.q a.y, ← mul_add]
  simp only [dotProduct, Fin.sum_univ_two, map_zero, map_one]
  rfl

end

/-! ## Curvature at a critical point

Stay in one set of branches, with actions varying. Differentiating
criticality determines the induced position change via the matrix L.
The resulting derivative of the delay vector contains the Schur term.

In the chirp argument we will need mixed finite differences rather than
derivatives. Using MVT twice on a family with two variation parameters
gives an exact formula with the curvature matrix at an intermediate
critical point.
-/

section

variable {F : Type} [Field F] (j : FlowJet F) (k : Shape F N) (e : Event F N)

/-- Diagonal term (cf. `kink`). -/
def diagonalEntry (i : Quire N) : F :=
  -(e.X - j.d * (k i).y) / (2 * (k i).I * e.V i)

/-- Hessian w.r.t. actions at a critical point. -/
def curvature : Matrix (Quire N) (Quire N) F :=
  Matrix.of fun i l =>
    (k i).q * ((if i = l then diagonalEntry j k e i else 0) -
      j.schur k e i l * (k l).q)

def impulse (d : Quire N → F) : Fin 2 → F :=
  ∑ i, (k i).q • d i • j.col (k i).y (e.V i)

/-- Solve differentiated criticality in clock coordinates. -/
def response (d : Quire N → F) : Fin 2 → F :=
  -((j.L k e)⁻¹ *ᵥ impulse j k e d)

omit [Zoom] in
theorem bend (d : Quire N → F) (i) :
    (k i).q * (j.col (k i).y (e.V i) ⬝ᵥ response j k e d + diagonalEntry j k e i * d i) =
      (curvature j k e *ᵥ d) i := by
  conv_rhs => rw [Matrix.mulVec, dotProduct]
  simp only [curvature, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [response, dotProduct_neg, impulse, Matrix.mulVec_sum, Matrix.mulVec_smul,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, FlowJet.schur]
  rw [add_comm, ← sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, mul_comm ((k x).q * d x), mul_assoc]

omit [Zoom] in
theorem response_eq {z : Fin 2 → F} {d : Quire N → F}
    (hn : (j.L k e).det ≠ 0) (h : j.L k e *ᵥ z + impulse j k e d = 0) :
    z = response j k e d := by
  apply eq_neg_of_add_eq_zero_left
  have h' := congrArg ((j.L k e)⁻¹ *ᵥ ·) h
  simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec,
    Matrix.mulVec_zero] using h'

end

open Set

/-- Families along a limited segment (with margin), with constant
action velocities `d`. -/
structure Route (p : Plane) (w : ℝ) (k : K → Shape K N) (z : K → Screen)
    (b : Branch N) (d : Quire N → K) : Prop where
  shapes : Lento w {x | Limited x} k
  points : Lento w {x | Limited x} z
  regular (x : K) : Limited x → Hits.regular p (k x) (z x)
  stationary (x : K) : Limited x → force p (k x) b (z x) = 0
  det (x : K) : Limited x →
    ((jet p (z x 1)).L (k x) (field p (k x) b (z x))).det ≠ 0
  actions (x : K) : Limited x → ∀ i, Slide (fun x => k x i) x 1 (d i)

/-- Action gradient of the critical value. -/
def arrival (p : Plane) (k : Shape K N) (b : Branch N) (z : Screen) (i : Quire N) : K :=
  (k i).q * delay p (k i) (b i) z

/-- Hessian in actions. -/
def bendMatrix (p : Plane) (k : Shape K N) (b : Branch N) (z : Screen) :=
  curvature (jet p (z 1)) k (field p k b z)

theorem thick_limited : Thick {x : K | Limited x} := by
  intro x y hx hy
  change Limited y
  simpa only [sub_add_cancel] using (mem_disc.mp hy).shadows.limited.add hx

namespace Route

variable [ArcTheory] [PlaneTheory] (hp : p.Valid w)
variable {k : K → Shape K N} {z : K → Screen} {b : Branch N} {d : Quire N → K}
variable (g : Route p w k z b d)
variable {x : K}
include hp g

theorem has_clock (hx : Limited x) :
    ∃ dz, Clock p z x 1 dz := by
  have h : HolAt z x :=
    ⟨w, (g.points.slow (thick_limited.disc hp.nonneg)).hol hx⟩
  exact ⟨_, clock hp (h.hasDifZ 1)⟩

variable [ElemTheory]

/-- Motion in the screen clock solved from the stationary condition. -/
theorem motion (hx : Limited x) :
    Clock p z x 1
      (response (jet p (z x 1)) (k x) (field p (k x) b (z x)) d) := by
  obtain ⟨dz, hz⟩ := g.has_clock hp hx
  have df := force_change (g.actions x hx) hz (g.regular x hx) b
  have flat := df.congr (g := fun _ => (0 : Screen)) (by
    refine eventually_nhdsZ_iff.mpr ⟨1, fun y hy => g.stationary y ?_⟩
    exact thick_limited hx ⟨_, zero_lt_one, hy⟩)
  rw [← response_eq _ _ _ (g.det x hx) (flat.uniq (.const _))]
  exact hz

variable [IntegrationTheory]

theorem change_arrival (hx : Limited x) :
    HasDifZ (fun x => arrival p (k x) b (z x)) x 1 (bendMatrix p (k x) b (z x) *ᵥ d) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  rw [bendMatrix, ← bend]
  exact left (g.actions x hx i).q
    (delay_change (g.actions x hx i) (g.motion hp hx) (g.regular x hx i))

theorem change_phi (hx : Limited x) :
    HasDifZ (fun x => phi p (k x) b (z x)) x 1 (d ⬝ᵥ arrival p (k x) b (z x)) := by
  obtain ⟨_, hz⟩ := g.has_clock hp hx
  refine (phi_change (g.actions x hx) hz (g.regular x hx) b).congr_value ?_
  rw [g.stationary x hx, zero_dotProduct, zero_add, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [arrival, ← mul_assoc, mul_comm _ (d i)]

theorem tone_phi : Lento w {x | Limited x} (fun x => phi p (k x) b (z x)) :=
  g.shapes.doPhi hp g.points g.regular b

theorem tone_arrival : Lento w {x | Limited x} (fun x => arrival p (k x) b (z x)) := by
  refine .pi fun i => ?_
  have r := g.shapes.apply i
  have h x hx := g.regular x hx i
  have pr := (Lento.const_sgn (b i)).mul (r.primitive hp g.points h)
  have v := r.doV hp g.points (b i) h
  have a := pr.sub ((r.doZ hp g.points).mul v).half
  have angular := (a.div r.I (fun x hx => (h x hx).I_low)).sub ((g.points.apply 1).clock hp)
  exact r.q.mul angular

end Route

section

variable [IntegrationTheory]

theorem segment_MVT {f g : K → K} (lf : LiftsOn f {x | Limited x})
    (hf : ∀ x, Limited x → HasDifZ f x 1 (g x)) :
    ∃ s, Limited s ∧ f 1 - f 0 = g s := by
  have h : Icc (0 : K) 1 ⊆ {x | Limited x} :=
    fun _ hx => Limited.one.of_le hx.1 hx.2
  obtain ⟨s, hs, e⟩ := mean_valueZ zero_lt_one (lf.mono h)
    (fun x hx => hf x (h (Ioo_subset_Icc_self hx)))
  exact ⟨s, h (Ioo_subset_Icc_self hs), by rwa [sub_zero, mul_one] at e⟩

variable [ArcTheory] [PlaneTheory] [ElemTheory]

/-- Mixed difference of stationary value: use MVT twice. -/
theorem rectangle (hp : p.Valid w)
    {k : K → K → Shape K N} {z : K → K → Screen} {b : Branch N}
    {d u : Quire N → K}
    (hd : ∀ y, Limited y → Route p w (fun x => k x y) (fun x => z x y) b d)
    (hu : ∀ x, Limited x → Route p w (k x) (z x) b u) :
    let val x y := phi p (k x y) b (z x y)
    ∃ x y, Limited x ∧ Limited y ∧
      val 1 1 - val 1 0 - (val 0 1 - val 0 0) =
        d ⬝ᵥ bendMatrix p (k x y) b (z x y) *ᵥ u := by
  intro val
  let grad x y := arrival p (k x y) b (z x y)
  have lift := ((hd 1 .one).tone_phi hp).lifts.sub ((hd 0 .zero).tone_phi hp).lifts
  obtain ⟨x, hx, e⟩ := segment_MVT lift (fun x hx =>
    ((hd 1 .one).change_phi hp hx).sub ((hd 0 .zero).change_phi hp hx))
  have row := hu x hx
  have lg : LiftsOn (fun y => d ⬝ᵥ grad x y) {y | Limited y} :=
    .sum fun i _ => (LiftsOn.const _).mul ((row.tone_arrival hp).lifts.apply i)
  have df y (hy : Limited y) :
      HasDifZ (fun y => d ⬝ᵥ grad x y) y 1
        (d ⬝ᵥ bendMatrix p (k x y) b (z x y) *ᵥ u) :=
    .sum fun i _ => times ((row.change_arrival hp hy).apply i) _
  obtain ⟨y, hy, e'⟩ := segment_MVT lg df
  exact ⟨x, y, hx, hy, e.trans e'⟩

end

/-! ## Matching the physical phase -/

theorem energy (q h z : K) :
    WF.Radial.energy q h z = 2 * ((h + 1/2) / q) - z^2 := by
  rw [WF.Radial.energy, ← mul_div_assoc]; congr 2; ring

theorem action (q h z : K) [IntegrationTheory] :
    WF.Radial.action q h z = q * primitive ((h + 1/2) / q) z := by
  simp only [WF.Radial.action, energy, integralZ_const_mul, primitive]

/-- The site translation splits into shear, shift and the potential. -/
theorem site_shift (hp : p.Valid w) (y : K) (u : K4) :
    p.site (-y) u 1 + difZ p.ρ (u 3) 1 / (2 * p.ρ (u 3)) * (u 2 - y * p.ξ (u 3))^2 =
      shear p u + y * shift p u - y^2 / 2 * potential p (u 3) := by
  simp only [Plane.site, Plane.getFour, shear, shift, potential, screen, Matrix.cons_val_zero,
    Plane.d, Plane.D]
  field_simp [(hp.ρ_pos (u 3)).ne']
  karith

def act (m : Note) : K := (m.level + 1/2) / |m.q|

theorem tune (p : Plane) (m : Note) (hq : m.q ≠ 0) :
    p.tune m.lab m.spin - p.Λ m = -(m.q * act m * p.Φ) := by
  have e : |m.q| / m.q = m.q / |m.q| :=
    (div_eq_div_iff hq (abs_ne_zero.mpr hq)).mpr (by rw [← sq, sq_abs, sq])
  change m.key + p.c * m.b^2 / m.q + m.spin * p.Ω -
    (m.key - -(p.c * m.b^2 / m.q + m.spin * p.Ω + |m.q| / m.q * p.Φ * (m.level + 1/2))) = _
  rw [e, act]
  karith

theorem plane_phase [PlaneTheory] (hp : p.Valid w) (m : Note) (hq : m.q ≠ 0) (u : K4) :
    p.phase m.lab m.spin u =
      m.spin * p.S (u 3) + p.Λ m * p.θ (u 3) + m.q *
      (shear p u + m.pitch * shift p u - m.pitch^2 / 2 * potential p (u 3)
        - act m * p.ψ (u 3)) := by
  rw [Plane.phase, ← site_shift hp, sub_eq_iff_eq_add.mp (tune p m hq),
    show m.lab.pitch = m.pitch from rfl, show m.lab.q = m.q from rfl]
  have e : p.Φ * p.θ (u 3) = p.ψ (u 3) := mul_div_cancel₀ _ hp.bounds.Φ.ne
  karith [e * (m.q * act m)]

theorem compare_notes [Request] [Design] [Forecast] [IntegrationTheory] [PlaneTheory]
    {s : Stage} (hs : s.Valid) (m : Note) (hq : m.q ≠ 0) :
    Compare s m (asLeg s m.flat) := by
  let p := s.toPlane
  let a := asLeg s m.flat
  have hp : p.Valid _ := hs.frame.plane
  have en : s.n * a.q = m.q := mul_div_cancel₀ _ (mon_pos _).ne'
  constructor
  · intro u
    change u 2 / p.ρ (u 3) - p.ξ (u 3) / p.ρ (u 3) * m.pitch =
      (u 2 - m.pitch * p.ξ (u 3)) / _
    rw [mul_comm, ← mul_div_assoc, ← sub_div]
  · intro z
    exact energy _ _ _
  · intro b u
    change s.n * full p a b u = _
    rw [full, strip, eik, action, plane_phase hp m hq]
    rw [← potential, show screen p u 1 = u 3 from rfl,
      show a.y = m.pitch from rfl, show a.I = act m from rfl, ← act]
    rw [mul_assoc a.q, ← mul_add, ← mul_add, ← mul_assoc, en]
    rw [mul_assoc (_ / |m.q|), mul_left_comm (sgn b) |m.q|, ← mul_assoc (_ / |m.q|),
      div_mul_cancel₀ _ (abs_ne_zero.mpr hq)]
    karith

end Variation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
