module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pit

/-!
# Lane solver toolbox

We collect a few utilities used in solving and estimating emission layers.

* Passage to liftable symbolic values through a zero set.
* Natural total linear differentiation and limits for use
  in constructing linear solution maps.
* A calculus of supported fields.
* Solving by preconditioned iteration.
* Properties of our Pit primitives over the symbolic field:
  conjugation, sensitivity, prices of differentiated coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace ZoomCalc

section
open Ultra

variable [Zoom]
variable {A B C R S T : Type} [Reps A R]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
variable {U : Set A} {f : A → B}

private theorem detect_lt_weight {g t : A → K}
    (hf : LiftsOn f U) (hg : LiftsOn g {a ∈ U | f a ≠ 0})
    (dom : ∀ p, ∃ q, ∀ a ∈ U, High q (f a) → Price p (g a))
    (ht : LiftsOn t U) :
    DetectOn U (fun a => t a < g a) := by
  choose q h using dom
  refine ((DetectOn.and_then (.ne hf (.const 0))
    (.lt (ht.mono fun _ h => h.1) hg)).or
    (.exists_countable (fun n : ℕ => .and (.high hf (q (n+1))) (.lt ht (.const (- mon n)))))).congr ?_
  intro a ha
  constructor
  · rintro (⟨_, hlt⟩ | ⟨n, hf, ht⟩)
    · exact hlt
    exact ht.trans (abs_lt.mp ((h (n+1) a ha hf).high (lt_add_one _)).abs_lt_mon).1
  · intro hlt
    by_cases hz : f a ≠ 0
    · exact .inl ⟨hz,hlt⟩
    right
    have high r : High r (f a) := by rw [not_not.mp hz]; exact High.zero
    rw [zero_of_price (fun p => h p a ha (high _))] at hlt
    obtain ⟨p,hp⟩ := exists_exact hlt.ne
    obtain ⟨n,hn⟩ := exists_nat_gt p
    refine ⟨n, high _, ?_⟩
    rw [← neg_neg (t a), neg_lt_neg_iff, ← abs_of_neg hlt]
    exact hp.low.mon_lt_abs hn

/-- Passing liftability through a zero set. Only need a model where the
weight is nonzero; the target must tend uniformly to zero as the
weight does.

For example we often have
`g i = m i (f i)`, with `m` a linear response whose coefficients
are bounded and liftable on the nonzero footprint of the input.
We don't have to give a meta-level representative choice for singular
coefficients away from that footprint.
-/
theorem LiftsOn.of_weight {g : A → C}
    (hf : LiftsOn f U) (hg : LiftsOn g {a ∈ U | f a ≠ 0})
    (dom : ∀ p, ∃ q, ∀ a ∈ U, High q (f a) → Price p (g a)) :
    LiftsOn g U := by
  apply of_coord
  apply LiftsOn.pi
  intro i
  rw [liftsOn_iff_graph]
  let t := U ×ˢ (@Set.univ K)
  have hf' : LiftsOn (fun z => f z.1) t :=
    hf.comp (LiftsOn.id.fst) fun _ h => h.1
  have hg' : LiftsOn (fun z => Cart.coord (g z.1) i) {z ∈ t | f z.1 ≠ 0} :=
    (hg.coord.apply i).comp (LiftsOn.id.fst) fun _ h => ⟨h.1.1, h.2⟩
  constructor
  · refine detect_lt_weight hf' hg' ?_ LiftsOn.id.snd
    intro p
    exact (dom p).imp fun q h z hz hz' => Cart.price_iff.mp (h _ hz.1 hz') i
  · refine (detect_lt_weight hf' hg'.neg ?_ LiftsOn.id.snd.neg).congr fun _ _ => neg_lt_neg_iff
    intro p
    exact (dom p).imp fun q h z hz hz' => (Cart.price_iff.mp (h _ hz.1 hz') i).neg
end

/-! ## Bootstrapping a price -/

namespace Picard

open Filter

theorem some_gain {ε : ℝ} (h : 0 < ε) (p q : ℝ) : ∃ n : ℕ, q ≤ p + n * ε := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((q-p)/ε)
  exact ⟨n, sub_le_iff_le_add'.mp ((div_le_iff₀ h).mp hn)⟩

variable {B : Type} [Prices B] {b : B} {ε p : ℝ}

/-- Bootstrapping a finite price bound to a target. -/
theorem bootstrap (bounded : ∃ q, Price q b) (gain : 0 < ε)
    (step : ∀ q, Price q b → Price (min p (q + ε)) b) : Price p b := by
  obtain ⟨q,hq⟩ := bounded
  have est (n : ℕ) : Price (min p (q + n * ε)) b := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hq.mono (min_le_right p q)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      apply (step _ ih).mono
      rw [← min_add_add_right, ← min_assoc, min_eq_left (le_add_of_nonneg_right gain.le)]
  obtain ⟨n,hn⟩ := some_gain gain q p
  simpa only [min_eq_left hn] using est n

variable [AddCommGroup B] [PriceGroup B]

theorem annihilate (bounded : ∃ q, Price q b) (gain : 0 < ε)
    (step : ∀ q, Price q b → Price (q + ε) b) : b = 0 :=
  zero_of_price fun _ => bootstrap bounded gain fun _ h =>
    (step _ h).mono (min_le_right _ _)

/-! ## Geometric series after preconditioning -/

variable {F : B → B} {Good : B → Prop}

def shot (F : B → B) (n : ℕ) : B :=
  F^[n] 0

omit [Prices B] [PriceGroup B] in
theorem shot_zero : shot F 0 = 0 := rfl

omit [Prices B] [PriceGroup B] in
theorem shot_succ (n) : shot F (n+1) = F (shot F n) := Function.iterate_succ_apply' ..

/-- The limit of iteration from zero when it exists. -/
def finish (F : B → B) : B :=
  Classical.epsilon (Convs (shot F))

/-- Hypotheses for the iteration.
Usually `Good` describes a linear space of allowed fields. The step F
contracts differences of good iterands in a uniform price (one can
also include a price threshold in `Good` itself). -/
structure Gains (F : B → B) (Good : B → Prop) (p ε : ℝ) : Prop where
  seed : Good 0
  keep {x} : Good x → Good (F x)
  small : Price p (F 0)
  lip {x y} : Good x → Good y → ∀ q, Price q (x-y) → Price (q + ε) (F x - F y)
  gain : 0 < ε

namespace Gains
variable (g : Gains F Good p ε)
include g

omit [PriceGroup B] in
theorem all (n) : Good (shot F n) := by
  induction n with
  | zero => exact g.seed
  | succ n ih => rw [shot_succ]; exact g.keep ih

omit [PriceGroup B] in
theorem step (n : ℕ) : Price (p + n * ε) (shot F (n+1) - shot F n) := by
  induction n with
  | zero => simpa only [shot_succ, shot_zero, sub_zero, Nat.cast_zero, zero_mul, add_zero] using g.small
  | succ n ih =>
    rw [shot_succ]
    nth_rw 2 [shot_succ]
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact g.lip (g.all _) (g.all _) _ ih

theorem steps {n m : ℕ} (hnm : n ≤ m) : Price (p + n * ε) (shot F m - shot F n) := by
  induction m, hnm using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ m hnm ih =>
    apply Price.sub_trans _ ih
    exact (g.step m).mono (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) g.gain.le))

theorem cauchy : PriceCauchy (shot F) := by
  intro r
  obtain ⟨n,hn⟩ := some_gain g.gain p r
  exact ⟨n, fun _ hi _ hj => ((g.steps hi).sub_trans (g.steps hj).sub_symm).mono hn⟩

variable [PriceComplete B]

theorem converges : Convs (shot F) (finish F) :=
  Classical.epsilon_spec g.cauchy.complete

theorem rate (n : ℕ) : Price (p + n * ε) (finish F - shot F n) :=
  g.converges.sub_price (eventually_atTop.mpr ⟨n, fun _ hm => g.steps hm⟩)

theorem price : Price p (finish F) := by
  simpa only [shot_zero, sub_zero, Nat.cast_zero, zero_mul, add_zero] using g.rate 0

/-- The limit is a solution (one supplies domain membership). -/
theorem fixed (h : Good (finish F)) : finish F = F (finish F) := by
  apply eq_of_price
  intro r
  obtain ⟨n,hn⟩ := some_gain g.gain p r
  have hn' : r ≤ p + n * ε + ε := hn.trans (le_add_of_nonneg_right g.gain.le)
  have h₁ := g.rate (n+1)
  rw [shot_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc] at h₁
  exact (h₁.sub_trans (g.lip h (g.all n) _ (g.rate n)).sub_symm).mono hn'

end Gains
end Picard

/-! ## Total linear limits -/
namespace Total

open Filter

variable [Zoom] {A B C : Type} {l : Filter A}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

def endZ (l : Filter A) : MeasureZ A :=
  .choose Set.univ fun μ => ∀ ⦃f : A → K⦄ ⦃x⦄, LimZ l f x → integralZ μ f = x

/-- An artificial everywhere-linear extension of the price limit;
natural under linear postcomposition. -/
def lim (l : Filter A) (f : A → B) : B := integralZ (endZ l) f

theorem map_lim (l : Filter A) (L : B →ₗ[K] C) (f : A → B) :
    L (lim l f) = lim l (fun i => L (f i)) :=
  map_integralZ ..

theorem lim_eq [l.NeBot] {f : A → B} {x} (h : LimZ l f x) : lim l f = x := by
  have w := MeasureZ.extend Set.univ (LimZ l)
    (fun h => h.uniq) (fun he => (LimZ.const 0).congr (Eventually.of_forall fun _ => (he trivial).symm))
    (fun hf hg => hf.add hg) (fun c _ _ h => h.const_smul c)
  apply Cart.coord.injective
  funext i
  rw [lim, Cart.coord_integralZ]
  exact MeasureZ.choose_spec w (h.coord.apply i)

theorem lim_add (l : Filter A) (f g : A → B) :
    lim l (fun i => f i + g i) = lim l f + lim l g :=
  integralZ_add ..

variable {R : Type} [Semiring R] [Module R B] [SMulCommClass K R B]

theorem smul_integral (μ : MeasureZ A) (a : R) (f : A → B) :
    a • integralZ μ f = ∫ᶻ x, a • f x ∂μ :=
  map_integralZ μ f (a • LinearMap.id)

theorem lim_smul (l : Filter A) (a : R) (f : A → B) :
    lim l (fun i => a • f i) = a • lim l f :=
  (smul_integral ..).symm

variable [Add A] [SMul K A]

/-- Linear totalization of differentiation (linear in the function;
of course not claiming linearity in the direction in general). -/
def diff (f : A → B) (x v : A) : B :=
  lim (puncturedZ 0) fun t : K => t⁻¹ • (f (x + t • v) - f x)

theorem diff_eq {f : A → B} {x v} {y}
    (h : HasDifZ f x v y) : diff f x v = y :=
  lim_eq h.limZ

theorem diff_add (f g : A → B) (x v) :
    diff (fun a => f a + g a) x v = diff f x v + diff g x v := by
  unfold diff
  rw [← lim_add]; simp only [add_sub_add_comm, smul_add]

theorem map_diff (L : B →ₗ[K] C) (f : A → B) (x v) :
    L (diff f x v) = diff (fun a => L (f a)) x v := by
  unfold diff
  rw [map_lim]; simp only [map_smul, map_sub]

theorem diff_smul (a : R) (f : A → B) (x v) :
    diff (fun x => a • f x) x v = a • diff f x v := by
  unfold diff
  rw [← lim_smul]
  simp only [← smul_sub, smul_comm (_ : K) a]

end Total

/-! ## Analytic calculus for supported families

The lane iterations need to preserve several types of regularity
simultaneously: analytic widths, liftability on an arbitrary parameter
family, period conditions. Derivatives preserve support; equation
coefficients are only needed (or controlled) where the label is allowed
to be live. We use the following abstraction.

* `live t x` is the allowed footprint of the family at parameter `t`.
* `curve` tests analyticity. Typically these curves are the arcs in the
  lane hoods. This also allows following changes with a parameter.
* `mirror` requests common values (e.g. deck translates).
* `scope` sets where liftability is required (can be empty for purely
  algebraic iterations).

The regularity conditions apply to visible (not supported) coefficients
too. Supported families need to vanish off the footprint, and keep
liftability through such zero sets as well.
-/

section
open Ultra Filter
variable [Zoom]

structure Mesh (T X : Type) [AddCommGroup X] [Prices X] [Arcs X] where
  live : T → X → Prop
  scope : Set T
  curve : (K → T) → (K → X) → Prop
  mirror : T → X → X → Prop
  radius : ℝ
  visible {p q} : curve p q → ∀ s ∈ delta, live (p s) (q s)
  slide {p q v} : curve p q → High radius v → curve p (fun s => q s + v)
  cover {t x} : live t x → ∀ ⦃q⦄, Arc q → Set.MapsTo q delta (disc radius x) →
    curve (fun _ => t) q
  both {t x y v} : mirror t x y → High radius v → mirror t (x + v) (y + v)

namespace Mesh
variable {T X : Type} [AddCommGroup X] [Prices X] [Arcs X]
variable (M : Mesh T X)

theorem on_disc {t x} (h : M.live t x) {y} (hy : y ∈ disc M.radius x) :
    M.live t y :=
  M.visible (M.cover h (.const y) fun _ _ => hy) 0 zero_mem_delta

theorem live_iff [PriceGroup X] {t x y} (hy : y ∈ disc M.radius x) :
    M.live t y ↔ M.live t x :=
  ⟨fun h => M.on_disc h ((mem_disc.mp hy).sub_symm), fun h => M.on_disc h hy⟩

variable {A B P Q R S : Type} [Reps T P] [Reps X Q] [Reps A R] [Reps B S]
variable [Arcs A] [Arcs B]

def patch : Set (T × X) := {z | z.1 ∈ M.scope ∧ M.live z.1 z.2}

/-- Regularity required of coefficients. -/
structure Vis (f : T → X → A) : Prop where
  arc {p q} : M.curve p q → Arc (fun s => f (p s) (q s))
  lifts : LiftsOn (fun z => f z.1 z.2) M.patch
  match_eq {t x y} : M.mirror t x y ∧ M.live t x ∧ M.live t y → f t x = f t y

/-- Regularity required of lane iterands. -/
structure Lit [Zero A] (f : T → X → A) : Prop where
  arc {p q} : M.curve p q → Arc (fun s => f (p s) (q s))
  lifts : LiftsOn (fun z => f z.1 z.2) (M.scope ×ˢ Set.univ)
  match_eq {t x y} : M.mirror t x y → f t x = f t y
  blank {t x} : ¬ M.live t x → f t x = 0

variable {M}
variable {f g : T → X → A}

theorem Lit.vis [Zero A] (h : M.Lit f) : M.Vis f where
  arc := h.arc
  lifts := h.lifts.mono fun _ hz => ⟨hz.1,trivial⟩
  match_eq m := h.match_eq m.1

theorem Vis.congr (h : M.Vis f) (e : ∀ t x, M.live t x → f t x = g t x) : M.Vis g where
  arc c := (h.arc c).congr fun _ hs => e _ _ (M.visible c _ hs)
  lifts := h.lifts.congr fun _ hz => e _ _ hz.2
  match_eq m := by rw [← e _ _ m.2.1, ← e _ _ m.2.2, h.match_eq m]

theorem Vis.hol (h : M.Vis f) {t x} (hx : M.live t x) :
    Hol (f t) (disc M.radius x) :=
  fun _ a b => h.arc (M.cover hx a b)

theorem Lit.hol [PriceGroup X] [Zero A] (h : M.Lit f) (t x) :
    Hol (f t) (disc M.radius x) := by
  by_cases hx : M.live t x
  · exact h.vis.hol hx
  exact (Hol.const 0).congr fun _ hy => (h.blank ((M.live_iff hy).not.mpr hx)).symm

theorem Vis.const (a : A) : M.Vis (fun _ _ => a) where
  arc _ := .const a
  lifts := .const a
  match_eq _ := rfl

theorem Lit.zero [Zero A] : M.Lit (fun _ _ => (0 : A)) where
  arc _ := .const 0
  lifts := .const 0
  match_eq _ := rfl
  blank _ := rfl

section
variable {i j : Type} {u : T → X → i → A} {D : T → X → Matrix i j A}
variable {b : T → X → B} {p : T → X → A × B}

theorem Vis.apply (h : M.Vis u) (k) : M.Vis (fun t x => u t x k) where
  arc c := (h.arc c).apply k
  lifts := h.lifts.apply k
  match_eq m := congrFun (h.match_eq m) k

theorem Vis.pi (h : ∀ k, M.Vis (fun t x => u t x k)) : M.Vis u where
  arc c := fun k => (h k).arc c
  lifts := .pi fun k => (h k).lifts
  match_eq m := funext fun k => (h k).match_eq m

theorem Vis.entry (h : M.Vis D) (k l) : M.Vis (fun t x => D t x k l) where
  arc c := (h.arc c).entry k l
  lifts := h.lifts.entry k l
  match_eq m := by rw [h.match_eq m]

theorem Vis.matrix (h : ∀ k l, M.Vis (fun t x => D t x k l)) : M.Vis D where
  arc c := fun k l => (h k l).arc c
  lifts := .matrix fun k l => (h k l).lifts
  match_eq m := Matrix.ext fun k l => (h k l).match_eq m

theorem Vis.pair (h : M.Vis f) (k : M.Vis b) : M.Vis (fun t x => (f t x, b t x)) where
  arc c := (h.arc c).pair (k.arc c)
  lifts := h.lifts.pair k.lifts
  match_eq m := by rw [h.match_eq m, k.match_eq m]

theorem Vis.fst (h : M.Vis p) : M.Vis (fun t x => (p t x).1) where
  arc c := (h.arc c).fst
  lifts := h.lifts.fst
  match_eq m := congrArg _ (h.match_eq m)

theorem Vis.snd (h : M.Vis p) : M.Vis (fun t x => (p t x).2) where
  arc c := (h.arc c).snd
  lifts := h.lifts.snd
  match_eq m := congrArg _ (h.match_eq m)

variable [Zero A]

theorem Lit.apply (h : M.Lit u) (k) : M.Lit (fun t x => u t x k) where
  arc c := (h.arc c).apply k
  lifts := h.lifts.apply k
  match_eq m := congrFun (h.match_eq m) k
  blank n := congrFun (h.blank n) k

theorem Lit.pi (h : ∀ k, M.Lit (fun t x => u t x k)) : M.Lit u where
  arc c := fun k => (h k).arc c
  lifts := .pi fun k => (h k).lifts
  match_eq m := funext fun k => (h k).match_eq m
  blank n := funext fun k => (h k).blank n

variable [Zero B]

theorem Lit.pair (h : M.Lit f) (k : M.Lit b) : M.Lit (fun t x => (f t x, b t x)) where
  arc c := (h.arc c).pair (k.arc c)
  lifts := h.lifts.pair k.lifts
  match_eq m := by rw [h.match_eq m, k.match_eq m]
  blank n := by rw [h.blank n, k.blank n]; rfl

end

section
variable [Field A] [Module K A] [Prices A] [Cart A]
variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem Vis.mul [Mul R] [RepsMul A R] (h : M.Vis f) (k : M.Vis g) :
    M.Vis (fun t x => f t x * g t x) where
  arc c := (h.arc c).mul (k.arc c)
  lifts := h.lifts.mul k.lifts
  match_eq m := by rw [h.match_eq m, k.match_eq m]

theorem Vis.inv [PriceGroup X] [ArcTheory] [PriceOne A] [PriceMul A] [PriceInv A] [Inv R] [RepsInv A R]
    (h : M.Vis f)
    (hp : ∀ ⦃p q⦄, M.curve p q → ∃ r, ∀ s ∈ delta, ExactPrice r (f (p s) (q s))) :
    M.Vis (fun t x => (f t x)⁻¹) where
  arc c := by
    obtain ⟨r,hr⟩ := hp c
    exact (h.arc c).inv (fun s hs => (hr s hs).price) (hr _ zero_mem_delta).low
  lifts := h.lifts.inv <| by
    rintro ⟨t,x⟩ hz
    obtain ⟨r,hr⟩ := hp (M.cover hz.2 (.const x) (fun _ _ => mem_disc_self))
    exact (hr _ zero_mem_delta).ne_zero
  match_eq m := by rw [h.match_eq m]

end
theorem Vis.smul [Ring A] [Module K A] [Prices A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]
    [SMul R S] [RepsSMul A R B S] {b : T → X → B}
    (h : M.Vis f) (k : M.Vis b) : M.Vis (fun t x => f t x • b t x) where
  arc c := (h.arc c).smul' (k.arc c)
  lifts := h.lifts.smul k.lifts
  match_eq m := by rw [h.match_eq m, k.match_eq m]

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]

section
variable [AddCommGroup R] [RepsGroup A R]

theorem Vis.add (h : M.Vis f) (k : M.Vis g) : M.Vis (fun t x => f t x + g t x) where
  arc c := (h.arc c).add (k.arc c)
  lifts := h.lifts.add k.lifts
  match_eq m := by rw [h.match_eq m, k.match_eq m]

theorem Vis.neg (h : M.Vis f) : M.Vis (fun t x => -f t x) where
  arc c := (h.arc c).neg
  lifts := h.lifts.neg
  match_eq m := by rw [h.match_eq m]

theorem Vis.sub (h : M.Vis f) (k : M.Vis g) : M.Vis (fun t x => f t x - g t x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Lit.add (h : M.Lit f) (k : M.Lit g) : M.Lit (fun t x => f t x + g t x) where
  arc := (h.vis.add k.vis).arc
  lifts := h.lifts.add k.lifts
  match_eq m := by rw [h.match_eq m, k.match_eq m]
  blank n := by rw [h.blank n,k.blank n,add_zero]

theorem Lit.neg (h : M.Lit f) : M.Lit (fun t x => -f t x) where
  arc c := (h.arc c).neg
  lifts := h.lifts.neg
  match_eq m := by rw [h.match_eq m]
  blank n := by rw [h.blank n,neg_zero]

theorem Lit.sub (h : M.Lit f) (k : M.Lit g) : M.Lit (fun t x => f t x - g t x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg
end

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {b : T → X → B}

/-- A useful way to show liftability of a supported field: it suffices
to be regular on the mesh footprint and dominated by a lit field. -/
theorem Vis.light (v : M.Vis b) (h : M.Lit f)
    (blank : ∀ ⦃t x⦄, ¬ M.live t x → b t x = 0)
    (bound : ∀ p, ∃ q, ∀ t x, M.live t x → Price q (f t x) → Price p (b t x)) :
    M.Lit b where
  arc := v.arc
  match_eq {t x y} m := by
    have van z (e : f t z = 0) : b t z = 0 := by
      by_cases hz : M.live t z
      · exact zero_of_price (fun p => (bound p).choose_spec t z hz (e.symm ▸ Price.zero))
      · exact blank hz
    by_cases e : f t x = 0
    · rw [van x e, van y ((h.match_eq m).symm.trans e)]
    exact v.match_eq ⟨m, of_not_not fun n => e (h.blank n),
      of_not_not fun n => e ((h.match_eq m).trans (h.blank n))⟩
  blank n := blank n
  lifts := by
    refine .of_weight h.lifts (v.lifts.mono ?_) ?_
    · intro z hz
      exact ⟨hz.1.1, of_not_not (fun hno => hz.2 (h.blank hno))⟩
    · intro p
      obtain ⟨q,hq⟩ := bound p
      refine ⟨q, fun z _ hf => ?_⟩
      by_cases hl : M.live z.1 z.2
      · exact hq _ _ hl hf.price
      rw [blank hl]; exact Price.zero

variable [Module K X] [Cart X] [ArcTheory]

section
variable [AddCommGroup Q] [Module ℝ Q] [RepsCart X Q]
variable [TransferTheory] [FilterTheory]

theorem Vis.der (h : M.Vis f) (v : X) :
    M.Vis (fun t x => difZ (f t) x v) := by
  have near : ∀ᶠ u in puncturedZ (0 : K), High M.radius (u • v) := by
    simpa only [zero_add,sub_zero] using
      ((limZ_line (0 : X) v).mono puncturedZ_le).high M.radius
  have line {t x} (hl : M.live t x) :=
    (((h.hol hl).at_disc mem_disc_self).hasDifZ v).limZ
  constructor
  · intro p q c
    refine arc_of_limZ (g := fun (u : K) s =>
      u⁻¹ • (f (p s) (q s + u • v) - f (p s) (q s)))
      ?_ (fun s hs => line (M.visible c s hs))
    exact near.mono fun u hu => (.smul (.const u⁻¹)
      ((h.arc (M.slide c hu)).sub (h.arc c)))
  · refine LiftsOn.difZ_family (U := M.patch) (r := M.radius) (f := fun z => f z.1) ?_
      (fun _ hz => h.hol hz.2) LiftsOn.id.snd (.const v)
    exact h.lifts.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd)
      fun z hz => ⟨hz.1.1, M.on_disc hz.1.2 hz.2⟩
  · intro t x y m
    refine (line m.2.1).uniq <| (line m.2.2).congr <| near.mono ?_
    intro u hu
    dsimp only
    have d (x : X) : x + u • v ∈ disc M.radius x := by simpa [disc] using hu
    rw [h.match_eq m, h.match_eq ⟨M.both m.1 hu,
      M.on_disc m.2.1 (d x), M.on_disc m.2.2 (d y)⟩]

theorem Vis.diff (h : M.Vis f) (v : X) :
    M.Vis (fun t x => Total.diff (f t) x v) :=
  (h.der v).congr fun _ _ hl =>
    (Total.diff_eq (((h.hol hl).at_disc mem_disc_self).hasDifZ v)).symm

theorem Lit.der (h : M.Lit f) (v : X) :
    M.Lit (fun t x => difZ (f t) x v) where
  arc := (h.vis.der v).arc
  match_eq {t x y} m := by
    apply difZ_congr_line
    have near : ∀ᶠ u in nhdsZ (0 : K), High M.radius (u • v) := by
      simpa only [zero_add, sub_zero] using (limZ_line (0 : X) v).high M.radius
    exact near.mono fun _ hu => h.match_eq (M.both m hu)
  lifts := by
    refine LiftsOn.difZ_family (r := M.radius) (f := fun z => f z.1) ?_
      (fun _ _ => h.hol ..) LiftsOn.id.snd (.const v)
    exact h.lifts.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd)
      fun _ hz => ⟨hz.1.1,trivial⟩
  blank {t x} n := by
    have e : f t =ᶠ[nhdsZ x] (fun _ => 0) :=
      mem_nhdsZ.mpr ⟨M.radius, fun _ hy => h.blank ((M.live_iff hy).not.mpr n)⟩
    rw [difZ_congr e, difZ_const]

theorem Lit.diff (h : M.Lit f) (v : X) :
    M.Lit (fun t x => Total.diff (f t) x v) := by
  have e t x := Total.diff_eq (((h.hol t x).at_disc mem_disc_self).hasDifZ v)
  simp_rw [e]
  exact h.der v
end

omit [Module K X] [Cart X] in
/-- Closure under limits families. Require uniform convergence for
liftability (only on scope); arc and mirror tests are pointwise closed. -/
theorem Lit.limit {a : ℕ → T → X → A} (h : ∀ n, M.Lit (a n))
    (lim : ∀ t x, LimZ atTop (fun n => a n t x) (f t x))
    (uniform : ∀ p, ∃ n, ∀ t ∈ M.scope, Price p (f t - a n t)) : M.Lit f where
  arc {p q} c := arc_of_limZ (.of_forall fun n => (h n).arc c) (fun _ _ => lim _ _)
  lifts := by
    apply LiftsOn.limit
    intro p
    obtain ⟨n,hn⟩ := uniform p
    exact ⟨_, (h n).lifts, fun z hz => (hn z.1 hz.1).sub_symm.apply z.2⟩
  match_eq {t x y} m := (lim _ _).uniq ((lim _ _).congr (.of_forall fun n => ((h n).match_eq m).symm))
  blank n := (lim _ _).uniq ((LimZ.const _).congr (.of_forall fun i => ((h i).blank n).symm))

end Mesh
end

/-! ## Solving in meshes -/
namespace Picard
open Ultra Filter
variable [Zoom] {X A : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Everywhere-linear choice of solution map for iteration on a space
of fields (linearity in a forcing parameter; see below). -/
def respond (F : (X → A) → X → A) (x : X) : A :=
  Total.lim atTop (fun n => shot F n x)

/-- Intertwining a symmetry. -/
theorem respond_map {F G : (X → A) → X → A} (L : A →ₗ[K] A)
    (h : ∀ f x, L (F f x) = G (fun z => L (f z)) x) (x) :
    L (respond F x) = respond G x := by
  have e n : (fun z => L (shot F n z)) = shot G n := by
    induction n with
    | zero => ext; exact map_zero L
    | succ n ih =>
      rw [shot_succ, shot_succ]
      funext z
      rw [h, ih]
  unfold respond
  rw [Total.map_lim]
  exact congrArg _ (funext fun n => congrFun (e n) x)

theorem linear_respond {R B : Type} [Semiring R] [Module R A] [SMulCommClass K R A]
    [AddCommMonoid B] [Module R B] {F : B → (X → A) → X → A}
    (h : IsLinearMap R (Function.uncurry F)) :
    IsLinearMap R (fun b => respond (F b)) := by
  have hn (n) : IsLinearMap R (fun b => shot (F b) n) := by
    induction n with
    | zero =>
      simp only [shot_zero]
      exact ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩
    | succ n ih =>
      simp only [shot_succ]
      constructor
      · intro a b
        rw [ih.map_add a b]
        exact h.map_add (a, _) (b, _)
      · intro c b
        rw [ih.map_smul c b]
        exact h.map_smul c (b, _)
  constructor
  · intro a b
    funext x
    rw [Pi.add_apply, respond, respond, respond, ← Total.lim_add]
    exact congrArg _ (funext fun n => congrFun ((hn n).map_add a b) x)
  · intro c b
    funext x
    rw [Pi.smul_apply, respond, respond, ← Total.lim_smul]
    exact congrArg _ (funext fun n => congrFun ((hn n).map_smul c b) x)

variable [AddCommGroup X] [Prices X] [Arcs X]
variable {T P Q R : Type} [Reps T P] [Reps X Q] [Reps A R]
variable {M : Mesh T X}

/-- If the iteration preserves lit families, improves prices relative
to such families, and the seed step has bounded price, we can solve,
keeping all the regularity in place. -/
structure Ready (M : Mesh T X) (F : T → (X → A) → X → A) (ε : ℝ) : Prop where
  keep {f} : M.Lit f → M.Lit (fun t => F t (f t))
  small (t) : ∃ p, Price p (F t 0)
  uniform : ∃ p, ∀ t ∈ M.scope, Price p (F t 0)
  lip {f g} : M.Lit f → M.Lit g → ∀ t p, Price p (f t - g t) →
    Price (p + ε) (F t (f t) - F t (g t))
  gain : 0 < ε

namespace Ready
variable {F : T → (X → A) → X → A} {ε : ℝ}
variable (r : Ready M F ε)
include r

omit [Module K A] [Cart A] in
theorem all (n) : M.Lit (fun t => shot (F t) n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => simp_rw [shot_succ]; exact r.keep ih

omit [Module K A] [Cart A] in
private theorem local_gain {t p} (hp : Price p (F t 0)) :
    Gains (F t) (fun x => ∃ f, M.Lit f ∧ f t = x) p ε where
  seed := ⟨_, .zero, rfl⟩
  keep := by rintro _ ⟨_, hf, rfl⟩; exact ⟨_, r.keep hf, rfl⟩
  small := hp
  lip := by rintro _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩; exact r.lip hf hg _
  gain := r.gain

private theorem lim (t) : LimZ atTop (shot (F t)) (finish (F t)) :=
  (r.local_gain (r.small t).choose_spec).converges

private theorem same (t) : respond (F t) = finish (F t) :=
  funext fun x => Total.lim_eq ((r.lim t).apply x)

theorem price {t p} (hp : Price p (F t 0)) : Price p (respond (F t)) := by
  rw [r.same]
  exact (r.local_gain hp).price

theorem conv (t) : LimZ atTop (shot (F t)) (respond (F t)) := by
  rw [r.same]
  exact r.lim t

variable [ArcTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem lit : M.Lit (fun t => respond (F t)) := by
  refine .limit r.all (fun t x => (r.conv t).apply x) ?_
  intro p
  obtain ⟨q,hq⟩ := r.uniform
  obtain ⟨n,hn⟩ := some_gain r.gain q p
  refine ⟨n, fun t ht => ?_⟩
  rw [r.same]
  exact ((r.local_gain (hq t ht)).rate n).mono hn

theorem fixed (t) : respond (F t) = F t (respond (F t)) := by
  rw [r.same]
  exact (r.local_gain (r.small t).choose_spec).fixed ⟨_, r.lit, r.same t⟩

end Ready

end Picard

end ZoomCalc
end

/-! ## Conjugating Pit operators -/

namespace Ext.D.F.Pit

open scoped ComplexConjugate Matrix
open ZoomCalc SW EE
variable [Zoom]

/-- Conjugation of complex components (**without** transpose). -/
def barM : Mat KC →ₗ[K] Mat KC where
  toFun M := M.map conj
  map_add' X Y := Matrix.ext fun i j => map_add conj (X i j) (Y i j)
  map_smul' r M := Matrix.ext fun i j => by
    change conj (r • M i j) = r • conj (M i j)
    simp [Algebra.smul_def]

theorem barM_entry (M : Mat KC) (i j) : barM M i j = conj (M i j) := rfl

theorem barM_smul (c : KC) (M : Mat KC) : barM (c • M) = conj c • barM M :=
  Matrix.ext fun i j => map_mul conj c (M i j)

/-- Conjugation of vectors. -/
def barV {ι : Type} : (ι → KC) →ₗ[K] (ι → KC) where
  toFun v := conj ∘ v
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r v := funext fun i => by
    change conj (r • v i) = r • conj (v i)
    simp [Algebra.smul_def]

theorem barV_entry {ι : Type} (v : ι → KC) (i) : barV v i = conj (v i) := rfl

theorem barV_smul {ι : Type} (c : KC) (v : ι → KC) :
    barV (c • v) = conj c • barV v :=
  funext fun i => map_mul conj c (v i)

theorem gain_neg (E : Mat KC) (P : Vec KC) : gain E (-P) = -gain E P :=
  neg_dotProduct ..

theorem normalized_neg (E : Mat KC) (P : Vec KC) :
    normalized E (-P) = normalized E P := by
  rw [normalized, gain_neg, inv_neg, neg_smul_neg]; rfl

structure Clear (g u E : Mat KC) (P : Vec KC) : Prop where
  metric : barM g = g
  inv : barM u = u
  frame : barM E = E
  phase : barV P = P

theorem Clear.ofK (g u E : Mat K) (P : Vec K) :
    Clear (g.map KC.ofK) (u.map KC.ofK) (E.map KC.ofK) (KC.ofK ∘ P) where
  metric := Matrix.ext fun i j => KC.conj_ofK (g i j)
  inv := Matrix.ext fun i j => KC.conj_ofK (u i j)
  frame := Matrix.ext fun i j => KC.conj_ofK (E i j)
  phase := funext fun i => KC.conj_ofK (P i)

namespace Clear

def both {A : Type} (x y : A) : Bool → A
  | false => x
  | true => y

def tint : Stock KC Bool where
  has f := conj (f false) = f true
  zero := map_zero _
  one := map_one _
  half := by rw [half_eq,map_inv₀,map_ofNat]
  add hf hg := by rw [map_add, hf, hg]
  mul hf hg := by rw [map_mul, hf, hg]
  neg hf := by rw [map_neg, hf]

private theorem tint_inv {f} (h : tint.has f) : tint.has (fun z => (f z)⁻¹) :=
  (map_inv₀ conj _).trans (congrArg Inv.inv h)

private theorem mt {M : Bool → Mat KC} :
    tint.mat M ↔ barM (M false) = M true :=
  ⟨fun h => Matrix.ext h, fun h i j => congrArg (fun m : Mat KC => m i j) h⟩

private theorem vt {ι : Type} {v : Bool → ι → KC} :
    tint.vec v ↔ barV (v false) = v true :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem tin (M : Mat KC) : tint.mat (both M (barM M)) :=
  mt.mpr rfl

private theorem tip (v : Lane KC) : tint.vec (both v (barV v)) :=
  vt.mpr rfl

private theorem we (s : KC) : tint.has (both s (conj s)) := rfl

variable {g u E : Mat KC} {P : Vec KC} (h : Clear g u E P)
include h

theorem conj_gain : conj (Pit.gain E P) = Pit.gain E P := by
  rw [map_gain]
  exact congrArg₂ Pit.gain h.frame h.phase

private theorem tg : tint.mat (fun _ => g) := mt.mpr h.metric
private theorem te : tint.mat (fun _ => E) := mt.mpr h.frame
private theorem tu : tint.mat (fun _ => u) := mt.mpr h.inv

theorem bar_normalized : barV (normalized E P) = normalized E (-P) := by
  rw [normalized_neg]
  exact (map_normalized conj E P).trans (congrArg₂ normalized h.frame h.phase)

private theorem tp : tint.vec (fun z => normalized E (both P (-P) z)) :=
  vt.mpr h.bar_normalized

theorem bar_nullify : barV (nullify g u E P) = nullify g u E (-P) :=
  vt.mp (tint.nullify h.tg h.tu h.te h.tp)

theorem bar_read (X) : barV (Pit.read E X) = Pit.read E (barM X) :=
  vt.mp (tint.read h.te (tin X))

theorem bar_write (v) : barM (write g E P v) = write g E (-P) (barV v) :=
  mt.mp (tint.write h.tg h.te h.tp (tip v))

theorem bar_compress (d X) :
    barM (compress d g u E P X) = compress (conj d) g u E (-P) (barM X) :=
  mt.mp (tint.compress (tint_inv (we d)) h.tg h.tu h.te h.tp (tin X))

theorem bar_off (d X) :
    barM (off d g u E P X) = off (conj d) g u E (-P) (barM X) :=
  mt.mp (tint.off h.tg h.te h.tp
    (tint_inv (tint.mul (we d) (tint.square h.tu h.tp))) (tin X))

theorem bar_ears (s X) :
    barV (ears s g E P X) = ears (conj s) g E (-P) (barM X) :=
  vt.mp (tint.ears (tint_inv (we s)) h.tg h.te h.tp (tin X))

theorem bar_feed (s v) :
    barM (feed s g u E P v) = feed (conj s) g u E (-P) (barV v) :=
  mt.mp (tint.feed (we s) h.tg h.tu h.te h.tp (tip v))

end Clear

/-! ## Sensitivity to changes in momentum -/

namespace Variation
variable (p : ℝ)

/-- Compare integral elements agreeing up to price p. -/
def close : Stock KC Bool where
  has f := Price p (f false - f true) ∧ ∀ z, Price 0 (f z)
  zero := ⟨by rw [sub_self]; exact .zero, fun _ => .zero⟩
  one := ⟨by rw [sub_self]; exact .zero, fun _ => .one⟩
  half := ⟨by rw [sub_self]; exact .zero, fun _ => price_half⟩
  add hf hg := ⟨by rw [add_sub_add_comm]; exact hf.1.add hg.1,
    fun z => (hf.2 z).add (hg.2 z)⟩
  mul {a b} hf hg := by
    refine ⟨?_, fun z => ((hf.2 z).mul (hg.2 z)).mono (zero_add _).ge⟩
    dsimp only
    refine Price.sub_trans (b := a true * b false) ?_ ?_
    · rw [← sub_mul]
      exact (hf.1.mul (hg.2 _)).mono (add_zero _).ge
    · rw [← mul_sub]
      exact ((hf.2 _).mul hg.1).mono (zero_add _).ge
  neg hf := ⟨by rw [neg_sub_neg]; exact hf.1.sub_symm, fun z => (hf.2 z).neg⟩

variable {g X : Mat KC} {v P Q : Vec KC}

private theorem mc (h : Price 0 g) : (close p).mat (fun _ => g) :=
  fun i j => ⟨by rw [sub_self]; exact .zero, fun _ => h.entry i j⟩

private theorem vc (h : Price 0 v) : (close p).vec (fun _ => v) :=
  fun i => ⟨by rw [sub_self]; exact .zero, fun _ => h.apply i⟩

variable {p}

private theorem top_close (hg : Price 0 g) (hv : Price 0 v)
    (hP : Price 0 P) (hQ : Price 0 Q) (h : Price p (P-Q)) (hX : Price 0 X) :
    Price p (virtualTop g P v X - virtualTop g Q v X) := by
  have vp : (close p).vec (Clear.both P Q) := by
    intro i
    exact ⟨h.apply i, fun | false => hP.apply i | true => hQ.apply i⟩
  exact fun i j =>
    ((close p).virtualTop (mc p hg) vp (vc p hv) (mc p hX) i j).1

end Variation

theorem price_virtualTop_sub {g X : Mat KC} {v P Q : Vec KC} {p q : ℝ}
    (hg : Price 0 g) (hv : Price 0 v) (hP : Price 0 P) (hQ : Price 0 Q)
    (h : Price p (P-Q)) (hX : Price q X) :
    Price (q + p) (virtualTop g P v X - virtualTop g Q v X) := by
  have e := (ExactPrice.mon q).ofK
  have b := Variation.top_close hg hv hP hQ h
    ((e.inv.price.smul hX).mono (neg_add_cancel _).ge)
  simpa only [(lin_virtualTop ..).map_smul, ← smul_sub, smul_smul,
    mul_inv_cancel₀ e.ne_zero, one_smul] using e.price.smul b

/-! ## Derivative prices -/

section
variable {X : Type} [Add X] [SMul K X]

/-- A differentiated integral element in a given direction. -/
structure Glide {A : Type} [Sub A] [SMul K A] [Prices A]
    (x v : X) (p : ℝ) (f : X → A) : Prop where
  price : Price 0 (f x)
  der : HasDifZ f x v (difZ f x v)
  speed : Price p (difZ f x v)

variable {x v : X} {p : ℝ}

theorem Glide.of {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    {f : X → A} {d} (val : Price 0 (f x)) (der : HasDifZ f x v d) (vel : Price p d) :
    Glide x v p f := by
  obtain rfl := der.difZ
  exact ⟨val,der,vel⟩

def drift (x v : X) (p : ℝ) : Stock KC X where
  has := Glide x v p
  zero := .of .zero (.const _) .zero
  one := .of .one (.const _) .zero
  half := .of price_half (.const _) .zero
  add a b := .of (a.price.add b.price) (a.der.add b.der) (a.speed.add b.speed)
  neg a := .of a.price.neg a.der.neg a.speed.neg
  mul a b := .of ((a.price.mul b.price).mono (zero_add _).ge) (a.der.mul b.der)
    (((a.speed.mul b.price).mono (add_zero _).ge).add ((a.price.mul b.speed).mono (zero_add _).ge))

namespace Glide

theorem unit_inv {f : X → KC} (h : Glide x v p f) (h1 : f x = 1) :
    Glide x v p (fun y => (f y)⁻¹) := by
  refine .of ?_ (h.der.inv (h1.trans_ne one_ne_zero)) ?_
  · rw [h1, inv_one]
    exact .one
  · rw [h1, one_pow, div_one]
    exact h.speed.neg

theorem pi_iff {ι A : Type} [Finite ι] [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    {f : X → ι → A} : Glide x v p f ↔ ∀ i, Glide x v p (fun y => f y i) := by
  constructor
  · intro h i
    exact .of (h.price.apply i) (h.der.apply i) (h.speed.apply i)
  · intro h
    exact .of (fun i => (h i).price) (hasDifZ_pi_iff.mpr fun i => (h i).der)
      (fun i => (h i).speed)

theorem drift_vec {f : X → Vec KC} :
    Glide x v p f ↔ (drift x v p).vec f :=
  pi_iff

theorem drift_mat {f : X → Mat KC} :
    Glide x v p f ↔ (drift x v p).mat f :=
  pi_iff.trans (forall_congr' fun _ => pi_iff)

variable {g E : X → Mat KC} {P : X → Vec KC}

theorem normalized (hE : Glide x v p E) (hd : HasDifZ P x v (difZ P x v))
    (hn : gain (E x) (P x) ≠ 0) (hp : Price 0 (normalized (E x) (P x)))
    (hv : Price p ((gain (E x) (P x))⁻¹ • difZ P x v)) :
    Glide x v p (fun y => Pit.normalized (E y) (P y)) := by
  let c := (gain (E x) (P x))⁻¹
  let P' := fun y => c • P y
  have d : HasDifZ P' x v (c • difZ P x v) := by
    simpa only [zero_smul,zero_add] using (HasDifZ.const c).smul' hd
  have e y : gain (E y) (P' y) = c * gain (E y) (P y) :=
    smul_dotProduct ..
  let S := drift x v p
  have h : S.vec P' := drift_vec.mp (.of hp d hv)
  have b : S.has (fun y => (gain (E y) (P' y))⁻¹) :=
    unit_inv (S.gain (drift_mat.mp hE) h) ((e x).trans (inv_mul_cancel₀ hn))
  have a y : Pit.normalized (E y) (P y) = (gain (E y) (P' y))⁻¹ • P' y := by
    rw [e, mul_inv_rev]
    dsimp [Pit.normalized, P']
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (inv_ne_zero hn), mul_one]
  simp_rw [a]
  exact drift_vec.mpr fun i => S.mul b (h i)

theorem pol (hg : Glide x v p g) (hE : Glide x v p E)
    (hp : Glide x v p (fun y => Pit.normalized (E y) (P y))) (i) :
    Glide x v p (fun y => Pit.pol (g y) (E y) (P y) i) :=
  drift_mat.mpr ((drift x v p).pol (drift_mat.mp hg) (drift_mat.mp hE) (drift_vec.mp hp) i)

/-- Differentiating a TT field costs differentiation on the
amplitude plus a zeroth-order correction with controlled price. -/
theorem dwrite (hg : Glide x v p g) (hE : Glide x v p E)
    (hp : Glide x v p (fun y => Pit.normalized (E y) (P y)))
    {a : X → Lane KC} {d} (ha : HasDifZ a x v d) {q} (h : Price q (a x)) :
    Price (q + p) (difZ (fun y => write (g y) (E y) (P y) (a y)) x v -
      write (g x) (E x) (P x) d) := by
  let w i y := Pit.pol (g y) (E y) (P y) i
  have hw (i) : Glide x v p (w i) := hg.pol hE hp i
  have k : HasDifZ (fun y => ∑ i, a y i • w i y) x v
      (∑ i, (d i • w i x + a x i • difZ (w i) x v)) :=
    HasDifZ.sum fun i _ => (ha.apply i).smul' (hw i).der
  change Price _ (difZ (fun y => ∑ i, a y i • w i y) x v - _)
  rw [k.difZ, Finset.sum_add_distrib, show ∑ i, d i • w i x = write (g x) (E x) (P x) d from rfl,
    add_sub_cancel_left]
  exact Price.sum fun i _ => (h.apply i).smul (hw i).speed

end Glide
end

/-! ## Pit operators on meshes -/

section
open Ultra
variable {T X : Type} [AddCommGroup X] [Prices X] [Arcs X]
variable {A B : Type} [Reps T A] [Reps X B]
variable (M : Mesh T X)

def vis : Stock KC (T × X) where
  has f := M.Vis (Function.curry f)
  zero := .const 0
  one := .const 1
  half := .const _
  add := Mesh.Vis.add
  mul := Mesh.Vis.mul
  neg := Mesh.Vis.neg

/-- An integral frame and normalized momentum visible on a mesh. -/
structure Seat (g u E : T → X → Mat KC) (P : T → X → Vec KC) : Prop where
  g_vis : M.Vis g
  u_vis : M.Vis u
  E_vis : M.Vis E
  p_vis : M.Vis (fun t x => normalized (E t x) (P t x))
  g_price {t x} : M.live t x → Price 0 (g t x)
  u_price {t x} : M.live t x → Price 0 (u t x)
  E_price {t x} : M.live t x → Price 0 (E t x)
  p_price {t x} : M.live t x → Price 0 (normalized (E t x) (P t x))

variable {M} {g u E : T → X → Mat KC} {P : T → X → Vec KC}

private theorem vm {g : T × X → Mat KC} :
    (vis M).mat g ↔ M.Vis (fun t x => g (t,x)) :=
  ⟨fun h => .matrix h, fun h => h.entry⟩

private theorem vv {ι : Type} {v : T × X → ι → KC} :
    (vis M).vec v ↔ M.Vis (fun t x => v (t,x)) :=
  ⟨fun h => .pi h, fun h => h.apply⟩

/-- Linear responses with visible coefficients and controlled
operator cost preserve lit status, given local visible regularity of
the output. -/
private theorem lit_response {V W R S : Type}
    [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Module KC V]
    [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W] [Module KC W]
    [AddCommGroup R] [Module ℝ R] [Reps V R] [RepsCart V R]
    [AddCommGroup S] [Module ℝ S] [Reps W S] [RepsCart W S]
    {f : T → X → V} {F : T → X → V → W}
    (h : M.Lit f) (lin : ∀ t x, IsLinearMap KC (F t x))
    (see : M.Vis (fun t x => F t x (f t x))) {p}
    (cost : ∀ ⦃t x⦄, M.live t x → ∀ ⦃q v⦄, Price q v → Price (p + q) (F t x v)) :
    M.Lit (fun t x => F t x (f t x)) := by
  refine see.light h ?_ ?_
  · intro t x n
    rw [h.blank n]
    exact (lin t x).map_zero
  · intro q
    exact ⟨q-p, fun _ _ l hp => (cost l hp).mono (add_sub_cancel p q).ge⟩

private theorem vm_in (h : M.Vis g) : (vis M).mat (Function.uncurry g) := vm.mpr h

private theorem vv_in {ι : Type} {v : T → X → ι → KC}
    (h : M.Vis v) : (vis M).vec (Function.uncurry v) := vv.mpr h

theorem vis_gain (he : M.Vis E) (hp : M.Vis P) :
    M.Vis (fun t x => gain (E t x) (P t x)) :=
  (vis M).gain (vm_in he) (vv_in hp)

theorem vis_sq (hu : M.Vis u) (hp : M.Vis P) :
    M.Vis (fun t x => sq (u t x) (P t x)) :=
  (vis M).square (vm_in hu) (vv_in hp)

namespace Seat
variable (h : Seat M g u E P)
include h

private theorem vpn : (vis M).vec
    (fun z => normalized ((Function.uncurry E) z) ((Function.uncurry P) z)) :=
  vv_in h.p_vis

theorem vis_nullify :
    M.Vis (fun t x => nullify (g t x) (u t x) (E t x) (P t x)) :=
  vv.mp ((vis M).nullify (vm_in h.g_vis) (vm_in h.u_vis) (vm_in h.E_vis) h.vpn)

variable {f : T → X → Mat KC} {a : T → X → Lane KC}

theorem read (hf : M.Lit f) :
    M.Lit (fun t x => Pit.read (E t x) (f t x)) := by
  refine lit_response (p := 0) hf (fun _ _ => linear_read _) ?_ ?_
  · exact vv.mp ((vis M).read (vm_in h.E_vis) (vm_in hf.vis))
  · intro _ _ l _ _ hv
    rw [zero_add]; exact price_read (h.E_price l) hv

theorem write (ha : M.Lit a) :
    M.Lit (fun t x => Pit.write (g t x) (E t x) (P t x) (a t x)) := by
  refine lit_response (p := 0) ha (fun _ _ => linear_write ..) ?_ ?_
  · exact vm.mp ((vis M).write (vm_in h.g_vis) (vm_in h.E_vis) h.vpn (vv_in ha.vis))
  · intro _ _ l _ _ hv
    rw [zero_add]; exact price_write (h.g_price l) (h.E_price l) (h.p_price l) hv

variable {d : T → X → KC} {p : ℝ}

theorem off (hf : M.Lit f)
    (v : M.Vis (fun t x => (d t x * sq (u t x) (normalized (E t x) (P t x)))⁻¹))
    (cost : ∀ ⦃t x⦄, M.live t x →
      Price p (d t x * sq (u t x) (normalized (E t x) (P t x)))⁻¹) :
    M.Lit (fun t x => Pit.off (d t x) (g t x) (u t x) (E t x) (P t x) (f t x)) := by
  refine lit_response (p := p) hf (fun _ _ => linear_off ..) ?_ ?_
  · exact vm.mp ((vis M).off (d := Function.uncurry d) (u := Function.uncurry u)
      (vm_in h.g_vis) (vm_in h.E_vis) h.vpn v (vm_in hf.vis))
  · intro _ _ l _ _ hv
    exact price_off (h.g_price l) (h.E_price l) (h.p_price l) (cost l) hv

theorem compress (hf : M.Lit f)
    (v : M.Vis (fun t x => (d t x)⁻¹))
    (cost : ∀ ⦃t x⦄, M.live t x → Price p (d t x)⁻¹) :
    M.Lit (fun t x => Pit.compress (d t x) (g t x) (u t x) (E t x) (P t x) (f t x)) := by
  refine lit_response (p := p) hf (fun _ _ => linear_compress ..) ?_ ?_
  · exact vm.mp ((vis M).compress (d := Function.uncurry d) v
      (vm_in h.g_vis) (vm_in h.u_vis) (vm_in h.E_vis) h.vpn (vm_in hf.vis))
  · intro _ _ l _ _ hv
    exact price_compress (cost l) (h.g_price l) (h.u_price l) (h.E_price l) (h.p_price l) hv

theorem ears (hf : M.Lit f)
    (v : M.Vis (fun t x => (d t x)⁻¹))
    (cost : ∀ ⦃t x⦄, M.live t x → Price p (d t x)⁻¹) :
    M.Lit (fun t x => Pit.ears (d t x) (g t x) (E t x) (P t x) (f t x)) := by
  refine lit_response (p := p) hf (fun _ _ => linear_ears ..) ?_ ?_
  · exact vv.mp ((vis M).ears (s := Function.uncurry d) v
      (vm_in h.g_vis) (vm_in h.E_vis) h.vpn (vm_in hf.vis))
  · intro _ _ l _ _ hv
    exact price_ears (cost l) (h.g_price l) (h.E_price l) (h.p_price l) hv

theorem feed (ha : M.Lit a) (v : M.Vis d)
    (cost : ∀ ⦃t x⦄, M.live t x → Price p (d t x)) :
    M.Lit (fun t x => Pit.feed (d t x) (g t x) (u t x) (E t x) (P t x) (a t x)) := by
  refine lit_response (p := p) ha (fun _ _ => linear_feed ..) ?_ ?_
  · exact vm.mp ((vis M).feed (s := Function.uncurry d) v
      (vm_in h.g_vis) (vm_in h.u_vis) (vm_in h.E_vis) h.vpn (vv_in ha.vis))
  · intro _ _ l _ _ hv
    exact price_feed (cost l) (h.g_price l) (h.u_price l) (h.E_price l) (h.p_price l) hv

end Seat

end

end Ext.D.F.Pit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
