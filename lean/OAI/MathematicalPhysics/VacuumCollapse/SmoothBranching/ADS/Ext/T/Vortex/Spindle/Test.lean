module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Filtered operators on profiles

Besides the price filtration we have a regularity subspace (e.g.,
analogs of Schwartz functions), and two kinds of tests the operators
must preserve:

* liftability in families indexed by an auxiliary parameter in K
  (to synthesize after inverting on angular frequencies)
* linearity (compatibility with linear relations between inputs)

`Strip` indexes these tests, and `.fixed` switches to equalities in
place of linear relations (for coefficients of a linear operator).
`Pass` asks for compatibility and a price in one go.

For landmarks and the comparison to ADS `ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Filter

variable [Zoom]

structure Strip where
  onPts : Set K
  family : Prop
  mark : K → K → K → Prop
  weights : K → K → Prop

def Strip.fixed (s : Strip) : Strip :=
  { s with weights := fun a b => (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) }

/-- Price convergence, uniform on `D`. -/
def LimitsOn {X A : Type} [Prices A] [Sub A] (D : Set X)
    (f : ℕ → X → A) (g : X → A) : Prop :=
  ∀ p, ∀ᶠ n in atTop, ∀ x ∈ D, Price p (f n x - g x)

omit [Zoom] in
theorem LimitsOn.convs {X A : Type} [Prices A] [Sub A] {D : Set X}
    {f : ℕ → X → A} {g : X → A} (h : LimitsOn D f g) {x} (hx : x ∈ D) :
    Convs (fun n => f n x) (g x) :=
  fun p => (h p).mono fun _ e => e _ hx

structure Screen (A : Type) [AddCommGroup A] [Prices A] [Module K A] where
  nice : A → Prop
  read : Set K → (K → A) → Prop
  finite {x} : nice x → ∃ p, Price p x
  zero : nice 0
  sub {x y} : nice x → nice y → nice (x-y)
  scale {x} : nice x → ∀ a : K, nice (a • x)
  close {x : ℕ → A} {y} : (∀ n, nice (x n)) → Convs x y → nice y
  flat {x D} : nice x → read D (fun _ => x)
  mix {D x y} : read D x → read D y → read D (fun b => x b - y b)
  glue {D} {x : ℕ → K → A} {y} :
    (∀ n, read D (x n)) → LimitsOn D x y → read D y

variable {A B : Type} [AddCommGroup A] [Prices A] [Module K A]
  [AddCommGroup B] [Prices B] [Module K B]

/-- Regular, priced, and compatible on tests. -/
structure Pass (R : Screen A) (s : Strip) (p : ℝ) (f : K → A) : Prop where
  nice {x} : x ∈ s.onPts → R.nice (f x)
  price {x} : x ∈ s.onPts → Price p (f x)
  read : s.family → R.read s.onPts f
  check {x y z a b} : x ∈ s.onPts → y ∈ s.onPts → z ∈ s.onPts →
    s.mark x y z → s.weights a b → f z = a • f x + b • f y

variable {R : Screen A} {S : Screen B} {s : Strip} {f g : K → A} {p q : ℝ}

namespace Pass

theorem lower (h : Pass R s p f) (hq : q ≤ p) : Pass R s q f :=
  {h with price := fun hx => (h.price hx).mono hq}

theorem fixed (h : Pass R s.fixed p f) {x y z : K} (hx : x ∈ s.onPts)
    (hy : y ∈ s.onPts) (hz : z ∈ s.onPts) (t : s.mark x y z) :
    f x = f z ∧ f y = f z := by
  constructor
  · simpa using (h.check hx hy hz t (Or.inl ⟨rfl, rfl⟩)).symm
  · simpa using (h.check hx hy hz t (Or.inr ⟨rfl, rfl⟩)).symm

theorem hold {x : A} (hn : R.nice x) (hp : Price p x) : Pass R s.fixed p (fun _ => x) where
  nice _ := hn
  price _ := hp
  read _ := R.flat hn
  check _ _ _ _ e := by rcases e with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp

variable [PriceGroup A]

theorem zero : Pass R s p (fun _ => 0) where
  nice _ := R.zero
  price _ := .zero
  read _ := R.flat R.zero
  check _ _ _ _ _ := by simp

theorem sub (h : Pass R s p f) (k : Pass R s p g) :
    Pass R s p (fun b => f b - g b) where
  nice hx := R.sub (h.nice hx) (k.nice hx)
  price hx := (h.price hx).sub (k.price hx)
  read ok := R.mix (h.read ok) (k.read ok)
  check hx hy hz t w := by
    rw [h.check hx hy hz t w, k.check hx hy hz t w, smul_sub, smul_sub]
    abel

theorem neg (h : Pass R s p f) : Pass R s p (fun b => -f b) := by simpa using zero.sub h

theorem add (h : Pass R s p f) (k : Pass R s p g) :
    Pass R s p (fun b => f b + g b) := by simpa using h.sub k.neg

variable [PriceSMul K A]

theorem close {f : ℕ → K → A} (h : ∀ n, Pass R s p (f n))
    (e : LimitsOn s.onPts f g) : Pass R s p g where
  nice hx := R.close (fun n => (h n).nice hx) (e.convs hx)
  price hx := (e.convs hx).price (.of_forall fun n => (h n).price hx)
  read ok := R.glue (fun n => (h n).read ok) e
  check {x y z a b} hx hy hz t w := by
    obtain ⟨r, hr⟩ := exists_price a
    obtain ⟨r', hr'⟩ := exists_price b
    refine (e.convs hz).uniq fun q => ?_
    filter_upwards [e.convs hx (q-r), e.convs hy (q-r')] with n u v
    rw [(h n).check hx hy hz t w, add_sub_add_comm, ← smul_sub, ← smul_sub]
    exact Price.add (by simpa using hr.smul u) (by simpa using hr'.smul v)

theorem congr (h : Pass R s p f) (e : ∀ x ∈ s.onPts, f x = g x) : Pass R s p g :=
  close (fun _ => h)
    (fun _ => .of_forall fun _ x hx => by rw [e _ hx, sub_self]; exact .zero)

end Pass

/-- Allowed settings such as frequencies, and regular families thereof.
The `.test` predicate is used on a `.fixed` strip. -/
structure Channel (M : Type) where
  ok : M → Prop
  test : Strip → (K → M) → Prop
  allows {s : Strip} {f : K → M} : test s f → ∀ x ∈ s.onPts, ok (f x)
  holds (s : Strip) {x} : ok x → test s.fixed (fun _ => x)

variable {M : Type}

/-- In-family mapping property with price gain. Includes linearity. -/
def Gain (R : Screen A) (S : Screen B) (C : Channel M) (d : ℝ) (F : M → A → B) : Prop :=
  ∀ ⦃s m p f⦄, C.test s.fixed m → Pass R s p f →
    Pass S s (p+d) (fun b => F (m b) (f b))

/-- Extract ordinary pointwise boundedness and regularity. -/
theorem Gain.point {F : M → A → B} {C : Channel M} {d} (h : Gain R S C d F)
    {m} (hm : C.ok m) {x} (hn : R.nice x) (hp : Price p x) :
    S.nice (F m x) ∧ Price (p+d) (F m x) :=
  let s : Strip := ⟨Set.univ, True, fun _ _ _ => False, fun _ _ => False⟩
  let t := h (s := s.fixed) (C.holds s.fixed hm) (.hold hn hp)
  ⟨t.nice (x := 0) (Set.mem_univ _), t.price (x := 0) (Set.mem_univ _)⟩

/-- Extract compatibility with a linear relation. -/
theorem Gain.line {F : M → A → B} {C : Channel M} {d} (h : Gain R S C d F)
    {m} (hm : C.ok m) {x y} (hx : R.nice x) (hy : R.nice y) (a b : K) :
    F m (a • x + b • y) = a • F m x + b • F m y := by
  have hz := R.sub (R.scale hx a) (R.scale hy (-b))
  rw [neg_smul, sub_neg_eq_add] at hz
  obtain ⟨px, wx⟩ := R.finite hx
  obtain ⟨py, wy⟩ := R.finite hy
  obtain ⟨pz, wz⟩ := R.finite hz
  let s : Strip := ⟨Set.univ, False, fun i j k => i = 0 ∧ j = 1 ∧ k = 2,
    fun u v => u = a ∧ v = b⟩
  let f (i : K) := if i = 0 then x else if i = 1 then y else a • x + b • y
  have g : Pass R s (min px (min py pz)) f := {
    nice {_} _ := by unfold f; split_ifs <;> assumption
    price {_} _ := by
      unfold f
      split_ifs
      · exact wx.mono (min_le_left ..)
      · exact wy.mono (min_le_of_right_le (min_le_left ..))
      · exact wz.mono (min_le_of_right_le (min_le_right ..))
    read := False.elim
    check _ _ _ t w := by obtain ⟨rfl, rfl, rfl⟩ := t; obtain ⟨rfl, rfl⟩ := w; norm_num [f] }
  simpa [f] using (h (C.holds s hm) g).check
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩

theorem Gain.lip {F : M → A → B} {C : Channel M} {d} (h : Gain R S C d F)
    {m} (hm : C.ok m) {x y} (hx : R.nice x) (hy : R.nice y) (hp : Price p (x-y)) :
    Price (p+d) (F m x - F m y) := by
  rw [← show F m (x-y) = F m x - F m y by simpa [sub_eq_add_neg] using h.line hm hx hy 1 (-1)]
  exact (h.point hm (R.sub hx hy) hp).2

/-! ## Fixed points with price gain -/

section
variable [PriceGroup A] [PriceSMul K A]

def seqLim (x : ℕ → A) : A :=
  open Classical in if h : ∃ y, Convs x y then h.choose else 0

omit [Zoom] [Module K A] [PriceSMul K A] in
theorem geom [PriceComplete A] {x : ℕ → A} {d} (hd : 0 < d)
    (h : ∀ n : ℕ, Price (p+n*d) (x (n+1)-x n)) :
    ∀ n : ℕ, Price (p+n*d) (x n - seqLim x) := by
  have tail (n m : ℕ) (h' : n ≤ m) : Price (p+n*d) (x n-x m) := by
    induction m, h' using Nat.le_induction with
    | base => rw [sub_self]; exact .zero
    | succ k h' ih => exact ih.sub_trans ((h k).sub_symm.mono (by gcongr))
  have hc : PriceCauchy x := by
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt ((r-p)/d)
    exact ⟨n, fun i hi j hj => ((tail n i hi).sub_symm.sub_trans (tail n j hj)).mono
      (by linarith [(div_lt_iff₀ hd).mp hn])⟩
  have conv : Convs x (seqLim x) := by rw [seqLim, dite_eq_left hc.complete]; exact hc.complete.choose_spec
  intro n
  exact (conv.sub_price ((eventually_ge_atTop n).mono (fun m e => (tail n m e).sub_symm))).sub_symm

def pointFix (F : A → A) : A := seqLim (fun n => F^[n] 0)

theorem pointFix_spec [PriceComplete A] {F : K → A → A} {d} (hd : 0 < d)
    (h : ∀ f : K → A, Pass R s p f → Pass R s p (fun b => F b (f b)))
    (lip : ∀ b ∈ s.onPts, ∀ x y, R.nice x → Price p x → R.nice y → Price p y →
      ∀ q, Price q (x-y) → Price (q+d) (F b x - F b y)) :
    Pass R s p (fun b => pointFix (F b)) ∧
    ∀ b ∈ s.onPts, F b (pointFix (F b)) = pointFix (F b) := by
  let x (n : ℕ) (b : K) := (F b)^[n] 0
  have step n b : x (n+1) b = F b (x n b) := Function.iterate_succ_apply' ..
  have e (n : ℕ) : Pass R s p (x n) := by
    induction n with
    | zero => exact .zero
    | succ n ih =>
      rw [show x (n+1)=_ from funext (step n)]
      exact h _ ih
  have rate (b) (hb : b ∈ s.onPts) :
      ∀ n : ℕ, Price (p+n*d) (x n b - pointFix (F b)) := by
    apply geom (x := fun n => x n b) hd
    intro n
    induction n with
    | zero => simpa using ((e 1).price hb).sub ((e 0).price hb)
    | succ n ih =>
      simpa only [← step, Nat.cast_succ, add_mul, one_mul, ← add_assoc] using
        lip b hb _ _ ((e (n+1)).nice hb) ((e (n+1)).price hb)
          ((e n).nice hb) ((e n).price hb) _ ih
  have le (q : ℝ) : ∀ᶠ (n : ℕ) in atTop, q ≤ p+n*d := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/d)
    filter_upwards [eventually_ge_atTop n] with m hm
    have : (q-p)/d < m := hn.trans_le (by exact_mod_cast hm)
    linarith [(div_lt_iff₀ hd).mp this]
  have pass : Pass R s p (fun b => pointFix (F b)) :=
    .close e (fun q => (le q).mono fun n hn b hb => (rate b hb n).mono hn)
  refine ⟨pass, fun b hb => eq_of_price fun q => ?_⟩
  obtain ⟨n, hn⟩ := (le q).exists
  have hh := lip b hb _ _ (pass.nice hb) (pass.price hb) ((e n).nice hb) ((e n).price hb)
    _ (rate b hb n).sub_symm
  rw [← step] at hh
  exact (hh.mono (show q ≤ p+n*d+d by linarith)).sub_trans
    ((rate b hb (n+1)).mono (by push_cast; linarith))

def neumann (F : A → A) (x : A) : A := pointFix (fun y => x+F y)

theorem neumann_spec [PriceComplete A] {F : M → A → A} {C : Channel M} {d} (hd : 0 < d)
    (h : Gain R R C d F) {m : K → M} (hm : C.test s.fixed m) (hx : Pass R s p f) :
    Pass R s p (fun b => neumann (F (m b)) (f b)) ∧
    ∀ b ∈ s.onPts,
      f b + F (m b) (neumann (F (m b)) (f b)) = neumann (F (m b)) (f b) :=
  pointFix_spec (F := fun b y => f b + F (m b) y) hd
    (fun _ e => hx.add ((h hm e).lower (by linarith)))
    (fun _ hb _ _ hu _ hv _ _ hp => by
      rw [add_sub_add_left_eq_sub]
      exact h.lip (C.allows hm _ hb) hu hv hp)

end

/-! ## Construction of screens -/

def Screen.prod (R : Screen A) (S : Screen B) : Screen (A × B) where
  nice x := R.nice x.1 ∧ S.nice x.2
  read D f := R.read D (fun b => (f b).1) ∧ S.read D (fun b => (f b).2)
  finite h := by
    obtain ⟨px, hx⟩ := R.finite h.1
    obtain ⟨py, hy⟩ := S.finite h.2
    exact ⟨min px py, hx.mono (min_le_left ..), hy.mono (min_le_right ..)⟩
  zero := ⟨R.zero, S.zero⟩
  sub h k := ⟨R.sub h.1 k.1, S.sub h.2 k.2⟩
  scale h a := ⟨R.scale h.1 a, S.scale h.2 a⟩
  close h c :=
    ⟨R.close (fun n => (h n).1) fun p => (c p).mono fun _ e => e.1,
     S.close (fun n => (h n).2) fun p => (c p).mono fun _ e => e.2⟩
  flat h := ⟨R.flat h.1, S.flat h.2⟩
  mix h k := ⟨R.mix h.1 k.1, S.mix h.2 k.2⟩
  glue h c :=
    ⟨R.glue (fun n => (h n).1) fun p => (c p).mono fun _ e _ hx => (e _ hx).1,
     S.glue (fun n => (h n).2) fun p => (c p).mono fun _ e _ hx => (e _ hx).2⟩

theorem Pass.pair {g : K → B} (h : Pass R s p f) (k : Pass S s p g) :
    Pass (R.prod S) s p (fun b => (f b, g b)) where
  nice hx := ⟨h.nice hx, k.nice hx⟩
  price hx := ⟨h.price hx, k.price hx⟩
  read ok := ⟨h.read ok, k.read ok⟩
  check hx hy hz e u := Prod.ext (h.check hx hy hz e u) (k.check hx hy hz e u)

theorem Pass.fst {v} (h : Pass (R.prod S) s p v) : Pass R s p (fun b => (v b).1) where
  nice hx := (h.nice hx).1
  price hx := (h.price hx).1
  read ok := (h.read ok).1
  check hx hy hz e u := congrArg Prod.fst (h.check hx hy hz e u)

theorem Pass.snd {v} (h : Pass (R.prod S) s p v) : Pass S s p (fun b => (v b).2) where
  nice hx := (h.nice hx).2
  price hx := (h.price hx).2
  read ok := (h.read ok).2
  check hx hy hz e u := congrArg Prod.snd (h.check hx hy hz e u)

def Screen.pi (R : Screen A) (ι : Type) [Finite ι] : Screen (ι → A) where
  nice x := ∀ i, R.nice (x i)
  read D f := ∀ i, R.read D (fun b => f b i)
  finite h := by
    choose p hp using fun i => R.finite (h i)
    obtain ⟨q, hq⟩ := (Set.finite_range p).bddBelow
    exact ⟨q, fun i => (hp i).mono (hq (Set.mem_range_self i))⟩
  zero _ := R.zero
  sub h k i := R.sub (h i) (k i)
  scale h a i := R.scale (h i) a
  close h c i := R.close (fun n => h n i) (fun p => (c p).mono fun _ e => e i)
  flat h i := R.flat (h i)
  mix h k i := R.mix (h i) (k i)
  glue h c i := R.glue (fun n => h n i) (fun p => (c p).mono fun _ e x hx => e x hx i)

variable {ι : Type} [Finite ι]

theorem Pass.pi {v : K → ι → A} (h : ∀ i, Pass R s p (fun b => v b i)) :
    Pass (R.pi ι) s p v where
  nice hx i := (h i).nice hx
  price hx i := (h i).price hx
  read ok i := (h i).read ok
  check hx hy hz e u := funext fun i => (h i).check hx hy hz e u

theorem Pass.slot {v} (h : Pass (R.pi ι) s p v) (i : ι) : Pass R s p (fun b => v b i) where
  nice hx := h.nice hx i
  price hx := h.price hx i
  read ok := h.read ok i
  check hx hy hz e u := congrFun (h.check hx hy hz e u) i

/-- Scalar coefficients. -/
def coin : Screen K where
  nice _ := True
  read D f := LiftsOn f D
  finite _ := exists_price _
  zero := trivial
  sub _ _ := trivial
  scale _ _ := trivial
  close _ _ := trivial
  flat _ := .const _
  mix h k := h.sub k
  glue h c := .limit fun p => let ⟨n, e⟩ := (c p).exists; ⟨_, h n, e⟩

theorem Pass.scalar {c : K} (hc : Price p c) : Pass coin s.fixed p (fun _ => c) :=
  .hold trivial hc

theorem Pass.with_eq (h : Pass R s p f)
    (hq : ∀ x ∈ s.onPts, Price q (f x)) : Pass R s q f :=
  { h with price := fun {x} => hq x }

theorem Pass.mul {c e : K → K} (h : Pass coin s.fixed p c)
    (k : Pass coin s q e) : Pass coin s (p+q) (fun b => c b * e b) where
  nice _ := trivial
  price hx := (h.price hx).mul (k.price hx)
  read ok := LiftsOn.mul (h.read ok) (k.read ok)
  check hx hy hz t w := by
    obtain ⟨hx', hy'⟩ := h.fixed hx hy hz t
    rw [hx', hy', k.check hx hy hz t w]
    simp only [smul_eq_mul]
    ring

theorem Pass.inv {c : K → K} (h : Pass coin s.fixed p c)
    (l : ∀ x ∈ s.onPts, Low q (c x)) :
    Pass coin s.fixed (-q) (fun b => (c b)⁻¹) where
  nice _ := trivial
  price hx := (l _ hx).inv
  read ok := LiftsOn.inv (h.read ok) (fun x hx => (l x hx).ne_zero)
  check hx hy hz t w := by
    obtain ⟨hx', hy'⟩ := h.fixed hx hy hz t
    rcases w with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp [hx', hy']

/-- The degenerate channel. -/
def solo : Channel Unit where
  ok _ := True
  test _ _ := True
  allows _ _ _ := trivial
  holds _ _ _ := trivial

end

/-!
# Radial profiles

Here we implement a version of Schwartz space directly in the price
completion: liftable, holomorphic of width 0, and vanishing outside
price 0. Price 0 of a profile subsumes control of *all* seminorms
(linear growth rates in derivative order are not needed).

We use `Pass cloth` to state regularity, price and linearity for
families; see Test. `Coat` is an analogous predicate for families
of multipliers which need only be controlled on inputs of price 0.
-/

open ZoomCalc

variable [Zoom]

/-- Ambient profiles. -/
abbrev Profile := K → K

structure Fleet (f : Profile) : Prop where
  lifts : Lifts f
  hol (x) : Hol f (disc 0 x)
  far {x} : ¬Price 0 x → f x = 0

@[no_expose] def D (f : Profile) : Profile := fun x => difZ f x 1

def face : Set K := {x | Price 0 x}

def rim : K := mon (-1)

theorem rim_far {x : K} (hx : Price 0 x) : |x| < rim :=
  price_mon_all_iff.mp hx _ (by norm_num)

theorem face_disc {x y : K} (hy : y ∈ disc 0 x) : Price 0 y ↔ Price 0 x := by
  have h : Price 0 (y-x) := High.price hy
  exact ⟨fun p => by simpa using h.sub_symm.add p, fun p => by simpa using h.add p⟩

namespace Fleet
variable {f g : Profile}

theorem zero : Fleet 0 := ⟨.const _, fun _ => .const _, fun _ => rfl⟩

theorem sub (h : Fleet f) (j : Fleet g) : Fleet (f-g) where
  lifts := h.lifts.sub j.lifts
  hol x := (h.hol x).sub (j.hol x)
  far e := by rw [Pi.sub_apply, h.far e, j.far e, sub_self]

theorem add (h : Fleet f) (j : Fleet g) : Fleet (f+g) := by
  simpa using h.sub (zero.sub j)

theorem scale (h : Fleet f) (a : K) : Fleet (a • f) where
  lifts := (LiftsOn.const a).mul h.lifts
  hol x := (Hol.const a).mul (h.hol x)
  far e := by rw [Pi.smul_apply, h.far e, smul_zero]

theorem mul (h : Fleet f) (j : Fleet g) : Fleet (f*g) where
  lifts := h.lifts.mul j.lifts
  hol x := (h.hol x).mul (j.hol x)
  far e := by rw [Pi.mul_apply, h.far e, zero_mul]

theorem close [ArcTheory] {g : ℕ → Profile} (h : ∀ n, Fleet (g n)) (j : Convs g f) :
    Fleet f where
  lifts := .limit fun p => let ⟨n, e⟩ := (j p).exists; ⟨_, (h n).lifts, fun x _ => e x⟩
  hol x := by
    intro c hc m
    apply arc_of_convs (fun n => (h n).hol x hc m)
    exact fun _ _ p => (j p).mono fun _ e => e _
  far e := eq_of_price fun p => by
    obtain ⟨n, w⟩ := (j p).exists
    rw [← (h n).far e]
    exact (Price.sub_symm (w _))

theorem finite [GenericTheory] [IntegrationTheory] (h : Fleet f) : ∃ p, Price p f := by
  have hc : CompactZ (boxZ (-rim) rim).set := MeasureZ.Finite.compact_set
  obtain ⟨p, e⟩ := hc.exists_price_image (h.lifts.restrict _)
  refine ⟨p, fun x => ?_⟩
  by_cases hx : Price 0 x
  · apply e
    rw [boxZ_set_k]
    exact Set.Icc_subset_uIcc (abs_le.mp (rim_far hx).le)
  rw [h.far hx]
  exact .zero

end Fleet

def cloth [ArcTheory] [GenericTheory] [IntegrationTheory] : Screen Profile where
  nice := Fleet
  read U f := LiftsOn (Function.uncurry f) (U ×ˢ Set.univ)
  zero := .zero
  finite := Fleet.finite
  sub := Fleet.sub
  scale := Fleet.scale
  close := Fleet.close
  flat h := h.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)
  mix h j := h.sub j
  glue h c := .limit fun p => let ⟨n, e⟩ := (c p).exists; ⟨_, h n, fun _ hx => e _ hx.1 _⟩

variable {s : Strip} {p q : ℝ}

/-! ## Differentiation -/

namespace Fleet
variable {f g : Profile} [ArcTheory]

theorem has (h : Fleet f) (x) : HasDifZ f x 1 (D f x) :=
  ArcTheory.hasDifZ ((h.hol x).at_disc mem_disc_self) _

theorem D_sub (h : Fleet f) (j : Fleet g) : D (f - g) = D f - D g :=
  funext fun x => ((h.has x).sub (j.has x)).difZ

theorem price_D (h : Fleet f) (hp : Price p f) : Price p (D f) := by
  intro x
  simpa only [D, add_zero, sub_zero] using (h.hol x).price_difZ_disc (fun y _ => hp y) mem_disc_self Price.one

theorem deriv [TransferTheory] [FilterTheory] (h : Fleet f) : Fleet (D f) where
  hol x := by unfold D; exact (h.hol x).hol_difZ_const (.disc ..) 1
  far {x} hx := by
    unfold D
    apply HasDifZ.difZ
    apply HasDifZ.congr (.const 0)
    apply (NearZ.disc 0 x).mono
    exact fun _ hy => (h.far (mt (face_disc hy).mp hx)).symm
  lifts := by
    unfold D
    have hp : Lifts (fun x : K => (x, (1 : K))) := LiftsOn.id.pair (.const _)
    have := (h.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)).comp
      hp (fun _ _ => ⟨trivial, trivial⟩)
    exact this

end Fleet

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory] {f g : K → Profile}

theorem Pass.rapid (h : Pass cloth s p f) {x} (hx : x ∈ s.onPts) : Fleet (f x) := h.nice hx

theorem Pass.family (h : Pass cloth s p f) :
    s.family → LiftsOn (Function.uncurry f) (s.onPts ×ˢ Set.univ) := h.read

theorem Pass.deriv [TransferTheory] [FilterTheory] (h : Pass cloth s p f) :
    Pass cloth s p (fun b => D (f b)) where
  nice hx := (h.rapid hx).deriv
  price hx := (h.rapid hx).price_D (h.price hx)
  check {i j k a b} hi hj hk e w := by
    rw [h.check hi hj hk e w]
    exact funext fun x =>
      ((((h.rapid hi).has x).const_smul a).add (((h.rapid hj).has x).const_smul b)).difZ
  read ok := by
    change LiftsOn (fun z : K × K => difZ (f z.1) z.2 1) (s.onPts ×ˢ Set.univ)
    have aux : LiftsOn (fun z : (K × K) × K => f z.1.1 z.2)
        {z | z.1 ∈ s.onPts ×ˢ Set.univ ∧ z.2 ∈ disc 0 z.1.2} :=
      (h.family ok).comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hw => ⟨hw.1.1, trivial⟩)
    have := LiftsOn.difZ_family (a := @Prod.snd K K) (f := fun z => f z.1) aux
      (fun _ hz => (h.rapid hz.1).hol _) LiftsOn.id.snd (.const 1)
    exact this

end

/-! ## Multipliers -/

structure Coat (s : Strip) (p : ℝ) (f : K → Profile) : Prop where
  hol {i x} : i ∈ s.onPts → Price 0 x → Hol (f i) (disc 0 x)
  price {i x} : i ∈ s.onPts → Price 0 x → Price p (f i x)
  lifts {i} : i ∈ s.onPts → LiftsOn (f i) face
  family : s.family → LiftsOn (Function.uncurry f) (s.onPts ×ˢ face)
  check {i j k a b} : i ∈ s.onPts → j ∈ s.onPts → k ∈ s.onPts →
    s.mark i j k → s.weights a b → ∀ x, Price 0 x → f k x = a * f i x + b * f j x

variable {f g : K → Profile}

namespace Coat

theorem lower (h : Coat s p f) (hq : q ≤ p) : Coat s q f :=
  { h with price := fun hi hx => (h.price hi hx).mono hq }

theorem fixed (h : Coat s.fixed p f) {i j k x}
    (hi : i ∈ s.onPts) (hj : j ∈ s.onPts) (hk : k ∈ s.onPts)
    (e : s.mark i j k) (hx : Price 0 x) :
    f i x = f k x ∧ f j x = f k x := by
  constructor
  · simpa using (h.check hi hj hk e (Or.inl ⟨rfl, rfl⟩) x hx).symm
  · simpa using (h.check hi hj hk e (Or.inr ⟨rfl, rfl⟩) x hx).symm

theorem congr (h : Coat s p f)
    (e : ∀ i ∈ s.onPts, ∀ x, Price 0 x → f i x = g i x) :
    Coat s p g where
  hol hi hx := (h.hol hi hx).congr (fun _ hy => e _ hi _ ((face_disc hy).mpr hx))
  price hi hx := e _ hi _ hx ▸ h.price hi hx
  lifts hi := (h.lifts hi).congr (fun _ hx => e _ hi _ hx)
  family ok := (h.family ok).congr (fun _ hz => e _ hz.1 _ hz.2)
  check hi hj hk t w x hx := by
    rw [← e _ hi _ hx, ← e _ hj _ hx, ← e _ hk _ hx, h.check hi hj hk t w x hx]

theorem zero : Coat s p (fun _ => 0) where
  hol _ _ := .const _
  price _ _ := .zero
  lifts _ := .const _
  family _ := .const _
  check _ _ _ _ _ _ _ := by simp

theorem sub (h : Coat s p f) (j : Coat s p g) : Coat s p (fun i => f i - g i) where
  hol hi hx := (h.hol hi hx).sub (j.hol hi hx)
  price hi hx := (h.price hi hx).sub (j.price hi hx)
  lifts hi := (h.lifts hi).sub (j.lifts hi)
  family ok := (h.family ok).sub (j.family ok)
  check hi hj hk t w x hx := by
    simp only [Pi.sub_apply, h.check hi hj hk t w x hx, j.check hi hj hk t w x hx]
    ring

theorem neg (h : Coat s p f) : Coat s p (fun i => - f i) := by simpa using zero.sub h

theorem add (h : Coat s p f) (j : Coat s p g) : Coat s p (fun i => f i + g i) := by
  simpa using h.sub j.neg

theorem mul (h : Coat s.fixed p f) (j : Coat s q g) :
    Coat s (p+q) (fun i => f i * g i) where
  hol hi hx := (h.hol hi hx).mul (j.hol hi hx)
  price hi hx := (h.price hi hx).mul (j.price hi hx)
  lifts hi := (h.lifts hi).mul (j.lifts hi)
  family ok := (h.family ok).mul (j.family ok)
  check hi hj hk t w x hx := by
    obtain ⟨u, v⟩ := h.fixed hi hj hk t hx
    simp only [Pi.mul_apply, u, v, j.check hi hj hk t w x hx]
    ring

end Coat

/-- Constant profile. -/
def C (a : K) : Profile := fun _ => a

@[simp] theorem C_apply (a x : K) : C a x = a := rfl

def X : Profile := id

@[simp] theorem X_apply (x : K) : X x = x := rfl

theorem Pass.wrap {c : K → K} (h : Pass coin s p c) : Coat s p (fun i => C (c i)) where
  hol _ _ := .const _
  price hi _ := h.price hi
  lifts _ := .const _
  family ok := by
    change LiftsOn (fun z : K × K => c z.1) _
    exact LiftsOn.comp (h.read ok) LiftsOn.id.fst (fun _ hz => hz.1)
  check hi hj hk t w _ _ := h.check hi hj hk t w

theorem xcoat : Coat s.fixed 0 (fun _ => X) where
  hol _ _ := .id
  price _ hx := hx
  lifts _ := .id
  family _ := LiftsOn.id.snd
  check _ _ _ _ w _ _ := by rcases w with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp

section

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem Pass.peel (h : Pass cloth s p f) : Coat s p f where
  hol hi _ := (h.rapid hi).hol _
  price hi _ := h.price hi _
  lifts hi := (h.rapid hi).lifts.restrict _
  family ok := (h.family ok).mono (fun _ hz => ⟨hz.1, trivial⟩)
  check hi hj hk t w x _ := congrFun (h.check hi hj hk t w) x

theorem Coat.wear (h : Coat s p f)
    (lift : ∀ i ∈ s.onPts, Lifts (f i))
    (family : s.family → LiftsOn (Function.uncurry f) (s.onPts ×ˢ Set.univ))
    (far : ∀ i ∈ s.onPts, ∀ x, ¬Price 0 x → f i x = 0) : Pass cloth s p f where
  nice hi := by
    refine ⟨lift _ hi, fun x => ?_, far _ hi _⟩
    by_cases hx : Price 0 x
    · exact h.hol hi hx
    · exact (Hol.const 0).congr (fun _ hy => (far _ hi _ (mt (face_disc hy).mp hx)).symm)
  price hi x := by
    by_cases hx : Price 0 x
    · exact h.price hi hx
    rw [far _ hi x hx]; exact .zero
  read := family
  check hi hj hk t w := funext fun x => by
    by_cases hx : Price 0 x
    · exact h.check hi hj hk t w x hx
    simp [far _ hi x hx, far _ hj x hx, far _ hk x hx]

end

theorem liftsOn_product {A R : Type} [Reps A R] {U V : Set A} {f g : A → K}
    (hf : LiftsOn f V) (hg : LiftsOn g U)
    (hp : ∀ x ∈ V, Price p (f x))
    (supp : ∀ x ∈ U, g x ≠ 0 → x ∈ V) : LiftsOn (fun x => f x * g x) U := by
  apply LiftsOn.glue_approx Bool
  intro q
  refine ⟨fun b x => cond b (g x ≠ 0) (High (q - p) (g x)), ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact .high hg _
    · exact .ne hg (.const _)
  · intro x _
    by_cases hx : g x = 0
    · exact ⟨false, show High _ (g x) from hx.symm ▸ High.zero⟩
    · exact ⟨true, hx⟩
  · rintro (_|_)
    · refine ⟨_, .const 0, fun x hx e => ?_⟩
      by_cases hz : g x = 0
      · rw [hz, mul_zero, sub_self]; exact .zero
      simpa using ((hp x (supp x hx hz)).mul (High.price e)).neg
    · exact ⟨_, (hf.mono (fun x hx => supp x hx.1 hx.2)).mul
        (hg.mono (fun _ hx => hx.1)), fun _ _ _ => by rw [sub_self]; exact .zero⟩

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem Coat.paint (h : Coat s.fixed p f) (j : Pass cloth s q g) :
    Pass cloth s (p+q) (fun i => f i * g i) :=
  (h.mul j.peel).wear
    (fun _ hi => liftsOn_product (h.lifts hi) (j.rapid hi).lifts (fun _ => h.price hi)
      (fun _ _ e => by_contra fun hx => e ((j.rapid hi).far hx)))
    (fun ok => liftsOn_product (h.family ok) (j.family ok) (fun _ hz => h.price hz.1 hz.2)
      (fun _ hz e => ⟨hz.1, by_contra fun hx => e ((j.rapid hz.1).far hx)⟩))
    (fun _ hi _ hx => by rw [Pi.mul_apply, (j.rapid hi).far hx, mul_zero])

theorem Coat.stain (h : Coat s p f) (j : Pass cloth s.fixed q g) :
    Pass cloth s (p+q) (fun i => f i * g i) := by
  have u : Coat s (p+q) (fun i => f i * g i) :=
    ((j.peel.mul h).lower (add_comm p q).le).congr (fun _ _ _ _ => mul_comm _ _)
  exact u.wear
    (fun _ hi => liftsOn_product (h.lifts hi) (j.rapid hi).lifts (fun _ => h.price hi)
      (fun _ _ e => by_contra fun hx => e ((j.rapid hi).far hx)))
    (fun ok => liftsOn_product (h.family ok) (j.family ok) (fun _ hz => h.price hz.1 hz.2)
      (fun _ hz e => ⟨hz.1, by_contra fun hx => e ((j.rapid hz.1).far hx)⟩))
    (fun _ hi _ hx => by simp [(j.rapid hi).far hx])

end

/-! ## Primitives and integrals -/

@[no_expose] def past (f : Profile) : Profile := fun x => integralZ (boxZ (-rim) x) f
def tot (f : Profile) : K := past f rim
def future (f : Profile) : Profile := C (tot f) - past f

theorem past_sub (f g : Profile) : past (f - g) = past f - past g :=
  funext fun _ => integralZ_sub _ f g
theorem past_add (f g : Profile) : past (f + g) = past f + past g :=
  funext fun _ => integralZ_add _ f g
theorem past_scale (a : K) (f : Profile) : past (a • f) = a • past f :=
  funext fun _ => integralZ_smul _ a f

theorem tot_sub (f g : Profile) : tot (f-g) = tot f - tot g := congrFun (past_sub f g) _
theorem tot_add (f g : Profile) : tot (f+g) = tot f + tot g := congrFun (past_add f g) _
theorem tot_scale (a : K) (f : Profile) : tot (a • f) = a * tot f := congrFun (past_scale a f) _

def Beyond (x : K) : Prop := ∀ y : K, Price 0 y → y < x

theorem mon_beyond {r} (hr : r < 0) : Beyond (mon r) :=
  fun _ hy => (le_abs_self _).trans_lt (price_mon_all_iff.mp hy _ hr)

theorem rim_beyond : Beyond rim := mon_beyond (by norm_num)
theorem rim_near : Beyond (- - rim) := by simpa using rim_beyond

namespace Fleet

-- use a different name to avoid section `f`.

variable {u : Profile}
theorem right (h : Fleet u) {a} (ha : Beyond a) : u a = 0 := h.far fun p => lt_irrefl _ (ha a p)
theorem left (h : Fleet u) {a} (ha : Beyond (-a)) : u a = 0 :=
  h.far fun p => lt_irrefl _ (ha (-a) p.neg)

theorem past_left (h : Fleet u) {a} (ha : Beyond (-a)) : past u a = 0 := by
  rw [past, ← integralZ_zero (boxZ (-rim) a)]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro x hx
  apply h.far
  intro p
  exact (not_lt_of_ge hx.2) (max_lt (neg_lt.mp (rim_beyond (-x) p.neg)) (neg_lt_neg_iff.mp (ha _ p.neg)))

variable [IntegrationTheory]

theorem run (h : Fleet u) (a b) : integralZ (boxZ a b) u = past u b - past u a :=
  eq_sub_of_add_eq' (boxZ_add_k (h.lifts.restrict _))

theorem past_right (h : Fleet u) {a} (ha : Beyond a) : past u a = tot u := by
  rw [tot, ← sub_eq_zero, ← h.run, ← integralZ_zero (boxZ rim a)]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro x hx
  apply h.far
  intro p
  exact (not_lt_of_ge hx.1) (lt_min (rim_beyond x p) (ha x p))

theorem past_price [GenericTheory] (h : Fleet u) (hp : Price p u) : Price p (past u) := by
  intro x
  refine price_mon_all_iff.mpr fun q hq => ?_
  obtain ⟨r, hr, hr'⟩ := exists_between (sub_neg.mpr hq)
  suffices Price (r+p) (past u x) from price_mon_all_iff.mp this q (by linarith)
  have big := mon_beyond hr'
  have aux (y) (hy : Price r y) : Price (r+p) (past u y) := by
    rw [← sub_zero (past u y), ← h.past_left (a := -mon r) (by simpa), ← h.run]
    refine price_integralZ_finite ?_ (h.lifts.restrict _) (fun t _ => hp t)
    rw [boxZ_mass_k]
    exact hy.sub ((Price.mon _).neg)
  rcases le_total x (-mon r) with l|l
  · rw [h.past_left (fun _ hy => (big _ hy).trans_le (le_neg.mpr l))]
    exact .zero
  rcases le_total (mon r) x with r'|r'
  · rw [h.past_right (fun _ hy => (big _ hy).trans_le r'), ← h.past_right big]
    exact aux _ (.mon _)
  exact aux _ (.of_mon (abs_le.mpr ⟨l, r'⟩))

theorem past_hol (h : Fleet u) (x) : Hol (past u) (disc 0 x) := by
  intro c hc m
  apply arc_boxZ (f := fun _ => u) (.const (-rim)) hc (fun _ _ => h.lifts.restrict _)
  intro y hy
  rw [unitZ_set_k] at hy
  change Arc (fun t => u (-rim + (c t - -rim)*y))
  apply h.hol (-rim + (x - -rim)*y) ((Arc.const _).add ((hc.sub (.const _)).mul (.const _)))
  intro t ht
  change High 0 (_ - _)
  rw [add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right]
  simpa using High.mul_price (m ht) (Price.one.of_le hy.1 hy.2)

theorem past_has (h : Fleet u) (x) : HasDifZ (past u) x 1 (u x) :=
  hasDifZ_primitive h.lifts (Set.subset_univ _) .univ

theorem past_lifts (h : Fleet u) : Lifts (past u) :=
  liftsOn_boxZ (f := fun _ => u) (.const _) .id (h.lifts.comp LiftsOn.id.snd (fun _ _ => trivial))

theorem past_D [ArcTheory] [TransferTheory] [FilterTheory] (h : Fleet u) :
    past (D u) = u := by
  funext x
  rw [past, integralZ_eq_sub (h.lifts.restrict _) (h.deriv.lifts.restrict _) (fun y _ => h.has y),
    h.left rim_near, sub_zero]

theorem tot_D [ArcTheory] [TransferTheory] [FilterTheory] (h : Fleet u) : tot (D u) = 0 := by
  rw [tot, h.past_D, h.right rim_beyond]

end Fleet

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem Pass.before (h : Pass cloth s p f) : Coat s p (fun i => past (f i)) where
  hol hi _ := (h.rapid hi).past_hol _
  price hi _ := (h.rapid hi).past_price (h.price hi) _
  lifts hi := (h.rapid hi).past_lifts.restrict _
  family ok := by
    have u := h.family ok
    change LiftsOn (fun (z : K × K) => integralZ (boxZ (-rim) z.2) (f z.1)) _
    apply liftsOn_boxZ (.const _) LiftsOn.id.snd
    exact u.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hz => ⟨hz.1.1, trivial⟩)
  check hi hj hk t w x _ := by
    rw [h.check hi hj hk t w, past_add, past_scale, past_scale]
    rfl

theorem Pass.total (h : Pass cloth s p f) : Pass coin s p (fun i => tot (f i)) where
  nice _ := trivial
  price hi := (h.rapid hi).past_price (h.price hi) _
  read ok := liftsOn_boxZ (f := f) (.const (-rim)) (.const rim)
    ((h.family ok).mono (fun _ hz => ⟨hz.1, trivial⟩))
  check hi hj hk t w := by rw [h.check hi hj hk t w, tot_add, tot_scale, tot_scale]; rfl

theorem Pass.after (h : Pass cloth s p f) : Coat s p (fun i => future (f i)) :=
  h.total.wrap.sub h.before

end

/-! ## Green operator for the radial potential -/

/-- The kernel max(x, y). -/
@[no_expose] def wall (u : Profile) : Profile := X * past u + future (X * u)

section
variable {u : Profile}

theorem Cmul (a : K) (u : Profile) : C a * u = a • u := rfl

theorem future_add (u v : Profile) : future (u+v) = future u + future v := by
  rw [future, tot_add, past_add, future, future]
  funext x; simp; ring

theorem future_scale (a : K) (u : Profile) : future (a • u) = a • future u := by
  rw [future, tot_scale, past_scale, future]
  funext x; simp; ring

theorem future_sub (u v : Profile) : future (u-v) = future u - future v := by
  rw [eq_sub_iff_add_eq, ← future_add, sub_add_cancel]

theorem wall_add (u v : Profile) : wall (u+v) = wall u + wall v := by
  rw [wall, past_add, mul_add, mul_add, future_add, wall, wall]
  abel

theorem wall_sub (u v : Profile) : wall (u-v) = wall u - wall v := by
  rw [eq_sub_iff_add_eq, ← wall_add, sub_add_cancel]

theorem wall_scale (a : K) (u : Profile) : wall (a • u) = a • wall u := by
  rw [wall, past_scale, mul_smul_comm, mul_smul_comm, future_scale, wall, smul_add]

theorem Fleet.weight (h : Fleet u) : Fleet (X * u) where
  lifts := LiftsOn.id.mul h.lifts
  hol x := Hol.id.mul (h.hol x)
  far e := by rw [Pi.mul_apply, h.far e, mul_zero]
namespace Fleet
variable [IntegrationTheory]

theorem wall_lifts (h : Fleet u) : Lifts (wall u) :=
  (LiftsOn.id.mul h.past_lifts).add ((LiftsOn.const _).sub h.weight.past_lifts)

theorem wall_hol (h : Fleet u) (x) : Hol (wall u) (disc 0 x) :=
  (Hol.id.mul (h.past_hol x)).add ((Hol.const _).sub (h.weight.past_hol x))

theorem future_has (h : Fleet u) (x) : HasDifZ (future u) x 1 (-u x) := by
  rw [← zero_sub]
  exact (HasDifZ.const _).sub (h.past_has x)

theorem wall_has (h : Fleet u) (x) : HasDifZ (wall u) x 1 (past u x) := by
  have hx : HasDifZ X x 1 1 := .id
  have := (hx.mul (h.past_has x)).add (h.weight.future_has x)
  rw [one_mul, Pi.mul_apply, add_neg_cancel_right] at this
  exact this

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem future_D (h : Fleet u) : future (D u) = -u := by
  rw [future, h.past_D, h.tot_D]
  funext; simp

theorem wall_D (h : Fleet u) : wall (D u) = - future u := by
  have id : D (X * u) = u + X * D u := by
    funext x
    have := ((show HasDifZ X x 1 1 from .id).mul (h.has x)).difZ
    rw [one_mul] at this
    exact this
  rw [wall, h.past_D, eq_sub_of_add_eq' id.symm, future_sub, h.weight.future_D]
  abel

end Fleet

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem Pass.weight (h : Pass cloth s p f) : Pass cloth s p (fun i => X * f i) :=
  (xcoat.paint h).lower (by simp)

theorem Pass.wallCoat (h : Pass cloth s p f) : Coat s p (fun i => wall (f i)) :=
  ((xcoat.mul h.before).lower (by simp)).add h.weight.after

end

/-! ## Comparing with a leading expression

To compare two expressions with coefficients close at accuracy `w`, we
index the expressions by Bool (usually `false` is the leading one).
`Duet` asks for both to pass with specified price and their difference
to have price at least that plus `w`. Similarly for `Tint` for multipliers.
-/

section
variable {A B : Type} [AddCommGroup A] [Prices A] [Module K A]
  [AddCommGroup B] [Prices B] [Module K B]

structure Duet (R : Screen A) (s : Strip) (w p : ℝ) (u : Bool → K → A) : Prop where
  play t : Pass R s p (u t)
  delta {i} : i ∈ s.onPts → Price (p+w) (u true i - u false i)

variable {R : Screen A} {S : Screen B} {w : ℝ} {u v : Bool → K → A}

theorem Pass.twice {g} (h : Pass R s.fixed p g) : Pass R s.fixed.fixed p g := h

theorem Duet.twice (h : Duet R s.fixed w p u) : Duet R s.fixed.fixed w p u := h

theorem Duet.lower (h : Duet R s w p u) (hq : q ≤ p) : Duet R s w q u :=
  ⟨fun t => (h.play t).lower hq, fun hi => (h.delta hi).mono (by gcongr)⟩

theorem Duet.widen (h : Duet R s w p u) (hq : q ≤ w) : Duet R s q p u :=
  ⟨h.play, fun hi => (h.delta hi).mono (by gcongr)⟩

theorem Duet.pair {z : Bool → K → B} (h : Duet R s w p u) (j : Duet S s w p z) :
    Duet (R.prod S) s w p (fun t i => (u t i, z t i)) :=
  ⟨fun t => (h.play t).pair (j.play t), fun hi => ⟨h.delta hi, j.delta hi⟩⟩

theorem Duet.fst {x} (h : Duet (R.prod S) s w p x) :
    Duet R s w p (fun t i => (x t i).1) :=
  ⟨fun t => (h.play t).fst, fun hi => (h.delta hi).1⟩

theorem Duet.snd {x} (h : Duet (R.prod S) s w p x) :
    Duet S s w p (fun t i => (x t i).2) :=
  ⟨fun t => (h.play t).snd, fun hi => (h.delta hi).2⟩

variable {ι : Type} [Finite ι]

theorem Duet.pi {z : Bool → K → ι → A} (h : ∀ a, Duet R s w p (fun t i => z t i a)) :
    Duet (R.pi ι) s w p z :=
  ⟨fun t => .pi (fun a => (h a).play t), fun hi a => (h a).delta hi⟩

theorem Duet.slot {z} (h : Duet (R.pi ι) s w p z) (a : ι) :
    Duet R s w p (fun t i => z t i a) :=
  ⟨fun t => (h.play t).slot a, fun hi => h.delta hi a⟩

variable [PriceGroup A]

theorem Pass.duet {x} (h : Pass R s p x) (w : ℝ) : Duet R s w p (fun _ => x) :=
  ⟨fun _ => h, fun _ => by rw [sub_self]; exact .zero⟩

theorem Duet.zero : Duet R s w p (fun _ _ => 0) := Pass.zero.duet _

theorem Duet.gap (h : Duet R s w p u) : Pass R s (p+w) (fun i => u true i - u false i) :=
  ((h.play true).sub (h.play false)).with_eq (fun _ => h.delta)

theorem Duet.sub (h : Duet R s w p u) (j : Duet R s w p v) :
    Duet R s w p (fun t i => u t i - v t i) :=
  ⟨fun t => (h.play t).sub (j.play t), fun hi => by
    rw [sub_sub_sub_comm]; exact (h.delta hi).sub (j.delta hi)⟩

theorem Duet.neg (h : Duet R s w p u) : Duet R s w p (fun t i => -u t i) := by
  simpa using zero.sub h

theorem Duet.add (h : Duet R s w p u) (j : Duet R s w p v) :
    Duet R s w p (fun t i => u t i + v t i) := by
  simpa using h.sub j.neg

end

variable {w : ℝ}

structure Tint (s : Strip) (w p : ℝ) (u : Bool → K → Profile) : Prop where
  play t : Coat s p (u t)
  delta {i x} : i ∈ s.onPts → Price 0 x → Price (p+w) (u true i x - u false i x)

variable {u v : Bool → K → Profile}

theorem Tint.lower (h : Tint s w p u) (hq : q ≤ p) : Tint s w q u :=
  ⟨fun t => (h.play t).lower hq, fun hi hx => (h.delta hi hx).mono (by gcongr)⟩

theorem Coat.tint {x} (h : Coat s p x) (w : ℝ) : Tint s w p (fun _ => x) :=
  ⟨fun _ => h, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem Tint.sub (h : Tint s w p u) (j : Tint s w p v) :
    Tint s w p (fun t i => u t i - v t i) :=
  ⟨fun t => (h.play t).sub (j.play t), fun hi hx => by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]; exact (h.delta hi hx).sub (j.delta hi hx)⟩

theorem Tint.neg (h : Tint s w p u) : Tint s w p (fun t i => -u t i) := by
  simpa using (Coat.zero.tint w).sub h

theorem Tint.add (h : Tint s w p u) (j : Tint s w p v) :
    Tint s w p (fun t i => u t i + v t i) := by
  simpa using h.sub j.neg

theorem price_product_gap {a a' b b' : K} (ha : Price 0 a) (hb : Price p b')
    (u : Price (0+w) (a-a')) (v : Price (p+w) (b-b')) :
    Price (p+w) (a*b - a'*b') := by
  rw [show a*b - a'*b' = a*(b-b') + b'*(a-a') by ring]
  exact Price.add (by simpa using ha.mul v) (by simpa using hb.mul u)

theorem Duet.mul {a b} (h : Duet coin s.fixed w 0 a) (j : Duet coin s w p b) :
    Duet coin s w p (fun t i => a t i * b t i) :=
  ⟨fun t => ((h.play t).mul (j.play t)).lower (by simp), fun hi =>
    price_product_gap ((h.play true).price hi) ((j.play false).price hi) (h.delta hi) (j.delta hi)⟩

theorem Duet.wrap {a} (h : Duet coin s w p a) : Tint s w p (fun t i => C (a t i)) :=
  ⟨fun t => (h.play t).wrap, fun hi _ => h.delta hi⟩

theorem Tint.mul (h : Tint s.fixed w 0 u) (j : Tint s w p v) :
    Tint s w p (fun t i => u t i * v t i) :=
  ⟨fun t => ((h.play t).mul (j.play t)).lower (by simp), fun hi hx =>
    price_product_gap ((h.play true).price hi hx) ((j.play false).price hi hx)
      (h.delta hi hx) (j.delta hi hx)⟩

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem Duet.peel (h : Duet cloth s w p u) : Tint s w p u :=
  ⟨fun t => (h.play t).peel, fun hi _ => h.delta hi _⟩

theorem Tint.wear (h : Tint s w p u) (k : ∀ t, Pass cloth s p (u t)) :
    Duet cloth s w p u := by
  refine ⟨k, fun hi x => ?_⟩
  by_cases hx : Price 0 x
  · exact h.delta hi hx
  rw [Pi.sub_apply, ((k true).rapid hi).far hx, ((k false).rapid hi).far hx, sub_self]
  exact .zero

theorem Tint.paint (h : Tint s.fixed w 0 u) (j : Duet cloth s w p v) :
    Duet cloth s w p (fun t i => u t i * v t i) :=
  (h.mul j.peel).wear (fun t => ((h.play t).paint (j.play t)).lower (by simp))

theorem Tint.stain (h : Tint s w p u) (j : Duet cloth s.fixed w 0 v) :
    Duet cloth s w p (fun t i => u t i * v t i) := by
  apply Tint.wear
  · simpa only [mul_comm (v _ _)] using j.peel.mul h
  · exact fun t => ((h.play t).stain (j.play t)).lower (by simp)

theorem Duet.weight (h : Duet cloth s w p u) : Duet cloth s w p (fun t i => X * u t i) :=
  (xcoat.tint w).paint h

theorem Duet.deriv [TransferTheory] [FilterTheory] (h : Duet cloth s w p u) :
    Duet cloth s w p (fun t i => D (u t i)) :=
  ⟨fun t => (h.play t).deriv, fun hi => by
    rw [← ((h.play true).rapid hi).D_sub ((h.play false).rapid hi)]
    exact h.gap.deriv.price hi⟩

theorem Duet.total (h : Duet cloth s w p u) :
    Duet coin s w p (fun t i => tot (u t i)) :=
  ⟨fun t => (h.play t).total, fun hi => by rw [← tot_sub]; exact h.gap.total.price hi⟩

theorem Duet.before (h : Duet cloth s w p u) : Tint s w p (fun t i => past (u t i)) :=
  ⟨fun t => (h.play t).before, fun hi hx => by
    rw [← Pi.sub_apply, ← past_sub]
    exact h.gap.before.price hi hx⟩

theorem Duet.after (h : Duet cloth s w p u) : Tint s w p (fun t i => future (u t i)) :=
  h.total.wrap.sub h.before

theorem Duet.wallTint (h : Duet cloth s w p u) : Tint s w p (fun t i => wall (u t i)) :=
  ((xcoat.tint w).mul h.before).add h.weight.after

end

theorem Tint.twice (h : Tint s.fixed w p u) : Tint s.fixed.fixed w p u := h

theorem D_eq (u : Profile) (x) : D u x = difZ u x 1 := by rfl

theorem D_eq_of_has {u : Profile} {x a} (h : HasDifZ u x 1 a) : D u x = a := h.difZ

theorem past_eq (u : Profile) (x) : past u x = integralZ (boxZ (-rim) x) u := by rfl

theorem wall_eq (u : Profile) : wall u = X * past u + future (X * u) := by rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
