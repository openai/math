module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Response
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Gain for the torque pairing

The pilot differs from Schwarzschild. In the torque pairing, outside
the transition region the relative motions are rotations; their Lie
derivatives already carry a small factor (spin). In the transition
region we exploit time-reflection grading. The time-even part of the
perturbation there is even smaller, and the time-odd part cannot
contribute without a second time-odd factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Chime

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen AxK
open Screen.SS hiding D Y
open scoped Matrix

open EE Cal

variable [Zoom]

open scoped TensorLinear

/-- Grading of tensor components by the number of time slots mod 2.
For time-even tensors, components of odd grade vanish. -/
def time (i : I4) : Bool := i == 0

structure Gap where
  d : ℝ
  s : ℝ
  nn : 0 ≤ d
  le : d ≤ s

omit [Zoom] in
lemma Gap.pos (g : Gap) : 0 ≤ g.s := g.nn.trans g.le

structure Fine (g : Gap) (p : ℝ) (t : Bool) (a a' : K) : Prop where
  reference : Price p a'
  odd : t = true → a' = 0
  gain : Price (p+g.s) (a-a')
  even : t = false → Price (p+g.s+g.d) (a-a')

variable {g : Gap} {p q : ℝ} {t u : Bool}

namespace Fine
variable {a a' b b' : K}

lemma self (h : Price p a) (ht : t = true → a = 0) : Fine g p t a a :=
  ⟨h, ht, sub_self a ▸ .zero, fun _ => sub_self a ▸ .zero⟩

lemma zero : Fine g p t 0 0 := self .zero fun _ => rfl

lemma const (h : Price p a) : Fine g p false a a := self h (by simp)

lemma tiny (h : Price (p+g.s+g.d) a) : Fine g p t a 0 :=
  ⟨.zero, fun _ => rfl, by rw [sub_zero]; exact h.mono (le_add_of_nonneg_right g.nn),
    fun _ => by rwa [sub_zero]⟩

lemma neg (h : Fine g p t a a') : Fine g p t (-a) (-a') :=
  ⟨h.reference.neg, fun e => by rw [h.odd e, neg_zero],
    by rw [← neg_sub']; exact h.gain.neg, fun e => by rw [← neg_sub']; exact (h.even e).neg⟩

lemma add (h : Fine g p t a a') (k : Fine g p t b b') :
    Fine g p t (a+b) (a'+b') :=
  ⟨h.reference.add k.reference, fun e => by rw [h.odd e, k.odd e, add_zero],
    by rw [add_sub_add_comm]; exact h.gain.add k.gain,
    fun e => by rw [add_sub_add_comm]; exact (h.even e).add (k.even e)⟩

lemma sub (h : Fine g p t a a') (k : Fine g p t b b') : Fine g p t (a-b) (a'-b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

lemma sum {a b : I4 → K} (h : ∀ i, Fine g p t (a i) (b i)) :
    Fine g p t (∑ i, a i) (∑ i, b i) := by
  generalize (Finset.univ : Finset I4) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert _ _ m i => rw [Finset.sum_insert m, Finset.sum_insert m]; exact (h _).add i

lemma price (h : Fine g p t a a') : Price p a := by
  simpa using (h.gain.mono (le_add_of_nonneg_right g.pos)).add h.reference

lemma mul (h : Fine g p t a a') (k : Fine g q u b b') :
    Fine g (p+q) (t ^^ u) (a*b) (a'*b') := by
  have e : a*b - a'*b' = (a-a')*b + a'*(b-b') := by ring
  refine ⟨h.reference.mul k.reference, ?_, ?_, ?_⟩
  · intro m
    have : t = true ∨ u = true := by cases t <;> cases u <;> simp_all only [Bool.false_xor,
      Bool.false_eq_true, or_true, true_or]
    cases this with
    | inl z => rw [h.odd z, zero_mul]
    | inr z => rw [k.odd z, mul_zero]
  · rw [e]
    exact ((h.gain.mul k.price).mono (add_right_comm ..).le).add
      ((h.reference.mul k.gain).mono (add_assoc ..).le)
  · intro m
    have : t = u := by simpa using m
    subst u
    cases t
    · rw [e]
      exact (((h.even rfl).mul k.price).mono (by linarith)).add
        ((h.reference.mul (k.even rfl)).mono (by linarith))
    · simpa [h.odd rfl, k.odd rfl] using
        ((h.gain.mul k.gain).mono (show p+q+g.s+g.d ≤ _ by linarith [g.le]))

lemma switch (h : Fine g p t a a') (e : t = u) : Fine g p u a a' := e ▸ h

lemma at_price (h : Fine g p t a a') (e : p = q) : Fine g q t a a' := e ▸ h

lemma half_mul (h : Fine g p t a a') : Fine g p t (half*a) (half*a') := by
  simpa using (const price_half).mul h

end Fine

def Table (g : Gap) (p : ℝ) (t : Bool) (a b : T4) : Prop :=
  ∀ i j, Fine g p (t ^^ time i ^^ time j) (a i j) (b i j)

namespace Table
variable {a a' b b' : T4}

lemma add (h : Table g p t a a') (k : Table g p t b b') :
    Table g p t (a+b) (a'+b') := fun i j => (h i j).add (k i j)

lemma neg (h : Table g p t a a') : Table g p t (-a) (-a') :=
  fun i j => (h i j).neg

lemma sub (h : Table g p t a a') (k : Table g p t b b') :
    Table g p t (a-b) (a'-b') := fun i j => (h i j).sub (k i j)

lemma at_price (h : Table g p t a a') (e : p = q) : Table g q t a a' := e ▸ h

lemma mul (h : Table g p t a a') (k : Table g q u b b') :
    Table g (p+q) (t ^^ u) (a*b) (a'*b') := by
  have e : ∀ t i l u j : Bool, ((t ^^ i ^^ l) ^^ (u ^^ l ^^ j)) = ((t ^^ u) ^^ i ^^ j) := by
    decide
  exact fun i j => Fine.sum fun l => ((h i l).mul (k l j)).switch (e ..)

lemma scale {c c'} (h : Table g p t a a') (k : Fine g q false c c') :
    Table g (q+p) t (c • a) (c' • a') := by
  intro i j
  simpa only [Matrix.smul_apply, smul_eq_mul, Bool.false_xor] using k.mul (h i j)

lemma pair (h : Table g p t a a') (k : Table g q t b b') :
    Fine g (p+q) false (EE.pair a b) (EE.pair a' b') :=
  Fine.sum fun i => Fine.sum fun j => ((h i j).mul (k i j)).switch (by simp)

lemma raise (h : Table g 0 false a a') (k : Table g p t b b') :
    Table g p t (EE.raise a b) (EE.raise a' b') := by
  simpa [EE.raise] using (h.mul k).mul h

lemma linInv (h : Table g 0 false a a') (k : Table g p t b b') :
    Table g p t (EE.linInv a b) (EE.linInv a' b') := (h.raise k).neg

lemma linRaise (h : Table g 0 false a a') (k : Table g p false b b')
    {c c' d d'} (hc : Table g 0 t c c') (hd : Table g p t d d') :
    Table g p t (EE.linRaise a b c d) (EE.linRaise a' b' c' d') := by
  refine add ((h.raise hd).add ?_) ?_
  · simpa using ((h.linInv k).mul hc).mul h
  · simpa using (h.mul hc).mul (h.linInv k)

lemma tiny (h : Price (p+g.s+g.d) a) : Table g p t a 0 :=
  fun i j => Fine.tiny (h.entry i j)

lemma diff_price (h : Table g p t a a') : Price (p+g.s) (a-a') :=
  fun i j => (h i j).gain

lemma ref (h : Table g p t a a') : Table g p t a' a' :=
  fun i j => .self (h i j).reference (h i j).odd

end Table

/-! ### Ricci variation -/

def Rows (g : Gap) (p : ℝ) (t : Bool) (a b : I4 → T4) : Prop :=
  ∀ i, Table g p (t ^^ time i) (a i) (b i)

def Triple (g : Gap) (p : ℝ) (t : Bool) (a b : I4 → I4 → I4 → K) : Prop :=
  ∀ i j k, Fine g p (t ^^ time i ^^ time j ^^ time k) (a i j k) (b i j k)

def Four (g : Gap) (p : ℝ) (a b : I4 → I4 → I4 → I4 → K) : Prop :=
  ∀ i, Triple g p (time i) (a i) (b i)

lemma Triple.add {a b c d} (h : Triple g p t a b) (k : Triple g p t c d) :
    Triple g p t (a+c) (b+d) := fun i j l => (h i j l).add (k i j l)

lemma Four.add {a b c d} (h : Four g p a b) (k : Four g p c d) :
    Four g p (a+c) (b+d) := fun i => (h i).add (k i)
local instance : Std.Commutative Bool.xor := ⟨by decide⟩

lemma christ {a a' b b'} (h : Table g p t a a') (hb : Rows g q u b b') :
    Triple g (p+q) (t ^^ u) (EE.christ a b) (EE.christ a' b') := by
  have e : ∀ t i l u j k : Bool, ((t ^^ i ^^ l) ^^ (u ^^ j ^^ k ^^ l)) =
      ((t ^^ u) ^^ i ^^ j ^^ k) := by decide
  intro i j k
  exact Fine.half_mul (.sum fun l =>
    ((h i l).mul (((hb j k l).add ((hb k j l).switch (by ac_rfl))).sub
      ((hb l j k).switch (by ac_rfl)))).switch (e ..))

lemma christ₀ {a a' b b'} (h : Table g 0 false a a') (hb : Rows g q u b b') :
    Triple g q u (EE.christ a b) (EE.christ a' b') := by simpa using christ h hb

lemma linChrist {a a' b b' c c' d d'}
    (h : Table g 0 false a a') (hb : Rows g 0 t b b')
    (hc : Table g p false c c') (hd : Rows g p t d d') :
    Triple g p t (EE.linChrist a b c d) (EE.linChrist a' b' c' d') := by
  refine (christ₀ h hd).add ?_
  simpa using christ (h.linInv hc) hb

lemma curl {a b} (h : Four g p a b) : Four g p (EE.curl a) (EE.curl b) :=
  fun i j k l => ((h k i l j).switch (by ac_rfl)).sub ((h l i k j).switch (by ac_rfl))

lemma wedge {a a' b b'} (h : Triple g p false a a') (hb : Triple g q false b b') :
    Four g (p+q) (EE.wedge a b) (EE.wedge a' b') := by
  have e : ∀ i j k l m : Bool,
      ((false ^^ i ^^ k ^^ m) ^^ (false ^^ m ^^ l ^^ j)) = (i ^^ j ^^ k ^^ l) := by decide
  exact fun i j k l => Fine.sum fun m =>
    (((h i k m).mul (hb m l j)).switch (e ..)).sub
      ((((h i l m).mul (hb m k j)).switch (e ..)).switch (by ac_rfl))

lemma contract {a b} (h : Four g p a b) :
    Table g p false (EE.contract a) (EE.contract b) := by
  have e : ∀ k i j : Bool, (k ^^ i ^^ k ^^ j) = (false ^^ i ^^ j) := by decide
  exact fun i j => Fine.sum fun k => (h k i k j).switch (e ..)

lemma linRicci {a a' b b' c c' h h' j j' k k'}
    (ha : Table g 0 false a a') (hb : Rows g 0 false b b')
    (hc : ∀ i, Rows g 0 (time i) (c i) (c' i))
    (hh : Table g p false h h') (hj : Rows g p false j j')
    (hk : ∀ i, Rows g p (time i) (k i) (k' i)) :
    Table g p false (EE.linRicci a b c h j k) (EE.linRicci a' b' c' h' j' k') := by
  have m : Four g p (EE.linDChrist a b c h j k) (EE.linDChrist a' b' c' h' j' k') := by
    intro i
    refine ((linChrist ha (hc i) hh (hk i)).add ?_).add ?_
    · simpa using christ (ha.linInv (hb i)) hj
    · simpa using christ (ha.linRaise hh (hb i) (hj i)).neg hb
  have n := linChrist ha hb hh hj
  have l := christ₀ ha hb
  exact contract (((curl m).add (add_zero p ▸ wedge n l)).add (zero_add p ▸ wedge l n))

lemma A_rev {P : Pilot} {x} (hP : Spot.ricci P.g x = 0) (h : Ten) :
    A P h x = EE.rev (P.g x) (P.g x)⁻¹ (Spot.linRicci P.g h x) := by
  unfold Spot.ricci at hP
  rw [A, Spot.linEinstein, linEinstein, linScalar, scalar, hP, pair_zero, pair_zero,
    add_zero, mul_zero, sub_zero, zero_smul, add_zero]; rfl

structure Data (g : Gap) (p : ℝ) (x : X4) (a b : Ten) : Prop where
  val : Table g p false (a x) (b x)
  one : Rows g p false (Spot.dm a x) (Spot.dm b x)
  two : ∀ i, Rows g p (time i) (Spot.ddm a x i) (Spot.ddm b x i)

lemma table_A {P R : Pilot} {x h k}
    (ha : Data g 0 x P.g R.g) (hu : Table g 0 false (P.g x)⁻¹ (R.g x)⁻¹)
    (hP : Spot.ricci P.g x = 0) (hR : Spot.ricci R.g x = 0)
    (hh : Data g p x h k) :
    Table g p false (A P h x) (A R k x) := by
  rw [A_rev hP, A_rev hR]
  have he : Table g p false (Spot.linRicci P.g h x) (Spot.linRicci R.g k x) :=
    linRicci hu ha.one ha.two hh.val hh.one hh.two
  exact he.sub ((ha.val.scale (hu.pair he).half_mul).at_price (by simp))

lemma lieCov {x y : X4} {l r : I4 → X4} {a b : T4} {c d} {s : ℝ}
    (hx : ∀ i, Fine g (-s) (time i) (x i) (y i))
    (hl : ∀ i j, Fine g 0 (time i ^^ time j) (l i j) (r i j))
    (ha : Table g 0 false a b) (hc : Rows g s false c d) :
    Table g 0 false (EE.lieCov x l a c) (EE.lieCov y r b d) := by
  have m : ∀ i j k : Bool,
      (k ^^ (false ^^ k ^^ i ^^ j)) = (false ^^ i ^^ j) ∧
      ((i ^^ k) ^^ (false ^^ k ^^ j)) = (false ^^ i ^^ j) ∧
      ((j ^^ k) ^^ (false ^^ i ^^ k)) = (false ^^ i ^^ j) := by decide
  intro i j
  simp only [EE.lieCov, Matrix.of_apply]; apply Fine.sum; intro k
  obtain ⟨w, e, f⟩ := m (time i) (time j) (time k)
  exact Fine.add
    (((((hx k).mul (hc k i j)).switch w).at_price (neg_add_cancel s)).add
      ((((hl i k).mul (ha k j)).switch e).at_price (zero_add _)))
    ((((hl j k).mul (ha i k)).switch f).at_price (zero_add _))

/-! ### Even comparison with a time-diagonal reference -/

lemma time_sign (i : I4) : sgn i = if time i then -1 else 1 := by
  cases i using Fin.cases <;> rfl

lemma flip_entry (a : T4) (i j : I4) :
    (keta 4 * a * keta 4) i j = if time i ^^ time j then -a i j else a i j := by
  rw [keta_four, Matrix.mul_diagonal, Matrix.diagonal_mul, time_sign, time_sign]
  cases time i <;> cases time j <;> simp

def Block (a : T4) : Prop := keta 4 * a * keta 4 = a

lemma Block.odd {a} (h : Block a) (i j) (e : (false ^^ time i ^^ time j) = true) :
    a i j = 0 := by
  have t := Matrix.ext_iff.mpr h i j
  rw [Bool.false_xor] at e
  rw [flip_entry, e, ite_eq_left rfl] at t
  linear_combination -t / 2

lemma Block.table {a} (h : Block a) (hp : Price p a) :
    Table g p false a a :=
  fun i j => Fine.self (hp.entry i j) (h.odd i j)

lemma table_compare {a b} (h : Block b) (hp : Price 0 b)
    (hd : Price g.s (a-b)) (he : Price (g.s+g.d) (timeEven (a-b))) :
    Table g 0 false a b := by
  intro i j
  refine ⟨hp.entry i j, h.odd i j, (hd.entry i j).mono (zero_add _).le, fun e => ?_⟩
  have eq : timeEven (a-b) i j = a i j - b i j := by
    rw [Bool.false_xor] at e
    simp only [timeEven, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, flip_entry, e,
      Bool.false_eq_true, ite_false, Matrix.sub_apply]; ring
  rw [← eq, zero_add]; exact he.entry i j

lemma Block.inv {a} (h : Block a) : Block a⁻¹ := by
  have k := congrArg Inv.inv (show _ = _ from h)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, eta_inv, ← mul_assoc] at k
  exact k

lemma table_inv {a b} (h : Table g 0 false a b) (hb : Block b)
    (ha : a⁻¹ * a = 1) (hb' : b * b⁻¹ = 1)
    (hx : Price 0 a⁻¹) (hy : Price 0 b⁻¹) :
    Table g 0 false a⁻¹ b⁻¹ := by
  have e : a⁻¹ = b⁻¹ - EE.raise b⁻¹ (a-b) + a⁻¹ * (a-b) * b⁻¹ * (a-b) * b⁻¹ := by
    have v : a⁻¹ * (a-b) * b⁻¹ = b⁻¹ - a⁻¹ := by
      rw [mul_sub, ha, sub_mul, mul_assoc, hb', mul_one, one_mul]
    rw [v, sub_mul, sub_mul, v, EE.raise]
    abel
  have t : Table g 0 false b⁻¹ b⁻¹ := hb.inv.table hy
  have k := t.sub (t.raise (h.sub h.ref))
  rw [sub_self, show EE.raise b⁻¹ 0 = 0 by simp [EE.raise], sub_zero] at k
  have v : Price (0+g.s+g.d) (a⁻¹ * (a-b) * b⁻¹ * (a-b) * b⁻¹) :=
    ((((hx.mul h.diff_price).mul hy).mul h.diff_price).mul hy).mono (by linarith [g.le])
  simpa only [← e, add_zero] using k.add (.tiny v)

/-! ### Graded bounds through derivatives -/

structure Level (s : ℝ) (x : X4) (f : F4) : Prop where
  hol : Hol f (disc (-s) x)
  quiet : ∀ y ∈ disc (-s) x, D 0 f y = 0

structure Dew (s : ℝ) (x : X4) (g : Gap) (p : ℝ) (t : Bool) (f f' : F4) : Prop where
  left : Level s x f
  right : Level s x f'
  fine : ∀ y ∈ disc (-s) x, Fine g p t (f y) (f' y)

variable {s : ℝ} {x y : X4} {f f' : F4}

lemma thick (h : y ∈ disc (-s) x) : NearZ y (disc (-s) x) :=
  by obtain ⟨p, hp⟩ := WideZ.disc (-s) x; exact ⟨p, hp y h⟩

lemma Level.smooth (h : Level s x f) (hy : y ∈ disc (-s) x) : nice f y :=
  h.hol.atZ (thick hy)

section
variable [ArcTheory]

lemma cost_D (h : Hol f (disc (-s) x)) (hp : ∀ y ∈ disc (-s) x, Price p (f y))
    (hy : y ∈ disc (-s) x) (i : I4) : Price (p+s) (D i f y) := by
  have hi : Price 0 (Pi.single i 1 : X4) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  rw [D_zoom]; simpa using h.price_difZ_disc hp hy hi

variable [Cal.ZoomTheory]

lemma Level.dif (h : Level s x f) (i : I4) : Level s x (D i f) where
  hol := h.hol.hol_difZ_const (.disc _ _) _
  quiet y hy := by
    rw [D_comm (h.smooth hy)]
    refine (D_congr ((h.smooth hy).diff _) (Filter.mem_of_superset ?_ (fun z hz =>
      show D 0 f z = 0 from h.quiet z hz)) i).trans (D_const _ _)
    exact thick hy

lemma Dew.dif (h : Dew s x g p t f f') (i : I4) :
    Dew s x g (p+s) (time i ^^ t) (D i f) (D i f') where
  left := h.left.dif i
  right := h.right.dif i
  fine y hy := by
    by_cases e : i = 0
    · rw [e, h.left.quiet y hy, h.right.quiet y hy]; exact Fine.zero
    rw [show time i = false by simpa [time], Bool.false_xor]
    refine ⟨cost_D h.right.hol (fun _ hz => (h.fine _ hz).reference) hy i,
      fun b => ?_, ?_, fun b => ?_⟩
    · refine (D_congr (h.right.smooth hy) ?_ i).trans (D_const _ 0)
      exact Filter.mem_of_superset (thick hy) fun z hz => (h.fine _ hz).odd b
    · rw [← D_sub (h.left.smooth hy) (h.right.smooth hy)]
      exact (cost_D (h.left.hol.sub h.right.hol) (fun _ hz => (h.fine _ hz).gain) hy i).mono
        (by linarith)
    · rw [← D_sub (h.left.smooth hy) (h.right.smooth hy)]
      exact (cost_D (h.left.hol.sub h.right.hol) (fun _ hz => (h.fine _ hz).even b) hy i).mono
        (by linarith)

end

structure Mirror (s : ℝ) (x : X4) (g : Gap) (p : ℝ) (a b : Ten) : Prop where
  hol : Hol a (disc (-s) x)
  hol' : Hol b (disc (-s) x)
  sta : ∀ y ∈ disc (-s) x, StationaryAt a y
  sta' : ∀ y ∈ disc (-s) x, StationaryAt b y
  accord : ∀ y ∈ disc (-s) x, Table g p false (a y) (b y)

namespace Mirror
variable {a b : Ten}

lemma val (h : Mirror s x g p a b) : Table g p false (a x) (b x) :=
  h.accord _ mem_disc_self

lemma level (ha : Hol a (disc (-s) x)) (hs : ∀ y ∈ disc (-s) x, StationaryAt a y)
    (i j : I4) : Level s x (fun y => a y i j) :=
  ⟨fun _ h₁ h₂ => ha h₁ h₂ i j, fun y hy => D_zero fun t =>
    congrArg (fun u => u i j) (hs y hy t)⟩

lemma entry (h : Mirror s x g p a b) (i j : I4) :
    Dew s x g p (time i ^^ time j) (fun y => a y i j) (fun y => b y i j) :=
  ⟨level h.hol h.sta i j, level h.hol' h.sta' i j,
    fun _ hy => (h.accord _ hy i j).switch (by rw [Bool.false_xor])⟩

variable [ArcTheory] [Cal.ZoomTheory]

lemma rows (h : Mirror s x g p a b) : Rows g (p+s) false (Spot.dm a x) (Spot.dm b x) :=
  fun k i j => (((h.entry i j).dif k).fine _ mem_disc_self).switch (by rw [Bool.false_xor]; ac_rfl)

lemma data (h : Mirror 0 x g p a b) : Data g p x a b where
  val := h.val
  one := by simpa using h.rows
  two i j k l := by
    have t := (((h.entry k l).dif j).dif i).fine _ mem_disc_self
    rw [add_zero, add_zero] at t; exact t.switch (by ac_rfl)

end Mirror

/-! ### The relative motion -/

def skew (v : X4) : T4 :=
  !![0, 0,    0,   0;
     0, 0, -v 3, v 2;
     0, v 3, 0, -v 1;
     0, -v 2, v 1, 0]

lemma skew_neg (v) : (skew v)ᵀ = -skew v := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [skew]

lemma skew_dt (v) : skew v *ᵥ dt = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct_comm, Equation.dt_dot]; fin_cases i <;> rfl

variable {v : X4}

lemma kill_eq (hv : v 0 = 0) (x : X4) : kill v x = skew v *ᵥ x := by
  ext i
  rw [kill, hv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, skew]
  cases i using Fin.cases
  · simp
  rename_i i
  rw [ktx_succ]
  fin_cases i <;> simp [cross3, arr3, ksp] <;> ring

lemma kill_price (hv : v 0 = 0) (hp : Price 0 v) (hx : Price p (ksp x)) :
    Price p (kill v x) := by
  have m (i j) : Price p (ksp v i * ksp x j) :=
    ((hp i.succ).mul (hx j)).mono (zero_add _).ge
  intro i; cases i using Fin.cases
  · rw [kill, hv, ktx_zero]; exact .zero
  rename_i i
  rw [kill, ktx_succ, cross3]
  fin_cases i
  · exact (m 1 2).sub (m 2 1)
  · exact (m 2 0).sub (m 0 2)
  · exact (m 0 1).sub (m 1 0)

lemma hol_kill (hv : v 0 = 0) (d) : Hol (kill v) d := by
  rw [funext (kill_eq hv)]; exact Hol.id.linear (skew v).mulVecLin

lemma D_kill [Cal.ZoomTheory] (hv : v 0 = 0) (x) (i j : I4) :
    D i (fun y => kill v y j) x = skew v j i := by
  simp only [kill_eq hv, Matrix.mulVec, dotProduct]
  let a (y : X4) k := skew v j k * y k
  refine (D_sum (f := a) (fun k => (nice_const _).mul (nice_proj k)) i).trans ?_
  simp [a, D_const_mul _ (nice_proj _), D_proj]

open Equation Model
open KerrK (square)

lemma dr_eq (x : X4) : dr x = z x • (x - x 0 • dt) := by
  ext i; cases i using Fin.cases <;> simp [dr_zero, dt_zero, dr_succ, dt_succ]

lemma skew_dr (v : X4) (x : X4) :
    skew v *ᵥ dr x = z x • (skew v *ᵥ x) := by
  rw [dr_eq, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, skew_dt,
    smul_zero, sub_zero]

lemma skew_dot (v : X4) (x : X4) :
    dr x ⬝ᵥ (skew v *ᵥ x) = 0 := by
  rw [dr_eq]
  tensor_linear [skew_neg v, skew_dt v]

def short (x : X4) : T4 :=
  1 + (-lapse x - 1) • square dt + (linv x - 1) • square (dr x)

lemma shorter (hx : 2 < srad x) : schwarzPilot.g x = short x := by
  change schwarz 1 x = _
  rw [schwarz_eq hx, radial, tan, short]
  module

lemma block_schwarz (hx : 2 < srad x) : Block (schwarzPilot.g x) := by
  rw [shorter hx, Block, keta_dt]
  have m : dt ⬝ᵥ dr x = 0 := dt_dot _
  tensor_linear unfolding [short, square] [ScreenData.tt, m]

section
variable [Cal.ZoomTheory] [AxK.Theory]

lemma dm_schwarz (hx : 2 < srad x) (i j k : I4) :
    Spot.dm schwarzPilot.g x i j k =
      -(2 * z x ^ 2 * dr x i) * (dt j * dt k) +
      (-(linv x ^ 2) * (2*z x ^ 2 * dr x i) * (dr x j * dr x k) +
      (linv x - 1) * z x * (tan (dr x) i j * dr x k + dr x j * tan (dr x) i k)) := by
  have a := ((nice_lapse hx).neg.sub (nice_const 1))
  have b := (nice_linv hx).sub (nice_const 1)
  have n := (nice_dr hx j).mul (nice_dr hx k)
  have t := (nice_const (x := x) ((1 : T4) j k)).add (a.mul (nice_const (dt j * dt k)))
  refine (D_congr (t.add (b.mul n)) (g := fun y => schwarzPilot.g y j k)
    ((collar hx).mono (fun _ hy => by beta_reduce; rw [shorter hy]; rfl)) i).symm.trans ?_
  rw [D_add t (b.mul n), D_add (nice_const _) (a.mul (nice_const _)), D_const, zero_add,
    D_mul a (nice_const _), D_sub (nice_lapse hx).neg (nice_const _), D_neg (nice_lapse hx),
    D_mul b n, D_sub (nice_linv hx) (nice_const _), D_mul (nice_dr hx j) (nice_dr hx k)]
  unfold linv
  simp only [D_const, D_inv (nice_lapse hx) (lapse_pos hx).ne', D_lapse hx, D_dr hx]
  ring

lemma schwarz_kill (hv : v 0 = 0) (hx : 2 < srad x) :
    L schwarzPilot (kill v) x = 0 := by
  have d : Spot.dv (kill v) x = fun i j => skew v j i :=
    funext fun _ => funext fun _ => D_kill hv ..
  rw [L, Spot.lieCov, d, kill_eq hv, shorter hx]
  ext i j; rw [EE.lieCov, Matrix.of_apply, Matrix.zero_apply]
  simp only [dm_schwarz hx]
  tensor_linear unfolding [short, tan, square]
    [skew_dt v, skew_neg v, skew_dr v x, skew_dot v x]

end

structure Band (s : ℝ) (x : X4) : Prop where
  nn : 0 ≤ s
  rad : 7 ≤ srad x
  cost : ExactPrice (-s) (srad x)

lemma cut_one (h : 8 ≤ srad x) : yCut x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

namespace Band

lemma ext (h : Band s x) (w) : x ∈ extAF w := Or.inl (by linarith [h.rad])

variable [AxK.Theory]

lemma zero_cost {t : ℝ} (hy : ExactPrice (-t) (srad y)) (ht : 0 ≤ t)
    (hl : srad y ≤ 8) : t = 0 := by
  have h := ((exact_num 8).price.of_le (srad_nonneg _) hl).le hy.low
  linarith

lemma high (hy : y ∈ disc (-s) x) : High (-s) (srad y - srad x) := by
  obtain ⟨q, hq, h⟩ := mem_disc.mp hy
  exact (price_srad_sub h).high hq

variable [AFTheory]

omit [AxK.Theory] in
lemma ball (h : Band s x) : disc (-s) x = discAF 0 x := by
  rw [discAF_eq h.cost, zero_sub]

omit [AxK.Theory] in
lemma near_cost (h : Band s x) (hy : y ∈ disc (-s) x) :
    ExactPrice (-s) (srad y) :=
  cost_discAF h.cost le_rfl (h.ball ▸ hy)

lemma six (h : Band s x) (hy : y ∈ disc (-s) x) : 6 ≤ srad y := by
  by_contra! l
  obtain rfl := zero_cost (h.near_cost hy) h.nn (by linarith)
  have e := (high hy).abs_lt (show Low (-0) (1:K) by rw [neg_zero]; exact ExactPrice.one.low)
  rw [abs_one, abs_lt] at e
  linarith [h.rad]

lemma ext' (h : Band s x) (hy : y ∈ disc (-s) x) (w) : y ∈ extAF w :=
  Or.inl (by linarith [h.six hy])

variable [ElemTheory]

lemma hol_cut (h : Band s x) : Hol yCut (disc (-s) x) := by
  by_cases e : s = 0
  · subst s
    refine (hol_smoothTransition (srad x - 7)).comp
      ((hol_srad h.cost.low).sub (.const 7)) ?_
    intro y hy
    simp only [mem_disc, sub_sub_sub_cancel_right]
    simpa only [neg_zero] using high hy
  · refine (Hol.const (1:K)).congr fun y hy => (cut_one ?_).symm
    by_contra! l
    exact e (zero_cost (h.near_cost hy) h.nn l.le)

lemma dew_Y (h : Band s x) (hv : v 0 = 0) (hp : Price 0 v) (i : I4) :
    Dew s x g (-s) (time i) (fun y => SS.Y v y i) (fun y => SS.Y v y i) := by
  have l : Level s x (fun y => SS.Y v y i) :=
    ⟨(h.hol_cut.smul (hol_kill hv _)).apply i, fun y _ => D_zero (fun a => by
      rw [SS.Y, yCut, srad_shiftT, kill, ksp_shiftT]
      rfl)⟩
  refine ⟨l, l, fun y hy => .self ?_ ?_⟩
  · exact (((Price.smoothTransition _).smul (kill_price hv hp
      (price_srad_iff.mp (h.near_cost hy).price))).mono (zero_add _).ge) i
  · simp only [time, beq_iff_eq]; rintro rfl; simp [SS.Y, kill, hv]

lemma table_L [ArcTheory] [Cal.ZoomTheory] (h : Band s x) (hv : v 0 = 0) (hp : Price 0 v)
    {P R : Pilot} (m : Mirror s x g 0 P.g R.g) :
    Table g 0 false (L P (SS.Y v) x) (L R (SS.Y v) x) := by
  have r := m.rows; rw [zero_add] at r
  exact Chime.lieCov
    (fun i => (h.dew_Y hv hp i).fine x mem_disc_self)
    (fun i j => (((h.dew_Y hv hp j).dif i).fine x mem_disc_self).at_price (neg_add_cancel _))
    m.val r

end Band

lemma schwarz_Y [AxK.Theory] [Cal.ZoomTheory] (hv : v 0 = 0) (hx : 8 < srad x) :
    L schwarzPilot (SS.Y v) x = 0 := by
  have h : 2 < srad x := by linarith
  have m : Filter.EventuallyEq (hood x) (kill v) (SS.Y v) :=
    (((nice_r h).sub (nice_const 8)).eventually_pos (sub_pos.mpr hx)).mono
      (fun y hy => by rw [SS.Y, cut_one (sub_pos.mp hy).le, one_smul])
  have n : niceV (kill v) x := niceV_zoom.mpr ⟨0, hol_kill hv _⟩
  rw [← schwarz_kill hv h, L, L, Spot.lieCov, Spot.lieCov,
    ← Spot.dv_congr n m, SS.Y, cut_one hx.le, one_smul]

/-! ### Application -/

structure Season (P : Pilot) (g : Gap) : Prop where
  good : P.Good
  weather : Weather P g.d g.s

variable {P : Pilot}

lemma bound_price [AFTheory] {E R : Type} [AddCommGroup E] [Module K E] [Prices E]
    [Arcs E] [Cart E] [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
    {f : X4 → E} {w k} (h : BoundAF w k 0 p f) (hw : 0 ≤ w) (hx : x ∈ extAF w) :
    Price p (f x) := by
  obtain ⟨t, _, e⟩ := exists_cost hw hx
  simpa using h.val hx e

namespace Season

lemma nn (h : Season P g) : 0 ≤ P.width := h.good.width

lemma ok (h : Season P g) : Okay P P.width := ⟨h.good, le_rfl⟩

lemma ref [ToolsTheory] (h : Season P g) : Okay schwarzPilot P.width := schwarz_okay h.nn

variable [AxK.Theory] [AFTheory] [ToolsTheory]

lemma mirror (h : Season P g) (b : Band s x) :
    Mirror s x g 0 P.g schwarzPilot.g := by
  have r := schwarz_okay le_rfl
  refine ⟨?_, ?_, fun y hy => (h.good.toric y (b.ext' hy _)).time,
    fun y hy => (r.good.toric y (b.ext' hy _)).time, fun y hy => ?_⟩
  · rw [b.ball]; exact h.good.far x (b.six mem_disc_self)
  · rw [b.ball]; exact r.good.far x (b.six mem_disc_self)
  · exact table_compare (block_schwarz (outside le_rfl (b.ext' hy _)))
      (bound_price r.facts.g le_rfl (b.ext' hy _))
      (h.weather.far y (b.six hy)) (h.weather.far_even y (b.six hy))

lemma inverse (h : Season P g) (b : Band s x) :
    Table g 0 false (P.g x)⁻¹ (schwarzPilot.g x)⁻¹ :=
  table_inv (h.mirror b).val
    (block_schwarz (outside h.nn (b.ext _)))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.ok.facts.det (b.ext _)).1.ne))
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.ref.facts.det (b.ext _)).1.ne))
    (bound_price h.ok.facts.inv h.nn (b.ext _))
    (bound_price h.ref.facts.inv h.nn (b.ext _))

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

omit [ToolsTheory] [Cal.ZoomTheory] in
lemma model (b : Band 0 x) {a : K} {S : T4} (ha : Price p a) (hp : Price p S)
    (hs : STF S) : Mirror 0 x g p (response a S) (response a S) := by
  have m : Hol (response a S) (disc (-0) x) := by
    rw [b.ball]; exact (response_reg ..).hol x (b.ext _)
  have t y : StationaryAt (response a S) y := by
    intro i; simp only [response, Pi.add_apply, Pi.smul_apply, static_sta y i, storm_sta S y i]
  exact ⟨m, m, fun _ _ => t _, fun _ _ => t _, fun y hy =>
    Block.table (response_time a hs y) (by
      simpa using (response_bound ha hp).val (b.ext' hy _) (b.near_cost hy))⟩

lemma near (h : Season P g) (b : Band 0 x) {F : Ten}
    (hf : Table g p false (F x) 0)
    (hv : v 0 = 0) (hp : Price 0 v) :
    Price (p + g.d + g.s) (srad x ^ 3 * charge P F (L P (SS.Y v)) x) := by
  have l := b.table_L hv hp (h.mirror b)
  have m := (((h.inverse b).raise hf).pair l).even rfl
  simp only [EE.raise, mul_zero, zero_mul, zero_pair, sub_zero] at m
  have n := bound_price h.ok.facts.vol h.nn (b.ext _)
  exact ((b.cost.price.pow 3).mul (n.mul m)).mono (by push_cast; linarith)

lemma far (h : Season P g) (b : Band s x) (hr : 8 < srad x) {F : Ten}
    (hf : Price q (srad x ^ 3 • F x))
    (hv : v 0 = 0) (hp : Price 0 v) :
    Price (q + g.s) (srad x ^ 3 * charge P F (L P (SS.Y v)) x) := by
  have l := (b.table_L hv hp (h.mirror b)).diff_price
  rw [schwarz_Y hv hr, sub_zero, zero_add] at l
  have u : Price 0 (P.g x)⁻¹ := bound_price h.ok.facts.inv h.nn (b.ext _)
  have n := bound_price h.ok.facts.vol h.nn (b.ext _)
  rw [charge, mul_left_comm, EE.raise]
  refine (n.mul ?_).mono (zero_add _).ge
  have m := ((u.mul hf).mul u).mono (show q ≤ 0+q+0 by linarith)
  rw [Matrix.mul_smul, Matrix.smul_mul] at m
  simp only [pair, Finset.mul_sum, ← mul_assoc]
  exact Price.sum fun i _ => Price.sum fun j _ => (m.entry i j).mul (l.entry i j)

lemma torque (h : Season P g) {f : Ten}
    (hf : ∀ x, Band 0 x → Table g p false (f x) 0) :
    TorqueGain P (p+g.d) g.s f := by
  intro x hx F e hb y hy hp
  obtain ⟨s, hn, hc⟩ := exists_cost h.nn (x := x) (.inl (by linarith))
  rcases le_or_gt (srad x) 8 with l|l
  · obtain rfl := Band.zero_cost hc hn l
    have b : Band 0 x := ⟨hn, hx, hc⟩
    exact h.near b (by rw [e l]; exact hf x b) hy hp
  · exact h.far ⟨hn, hx, hc⟩ l hb hy hp

omit [AxK.Theory] [AFTheory] [ToolsTheory] [ArcTheory] [ElemTheory] [Cal.ZoomTheory] in
lemma triple {a : K} (ha : Price p a) : Price p (3*a) :=
  ((Price.ofNat 3).mul ha).mono (zero_add p).ge

lemma residual (h : Season P g)
    {a : K} {S : T4} (ha : Price p a) (hp : Price p S) (hs : STF S)
    {u : Ten} (hu : RegAF P.width u)
    (he : ∀ x ∈ extAF P.width, Price (p + g.s + g.d) (A P u x - (3*a) • P.g x)) :
    (∀ x ∈ extAF P.width, Price (p + g.d) (A P (u - response a S) x)) ∧
    TorqueGain P (p + g.d) g.s (A P (u - response a S)) := by
  have r := (response_reg a S).mono h.nn
  have lin : Spot.LocalLinear (A P) := Spot.linEinstein_linear _ _
  have eq x (hx : x ∈ extAF P.width) :
      A P (u - response a S) x = A P u x - A P (response a S) x :=
    lin.sub (niceM_zoom.mpr (hu.holAt hx)) (niceM_zoom.mpr (r.holAt hx))
  constructor
  · intro x hx
    obtain ⟨s, hn, hc⟩ := exists_cost h.nn hx
    have c : Compare P schwarzPilot P.width 1 g.d := h.ok.compare h.ref h.weather.close
    have m := (c.A_diff r ((response_bound ha hp).width h.nn)).val hx hc
    rw [Pi.sub_apply, response_eqn a hs (extAF_mono h.nn hx)] at m
    have n := (triple ha).smul (h.weather.close.val hx hc)
    change Price _ ((3*a) • (P.g x - schwarzPilot.g x)) at n
    rw [smul_sub] at n
    rw [eq x hx, ← sub_add_sub_cancel (A P u x) ((3*a) • P.g x)]
    refine ((he x hx).mono (by linarith [g.pos])).add ?_
    have l := n.mono (show p+g.d ≤ _ by linarith)
    simpa using l.sub (m.mono (by linarith))
  · apply h.torque
    intro x b
    have hx := b.ext P.width
    have d := (h.mirror b).data
    have k := table_A d (h.inverse b) (h.good.ricci x hx) (h.ref.good.ricci x (b.ext _))
      (model b ha hp hs).data
    rw [response_eqn a hs (b.ext _)] at k
    have m := ((d.val.scale (.const (triple ha))).at_price (add_zero _)).sub k
    rw [sub_self] at m
    rw [eq x hx, ← sub_add_sub_cancel (A P u x) ((3*a) • P.g x)]
    simpa only [zero_add] using (Table.tiny (he x hx)).add m

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Chime
