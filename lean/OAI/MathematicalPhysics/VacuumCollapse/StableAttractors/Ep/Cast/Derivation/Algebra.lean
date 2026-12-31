module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Nil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Polynomial residual and its linear face

Pointwise calculation for
the proof (Beam.6–7). Work with one cleared
polynomial on squarefree inputs at scale K. Exact triangular
variation law; price rules for this polynomial and its linear
part; plane comparison. The rectangle estimate (mixed difference
exploiting two small parameters) will help identify the LF phase.

Throughout, `ER.PolyRel` packages hypotheses (bounds, approximations,
etc.) stable under polynomial operations, to exploit the polynomial
expressions once and for all.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Dominance Price
open ER

/-- A scaled zero-mode background at a point, with inverse metric `u`
and normalizer data (`τ * r = 1`), if good. -/
structure Ground where
  j : Inp ℂ
  u : Ten ℂ
  r : ℂ

namespace Ground

variable (b : Ground)

def det : ℂ := Raw.det b.j.g
def τ : ℂ := unpack b.u 0 0
def f : Ten ℂ := b.j.F b.u b.r

structure Good : Prop where
  inv : Raw.IsInv b.j.g b.u
  mul : b.τ * b.r = 1
  nz : b.det ≠ 0

def flat : Ground := { b with j := .mk b.j.g 0 0 0 }

/-- Wave-normalized derivative, at the given scale. -/
def lin : Inp ℂ → Ten ℂ :=
  fun d => b.τ • b.j.linF b.u b.r d

theorem linear : IsLinearMap ℂ b.lin := by
  have t := b.j.linF_linear b.u b.r
  constructor
  · intro x y; rw [lin, lin, lin, t.map_add, smul_add]
  · intro s x; rw [lin, lin, t.map_smul, smul_comm]

theorem flat_f : b.flat.f = 0 := Inp.F_flat ..

theorem flat_lin (hb : Good b) {d : Inp ℂ} (h : d.data = 0) :
    b.flat.lin d = Raw.wave b.u d.q := by
  have e : b.flat.j.linF b.u b.r d = b.r • Raw.wave b.u d.q := by
    have ee := Inp.linF_flat b.j.g b.u b.r d.g d.p d.q
    have eq : Inp.mk d.g d.p d.q 0 = d := by
      rw [← h]; funext i; cases i <;> rfl
    rw [eq] at ee
    exact ee
  change b.τ • b.flat.j.linF b.u b.r d = _
  rw [e, smul_smul, hb.mul, one_smul]

end Ground

variable {ι : Type}

/-- Squarefree list of input coefficients. `lists` packs them into
input over the squarefree algebra. -/
abbrev Stack (ι : Type) := Finset ι → Inp ℂ

def lists (j : Stack ι) : Inp (Nil ι ℂ) :=
  fun k => ⟨fun s => j s k⟩

open Classical in
def replace (j : Stack ι) (s : Finset ι) (d : Inp ℂ) : Stack ι :=
  fun t => if t = s then d else j t

theorem replace_self (j : Stack ι) (s : Finset ι) (d) : replace j s d s = d := by
  simp [replace]

theorem replace_other (j : Stack ι) {s t : Finset ι} (h : t ≠ s) (d) :
    replace j s d t = j t := ite_eq_right h

/-- Polynomial equation `resid v f = 0`: cleared form of “PDE output equal to `f`”. -/
def resid {R : Type} [CommRing R] [Algebra ℚ R] (v : Inp R) (f : Ten R) : Ten R :=
  v.num - v.den • f

/-- Named access to help avoid unfolding coefficient projection on large expressions. -/
def term (s : Finset ι) (x : Nil ι ℂ) : ℂ := x.coeff s

/-- Residual coefficient (use with RHS concentrated on the empty face). -/
def residual (j : Stack ι) (f : Ten ℂ) (s : Finset ι) : Ten ℂ :=
  fun i => term s (resid (lists j) (fun a => Nil.C (f a)) i)

/-- Lower-face contribution, after dividing by determinant squared. -/
def forcing (b : Ground) (j : Stack ι) (s : Finset ι) : Ten ℂ :=
  (b.det ^ 2)⁻¹ • residual (replace j s 0) b.f s

theorem resid_poly {X R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (P : PolyRel X R S) (j : X → Inp R) (k : Inp S)
    (h : ∀ i, P.rel 0 (fun x => j x i) (k i))
    (f : X → Ten R) (g : Ten S)
    (p : ∀ i, P.rel 0 (fun x => f x i) (g i)) (a : IdS) :
    P.rel 0 (fun x => resid (j x) (f x) a) (resid k g a) := by
  exact P.sub (Inp.num.polyrel P 0 j k (by simpa) a)
    (P.mul (Inp.den.polyrel P 0 j k (by simpa)) (p a))

/-! ## Triangular law

For nonempty face s, fix data strictly below s and vary data on s.
Then the change of residual on s is linear in the change on s,
regardless of data on incomparable or higher faces.
We use dual numbers to calculate this exactly via `Ground.lin`. -/

section Face
open DualNumber TrivSqZeroExt Finset

/-- Face of y−x read on a dual value. -/
private structure Edge (s : Finset ι) (x y : Nil ι ℂ) (z : ℂ[ε]) : Prop where
  lower (t : Finset ι) (_ : t ⊂ s) : x.coeff t = y.coeff t
  val : z.fst = Nil.base x
  tangent : z.snd = (y - x).coeff s

variable {s : Finset ι}

private theorem Edge.const (s : Finset ι) (x : Nil ι ℂ) :
    Edge s x x (inl (Nil.base x)) := ⟨fun _ _ => rfl, rfl, by simp⟩

private theorem Edge.add {x y x' y' : Nil ι ℂ} {z z' : ℂ[ε]}
    (h : Edge s x y z) (k : Edge s x' y' z') :
    Edge s (x+x') (y+y') (z+z') where
  lower t ht := by simp [h.lower t ht, k.lower t ht]
  val := by simp [h.val, k.val]
  tangent := by simp [h.tangent, k.tangent]; ring

private theorem Edge.mul_right {x y : Nil ι ℂ} {z : ℂ[ε]}
    (h : Edge s x y z) (c : Nil ι ℂ) :
    ((y-x)*c).coeff s = z.snd * Nil.base c := by
  classical
  rw [Nil.coeff_mul, sum_eq_single_of_mem s (by simp)]
  · rw [h.tangent, Finset.sdiff_self]; rfl
  intro t ht ne
  rw [Nil.coeff_sub, h.lower t
    (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, ne⟩), sub_self, zero_mul]

private theorem Edge.mul (hs : s.Nonempty) {x y x' y' : Nil ι ℂ} {z z' : ℂ[ε]}
    (h : Edge s x y z) (k : Edge s x' y' z') :
    Edge s (x*x') (y*y') (z*z') where
  lower t ht := by
    classical
    simp only [Nil.coeff_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [h.lower _ (lt_of_le_of_lt (mem_powerset.mp hu) ht),
      k.lower _ (lt_of_le_of_lt sdiff_subset ht)]
  val := by simp [h.val, k.val]
  tangent := by
    have hb : Nil.base x = Nil.base y :=
      h.lower _ (empty_ssubset.mpr hs)
    rw [DualNumber.snd_mul, h.val, k.val,
      show y*y'-x*x' = (y'-x')*y + (y-x)*x' by ring, Nil.coeff_add,
      k.mul_right, h.mul_right, hb, mul_comm _ (Nil.base y)]

private def tangent (s : Finset ι) (hs : s.Nonempty) :
    PolyRel Bool (Nil ι ℂ) ℂ[ε] where
  rel _ a z := Edge s (a false) (a true) z
  zero _ := by simpa using Edge.const s 0
  add := Edge.add
  mul := Edge.mul hs
  rat q := by
    change Edge s _ _ (inl (algebraMap ℚ ℂ q))
    simpa using Edge.const s (algebraMap ℚ _ q)

private def first : PolyRel Unit ℂ[ε] ℂ where
  rel _ x c := (x ()).fst = c
  zero _ := rfl
  rat _ := rfl
  add h k := congrArg₂ (· + ·) h k
  mul h k := congrArg₂ (· * ·) h k

private theorem dual {b : Ground} (hb : b.Good) (d : Inp ℂ) (a : IdS) :
    (resid (withVar b.j d) (fun i => inl (b.f i)) a).snd =
      b.det ^ 2 * b.lin d a := by
  let j : Inp ℂ[ε] := withVar b.j d
  let u := withU b.u d.g
  let r := withR b.u b.r d.g
  have fd : j.den.fst = b.j.den :=
    Inp.den.polyrel first 0 (fun _ => j) b.j (fun _ => rfl)
  have ff : (j.F u r a).fst = b.f a :=
    Inp.F.polyrel first 0 0 (fun _ => j) b.j (fun _ => rfl)
      (fun _ => u) b.u (fun _ => rfl) (fun _ => r) b.r rfl a
  have hu : Raw.IsInv j.g u := hb.inv.withVar d.g
  have hr : unpack u 0 0 * r = 1 := Raw.mul_withR b.u hb.mul d.g
  rw [resid, Inp.num_eq_F hu hr, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_sub,
    DualNumber.snd_mul, fst_sub, ff, fst_inl, sub_self, mul_zero, add_zero,
    snd_sub, snd_inl, sub_zero, fd]
  rw [Inp.den, Raw.adj_eq hb.inv]
  change b.det * (b.det * b.τ) * (j.F u r a).snd = b.det ^ 2 * (b.τ * (j.F u r a).snd)
  ring

theorem triangular {b : Ground} (hb : b.Good) {j k : Stack ι}
    (hs : s.Nonempty) (he : j ∅ = b.j) (hl : ∀ t, t ⊂ s → j t = k t) :
    residual k b.f s - residual j b.f s =
      (b.det ^ 2) • b.lin (k s - j s) := by
  let x : Bool → Inp (Nil ι ℂ) := fun
    | false => lists j
    | true => lists k
  let y : Inp ℂ[ε] := withVar b.j (k s - j s)
  have hx (i) : Edge s (lists j i) (lists k i) (y i) :=
    ⟨fun t ht => congrFun (hl t ht) i, congrFun he.symm i, rfl⟩
  let f : Ten (Nil ι ℂ) := fun a => Nil.C (b.f a)
  have hf (a) : Edge s (f a) (f a) (inl (b.f a)) := by
    simpa [f] using Edge.const s (f a)
  funext a
  have h : Edge s (resid (lists j) f a) (resid (lists k) f a)
      (resid y (fun i => inl (b.f i)) a) :=
    resid_poly (tangent s hs) x y hx (fun _ => f) (fun i => inl (b.f i)) hf a
  exact h.tangent.symm.trans (dual hb _ a)

end Face

theorem triangular_replace {b : Ground} (hb : b.Good) {j : Stack ι}
    (he : j ∅ = b.j) {s} (hs : s.Nonempty) (d : Inp ℂ) :
    residual j b.f s - residual (replace j s d) b.f s =
      (b.det ^ 2) • b.lin (j s - d) := by
  have hem : replace j s d ∅ = b.j := (replace_other j hs.ne_empty.symm _).trans he
  simpa only [replace_self] using triangular hb hs hem (k := j) fun _ ht =>
    replace_other j (ne_of_lt ht) _

open Scale

/-! ## Prices and comparisons

Throughout: upper bound exponents; negative means small. -/

section Pair
open scoped BdRewrite

variable {E : Type} [NormedAddCommGroup E]

/-- Prices relative to a common bound b. -/
structure Close (p b : ℝ) (x y : ℋ E) : Prop where
  left : K.Bd b x
  right : K.Bd b y
  error : K.Bd (b+p) (x-y)

variable {b p q : ℝ} {x y u v : ℋ E}

namespace Close

theorem refl (p : ℝ) (hx : K.Bd b x) : Close p b x x :=
  ⟨hx, hx, by simp only [sub_self]; exact .zero⟩

theorem zero : Close p b (0 : ℋ E) 0 := .refl _ .zero

theorem add (h : Close p b x y) (k : Close p b u v) : Close p b (x+u) (y+v) :=
  ⟨h.left.add k.left, h.right.add k.right,
    by simpa only [sub_add_sub_comm] using h.error.add k.error⟩

theorem congr (h : Close p b x y) (hx : Ev (x = u)) (hy : Ev (y = v)) :
    Close p b u v :=
  ⟨h.left.congr hx, h.right.congr hy, h.error.congr (by evt [hx, hy]; rw [hx, hy])⟩

theorem symm (h : Close p b x y) : Close p b y x :=
  ⟨h.right, h.left, by simpa only [neg_sub] using h.error.neg⟩

theorem trans (h : Close p b x y) (k : Close p b y u) : Close p b x u :=
  ⟨h.left, k.right, by simpa only [sub_add_sub_cancel] using h.error.add k.error⟩

theorem bd {x y : ℋ E} (h : Close p 0 x y) : K.Bd p (x-y) := by
  simpa only [zero_add] using h.error

theorem of_right (hy : K.Bd b y) (hp : p ≤ 0) (he : K.Bd (b+p) (x-y)) : Close p b x y :=
  ⟨by simpa only [sub_add_cancel] using (he.mono (add_le_of_nonpos_right hp)).add hy, hy, he⟩

theorem of_bd (hy : K.Bd 0 y) (hp : p ≤ 0) (he : K.Bd p (x-y)) : Close p 0 x y :=
  of_right hy hp (by simpa only [zero_add])

theorem weaken (h : Close p b x y) (le : p ≤ q) : Close q b x y :=
  ⟨h.left, h.right, h.error.mono (by gcongr)⟩

theorem mono (h : Close p b x y) (le : b ≤ q) : Close p q x y :=
  ⟨h.left.mono le, h.right.mono le, h.error.mono (by gcongr)⟩

theorem sum (s : Finset ι) {f g : ℋ (ι → E)}
    (h : ∀ i ∈ s, Close p b (f i) (g i)) :
    Close p b (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨.sum _ fun i hi => (h i hi).left, .sum _ fun i hi => (h i hi).right, ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact .sum _ fun i hi => (h i hi).error

theorem smul [NormedSpace ℂ E] {s t : ℋ ℂ} {d} (h : Close p d s t)
    (k : Close p b x y) : Close p (d+b) (s • x) (t • y) := by
  refine ⟨h.left.smul k.left, h.right.smul k.right, ?_⟩
  simpa only [sub_smul, smul_sub, sub_add_sub_cancel] using
    ((h.error.smul k.left).mono (show _ ≤ d+b+p by price)).add
      ((h.right.smul k.error).mono (by price))

theorem mul {s t x y : ℋ ℂ} {d} (h : Close p d s t)
    (k : Close p b x y) : Close p (d+b) (s*x) (t*y) := h.smul k

theorem mul₀ {s t x y : ℋ ℂ} (h : Close p 0 s t)
    (k : Close p b x y) : Close p b (s*x) (t*y) := by simpa using h.mul k

variable [Fintype ι] {f g : ℋ (ι → E)}

theorem pi (h : ∀ i, Close p b (f i) (g i)) : Close p b f g :=
  ⟨.pi fun i => (h i).left, .pi fun i => (h i).right, .pi fun i => (h i).error⟩

theorem coord (h : Close p b f g) (i : ι) : Close p b (f i) (g i) :=
  ⟨h.left.coord i, h.right.coord i, h.error.coord i⟩

end Close

-- Computational specialization at 0 and 1.

def priceOf (δ : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else if n = 1 then δ else n * δ

theorem price_eq (δ : ℝ) (n : ℤ) : priceOf δ n = n * δ := by
  unfold priceOf
  split
  · subst n; simp
  · split
    · subst n; simp
    · rfl

/-- Polynomial operations preserve `Close`, adding bound exponents when
multiplying. Use weights 0 and 1 (bound exponents 0 and δ) to track
linearity when needed. The two sequences come from the Bool argument;
the extra ℂ input to this relation is a dummy (typically set to 0). -/
def pairRel (δ p : ℝ) : PolyRel (Cur × Bool) ℂ ℂ where
  rel n x _ := Close p (priceOf δ n)
    (fun [i : Cur] => x (i, false))
    (fun [i : Cur] => x (i, true))
  zero _ := .zero
  rat q := Close.refl _ (K.const_bd _)
  add := Close.add
  mul {d e} _ _ _ _ h k := by
    simpa only [price_eq, Int.cast_add, add_mul] using h.mul k

def pair {F : Type} (x y : ℋ F) : Cur × Bool → F
  | (i, false) => @x i
  | (i, true) => @y i

structure Compare (p : ℝ) (l r : ℋ Ground) : Prop where
  j : Close p 0 l.j r.j
  u : Close p 0 l.u r.u
  r_ : Close p 0 l.r r.r

theorem Compare.f {l r : ℋ Ground} (h : Compare p l r) : Close p 0 l.f r.f := by
  refine .pi fun i => Inp.F.polyrel (pairRel 0 p) 0 0
    (pair l.j r.j) 0 (fun j => ?_)
    (pair l.u r.u) 0 h.u.coord
    (pair l.r r.r) 0 h.r_ i
  rw [zero_mul]
  exact h.j.coord j

theorem Close.det {x y : ℋ (Ten ℂ)} (h : Close p 0 x y) :
    Close p 0 (Raw.det x) (Raw.det y) :=
  Raw.det.polyrel (pairRel 0 p) (pair x y) 0 h.coord

theorem Close.adj {x y : ℋ (Ten ℂ)} (h : Close p 0 x y) :
    Close p 0 (Raw.adj x) (Raw.adj y) :=
  .pi (Raw.adj.polyrel (pairRel 0 p) (pair x y) 0 h.coord)

theorem Compare.lin {l r : ℋ Ground} (h : Compare p l r)
    {x y : ℋ (Inp ℂ)} (hd : Close p b x y) : Close p b (l.lin x) (r.lin y) := by
  have hτ : Close p 0 l.τ r.τ := h.u.coord _
  refine .pi fun i => hτ.mul₀ (Inp.linF.polyrel (pairRel b p) 0 1
    (pair l.j r.j) 0 (fun j => ?_)
    (pair l.u r.u) 0 h.u.coord
    (pair l.r r.r) 0 h.r_
    (pair x y) 0 (fun j => ?_) i)
  · rw [zero_mul]; exact h.j.coord j
  · rw [zero_mul, zero_add]; exact hd.coord j

theorem Close.inv {x y : ℋ ℂ} (h : Close p 0 x y)
    (hx : K.Mag 0 x) (hy : K.Mag 0 y) :
    Close p 0 x⁻¹ y⁻¹ := by
  exact ⟨by dominance only [hx], by dominance only [hy],
    by bdrew [h.error] only [hx, hy]; simp only [sub_self]; exact .zero⟩

/-! ### Rectangle for the LF phase

If LF changes inputs by p and flattening changes them by q (both negative),
and the mixed difference pays both costs, this carries over to the polynomial.
Same with an overall price b from the linear slot. -/

/-- A comparison rectangle: 00, 10, 01, 11. -/
structure Grid (p q b : ℝ) (x y u v : ℋ E) : Prop where
  bot : Close p b x y
  top : Close p b u v
  l : Close q b x u
  r : Close q b y v
  both : K.Bd (b+p+q) (x-y-(u-v))

theorem Grid.degen (q : ℝ) (h : Close p b x y) : Grid p q b x y x y :=
  ⟨h, h, .refl _ h.left, .refl _ h.right, by simp only [sub_self]; exact .zero⟩

theorem Grid.refl (p q : ℝ) (hx : K.Bd b x) : Grid p q b x x x x :=
  degen _ (.refl _ hx)

private theorem Grid.add {a c d e : ℋ E} (h : Grid p q b x y u v) (k : Grid p q b a c d e) :
    Grid p q b (x+a) (y+c) (u+d) (v+e) :=
  ⟨h.bot.add k.bot, h.top.add k.top, h.l.add k.l, h.r.add k.r,
    by simpa only [sub_add_sub_comm] using h.both.add k.both⟩

private theorem Grid.mul {x y u v a c d e : ℋ ℂ} {t : ℝ}
    (h : Grid p q b x y u v) (k : Grid p q t a c d e) :
    Grid p q (b+t) (x*a) (y*c) (u*d) (v*e) := by
  refine ⟨h.bot.mul k.bot, h.top.mul k.top, h.l.mul k.l, h.r.mul k.r, ?_⟩
  have r : K.Bd (b+t+p+q)
      ((x-y-(u-v))*a + (u-v)*(a-d) + (y-v)*(a-c) + v*(a-c-(d-e))) :=
    (h.both.mul k.bot.left).mono (by price)
      |>.add ((h.top.error.mul k.l.error).mono (by price))
      |>.add ((h.r.error.mul k.bot.error).mono (by price))
      |>.add ((h.top.right.mul k.both).mono (by price))
  exact r.congr (by evt []; ring)

theorem Grid.coord [Fintype ι] {f g m n : ℋ (ι → E)} (h : Grid p q b f g m n) (i : ι) :
    Grid p q b (f i) (g i) (m i) (n i) :=
  ⟨h.bot.coord i, h.top.coord i, h.l.coord i, h.r.coord i, h.both.coord i⟩

private def rect (δ p q : ℝ) : PolyRel (Cur × Bool × Bool) ℂ ℂ where
  rel n x _ := Grid p q (priceOf δ n)
    (fun [i : Cur] => x (i, false, false))
    (fun [i : Cur] => x (i, true, false))
    (fun [i : Cur] => x (i, false, true))
    (fun [i : Cur] => x (i, true, true))
  zero _ := .refl _ _ .zero
  rat _ := .refl _ _ (K.const_bd _)
  add := Grid.add
  mul {d e} _ _ _ _ h k := by
    simpa only [price_eq, Int.cast_add, add_mul] using h.mul k

theorem lin_flat_diff {s t : ℋ Ground} (hj : Grid p q 0 s.j t.j s.flat.j t.flat.j)
    (hu : Close p 0 s.u t.u) (hr : Close p 0 s.r t.r)
    {d f : ℋ (Inp ℂ)} (hd : Close q b d f) :
    K.Bd (b+p+q) (s.lin d - t.lin d - (s.flat.lin f - t.flat.lin f)) := by
  have hd' : Grid p q b d d f f :=
    ⟨.refl _ hd.left, .refl _ hd.right, hd, hd, by simp only [sub_self]; exact .zero⟩
  let a : Cur × Bool × Bool → Ground
    | (i, false, false) => @s i
    | (i, true, false) => @t i
    | (i, false, true) => (@s i).flat
    | (i, true, true) => (@t i).flat
  refine .pi fun i => ?_
  have e := Inp.linF.polyrel (rect b p q) 0 1
    (fun x => (a x).j) 0 (fun i => by rw [zero_mul]; exact hj.coord i)
    (fun x => (a x).u) 0 (Grid.degen q hu).coord
    (fun x => (a x).r) 0 (Grid.degen q hr)
    (fun x => pair d f (x.1, x.2.2)) 0 (fun i => by rw [zero_mul]; exact hd'.coord i) i
  have ht : Grid p q 0 s.τ t.τ s.flat.τ t.flat.τ := (Grid.degen q hu).coord _
  exact (ht.mul (t := b) e).both.mono (by simp)

end Pair

/-! ## Consequences of the squarefree equation in powers (`Balance`) -/

section Residual

open Finset

private def aligned (p : ℝ) (s : Finset ι) :
    PolyRel (Cur × Bool) (Nil ι ℂ) ℂ where
  rel _ x _ := ∀ t ⊆ s, Close p 0
    (fun [i : Cur] => term t (x (i, false))) (fun [i : Cur] => term t (x (i, true)))
  zero _ _ _ := .zero
  rat _ _ _ := .refl _ (K.const_bd _)
  add h k _ ht := (h _ ht).add (k _ ht)
  mul h k _ ht := by
    classical
    simp only [term, Nil.coeff_mul]
    exact .sum _ fun _ hr => (h _ ((mem_powerset.mp hr).trans ht)).mul₀
      (k _ (sdiff_subset.trans ht))

theorem residual_close {j k : ℋ (Stack ι)} {x y : ℋ (Ten ℂ)} {p : ℝ} (s)
    (hj : ∀ t ⊆ s, Close p 0 (j t) (k t)) (hf : Close p 0 x y) :
    Close p 0 (residual j x s) (residual k y s) := by
  classical
  refine .pi fun i => ?_
  have h := resid_poly (aligned p s) (pair (lists j) (lists k)) 0
    (fun a _ h => (hj _ h).coord a) (pair (fun i => Nil.C (x i)) (fun i => Nil.C (y i))) 0
    (fun a t _ => ?_) i s Subset.rfl
  · dsimp only [pair] at h
    exact h
  dsimp only [pair]
  by_cases ht : t = ∅
  · simpa [term, Nil.coeff_C, ht] using hf.coord a
  simp only [term, Nil.coeff_C, ite_eq_right ht]; exact .zero

/-- Vanishing in coefficients containing the missing letter. -/
private def missing (s : Finset ι) (i : ι) : PolyRel Cur (Nil ι ℂ) ℂ where
  rel _ x _ := ∀ t ⊆ s, K.Modt (fun [c : Cur] => term t (x c)) ∧
    (i ∈ t → K.Negl (fun [c : Cur] => term t (x c)))
  zero _ _ _ := ⟨⟨0, .zero⟩, fun _ => .zero⟩
  rat r t _ := by
    classical
    refine ⟨(K.const_bd _).modt, fun hit => ?_⟩
    have e : t ≠ ∅ := ne_empty_of_mem hit
    change K.Negl ((Nil.C (algebraMap ℚ ℂ r)).coeff t)
    simp only [Nil.coeff_C, ite_eq_right e]
    exact .zero
  add h k t ht := ⟨(h t ht).1.add (k t ht).1,
    fun hi => ((h t ht).2 hi).add ((k t ht).2 hi)⟩
  mul h k t ht := by
    classical
    simp only [term, Nil.coeff_mul]
    refine seq_sum_induction (fun x => K.Modt x ∧ (i ∈ t → K.Negl x))
      (fun h k => ⟨h.1.add k.1, fun hi => (h.2 hi).add (k.2 hi)⟩)
      ⟨⟨0, .zero⟩, fun _ => .zero⟩ (fun u hu => ?_)
    have h₁ := h u ((mem_powerset.mp hu).trans ht)
    have h₂ := k (t \ u) (sdiff_subset.trans ht)
    refine ⟨h₁.1.mul h₂.1, fun hi => ?_⟩
    by_cases z : i ∈ u
    · exact (h₁.2 z).mul_modt h₂.1
    · exact h₁.1.mul_negl (h₂.2 (mem_sdiff.mpr ⟨hi, z⟩))

theorem residual_missing {j : ℋ (Stack ι)} {f : ℋ (Ten ℂ)} (hf : ∀ i, K.Modt (f i))
    {s : Finset ι} {i : ι} (hi : i ∈ s)
    (hm : ∀ t k, K.Modt (j t k))
    (hj : ∀ t, t ⊂ s → i ∈ t → K.Negl (j t)) :
    K.Negl (residual (replace j s 0) f s) := by
  classical
  refine fun b => .pi fun a => ?_
  have h := resid_poly (missing s i) (fun c => lists (replace (@j c) s 0)) 0
    (fun k t ht => ?_) (fun c i => Nil.C (@f c i)) 0 (fun k t _ => ?_) a s Subset.rfl
  · exact h.2 hi b
  · change K.Modt (replace j s 0 t k) ∧ (i ∈ t → K.Negl (replace j s 0 t k))
    rcases eq_or_ne t s with rfl | hne
    · simp only [replace_self]
      exact ⟨⟨0, .zero⟩, fun _ => .zero⟩
    · simp only [replace_other _ hne]
      have e : t ⊂ s := lt_of_le_of_ne ht hne
      exact ⟨hm t k, fun h p => (hj _ e h p).coord k⟩
  · by_cases ht : t = ∅
    · simpa [term, Nil.coeff_C, ht] using hf k
    simp only [term, Nil.coeff_C, ite_eq_right ht]; exact ⟨⟨0, .zero⟩, fun _ => .zero⟩

/-- The normalized residual law after extraction from the raw equation. -/
structure Balance (b : ℋ Ground) (j : ℋ (Stack ι)) : Prop where
  good : Ev b.Good
  det : K.Mag 0 b.det
  base : Ev (j ∅ = b.j)
  field (i : IdS) : K.Modt (b.f i)
  input (s : Finset ι) (k : IdI) : K.Modt (j s k)
  equation (s : Finset ι) : K.Negl (residual j b.f s)

namespace Balance
variable {b : ℋ Ground} {j : ℋ (Stack ι)} {s : Finset ι}
variable (h : Balance b j)
include h

theorem missing {i : ι} (hi : i ∈ s)
    (hj : ∀ t, t ⊂ s → i ∈ t → K.Negl (j t)) :
    K.Negl (forcing b j s) := by
  unfold forcing
  dominance only [residual_missing h.field hi h.input hj, h.det]

theorem singleton (i : ι) : K.Negl (forcing b j {i}) :=
  h.missing (mem_singleton_self i)
    (fun _ ht hi => False.elim (ht.2 (singleton_subset_iff.mpr hi)))

theorem replace_bd {p : ℝ} (hs : s.Nonempty) {d : ℋ (Inp ℂ)}
    (he : K.Bd p (residual (replace j s d) b.f s)) :
    K.Bd p (b.lin (j s - d)) := by
  have hh : K.Bd p ((b.det ^ 2) • b.lin (j s - d)) := by
    refine ((h.equation s p).sub he).congr ?_
    evt [h.good, h.base] with hg hb
    exact triangular_replace hg hb hs _
  dominance only [hh, h.det]

theorem linear (hs : s.Nonempty) :
    K.Negl (b.lin (j s) + forcing b j s) := by
  have hh : K.Negl ((b.det ^ 2) • (b.lin (j s) + forcing b j s)) := by
    refine (h.equation s).congr ?_
    evt [h.good, h.base] with hg hb
    have e := triangular_replace hg hb hs 0
    rw [smul_add, forcing, smul_inv_smul₀ (pow_ne_zero _ hg.nz)]
    rw [sub_zero] at e
    exact sub_eq_iff_eq_add.mp e
  dominance only [hh, h.det]

end Balance
end Residual

/-! ## Plane substitution at one point -/

def plane (ξ : Four ℂ) (v : Ten ℂ) : Inp ℂ :=
  .mk v (fun i => ξ i • v) (fun i j => ξ i • ξ j • v) 0

theorem Ground.lin_plane (s : Ground) (hs : s.Good) (ξ : Four ℂ) (v : Ten ℂ) :
    s.flat.lin (plane ξ v) = Raw.quad s.u ξ • v := by
  rw [s.flat_lin hs rfl]
  funext i
  simp [plane, Raw.wave, Raw.quad, Raw.bil, Inp.q, Inp.mk, Finset.sum_mul, mul_assoc]

section
open ER.Raw

private theorem bil_mv (u : Ten ℂ) (x y : Four ℂ) :
    bil u x y = ∑ i, x i * mv u y i := by
  simp [bil, mv, Finset.mul_sum, mul_assoc, mul_left_comm]

private theorem bil_sub (g u : Ten ℂ) (x y : Four ℂ) :
    bil (g-u) x y = bil g x y - bil u x y := by
  simp [bil, unpack, sub_mul, Finset.sum_sub_distrib]

private theorem inverse_step (s t : Ground) (hs : s.Good) (ht : t.Good)
    (ξ : Four ℂ) (v : Ten ℂ) :
    s.flat.lin (plane ξ v) - t.flat.lin (plane ξ v) =
      -(bil (s.j.g - t.j.g) (mv t.u ξ) (mv s.u ξ)) • v := by
  rw [s.lin_plane hs, t.lin_plane ht, ← sub_smul, bil_sub, bil_comm t.j.g,
    bil_mv, bil_mv, hs.inv.mv_mv, ht.inv.mv_mv, quad, quad, bil_mv, bil_mv]
  simp [mul_comm]

variable {p b : ℝ}

theorem Close.plane {ξ ξ' : ℋ (Four ℂ)} (hξ : Close p 0 ξ ξ')
    {v v' : ℋ (Ten ℂ)} (hv : Close p b v v') :
    Close p b (plane ξ v) (plane ξ' v') :=
  .pi fun
    | .g i => hv.coord i
    | .p j i => (hξ.coord j).mul₀ (hv.coord i)
    | .q j k i => (hξ.coord j).mul₀ ((hξ.coord k).mul₀ (hv.coord i))
    | .data _ => .zero

theorem Close.mv {u u' : ℋ (Ten ℂ)} (hu : Close p 0 u u')
    {ξ ξ' : ℋ (Four ℂ)} (hξ : Close p 0 ξ ξ') :
    Close p 0 (mv u ξ) (mv u' ξ') :=
  .pi (Raw.mv.polyrel (pairRel 0 p) 0 0 (pair u u') 0 hu.coord (pair ξ ξ') 0 hξ.coord)

theorem Close.bil {u u' : ℋ (Ten ℂ)} (hu : Close p b u u')
    {ξ ξ' η η' : ℋ (Four ℂ)}
    (hξ : Close p 0 ξ ξ') (hη : Close p 0 η η') :
    Close p b (bil u ξ η) (bil u' ξ' η') :=
  Raw.bil.polyrel (pairRel b p) 1 0 0 (pair u u') 0 hu.coord
    (pair ξ ξ') 0 hξ.coord (pair η η') 0 hη.coord

end

/-- LF-frozen input b versus the nominal input g, both with
K-scaled derivatives. -/
structure Fog (e : ℝ) (b g : ℋ Ground) : Prop where
  lower : 0 ≤ e
  good : Ev b.Good
  nominal : Ev g.Good
  grid : Grid (-1.001) (e-1) 0 b.j g.j b.flat.j g.flat.j
  inverse : Close (-1.001) 0 b.u g.u
  norm : Close (-1.001) 0 b.r g.r
  det : K.Mag 0 b.det
  den : K.Mag 0 b.j.den

/-- Precision target for plane comparison. -/
def prec (e : ℝ) := 2*e - 0.99

namespace Fog

variable {b g : ℋ Ground} {e p : ℝ}
variable (h : Fog e b g)
include h

theorem compare : Compare (prec e) b g.flat := by
  have h₁ : -1.001 ≤ prec e := by unfold prec; price only [h.lower]
  have h₂ : e-1 ≤ prec e := by unfold prec; price only [h.lower]
  exact ⟨(h.grid.bot.weaken h₁).trans (h.grid.r.weaken h₂),
    h.inverse.weaken h₁, h.norm.weaken h₁⟩

theorem f : Close (prec e) 0 b.f 0 := by
  simpa only [Ground.flat_f] using h.compare.f

variable {ξ : ℋ (Four ℂ)} {v : ℋ (Ten ℂ)} {d : ℋ (Inp ℂ)}

theorem symbol (hd : Close (prec e) p d (plane ξ v)) :
    Close (prec e) p (b.lin d) (Raw.quad g.u ξ • v) :=
  (h.compare.lin hd).congr (Ev.all rfl) (h.nominal.mono fun hg => g.lin_plane hg ξ v)

open ER.Raw

/-- Change to the normalized linear part at LF; inverse-metric phase term
plus error. Accurate to the next order thanks to a mixed difference. -/
theorem shift (hd : Close (e-1) p d (plane ξ v))
    (hv : K.Bd p v) (hξ : K.Bd 0 ξ) :
    K.Bd (p+2*e-2)
      (b.lin d - g.lin d - (-(quad (b.j.g - g.j.g) (mv g.u ξ))) • v) := by
  have m : K.Bd (-1.001) (b.j.g - g.j.g) :=
    .pi fun i => h.grid.bot.bd.coord (.g i)
  have y := h.inverse.mv (.refl _ hξ)
  have k := ((Close.refl _ m).bil (.refl _ y.right) y).smul (.refl _ hv)
  have a := lin_flat_diff h.grid h.inverse h.norm hd
  refine ((a.mono (show _ ≤ p+2*e-2 by price only [h.lower])).sub
    (k.error.mono (by price only [h.lower]))).congr ?_
  evt [h.good, h.nominal] with hb hg
  rw [inverse_step b g hb hg, quad]
  rw [neg_smul, neg_smul]
  abel

end Fog

/-! ### Application with plane-model inputs k -/

namespace Balance

variable {b g : ℋ Ground} {j k : ℋ (Stack ι)} {e : ℝ}

private theorem lower_residual (h : Fog e b g)
    (s) (agree : ∀ t, t ⊂ s → Close (prec e) 0 (j t) (k t))
    {d : ℋ (Inp ℂ)} (hd : Close (prec e) 0 d (k s)) :
    Close (prec e) 0 (residual (replace j s d) b.f s) (residual k 0 s) :=
  residual_close s (by
    intro t ht
    rcases eq_or_ne t s with rfl | hne
    · simpa only [replace_self]
    · simpa only [replace_other _ hne] using agree _ (lt_of_le_of_ne ht hne)) h.f

/-- If final model wave vanishes by construction, its residual gives
the comparison for the true forcing, regardless of the top wave's size. -/
theorem final_residual (h : Fog e b g)
    (s) (agree : ∀ t, t ⊂ s → Close (prec e) 0 (j t) (k t))
    (hk : Ev (k s = 0)) :
    Close (prec e) 0 ((b.det ^ 2) • forcing b j s) (residual k 0 s) :=
  (lower_residual h s agree (Close.zero.congr (Ev.all rfl) (hk.mono Eq.symm))).congr
    (h.good.mono fun hb => by rw [forcing, smul_inv_smul₀ (pow_ne_zero _ hb.nz)]) (Ev.all rfl)

/-- Off-characteristic improvement. The incoming hypothesis allows an
as-yet coarse exponent p on this face; iterate, recovering derivative
bounds by interpolation between steps. -/
theorem off (h : Balance b j) (hf : Fog e b g)
    {p : ℝ} (hp : 0 ≤ p) {ξ : ℋ (Four ℂ)} (hξ : K.Bd 0 ξ) (gap : K.Lo 0 (Raw.quad g.u ξ))
    {s} (hs : s.Nonempty) (agree : ∀ t, t ⊂ s → Close (prec e) 0 (j t) (k t))
    (eqn : Ev (residual k 0 s = 0))
    {v w : ℋ (Ten ℂ)}
    (hv : Close (prec e) p (j s) (plane ξ v))
    (hw : Close (prec e) 0 (k s) (plane ξ w)) :
    Close (prec e) p v w ∧ Close (prec e) p (j s) (k s) := by
  have diff : K.Bd (p+prec e) (b.lin (j s) - b.lin (k s)) := by
    have m := lower_residual hf s agree (.refl _ hw.left)
    have a : K.Bd (p+prec e) (residual (replace j s (k s)) b.f s) :=
      (m.bd.congr (by evt [eqn]; rw [eqn, sub_zero])).mono (by price only [hp])
    exact (h.replace_bd hs a).congr (Ev.all (b.linear.map_sub ..))
  have hw' := hw.mono hp
  have sm : K.Bd (p+prec e) ((Raw.quad g.u ξ) • (v - w)) := by
    have r := diff.sub ((hf.symbol hv).error.sub (hf.symbol hw').error)
    exact r.congr (Ev.all (by intro; rw [smul_sub]; abel))
  have vw : Close (prec e) p v w :=
    ⟨.pi fun i => hv.right.coord (.g i), .pi fun i => hw'.right.coord (.g i),
      by dominance only [sm, gap]⟩
  exact ⟨vw, hv.trans (((Close.refl _ hξ).plane vw).trans hw'.symm)⟩

end Balance

/-! ## Producing the comparison data -/

open ER.Raw

def freeze (j : Inp ℂ) : Ground :=
  ⟨j, (det j.g)⁻¹ • adj j.g, det j.g * (unpack (adj j.g) 0 0)⁻¹⟩

private theorem freeze_good (j : Inp ℂ) (hd : det j.g ≠ 0) (ha : unpack (adj j.g) 0 0 ≠ 0) :
    (freeze j).Good := by
  refine ⟨isInv_of_det _ (mul_inv_cancel₀ hd), ?_, hd⟩
  change (det j.g)⁻¹ * unpack (adj j.g) 0 0 * (det j.g * (unpack (adj j.g) 0 0)⁻¹) = 1
  field_simp

theorem freeze_eq {j : Inp ℂ} (hg : (freeze j).Good) {u : Ten ℂ} {r : ℂ}
    (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1) :
    (freeze j).u = u ∧ (freeze j).r = r := by
  have e : (freeze j).u = u := by
    simp only [freeze, adj_eq hu]
    exact inv_smul_smul₀ hg.nz u
  refine ⟨e, ?_⟩
  have m : unpack u 0 0 * (freeze j).r = 1 := by
    rw [← e]
    exact hg.mul
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hr) (m.trans hr.symm)

section
open scoped VDom
variable {p : ℝ} {j k : ℋ (Inp ℂ)}

theorem Close.metric (h : Close p 0 j k) : Close p 0 j.g k.g :=
  .pi fun i => h.coord (.g i)

private theorem mag_both {x y : ℋ ℂ} (hx : K.Bd 0 x) (hy : K.Bd 0 y)
    (h : K.Mag 0 (x*y)) : K.Mag 0 x ∧ K.Mag 0 y := by
  constructor <;> dominance only [hx, hy, h]

theorem freeze_fog {e : ℝ} (h₁ : 0 ≤ e)
    (h : Grid (-1.001) (e-1) 0 j k (freeze j).flat.j (freeze k).flat.j)
    (hd : K.Mag 0 k.den) :
    Fog e (freeze j) (freeze k) := by
  have d := h.bot.metric.det
  have a := h.bot.metric.adj
  have z : Close (-1.001) 0 (unpack (adj j.g) 0 0) (unpack (adj k.g) 0 0) :=
    a.coord _
  unfold Inp.den at hd
  obtain ⟨d₀, z₀⟩ := mag_both d.right z.right hd
  have d₁ : K.Mag 0 (det j.g) := by vdom [d.bd, d₀]
  have z₁ : K.Mag 0 (unpack (adj j.g) 0 0) := by vdom [z.bd, z₀]
  refine ⟨h₁, ?_, ?_, h, ?_, d.mul₀ (z.inv z₁ z₀), d₁, ?_⟩
  · evt [d₁.lo.ne_zero, z₁.lo.ne_zero] with h₁ h₂
    exact freeze_good _ h₁ h₂
  · evt [d₀.lo.ne_zero, z₀.lo.ne_zero] with h₁ h₂
    exact freeze_good _ h₁ h₂
  · simpa only [zero_add, freeze] using (d.inv d₁ d₀).smul a
  · change K.Mag 0 (det j.g * unpack (adj j.g) 0 0)
    dominance only [d₁, z₁]

end

def factor [Cur] (p : ℝ) : ℂ := (K.val ^ p : ℝ)

/-- Inverse carrier scale. -/
def ν [Cur] : ℂ := factor (-1)

theorem ν_eq [Cur] : ν = (K.val : ℂ)⁻¹ := by simp [ν, factor, Real.rpow_neg K.pos.le]

theorem factor_mag (p : ℝ) : K.Mag p (factor p) := by
  unfold factor; dominance

theorem ν_mag : K.Mag (-1) ν := factor_mag _

private theorem factor_mul [Cur] (p q : ℝ) :
    factor p * factor q = factor (p+q) := by
  simp [factor, Real.rpow_add K.pos]

private theorem scale_factor [Cur] (j : Inp ℂ) (p q : ℝ) :
    (j.scale (factor p)).scale (factor q) = j.scale (factor (q+p)) := by
  funext i; simp [Inp.scale, ← factor_mul, mul_pow, mul_assoc]

theorem downscale [Cur] (j : Inp ℂ) (e : ℝ) :
    j.scale ν = (j.scale (factor (-e))).scale (factor (e-1)) := by
  rw [ν, scale_factor]; ring_nf

private theorem Grid.pi {p q b : ℝ} {j k x y : ℋ (Inp ℂ)}
    (h : ∀ i, Grid p q b (j i) (k i) (x i) (y i)) :
    Grid p q b j k x y :=
  ⟨.pi fun i => (h i).bot, .pi fun i => (h i).top, .pi fun i => (h i).l,
    .pi fun i => (h i).r, .pi fun i => (h i).both⟩

/-- Further scaling by power q brings data close to flat:
terms outside the metric-value slot have positive weight.
So an initial p-close pair now gives a (p,q)-rectangle with its flat versions. -/
private theorem demote {p q : ℝ} (hq : q ≤ 0) {j k : ℋ (Inp ℂ)}
    (h : Close p 0 j k) :
    let x : ℋ (Inp ℂ) := j.scale (factor q)
    let y : ℋ (Inp ℂ) := k.scale (factor q)
    Grid p q 0 x y (freeze x).flat.j (freeze y).flat.j := by
  dsimp
  refine Grid.pi fun i => ?_
  have small {s : ℋ ℂ} (hs : K.Bd q s) : Grid p q 0 (s*j i) (s*k i) 0 0 := by
    have r : Close p q (s*j i) (s*k i) := by
      simpa only [add_zero] using (Close.refl _ hs).mul (h.coord i)
    refine ⟨r.mono hq, .zero, Close.of_bd .zero hq ?_, Close.of_bd .zero hq ?_, ?_⟩
    · simpa using r.left
    · simpa using r.right
    · simpa [add_comm q p] using r.error
  have w₁ : K.Bd q ((factor q)^1) := by simpa using (factor_mag q).bd
  have w₂ : K.Bd q ((factor q)^2) := by dominance only [factor_mag q, hq]
  cases i with
  | g a =>
    change Grid _ _ _ ((factor q)^0 * j (.g a)) ((factor q)^0 * k (.g a))
      ((factor q)^0 * j (.g a)) ((factor q)^0 * k (.g a))
    simp only [pow_zero, one_mul]
    exact Grid.degen q (h.coord _)
  | p => exact small w₁
  | q => exact small w₂
  | data i =>
    cases i with
    | a => exact small w₁
    | _ => exact small w₂

/-- Normalize the input. -/
def medium [Cur] (j : Inp ℂ) := freeze (j.scale ν)

theorem medium_fog {j k : ℋ (Inp ℂ)} {e : ℝ} (h₁ : 0 ≤ e) (h₂ : e ≤ 0.051)
    (h : Close (-1.001) 0 (j.scale (factor (-e))) (k.scale (factor (-e))))
    (hd : K.Mag 0 k.den) :
    Fog e (medium j) (medium k) := by
  refine freeze_fog h₁ ?_ (by simpa only [Inp.den_scale])
  simp only [fun [Cur] j => downscale j e]
  exact demote (by price) h

theorem medium_g [Cur] (j : Inp ℂ) : (medium j).j.g = j.g := Inp.scale_g ..

/-- Exact compatibility with the unscaled unnormalized linear operator. -/
theorem medium_lin [Cur] (j d : Inp ℂ) :
    (medium j).lin (d.scale ν) =
      (ν^2 * (medium j).τ) • j.linF (medium j).u (medium j).r d := by
  change (medium j).τ • (j.scale ν).linF _ _ _ = _
  rw [Inp.linF_scale, smul_smul, mul_comm]

/-- Sharper bound for slow jets in the linear slot. -/
theorem Fog.slow {b : ℋ Ground} {j d : ℋ (Inp ℂ)} {e p : ℝ}
    (h : Fog e b (medium j))
    (hj : K.Bd 0 (j.scale (factor (-e))))
    (hd : K.Bd p (d.scale (factor (-e)))) :
    K.Bd (p+2*e-2) ((medium j).lin (d.scale ν)) := by
  let g : ℋ Ground := { (medium j) with j := j.scale (factor (-e)) }
  have c : Compare 0 g g := ⟨.refl _ hj, .refl _ h.inverse.right, .refl _ h.norm.right⟩
  have w : K.Bd (2*(e-1)) (factor (e-1)^2) := by dominance only [factor_mag (e-1)]
  refine ((w.smul (c.lin (.refl _ hd)).left).mono (show _ ≤ p+2*e-2 by price)).congr ?_
  refine Ev.all (by
    intro
    change _ = g.τ • (j.scale ν).linF g.u g.r (d.scale ν)
    rw [downscale _ e, downscale _ e, Inp.linF_scale, smul_comm]
    rfl)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation
