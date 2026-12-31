module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Touch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import Mathlib.Algebra.Polynomial.Div
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Probing a resonance

The equator adjustment is designed to *keep the tests fixed*, only
changing the frequency. Spaced probes let one step around every root.
Off the equator we only have analyticity; here we probe the functions in
a narrow subarc and use interpolation as well.

Estimates are in the zoom field, for a standard-finite list of
tests chosen after Design. Once populated, the slot budget is
large enough for that list, independently of later pitch choices.
Specifically a gate `Badge` permits budgeting as if slot 210 covers
all jet counts and polynomial degrees.

Main results here:

* `resonance`, `propagate`: interpolation by repeated division,
  for monic and analytic problems respectively.
* `Record`: the data being tested. `Pass` for real data;
  `Safe` (at a price) for zoom data in a block. Encoding validates
  raw certificates for later reuse (`Safe.passes`, `of_pass`).
* `Record.sweep`: get the battery clearance by spacing probes.
* `Record.turn`: keeping clearance at an angular offset, given
  analyticity.
* `Record.sparse`: the simpler case on private disks.
* `Record.Safe.slide`: stability, e.g. for getting all centers
  within a door, or under a later station readjustment.

See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false

@[expose] public section
noncomputable section
section

open ZoomCalc Polynomial Filter

/-! ## Two divided difference estimates -/

section

variable [Zoom] {α : Type*}

lemma resonance {p : K[X]} (hp : p.Monic) (f : α → K) {A : Set α} {w : ℝ}
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Low w (f i - f j))
    (bad : ∀ i ∈ A, High (p.natDegree * w) (p.eval (f i))) : A.Finite := by
  generalize hn : p.natDegree = n
  induction n generalizing p A with
  | zero =>
    obtain rfl : p = 1 := hp.natDegree_eq_zero.mp hn
    by_contra h
    obtain ⟨i, hi⟩ := Set.Infinite.nonempty h
    have hi := bad i hi
    rw [hn, eval_one] at hi
    zprice [hi]
  | succ n ih =>
    by_contra h
    obtain ⟨i, hi⟩ := Set.Infinite.nonempty h
    let q := p /ₘ (X - C (f i))
    have hd : p.degree ≠ 0 := by
      rw [degree_eq_natDegree hp.ne_zero, hn]
      exact_mod_cast Nat.succ_ne_zero n
    have hq : q.Monic := (leadingCoeff_divByMonic_X_sub_C p hd _).trans hp
    have hqd : q.natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hn]
      rfl
    apply Set.Infinite.sdiff h (Set.finite_singleton i)
    refine ih hq (fun j hj k hk => sep j hj.1 k hk.1) ?_ hqd
    intro j hj
    have e : p.eval (f i) + (f j - f i) * (q.eval (f j)) = p.eval (f j) := by
      have e := congrArg (eval (f j)) (p.modByMonic_add_div (X - C (f i)))
      rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_C] at e
      exact e
    rw [hqd]
    simp only [hn, Nat.cast_add, Nat.cast_one] at bad
    zprice [e, sep j hj.1 i hi hj.2, bad i hi, bad j hj.1]

lemma propagate [ArcTheory] {A : Set α} (large : A.Infinite) (x : α → K)
    {s w : ℝ} (hs : 0 < s) (hw : s ≤ w)
    (near : ∀ i ∈ A, Price s (x i))
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Low w (x i - x j))
    {f : K → K} (hf : Arc f) {p : ℝ} (hp : ∀ t ∈ delta, Price p (f t)) (n : ℕ)
    (bad : ∀ i ∈ A, Price (p + n*w) (f (x i))) :
    Price (p + n*s) (f 0) := by
  induction n generalizing f A with
  | zero => simpa using hp 0 zero_mem_delta
  | succ n ih =>
    obtain ⟨i, hi⟩ := large.nonempty
    have hxi := near i hi
    let g := fun t => f (t + x i)
    let h := fun t => shiftZ g (t - x i)
    have hg : Arc g :=
      hf.comp (Arc.id.add (.const _)) (fun t ht => by zprice [ht, hxi, hs])
    have hh : Arc h :=
      hg.shift.comp (Arc.id.sub (.const _)) (fun t ht => by zprice [ht, hxi, hs])
    have hprice : ∀ t ∈ delta, Price p (h t) := fun t ht =>
      hg.price_shift (fun u hu => hp _ (by zprice [hu, hxi, hs])) _ (by zprice [ht, hxi, hs])
    have id (t) : (t - x i)*(h t) = f t - f (x i) := by
      simpa only [h, g, smul_eq_mul, sub_add_cancel, zero_add] using smul_shiftZ g (t - x i)
    rw [Nat.cast_succ]
    simp only [Nat.cast_add, Nat.cast_one] at bad
    have r : Price (p + n*s) (h 0) := by
      refine ih (large.sdiff (Set.finite_singleton i)) (fun j hj => near j hj.1)
        (fun j hj k hk => sep j hj.1 k hk.1) hh hprice ?_
      intro j hj
      zprice [sep j hj.1 i hi hj.2, id (x j), bad i hi, bad j hj.1]
    zprice [hw, hxi, r, id 0, bad i hi]

/-- Outside a bounded price band there is no test. -/
lemma outside {p : K[X]} (hp : p.Monic) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, Price (-B) (p.coeff i)) (x) (hx : ¬ Price (-B) x) :
    Low 0 (p.eval x) := by
  have u : High 0 ((∑ i ∈ Finset.range p.natDegree, p.coeff i * x^i) * x⁻¹^p.natDegree) := by
    rw [Finset.sum_mul]
    apply High.sum
    intro i hi
    zprice [hc i, hB, hx, Finset.mem_range.mp hi]
  have e := congrArg (fun y => y * x⁻¹^p.natDegree) (eval_eq_sum_range (p := p) x)
  rw [Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_mul] at e
  zprice [e, u, hB, hx]

end

/-! ## Lattice probes -/

lemma integer_low [Zoom] {n : K} (hi : IntK n) (hn : n ≠ 0) : Low 0 n := by
  rcases lt_or_gt_of_ne hn with h | h
  · have l := IntK.zero.add_one_le hi.neg (neg_pos.mpr h)
    rw [zero_add] at l
    zprice +sign [l]
  · have l := IntK.zero.add_one_le hi h
    rw [zero_add] at l
    zprice +sign [l]

structure Probe [Zoom] where
  poly : K[X]
  spacing : K

namespace Probe

section
variable [Zoom]

def signal (p : Probe) (n : K) := p.poly.eval (p.spacing * n)
def Safe (p : Probe) (b : ℝ) := ∀ n : K, n ≠ 0 → IntK n → Low b (p.signal n)
def tune (p : Probe) (u : K) : Probe := ⟨p.poly, p.spacing * u⟩
end

variable [Request] [Design] [Block]

structure Cost (p : Probe) : Prop where
  deg : p.poly.natDegree ≤ s 210
  monic : p.poly.Monic
  coeff (i) : Price (-(s 453 : ℝ)) (p.poly.coeff i)
  price : Price (-(s 402 : ℝ)) p.spacing
  low : Low (s 402) p.spacing

variable {p : Probe}

lemma Cost.tune (h : Cost p) {u} (hu : ExactPrice 0 u) : Cost (p.tune u) :=
  ⟨h.deg, h.monic, h.coeff,
    show Price _ (p.spacing * _) by zprice [hu, h.price],
    show Low _ (p.spacing * _) by zprice [hu, h.low]⟩

lemma Cost.outside (h : Cost p) {n} (hn : ¬ Price (-(s 454 : ℝ)) n) :
    Low 0 (p.signal n) :=
  Det.outside h.monic (by price []) h.coeff _ (by zprice [h.low, hn])

lemma Cost.safe (h : Cost p) {b : ℝ} (hb : 0 ≤ b)
    (pass : ∀ n, n ≠ 0 → IntK n → Price (-(s 454 : ℝ)) n → Low b (p.signal n)) :
    p.Safe b := by
  intro n hn hi
  by_cases h' : Price (-(s 454 : ℝ)) n
  · exact pass n hn hi h'
  exact (h.outside h').mono hb

lemma Cost.bound (h : Cost p) {n} (hn : Price (-(s 454 : ℝ)) n) :
    Price (-(s 455 : ℝ)) (p.signal n) := by
  rw [signal, eval_eq_sum_range]
  apply Price.sum
  intro i hi
  zprice [Finset.mem_range.mp hi, h.deg, h.coeff i, h.price, hn]

lemma Cost.finite (h : Cost p) :
    {n | IntK n ∧ High (s 404) (p.signal n)}.Finite := by
  apply resonance (w := s 402) h.monic (fun x => p.spacing * x)
  · intro i hi j hj hne
    rw [←mul_sub]
    zprice [h.low, integer_low (hi.1.sub hj.1) (sub_ne_zero.mpr hne)]
  intro n hn
  exact hn.2.mono (by price [h.deg])

variable {α : Type*}

/-- Equator probes: keep the polynomial fixed and move spacing by a
factor `u`. Take a cloud very close to one but with good separation. -/
lemma sweep (h : Cost p) (u : α → K) (tiny : ∀ i, Price (s 500) (u i - 1))
    {b w : ℝ} (hw : 0 ≤ w) (hb : s 210 * ((s 402 : ℝ) + w) ≤ b)
    (sep : ∀ i j, i ≠ j → Low w (u i - u j)) :
    ∀ᶠ i in cofinite, (p.tune (u i)).Safe b := by
  let f (q : α × K) := p.spacing * (u q.1 * q.2)
  have exc : {q : α × K | q.2 ≠ 0 ∧ IntK q.2 ∧ Price (-(s 454 : ℝ)) q.2 ∧
      High b (p.poly.eval (f q))}.Finite := by
    apply resonance (w := (s 402 : ℝ) + w) h.monic f
    · rintro ⟨i, n⟩ ⟨hn, hi, hp, _⟩ ⟨j, m⟩ ⟨-, hi', hp', _⟩ ne
      suffices d : Low w (u i * n - u j * m) by
        change Low _ (p.spacing * (u i * n) - p.spacing * (u j * m))
        rw [←mul_sub]
        zprice [h.low, d]
      dsimp only at hn hi hp hi' hp'
      by_cases eq : n = m
      · subst m
        rw [←sub_mul]
        have nij : i ≠ j := fun hij => ne (by rw [hij])
        zprice [sep i j nij, integer_low hi hn]
      rw [show u i * n - u j * m = n - m + ((u i - 1)*n - (u j - 1)*m) by ring]
      zprice [tiny i, tiny j, hp, hp', hw, integer_low (hi.sub hi') (sub_ne_zero.mpr eq)]
    intro q hq
    exact hq.2.2.2.mono (by price [hw, hb, h.deg])
  refine (exc.image Prod.fst).eventually_cofinite_notMem.mono ?_
  intro i hi
  apply (h.tune (by zprice [tiny i])).safe (by price [hw, hb])
  intro n hn hn' hn''
  by_contra bad
  change ¬Low b (p.poly.eval (p.spacing * u i * n)) at bad
  rw [mul_assoc] at bad
  exact hi ⟨(i, n), ⟨hn, hn', hn'', not_not.mp bad⟩, rfl⟩

/-- Arc avoiding all lattice roots. At price zero the lattice
can still be huge; the `finite` lemma matters here. -/
lemma turn [ArcTheory] (P : K → Probe)
    (cost : ∀ t ∈ disc (s 299) (0 : K), Cost (P t))
    (hol : ∀ n : K, Price (-(s 454 : ℝ)) n →
      Hol (fun t => (P t).signal n) (disc (s 299) (0 : K)))
    (equator : (P 0).Safe (s 576)) (z : α → K)
    {c : K} (size : Price (s 399) c)
    (near : ∀ i, Price (s 520) (z i - c))
    (sep : ∀ i j, i ≠ j → Low (s 520) (z i - z j)) :
    ∀ᶠ i in cofinite, (P (z i)).Safe (s 577) := by
  have hc : c ∈ disc (s 299) (0 : K) := by zprice [size]
  have hz (i) : z i ∈ disc (s 299) (0 : K) := by zprice [size, near i]
  have hz' (n) (hn : n ≠ 0) (hi : IntK n) (hp : Price (-(s 454 : ℝ)) n) :
      ∀ᶠ i in cofinite, Low (s 577) ((P (z i)).signal n) := by
    rw [eventually_cofinite]
    by_contra inf
    let a := mon (s 299)
    let f (t : K) := (P (a * t)).signal n
    have ha : ExactPrice (s 299) a := by unfold a; zprice []
    have hd : ∀ t ∈ delta, a*t ∈ disc (s 299) (0 : K) := by
      intro t ht; zprice [ht, ha]
    have hf : Arc f := hol n hp ((Arc.const a).mul Arc.id) hd
    have h : Price (-(s 455 : ℝ) + s 576.5 * (s 398 : ℝ)) (f 0) := by
      refine propagate (w := s 520) inf (fun i => z i / a) (by price []) (by price [])
        ?_ ?_ hf (fun t ht => (cost _ (hd t ht)).bound hp) (s 576.5) ?_
      · intro i _
        zprice [size, near i, ha]
      · intro i _ j _ ne
        rw [←sub_div]
        zprice [sep i j ne, ha]
      · intro i hi
        change ¬Low _ _ at hi
        unfold f
        rw [mul_div_cancel₀ _ ha.ne_zero]
        zprice [hi]
    unfold f at h
    rw [mul_zero] at h
    zprice [equator n hn hi, h]

  let A := {n | n ≠ 0 ∧ Price (-(s 454 : ℝ)) n ∧ IntK n ∧ High (s 404) ((P c).signal n)}
  have he : ∀ᶠ i in cofinite, ∀ n ∈ A, Low (s 577) ((P (z i)).signal n) := by
    rw [eventually_all_finite ((cost c hc).finite.subset (fun n (h : n ∈ A) => h.2.2))]
    exact fun n h => hz' n h.1 h.2.2.1 h.2.1
  refine he.mono fun i h => (cost _ (hz i)).safe (by price []) ?_
  intro n hn hi hp
  by_contra bad
  refine bad (h n ⟨hn, hp, hi, ?_⟩)
  have d := (hol n hp).price_sub_disc (fun t ht => (cost t ht).bound hp) (hz i) hc (near i)
  zprice [d, bad]

end Probe
end

open Ultra ZoomCalc Polynomial Filter D.E.Touch

/-! ## Polynomial coefficients

Rather than price by the actual powers and orders we only use
finiteness. Costs also compare two sets of variables (cf. similar
pairing trick in estimates for the EE density).
-/

def depth : GermVar → ℕ
  | none => 0
  | some (⟨n, _⟩, _, _) => n

structure Twin [Zoom] (q p : ℝ) (x y : K) : Prop where
  fst : Price p x
  snd : Price p y
  near : Price (p+q) (x-y)

namespace Twin
variable [Zoom] {q p r : ℝ} {x y u v : K}

lemma mono (h : Twin q p x y) (hr : r ≤ p) : Twin q r x y :=
  ⟨h.fst.mono hr, h.snd.mono hr, h.near.mono (by price [hr])⟩

lemma refl (hx : Price p x) : Twin q p x x :=
  ⟨hx, hx, by rw [sub_self]; exact .zero⟩

lemma add (h : Twin q p x y) (k : Twin q p u v) : Twin q p (x+u) (y+v) :=
  ⟨h.fst.add k.fst, h.snd.add k.snd,
    by rw [add_sub_add_comm]; exact h.near.add k.near⟩

lemma mul (h : Twin q p x y) (k : Twin q r u v) : Twin q (p+r) (x*u) (y*v) :=
  ⟨h.fst.mul k.fst, h.snd.mul k.snd,
    by rw [show x*u - y*v = (x-y)*u + y*(u-v) by ring]
       zprice [h.near, k.fst, h.snd, k.near]⟩

lemma pow (h : Twin q p x y) (n : ℕ) : Twin q (n*p) (x^n) (y^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]
    exact .refl .one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

end Twin

def Affordable (n : ℕ) (P : MvPolynomial GermVar ℝ) : Prop :=
  ∀ [Zoom] (x y : GermVar → K),
    ((∀ i, depth i ≤ n → x i = y i) → P.aeval x = P.aeval y) ∧
    ∀ q B : ℝ, 0 ≤ B → (∀ i, depth i ≤ n → Twin q (-B) (x i) (y i)) →
      Twin q (-(n * B)) (P.aeval x) (P.aeval y)

lemma affordable (P : MvPolynomial GermVar ℝ) : ∀ᶠ n : ℕ in atTop, Affordable n P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine Eventually.of_forall fun n _ _ _ => ⟨fun _ => by simp, fun q B hb _ => ?_⟩
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact .refl ((Price.real _).mono (by price [hb]))
  | add P Q p q =>
    filter_upwards [p, q] with n hp hq
    intro z x y
    constructor
    · intro hxy
      rw [map_add, map_add, (hp x y).1 hxy, (hq x y).1 hxy]
    · intro r B hb hxy
      rw [map_add, map_add]
      exact ((hp x y).2 _ _ hb hxy).add ((hq x y).2 _ _ hb hxy)
  | mul_X P i p =>
    obtain ⟨m, hm⟩ := p.exists
    filter_upwards [eventually_ge_atTop (depth i), eventually_gt_atTop m] with n hi hn
    intro z x y
    constructor
    · intro hxy
      rw [map_mul, map_mul, (hm x y).1 (fun j hj => hxy j (hj.trans hn.le)),
        MvPolynomial.aeval_X, MvPolynomial.aeval_X, hxy i hi]
    · intro q B hb hxy
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact (((hm x y).2 _ _ hb (fun j hj => hxy j (hj.trans hn.le))).mul
        (hxy i hi)).mono (by price [hb, hn])

def LeanTest (n : ℕ) (t : Test) : Prop :=
  t.poly.natDegree ≤ n ∧ ∀ i, Affordable n (t.poly.coeff i)

lemma leanTest (t : Test) : ∀ᶠ n : ℕ in atTop, LeanTest n t := by
  have ev : ∀ᶠ n : ℕ in atTop, ∀ i ≤ t.poly.natDegree, Affordable n (t.poly.coeff i) :=
    (eventually_all_finite (Set.finite_Iic _)).mpr fun _ _ => affordable _
  filter_upwards [ev, eventually_ge_atTop t.poly.natDegree, affordable 0] with n h le h0
  refine ⟨le, fun i => ?_⟩
  rcases le_or_gt i t.poly.natDegree with l | l
  · exact h i l
  · rwa [coeff_eq_zero_of_natDegree_lt l]

section
open scoped BlockGate

variable [Request] [Design] [Battery]

class Badge [Block] : Prop where
  lean (t) (ht : t ∈ Battery.tests) : LeanTest (s 210) t

@[block_gate]
theorem badge : BlockGate Badge := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((eventually_all_finite (List.finite_toSet Battery.tests)).mpr
      fun t _ => leanTest t)
  exact (BlockGate.large n).mono fun h => ⟨hn _ (h 210 (by decide))⟩

end

section
variable {R : Type} [Field R] [Algebra ℝ R]

def test (t : Test) (x : GermVar → R) : R[X] :=
  t.poly.map (MvPolynomial.aeval x).toRingHom

lemma test_monic (t : Test) (x : GermVar → R) : (test t x).Monic :=
  t.monic.map _

lemma test_coeff (t : Test) (x : GermVar → R) (i) :
    (test t x).coeff i = MvPolynomial.aeval x (t.poly.coeff i) :=
  coeff_map _ _

lemma test_deg (t : Test) (x : GermVar → R) :
    (test t x).natDegree = t.poly.natDegree :=
  t.monic.natDegree_map _

lemma test_value (t : Test) (x : GermVar → R) (ξ) :
    (test t x).eval ξ = t.value x ξ :=
  (eval₂_eq_eval_map _).symm
end

section

variable [Zoom] {n : ℕ} {t : Test}

lemma LeanTest.congr (h : LeanTest n t) {x y : GermVar → K}
    (eq : ∀ i, depth i ≤ n → x i = y i) :
    test t x = test t y := by
  ext i; rw [test_coeff, test_coeff]
  exact (h.2 i x y).1 eq

lemma LeanTest.coeff (h : LeanTest n t) {x : GermVar → K}
    {B : ℝ} (hb : 0 ≤ B) (hx : ∀ i, depth i ≤ n → Price (-B) (x i)) (i) :
    Price (-(n*B)) ((test t x).coeff i) := by
  rw [test_coeff]
  exact ((h.2 i x x).2 0 _ hb (fun i hi => .refl (hx i hi))).fst

lemma arc_coeff {x : K → GermVar → K} (hx : ∀ i, Arc (x · i)) (i) :
    Arc (fun z => (test t (x z)).coeff i) := by
  simp only [test_coeff]
  induction t.poly.coeff i using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.aeval_C]; exact .const _
  | add _ _ p q => simp only [map_add]; exact p.add q
  | mul_X _ i p => simp only [map_mul, MvPolynomial.aeval_X]; exact p.mul (hx i)

lemma arc_test {x : K → GermVar → K} (hx : ∀ i, Arc (x · i)) {y : K → K} (hy : Arc y) :
    Arc (fun z => (test t (x z)).eval (y z)) := by
  simp only [eval_eq_sum_range, test_deg]
  exact .sum fun i _ => (arc_coeff hx i).mul (hy.pow _)

variable {x : GermVar → K} {xr : Hy (GermVar → ℝ)}

lemma reads_coeff (hx : ∀ i, Reads (x i) (xr i)) (i) :
    Reads ((test t x).coeff i) ((test t xr).coeff i) := by
  simp only [test_coeff]
  induction t.poly.coeff i using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact .real c
  | add _ _ p q => simp only [map_add]; exact p.add q
  | mul_X _ i p => simp only [map_mul, MvPolynomial.aeval_X]; exact p.mul (hx i)

lemma reads_test (hx : ∀ i, Reads (x i) (xr i)) {y : K} {yr : Hy ℝ} (hy : Reads y yr) :
    Reads ((test t x).eval y) ((test t xr).eval yr) := by
  simp only [eval_eq_sum_range, test_deg]
  exact .sum fun i _ => (reads_coeff hx i).mul (hy.pow _)

end

/-! ## Finite certificate

A real universal test with actual integer variable. A zoom assertion
does imply such a test: escaping to a non-moderate frequency does not
defeat it because the polynomial is monic. It can then be zoomed
again at different scales.
-/

def Passed (t : Test) (x : GermVar → ℝ) (k c : ℝ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → c ≤ |(test t x).eval (k*n)|

private lemma compactify (p : ℝ[X]) (k : ℝ) {n : ℝ} (hn : n ≠ 0) :
    p.eval (k*n) * n⁻¹ ^ p.natDegree =
      ∑ i ∈ Finset.range (p.natDegree+1),
        p.coeff i * k^i * n⁻¹ ^ (p.natDegree - i) := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : n⁻¹ ^ p.natDegree = n⁻¹ ^ i * n⁻¹ ^ (p.natDegree-i) := by
    rw [←pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [this, mul_pow, ←mul_assoc _ (k^i) (n^i),
    mul_assoc _ (n^i), ←mul_assoc (n^i), ←mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]

section

variable [Zoom] {t : Test} {x : GermVar → K} {xr : Hy (GermVar → ℝ)}
  {k c : K} {kr cr : Hy ℝ}

lemma encode (hx : ∀ i, Reads (x i) (xr i)) (hk : Reads k kr) (hc : Reads c cr)
    (nz : k ≠ 0)
    (h : ∀ n : K, n ≠ 0 → IntK n → c < |(test t x).eval (k*n)|) :
    Ev (Passed t xr kr cr) := by
  apply ev_forall.mpr
  intro n
  apply ev_imp.mpr
  intro hn
  have hm : Moderate ((n : ℝ)⁻¹) := by
    apply moderate_iff.mpr
    refine ⟨0, ?_⟩
    filter_upwards [hn] with i hi
    rw [stepR_zero, abs_inv]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs hi
  obtain ⟨v, hv⟩ := hm.exists_value
  by_cases hv' : v ≠ 0
  · have hn' : Reads v⁻¹ (fun [i : UIdx] => (n : ℝ)) := by simpa only [inv_inv] using hv.inv hv'
    exact (hc.ev_lt (reads_test hx (hk.mul hn')).abs
      (h _ (inv_ne_zero hv') ⟨n, hn'⟩)).mono le_of_lt
  obtain rfl := not_not.mp hv'
  let d := t.poly.natDegree
  have lim : Reads (k^d) ((test t xr).eval (kr*n) * (n : ℝ)⁻¹ ^ d) := by
    have eq :
        k^d = ∑ i ∈ Finset.range (d+1), (test t x).coeff i * k^i * 0 ^ (d - i) := by
      rw [Finset.sum_eq_single d]
      · have e := (test_monic t x).coeff_natDegree
        rw [test_deg] at e
        rw [e, Nat.sub_self, pow_zero, mul_one, one_mul]
      · intro i hi ne
        rw [zero_pow (Nat.sub_pos_of_lt ((Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hi)).lt_of_ne ne)).ne', mul_zero]
      · simp
    rw [eq]
    have r :
        Reads (∑ i ∈ Finset.range (d+1), (test t x).coeff i * k^i * 0 ^ (d - i))
          (∑ i ∈ Finset.range (d+1), (test t xr).coeff i * kr^i * (n : ℝ)⁻¹ ^ (d - i)) :=
      .sum fun i _ => ((reads_coeff hx i).mul (hk.pow i)).mul (hv.pow _)
    refine r.congr ?_
    filter_upwards [hn] with i hi
    simpa only [test_deg] using (compactify (test t xr) kr
      (Int.cast_ne_zero.mpr hi)).symm
  have e : c * |(0 : K)^d| < |k^d| := by
    by_cases h0 : d = 0
    · have h1 : test t x = 1 :=
        (test_monic t x).natDegree_eq_zero.mp ((test_deg t x).trans h0)
      simpa [h1, h0] using h 1 one_ne_zero IntK.one
    rw [zero_pow h0, abs_zero, mul_zero]
    exact abs_pos.mpr (pow_ne_zero _ nz)
  filter_upwards [(hc.mul (hv.pow d).abs).ev_lt lim.abs e] with i hi
  rw [abs_mul] at hi
  by_contra h'
  exact hi.not_ge (mul_le_mul_of_nonneg_right (le_of_not_ge h') (abs_nonneg _))

lemma decode (hx : ∀ i, Reads (x i) (xr i)) (hk : Reads k kr) (hc : Reads c cr)
    (h : Ev (Passed t xr kr cr)) (n : K) (nz : n ≠ 0) (hi : IntK n) :
    c ≤ |(test t x).eval (k*n)| := by
  obtain ⟨n, hn⟩ := hi
  apply hc.le (reads_test hx (hk.mul hn)).abs
  have h' : Ev (n ≠ 0) := by
    apply ev_not.mpr
    intro hh
    exact nz (hn.eq_int_iff (.intCast 0) |>.mpr hh |>.trans (Int.cast_zero))
  exact (h.and h').mono fun h => h.1 _ h.2

end

/-! ## The whole battery -/

structure Record (R : Type) where
  germ : GermVar → R
  spacing : R

namespace Record

section
variable [Zoom]

def probe (p : Record K) (t : Test) : Probe :=
  ⟨test t p.germ, p.spacing⟩

def Link (p : Record K) (r : Hy (Record ℝ)) : Prop :=
  (∀ i, Reads (p.germ i) (r.germ i)) ∧ Reads p.spacing r.spacing

end

variable [Request] [Design] [Battery]

def Pass (r : Record ℝ) (c : ℝ) : Prop :=
  ∀ t ∈ Battery.tests, Passed t r.germ r.spacing c

section
variable [Zoom]

lemma of_pass {p : Record K} {r : Hy (Record ℝ)} (link : p.Link r)
    {c : K} {cr : Hy ℝ} (hc : Reads c cr)
    (pass : Ev (r.Pass cr)) (t : Test) (ht : t ∈ Battery.tests)
    (n : K) (hn : n ≠ 0) (hi : IntK n) :
    c ≤ |t.value p.germ (p.spacing*n)| := by
  rw [←test_value]
  exact decode link.1 link.2 hc (pass.mono fun h => h _ ht) _ hn hi

end

variable [Block]

structure Budget (p : Record K) : Prop where
  germ (i : GermVar) (hi : depth i ≤ s 210) : Price (-(s 452 : ℝ)) (p.germ i)
  freq : Price (-(s 402 : ℝ)) p.spacing
  low : Low (s 402) p.spacing

structure Safe (p : Record K) (b : ℝ) : Prop where
  budget : Budget p
  tests : ∀ t ∈ Battery.tests, (p.probe t).Safe b

variable {p : Record K} {b : ℝ}

lemma Safe.mono (safe : Safe p b) {d : ℝ} (h : b ≤ d) : Safe p d :=
  ⟨safe.budget, fun t ht n hn hi => (safe.tests t ht n hn hi).mono h⟩

lemma Safe.passes (safe : Safe p b) {r : Hy (Record ℝ)} (link : p.Link r)
    {c : K} {cr : Hy ℝ} (hc : Reads c cr) (tiny : High b c) :
    Ev (r.Pass cr) := by
  -- finite list
  have h : ∀ t ∈ Battery.tests,
      Ev (Passed t r.germ r.spacing cr) := by
    intro t ht
    apply encode link.1 link.2 hc (by zprice [safe.budget.low])
    intro n hn hi
    have l := safe.tests t ht n hn hi
    change Low b ((test t p.germ).eval (p.spacing*n)) at l
    zprice +sign [l, tiny]
  exact (eventually_all_finite (List.finite_toSet Battery.tests)).mpr h

variable [Badge]

lemma Budget.cost (h : Budget p) {t : Test} (ht : t ∈ Battery.tests) :
    Probe.Cost (p.probe t) where
  monic := test_monic _ _
  deg := (test_deg t p.germ).trans_le (Badge.lean t ht).1
  coeff i := ((Badge.lean t ht).coeff (by price []) h.germ i).mono (by price [])
  price := h.freq
  low := h.low

/-- Disk: wide spacing. -/
lemma sparse (hg : ∀ i, depth i ≤ s 210 → Price (-(s 290 : ℝ)) (p.germ i))
    (price : Price (-(s 402 : ℝ)) p.spacing) (wide : Low (-(s 399 : ℝ)) p.spacing) :
    p.Safe 0 where
  budget :=
    ⟨fun i hi => (hg i hi).mono (by price []), price, wide.mono (by price [])⟩
  tests t ht n hn hi :=
    outside (test_monic _ _) (by price []) ((Badge.lean t ht).coeff (by price []) hg)
      (p.spacing * n) (by zprice [integer_low hi hn, wide])

/-- Stability of the test band. -/
lemma Safe.slide (safe : Safe p b) (hb : 0 ≤ b) (q : Record K)
    (hg : ∀ i, depth i ≤ s 210 → Price (b + s 500) (p.germ i - q.germ i))
    (hd : Price (b + s 500) (p.spacing - q.spacing)) :
    q.Safe b := by
  have hq : Budget q :=
    ⟨fun i hi => by zprice [safe.budget.germ i hi, hg i hi, hb],
      by zprice [safe.budget.freq, hd, hb],
      by zprice [safe.budget.low, hd, hb]⟩
  refine ⟨hq, fun t ht => (hq.cost ht).safe hb ?_⟩
  intro n hn hi hf
  suffices High b ((p.probe t).signal n - (q.probe t).signal n) by
    zprice [this, safe.tests t ht n hn hi]
  have spacing : Twin (b + s 500) (-(s 402 : ℝ)) p.spacing q.spacing :=
    ⟨safe.budget.freq, hq.freq, hd.mono (by price [])⟩
  simp only [probe, Probe.signal, eval_eq_sum_range, test_deg, ←Finset.sum_sub_distrib]
  apply High.sum
  intro i hi
  rw [test_coeff, test_coeff]
  have h := ((Badge.lean t ht).2 i p.germ q.germ).2
    (b + s 500) (s 452) (by price [])
    (fun j hj => ⟨safe.budget.germ j hj, hq.germ j hj, (hg j hj).mono (by price [])⟩)
  have near := (h.mul ((spacing.mul (.refl hf)).pow i)).near
  apply near.high
  price [Finset.mem_range.mp hi, (Badge.lean t ht).1]

variable {α : Type*}

lemma sweep (h : Budget p) (q : α → Record K)
    (same : ∀ i j, depth j ≤ s 210 → (q i).germ j = p.germ j)
    (u : α → K) (tiny : ∀ i, Price (s 500) (u i - 1))
    (spacing : ∀ i, (q i).spacing = p.spacing * u i)
    {w : ℝ} (hw : 0 ≤ w) (hb : s 210 * ((s 402 : ℝ) + w) ≤ b)
    (sep : ∀ i j, i ≠ j → Low w (u i - u j)) :
    ∀ᶠ i in cofinite, (q i).Safe b := by
  have e := (eventually_all_finite (List.finite_toSet Battery.tests)).mpr
    fun t ht => Probe.sweep (h.cost ht) u tiny hw hb sep
  refine e.mono fun i hi => ⟨?_, fun t ht => ?_⟩
  · refine ⟨fun j hj => (same i j hj).symm ▸ h.germ j hj, ?_, ?_⟩
    · rw [spacing]; zprice [tiny i, h.freq]
    · rw [spacing]; zprice [tiny i, h.low]
  · have d : (q i).probe t = (p.probe t).tune (u i) := by
      have hc := (Badge.lean t ht).congr (same i)
      simp only [probe, Probe.tune, hc, spacing]
    rw [d]
    exact hi t ht

lemma turn [ArcTheory] (P : K → Record K)
    (cost : ∀ t ∈ disc (s 299) (0 : K), Budget (P t))
    (germ : ∀ i, Hol (fun t => (P t).germ i) (disc (s 299) (0 : K)))
    (spacing : Hol (fun t => (P t).spacing) (disc (s 299) (0 : K)))
    (equator : (P 0).Safe (s 576)) (z : α → K)
    {c : K} (size : Price (s 399) c)
    (near : ∀ i, Price (s 520) (z i - c))
    (sep : ∀ i j, i ≠ j → Low (s 520) (z i - z j)) :
    ∀ᶠ i in cofinite, (P (z i)).Safe (s 577) := by
  have e := (eventually_all_finite (List.finite_toSet Battery.tests)).mpr
    fun t ht => Probe.turn (fun k => (P k).probe t) (fun k hk => (cost k hk).cost ht)
      (fun _ _ _ ha hd =>
        arc_test (fun i => germ i ha hd) ((spacing ha hd).mul (.const _)))
      (equator.tests t ht) z size near sep
  exact e.mono fun i hi => ⟨cost _ (by zprice [near i, size]), hi⟩

end Record

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
