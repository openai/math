module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Price bounds on finite jets

Pointwise through-order price bounds. The `s` argument is the gain per
derivative; often negative. One can think of it as minus a width, although
the actual analytic width may be considerably thinner. Composition only
requires a centered estimate for the inner function.

These estimates are particularly convenient for through-order asymptotic
flatness, where we charge radial powers for derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
@[expose] public section

open Filter

variable [Zoom]

/-- A through-order-`k` price bound on the jet.
* `s`: price gain per derivative.
* `p`: price at order 0.

Includes regularity `HolAt`. -/
structure SafeJet {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    (k : ℕ) (s p : ℝ) (f : A → B) (x : A) : Prop where
  hol : HolAt f x
  bound (n) : n ≤ k → ∀ v, Price 0 v → Price (p + n*s) (iterZ n f x v)

namespace SafeJet

variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {x : A} {f g : A → B} {k j n : ℕ} {s s' p q r : ℝ}

section
omit [Cart A] [Cart B]

lemma order (h : SafeJet k s p f x) (hj : j ≤ k) : SafeJet j s p f x :=
  ⟨h.hol, fun n hn => h.bound n (hn.trans hj)⟩

lemma cut (h : SafeJet (k+1) s p f x) : SafeJet k s p f x :=
  h.order (Nat.le_succ k)

lemma weaken (h : SafeJet k s p f x)
    (h' : ∀ n : ℕ, n ≤ k → q + n*s' ≤ p + n*s) : SafeJet k s' q f x :=
  ⟨h.hol, fun n hn v hv => (h.bound n hn v hv).mono (h' n hn)⟩

lemma mono (h : SafeJet k s p f x) (hq : q ≤ p) : SafeJet k s q f x :=
  h.weaken fun _ _ => add_le_add_left hq _

lemma weaken_step (h : SafeJet k s p f x) (hs : s' ≤ s) : SafeJet k s' p f x :=
  h.weaken fun _ _ => add_le_add_right (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) _

end

omit [Cart B] in
lemma val (h : SafeJet k s p f x) : Price p (f x) := by
  simpa using h.bound 0 (Nat.zero_le _) 0 .zero

omit [Cart A] [Cart B] in
lemma of_val (hf : HolAt f x) (h : Price p (f x)) : SafeJet 0 s p f x := by
  refine ⟨hf, fun n hn v _ => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hn
  simpa using h

lemma congr (h : SafeJet k s p f x) (e : f =ᶠ[nhdsZ x] g) : SafeJet k s p g x := by
  refine ⟨h.hol.congr e, fun n hn v hv => ?_⟩
  rw [← iterZ_congr e n v]
  exact h.bound n hn v hv

omit [Cart A] in
lemma const {b : B} (h : Price p b) : SafeJet k s p (fun _ => b) x := by
  refine ⟨HolAt.const _, fun n _ v _ => ?_⟩
  cases n with
  | zero => simpa using h
  | succ n => rw [iterZ_const_succ]; exact Price.zero

omit [Cart A] in
lemma zero : SafeJet k s p (fun _ => (0 : B)) x :=
  const Price.zero

/-! ### Recursive criterion -/

omit [Cart A] [Cart B] in
lemma succ (hf : HolAt f x) (h : Price p (f x))
    (hd : ∀ v : A, Price 0 v → SafeJet k s (p + s) (fun y => difZ f y v) x) :
    SafeJet (k+1) s p f x := by
  refine ⟨hf, fun n hn v hv => ?_⟩
  cases n with
  | zero => simpa using h
  | succ n =>
    rw [iterZ_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * s), ← add_assoc]
    exact (hd _ (hv.apply _)).bound n (Nat.succ_le_succ_iff.mp hn) _ (fun i => hv.apply _)

variable [ArcTheory]

lemma dif0 (h : SafeJet (k+1) s p f x) {v} (hv : Price 0 v) :
    SafeJet k s (p + s) (fun y => difZ f y v) x := by
  refine ⟨h.hol.holAt_difZ_const v, fun n hn w hw => ?_⟩
  have hh : Price 0 (Fin.snoc (α := fun _ => A) w v) := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hv
    | cast i => simpa using hw.apply i
  have b := h.bound _ (Nat.succ_le_succ hn) _ hh
  rw [iterZ_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * s), ← add_assoc] at b
  simpa only [Fin.snoc_last, Fin.snoc_castSucc] using b

lemma of_disc (hf : Hol f (disc r x)) (h : ∀ y ∈ disc r x, Price p (f y)) :
    SafeJet k (-r) p f x := by
  refine ⟨hf.at_disc mem_disc_self, fun n _ v hv => ?_⟩
  simpa only [zero_sub] using hf.price_iterZ_disc' h mem_disc_self n hv

/-! ### Linear arithmetic -/

lemma neg (h : SafeJet k s p f x) : SafeJet k s p (fun y => -f y) x := by
  refine ⟨h.hol.neg, fun n hn v hv => ?_⟩
  rw [h.hol.iterZ_neg]
  exact (h.bound n hn v hv).neg

lemma add (h : SafeJet k s p f x) (g' : SafeJet k s p g x) :
    SafeJet k s p (fun y => f y + g y) x := by
  refine ⟨h.hol.add g'.hol, fun n hn v hv => ?_⟩
  rw [h.hol.iterZ_add g'.hol]
  exact (h.bound n hn v hv).add (g'.bound n hn v hv)

lemma sub (h : SafeJet k s p f x) (g' : SafeJet k s p g x) :
    SafeJet k s p (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using h.add g'.neg

lemma center (h : SafeJet k s p f x) :
    SafeJet k s p (fun y => f y - f x) x :=
  h.sub (.const h.val)

lemma sum {ι : Type*} {t : Finset ι} {f : A → ι → B}
    (h : ∀ i ∈ t, SafeJet k s p (fun y => f y i) x) :
    SafeJet k s p (fun y => ∑ i ∈ t, f y i) x := by
  have a := fun i hi => (h i hi).hol
  refine ⟨HolAt.sum a, fun n hn v hv => ?_⟩
  rw [HolAt.iterZ_sum a]
  exact Price.sum fun i hi => (h i hi).bound n hn v hv

lemma linear (h : SafeJet k s p f x) (L : B →ₗ[K] C)
    (hl : ∀ ⦃b⦄, Price 0 b → Price 0 (L b)) :
    SafeJet k s p (fun y => L (f y)) x := by
  have t {b} {a : ℝ} (hb : Price a b) : Price a (L b) := by
    have c := (Price.mon (-a)).smul hb
    rw [neg_add_cancel] at c
    have d := (Price.mon a).smul (hl c)
    rwa [map_smul, add_zero, mon_neg, smul_inv_smul₀ (mon_pos _).ne'] at d
  refine ⟨h.hol.linear L, fun n hn v hv => ?_⟩
  rw [h.hol.iterZ_linear]
  exact t (h.bound n hn v hv)

lemma pair {g : A → C} (h : SafeJet k s p f x) (g' : SafeJet k s p g x) :
    SafeJet k s p (fun y => (f y, g y)) x := by
  refine ⟨h.hol.pair g'.hol, fun n hn v hv => ?_⟩
  rw [h.hol.iterZ_pair g'.hol]
  exact ⟨h.bound n hn v hv, g'.bound n hn v hv⟩

lemma fst {f : A → B × C} (h : SafeJet k s p f x) :
    SafeJet k s p (fun y => (f y).1) x :=
  h.linear (LinearMap.fst ..) (fun _ hp => hp.1)

lemma snd {f : A → B × C} (h : SafeJet k s p f x) :
    SafeJet k s p (fun y => (f y).2) x :=
  h.linear (LinearMap.snd ..) (fun _ hp => hp.2)

section

variable {ι : Type} [Finite ι] {E : ι → Type}
  [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Prices (E i)]
  [∀ i, Arcs (E i)] [∀ i, Cart (E i)] {f : A → ∀ i, E i}

lemma apply (h : SafeJet k s p f x) (i : ι) :
    SafeJet k s p (fun y => f y i) x :=
  h.linear (LinearMap.proj i) (fun _ hp => hp i)

lemma pi (h : ∀ i, SafeJet k s p (fun y => f y i) x) : SafeJet k s p f x := by
  have g : HolAt f x := holAt_pi_iff.mpr fun i => (h i).hol
  refine ⟨g, fun n hn v hv i => ?_⟩
  rw [← g.iterZ_apply]
  exact (h i).bound n hn v hv

end

lemma coord (h : SafeJet k s p f x) (i : Cart.Index B) :
    SafeJet k s p (fun y => Cart.coord (f y) i) x :=
  (h.linear Cart.coord.toLinearMap (fun _ hp => Cart.price_coord.mpr hp)).apply i

/-! ### Products -/

lemma bilinear {g : A → C} (h : SafeJet k s q g x) (hf : SafeJet k s p f x)
    {D : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
    (L : C →ₗ[K] B →ₗ[K] D)
    (hl : ∀ ⦃p q c b⦄, Price p c → Price q b → Price (p+q) (L c b)) :
    SafeJet k s (q+p) (fun y => L (g y) (f y)) x := by
  induction k generalizing p q f g with
  | zero => exact of_val (h.hol.bilinear hf.hol L) (hl h.val hf.val)
  | succ k ih =>
    refine succ (h.hol.bilinear hf.hol L) (hl h.val hf.val) fun v d => ?_
    have a := ih (h.dif0 d) hf.cut
    have b := ih h.cut (hf.dif0 d)
    rw [add_right_comm q] at a
    rw [← add_assoc] at b
    apply (a.add b).congr
    filter_upwards [h.hol.eventually, hf.hol.eventually] with _ hg hf
    exact (hg.difZ_bilinear hf L v).symm

lemma smul {R : Type} [Ring R] [Module K R] [Prices R] [Arcs R] [Cart R]
    [Module R B] [IsScalarTower K R B] [SMulCommClass K R B] [PriceSMul R B]
    {g : A → R} (h : SafeJet k s q g x) (hf : SafeJet k s p f x) :
    SafeJet k s (q+p) (fun y => g y • f y) x :=
  h.bilinear hf (LinearMap.mk₂ K (fun (a : R) (b : B) => a • b)
    add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)) (fun _ _ _ _ => Price.smul)

section
variable {R : Type} [Ring R] [Module K R] [Prices R] [Arcs R] [Cart R]
  [IsScalarTower K R R] [SMulCommClass K R R] [PriceMul R]
  {f g : A → R}

lemma mul (h : SafeJet k s p f x) (hg : SafeJet k s q g x) :
    SafeJet k s (p+q) (fun y => f y * g y) x :=
  h.smul hg

lemma pow [PriceOne R] (h : SafeJet k s p f x) (n : ℕ) :
    SafeJet k s (n*p) (fun y => f y ^ n) x := by
  induction n with
  | zero => simpa using (const Price.one : SafeJet k s 0 (fun _ => (1 : R)) x)
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul h

end

lemma prod {R : Type} [CommRing R] [Module K R] [Prices R] [Arcs R] [Cart R]
    [IsScalarTower K R R] [PriceMul R] [PriceOne R]
    {ι : Type*} {t : Finset ι} {f : A → ι → R} {p : ι → ℝ}
    (h : ∀ i ∈ t, SafeJet k s (p i) (fun y => f y i) x) :
    SafeJet k s (∑ i ∈ t, p i) (fun y => ∏ i ∈ t, f y i) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact const Price.one
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Differential and composition -/

/-- The price estimate for the differential can be used with parameters,
once checked for constant cost-zero directions. -/
lemma dif_of_const {u : A → B} {g : B → C}
    (hh : ∀ᶠ y in nhdsZ x, HolAt g (f y))
    (hu : SafeJet k s q u x)
    (h : ∀ v, Price 0 v → SafeJet k s p (fun y => difZ g (f y) v) x) :
    SafeJet k s (p+q) (fun y => difZ g (f y) (u y)) x := by
  classical
  let := Fintype.ofFinite (Cart.Index B)
  rw [add_comm]
  have a : SafeJet k s (q+p)
      (fun y => ∑ i, Cart.coord (u y) i • difZ g (f y) (Cart.unit i)) x :=
    sum (fun i _ => (hu.coord i).smul (h _ (Cart.price_unit i)))
  apply a.congr
  filter_upwards [hh] with y hy
  simp only [← hy.difZ_dir_smul, ← hy.difZ_dir_sum, Cart.sum_coord]

lemma dif_apply {u : A → A}
    (h : SafeJet (k+1) s p f x) (hu : SafeJet k s q u x) :
    SafeJet k s (p+s+q) (fun y => difZ f y (u y)) x :=
  dif_of_const h.hol.eventually hu (fun _ => h.dif0)

lemma dif (h : SafeJet (k+1) s p f x) {v} (hv : Price q v) :
    SafeJet k s (p+s+q) (fun y => difZ f y v) x :=
  h.dif_apply (.const hv)

omit [Cart A] [ArcTheory] in
lemma hol_of_center {b : B} (h : SafeJet k s p (fun y => f y - b) x) : HolAt f x := by
  simpa only [sub_add_cancel] using h.hol.add (.const b)

lemma dif_of_center {b : B} (h : SafeJet (k+1) s p (fun y => f y - b) x) {v} (hv : Price 0 v) :
    SafeJet k s (p+s) (fun y => difZ f y v) x := by
  apply (h.dif0 hv).congr
  filter_upwards [(hol_of_center h).eventually] with y hy
  rw [hy.difZ_sub (HolAt.const _), difZ_const, sub_zero]

/-- Composition. Example: if the outer jet has a width price `r` (thus
gain `-r`), an inner jet centered at the value can have arbitrary gain `s`
and should have amplitude price `r`. -/
lemma comp_center {g : B → C} {b : B} (h : SafeJet k (-r) p g (f x))
    (hf : SafeJet k s r (fun y => f y - b) x) :
    SafeJet k s p (fun y => g (f y)) x := by
  have hf' := hol_of_center hf
  induction k generalizing g p with
  | zero => exact of_val (h.hol.comp hf') h.val
  | succ k ih =>
    refine succ (h.hol.comp hf') h.val fun v hv => ?_
    have t : ∀ᶠ y in nhdsZ x, HolAt g (f y) :=
      hf'.contAtZ.tendsto.eventually h.hol.eventually
    have c := dif_of_const t (dif_of_center hf hv)
      (fun _ d => ih (h.dif0 d) hf.cut)
    rw [← add_assoc, neg_add_cancel_right] at c
    apply c.congr
    filter_upwards [hf'.eventually, t] with y fy gy
    exact (gy.difZ_comp fy v).symm

lemma comp {g : B → C} (h : SafeJet k (-r) p g (f x)) (hf : SafeJet k s r f x) :
    SafeJet k s p (fun y => g (f y)) x :=
  comp_center h hf.center

lemma comp' {g : B → C} (h : SafeJet k r p g (f x)) (hf : SafeJet k s q f x) (hq : -q ≤ r) :
    SafeJet k s p (fun y => g (f y)) x :=
  (h.weaken_step hq).comp hf

/-! ### Higher derivatives -/

lemma of_unit (hf : HolAt f x)
    (h : ∀ n ≤ k, ∀ j : Fin n → Cart.Index A,
      Price (p+n*s) (iterZ n f x (fun i => Cart.unit (j i)))) :
    SafeJet k s p f x := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  refine ⟨hf, fun n hn v hv => ?_⟩
  rw [hf.iterZ_coord]
  refine Price.sum (fun j _ => ?_)
  have b : Price 0 (∏ i, Cart.coord (v i) (j i)) := by
    simpa only [Finset.sum_const_zero] using Price.prod (s := Finset.univ)
      (fun i _ => Cart.price_iff.mp (hv.apply i) (j i))
  simpa only [zero_add] using b.smul (h n hn j)

lemma iter_const (h : SafeJet (k+n) s p f x) {v : Fin n → A} (hv : Price 0 v) :
    SafeJet k s (p + n*s) (fun y => iterZ n f y v) x := by
  induction n generalizing k with
  | zero => simpa using h
  | succ n ih =>
    simp only [iterZ_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    rw [show k + (n+1) = (k+1)+n by omega] at h
    have b : Price 0 (fun i : Fin n => v i.succ) := fun i => hv.apply _
    exact (ih h b).dif0 (hv.apply 0)

lemma iter_apply (h : SafeJet (k+n) s p f x)
    {v : A → Fin n → A} {q : Fin n → ℝ}
    (hv : ∀ i, SafeJet k s (q i) (fun y => v y i) x) :
    SafeJet k s (p + n*s + ∑ i, q i) (fun y => iterZ n f y (v y)) x := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  rw [add_comm]
  have g : SafeJet k s ((∑ i, q i) + (p + n*s)) (fun y =>
      ∑ j : Fin n → Cart.Index A,
        (∏ i, Cart.coord (v y i) (j i)) • iterZ n f y (fun i => Cart.unit (j i))) x := by
    refine sum fun j _ => smul (prod fun i _ => (hv i).coord (j i))
      (h.iter_const (fun i => Cart.price_unit _))
  exact g.congr (h.hol.eventually.mono fun _ hy => (hy.iterZ_coord _).symm)

lemma iter_price (h : SafeJet k s p f x) (hn : n ≤ k) {v : Fin n → A} {q : Fin n → ℝ}
    (hv : ∀ i, Price (q i) (v i)) :
    Price (p + n*s + ∑ i, q i) (iterZ n f x v) :=
  ((h.order (show 0 + n ≤ k by simpa)).iter_apply (v := fun _ => v)
    (fun i => const (hv i))).val

/-! ### Elementary functions -/

lemma post (h : SafeJet k s p f x) {g : B → C}
    (ga : Hol g (disc p (f x))) (gp : ∀ y ∈ disc p (f x), Price q (g y)) :
    SafeJet k s q (fun y => g (f y)) x :=
  (of_disc ga gp).comp h

section
variable {R : Type} [Field R] [Module K R] [Prices R] [Arcs R] [Cart R]
  [IsScalarTower K R R] [PriceMul R] [PriceOne R] [PriceInv R] {f g : A → R}

lemma inv (h : SafeJet k s p f x) (d : Low p (f x)) :
    SafeJet k s (-p) (fun y => (f y)⁻¹) x := by
  have e : ExactPrice p (f x) := ⟨h.val, d⟩
  have a (y) (hy : y ∈ disc p (f x)) : ExactPrice p y := by
    simpa only [add_sub_cancel] using e.add (mem_disc.mp hy)
  exact h.post (Hol.id.inv a) (fun y hy => (a y hy).low.inv)

lemma div (h : SafeJet k s p f x) (g' : SafeJet k s q g x) (d : Low q (g x)) :
    SafeJet k s (p-q) (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using h.mul (g'.inv d)

end

section
variable [ElemTheory] {f : A → K}

lemma sqrt (h : SafeJet k s p f x) (d : Low p (f x)) :
    SafeJet k s (p/2) (fun y => (f y).sqrt) x := by
  refine h.post (hol_sqrt d) (fun _ hy => Price.sqrt ?_)
  simpa using (mem_disc.mp hy).price.add h.val

lemma log (h : SafeJet k s p f x) (d : Low p (f x)) :
    SafeJet k s 0 (fun y => (f y).log) x :=
  h.post (hol_log d) fun _ _ => Price.log _

lemma sin (h : SafeJet k s 0 f x) :
    SafeJet k s 0 (fun y => (f y).sin) x :=
  h.post (hol_sin _) fun _ _ => Price.sin _

lemma cos (h : SafeJet k s 0 f x) :
    SafeJet k s 0 (fun y => (f y).cos) x :=
  h.post (hol_cos _) fun _ _ => Price.cos _

lemma smoothTransition (h : SafeJet k s 0 f x) :
    SafeJet k s 0 (fun y => (f y).smoothTransition) x :=
  h.post (hol_smoothTransition _) fun _ _ => Price.smoothTransition _

end

/-! ### Matrices -/

open scoped Matrix

section
variable {ι κ : Type} [Finite ι] [Finite κ]
  {f : A → Matrix ι κ B}

lemma matrix (h : ∀ i j, SafeJet k s p (fun y => f y i j) x) :
    SafeJet k s p f x :=
  pi fun i => pi (h i)

lemma entry (h : SafeJet k s p f x) (i) (j) :
    SafeJet k s p (fun y => f y i j) x :=
  (SafeJet.apply h i).apply j

lemma transpose (h : SafeJet k s p f x) :
    SafeJet k s p (fun y => (f y)ᵀ) x :=
  matrix fun i j => h.entry j i

end

section
variable {R : Type} [Ring R] [Module K R] [Prices R] [Arcs R] [Cart R]
  [IsScalarTower K R R] [SMulCommClass K R R] [PriceMul R]
  {ι κ ι' : Type} [Finite ι] [Fintype κ] [Finite ι'] {f : A → Matrix ι κ R}

lemma matrix_mul {g : A → Matrix κ ι' R} (h : SafeJet k s p f x) (g' : SafeJet k s q g x) :
    SafeJet k s (p+q) (fun y => f y * g y) x := by
  refine matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact sum fun k _ => (h.entry i k).mul (g'.entry k j)

lemma mulVec {v : A → κ → R} (h : SafeJet k s p f x) (hv : SafeJet k s q v x) :
    SafeJet k s (p+q) (fun y => f y *ᵥ v y) x :=
  pi fun i => sum fun j _ => (h.entry i j).mul (hv.apply j)

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {R : Type} [CommRing R] [Module K R] [Prices R] [Arcs R] [Cart R]
  [IsScalarTower K R R] [PriceMul R] [PriceOne R]
  {f : A → Matrix ι ι R}

lemma det_rows {w : ι → ℝ}
    (h : ∀ i j, SafeJet k s (w i) (fun y => f y i j) x) :
    SafeJet k s (∑ i, w i) (fun y => (f y).det) x := by
  simp only [← Matrix.det_transpose (f _), Matrix.det_apply', Matrix.transpose_apply]
  refine sum fun σ _ => ?_
  rw [← zero_add (∑ i, w i)]
  exact (const (Price.intCast _)).mul (prod fun i _ => h i (σ i))

lemma det (h : SafeJet k s p f x) :
    SafeJet k s (Fintype.card ι * p) (fun y => (f y).det) x := by
  simpa using det_rows (w := fun _ => p) h.entry

lemma adjugate (h : SafeJet k s p f x) :
    SafeJet k s (Fintype.card ι * p - p) (fun y => (f y).adjugate) x := by
  refine matrix fun i j => ?_
  have e : Fintype.card ι * p - p = ∑ a, (p - if a = j then p else 0) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  simp only [Matrix.adjugate_apply]
  refine det_rows fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases e : a = j
  · simp only [ite_eq_left e, sub_self, Pi.single_apply]
    apply const
    split
    · exact Price.one
    · exact Price.zero
  · simpa only [ite_eq_right e, sub_zero] using h.entry a b

end

variable {R : Type} [Field R] [Module K R] [Prices R] [Arcs R] [Cart R]
  [IsScalarTower K R R] [PriceMul R] [PriceOne R] [PriceInv R]
  {f : A → Matrix ι ι R}

lemma matrix_inv (h : SafeJet k s p f x) (d : Low (Fintype.card ι * p) (f x).det) :
    SafeJet k s (-p) (fun y => (f y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  simpa only [← add_sub_assoc, neg_add_cancel, zero_sub] using
    (h.det.inv d).smul h.adjugate

lemma matrix_inv_zero (h : SafeJet k s 0 f x) (d : Low 0 (f x).det) :
    SafeJet k s 0 (fun y => (f y)⁻¹) x := by
  simpa using h.matrix_inv (by simpa)

end

/-! ### Equipping and increasing the order -/

/-- Centered identity. -/
lemma id_center : SafeJet k s (-s) (fun y => y - x) x := by
  have a : ∀ y ∈ disc (-s) x, Price (-s) (y - x) := fun _ hy => (mem_disc.mp hy).price
  simpa only [neg_neg] using (of_disc (k := k) (Hol.id.sub (Hol.const _)) a)

lemma id (h : Price (-s) x) : SafeJet k s (-s) (fun y => y) x := by
  simpa using (id_center (k := k) (x := x)).add (const h)

lemma bump (hf : Hol f (disc r x)) (h : ∀ y ∈ disc r x, SafeJet k s p f y)
    (hr : 0 ≤ s+r) :
    SafeJet (k+1) s (p - (s+r)) f x := by
  have b := h _ mem_disc_self
  refine ⟨b.hol, fun n hn v hv => ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl|hn
  · rw [iterZ_succ]
    have a := hf.hol_iterZ_const (.disc ..) k (fun i => v i.succ)
    have b := a.price_difZ_disc (fun y hy => (h y hy).bound k le_rfl _
      (fun i => hv.apply i.succ)) mem_disc_self (hv.apply 0)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ s]
    rw [add_zero] at b
    rw [show p - (s+r) + (s + k*s) = p + k*s - r by abel]
    exact b
  · exact (b.mono (sub_le_self _ hr)).bound n (Nat.lt_succ_iff.mp hn) v hv

/-- Given `k` for free, each further derivative costs the slack between
our desired gain per derivative and the negative width. -/
lemma more (hf : Hol f (disc r x)) (h : ∀ y ∈ disc r x, SafeJet k s p f y)
    (hr : 0 ≤ s+r) (n : ℕ) :
    SafeJet (k+n) s (p - n*(s+r)) f x := by
  induction n generalizing x with
  | zero => simpa using h _ mem_disc_self
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact bump hf (fun y hy => ih (hf.center hy) (fun _ hz => h _ (disc_subset hy hz))) hr

end SafeJet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
