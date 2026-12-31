module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipPoisson
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Reed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2.CommonEmptyPeterKRev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegKEll

/-!
# Poisson solution in indicial fields

Proof of PoissonTheory.

* Polar Laplacian identities by direct calculations, also covariance
  under orthogonal changes.
* The coefficient sequence of a Note: iterate E−k (shifted Euler)
  and restrict to unit sphere. These are log Taylor derivatives.
  This sets up an equivalence with rapidly decaying sequences on the
  sphere; it also works for families.
* Laplace becomes a triangular operator on sequences. Use the angular
  resolvent to put the recursion in strictly triangular form, even
  on the resonant modes (which allow one free term; set to zero).
* Solve, including estimates and parameter dependence, by iteration.
  For LiftsOn in parameters, we use that the decay rate of the input
  sequences can locally be bounded (in the sense of DetectOn); this
  rate propagates and controls the iteration-to-limit error.
* Return to Notes for the classification of harmonics, solution,
  naturality. Preservation of arcs works by bounded linearity.

Also the elliptic jet gain `NoteElliptic`, independent of the solve.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Harmonics

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

open Cal (D)
open Filter

section

variable [Zoom]

lemma price_ifac (j : ℕ) : Price 0 (j.factorial : K)⁻¹ :=
  Price.one.of_le (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast j.factorial_pos))

/-! ### Pointwise Laplace calculus -/

variable {E F : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  {x : KV 4} {f g : KV 4 → E} {p q : ℝ} {k : ℤ}

omit [Cart E] in
lemma lap_apply (f : KV 4 → E) (x : KV 4) : lap f x = ∑ i : Fin 3, D i.succ (D i.succ f) x :=
  Finset.sum_apply ..

lemma Deq (h : f =ᶠ[nhdsZ x] g) (i) : D i f x = D i g x :=
  difZ_congr h _

lemma Deq' (h : f =ᶠ[nhdsZ x] g) (i) : D i f =ᶠ[nhdsZ x] D i g :=
  (eventually_eventually_nhdsZ h).mono fun _ hy => Deq hy _

lemma lap_congr (h : f =ᶠ[nhdsZ x] g) : lap f x = lap g x := by
  rw [lap_apply, lap_apply]
  exact Finset.sum_congr rfl fun _ _ => Deq (Deq' h _) _

variable [ArcTheory]

lemma holD (h : HolAt f x) (i) : HolAt (D i f) x :=
  h.holAt_difZ_const _

lemma Dsub (h : HolAt f x) (g' : HolAt g x) (i) :
    D i (fun y => f y - g y) x = D i f x - D i g x :=
  h.difZ_sub g' _

lemma Dlin (h : HolAt f x) (L : E →ₗ[K] F) (i) :
    D i (fun y => L (f y)) x = L (D i f x) :=
  h.difZ_linear L _

lemma Dc (h : HolAt f x) (c : K) (i) : D i (fun y => c • f y) x = c • D i f x :=
  h.difZ_const_smul c _

lemma Dsum {ι : Type} [Fintype ι] {u : KV 4 → ι → E} (h : ∀ j, HolAt (fun y => u y j) x) (i) :
    D i (fun y => ∑ j, u y j) x = ∑ j, D i (fun y => u y j) x :=
  HolAt.difZ_sum (fun j _ => h j) _

lemma DD (h : HolAt f x) (i j) : D i (D j f) x = D j (D i f) x :=
  h.difZ_comm ..

lemma lap_sub (h : HolAt f x) (hg : HolAt g x) :
    lap (fun y => f y - g y) x = lap f x - lap g x := by
  simp only [lap_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => (Deq ?_ _).trans (Dsub (holD h _) (holD hg _) _)
  filter_upwards [h.eventually, hg.eventually] with _ h' g' using Dsub h' g' _

lemma lap_lin (h : HolAt f x) (L : E →ₗ[K] F) :
    lap (fun y => L (f y)) x = L (lap f x) := by
  rw [lap_apply, lap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => (Deq ?_ _).trans (Dlin (holD h _) _ _)
  exact h.eventually.mono fun _ h' => Dlin h' _ _

lemma lap_c (h : HolAt f x) (c : K) : lap (fun y => c • f y) x = c • lap f x := by
  rw [lap_apply, lap_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => (Deq ?_ _).trans (Dc (holD h _) _ _)
  exact h.eventually.mono fun _ h' => Dc h' _ _

lemma lap_add (h : HolAt f x) (hg : HolAt g x) :
    lap (fun y => f y + g y) x = lap f x + lap g x := by
  have := lap_sub (h.add hg) hg
  simpa only [add_sub_cancel_right] using (eq_add_of_sub_eq this.symm)

lemma Dlap (h : HolAt f x) (i) : D i (lap f) x = lap (D i f) x := by
  rw [lap_apply, show lap f = _ from funext (lap_apply f)]
  rw [Dsum (fun j : Fin 3 => holD (holD h j.succ) j.succ)]
  refine Finset.sum_congr rfl fun j _ => (DD (holD h _) _ _).trans (Deq ?_ _)
  exact h.eventually.mono fun _ h' => DD h' _ _

lemma Dprod {c : KV 4 → K} (hc : HolAt c x) (h : HolAt f x) (i) :
    D i (fun y => c y • f y) x = D i c x • f x + c x • D i f x :=
  hc.difZ_smul h _

omit [ArcTheory] in
lemma holcoord (j : Fin 4) : HolAt (fun y => y j) x := HolAt.id.apply _

lemma Dcoord (i j : Fin 4) : D i (fun y => y j) x = if j = i then 1 else 0 := by
  rw [Cal.D_zoom, HolAt.id.difZ_apply, difZ_id, Pi.single_apply]

/-- Log degree lowering: E−k. -/
def lower (k : ℤ) (f : KV 4 → E) (x : KV 4) : E := euler f x - (k:K) • f x

lemma D_euler (h : HolAt f x) (i : Fin 3) :
    D i.succ (euler f) x = D i.succ f x + euler (D i.succ f) x := by
  unfold euler
  rw [Dsum (fun j : Fin 3 => (holcoord j.succ).smul (holD h j.succ))]
  simp_rw [Dprod (holcoord _) (holD h _), Dcoord]
  conv_lhs => arg 2; ext j; rw [DD h i.succ j.succ]
  simp [Finset.sum_add_distrib, ite_smul]

lemma holEuler (h : HolAt f x) : HolAt (euler f) x :=
  .sum (fun (i : Fin 3) _ => (holcoord i.succ).smul (holD h i.succ))

lemma D_lower (h : HolAt f x) (k : ℤ) (i : Fin 3) :
    D i.succ (lower k f) x = lower (k-1) (D i.succ f) x := by
  rw [lower, show lower k f = (fun y => euler f y - (k:K) • f y) from rfl,
    Dsub (holEuler h) ((HolAt.const _).smul h), D_euler h, Dc h,
    Int.cast_sub, Int.cast_one, sub_smul, one_smul]
  abel

lemma lower_sum {ι : Type} [Fintype ι] {u : KV 4 → ι → E}
    (h : ∀ j, HolAt (fun y => u y j) x) :
    lower k (fun y => ∑ j, u y j) x = ∑ j, lower k (fun y => u y j) x := by
  simp only [lower, euler, Dsum h, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

lemma lap_lower (h : HolAt f x) (k : ℤ) : lap (lower k f) x = lower (k-2) (lap f) x := by
  rw [lap_apply, show lap f = _ from funext (lap_apply f), show k-2 = k-1-1 by ring,
    lower_sum (fun j : Fin 3 => holD (holD h j.succ) j.succ)]
  refine Finset.sum_congr rfl fun j _ => (Deq ?_ _).trans (D_lower (holD h _) _ _)
  exact h.eventually.mono fun _ h' => D_lower h' _ _

omit [ArcTheory] in
lemma lower_congr (h : f =ᶠ[nhdsZ x] g) (k : ℤ) : lower k f x = lower k g x := by
  simp only [lower, euler, Deq h, eq_of_eventuallyEq_nhdsZ h]

/-! ### Second directional terms -/

def slope (f : KV 4 → E) (x : KV 4) (v : KV 3) : E :=
  ∑ j, v j • D j.succ f x

def quad (f : KV 4 → E) (x : KV 4) (v : KV 3) : E :=
  ∑ j, ∑ i, (v j * v i) • D i.succ (D j.succ f) x

lemma dif_eq (h : HolAt f x) (v : KV 3) : difZ f x (ktx 0 v) = slope f x v := by
  have hv : ktx 0 v = ∑ j, v j • (Pi.single j.succ 1 : KV 4) := by
    ext i
    cases i using Fin.cases <;> simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, h.difZ_dir_sum]
  simp only [h.difZ_dir_smul]
  rfl

omit [ArcTheory] [Cart E] in
lemma trace_quad {ι : Type} [Fintype ι] {v : ι → KV 3} {a : K}
    (h : ∀ i j, ∑ l, v l j * v l i = if i = j then a else 0) :
    ∑ l, quad f x (v l) = a • lap f x := by
  rw [lap_apply, Finset.smul_sum]
  unfold quad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h, ite_smul]

section

variable {X : Type} [AddCommGroup X] [Module K X] {b u : X}
    {φ : X → KV 4} {v : KV 3}

lemma comp (h : HolAt f (φ b)) (hφ : HasDifZ φ b u (ktx 0 v)) :
    HasDifZ (fun y => f (φ y)) b u (slope f (φ b) v) :=
  (hφ.comp h).congr_value (dif_eq h v)

lemma second (h : HolAt f (φ b)) {w : X → KV 3} {a : KV 3}
    (hφ : HasDifZ φ b u (ktx 0 (w b))) (hw : HasDifZ w b u a) :
    HasDifZ (fun y => slope f (φ y) (w y)) b u (slope f (φ b) a + quad f (φ b) (w b)) := by
  unfold slope quad
  rw [← Finset.sum_add_distrib]
  refine HasDifZ.sum fun j _ => ((hw.apply j).smul (comp (holD h _) hφ)).congr_value ?_
  simp only [slope, Finset.smul_sum, mul_smul]

omit [ArcTheory] in
lemma dif_ktx (t : K) {w : X → KV 3} (hw : HasDifZ w b u v) :
    HasDifZ (fun y => ktx t (w y)) b u (ktx 0 v) := by
  rw [hasDifZ_pi_iff]
  refine Fin.cases ?_ ?_
  · simp only [ktx_zero]
    exact .const _
  · intro i
    simp only [ktx_succ]
    exact hw.apply _

omit [AddCommGroup E] [Module K E] [Prices E] [Cart E] [ArcTheory] in
lemma near (h : HolAt f (φ b)) (hφ : HasDifZ φ b u (ktx 0 v)) :
    ∀ᶠ t : K in nhdsZ 0, HolAt f (φ (b+t • u)) := by
  have := hφ.limZ_value.tendsto.eventually h.eventually
  obtain ⟨p, hp⟩ := eventually_puncturedZ_iff.mp this
  refine eventually_nhdsZ_iff.mpr ⟨p, fun t ht => ?_⟩
  obtain rfl|hne := eq_or_ne t 0
  · simpa
  · exact hp t ht hne

end

/-! ### Action by rotations -/

omit [ArcTheory] in
lemma action_dir (Q : KMat 3 3) (x : KV 4) (i : Fin 3) :
    HasDifZ (action Q) x (Pi.single i.succ 1) (ktx 0 (fun j => Q j i)) := by
  have h : HasDifZ (fun y => y) x (Pi.single i.succ 1) (Pi.single i.succ 1) := .id
  rw [hasDifZ_pi_iff]
  unfold action
  refine Fin.cases ?_ ?_
  · simpa [Pi.single_apply] using h.apply 0
  · intro j
    simp only [ktx_succ, Matrix.mulVec, dotProduct, ksp, ← smul_eq_mul]
    have e := HasDifZ.sum (s := Finset.univ)
      (f := fun (y : KV 4) l => Q j l • y l.succ) (fun l _ => (h.apply l.succ).const_smul (Q j l))
    refine e.congr_value ?_
    simp [Pi.single_apply]

lemma D_act {Q : KMat 3 3} (h : HolAt f (action Q x)) (i : Fin 3) :
    D i.succ (fun y => f (action Q y)) x = slope f (action Q x) (fun j => Q j i) :=
  (comp h (action_dir Q x i)).difZ

lemma DD_act {Q : KMat 3 3} (h : HolAt f (action Q x)) (i : Fin 3) :
    D i.succ (D i.succ (fun y => f (action Q y))) x =
      quad f (action Q x) (fun j => Q j i) := by
  have s := second (w := fun _ j => Q j i) h (action_dir Q x i) (.const (fun j => Q j i))
  rw [show slope f (action Q x) 0 = (0:E) by simp [slope], zero_add] at s
  rw [Cal.D_zoom]
  refine (s.congr_line ?_).difZ
  exact (near h (action_dir Q x i)).mono fun _ hy => (D_act hy i).symm

lemma lap_act {Q : KMat 3 3} (h : HolAt f (action Q x)) (hQ : Qᵀ * Q = 1) :
    lap (fun y => f (action Q y)) x = lap f (action Q x) := by
  rw [lap_apply]
  simp only [DD_act h]
  rw [trace_quad (v := fun i j => Q j i) (a := 1), one_smul]
  intro i j
  have : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  change (Q * Qᵀ) j i = _
  simp only [this, Matrix.one_apply, eq_comm]

/-! ### Polar identity -/

lemma euler2 (h : HolAt f x) :
    euler (euler f) x = euler f x + quad f x (ksp x) := by
  rw [euler]
  simp only [D_euler h, smul_add, Finset.sum_add_distrib]
  congr 1
  simp only [euler, Finset.smul_sum, ← mul_smul, quad]
  rfl

variable {t r : K} {n : KS2}

lemma radial (h : HolAt f (ktx t (r • n.1))) :
    difZ (fun s => f (ktx t (s • n.1))) r r = euler f (ktx t (r • n.1)) := by
  have hd : HasDifZ (fun s => s • n.1) r r (r • n.1) := by
    refine (HasDifZ.id.smul (.const n.1)).congr_value ?_
    rw [smul_zero, add_zero]
  have := (comp (φ := fun s => ktx t (s • n.1)) h (dif_ktx t hd)).difZ
  simpa only [slope, euler, ktx_succ] using this

section
omit [ArcTheory]

def cross (i : Fin 3) : KV 3 →ₗ[K] KV 3 where
  toFun := cross3 (Pi.single i 1)
  map_add' := kcross3_add _
  map_smul' _ _ := kcross3_smul _ _ _

lemma accel (v : KV 3) : (∑ i, cross i (cross i v)) = (-2 : K) • v := by
  simp [cross, kcross3_cross3]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]
  ring

lemma cov (x : KV 3) (i j : Fin 3) :
    x j * x i + ∑ l, cross l x j * cross l x i = if i = j then x ⬝ᵥ x else 0 := by
  have rot (l j) : cross l x j = cross3 x (Pi.single j 1) l := by
    simpa [cross] using kcross3_dot (Pi.single l 1) x (Pi.single j 1)
  simp_rw [rot]
  rw [← dotProduct, kcross3_dot, kcross3_cross3]
  simp [dotProduct_sub, dotProduct_smul, Pi.single_apply]
  split <;> simp

end

variable [ElemTheory]

omit [ArcTheory] in
lemma ang_dir (r : K) (n : KS2) (i : Fin 3) :
    HasDifZ (fun y => r • (KSph.toSph y).1) n.1 (kRframe i n) (cross i (r • n.1)) := by
  rw [map_smul]
  change HasDifZ _ _ _ (r • kRframe i n)
  refine HasDifZ.const_smul ?_ _
  let v := kRframe i n
  have hv : n.1 ⬝ᵥ v = 0 := dot_kcross3_right _ _
  have hn : n.1 ⬝ᵥ n.1 = 1 := by rw [← krad_sq, KSph.krad_val, one_pow]
  have h : HasDifZ (fun y => y) n.1 v v := .id
  have d : HasDifZ (fun y => y ⬝ᵥ y) n.1 v 0 := by
    unfold dotProduct
    rw [← show (∑ j, (v j * n.1 j + n.1 j * v j)) = 0 by
      rw [Finset.sum_add_distrib, ← dotProduct, ← dotProduct, dotProduct_comm v, hv, add_zero]]
    exact HasDifZ.sum fun j _ => (h.apply j).mul (h.apply j)
  have g : HasDifZ krad n.1 v 0 := by
    simp only [show @krad _ 3 = _ from funext krad_def]
    simpa only [zero_div] using d.sqrt (by rw [hn]; exact zero_lt_one)
  have b := (g.inv (by rw [KSph.krad_val]; exact one_ne_zero)).smul h
  simp only [KSph.krad_val, neg_zero, zero_div, zero_smul, inv_one, one_smul, zero_add] at b
  refine b.congr_line (Eventually.of_forall fun t => ?_)
  symm
  apply KSph.val_toSph
  intro e
  have := congrArg (n.1 ⬝ᵥ ·) e
  change n.1 ⬝ᵥ (n.1 + t • v) = n.1 ⬝ᵥ 0 at this
  simp [dotProduct_add, dotProduct_smul, hn, hv] at this

def onRay (f : KV 4 → E) (t r : K) (n : KS2) : E := f (ktx t (r • n.1))

lemma kR (h : HolAt f (ktx t (r • n.1))) (i : Fin 3) :
    kRderiv i (onRay f t r) n =
      slope f (ktx t (r • n.1)) (cross i (r • n.1)) := by
  have h' : HolAt f (ktx t (r • (KSph.toSph n.1).1)) := by rwa [KSph.toSph_val_self]
  have := (comp (φ := fun y => ktx t (r • (KSph.toSph y).1)) h'
    (dif_ktx t (ang_dir r n i))).difZ
  unfold kRderiv onRay
  simpa only [KSph.toSph_val_self] using this

lemma kRR (h : HolAt f (ktx t (r • n.1))) (i : Fin 3) :
    kRderiv i (kRderiv i (onRay f t r)) n =
      slope f (ktx t (r • n.1)) (cross i (cross i (r • n.1))) +
      quad f (ktx t (r • n.1)) (cross i (r • n.1)) := by
  let φ := fun y : KV 3 => ktx t (r • (KSph.toSph y).1)
  let w := fun y => cross i (r • (KSph.toSph y).1)
  have h' : HolAt f (φ n.1) := by simpa only [φ, KSph.toSph_val_self]
  have dφ : HasDifZ φ n.1 (kRframe i n) (ktx 0 (w n.1)) := by
    simpa only [φ, w, KSph.toSph_val_self] using dif_ktx t (ang_dir r n i)
  rw [kRderiv]
  rw [show ktx t (r • n.1) = φ n.1 by simp only [φ, KSph.toSph_val_self]]
  have s := second (φ := φ) (w := w) h' dφ ((ang_dir r n i).linear (cross i))
  rw [show w n.1 = cross i (r • n.1) by simp only [w, KSph.toSph_val_self]] at s
  refine (s.congr_line ?_).difZ
  exact (near (φ := φ) h' dφ).mono fun _ hy => (kR hy i).symm

lemma lap_polar_aux (h : HolAt f (ktx t (r • n.1))) :
    let y := ktx t (r • n.1)
    r^2 • lap f y = euler (euler f) y + euler f y + KS2.lap (onRay f t r) n := by
  let X := r • n.1
  let y := ktx t X
  have accel' : ∑ i, slope f y (cross i (cross i X)) = (-2 : K) • euler f y := by
    simp only [slope, euler, y, ktx_succ, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.sum_apply, accel, Pi.smul_apply, smul_assoc]
  have trace : quad f y X + ∑ i, quad f y (cross i X) = r^2 • lap f y := by
    let v : Fin 4 → KV 3 := Fin.cases X (fun i => cross i X)
    have hX : X ⬝ᵥ X = r^2 := by
      simp [X, dotProduct_smul, smul_dotProduct, n.2, sq]
    have hv (i j) : ∑ l, v l j * v l i = if i = j then r^2 else 0 := by
      rw [Fin.sum_univ_succ]
      simpa only [v, Fin.cases_zero, Fin.cases_succ, ← hX] using cov X i j
    rw [← trace_quad hv, Fin.sum_univ_succ (n := 3)]
    simp only [v, Fin.cases_zero, Fin.cases_succ]
  dsimp only
  simp only [euler2 h, ksp_ktx, KS2.lap, Finset.sum_apply, kRR h, Finset.sum_add_distrib]
  rw [accel', ← trace, neg_smul, two_smul]
  abel

/-! ### Taylor coefficients -/

omit [ArcTheory] [ElemTheory] in
lemma radial_pow {a : K} (ha : a ≠ 0) (k : ℤ) :
    HasDifZ (fun y => y^k) a a ((k:K) * a^k) := by
  have nat (n : ℕ) : HasDifZ (fun y => y^n) a a ((n:K) * a^n) := by
    refine ((HasDifZ.id (x := a) (v := a)).pow n).congr_value ?_
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.add_sub_cancel, mul_assoc]
  cases k with
  | ofNat n => simpa using nat n
  | negSucc n =>
    change HasDifZ (fun y => y^(-↑(n+1 : ℕ) : ℤ)) a a
      (((-↑(n+1 : ℕ) : ℤ):K) * a^(-↑(n+1 : ℕ) : ℤ))
    simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
    refine ((nat _).inv (pow_ne_zero _ ha)).congr_value ?_
    field_simp

def seq (k : ℤ) (f : KV 4 → E) (j : ℕ) : KS2 → E := restrict ((lower k)^[j] f)

omit [ArcTheory] [ElemTheory] [Cart E] in
lemma seq_succ (j : ℕ) : seq k f (j+1) = seq k (lower k f) j := rfl

-- From here we use the profile calculus and work with blocks of
-- prerequisites and the full codomain structure.

set_option linter.unusedSectionVars false

open Reed

variable {R : Type} [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

variable [EarTheory]

lemma note_lower (h : Note p k f) (hp : 0 ≤ p) : Note p k (lower k f) :=
  .sub (.sum (fun (i : Fin 3) _ => by
    simpa only [add_sub_cancel] using (Note.coord i).smul (h.D hp i.succ))) (h.const_smul _)

lemma note_iter (h : Note p k f) (hp : 0 ≤ p) (j : ℕ) : Note p k ((lower k)^[j] f) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact note_lower ih hp

variable [AxK.Theory] [AFTheory]

lemma punct_open (hx : x ∈ punctured) : punctured ∈ nhdsZ x := by
  refine Filter.mem_of_superset (discAF_mem x 0) ?_
  obtain ⟨_, hs⟩ := rate (ne_of_gt hx)
  exact fun _ hy => pos_of_rate (cost_discAF hs le_rfl hy)

lemma near_eq (he : Set.EqOn f g punctured) (hx : x ∈ punctured) : f =ᶠ[nhdsZ x] g :=
  (eventually_mem_set.mpr (punct_open hx)).mono fun _ hy => he hy

lemma unit (n : KS2) : ktx 0 n.1 ∈ punctured := by
  simpa only [emit, one_smul] using emit_pos n zero_lt_one

lemma restrict_reg (h : Note p k f) : RegularZ p (restrict f) Set.univ := by
  have e : restrict f = fun n => f (emit n 1) := funext fun _ => by simp [emit, restrict]
  rw [e]
  exact ⟨h.lifts.comp (lifts_emit .id (.const _)) (fun _ _ => emit_pos _ zero_lt_one),
    fun n _ => (h.hol _ (emit_pos n zero_lt_one)).comp (hol_emit ..) (emit_disc n zero_lt_one)⟩

lemma seq_eq (he : Set.EqOn f g punctured) (k : ℤ) : seq k f = seq k g := by
  funext j
  induction j generalizing f g with
  | zero => exact funext fun n => he (unit n)
  | succ j ih =>
    rw [seq_succ, seq_succ]
    exact ih fun _ hx => lower_congr (near_eq he hx) k

def Down (k : ℤ) (f : KV 4 → E) (n : KS2) (c : K → E) : Prop :=
  Neck.Tate c ∧ ∀ r : K, 0 < r → f (emit n r) = r^k • c r.log

lemma pos_near {a : K} (ha : 0 < a) : ∀ᶠ y in nhdsZ a, 0 < y := by
  obtain ⟨q, h⟩ := exists_exact ha.ne'
  filter_upwards [eventually_high_nhdsZ q] with y hy
  have := hy.abs_lt h.low
  rw [abs_of_pos ha, abs_lt] at this
  linarith only [this.1]

variable [Neck.TateTheory]

lemma down_lower (h : Note p k f) {c : K → E} (hc : Down k f n c) :
    Down k (lower k f) n (Neck.prime c) := by
  refine ⟨hc.1.deriv, fun r hr => ?_⟩
  have dlog : HasDifZ K.log r r 1 :=
    ((HasDifZ.id (x := r) (v := r)).log hr.ne').congr_value (div_self hr.ne')
  have dc : HasDifZ (fun y : K => c y.log) r r (Neck.prime c r.log) :=
    dlog.comp (hc.1.holAt (Price.log r))
  have d := (radial_pow hr.ne' k).smul dc
  have e := (d.congr (g := fun y => f (emit n y))
    ((pos_near hr).mono fun _ hy => (hc.2 _ hy).symm)).difZ
  have eu : euler f (emit n r) = difZ (fun y => f (emit n y)) r r :=
    (radial (h.holAt _ (emit_pos n hr))).symm
  rw [lower, eu, e, hc.2 r hr, mul_smul]
  abel

lemma seq_down (h : Note p k f) (hp : 0 ≤ p) {c : K → E} (hc : Down k f n c) (j : ℕ) :
    seq k f j n = (Neck.prime^[j] c) 0 := by
  induction j generalizing f c with
  | zero =>
    change f (ktx 0 n.1) = c 0
    simpa only [emit, one_smul, K.log_one, one_zpow] using hc.2 1 zero_lt_one
  | succ j ih =>
    rw [seq_succ, Function.iterate_succ_apply]
    exact ih (note_lower h hp) (down_lower h hc)

lemma seq_coeff (h : Note p k f) (hp : 0 ≤ p) {c : K → E} (hc : Down k f n c) (j : ℕ) :
    coeffZ c j = (j.factorial : K)⁻¹ • seq k f j n := by
  have eq (m : ℕ) (g : K → E) : iterZ m g 0 (fun _ => 1) = Neck.prime^[m] g 0 := by
    induction m generalizing g with
    | zero => rw [iterZ_zero]; rfl
    | succ m ih =>
      rw [iterZ_succ', Function.iterate_succ_apply]
      exact ih _
  simpa only [zero_add, smul_eq_mul, mul_one, eq, ← seq_down h hp hc j]
    using (coeffZ_line c 0 1 j)

lemma seq_inj {p' : ℝ} (h : Note p k f) (hp : 0 ≤ p) (g' : Note p' k g) (hp' : 0 ≤ p')
    (he : seq k f = seq k g) : Set.EqOn f g punctured := by
  intro x hx
  let n := angle x
  obtain ⟨c, hc⟩ : ∃ c, Down k f n c := h.tone n
  obtain ⟨d, hd⟩ : ∃ d, Down k g n d := g'.tone n
  have eq : Set.EqOn c d Neck.logDisk :=
    hc.1.ext hd.1 (hc.1.arc.eqOn_of_coeffZ hd.1.arc fun j => by
      rw [seq_coeff h hp hc, seq_coeff g' hp' hd, he])
  rw [← ray_eq (h.sta _ hx), ← ray_eq (g'.sta _ hx),
    hc.2 _ hx, hd.2 _ hx, eq (Price.log _)]

/-! ### Laplacian lowers to a triangular operator -/

def L (k : ℤ) (u : KS2 → E) : KS2 → E := KS2.lap u + ((k:K) * (k+1)) • u

def gap (k : ℤ) : K := 2*k + 1

def op (k : ℤ) (b : ℕ → KS2 → E) (j : ℕ) : KS2 → E :=
  L k (b j) + gap k • b (j+1) + b (j+2)

lemma lower_two (h : HolAt f x) (k : ℤ) :
    lower k (lower k f) x =
      euler (euler f) x - (k:K) • euler f x - (k:K) • lower k f x := by
  rw [lower]
  congr 1
  rw [euler, euler]
  conv_rhs => arg 2; rw [euler, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : D i.succ (lower k f) x = D i.succ (euler f) x - (k:K) • D i.succ f x :=
    (Dsub (holEuler h) ((HolAt.const (k:K)).smul h) _).trans (by rw [Dc h])
  rw [e, smul_sub, smul_comm _ (k:K)]

lemma unit_lap (h : HolAt f (ktx 0 n.1)) (k : ℤ) :
    lap f (ktx 0 n.1) = L k (restrict f) n + gap k • lower k f (ktx 0 n.1) +
      lower k (lower k f) (ktx 0 n.1) := by
  have pol := lap_polar_aux (t := 0) (r := 1) (n := n) (f := f) (by simpa)
  have e : onRay f 0 1 = restrict f := by funext m; simp [onRay, restrict]
  simp only [one_smul, one_pow, e] at pol
  rw [pol, lower_two h]
  simp only [lower, gap, L, Pi.add_apply, Pi.smul_apply, restrict, mul_smul,
    add_smul, one_smul, two_smul, smul_add, smul_sub]
  abel

lemma seq_lap (h : Note p k f) (hp : 0 ≤ p) :
    seq (k-2) (lap f) = op k (seq k f) := by
  funext j
  induction j generalizing f with
  | zero => exact funext fun n => unit_lap (h.holAt _ (unit n)) k
  | succ j ih =>
    have e : Set.EqOn (lap (lower k f)) (lower (k-2) (lap f)) punctured :=
      fun _ hx => lap_lower (h.holAt _ hx) k
    rw [seq_succ, ← seq_eq e, ih (note_lower h hp)]
    rfl

/-! ### Rapid decay, also in families -/

lemma down_leading (h : Note p k f) (hp : 0 ≤ p) (n : KS2) :
    Down k f n (Ear.leading 1 k f n) := by
  have ht : Tuned p p 1 := ⟨hp, le_rfl, le_rfl⟩
  refine ⟨((h.ear ht).leading_coeff ht).tate n, fun r hr => ?_⟩
  refine (h.eq_top hp le_rfl (emit_pos n hr)).trans ?_
  unfold Ear.top
  rw [emit_rad n hr, show KSph.toSph _ = n from emit_dir n hr]

lemma price_seq (h : Note p k f) (hp : 0 ≤ p) :
    Price q (seq k f) ↔ InTune k q f := by
  constructor
  · intro hs x hx
    obtain ⟨c, hc⟩ : ∃ c, Down k f (angle x) c := h.tone _
    rw [← ray_eq (h.sta _ hx), hc.2 _ hx, zpow_neg,
      inv_smul_smul₀ (zpow_ne_zero _ (ne_of_gt hx))]
    refine hc.1.price_of_coeffZ (fun j => ?_) _ (Price.log _)
    rw [seq_coeff h hp hc]
    simpa only [zero_add] using (price_ifac j).smul (hs j (angle x))
  · intro hf j n
    let ht : Tuned p p 1 := ⟨hp, le_rfl, le_rfl⟩
    have he := h.ear ht
    have hc := down_leading h hp n
    have := hc.1.price_coeffZ (he.price_leading ht (hf.bound hp) n) j
    rw [seq_coeff h hp hc] at this
    have nz : (j.factorial:K) ≠ 0 := by positivity
    simpa only [zero_add, smul_inv_smul₀ nz] using (Price.natCast (A := K) j.factorial).smul this

variable {X S : Type} [Reps X S] {U : Set X}

/-- Rapidly decaying angular sequences, with parameters. The tail rate need
not be uniform over parameter space; instead it is uniform on members of
a detectable cover. -/
structure Rapid (p : ℝ) (U : Set X) (a : X → ℕ → KS2 → E) : Prop where
  reg : ∀ x ∈ U, ∀ j, RegularZ p (a x j) Set.univ
  bounded : ∀ x ∈ U, ∃ q, Price q (a x)
  lifts : ∀ j, LiftsOn (fun v => a v.1 j v.2) (U ×ˢ Set.univ)
  rate : ∀ q, ∃ P : ℕ → X → Prop,
    (∀ i, DetectOn U (P i)) ∧ (∀ x ∈ U, ∃ i, P i x) ∧
    (∀ i x, x ∈ U → P i x → ∀ j ≥ i, Price q (a x j))

lemma rapid_seq [KmanTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
    {u : X → KV 4 → E} (hp : 0 ≤ p)
    (h : ∀ x ∈ U, Note p k (u x))
    (hl : LiftsOn (Function.uncurry u) (U ×ˢ punctured)) :
    Rapid p U (fun x => seq k (u x)) := by
  let c (v : X × KS2) := Ear.leading 1 k (u v.1) v.2
  let V : Set (X × KS2) := U ×ˢ Set.univ
  have ht : Tuned p p 1 := ⟨hp, le_rfl, le_rfl⟩
  have tc : ∀ v ∈ V, Neck.Tate (c v) := fun _ hv => (down_leading (h _ hv.1) hp _).1
  have lc : LiftsOn (Function.uncurry c) (V ×ˢ Neck.logDisk) :=
    lifts_leading (F₀ := fun v => u v.1) ht
      (fun _ hv => (h _ hv.1).ear ht)
      (hl.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
        (fun _ hv => ⟨hv.1.1, (zone_flank hp).pos hv.2⟩))
      LiftsOn.id.snd
  have eq (x) (hx : x ∈ U) (n : KS2) (j : ℕ) :
      seq k (u x) j n = Neck.prime^[j] (c (x, n)) 0 :=
    seq_down (h x hx) hp (down_leading (h x hx) hp _) j
  refine ⟨fun x hx j => restrict_reg (note_iter (h x hx) hp j), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq⟩ := (h x hx).bounded
    exact ⟨q, (price_seq (h x hx) hp).mpr hq⟩
  · have iter (j : ℕ) :
        LiftsOn (fun v => Neck.prime^[j] (c v.1) v.2) (V ×ˢ Neck.logDisk) := by
      induction j with
      | zero => exact lc
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        exact Neck.lifts_deriv (fun _ hv => (tc _ hv).prime_iterate j) ih
    intro j
    exact ((iter j).comp (LiftsOn.id.pair (.const 0)) (fun _ hv => ⟨hv, show Price 0 (0:K) from Price.zero⟩)).congr
      (fun _ hv => (eq _ hv.1 _ _).symm)
  · intro q
    refine ⟨fun i x => ∀ n ∈ Set.univ, Neck.Killed q i (c (x, n)), fun i => ?_, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := compactZ_ksph 2
      exact (Neck.detect_killed tc lc q i).forall_compact w (fun _ => hw.sound)
        (fun _ hn => let ⟨y, h₁, h₂⟩ := hw.complete hn; ⟨y, h₂, h₁⟩)
    · intro x hx
      have hu := ((h x hx).ear ht).leading_coeff ht
      exact (Neck.killed_compact (fun n _ => hu.tate n)
        hu.lifts (compactZ_ksph 2) q).exists
    · intro i x hx hkill j hj n
      rw [eq x hx]
      exact ((tc (x, n) ⟨hx, trivial⟩).killed_mono (hkill n trivial) hj _ Price.zero).price

end

/-! ### Detectable approximation

Gluing approximation over a detectable cover. As with open covers in
topology, one can't simply branch by the first true clause.
Instead we pass through detectable strict inequalities.
-/

section
variable [Zoom] {X S : Type} [Reps X S] {U : Set X}

private lemma detect_pos {f : X → K}
    (h : ∀ q, ∃ (P : ℕ → X → Prop) (g : ℕ → X → K),
      (∀ i, DetectOn U (P i)) ∧ (∀ i, LiftsOn (g i) U) ∧
      (∀ x ∈ U, ∃ i, P i x) ∧
      (∀ i x, x ∈ U → P i x → Price q (f x - g i x))) :
    DetectOn U (fun x => 0 < f x) := by
  choose P g hp hg cov hb using fun n : ℕ => h (n+1 : ℝ)
  have est (n i x) (hx : x ∈ U) (hi : P n i x) : |f x - g n i x| < mon n :=
    ((hb n i x hx hi).high (lt_add_one _)).abs_lt_mon
  refine (DetectOn.exists_countable fun n => DetectOn.exists_countable fun i =>
    (hp n i).and (DetectOn.lt (.const (mon n)) (hg n i))).congr ?_
  intro x hx
  constructor
  · rintro ⟨n, i, hi, hg⟩
    linarith only [(abs_lt.mp (est n i x hx hi)).1, hg]
  · intro hf
    have hx' : 0 < f x / 2 := half_pos hf
    obtain ⟨q, hq⟩ := exists_exact hx'.ne'
    obtain ⟨n, hn⟩ := exists_nat_gt q
    have b := hq.low.mon_lt_abs hn
    rw [abs_of_pos hx'] at b
    obtain ⟨i, hi⟩ := cov n x hx
    exact ⟨n, i, hi, by linarith only [b, (abs_lt.mp (est n i x hx hi)).2]⟩

lemma lifts_of_local
    {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R] {f : X → E}
    (h : ∀ q, ∃ (P : ℕ → X → Prop) (g : ℕ → X → E),
      (∀ i, DetectOn U (P i)) ∧ (∀ i, LiftsOn (g i) U) ∧
      (∀ x ∈ U, ∃ i, P i x) ∧
      (∀ i x, x ∈ U → P i x → Price q (f x - g i x))) :
    LiftsOn f U := by
  rw [LiftsOn.coord_iff]
  intro j
  rw [liftsOn_iff_graph]
  have π : Set.MapsTo Prod.fst (U ×ˢ (Set.univ : Set K)) U := fun _ hv => hv.1
  suffices DetectOn (U ×ˢ Set.univ) (fun v => 0 < Cart.coord (f v.1) j - v.2) ∧
      DetectOn (U ×ˢ Set.univ) (fun v => 0 < v.2 - Cart.coord (f v.1) j) by
    simpa only [sub_pos]
  constructor <;> apply detect_pos <;> intro q <;> obtain ⟨P, g, hp, hg, cov, hb⟩ := h q
  · refine ⟨_, _, fun i => (hp i).comp LiftsOn.id.fst π, fun i =>
      ((LiftsOn.coord_iff.mp (hg i) j).comp LiftsOn.id.fst π).sub LiftsOn.id.snd,
      fun _ hx => cov _ hx.1, fun i _ hx hi => ?_⟩
    rw [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← map_sub]
    exact Cart.price_coord.mpr (hb i _ hx.1 hi) j
  · refine ⟨_, _, fun i => (hp i).comp LiftsOn.id.fst π, fun i =>
      LiftsOn.id.snd.sub ((LiftsOn.coord_iff.mp (hg i) j).comp LiftsOn.id.fst π),
      fun _ hx => cov _ hx.1, fun i _ hx hi => ?_⟩
    rw [sub_sub_sub_cancel_left, ← neg_sub, ← Pi.sub_apply, ← map_sub]
    exact (Cart.price_coord.mpr (hb i _ hx.1 hi) j).neg

end

/-! ### Synthesis from rapid sequences -/

section

variable [Zoom] {X S : Type} [Reps X S] {U : Set X}
variable {E R : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable {p q : ℝ} {a : X → ℕ → KS2 → E}

/-- Inverse Taylor map on decaying sequences. Only the values on the disk matter. -/
def weave (b : ℕ → E) : K → E :=
  Classical.epsilon fun c =>
    Neck.Tate c ∧ coeffZ c = (fun j => (j.factorial:K)⁻¹ • b j)

def cloth (a : ℕ → KS2 → E) (n : KS2) : K → E := weave (fun j => a j n)

def synth (k : ℤ) (a : ℕ → KS2 → E) : KV 4 → E :=
  Note.make k (cloth a)

namespace Rapid

-- As above, block prerequisites

set_option linter.unusedSectionVars false

variable (h : Rapid p U a)
include h

lemma tail {x : X} (hx : x ∈ U) (q : ℝ) : ∃ i, ∀ j ≥ i, Price q (a x j) :=
  let ⟨_, _, hc, hb⟩ := h.rate q
  let ⟨i, hi⟩ := hc x hx
  ⟨i, hb i x hx hi⟩

variable [ArcTheory] [Neck.TateTheory]

lemma expansion {x : X} (hx : x ∈ U) (n : KS2) :
    Neck.Tate (cloth (a x) n) ∧
    coeffZ (cloth (a x) n) = (fun j => (j.factorial:K)⁻¹ • a x j n) := by
  refine Classical.epsilon_spec (Neck.Tate.of_series ?_)
  intro q
  obtain ⟨i, hi⟩ := h.tail hx q
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [sub_zero]
  simpa only [zero_add] using (price_ifac j).smul (hi j hj n)

def loom (a : ℕ → KS2 → E) (i : ℕ) (n : KS2) (z : K) : E :=
  ∑ j ∈ Finset.range i, z^j • (j.factorial:K)⁻¹ • a j n

lemma approx {x : X} (hx : x ∈ U) (n : KS2) {z : K} (hz : Price 0 z)
    {i : ℕ} (hi : ∀ j ≥ i, Price q (a x j)) :
    Price q (cloth (a x) n z - loom (a x) i n z) := by
  obtain ⟨ht, hc⟩ := h.expansion hx n
  have hs := ht.convs_taylor hz
  rw [hc] at hs
  apply hs.sub_price
  filter_upwards [eventually_ge_atTop i] with m hm
  unfold loom
  rw [← Finset.sum_Ico_eq_sub _ hm]
  apply Price.sum
  intro j hj
  simpa only [mul_zero, zero_add] using
    (hz.pow _).smul ((price_ifac j).smul (hi j (Finset.mem_Ico.mp hj).1 n))

lemma lifts_cloth :
    LiftsOn (fun v => cloth (a v.1.1) v.1.2 v.2) ((U ×ˢ Set.univ) ×ˢ Neck.logDisk) := by
  apply lifts_of_local
  intro q
  obtain ⟨P, hp, hc, hb⟩ := h.rate q
  refine ⟨_, fun i v => loom (a v.1.1) i v.1.2 v.2, fun i =>
    (hp i).comp LiftsOn.id.fst.fst (fun _ hv => hv.1.1), ?_,
    fun _ hv => hc _ hv.1.1, fun i _ hv hi =>
      h.approx hv.1.1 _ hv.2 (hb i _ hv.1.1 hi)⟩
  intro i
  unfold loom
  exact LiftsOn.sum fun j _ => (LiftsOn.id.snd.pow _).smul
    ((LiftsOn.const _).smul ((h.lifts j).comp LiftsOn.id.fst (fun _ hv => hv.1)))

lemma coeff {x : X} (hx : x ∈ U) : Note.Coeff p (cloth (a x)) where
  tate n := (h.expansion hx n).1
  lifts := h.lifts_cloth.comp
    (((LiftsOn.const x).pair LiftsOn.id.fst).pair LiftsOn.id.snd)
    (fun _ hv => ⟨⟨hx, hv.1⟩, hv.2⟩)
  bounded := by
    obtain ⟨q, hq⟩ := h.bounded x hx
    refine ⟨q, fun n => (h.expansion hx n).1.price_of_coeffZ (fun j => ?_)⟩
    rw [(h.expansion hx n).2]
    simpa only [zero_add] using (price_ifac j).smul (hq j n)
  ang z hz n := by
    have hl (i) : Hol (fun m => loom (a x) i m z) (kBall p n) := by
      unfold loom
      exact Hol.sum fun j _ => (Hol.const _).smul
        ((Hol.const _).smul ((h.reg x hx j).hol n trivial))
    intro g hg hm
    refine arc_of_approx fun _ _ q => ?_
    obtain ⟨i, hi⟩ := h.tail hx q
    exact ⟨_, hl i hg hm, fun _ _ => h.approx hx _ hz hi⟩

open Reed
variable [AxK.Theory] [AFTheory] [ElemTheory]

lemma lifts_synth [KmanTheory] (k : ℤ) :
    LiftsOn (fun v => synth k (a v.1) v.2) (U ×ˢ punctured) :=
  ((lifts_zpow k).comp LiftsOn.id.snd (fun _ hv => hv.2)).smul
    (h.lifts_cloth.comp
      ((LiftsOn.id.fst.pair (lifts_angle.comp LiftsOn.id.snd (fun _ hv => hv.2))).pair
        (lifts_log.comp LiftsOn.id.snd (fun _ hv => hv.2)))
      (fun _ hv => ⟨⟨hv.1, trivial⟩, Price.log _⟩))

variable [EarTheory]

lemma note_synth (hp : 0 ≤ p) {x : X} (hx : x ∈ U) (k : ℤ) : Note p k (synth k (a x)) :=
  (h.coeff hx).note_make hp k

lemma seq_synth [KmanTheory] (hp : 0 ≤ p) {x : X} (hx : x ∈ U) (k : ℤ) :
    seq k (synth k (a x)) = a x := by
  funext j n
  obtain ⟨ht, hc⟩ := h.expansion hx n
  have hd : Down k (synth k (a x)) n (cloth (a x) n) :=
    ⟨ht, fun _ hr => make_emit _ _ _ hr⟩
  have := seq_coeff (h.note_synth hp hx k) hp hd j
  rw [hc] at this
  exact smul_right_injective _ (by positivity : (j.factorial:K)⁻¹ ≠ 0) this.symm

end Rapid

end

/-! ### The resonant angular solve

Use KS2.rev and the degree projector. Price lossless: the resonant
label stays a standard natural even for arbitrarily narrow inputs.
-/

section

-- Again in blocks with full range structure and listed contracts.

set_option linter.unusedSectionVars false

variable [Zoom]

lemma gap_prop (k : ℤ) :
    gap k ≠ 0 ∧ Price 0 (gap k) ∧ Price 0 (gap k)⁻¹ := by
  rw [show gap k = ((2*k+1 : ℤ):K) by simp [gap]]
  have h : (1 : K) ≤ |((2*k+1 : ℤ):K)| := by
    exact_mod_cast (show (1:ℤ) ≤ |2*k+1| by rw [abs_eq_max_neg]; omega)
  refine ⟨abs_pos.mp (zero_lt_one.trans_le h), Price.intCast _, Price.one.of_abs_le ?_⟩
  simpa only [abs_inv, abs_one] using inv_le_one_of_one_le₀ h

lemma eigen (k : ℤ) : (k : K) * (k+1) = ell k * ((ell k : K)+1) := by
  have e : (ell k : ℤ) = k ∨ (ell k : ℤ) = -k-1 := by unfold ell; omega
  have : k*(k+1) = ell k * ((ell k : ℤ) + 1) := by rcases e with h|h <;> rw [h]; ring
  exact_mod_cast this

lemma label (k : ℤ) : (ell k : K) ∈ KS2.labels :=
  ⟨Nat.cast_nonneg _, IntK.natCast _⟩

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [er : Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable {p q : ℝ} {f g : KS2 → E} {k : ℤ}

def Reg (p : ℝ) (f : KS2 → E) := RegularZ p f Set.univ

variable [ArcTheory] [KmanTheory]

lemma Reg.regular (h : Reg p f) : RegularZ p f Set.univ := h

lemma Reg.sm (h : Reg p f) : SmoothZ f Set.univ := h.regular.smoothZ

lemma Reg.lifts (h : Reg p f) : Lifts f := h.regular.liftsOn

lemma Reg.zero : Reg p (0 : KS2 → E) := RegularZ.const _

lemma Reg.add (h : Reg p f) (hg : Reg p g) : Reg p (f + g) :=
  h.regular.add hg

lemma Reg.sub (h : Reg p f) (hg : Reg p g) : Reg p (f - g) :=
  h.regular.sub hg

lemma Reg.mul (h : Reg p f) (c : K) : Reg p (c • f) :=
  (RegularZ.const c).smul h

lemma Reg.der (h : Reg p f) (hp : 0 ≤ p) (i) : Reg p (kRderiv i f) :=
  h.regular.op (kRderiv i) hp

lemma Reg.der_add (h : Reg p f) (hg : Reg p g) (i) :
    kRderiv i (f+g) = kRderiv i f + kRderiv i g := by
  funext x
  exact (((h.regular.hol x trivial).has_kRderiv i).add
    ((hg.regular.hol x trivial).has_kRderiv i)).difZ

lemma Reg.L_add (h : Reg p f) (hg : Reg p g) (hp : 0 ≤ p) :
    L k (f+g) = L k f + L k g := by
  have dd (i) : kRderiv i (kRderiv i (f+g)) =
      kRderiv i (kRderiv i f) + kRderiv i (kRderiv i g) := by
    rw [h.der_add hg, (h.der hp i).der_add (hg.der hp i)]
  simp only [L, KS2.lap, dd, Finset.sum_add_distrib, smul_add]
  abel

variable [KS2.Peter] [KS2.SphereTheory]

-- Short names. Here pk = resonant projection, rk = reduced resolvent.

local notation:max "pk" k:arg => KS2.project (ell k)
local notation:max "rk" k:arg => KS2.rev (ell k)
local notation:max "pt" => KS2.Peter.forTarget E
local notation:max "rt" k:arg => KS2.SphereTheory.revOn (ell k) E

lemma Reg.deg (h : Reg p f) (k : ℤ) : KS2.HasDegree (ell k) (pk k f) :=
  (pt).project_deg h.lifts _

lemma reg_deg (d : KS2.HasDegree (ell k) f) (hp : 0 ≤ p) : Reg p f :=
  (pt).regular hp ((Price.natCast _).mono (neg_nonpos.mpr hp)) d

lemma Reg.proj (h : Reg p f) (hp : 0 ≤ p) (k : ℤ) : Reg p (pk k f) :=
  reg_deg (h.deg k) hp

lemma Reg.rev (h : Reg p f) (hp : 0 ≤ p) (k : ℤ) : Reg p (rk k f) :=
  (rt k).regular hp h

lemma Reg.Psub (h : Reg p f) (hg : Reg p g) (k : ℤ) :
    pk k (f - g) = pk k f - pk k g :=
  (pt).project_sub h.lifts hg.lifts _

lemma Reg.Pmul (h : Reg p f) (k : ℤ) (c : K) :
    pk k (c • f) = c • pk k f :=
  (pt).project_smul h.lifts _ _

include er in
lemma Pzero (k : ℤ) : pk k (0 : KS2 → E) = 0 := by
  simpa only [sub_self] using (Reg.zero (E := E) (p := 0)).Psub Reg.zero k

/-- General solution ansatz. -/
lemma Reg.split (h : Reg p f) (he : L k f = g) :
    f = rk k g + pk k f := by
  rw [← he, L, eigen, (rt k).rev_lap h.sm, sub_add_cancel]

lemma Reg.run (h : Reg p f) (hg : Reg p g) (hp : 0 ≤ p) (k : ℤ) :
    L k (rk k f + pk k g) = f - pk k f ∧ pk k (rk k f + pk k g) = pk k g := by
  have h₁ := h.rev hp k
  have h₂ := hg.proj hp k
  constructor
  · have lap := ((pt).deg_iff (label k) |>.mp (hg.deg k)).2
    rw [h₁.L_add h₂ hp, L, L, eigen, (rt k).lap_rev h.sm, lap,
      neg_mul, neg_smul, neg_add_cancel, add_zero]
  · rw [(pt).project_add h₁.lifts h₂.lifts, (rt k).normal h.sm, zero_add, (hg.deg k).2]

lemma Reg.necessary (h : Reg p f) (hg : Reg p g) (hp : 0 ≤ p)
    (he : L k f = g) : pk k g = 0 := by
  rw [h.split he, (hg.run h hp k).1] at he
  exact sub_eq_self.mp he

/-! ### Recursion

Write d_{j+1}=(a_j−y_{j+2})/gap with d₀=0. Then

```
    z_j = gap • (d_{j+1} − y_{j+1})
    y_j = rev(z_j) + project(d_j)
```

is equivalent to the equation and normalization for y. Now y_j uses
only strictly larger indices; solve as a fixed point (shift is contracting
on sequences going to zero).
-/

def d (k : ℤ) (a y : ℕ → KS2 → E) : ℕ → KS2 → E
  | 0 => 0
  | j+1 => (gap k)⁻¹ • (a j - y (j+2))

def z (k : ℤ) (a y : ℕ → KS2 → E) (j : ℕ) : KS2 → E :=
  gap k • (d k a y (j+1) - y (j+1))

def improve (k : ℤ) (a y : ℕ → KS2 → E) (j : ℕ) : KS2 → E :=
  rk k (z k a y j) + pk k (d k a y j)

def Good (p : ℝ) (a : ℕ → KS2 → E) := ∀ j, Reg p (a j)

variable {a y y' : ℕ → KS2 → E}

lemma good_zero : Good p (0 : ℕ → KS2 → E) := fun _ => .zero

lemma good_d (ha : Good p a) (hy : Good p y) (k : ℤ) : Good p (d k a y)
  | 0 => Reg.zero
  | _+1 => ((ha _).sub (hy _)).mul _

lemma good_z (ha : Good p a) (hy : Good p y) (k : ℤ) : Good p (z k a y) :=
  fun _ => ((good_d ha hy k _).sub (hy _)).mul _

lemma good_improve (ha : Good p a) (hy : Good p y) (hp : 0 ≤ p) (k : ℤ) :
    Good p (improve k a y) :=
  fun _ => ((good_z ha hy k _).rev hp _).add ((good_d ha hy k _).proj hp _)

lemma op_iff : op k y = a ↔ ∀ j, L k (y j) = z k a y j := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [op, z, d, smul_sub, smul_inv_smul₀ (gap_prop k).1,
    eq_sub_iff_add_eq, eq_sub_iff_add_eq]

lemma compat_iff (ha : Good p a) (hy : Good p y) (k : ℤ) (j : ℕ) :
    pk k (z k a y j) = 0 ↔ pk k (y (j+1)) = pk k (d k a y (j+1)) := by
  rw [z, ((good_d ha hy k _).sub (hy _)).Pmul,
    (good_d ha hy k _).Psub (hy _), smul_eq_zero_iff_right (gap_prop k).1, sub_eq_zero, eq_comm]

lemma correct (ha : Good p a) (hy : Good p y) (hp : 0 ≤ p) (hf : improve k a y = y) :
    op k y = a ∧ pk k (y 0) = 0 := by
  have run (j : ℕ) :
      L k (y j) = z k a y j - pk k (z k a y j) ∧
      pk k (y j) = pk k (d k a y j) := by
    have := (good_z ha hy k j).run (good_d ha hy k j) hp k
    rw [← improve, hf] at this
    exact this
  refine ⟨op_iff.mpr fun j => ?_, (run 0).2.trans (Pzero k)⟩
  rw [(run j).1, (compat_iff ha hy k j).mpr (run _).2, sub_zero]

lemma step_back (ha : Good p a) (hy : Good p y) (hp : 0 ≤ p) (he : op k y = a) (j : ℕ) :
    y (j+1) = improve k a y (j+1) := by
  have h := op_iff.mp he
  have e := (compat_iff ha hy k j).mp
    ((hy j).necessary (good_z ha hy k j) hp (h j))
  exact ((hy _).split (h (j+1))).trans (congrArg (_ + ·) e)

/-! ### Solving by iteration -/

lemma Reg.price_proj (h : Reg p f) (k : ℤ) (hf : Price q f) : Price q (pk k f) := by
  have h0 : Price (-0) (ell k : K) := by rw [neg_zero]; exact .natCast _
  simpa only [sub_zero] using (pt).price_project le_rfl h0 h.lifts hf

lemma price_mul {c : K} (hc : Price 0 c) (hf : Price q f) : Price q (c • f) := by
  intro n
  simpa only [zero_add, Pi.smul_apply] using hc.smul (hf n)

lemma improve_dist {a' : ℕ → KS2 → E} (ha : Good p a) (hy : Good p y)
    (ha' : Good p a') (hy' : Good p y') (k : ℤ) (j : ℕ)
    (ad : ∀ l, j ≤ l+1 → Price q (a l - a' l))
    (yd : ∀ l, j < l → Price q (y l - y' l)) :
    Price q (improve k a y j - improve k a' y' j) := by
  have dd (l) (hl : j ≤ l) : Price q (d k a y l - d k a' y' l) := by
    cases l with
    | zero => rw [d, d, sub_self]; exact .zero
    | succ l =>
      rw [d, d, ← smul_sub, sub_sub_sub_comm]
      exact price_mul (gap_prop k).2.2 ((ad l hl).sub (yd _ (by omega)))
  have dz : Price q (z k a y j - z k a' y' j) := by
    rw [z, z, ← smul_sub, sub_sub_sub_comm]
    exact price_mul (gap_prop k).2.1 ((dd _ (by omega)).sub (yd _ (by omega)))
  rw [improve, improve, add_sub_add_comm,
    ← (rt k).sub (good_z ha hy k j).sm (good_z ha' hy' k j).sm,
    ← (good_d ha hy k j).Psub (good_d ha' hy' k j)]
  exact ((rt k).price ((good_z ha hy k j).sub (good_z ha' hy' k j)).sm dz).add
    (((good_d ha hy k j).sub (good_d ha' hy' k j)).price_proj k (dd j le_rfl))

include er in
lemma improve_zero (k : ℤ) (j : ℕ) :
    improve k (0 : ℕ → KS2 → E) 0 j = 0 := by
  have hd (l : ℕ) : d k (0 : ℕ → KS2 → E) 0 l = 0 := by cases l <;> simp [d]
  rw [improve, z, hd, hd, Pi.zero_apply, sub_self, smul_zero, (rt k).zero, Pzero, add_zero]

lemma price_improve (ha : Good p a) (hy : Good p y) (k : ℤ) (j : ℕ)
    (ba : ∀ l, j ≤ l+1 → Price q (a l)) (by' : ∀ l, j < l → Price q (y l)) :
    Price q (improve k a y j) := by
  have := improve_dist ha hy good_zero good_zero (q := q) k j
  simp only [Pi.zero_apply, improve_zero, sub_zero] at this
  exact this ba by'

def iterate (k : ℤ) (a : ℕ → KS2 → E) : ℕ → ℕ → KS2 → E
  | 0 => 0
  | i+1 => improve k a (iterate k a i)

lemma good_iterate (ha : Good p a) (hp : 0 ≤ p) (k : ℤ) (i : ℕ) :
    Good p (iterate k a i) := by
  induction i with
  | zero => rw [iterate]; exact good_zero
  | succ i ih => rw [iterate]; exact good_improve ha ih hp k

lemma price_iterate (ha : Good p a) (hp : 0 ≤ p) (k : ℤ) (i j : ℕ)
    (ba : ∀ l, j ≤ l+1 → Price q (a l)) :
    Price q (iterate k a i j) := by
  induction i generalizing j with
  | zero => rw [iterate]; exact .zero
  | succ i ih =>
    rw [iterate]
    exact price_improve ha (good_iterate ha hp _ i) k j ba
      (fun _ hl => ih _ (fun l hl' => ba l (hl.le.trans hl')))

lemma dist_iterate (ha : Good p a) (hp : 0 ≤ p) (k : ℤ)
    (i j : ℕ) (ba : ∀ l, j+i ≤ l+1 → Price q (a l)) {m : ℕ} (hm : i ≤ m) :
    Price q (iterate k a m j - iterate k a i j) := by
  induction i generalizing m j with
  | zero =>
    rw [show iterate k a 0 = 0 by rw [iterate], Pi.zero_apply, sub_zero]
    exact price_iterate ha hp k m j ba
  | succ i ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [iterate, iterate]
    apply improve_dist ha (good_iterate ha hp _ m) ha (good_iterate ha hp _ i)
    · intro _ _; rw [sub_self]; exact .zero
    · intro _ hl; exact ih _ (fun l hl' => ba l (by omega)) (by omega)

def answer (k : ℤ) (a : ℕ → KS2 → E) (j : ℕ) : KS2 → E :=
  Classical.epsilon fun v => Convs (fun i => iterate k a i j) v

variable {X S : Type} [Reps X S] {U : Set X} {A : X → ℕ → KS2 → E}

namespace Rapid

variable (h : Rapid p U A) (hp : 0 ≤ p) {x : X} (hx : x ∈ U)
include h hx

lemma good : Good p (A x) := h.reg _ hx

include hp

lemma conv (k : ℤ) (j : ℕ) :
    Convs (fun i => iterate k (A x) i j) (answer k (A x) j) := by
  refine Classical.epsilon_spec (PriceCauchy.complete ?_)
  intro q
  obtain ⟨i, hi⟩ := h.tail hx q
  have d {m} := dist_iterate (m := m) (h.good hx) hp k (q := q) (i+1) j
    (fun l hl => hi l (by omega))
  exact ⟨i+1, fun _ hm _ hn => (d hm).sub_trans (d hn).sub_symm⟩

lemma dist (k : ℤ) {i : ℕ} (hi : ∀ l ≥ i, Price q (A x l))
    {m : ℕ} (hm : i < m) (j : ℕ) :
    Price q (answer k (A x) j - iterate k (A x) m j) :=
  (h.conv hp hx k j).sub_price ((eventually_ge_atTop m).mono fun _ hn =>
    dist_iterate (h.good hx) hp k m j (fun l hl => hi l (by omega)) hn)

lemma price_answer (k : ℤ) (j : ℕ) (ba : ∀ l, j ≤ l+1 → Price q (A x l)) :
    Price q (answer k (A x) j) :=
  (h.conv hp hx k j).price (Eventually.of_forall fun m =>
    price_iterate (h.good hx) hp k m j ba)

lemma good_answer (k : ℤ) : Good p (answer k (A x)) := by
  intro j
  refine RegularZ.limit (fun q => ?_)
  obtain ⟨m, hm⟩ := (h.conv hp hx k j q).exists
  exact ⟨_, good_iterate (h.good hx) hp k m j, fun n _ => hm n⟩

lemma solution (k : ℤ) :
    op k (answer k (A x)) = A x ∧ pk k (answer k (A x) 0) = 0 := by
  have ga := h.good hx
  have gy := h.good_answer hp hx k
  apply correct ga gy hp
  funext j
  apply eq_of_price
  intro q
  obtain ⟨i, hi⟩ := h.tail hx q
  refine Price.sub_trans ?_ (h.dist hp hx k hi (by omega : i < i+2) j).sub_symm
  rw [iterate]
  apply improve_dist ga gy ga (good_iterate ga hp _ (i+1))
  · intro _ _; rw [sub_self]; exact .zero
  · intro l _; exact h.dist hp hx k hi (Nat.lt_succ_self i) l

omit hx

omit h hp in
lemma plug {g : K → X → KS2 → E} {T : Set K} {n : K}
    (hg : LiftsOn (fun v => g v.2.1 v.1 v.2.2) (U ×ˢ (T ×ˢ Set.univ))) (hn : n ∈ T) :
    LiftsOn (fun v => g n v.1 v.2) (U ×ˢ Set.univ) :=
  hg.comp (LiftsOn.id.fst.pair ((LiftsOn.const n).pair LiftsOn.id.snd))
    (fun _ hv => ⟨hv.1, hn, hv.2⟩)

omit h hp in
lemma lifts_proj {g : X → KS2 → E} (hg : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ)) (k : ℤ) :
    LiftsOn (fun v => pk k (g v.1) v.2) (U ×ˢ Set.univ) :=
  plug (g := fun l x => KS2.project l (g x)) ((pt).liftsOn_project_param hg) (label k).2

lemma lifts_iterate (k : ℤ) (m j : ℕ) :
    LiftsOn (fun v => iterate k (A v.1) m j v.2) (U ×ˢ Set.univ) := by
  induction m generalizing j with
  | zero =>
    simp only [iterate, Pi.zero_apply]
    exact .const _
  | succ m ih =>
    let Y (x : X) := iterate k (A x) m
    let V : Set (X × KS2) := U ×ˢ Set.univ
    have hd (l) : LiftsOn (fun v => d k (A v.1) (Y v.1) l v.2) V := by
      cases l with
      | zero => exact LiftsOn.const (0:E)
      | succ l => exact (LiftsOn.const (gap k)⁻¹).smul ((h.lifts l).sub (ih (l+2)))
    have hz : LiftsOn (fun v => z k (A v.1) (Y v.1) j v.2) V :=
      (LiftsOn.const (gap k)).smul ((hd (j+1)).sub (ih (j+1)))
    simp only [iterate, improve, Pi.add_apply]
    refine ((rt k).liftsOn (f := fun x => z k (A x) (Y x) j) hz
      (r := p) (fun x hx => ?_)).add ?_
    · exact good_z (h.good hx) (good_iterate (h.good hx) hp k m) k j
    · exact lifts_proj (g := fun x => d k (A x) (Y x) j) (hd j) k

lemma rapid_answer (k : ℤ) : Rapid p U (fun x => answer k (A x)) where
  reg _ hx := h.good_answer hp hx k
  bounded x hx :=
    let ⟨q, hq⟩ := h.bounded x hx
    ⟨q, fun j => h.price_answer hp hx k j (fun l _ => hq l)⟩
  lifts j := by
    apply lifts_of_local
    intro q
    obtain ⟨P, hd, hc, hb⟩ := h.rate q
    exact ⟨_, _, fun i => (hd i).comp LiftsOn.id.fst (fun _ hv => hv.1),
      fun i => h.lifts_iterate hp k (i+1) j, fun _ hv => hc _ hv.1,
      fun i v hv hi => h.dist hp hv.1 k (hb i _ hv.1 hi) (Nat.lt_succ_self i) j v.2⟩
  rate q := by
    obtain ⟨P, hd, hc, hb⟩ := h.rate q
    refine ⟨fun i x => 0 < i ∧ P (i-1) x, fun i => (DetectOn.const _).and (hd _), ?_, ?_⟩
    · intro x hx; obtain ⟨i, hi⟩ := hc x hx; exact ⟨i+1, Nat.succ_pos i, hi⟩
    · intro i x hx hi j hj
      exact h.price_answer hp hx k j (fun l hl => hb _ x hx hi.2 l (by omega))

end Rapid

/-- The only ambiguity among solutions would be a constant-in-log kernel term. -/
lemma kernel (hy : Good p y) (hp : 0 ≤ p)
    (ht : ∀ q, ∃ i, ∀ j ≥ i, Price q (y j)) (h : op k y = 0) :
    KS2.HasDegree (ell k) (y 0) ∧ ∀ j, y (j+1) = 0 := by
  have van (j) : y (j+1) = 0 := by
    apply eq_of_price
    intro q
    obtain ⟨i, hi⟩ := ht q
    have aux (m j : ℕ) (hm : i ≤ j+1+m) : Price q (y (j+1)) := by
      induction m generalizing j with
      | zero => exact hi _ hm
      | succ m ih =>
        rw [step_back good_zero hy hp h]
        apply price_improve good_zero hy
        · intro _ _; exact .zero
        · rintro (_|l) hl
          · omega
          · exact ih _ (by omega)
    rw [sub_zero]
    exact aux i j (by omega)
  have eq : L k (y 0) = 0 := by
    have := congrFun h 0
    simpa only [op, van, smul_zero, add_zero, Pi.zero_apply] using this
  have := (hy 0).split eq
  rw [(rt k).zero, zero_add] at this
  exact ⟨⟨(hy 0).lifts, this.symm⟩, van⟩

/-! ### Harmonic notes -/

open Reed

variable [EarTheory] [AxK.Theory] [AFTheory] [ElemTheory]
  [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
variable {s t u v : KV 4 → E} {x : KV 4}

lemma rapid_const (h : Note p k u) (hp : 0 ≤ p) :
    Rapid p (Set.univ : Set K) (fun _ => seq k u) :=
  rapid_seq hp (fun _ _ => h)
    (h.lifts.comp LiftsOn.id.snd (fun _ hv => hv.2))

include er in
lemma seq_zero (k : ℤ) : seq k (0 : KV 4 → E) = 0 := by
  have hf : Note 0 k (0 : KV 4 → E) := .zero
  exact eq_of_price fun p => by
    rw [sub_zero]; exact (price_seq hf le_rfl).mpr InTune.zero

lemma seq_harm (h : Note p k u) (hp : 0 ≤ p) (hh : Harmonic u) :
    KS2.HasDegree (ell k) (restrict u) ∧ ∀ j, seq k u (j+1) = 0 :=
  let hr := rapid_const h hp
  let hx : (0:K) ∈ Set.univ := trivial
  kernel (k := k) (y := seq k u) (hr.good hx) hp (hr.tail hx) (by
    rw [← seq_lap h hp, seq_eq hh, seq_zero])

lemma euler_harm (hh : Harmonic u) (h : Note p k u) (hp : 0 ≤ p) (hx : x ∈ punctured) :
    euler u x = (k:K) • u x :=
  sub_eq_zero.mp (seq_inj (note_lower h hp) hp
    (show Note p k (0 : KV 4 → E) from .zero) hp (by
      rw [seq_zero]
      exact funext fun j => (seq_harm h hp hh).2 j) hx)

lemma hom (hh : Harmonic u) (h : Note p k u) (hp : 0 ≤ p) (hx : x ∈ punctured) :
    u x = srad x ^ k • restrict u (angle x) := by
  let n := angle x
  obtain ⟨c, hc⟩ : ∃ c, Down k u n c := h.tone n
  have hz := (seq_harm h hp hh).2
  have tc := Neck.Tate.const (restrict u n)
  have eq : Set.EqOn c (fun _ => restrict u n) Neck.logDisk := by
    apply hc.1.ext tc
    refine hc.1.arc.eqOn_of_coeffZ tc.arc fun j => ?_
    rw [seq_coeff h hp hc]
    cases j with
    | zero =>
      rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, coeffZ_zero]
      rfl
    | succ j => rw [hz j, Pi.zero_apply, smul_zero, coeffZ_const_succ]
  rw [← ray_eq (h.sta _ hx), hc.2 _ hx, eq (Price.log _)]

lemma note_harm (hh : Harmonic u) (h : Note p k u) (hp : 0 ≤ p) : Note 0 k u := by
  have hr := reg_deg (seq_harm h hp hh).1 le_rfl
  have hc : Note.Coeff 0 (fun n (_ : K) => restrict u n) := by
    obtain ⟨q, hq⟩ := h.bounded
    exact ⟨fun _ => .const _,
      hr.regular.liftsOn.comp LiftsOn.id.fst (fun _ hv => hv.1),
      fun _ _ n => hr.regular.hol n trivial,
      q, fun n _ _ => (price_seq h hp).mpr hq 0 n⟩
  exact (hc.note_make le_rfl k).congr le_rfl (fun _ hx => (hom hh h hp hx).symm)

lemma degree_zero (hh : Harmonic u) (h : Note p 0 u) (hp : 0 ≤ p) :
    ∃ c, ∀ x ∈ punctured, u x = c := by
  have d := (seq_harm h hp hh).1
  rw [show ell 0 = 0 by rfl, Nat.cast_zero, (pt).deg_zero] at d
  obtain ⟨c, hc⟩ := d
  exact ⟨c, fun _ hx => by rw [hom hh h hp hx, zpow_zero, one_smul, hc]⟩

lemma degree_neg_one (hh : Harmonic u) (h : Note p (-1) u) (hp : 0 ≤ p) :
    ∃ c, ∀ x ∈ punctured, u x = (srad x)⁻¹ • c := by
  have d := (seq_harm h hp hh).1
  rw [show ell (-1) = 0 by rfl, Nat.cast_zero, (pt).deg_zero] at d
  obtain ⟨c, hc⟩ := d
  exact ⟨c, fun _ hx => by rw [hom hh h hp hx, zpow_neg, zpow_one, hc]⟩

lemma degree_one (hh : Harmonic u) (h : Note p 1 u) (hp : 0 ≤ p) :
    ∃ c : Fin 3 → E, ∀ x ∈ punctured, u x = ∑ i : Fin 3, x i.succ • c i := by
  have d := (seq_harm h hp hh).1
  rw [show ell 1 = 1 by rfl, Nat.cast_one, (pt).deg_one] at d
  obtain ⟨c, hc⟩ := d
  refine ⟨c, fun x hx => ?_⟩
  rw [hom hh h hp hx, zpow_one, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_assoc, show srad x • (angle x).1 i = x i.succ from congrFun (Reed.dir_eq x) i]

lemma harmonic_D (hh : Harmonic u) (h : Note p k u) (i) : Harmonic (D i u) := by
  intro x hx
  rw [← Dlap (h.holAt _ hx), Deq (near_eq hh hx)]
  exact difZ_const ..

/-! ### Normalized solution -/

lemma unique {p' : ℝ} (h : Solves p k s u) (hp : 0 ≤ p)
    (h' : Solves p' k s v) : Set.EqOn u v punctured := by
  have hn : Note (max p p') k (u-v) :=
    (h.note.mono (le_max_left ..)).sub (h'.note.mono (le_max_right ..))
  have hh : Harmonic (u-v) := fun _ hx =>
    (lap_sub (h.note.holAt _ hx) (h'.note.holAt _ hx)).trans
      (sub_eq_zero.mpr ((h.lap_eq hx).trans (h'.lap_eq hx).symm))
  have hn0 : 0 ≤ max p p' := le_max_of_le_left hp
  have r : restrict (u-v) = 0 := by
    rw [← (seq_harm hn hn0 hh).1.2,
      show restrict (u-v) = restrict u - restrict v from rfl,
      (pt).project_sub (restrict_reg h.note).liftsOn (restrict_reg h'.note).liftsOn,
      h.normalized, h'.normalized, sub_self]
  intro x hx
  apply sub_eq_zero.mp
  rw [← Pi.sub_apply, hom hh hn hn0 hx, r, Pi.zero_apply, smul_zero]

lemma is_poisson (h : Solves p k s u) (hp : 0 ≤ p) : Set.EqOn u (poisson k s) punctured := by
  let P (v : KV 4 → E) := ∃ p : ℝ, 0 ≤ p ∧ Solves p k s v
  obtain ⟨p', _, h'⟩ : P (Classical.epsilon P) := Classical.epsilon_spec ⟨u, p, hp, h⟩
  intro x hx
  rw [poisson, Set.indicator_of_mem hx]
  exact unique h hp h' hx

def model (k : ℤ) (s : KV 4 → E) : KV 4 → E := synth k (answer k (seq (k-2) s))

lemma seq_model (hs : Note p (k-2) s) (hp : 0 ≤ p) :
    seq k (model k s) = answer k (seq (k-2) s) :=
  ((rapid_const hs hp).rapid_answer hp k).seq_synth hp (Set.mem_univ 0) k

lemma model_solves (hs : Note p (k-2) s) (hp : 0 ≤ p) : Solves p k s (model k s) := by
  have hr := rapid_const hs hp
  have hx : (0:K) ∈ Set.univ := trivial
  have hn : Note p k (model k s) := (hr.rapid_answer hp k).note_synth hp hx k
  have he := hr.solution hp hx k
  refine ⟨hn, seq_inj (hn.lap hp) hp hs hp ?_, ?_⟩
  · rw [seq_lap hn hp, seq_model hs hp]
    exact he.1
  · change pk k (seq k (model k s) 0) = 0
    rw [seq_model hs hp]
    exact he.2

lemma poisson_eq (hs : Note p (k-2) s) (hp : 0 ≤ p) :
    Set.EqOn (model k s) (poisson k s) punctured :=
  is_poisson (model_solves hs hp) hp

lemma poisson_solves (hs : Note p (k-2) s) (hp : 0 ≤ p) :
    Solves p k s (poisson k s) := by
  have h := model_solves hs hp
  have he := poisson_eq hs hp
  refine ⟨h.note.congr hp he,
    fun _ hx => (lap_congr (near_eq he.symm hx)).trans (h.lap_eq hx), ?_⟩
  have e : restrict (model k s) = restrict (poisson k s) := funext fun n => he (unit n)
  rw [← e, h.normalized]

lemma price_poisson (hs : Note p (k-2) s) (hp : 0 ≤ p) (hq : InTune (k-2) q s) :
    InTune k q (poisson k s) := by
  rw [← price_seq (poisson_solves hs hp).note hp, ← seq_eq (poisson_eq hs hp),
    seq_model hs hp]
  exact fun j => (rapid_const hs hp).price_answer hp (Set.mem_univ 0) k j
    (fun l _ => (price_seq hs hp).mpr hq l)

lemma lifts_poisson {s : X → KV 4 → E} (hp : 0 ≤ p)
    (hs : ∀ x ∈ U, Note p (k-2) (s x)) (hl : LiftsOn (Function.uncurry s) (U ×ˢ punctured)) :
    LiftsOn (fun v => poisson k (s v.1) v.2) (U ×ˢ punctured) :=
  (((rapid_seq hp hs hl).rapid_answer hp k).lifts_synth k).congr
    (fun _ hv => poisson_eq (hs _ hv.1) hp hv.2)

/-! ### Naturality -/

lemma poisson_out (hx : x ∉ punctured) : poisson k s x = 0 :=
  Set.indicator_of_notMem hx _

lemma poisson_add (hs : Note p (k-2) s) (ht : Note p (k-2) t) (hp : 0 ≤ p) :
    poisson k (s+t) = poisson k s + poisson k t := by
  have h₁ := poisson_solves hs hp
  have h₂ := poisson_solves ht hp
  have h : Solves p k (s+t) (poisson k s + poisson k t) := by
    refine ⟨h₁.note.add h₂.note, fun x hx => ?_, ?_⟩
    · exact (lap_add (h₁.note.holAt x hx) (h₂.note.holAt x hx)).trans
        (congrArg₂ (·+·) (h₁.lap_eq hx) (h₂.lap_eq hx))
    · change pk k (restrict (poisson k s) + restrict (poisson k t)) = 0
      rw [(pt).project_add (restrict_reg h₁.note).liftsOn (restrict_reg h₂.note).liftsOn,
          h₁.normalized, h₂.normalized, add_zero]
  funext x
  by_cases hx : x ∈ punctured
  · exact (is_poisson h hp hx).symm
  · rw [Pi.add_apply, poisson_out hx, poisson_out hx, poisson_out hx, add_zero]

variable {F T : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [Reps F T] [AddCommGroup T] [Module ℝ T] [RepsCart F T]

lemma project_L (L : E →ₗ[K] F) (g : KS2 → E) (k : ℤ) (n : KS2) :
    pk k (fun m => L (g m)) n = L (pk k g n) := by
  unfold KS2.project
  rw [map_integralZ]
  simp only [map_smul]

lemma poisson_L (hs : Note p (k-2) s) (hp : 0 ≤ p) (L : E →ₗ[K] F) (x) :
    poisson k (fun y => L (s y)) x = L (poisson k s x) := by
  have h := poisson_solves hs hp
  have h' : Solves p k (fun y => L (s y)) (fun y => L (poisson k s y)) := by
    refine ⟨h.note.linear L, fun y hy =>
      (lap_lin (h.note.holAt y hy) L).trans (congrArg L (h.lap_eq hy)), ?_⟩
    funext n
    exact (project_L L (restrict (poisson k s)) k n).trans (by
      rw [h.normalized, Pi.zero_apply, map_zero, Pi.zero_apply])
  by_cases hx : x ∈ punctured
  · exact (is_poisson h' hp hx).symm
  · rw [poisson_out hx, poisson_out hx, map_zero]

lemma poisson_congr (h : Set.EqOn s t punctured) :
    poisson k s = poisson k t := by
  have e (u) (p) : Solves p k s u ↔ Solves p k t u :=
    ⟨fun h' => { h' with lap_eq := h'.lap_eq.trans h },
     fun h' => { h' with lap_eq := h'.lap_eq.trans h.symm }⟩
  unfold poisson
  simp only [e]

lemma poisson_action (hs : Note p (k-2) s) (hp : 0 ≤ p)
    {Q : KMat 3 3} (hQ : Qᵀ * Q = 1) (x) :
    poisson k (fun y => s (action Q y)) x = poisson k s (action Q x) := by
  have mem (y) : action Q y ∈ punctured ↔ y ∈ punctured := by
    change 0 < srad _ ↔ 0 < srad _
    rw [action_rad hQ]
  have h := poisson_solves hs hp
  let rot (n : KS2) : KS2 := ⟨Q *ᵥ n.1, by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec]
    rw [hQ, Matrix.one_mulVec]
    exact n.2⟩
  have h' : Solves p k (fun y => s (action Q y)) (fun y => poisson k s (action Q y)) := by
    refine ⟨h.note.comp_action hp hQ, ?_, ?_⟩
    · intro y hy
      exact (lap_act (h.note.holAt _ ((mem y).mpr hy)) hQ).trans
        (h.lap_eq ((mem y).mpr hy))
    · have e : restrict (fun y => poisson k s (action Q y)) =
          restrict (poisson k s) ∘ rot := by
        funext n
        simp only [restrict, action, ktx_zero, ksp_ktx, rot, Function.comp_apply]
      rw [e, (pt).project_orthogonal Q rot (restrict_reg h.note).liftsOn hQ
        (fun _ => rfl), h.normalized]
      rfl
  by_cases hx : x ∈ punctured
  · exact (is_poisson h' hp hx).symm
  · rw [poisson_out hx, poisson_out ((mem x).not.mpr hx)]

end

/-! ### Sending arcs by linear interpolation -/

section

variable [Zoom] [ArcTheory] {E F : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    [Cart E] [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]

lemma arc_transfer {ι : Type} {f : K → ι → E} {g : K → F} (R : (ι → E) → F → Prop)
    (ha : ∀ ⦃x y a b⦄, R x a → R y b → R (x+y) (a+b))
    (hs : ∀ ⦃x a⦄, R x a → ∀ c : K, R (c • x) (c • a))
    (hh : ∀ p, ∃ q, ∀ x a, R x a → (∀ i, Price q (x i)) → Price p a)
    (hfg : ∀ t ∈ delta, R (f t) (g t))
    (harc : ∀ i, Arc (fun t => f t i)) (hb : ∀ t ∈ delta, ∃ q, ∀ i, Price q (f t i)) :
    Arc g := by
  apply arc_of_linear harc hb
  intro p; obtain ⟨q, hq⟩ := hh p
  refine ⟨q, fun n t u c ht hu _ hm => ?_⟩
  have rel (s : Finset (Fin n)) :
      R (f t - ∑ j ∈ s, c j • f (u j)) (g t - ∑ j ∈ s, c j • g (u j)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, sub_zero] using hfg t ht
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, sub_add_eq_sub_sub_swap,
        sub_add_eq_sub_sub_swap (g t)]
      simpa only [neg_smul, sub_eq_add_neg] using ha ih (hs (hfg _ (hu i)) (-c i))
  exact hq _ _ (rel Finset.univ)
    (fun i => by simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using hm i)

lemma arc_weight {k l : ℤ} {f : K → KV 4 → E} {q : ℝ}
    {P : (KV 4 → E) → Prop} {S : (KV 4 → E) → KV 4 → F}
    (ha : ∀ u v, P u → P v → P (u+v) ∧ S (u+v) = S u + S v)
    (hs : ∀ u, P u → ∀ c : K, P (c • u) ∧ S (c • u) = c • S u)
    (hp : ∀ p u, P u → InTune k p u → InTune l p (S u))
    (hf : ∀ t ∈ delta, P (f t)) (hb : ∀ t ∈ delta, InTune k q (f t))
    (harc : ∀ x ∈ punctured, Arc (fun t => f t x)) (x) (hx : x ∈ punctured) :
    Arc (fun t => S (f t) x) := by
  let scale (u : KV 4 → E) (i : punctured) := srad i ^ (-k) • u i
  let a := srad x ^ (-l)
  let R (v : punctured → E) (b : F) := ∃ u, P u ∧ v = scale u ∧ b = a • S u x
  suffices Arc (fun t => a • S (f t) x) by
    have ne : a ≠ 0 := zpow_ne_zero _ (ne_of_gt hx)
    simpa only [inv_smul_smul₀ ne] using (Arc.const a⁻¹).smul this
  apply arc_transfer (f := fun t => scale (f t)) R
  · rintro _ _ _ _ ⟨u, hu, rfl, rfl⟩ ⟨v, hv, rfl, rfl⟩
    exact ⟨u+v, (ha u v hu hv).1, funext fun i => (smul_add ..).symm, by
      rw [(ha u v hu hv).2, Pi.add_apply, smul_add]⟩
  · rintro _ _ ⟨u, hu, rfl, rfl⟩ c
    exact ⟨c • u, (hs u hu c).1, funext fun i => smul_comm .., by
      rw [(hs u hu c).2, Pi.smul_apply, smul_comm]⟩
  · intro p
    refine ⟨p, ?_⟩
    rintro _ _ ⟨u, hu, rfl, rfl⟩ h
    exact hp p u hu (fun y hy => h ⟨y, hy⟩) x hx
  · exact fun t ht => ⟨f t, hf t ht, rfl, rfl⟩
  · exact fun i => (Arc.const _).smul (harc i i.2)
  · exact fun t ht => ⟨q, fun i => hb t ht i i.2⟩

end

theorem poissonTheory [ArcTheory] [KmanTheory]
    [KS2.Peter] [KS2.SphereTheory]
    [EarTheory] [AxK.Theory] [AFTheory] [ElemTheory]
    [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory] :
    PoissonTheory where
  euler_radial := radial
  lap_polar := lap_polar_aux
  lap_action := lap_act
  homogeneous hh h hp _ hx := hom hh h hp hx
  euler_eq hh h hp _ hx := euler_harm hh h hp hx
  degree hh h hp := (seq_harm h hp hh).1
  note_zero := note_harm
  degree_zero := degree_zero
  degree_neg_one := degree_neg_one
  degree_one := degree_one
  D hh h _ := harmonic_D hh h
  solves := poisson_solves
  eq_poisson := is_poisson
  price_poisson := price_poisson
  poisson_add := poisson_add
  poisson_linear := poisson_L
  poisson_action h hp hQ := poisson_action h hp hQ
  poisson_congr := poisson_congr
  lifts_poisson hp h _ := lifts_poisson hp h
  arc_poisson hp hf hb harc := arc_weight
    (fun _ _ hu hv => ⟨hu.add hv, poisson_add hu hv hp⟩)
    (fun _ hu c => ⟨hu.const_smul c, funext (poisson_L hu hp (c • LinearMap.id))⟩)
    (fun _ _ hu => price_poisson hu hp)
    hf hb harc

/-! ### Jet estimate -/

section

variable [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {f : KV 4 → E} {x v : KV 4} {q : ℝ}

lemma dif_price [ArcTheory] (hf : HolAt f x) (hd : ∀ i, Price q (D i f x)) (hv : Price 0 v) :
    Price q (difZ f x v) := by
  have e : ∑ i, v i • (Pi.single i (1:K) : KV 4) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e, hf.difZ_dir_sum]
  apply Price.sum
  intro i _
  rw [hf.difZ_dir_smul]
  simpa only [zero_add, Cal.D_zoom] using (hv i).smul (hd i)

variable [AxK.Theory]

lemma D0 (h : StationaryAt f x) : D 0 f x = 0 := by
  rw [Cal.D_zoom]
  refine (difZ_congr_line ?_).trans (difZ_const (x := x) (v := dt) (f x))
  have e : dt = Pi.single 0 (1:K) := by ext i; fin_cases i <;> simp [dt]
  exact Eventually.of_forall fun t => by simpa only [shiftT_eq_add_smul, e] using h t

open Ext.Ell
open Ext.Ell.Reg (JetPrice kLap kLap_one jetPrice_kLap)

variable [EarTheory] [AFTheory] [KEllTheory] {R : Type}
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {p s : ℝ} {k : ℤ}

lemma jet_price (h : Note p k f) (hp : 0 ≤ p) (hf : InTune k q f)
    (hl : InTune (k-2) q (lap f)) (hs : ExactPrice (-s) (srad x)) :
    JetPrice (-s) (q-k*s) f x := by
  have e := discAF_eq hs 0
  rw [zero_sub] at e
  have hr {y} (hy : y ∈ disc (-s) x) : ExactPrice (-s) (srad y) :=
    cost_discAF hs le_rfl (by rwa [e])
  have pos {y} (hy : y ∈ disc (-s) x) : y ∈ punctured :=
    lt_of_le_of_ne (srad_nonneg _) (hr hy).ne_zero.symm
  apply jetPrice_kLap .one (h.lifts.mono (@pos))
  · exact ⟨p-s, fun y hy => (discAF_eq (hr hy) p) ▸ h.hol y (pos hy)⟩
  · exact fun y hy => inTune_iff.mp hf y (pos hy) _ (hr hy)
  · intro y hy
    rw [kLap_one, Fin.sum_univ_succ,
      D0 ((h.D hp 0).sta y (pos hy)), zero_add, ← lap_apply,
      show q-k*s - 2*(-s) = q - ((k-2 : ℤ):ℝ)*s by push_cast; ring]
    exact inTune_iff.mp hl y (pos hy) _ (hr hy)

end

theorem noteElliptic [AxK.Theory] [ArcTheory] [EarTheory] [AFTheory] [Ext.Ell.KEllTheory] :
    NoteElliptic where
  grad h hp hf hl i := inTune_iff.mpr fun _ _ s hs =>
    ((jet_price h hp hf hl hs).d i).mono (by push_cast; exact le_of_eq (by ring))
  hess h hp hf hl i j := inTune_iff.mpr fun _ _ s hs =>
    ((jet_price h hp hf hl hs).dd i j).mono (by push_cast; exact le_of_eq (by ring))
  jet h hp hf hl x hx s hs n hn v hv := by
    have h' := h.holAt x hx
    have hj := jet_price h hp hf hl hs
    interval_cases n
    · rw [iterZ_zero]
      exact hj.val.mono (by push_cast; exact le_of_eq (by ring))
    · simp only [iterZ_succ, iterZ_zero]
      exact (dif_price h' hj.d (hv _)).mono (by push_cast; exact le_of_eq (by ring))
    · simp only [iterZ_succ, iterZ_zero]
      refine dif_price (h'.holAt_difZ_const _) (fun i => ?_) (hv _)
      rw [Cal.D_zoom, h'.difZ_comm]
      exact (dif_price (holD h' i) (fun j => hj.dd j i) (hv _)).mono
        (by push_cast; exact le_of_eq (by ring))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Tip.Harmonics.poissonTheory
  SmoothBranching.ADS.Screen.Tip.Harmonics.noteElliptic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Harmonics
