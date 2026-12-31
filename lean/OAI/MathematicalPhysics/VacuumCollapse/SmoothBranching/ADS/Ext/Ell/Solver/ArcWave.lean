module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.LocalSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegKEll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Analytic perturbations of a compact elliptic estimate

This file works on the zoom field. First we prove that under a sliding
motion (analytic in the parameter and the point, on one disc) all
derivatives inherit analyticity in the motion parameter, assuming values
do (`MoveTheory`).

Then we prove a core local elliptic bootstrap for analyticity. The unknown
is a second jet, and we have a family of compactly supported changes of
the underlying function. A fixed elliptic contraction of the second
derivative of this function is given in terms of the jet by a function
analytic also in the parameter and gaining in Price. We allow a similar
error between the jet and the true second jet, e.g. due to a change of
coordinates.

We improve approximability of the jet family to higher and higher price
by arcs on each smaller disc. The elliptic valuation estimate is applied
to interpolation residuals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Filter
open scoped Matrix

/-! ## Movement of derivatives -/

section Movement
variable [ArcTheory] [Zoom]
  {p w : ℝ} {x : KV 4} {V : K → KV 4 → KV 4}

omit [ArcTheory] in
theorem slide_arc (h : Slide p x V) {y} (hy : y ∈ disc p x) :
    Arc (fun t => V t y) :=
  h.hol (.pair .id (.const _)) fun _ ht => ⟨ht, hy⟩

omit [ArcTheory] in
theorem slide_space (h : Slide p x V) {t} (ht : t ∈ delta) :
    Hol (V t) (disc p x) :=
  fun _ hf d => h.hol (.pair (.const _) hf) fun _ hs => ⟨ht, d hs⟩

theorem slide_price (h : Slide p x V) {q : ℝ} (hq : 0 < q) {t} (ht : Price q t)
    {y} (hy : y ∈ disc p x) :
    Price (p+q) (V t y) := by
  have h' := (slide_arc h hy).price_sub
    (fun t ht => h.price t ht _ hy) (ht.high hq) zero_mem_delta (by simpa only [sub_zero] using ht)
  simpa only [h.zero _ hy, sub_zero] using h'

theorem slide_high (h : Slide p x V) {t} (ht : t ∈ delta) {y} (hy : y ∈ disc p x) :
    High p (V t y) :=
  let ⟨_, hq, ht⟩ := mem_delta.mp ht
  (slide_price h hq ht hy).high (lt_add_of_pos_right _ hq)

theorem slide_mem (h : Slide p x V) {t} (ht : t ∈ delta) {y} (hy : y ∈ disc p x) :
    y + V t y ∈ disc p x :=
  disc_subset hy (add_mem_disc (slide_high h ht hy))

theorem slide_nonexp (h : Slide p x V) {t} (ht : t ∈ delta)
    {y} (hy : y ∈ disc p x) {z} (hz : z ∈ disc p x) (d : z ∈ disc w y) :
    High w (V t z - V t y) := by
  simpa only [add_sub_cancel_left] using
    (slide_space h ht).high_sub_disc (h.price t ht) hz hy (mem_disc.mp d)

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {f : KV 4 → E}

theorem moves_dif (pw : p ≤ w) (hf : ∀ y ∈ disc p x, Hol f (disc w y))
    (h : Slide p x V) (m : Moves p x V f) (v : KV 4) :
    Moves p x V (fun y => difZ f y v) := by
  intro y hy
  refine arc_of_hasDifZ
    (fun t ht => ((hf _ (slide_mem h ht hy)).atZ (.disc ..)).hasDifZ v) ?_
  obtain ⟨r, hr⟩ := exists_price v
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) (w-r)] with s hs
  rw [sub_zero] at hs
  let goal (t : K) := y + V t y + s • v
  have ag : Arc goal := ((Arc.const y).add (slide_arc h hy)).add (.const _)
  have d : High w (s • v) := by
    simpa only [sub_add_cancel] using hs.smul_price hr
  have sub : disc w y ⊆ disc p x := (disc_anti pw).trans (disc_subset hy)
  have joint : Hol (fun q : K × KV 4 => f (q.2 + V q.1 q.2)) (delta ×ˢ disc w y) := by
    refine hol_prod (fun t ht => ?_) (fun z hz => (m z (sub hz)).hol)
    intro z az hz
    apply hf _ (slide_mem h ht hy)
      (az.add ((slide_space h ht) az (fun _ hu => sub (hz hu))))
    intro u hu
    rw [mem_disc, add_sub_add_comm]
    have zu := hz hu
    exact (mem_disc.mp zu).add (slide_nonexp h ht hy (sub zu) zu)
  let z (n : ℕ) (t : K) := (fun u => goal t - V t u)^[n] y
  have zstep (n t) : z (n+1) t = goal t - V t (z n t) :=
    Function.iterate_succ_apply' ..
  have zm (n : ℕ) {t} (ht : t ∈ delta) : z n t ∈ disc w y := by
    induction n with
    | zero => exact mem_disc_self
    | succ n ih =>
      rw [mem_disc, zstep, show goal t - V t (z n t) - y = s • v - (V t (z n t) - V t y)
        from by unfold goal; abel]
      exact d.sub (slide_nonexp h ht hy (sub ih) ih)
  have za (n) : Arc (z n) := by
    induction n with
    | zero => exact .const y
    | succ n ih =>
      rw [funext (zstep n)]
      exact ag.sub (h.hol (.pair .id ih) fun _ ht => ⟨ht, sub (zm _ ht)⟩)
  refine arc_of_convs
    (fun n => joint (.pair .id (za n)) fun _ ht => ⟨ht, zm _ ht⟩) (fun t ht => ?_)
  have mg : goal t ∈ disc p x :=
    disc_subset (slide_mem h ht hy) (add_mem_disc (d.mono pw))
  apply LimZ.cont _ ((hf _ mg).atZ (.disc ..)).contAtZ
  obtain ⟨q, hq, hqt⟩ := mem_delta.mp ht
  have step (n : ℕ) : Price (w+n*q) (z (n+1) t - z n t) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact (mem_disc.mp (zm 1 ht)).price
    | succ n ih =>
      rw [zstep (n+1)]
      nth_rw 2 [zstep n]
      rw [sub_sub_sub_cancel_left]
      have step := (slide_space h ht).price_sub_disc
        (fun _ => slide_price h hq hqt) (sub (zm _ ht)) (sub (zm _ ht)) ih
      exact step.sub_symm.mono (by rw [Nat.cast_succ, add_mul, one_mul]; exact le_of_eq (by abel))
  intro a
  obtain ⟨N, hN⟩ := exists_nat_gt ((a-w)/q)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [show z n t + V t (z n t) - goal t = z n t - z (n+1) t from by rw [zstep]; abel]
  exact (step n).sub_symm.mono
    (sub_le_iff_le_add'.mp ((div_le_iff₀ hq).mp (hN.le.trans (Nat.cast_le.mpr hn))))

theorem moves_iter (pw : p ≤ w) (hf : ∀ y ∈ disc p x, Hol f (disc w y))
    (h : Slide p x V) (m : Moves p x V f) (n) (v) :
    Moves p x V (fun y => iterZ n f y v) := by
  induction n with
  | zero => simpa only [iterZ_zero]
  | succ n ih =>
    simp only [iterZ_succ]
    exact moves_dif pw (fun y hy => (hf y hy).hol_iterZ_const (.disc ..) _ _) h (ih _) _

end Movement

theorem move [ArcTheory] : MoveTheory where
  deriv pw hf h m _ := moves_dif pw hf h m _
  iter := moves_iter

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Solver.move

/-! ## Analytic bootstrap

Abstract the approximation argument to a family `h t i`: think parameter t,
spatial point i on a patch. There is some "forcing" `f t i` valued in a second
space. The hypotheses split into:
* Pointwise gain: at each i, the dependence of f on h (and t) is analytic,
  and gains e.
* For the return direction we need a family-level principle. Differences at
  two parameter values should obey some linear relation, under which h is
  controlled in price by f.
-/

namespace Upgrade

variable [Zoom]
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {e q : ℝ}

/-- h is analytic to price q on each smaller disc. -/
def Approx (q : ℝ) (h : K → A) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ g : K → A, Arc g ∧ ∀ t ∈ delta, Price q (h (mon r * t) - g t)

/-- Gain condition for h ↦ f. -/
def Gain (e : ℝ) (h : K → A) (f : K → B) : Prop :=
  ∃ g : K × A → B,
    Hol g (delta ×ˢ {x | Price e x}) ∧
    (∀ t ∈ delta, ∀ x, Price e x → Price (e+e) (g (t,x))) ∧
    ∀ t ∈ delta, g (t,h t) = f t

private theorem goes {r : ℝ} (hr : 0 < r) {t : K} (ht : t ∈ delta) :
    mon r * t ∈ delta :=
  ((Price.mon r).mul (mem_delta.mp ht).price).high (by rwa [add_zero])

/-- On an open disc a priced analytic function enjoys a Lipschitz inequality
scaled by the price of the radius. Here is a closed-ball-at-zero version. -/
theorem price_sub_closed [ArcTheory] {p : ℝ} {f : A → B}
    (hf : Hol f {x | Price e x})
    (hp : ∀ x, Price e x → Price p (f x))
    {x y} (hx : Price e x) (hy : Price e y) (hd : Price q (x-y)) :
    Price (p + q - e) (f x - f y) := by
  rcases lt_or_ge e q with h | h
  · have sub : disc e y ⊆ {x | Price e x} := by
      intro z hz
      simpa only [Set.mem_ofPred, sub_add_cancel] using (mem_disc.mp hz).price.add hy
    exact (hf.mono sub).price_sub_disc (fun z hz => hp _ (sub hz)) (hd.high h) mem_disc_self hd
  · exact ((hp _ hx).sub (hp _ hy)).mono (by rw [add_sub_assoc]; simpa using h)

private theorem improve [ArcTheory] {h : K → A} {f : K → B}
    (he : ∀ t ∈ delta, Price e (h t))
    (hf : Gain e h f) (hq : e ≤ q) (ha : Approx q h) : Approx (q+e) f := by
  obtain ⟨g, hg, hp, eg⟩ := hf
  intro r hr
  obtain ⟨a, ah, d⟩ := ha r hr
  have pe (t) (ht : t ∈ delta) : Price e (a t) := by
    simpa only [sub_sub_cancel] using (he _ (goes hr ht)).sub ((d t ht).mono hq)
  refine ⟨_, hg (.pair (.mul (.const (mon r)) .id) ah) (fun t ht => ⟨goes hr ht, pe t ht⟩), ?_⟩
  intro t ht
  rw [← eg _ (goes hr ht)]
  have hz : Hol (fun x => g (mon r * t,x)) {x | Price e x} :=
    fun _ az zm => hg (.pair (.const _) az) (fun _ hd => ⟨goes hr ht, zm hd⟩)
  exact (price_sub_closed hz (hp _ (goes hr ht)) (he _ (goes hr ht)) (pe t ht) (d t ht)).mono
    (le_of_eq (by abel))

theorem arc_of_scaled {h : K → A} (ha : ∀ q, Approx q h) : Arc h := by
  refine Cart.arc_iff.mpr fun i r hr q => ?_
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  obtain ⟨g, hg, d⟩ := ha q s hs
  have hp := sub_pos.mpr hs'
  obtain ⟨P, hP⟩ := Cart.arc_iff.mp hg i _ hp q
  refine ⟨P.comp (Polynomial.X * Polynomial.C (mon s)⁻¹), ?_⟩
  intro t ht
  have ht' : Price (r-s) (t / mon s) := ht.div (ExactPrice.mon s).low
  have l := Cart.price_coord.mpr (d _ (ht'.high hp))
  rw [mul_div_cancel₀ _ (mon_pos s).ne', map_sub] at l
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    ← div_eq_mul_inv] using (l.apply i).sub_trans (hP _ ht')

theorem arc_of_dilation {h : K → A}
    (ha : ∀ r : ℝ, 0 < r → Arc (fun t => h (mon r * t))) :
    Arc h :=
  arc_of_scaled fun _ r hr => ⟨_, ha r hr, fun _ _ => by rw [sub_self]; exact .zero⟩

variable {ι : Type} {h : K → ι → A} {f : K → ι → B}

/-- A linear estimate on the whole family. -/
def Controls (h : K → ι → A) (f : K → ι → B) : Prop :=
  ∃ R : (ι → A) → (ι → B) → Prop,
    (∀ t ∈ delta, R (h t - h 0) (f t - f 0)) ∧
    (∀ a b c d, R a b → R c d → ∀ r : K, R (a - r • c) (b - r • d)) ∧
    ∀ a b q, R a b → (∀ i, Price q (b i)) → ∀ i, Price q (a i)

/-- Return the approximation of f via finite interpolation. -/
private theorem via_interp [ArcTheory] (hc : Controls h f)
    (hp : ∀ t ∈ delta, ∀ i, Price e (f t i)) (ha : ∀ i, Approx q (fun t => f t i)) :
    ∀ i, Approx q (fun t => h t i) := by
  obtain ⟨R, hr, lin, est⟩ := hc
  intro i r hr0
  obtain ⟨s, hs, hs'⟩ := exists_between hr0
  have hrs := sub_pos.mpr hs'
  -- approximation for f(t)-f(0)
  have aux (j) : ∃ g, Arc g ∧ ∀ t ∈ delta, Price q (f (mon s * t) j - f 0 j - g t) := by
    obtain ⟨a, ah, e⟩ := ha j _ hs
    refine ⟨_, ah.sub (.const (f 0 j)), fun t ht => ?_⟩
    rw [sub_sub_sub_cancel_right]
    exact e _ ht
  choose g hg d using aux
  obtain ⟨n, u, P, hu, small, he⟩ := arc_interp hg (by
    refine fun t ht => ⟨min e q, fun j => ?_⟩
    have pp := (hp _ (goes hs ht) j).sub (hp _ zero_mem_delta j)
    simpa only [sub_sub_cancel] using
      (pp.mono (min_le_left e q)).sub ((d j t ht).mono (min_le_right e q))) hrs q
  let v k := mon s * u k
  have vd (k) : v k ∈ delta := goes hs ((hu k).high hrs)
  refine ⟨fun t => h 0 i + ∑ k, (P k).eval (mon (r-s)*t) • (h (v k) i - h 0 i), ?_, ?_⟩
  · refine .add (.const _) (.sum fun k _ => .smul ?_ (.const _))
    exact (Arc.poly _).comp (.mul (.const _) .id) (fun _ ht => goes hrs ht)
  intro t ht
  rw [← sub_sub]
  let c k := (P k).eval (mon (r-s)*t)
  have aux (a : Finset (Fin n)) :
      R (h (mon r*t) - h 0 - ∑ k ∈ a, c k • (h (v k) - h 0))
        (f (mon r*t) - f 0 - ∑ k ∈ a, c k • (f (v k) - f 0)) := by
    induction a using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, sub_zero] using hr _ (goes hr0 ht)
    | @insert k a hm ih =>
      simpa only [Finset.sum_insert hm, sub_add_eq_sub_sub_swap] using
        lin _ _ _ _ ih (hr _ (vd k)) (c k)
  suffices h₁ : ∀ j, Price q
      ((f (mon r*t) - f 0 - ∑ k, c k • (f (v k) - f 0)) j) by
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using
      est _ _ _ (aux Finset.univ) h₁ i
  intro j
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  have lt : Price (r-s) (mon (r-s)*t) := by
    simpa only [add_zero] using (Price.mon _).mul (mem_delta.mp ht).price
  have d' := d j _ (goes hrs ht)
  rw [← mul_assoc, ← mon_add, add_sub_cancel] at d'
  refine d'.sub_trans ((he j _ lt).sub_trans ?_)
  rw [← Finset.sum_sub_distrib]
  refine .sum fun k _ => ?_
  rw [← smul_sub]
  exact ((small k _ lt).smul (d j _ ((hu k).high hrs)).sub_symm).mono
    (le_of_eq (zero_add _).symm)

/-- Combined bootstrap. -/
theorem arc [ArcTheory] (he : 0 < e)
    (hh : ∀ t ∈ delta, ∀ i, Price e (h t i))
    (hg : ∀ i, Gain e (fun t => h t i) (fun t => f t i))
    (hc : Controls h f) :
    ∀ i, Arc (fun t => h t i) := by
  have hp t (ht : t ∈ delta) i : Price (e+e) (f t i) := by
    obtain ⟨_, _, p, g⟩ := hg i
    dsimp only at g
    rw [← g _ ht]
    exact p _ ht _ (hh t ht i)
  have aux (n : ℕ) : ∀ i, Approx (e+n*e) (fun t => h t i) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact fun i _ hr => ⟨_, .const 0, fun _ ht => by
        rw [sub_zero]
        exact hh _ (goes hr ht) _⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      have hnon : e ≤ e + n*e := le_add_of_nonneg_right (by positivity)
      exact via_interp hc hp fun i =>
        improve (fun t ht => hh t ht i) (hg i) hnon (ih i)
  intro i
  apply arc_of_scaled
  intro q r hr
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-e)/e)
  obtain ⟨g, ag, pg⟩ := aux n i r hr
  exact ⟨g, ag, fun t ht => (pg t ht).mono (sub_le_iff_le_add'.mp ((div_le_iff₀ he).mp hn.le))⟩

end Upgrade

/-! ## The elliptic upgrade -/

abbrev Jet (E : Type) := E × (Fin 4 → E) × (Fin 4 → Fin 4 → E)

open Cal (D)
section Elliptic
variable [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]

def jet (f : KV 4 → E) (x : KV 4) : Jet E :=
  (f x, fun i => D i f x, fun i j => D i (D j f) x)

def lap (A : KMat 4 4) : Jet E →ₗ[K] E where
  toFun j := ∑ i, ∑ k, A i k • j.2.2 i k
  map_add' := by
    intro x y
    simp only [Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => smul_comm _ _ _

variable {x : KV 4} {f g : KV 4 → E}

private theorem D_one (f : KV 4 → E) (x : KV 4) (i) :
    D i f x = iterZ 1 f x (fun _ => Pi.single i 1) := by
  rw [iterZ_one]; rfl

private theorem D_two (f : KV 4 → E) (x : KV 4) (i j) :
    D i (D j f) x = iterZ 2 f x ![Pi.single i 1, Pi.single j 1] := by
  rw [iterZ_succ]; simp only [iterZ_one]; rfl

variable [Cart E] [ArcTheory]

theorem jet_sub (hf : HolAt f x) (hg : HolAt g x) :
    jet (fun y => f y - g y) x = jet f x - jet g x :=
  Prod.ext rfl (Prod.ext
    (funext fun i => by
      simp only [jet, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]
      rw [D_one, D_one, D_one, hf.iterZ_sub hg])
    (funext fun i => funext fun j => by
      simp only [jet, Prod.snd_sub, Pi.sub_apply]
      rw [D_two, D_two, D_two, hf.iterZ_sub hg]))

theorem jet_smul (hf : HolAt f x) (c : K) :
    jet (fun y => c • f y) x = c • jet f x :=
  Prod.ext rfl (Prod.ext
    (funext fun i => by
      simp only [jet, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply]
      rw [D_one, D_one, hf.iterZ_const_smul])
    (funext fun i => funext fun j => by
      simp only [jet, Prod.smul_snd, Pi.smul_apply]
      rw [D_two, D_two, hf.iterZ_const_smul]))

omit [ArcTheory] in
theorem price_lap {A : KMat 4 4} (ha : Price 0 A) {q} {j : Jet E} (hj : Price q j) :
    Price q (lap A j) := by
  rw [← zero_add q]
  exact Price.sum (s := Finset.univ) (fun i _ =>
    Price.sum (s := Finset.univ) (fun k _ => (ha.entry i k).smul ((hj.snd.snd.apply i).apply k)))

open Upgrade

/-- The scaled patch; a whole valuation ring. -/
def patch : Set (KV 4) := {z | Price 0 z}

section EllUpgrade

variable {R : Type} [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]

private structure Relates (A : KMat 4 4) (w : ℝ) (b : K)
    (H : patch → Jet E) (F : patch → E × Jet E) (u : KV 4 → E) : Prop where
  lift : LiftsOn u patch
  hol : ∀ z ∈ patch, Hol u (disc w z)
  compact : ∀ z ∈ patch, ∀ i, b < |z i| → u z = 0
  lap : ∀ z, lap A (H z) = (F z).1
  rel : ∀ z, jet u z.val - H z = (F z).2

variable {A : KMat 4 4} {w : ℝ} {b : K}
  {H L : patch → Jet E} {F G : patch → E × Jet E}

private theorem Relates.lin (h : Relates A w b H F f) (k : Relates A w b L G g) (r : K) :
    Relates A w b (H - r • L) (F - r • G) (fun z => f z - r • g z) := by
  refine ⟨h.lift.sub (.smul (.const _) k.lift),
    fun z hz => (h.hol z hz).sub (.smul (.const _) (k.hol z hz)),
    fun z hz i hi => ?_, fun z => ?_, fun z => ?_⟩
  · rw [h.compact z hz i hi, k.compact z hz i hi, smul_zero, sub_self]
  · rw [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, h.lap, k.lap]; rfl
  · have hf := (h.hol _ z.property).atZ (.disc ..)
    have hg := (k.hol _ z.property).atZ (.disc ..)
    rw [jet_sub hf (.smul (.const _) hg), jet_smul hg, Pi.sub_apply, Pi.smul_apply,
      sub_sub_sub_comm, ← smul_sub, h.rel, k.rel]; rfl

variable [KEllTheory]

omit [ArcTheory] in
private theorem Relates.est (ha : Reg.KSPD A) (hb : Price 0 b) (h : Relates A w b H F f)
    {q} (hp : ∀ z, Price q (F z)) : ∀ z, Price q (H z) := by
  have hj (z) (hz : Price 0 z) : Reg.JetPrice 0 q f z := by
    refine Reg.jetPrice_compact (by decide) ha h.lift ⟨w, h.hol⟩
      ⟨_, hb, fun t ht hne i => le_of_not_gt fun e => hne (h.compact t ht i e)⟩
      (fun t ht => ?_) z hz
    let t' : patch := ⟨_, ht⟩
    change Price q (Solver.lap A (jet f t'.val))
    rw [sub_eq_iff_eq_add.mp (h.rel t'), map_add, h.lap]
    exact (price_lap ha.price (hp t').snd).add (hp t').fst
  intro z
  have hj := hj _ z.property
  have pj : Price q (jet f z.val) :=
    .pair hj.val (.pair
      (fun i => (hj.d i).mono (by simp))
      (fun i j => (hj.dd i j).mono (by simp)))
  rw [← sub_sub_cancel (jet f z.val) (H z), h.rel]
  exact pj.sub (hp z).snd

/-- Local analytic bootstrap with elliptic principal part. There is no
assumption of liftability in the analytic parameter. -/
theorem jet_arc {e : ℝ} {j : K → KV 4 → Jet E} {u : K → KV 4 → E}
    (he : 0 < e) (ha : Reg.KSPD A)
    (hp : ∀ t ∈ delta, ∀ z ∈ patch, Price e (j t z))
    (hl : ∀ t ∈ delta, LiftsOn (u t) patch)
    (hh : ∀ t ∈ delta, ∀ z ∈ patch, Hol (u t) (disc w z))
    (hb : Price 0 b)
    (hc : ∀ t ∈ delta, ∀ z ∈ patch, ∀ i, b < |z i| → u t z = u 0 z)
    (gain : ∀ z ∈ patch, Gain e (fun t => j t z)
      (fun t => (lap A (j t z), jet (u t) z - j t z))) :
    ∀ z ∈ patch, Arc (fun t => j t z) := by
  intro z hz
  refine Upgrade.arc he (fun t ht (z : patch) => hp t ht _ z.property)
    (fun z => gain _ z.property) ?_ ⟨_, hz⟩
  refine ⟨fun H F => ∃ f, Relates A w b H F f, fun t ht => ?_, ?_, ?_⟩
  · refine ⟨_, (hl t ht).sub (hl _ zero_mem_delta),
      fun y hy => (hh t ht y hy).sub (hh _ zero_mem_delta y hy),
      fun y hy i hi => sub_eq_zero.mpr (hc t ht y hy i hi),
      fun _ => map_sub .., fun y => ?_⟩
    rw [jet_sub ((hh t ht _ y.property).atZ (.disc ..))
      ((hh _ zero_mem_delta _ y.property).atZ (.disc ..)), Pi.sub_apply, sub_sub_sub_comm]
    rfl
  · rintro _ _ _ _ ⟨_, h⟩ ⟨_, k⟩ r
    exact ⟨_, h.lin k r⟩
  · rintro _ _ _ ⟨_, h⟩
    exact h.est ha hb

end EllUpgrade

/-! ## Moving coordinates on the patch -/

structure Warp (e : ℝ) (v : K → KV 4 → KV 4) : Prop where
  pos : 0 < e
  arc : ∀ z ∈ patch, Arc (fun t => v t z)
  price : ∀ t ∈ delta, ∀ z ∈ patch, Price e (v t z)
  hol : ∀ t ∈ delta, ∀ z ∈ patch, Hol (v t) (disc 0 z)
  lift : ∀ t ∈ delta, LiftsOn (v t) patch
  compact : ∃ b, Price 0 b ∧ ∀ t ∈ delta, ∀ z ∈ patch, ∀ i, b < |z i| → v t z = 0

variable {e : ℝ}

omit [ArcTheory] in
theorem patch_disc (hx : x ∈ patch) : disc 0 x ⊆ patch := by
  intro y hy
  rw [← sub_add_cancel y x]
  exact (mem_disc.mp hy).price.add hx

omit [ArcTheory] in
theorem atom_zero (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

private theorem jet_arc_patch {u : K → KV 4 → E}
    (h : ∀ t ∈ delta, ∀ z ∈ patch, Hol (u t) (disc 0 z))
    (ha : ∀ z ∈ patch, Arc (fun t => u t z)) :
    ∀ z ∈ patch, Arc (fun t => jet (u t) z) := by
  have d {v : K → KV 4 → E}
      (hv : ∀ t ∈ delta, ∀ z ∈ patch, Hol (v t) (disc 0 z))
      (av : ∀ z ∈ patch, Arc (fun t => v t z)) (i : Fin 4) z (hz : z ∈ patch) :
      Arc (fun t => D i (v t) z) :=
    arc_difZ (f := v) (x := fun _ => z) (v := fun _ => Pi.single i 1)
      (fun t ht => (hv t ht z hz).line (atom_zero i))
      fun _ ht => av _ (patch_disc hz (mapsTo_line_disc z (atom_zero i) ht))
  intro z hz
  refine Arc.pair (ha _ hz) (.pair (fun i => d h ha i z hz) (fun i j => ?_))
  exact d (fun t ht y hy => (h t ht y hy).hol_difZ_const (.disc ..) _) (d h ha j) i z hz

private theorem jet_price_patch (h : ∀ z ∈ patch, Hol f (disc 0 z))
    (hp : ∀ z ∈ patch, Price e (f z)) :
    ∀ z ∈ patch, Price e (jet f z) := by
  have d {f : KV 4 → E} (h : ∀ z ∈ patch, Hol f (disc 0 z))
      (hp : ∀ z ∈ patch, Price e (f z)) (i z) (hz : z ∈ patch) : Price e (D i f z) := by
    rw [← add_sub_cancel_right e 0]
    exact (h z hz).price_difZ_disc (fun _ ht => hp _ (patch_disc hz ht)) mem_disc_self (atom_zero i)
  intro z hz
  exact .pair (hp z hz) (.pair (fun i => d h hp i z hz)
    (fun i j => d (fun y hy => (h y hy).hol_difZ_const (.disc ..) _) (d h hp j) i z hz))

private def lag (J : Jet (KV 4)) (M : Jet E) : Jet E :=
  let d := M.2.1
  let h := M.2.2
  (0, fun i => ∑ k, J.2.1 i k • d k, fun i j =>
    (∑ k, J.2.1 i k • h k j) +
      ∑ k, (J.2.2 i j k • d k + J.2.1 j k •
        (h i k + ∑ l, J.2.1 i l • h l k)))

omit [ArcTheory] in
private theorem lag_price {J : Jet (KV 4)} {M : Jet E} (he : 0 ≤ e)
    (hj : Price e J) (hm : Price e M) : Price (e+e) (lag J M) :=
  let s i k := (hj.snd.fst.apply i).apply k
  let t i k := (hm.snd.snd.apply i).apply k
  .pair .zero (.pair
    (fun i => Price.sum fun k _ => (s i k).smul (hm.snd.fst.apply k))
    (fun i j => Price.add
      (Price.sum fun k _ => (s i k).smul (t k j))
      (Price.sum fun k _ => Price.add
        ((((hj.snd.snd.apply i).apply j).apply k).smul (hm.snd.fst.apply k))
        ((s j k).smul ((t i k).add
          ((Price.sum fun l _ => (s i l).smul (t l k)).mono
            (le_add_of_nonneg_right he)))))))

omit [ArcTheory] in
private theorem lag_arc {J : K → Jet (KV 4)} {M : K → Jet E} (j : Arc J) (m : Arc M) :
    Arc (fun t => lag (J t) (M t)) :=
  let s i k := (j.snd.fst.apply i).apply k
  let t i k := (m.snd.snd.apply i).apply k
  .pair (.const _) (.pair
    (fun i => Arc.sum fun k _ => (s i k).smul (m.snd.fst.apply k))
    (fun i i' => Arc.add
      (Arc.sum fun k _ => (s i k).smul (t k i'))
      (Arc.sum fun k _ => Arc.add
        ((((j.snd.snd.apply i).apply i').apply k).smul (m.snd.fst.apply k))
        ((s i' k).smul ((t i k).add (Arc.sum fun l _ => (s i l).smul (t l k)))))))

variable [Cal.ZoomTheory] {v : KV 4 → KV 4}

private theorem d_shift (hf : HolAt f (x + v x)) (hv : HolAt v x) (i) :
    D i (fun y => f (y + v y)) x =
      D i f (x + v x) + ∑ k, D i v x k • D k f (x + v x) := by
  rw [Cal.D_zoom, hf.difZ_comp (f := fun y => y + v y) (HolAt.id.add hv), HolAt.id.difZ_add hv,
    difZ_id, hf.difZ_dir_add]
  congr 1
  exact Cal.difZ_eq_sum_D hf _

private theorem has_shift (hf : HolAt f (x + v x)) (hv : HolAt v x) (i) :
    HasDifZ (fun y => f (y + v y)) x (Pi.single i 1)
      (D i f (x + v x) + ∑ k, D i v x k • D k f (x + v x)) := by
  rw [← d_shift hf hv]
  exact (hf.comp (f := fun y => y + v y) (HolAt.id.add hv)).hasDifZ _

private theorem lag_eq (hf : HolAt f (x + v x)) (hv : HolAt v x) :
    jet (fun y => f (y + v y)) x =
      jet f (x + v x) + lag (jet v x) (jet f (x + v x)) := by
  simp only [lag, jet]
  refine Prod.ext (add_zero _).symm (Prod.ext (funext (d_shift hf hv))
    (funext fun i => funext fun j => ?_))
  simp only [Prod.snd_add, Pi.add_apply]
  have hv' : HolAt (D j v) x := hv.holAt_difZ_const _
  have hf' (k) : HolAt (D k f) (x + v x) := hf.holAt_difZ_const _
  rw [← add_assoc, Cal.D_zoom]
  refine HasDifZ.difZ (((has_shift (hf' j) hv i).add
    (HasDifZ.sum (f := fun y k => D j v y k • D k f (y + v y))
      (fun k _ => ((hv'.hasDifZ _).apply k).smul (has_shift (hf' k) hv i)))).congr ?_)
  filter_upwards [hv.eventually, (HolAt.id.add hv).contAtZ.tendsto.eventually hf.eventually]
    with y vy fy using (d_shift fy vy j).symm

variable {ℓ : K → KV 4 → KV 4}

omit [Cal.ZoomTheory] [ArcTheory] in
theorem Warp.patch_map (h : Warp e ℓ) {t} (ht : t ∈ delta) {z} (hz : z ∈ patch) :
    z + ℓ t z ∈ patch :=
  Price.add hz ((h.price _ ht _ hz).mono h.pos.le)

omit [Cal.ZoomTheory] in
theorem Warp.disc_map (h : Warp e ℓ) {w : ℝ} (hw : 0 ≤ w) {t} (ht : t ∈ delta) {z}
    (hz : z ∈ patch) :
    Set.MapsTo (fun y => y + ℓ t y) (disc w z) (disc w (z + ℓ t z)) := by
  intro y hy
  have hh := h.hol _ ht _ hz
  have hd := hh.high_sub_disc (fun y hy => h.price _ ht _ (patch_disc hz hy))
    (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)
  rw [mem_disc, add_sub_add_comm]
  exact (mem_disc.mp hy).add (hd.mono (by rw [sub_zero]; exact le_add_of_nonneg_left h.pos.le))

/-- Use `jet_arc` with a compactly supported coordinate deformation
and only the equation in *unmoved jets*. No formal inversion of the
coordinate map is needed. -/
theorem Warp.motion {R : Type} [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
    [KEllTheory] (h : Warp e ℓ)
    {w : ℝ} (hw : 0 ≤ w)
    (hf : ∀ z ∈ patch, Hol f (disc w z))
    (hl : LiftsOn f patch)
    (hp : ∀ z ∈ patch, Price e (jet f z))
    {A : KMat 4 4} (ha : Reg.KSPD A)
    (gain : ∀ z ∈ patch, Gain e (fun t => jet f (z + ℓ t z))
      (fun t => lap A (jet f (z + ℓ t z)))) :
    ∀ z ∈ patch, Arc (fun t => jet f (z + ℓ t z)) := by
  obtain ⟨b, hb, c⟩ := h.compact
  refine jet_arc (u := fun t z => f (z + ℓ t z)) (w := w) h.pos ha
    (fun _ ht _ hz => hp _ (h.patch_map ht hz))
    (fun _ ht => hl.comp (LiftsOn.id.add (h.lift _ ht)) (fun _ => h.patch_map ht))
    (fun t ht z hz => ?_) hb (fun t ht z hz i hi => ?_) ?_
  · exact (hf _ (h.patch_map ht hz)).comp
      (Hol.id.add ((h.hol _ ht _ hz).mono (disc_anti hw)))
      (h.disc_map hw ht hz)
  · rw [c t ht z hz i hi, c _ zero_mem_delta z hz i hi]
  · intro z hz
    obtain ⟨g, hg, gp, ge⟩ := gain z hz
    refine ⟨fun y => (g y, lag (jet (ℓ y.1) z) y.2), fun _ a d =>
      (hg a d).pair (lag_arc ((jet_arc_patch h.hol h.arc z hz).comp a.fst
        (fun _ ht => (d ht).1)) a.snd),
      fun t ht x hx => (gp t ht x hx).pair (lag_price h.pos.le
        (jet_price_patch (h.hol t ht) (h.price t ht) z hz) hx), fun t ht => ?_⟩
    refine Prod.ext (ge t ht) ?_
    dsimp only
    rw [lag_eq ((hf _ (h.patch_map ht hz)).atZ (.disc ..))
      ((h.hol _ ht z hz).atZ (.disc ..)), add_sub_cancel_left]

end Elliptic

/-! ## Reduction to dilated patches -/

variable [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  {f : KV 4 → E} {x y z : KV 4} {V : K → KV 4 → KV 4} {p m : ℝ}

/-- The physical jet in new units, keeping the constant offset. -/
def scaled (r : K) (c : E) (f : KV 4 → E) (x : KV 4) : Jet E :=
  (f x - c, fun i => r • D i f x, fun i j => r^2 • D i (D j f) x)

theorem jet_affine [ArcTheory] [Cart E] (c : E)
    {r : K} (h : HolAt f (y + r • z)) :
    jet (fun z => f (y + r • z) - c) z = scaled r c f (y + r • z) := by
  have aux {n : ℕ} (v) :
      iterZ (n+1) (fun z => f (y + r • z) - c) z v =
        r^(n+1) • iterZ (n+1) f (y + r • z) v := by
    rw [iterZ_change (P := fun z => y + r • z) (w := fun i => r • v i) _ (fun x => f x - c),
      h.iterZ_sub (.const _), iterZ_const_succ, sub_zero, h.iterZ_dir_const_smul]
    intro i x t
    rw [smul_add, add_assoc, smul_comm r t]
  simp only [jet, scaled]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · dsimp only
    rw [D_one, D_one, aux, pow_one]
  · dsimp only
    rw [D_two, D_two, aux]

private theorem bump [ElemTheory] :
    ∃ b : KV 4 → K, b 0 = 1 ∧ LiftsOn b patch ∧ Hol b patch ∧
      (∀ z, Price 0 (b z)) ∧ ∀ z i, 1 < |z i| → b z = 0 := by
  let P (z : KV 4) := 1 - ∑ i, z i ^ 2
  refine ⟨fun z => K.smoothTransition (P z), by simp [P],
    .smoothTransition (.sub (.const _) (.sum fun i _ => (.pow (.apply .id i) _))),
    ?_, fun _ => .smoothTransition _, ?_⟩
  · intro a ha d
    have pp {z} (hz : z ∈ patch) : Price 0 (P z) := by
      refine Price.one.sub (Price.sum fun i _ => ?_)
      simpa only [mul_zero] using (Price.apply hz i).pow 2
    exact ((Arc.const 1).sub (.sum fun i _ => (ha.apply i).pow 2)).smoothTransition
      fun _ ht => (pp (d ht)).sub (pp (d zero_mem_delta))
  · intro z i hi
    apply K.smoothTransition.zero_of_nonpos
    have one : 1 ≤ z i ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ hi.le
    exact sub_nonpos.mpr (one.trans (Finset.single_le_sum (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)))

variable [ArcTheory] [ElemTheory]

private theorem makeWarp (h : Slide p x V) (hm : 0 < m) {e} (he : 0 < e) (hem : e ≤ m)
    (Y : KV 4 → KV 4) (eq : ∀ z, Y z = y + mon (p+m) • z)
    (sub : ∀ z ∈ patch, Y z ∈ disc p x) :
    ∃ ℓ, Warp e ℓ ∧
      (∀ t, Y (0 + ℓ t 0) = y + V (mon (m+m)*t) y) ∧
      ∀ z ∈ patch, ∃ a, Arc a ∧ Set.MapsTo a delta delta ∧
        ∀ t, Y (z + ℓ t z) = Y z + V (a t) (Y z) := by
  obtain ⟨b, b0, bl, bh, bp, bc⟩ := bump
  let a z t := mon (m+m)*t*b z
  have mm := add_pos hm hm
  have ap {z t} (ht : t ∈ delta) : Price (m+m) (a z t) := by
    simpa only [add_zero] using ((Price.mon _).mul (mem_delta.mp ht).price).mul (bp z)
  have d z : Set.MapsTo (a z) delta delta := fun _ ht => (ap ht).high mm
  have ar z : Arc (a z) := .mul (.mul (.const _) .id) (.const _)
  let ℓ t z := (mon (p+m))⁻¹ • V (a z t) (Y z)
  have E t z : Y (z + ℓ t z) = Y z + V (a z t) (Y z) := by
    unfold ℓ
    simp only [eq, smul_add, smul_inv_smul₀ (mon_pos (p+m)).ne', add_assoc]
  refine ⟨ℓ, ?_, fun t => by simpa [eq, a, b0] using E t 0,
    fun z _ => ⟨_, ar z, d z, fun t => E t z⟩⟩
  refine ⟨he,
    fun z hz => Arc.smul (.const _) ((slide_arc h (sub z hz)).comp (ar z) (d z)),
    ?_, ?_, ?_, ⟨1, .one, ?_⟩⟩
  · intro t ht z hz
    have h' := (Price.mon (-(p+m))).smul (slide_price h mm (ap (z := z) ht) (sub z hz))
    rw [mon_neg, ← add_assoc p, neg_add_cancel_left] at h'
    exact h'.mono hem
  · have Yh : Hol Y patch := funext eq ▸ Hol.add (.const _) (.smul (.const _) .id)
    intro t ht z hz
    refine Hol.mono (fun _ arc zd => ?_) (patch_disc hz)
    exact Arc.smul (.const _) (h.hol (.pair (.mul (.const _) (bh arc zd)) (Yh arc zd))
      fun _ hu => ⟨d _ ht, sub _ (zd hu)⟩)
  · have Yl : LiftsOn Y patch := funext eq ▸ LiftsOn.add (.const _) (.smul (.const _) .id)
    have vl : LiftsOn (fun q => V q.1 q.2) (delta ×ˢ disc p x) :=
      liftsOn_delta_prod (fun _ => slide_arc h) (fun t ht => ⟨_, h.price t ht⟩)
        (fun _ ht => (slide_space h ht).lifts_disc)
    exact fun _ ht => LiftsOn.smul (.const _) (vl.comp (.pair (.mul (.const _) bl) Yl)
      fun z hz => ⟨d z ht, sub z hz⟩)
  · intro t _ z hz i hi
    unfold ℓ a
    rw [bc z i hi, mul_zero, h.zero _ (sub z hz), smul_zero]

open Upgrade

/-- Local sliding criterion in physical coordinates. Freeze a principal
part A at each y and choose a price e of smallness of the jet, scaled
at price p+m. The scaled contraction by A must enjoy an analytic gain as
a function of parameter and scaled jet. The representation is given
on the full disc. -/
theorem slide_of_gain [Cart E] {R : Type} [AddCommGroup R] [Module ℝ R]
    [Reps E R] [RepsCart E R] [Cal.ZoomTheory] [KEllTheory]
    {w} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hf : ∀ y ∈ disc p x, Hol f (disc w y)) (hl : LiftsOn f (disc p x))
    (h : Slide p x V)
    (hg : ∀ y ∈ disc p x, ∀ m, 0 < m →
      ∃ A, Reg.KSPD A ∧ ∃ c e, 0 < e ∧ e ≤ m ∧
        let J := scaled (mon (p+m)) c f
        (∀ z, Price 0 z → Price e (J (y + mon (p+m) • z))) ∧
        ∀ z ∈ disc p x,
          Gain e (fun t => J (z + V t z)) (fun t => lap A (J (z + V t z)))) :
    Moves p x V f := by
  intro y hy
  apply arc_of_dilation
  intro s hs
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ s = m + m :=
    ⟨_, half_pos hs, (add_halves s).symm⟩
  obtain ⟨A, hA, c, e, he, em, hj, gain⟩ := hg y hy m hm
  let Y z := y + mon (p+m) • z
  let u z := f (Y z) - c
  have sub z (hz : z ∈ patch) : Y z ∈ disc p x :=
    disc_subset hy (add_mem_disc (((Price.mon _).smul hz).high
      (by rw [add_zero]; exact lt_add_of_pos_right _ hm)))
  obtain ⟨ℓ, hℓ, E, mov⟩ := makeWarp h hm he em Y (fun _ => rfl) sub
  have ju z (hz : z ∈ patch) : jet u z = scaled (mon (p+m)) c f (Y z) :=
    jet_affine c ((hf _ (sub z hz)).atZ (.disc ..))
  have endp : Arc (fun t => jet u (0 + ℓ t 0)) := by
    refine hℓ.motion (f := u) hw ?_
      ((hl.comp (.add (.const _) (.smul (.const _) .id)) (fun z => sub z)).sub (.const _))
      (fun z hz => by rw [ju z hz]; exact hj z hz) hA ?_ 0 (show Price 0 (0 : KV 4) from .zero)
    · intro z hz
      refine ((hf _ (sub z hz)).comp (.add (.const _) (.smul (.const _) .id)) ?_).sub (.const _)
      intro z' hz'
      rw [mem_disc, show Y z' - Y z = mon (p+m) • (z'-z) from by
        unfold Y; rw [add_sub_add_left_eq_sub, smul_sub]]
      exact ((Price.mon _).smul_high (mem_disc.mp hz')).mono
        (le_add_of_nonneg_left (add_nonneg hp hm.le))
    · intro z hz
      obtain ⟨a, aa, d, va⟩ := mov z hz
      obtain ⟨g, gh, gp, ge⟩ := gain _ (sub z hz)
      refine ⟨fun q => g (a q.1, q.2), fun _ b m =>
        gh (.pair (aa.comp b.fst (fun _ ht => (m ht).1)) b.snd)
          (fun _ ht => ⟨d (m ht).1, (m ht).2⟩),
        fun _ ht => gp _ (d ht), fun t ht => ?_⟩
      dsimp only
      rw [ju _ (hℓ.patch_map ht hz), va t]
      exact ge _ (d ht)
  refine (endp.fst.add (.const c)).congr (fun t _ => ?_)
  change f (Y (0 + ℓ t 0)) - c + c = _
  rw [E, sub_add_cancel]

open Ultra

omit [ArcTheory] [ElemTheory] in
/-- A compactness observation for choosing exponents in the criterion.
A liftable function of strictly positive price everywhere on the patch
has price uniformly bounded away from zero. -/
theorem uniform_patch [Cart E] {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [Reps E R] [RepsCart E R]
    (hl : LiftsOn f patch) (hp : ∀ z ∈ patch, High 0 (f z)) :
    ∃ e, 0 < e ∧ ∀ z ∈ patch, Price e (f z) := by
  obtain ⟨g, hg⟩ := hl
  let d (n : ℕ) : ℝ := 1 / (n+1)
  obtain ⟨n, hn⟩ := uniformize (fun n x =>
    ‖x‖ < stepR (-d n) → ‖g x‖ < stepR (d n)) (by
      filter_upwards [Zoom.huge.one_lt] with _ h x i j hij h₁ h₂
      have a : d j ≤ d i := one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hij) _)
      exact (h₁ (h₂.trans_le (Real.rpow_le_rpow_of_exponent_le h.le
        (neg_le_neg (neg_le_neg a))))).trans_le
        (Real.rpow_le_rpow_of_exponent_le h.le (neg_le_neg a))) (by
      intro x
      by_cases h : ∀ n, Ev (‖x‖ < stepR (-d n))
      · obtain ⟨z, hz⟩ := Moderate.exists_norm_value (A := KV 4) (moderate_iff.mpr
          ⟨_, (h 0).mono fun h => by rw [abs_norm]; exact h.le⟩)
        have pm : z ∈ patch := by
          refine hz.price_norm_raw_iff.mpr (fun q hq => ?_)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hq)
          have hq' : q < -d n := by simpa only [neg_neg] using neg_lt_neg hn
          filter_upwards [h n, stepR_lt hq'] with _ a b using a.trans b
        obtain ⟨q, hq, pq⟩ := hp _ pm
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hq
        exact ⟨n, ev_imp.mpr fun _ => (hg pm hz).price_norm_raw_iff.mp pq _ hn⟩
      · obtain ⟨n, hn⟩ := not_forall.mp h
        exact ⟨n, ev_imp.mpr fun hx => (hn hx).elim⟩)
  have hd : 0 < d n := by unfold d; positivity
  refine ⟨_, hd, fun z hz => (hg hz (.rep z)).price_norm_iff.mpr
    (.of_le (.of_forall (norm_nonneg _)) ?_)⟩
  exact (ev_imp.mp (hn.all _) ((Reads.rep z).price_norm_raw_iff.mp hz _ (neg_lt_zero.mpr hd))).mono
    fun h => h.le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver
