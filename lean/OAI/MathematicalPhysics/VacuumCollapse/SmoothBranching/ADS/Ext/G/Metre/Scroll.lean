module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Canvas

/-!
# Linear observables of a response and finite parameters

Sometimes the response belongs (on the inputs of interest)
to a closed subspace V, and we need to compose it with a bounded
linear map on V to a finite-dimensional target. This situation arises
for example with the map taking a jet in spatial variables on the
space of holomorphic fields.

The derived response is itself analytic on parameter discs, and
its variations are computed by simply postcomposing the variations
of the response. This lets us pass freely between finite-dimensional
and profile-level versions of variation identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Filter
open scoped FastAdd

variable [Zoom]
variable {A B : Type} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [Prices B]

/-- Uniform closedness. -/
def Solid (V : Submodule K B) : Prop :=
  ∀ ⦃v⦄, (∀ r, ∃ w ∈ V, Price r (w - v)) → v ∈ V

/-- A bounded linear observation map. -/
structure Mic {C : Type} [AddCommGroup C] [Module K C] [Prices C]
    (V : Submodule K B) (loss : ℝ) (L : B → C) : Prop extends LinOn V L where
  listens : ∀ {p b}, b ∈ V → Price p b → Price (p - loss) (L b)

variable [Arcs B]

/-- A canvas with values in a specified solid submodule. -/
structure Scroll (s : Scale A) (r p : ℝ) (f : A → B)
    (V : Submodule K B) : Prop extends Canvas s r p f where
  solid : Solid V
  mem {x} : s.fits r x → f x ∈ V

namespace Scroll

variable [Tested B] [PriceComplete B] [ArcTheory]
  {s : Scale A} {r p q : ℝ} {f : A → B} {V : Submodule K B} {x u v w : A}

theorem step (h : Scroll s r p f V) (hv : s.fits q v) :
    Scroll s r (p + (q - r)) (fun y => difZ f y v) V :=
  ⟨h.toCanvas.step hv, h.solid, fun hx => h.solid (fun j => by
    obtain ⟨i, hi⟩ := h.hasDifZ hx (s.mem hv) j
    let m := max i (r - q)
    have hm := Price.mon m
    exact ⟨_, V.smul_mem _ (V.sub_mem
      (h.mem (s.add hx (s.smul_sub (hm.mono (le_max_right ..)) hv))) (h.mem hx)),
      hi _ (hm.mono (le_max_left ..)) (mon_pos _).ne'⟩)⟩

theorem iter (h : Scroll s r p f V) (n : ℕ) {q : Fin n → ℝ} {v : Fin n → A}
    (hv : ∀ i, s.fits (q i) (v i)) :
    Scroll s r (p + ∑ i, (q i - r)) (fun y => iterZ n f y v) V := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [iterZ_succ]
    rw [Fin.sum_univ_succ, add_comm (q _ - r), ← add_assoc]
    exact (ih fun i => hv i.succ).step (hv 0)

theorem dif_mem (h : Scroll s r p f V) (hx : s.fits r x) (hv : v ∈ s.space) :
    difZ f x v ∈ V := by
  obtain ⟨_, hv⟩ := hv
  exact (h.step hv).mem hx

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C]
  {m : ℝ} {L : B → C}

theorem dif [PriceGroup C] (h : Scroll s r p f V) (hl : Mic V m L)
    (hx : s.fits r x) (hv : v ∈ s.space) :
    difZ (fun y => L (f y)) x v = L (difZ f x v) := by
  refine HasDifZ.difZ (fun i => ?_)
  obtain ⟨j, hj⟩ := h.hasDifZ hx hv (i + m)
  obtain ⟨q, hq⟩ := show ∃ q, s.fits q v from hv
  refine ⟨max j (r - q), fun t ht nt => ?_⟩
  have a := h.mem (s.add hx (s.smul_sub (ht.mono (le_max_right ..)) hq))
  have b := h.mem hx
  have c := h.dif_mem hx hv
  rw [← hl.toLinOn.sub a b, ← hl.smul _ (V.sub_mem a b),
    ← hl.toLinOn.sub (V.smul_mem _ (V.sub_mem a b)) c]
  exact (hl.listens (V.sub_mem (V.smul_mem _ (V.sub_mem a b)) c)
    (hj t (ht.mono (le_max_left ..)) nt)).mono (by simp)

theorem listen_iter [PriceGroup C] (h : Scroll s r p f V) (hl : Mic V m L)
    (hx : s.fits r x) (n : ℕ) {v : Fin n → A} (hv : ∀ i, v i ∈ s.space) :
    iterZ n (fun y => L (f y)) x v = L (iterZ n f x v) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    choose q hq using (show ∀ i : Fin n, ∃ q, s.fits q (v i.succ) from fun i => hv i.succ)
    rw [iterZ_succ, iterZ_succ, ← (h.iter n hq).dif hl hx (hv 0)]
    exact difZ_congr_line ((s.eventually hx (hv 0)).mono fun _ ht => ih ht fun i => hv i.succ)

variable [Arcs C] [Cart C]

theorem listen (h : Scroll s r p f V) (hl : Mic V m L) :
    Canvas s r (p - m) (fun y => L (f y)) := by
  refine ⟨fun hx => hl.listens (h.mem hx) (h.price hx), ?_⟩
  intro x v hx hv
  let a (n : ℕ) := (n.factorial : K)⁻¹ • iterZ n f x (fun _ => v)
  have ma n : a n ∈ V := V.smul_mem _ ((h.iter n (fun _ => hv)).mem hx)
  apply arc_of_approx
  intro q hq b
  obtain ⟨n, hn⟩ := exists_nat_gt ((b + m - p)/q)
  refine ⟨fun t => ∑ i ∈ Finset.range n, t ^ i • L (a i),
    .sum fun i _ => (Arc.id.pow i).smul (.const _), ?_⟩
  intro t ht
  have me : ∀ i ∈ Finset.range n, t ^ i • a i ∈ V := fun i _ => V.smul_mem _ (ma i)
  have fit (u : K) (hu : Price 0 u) : s.fits r (x + u • v) :=
    s.add hx (s.smul_zero hu hv)
  have e : f (x + t • v) ∈ V := h.mem (fit _ (ht.mono hq.le))
  simp_rw [← hl.smul _ (ma _)]
  rw [← hl.toLinOn.sum me, ← hl.toLinOn.sub e (V.sum_mem me)]
  have le : b ≤ p + n*q - m := by linarith only [(div_lt_iff₀ hq).mp hn]
  refine (hl.listens (V.sub_mem e (V.sum_mem me)) ?_).mono le
  refine Tested.price fun M hM => ?_
  have proj := h.project hM
  have c i : M (a i) = coeffZ (fun t => M (f (x + t • v))) i := by
    rw [coeffZ, iterZ_line i (fun y => M (f y)), ← h.project_iter hx i (fun _ => s.mem hv) hM]
    exact map_smul M _ _
  simp_rw [map_sub, map_sum, map_smul, c]
  exact (proj.arc hx hv).price_sub_sum_range
    (fun _ hu => proj.price (fit _ (High.price hu))) hq ht n

end Scroll

/-! ## Finite parameters -/

variable {X : Type} [AddCommGroup X] [Module K X]
variable {s : Scale A} {r p q : ℝ} {f : A → B} {x : A}

omit [Arcs B] in
theorem iterZ_parameter [PriceGroup B] (x : A) (P : X →ₗ[K] A) (n : ℕ) (v : Fin n → X) :
    iterZ n (fun y => f (x + P y)) 0 v = iterZ n f x (fun i => P (v i)) := by
  simp_rw [add_comm x]
  rw [iterZ_linear n (fun y => f (y + x)), iterZ_add_const, map_zero, zero_add]

variable [Prices X] [Arcs X] [Cart X]

theorem Scale.range_small {P : X →ₗ[K] A} (hP : ∀ y, P y ∈ s.space) (r : ℝ) :
    ∃ q : ℝ, ∀ y, Price q y → s.fits r (P y) := by
  classical
  let := Fintype.ofFinite (Cart.Index X)
  have h (i : Cart.Index X) := hP (Cart.unit i)
  change ∀ i, ∃ q, s.fits q (P (Cart.unit i)) at h
  choose q h using h
  obtain ⟨b, hb⟩ := Set.finite_range q |>.bddBelow
  refine ⟨r - b, fun y hy => ?_⟩
  rw [← Cart.sum_coord y, map_sum]
  suffices ∀ t : Finset (Cart.Index X),
      s.fits r (∑ i ∈ t, P (Cart.coord y i • Cart.unit i)) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact s.zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, map_smul]
    exact s.add (s.smul_sub (Cart.price_iff.mp hy i) (s.mono (h i) (hb ⟨i, rfl⟩))) ih

theorem Canvas.parameter [Tested B] [ArcTheory] (h : Canvas s r p f) (hx : s.fits r x)
    {P : X →ₗ[K] A} (hP : ∀ y, Price q y → s.fits r (P y)) :
    Hol (fun y => f (x + P y)) (disc q 0) := by
  intro z hz k
  exact Tested.arc fun _ hl => (h.project hl).probe hx P hP hz k

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C]

/-- Holomorphy in finite parameters and all-orders differentiation under
a linear observation. -/
structure Session (f : A → B) (x : A) (L : B → C) (P : X →ₗ[K] A) : Prop where
  hol : HolAt (fun y => L (f (x + P y))) 0
  iter (n : ℕ) (v : Fin n → X) :
    iterZ n (fun y => L (f (x + P y))) 0 v =
      L (iterZ n f x (fun i => P (v i)))

variable {L : B → C} {P : X →ₗ[K] A} {m : ℝ} {V : Submodule K B}

theorem Scroll.session [Tested B] [PriceComplete B] [ArcTheory] [Cart C]
    (h : Scroll s r p f V) (hl : Mic V m L)
    (hx : s.fits r x) (hP : ∀ y, P y ∈ s.space) : Session f x L P where
  hol := by
    obtain ⟨_, hq⟩ := Scale.range_small hP r
    exact ⟨_, (h.listen hl).parameter hx hq⟩
  iter n v := (iterZ_parameter ..).trans (h.listen_iter hl hx n (fun _ => hP _))

namespace Session

omit [Arcs B] [Cart X]

variable (h : Session f x L P)
include h

theorem d1 (v : X) :
    difZ (fun y => L (f (x + P y))) 0 v = L (difZ f x (P v)) :=
  h.iter 1 (fun _ => v)

theorem d2 (v w : X) :
    difZ2 (fun y => L (f (x + P y))) 0 v w = L (difZ2 f x (P v) (P w)) :=
  h.iter 2 ![v,w]

theorem d3 (u v w : X) :
    difZ3 (fun y => L (f (x + P y))) 0 u v w = L (difZ3 f x (P u) (P v) (P w)) :=
  h.iter 3 ![u,v,w]

end Session

/-! ## Differentiating a variable-coefficient linear constraint

We record an estimate for use with the compact divergence. Suppose
on all admissible inputs we have the identity $g(x)L(f(x)) = 0$.
Here $g(x)$ is a table of coefficients and the product is some
bilinear contraction; $L$ is a linear observable on responses.
In computing the linear constraint (with frozen coefficients) of a
variation of $f$, it suffices to have estimates on the observable of
**lower-order** variations: after differentiating the identity
all other terms only involve lower-order variations.
-/

theorem Canvas.line [Tested B] [ArcTheory] (h : Canvas s r p f)
    (hx : s.fits r x) {v} (hv : v ∈ s.space) :
    HolAt (fun t : K => f (x + t • v)) 0 := by
  obtain ⟨q, hv⟩ := hv
  exact ⟨r - q, h.parameter hx (P := LinearMap.toSpanSingleton K A v)
    (fun _ ht => s.smul_sub ht hv)⟩

/-- Bounds after fixing a variable-coefficient operator at the base point.
`c`: price for coefficients. `u`: gain per variation.
`N` observed values, `R` constrained quantities. -/
structure Feedback {D : Type} [Prices D] (c u : ℝ)
    (N₀ N₁ : C) (R₁ R₂ : D) : Prop where
  first {a} : Price a N₀ → Price (c + u + a) R₁
  again {a b d} : Price a N₀ → Price b N₁ →
    d ≤ c + u + u + a → d ≤ c + u + b → Price d R₂

variable {D : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
    [Cart C] [ArcTheory]

private theorem frozen {g : K → X} {N : K → C} {c u : ℝ}
    (β : X →ₗ[K] C →ₗ[K] D)
    (price : ∀ {a b x y}, Price a x → Price b y → Price (a+b) (β x y))
    (hg : HolAt g 0) (hN : HolAt N 0)
    (hz : (fun t => β (g t) (N t)) =ᶠ[nhdsZ 0] (fun _ => 0))
    (h₁ : Price (c + u) (difZ g 0 1))
    (h₂ : Price (c + u + u) (difZ2 g 0 1 1)) :
    Feedback c u (N 0) (difZ N 0 1)
      (β (g 0) (difZ N 0 1)) (β (g 0) (difZ2 N 0 1 1)) where
  first h := by
    have e := difZ_congr hz 1
    rw [difZ_const, hg.difZ_bilinear hN] at e
    rw [eq_neg_of_add_eq_zero_right e]
    exact (price h₁ h).neg
  again h k le le' := by
    have z : (fun t => β (difZ g t 1) (N t) + β (g t) (difZ N t 1)) =ᶠ[nhdsZ 0] (fun _ => 0) := by
      filter_upwards [hg.eventually, hN.eventually, eventually_eventually_nhdsZ hz]
        with t hg' hN' hz'
      rw [← hg'.difZ_bilinear hN', difZ_congr hz', difZ_const]
    have e := difZ_congr z 1
    have i := hg.holAt_difZ_const 1
    have j := hN.holAt_difZ_const 1
    rw [difZ_const, (i.bilinear hN β).difZ_add (hg.bilinear j β),
      i.difZ_bilinear hN, hg.difZ_bilinear j, ← add_assoc] at e
    unfold difZ2
    rw [eq_neg_of_add_eq_zero_right e]
    exact ((((price h₂ h).mono le).add ((price h₁ k).mono le')).add
      ((price h₁ k).mono le')).neg

theorem Scroll.feedback [Tested B] [PriceComplete B] {g : A → X} {c : ℝ} {v : A}
    (h : Scroll s r p f V)
    (β : X →ₗ[K] C →ₗ[K] D)
    (price : ∀ {a b x y}, Price a x → Price b y → Price (a+b) (β x y))
    (hg : Canvas s r c g)
    (hl : Mic V m L)
    (hz : ∀ y, s.fits r y → β (g y) (L (f y)) = 0)
    (hx : s.fits r x) (hv : s.fits q v) :
    Feedback c (q - r) (L (f x)) (L (difZ f x v))
      (β (g x) (L (difZ f x v))) (β (g x) (L (difZ2 f x v v))) := by
  have i := s.mem hv
  have hg₁ := (hg.step hv).price hx
  have hg₂ := ((hg.step hv).step hv).price hx
  have h₂ : Price (c + (q-r) + (q-r))
      (difZ2 (fun t : K => g (x + t • v)) 0 1 1) := by
    change Price _ (iterZ 2 _ _ (fun _ => 1))
    rw [iterZ_line]
    exact hg₂
  have b := frozen β price (hg.line hx i) ((h.listen hl).line hx i)
    ((s.eventually hx i).mono fun _ ht => hz _ ht) (by rwa [difZ_line]) h₂
  have e : difZ2 (fun t : K => L (f (x + t • v))) 0 1 1 = L (difZ2 f x v v) :=
    (iterZ_line 2 (fun y => L (f y)) x v).trans (h.listen_iter hl hx 2 (fun _ => i))
  rwa [e, difZ_line (f := fun y => L (f y)), h.dif hl hx i, zero_smul, add_zero] at b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre
