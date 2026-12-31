module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LowTame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# A refinement of pricing for analytic discs

Prices extend to derivatives by analytic disc estimates. For cell mechanics, however, a
loss of even a power of the large logarithm may matter. Here we estimate finitely many
Taylor coefficients more tightly (in a given budget). These estimates automatically
extend to divided differences in the open disc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom] {A B R S : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- A budget allowing at most subpower losses. -/
class Wispy (b : Budget) : Prop where
  le_thin : b ≤ thin

instance : Wispy Budget.base := ⟨Budget.base_le _⟩
instance : Wispy haze := ⟨haze_le_thin⟩
instance : Wispy thin := ⟨le_rfl⟩

/-- Analytic on the open disc with control of the first `n+1` Taylor coefficients. -/
structure Fog (b : Budget) (n : ℕ) (M : K) (f : K → A) : Prop where
  arc : Arc f
  bound {t} : t ∈ delta → Cart.size (f t) ≲ₖ[b] M
  coeff (j : ℕ) : j ≤ n → Cart.size (coeffZ f j) ≲ₖ[b] M

/-- Uniform Schwartz bounds with Taylor coefficients. -/
structure FogCap [Reps A R] [Reps B S] (b : Budget) (n : ℕ) (M : K) (f : K → A → B) :
    Prop where
  cap {t} : t ∈ delta → SchwartzCap b M (f t)
  fog (m k : ℕ) (x : A) (v : Fin k → A) : (∀ i, Cart.size (v i) ≤ 1) →
    Fog b n (M / (1 + Cart.size x)^m) (fun t => iterZ k (f t) x v)

variable {b : Budget} {M N : K} {m n : ℕ} {r : ℝ}

theorem wisp_le (b : Budget) [Wispy b] : b ≤ (thin : Budget) := Wispy.le_thin

/-! ### Elementary properties -/

namespace Fog
variable {f g : K → A} {t : K}

theorem up (h : Fog b n M f) {c} (le : b ≤ c) : Fog c n M f :=
  ⟨h.arc, fun ht => (h.bound ht).mono le, fun j hj => (h.coeff j hj).mono le⟩

theorem down (h : Fog b n M f) (le : m ≤ n) : Fog b m M f :=
  ⟨h.arc, h.bound, fun j hj => h.coeff j (hj.trans le)⟩

theorem mono (h : Fog b n M f) (le : M ≲ₖ[b] N) : Fog b n N f :=
  ⟨h.arc, fun ht => (h.bound ht).trans le, fun j hj => (h.coeff j hj).trans le⟩

theorem center (h : Fog b n M f) : Cart.size (f 0) ≲ₖ[b] M := h.bound zero_mem_delta

theorem congr (h : Fog b n M f) (e : Set.EqOn f g delta) : Fog b n M g := by
  refine ⟨h.arc.congr e, fun {t} ht => e ht ▸ h.bound ht, fun j hj => ?_⟩
  rw [← coeffZ_congr (f := f) (g := g)]
  · exact h.coeff j hj
  · filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] using fun _ ht => e ht

end Fog

variable [GenericAPI.SizeTheory]

open ZoomCalc.Cart (size)

theorem fog_scalar_iff {f : K → K} :
    Fog b n M f ↔ Arc f ∧ (∀ t ∈ delta, f t ≲ₖ[b] M) ∧
      (∀ j ≤ n, coeffZ f j ≲ₖ[b] M) := by
  have e (x : K) : size x ≐ₖ[b] x := by rw [Cart.size_k]; exact ksame_abs _
  constructor
  · exact fun h => ⟨h.arc, fun _ ht => (e _).2.trans (h.bound ht),
      fun j hj => (e _).2.trans (h.coeff j hj)⟩
  · rintro ⟨hf,h,h'⟩
    exact ⟨hf, fun ht => (e _).1.trans (h _ ht), fun j hj => (e _).1.trans (h' j hj)⟩

namespace Fog

section
variable {f : K → K} {t : K}

theorem val (h : Fog b n M f) (ht : t ∈ delta) : f t ≲ₖ[b] M :=
  (fog_scalar_iff.mp h).2.1 _ ht

theorem zero_val (h : Fog b n M f) : f 0 ≲ₖ[b] M := h.val zero_mem_delta

theorem coef (h : Fog b n M f) (j) (hj : j ≤ n) : coeffZ f j ≲ₖ[b] M :=
  (fog_scalar_iff.mp h).2.2 j hj

end

variable {f g : K → A} {t : K}

theorem const {a : A} (ha : size a ≲ₖ[b] M) : Fog b n M (fun _ => a) where
  arc := .const _
  bound _ := ha
  coeff
    | 0, _ => by rw [coeffZ_zero]; exact ha
    | _+1, _ => by rw [coeffZ_const_succ, Cart.size_zero]; exact .zero

theorem constK {a : K} (ha : a ≲ₖ[b] M) : Fog b n M (fun _ => a) :=
  const (by rw [Cart.size_k]; exact ha.abs)

theorem zero : Fog b n M (fun _ => (0 : A)) :=
  const (by rw [Cart.size_zero]; exact .zero)

theorem price [Wispy b] (h : Fog b n M f) (hM : Price r M) (ht : t ∈ delta) :
    Price r (f t) :=
  Cart.price_size.mp (price_iff_kbound.mpr
    (((h.bound ht).mono Wispy.le_thin).trans (price_iff_kbound.mp hM)))

theorem of_thin [ArcTheory] (a : Arc f) (h : ∀ t ∈ delta, size (f t) ≲ₖ[thin] M) :
    Fog thin n M f := by
  by_cases e : M = 0
  · subst M
    exact zero.congr (fun t ht => (Cart.size_eq_zero.mp (kbound_zero_iff.mp (h t ht))).symm)
  obtain ⟨r,rM⟩ := exists_exact e
  have r' := exactPrice_iff_ksame.mp rM
  have hp t ht := Cart.price_size.mp (price_iff_kbound.mpr ((h t ht).trans r'.1))
  exact ⟨a, fun ht => h _ ht, fun j _ =>
    (price_iff_kbound.mp (Cart.price_size.mpr (a.price_coeffZ hp j))).trans r'.2⟩

theorem of_price [ArcTheory] (a : Arc f) (h : ∀ t ∈ delta, Price r (f t)) :
    Fog thin n (mon r) f :=
  of_thin a (fun t ht => price_iff_kbound.mp (Cart.price_size.mpr (h t ht)))

theorem eq_zero (h : Fog b n 0 f) (ht : t ∈ delta) : f t = 0 :=
  Cart.size_eq_zero.mp (kbound_zero_iff.mp (h.bound ht))

-- helpers on sizes

theorem kadd {x y : A} (hx : size x ≲ₖ[b] M) (hy : size y ≲ₖ[b] M) :
    size (x+y) ≲ₖ[b] M :=
  (KBound.of_le (Cart.size_nonneg _) (Cart.size_add_le ..)).trans (hx.add hy)

theorem ksub {x y : A} (hx : size x ≲ₖ[b] M) (hy : size y ≲ₖ[b] M) :
    size (x-y) ≲ₖ[b] M := by
  rw [sub_eq_add_neg]
  exact kadd hx (Cart.size_neg y ▸ hy)

end Fog

variable [ArcTheory]

namespace Fog
variable {f g : K → A}

theorem add (h : Fog b n M f) (g' : Fog b n M g) :
    Fog b n M (fun t => f t + g t) where
  arc := h.arc.add g'.arc
  bound ht := kadd (h.bound ht) (g'.bound ht)
  coeff j hj := by rw [h.arc.coeffZ_add g'.arc]; exact kadd (h.coeff j hj) (g'.coeff j hj)

theorem neg (h : Fog b n M f) : Fog b n M (fun t => -f t) where
  arc := h.arc.neg
  bound ht := by rw [Cart.size_neg]; exact h.bound ht
  coeff j hj := by rw [h.arc.coeffZ_neg, Cart.size_neg]; exact h.coeff j hj

theorem sub (h : Fog b n M f) (g' : Fog b n M g) :
    Fog b n M (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact h.add g'.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K → A} (h : ∀ i ∈ s, Fog b n M (f i)) :
    Fog b n M (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A := A) (b := b) (n := n) (M := M))
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [GenericAPI.SizeTheory] in
theorem linear (h : Fog b n M f) (L : A →ₗ[K] B)
    (hL : ∀ x, size x ≲ₖ[b] M → size (L x) ≲ₖ[b] N) :
    Fog b n N (fun t => L (f t)) where
  arc := h.arc.linear L
  bound ht := hL _ (h.bound ht)
  coeff j hj := by rw [h.arc.coeffZ_linear]; exact hL _ (h.coeff j hj)

theorem const_smul (h : Fog b n M f) (a : K) :
    Fog b n (a*M) (fun t => a • f t) :=
  h.linear (a • LinearMap.id) (fun x hx => by
    change size (a • x) ≲ₖ[b] a*M
    rw [Cart.size_smul]
    exact .mul (.abs .rfl) hx)

end Fog
/-! ### Divided differences

Schwarz control gives the extension from coefficients to divided differences. Two
facts to keep in mind:
* A bound on a coefficient at the origin also gives the same bound after a
  translation of the disc. Indeed the change has **strictly** higher price.
* For a function vanishing at a point we can divide out the linear factor,
  using up one order of control.
-/

namespace Fog

variable [Wispy b] {f g : K → A} {u : K}

omit [ArcTheory] in
theorem of_high {x : A} (hM : ExactPrice r M) (h : High r x) : size x ≲ₖ[b] M :=
  (((high_iff_kstrict.mp (Cart.high_size.mpr h)).trans_bound
    (exactPrice_iff_ksame.mp hM).2).mono Wispy.le_thin).bound

theorem mk' (hM : ExactPrice r M) (hf : Arc f) (hp : ∀ t ∈ delta, Price r (f t))
    (hc : ∀ j ≤ n, size (coeffZ f j) ≲ₖ[b] M) : Fog b n M f := by
  have h₀ := hc 0 (Nat.zero_le _)
  rw [coeffZ_zero] at h₀
  refine ⟨hf, fun {t} ht => ?_, hc⟩
  exact sub_add_cancel (f t) (f 0) ▸ kadd (of_high hM (hf.high_sub hp ht zero_mem_delta)) h₀

-- translation

theorem translate (h : Fog b n M f) (hu : u ∈ delta) :
    Fog b n M (fun t => f (u+t)) := by
  have hd t (ht : t ∈ delta) : u+t ∈ delta := (mem_delta.mp hu).add ht
  by_cases e : M = 0
  · subst M
    exact zero.congr (fun _ ht => (h.eq_zero (hd _ ht)).symm)
  obtain ⟨r, hr⟩ := exists_exact e
  have a := h.arc.comp ((Arc.const u).add .id) (fun _ ht => hd _ ht)
  refine ⟨a, fun ht => h.bound (hd _ ht), fun j hj => ?_⟩
  obtain ⟨q,hq,hup⟩ := mem_delta.mp hu
  have hp t (ht : t ∈ delta) := h.price hr.price ht
  have hd' t ht := h.arc.price_sub hp (hd t ht) ht ((add_sub_cancel_right u t).symm ▸ hup)
  have hh := (a.sub h.arc).price_coeffZ hd' j
  rw [a.coeffZ_sub h.arc] at hh
  have hh := kadd (of_high hr (hh.high (lt_add_of_pos_right _ hq))) (h.coeff j hj)
  rwa [sub_add_cancel] at hh

theorem shift (h : Fog b (n+1) M f) : Fog b n M (shiftZ f) := by
  by_cases e : M = 0
  · subst M
    have hp r t ht := h.price (Price.zero (p := r)) (t := t) ht
    exact zero.congr (fun t ht => (zero_of_price
      (fun p => h.arc.price_shift (hp p) t ht)).symm)
  obtain ⟨r,hr⟩ := exists_exact e
  exact mk' hr h.arc.shift (h.arc.price_shift (fun _ => h.price hr.price)) (fun j hj => by
    rw [h.arc.coeffZ_shift]; exact h.coeff _ (Nat.succ_le_succ hj))

end Fog

/-- Difference quotient on the disc, filled in on the diagonal. -/
@[expose] def ddZ (f : K → A) (u t : K) : A :=
  shiftZ (fun s => f (u+s)) (-u+t)

omit [Arcs A] [Cart A] [ArcTheory] [GenericAPI.SizeTheory] in
theorem smul_ddZ (f : K → A) (u t : K) :
    (t-u) • ddZ f u t = f t - f u := by
  rw [ddZ, sub_eq_add_neg, add_comm t (-u), smul_shiftZ, add_neg_cancel_left, add_zero]

namespace Fog
variable {f g : K → A}

theorem dd [Wispy b] (h : Fog b (n+1) M f) {u} (hu : u ∈ delta) :
    Fog b n M (ddZ f u) :=
  (h.translate hu).shift.translate (mem_delta.mp hu).neg

omit [GenericAPI.SizeTheory] in
theorem shift_smul (h : Arc f) :
    shiftZ (fun t => t • f t) = f := by
  funext t
  by_cases ht : t = 0
  · subst t
    rw [shiftZ, slopeZ_zero,
      (HolAt.id).difZ_smul (h.atZ zero_mem_delta), difZ_id, zero_smul, one_smul, add_zero]
  apply smul_right_injective _ ht
  beta_reduce
  rw [smul_shiftZ, zero_smul, sub_zero]

omit [GenericAPI.SizeTheory] [ArcTheory] in
theorem small {t : K} (ht : t ∈ delta) : t ≲ₖ[b] 1 :=
  have h := high_iff_kstrict.mp (mem_delta.mp ht)
  by rw [mon_zero] at h; exact h.down.bound.up

theorem unshift (h : Fog b n M f) :
    Fog b (n+1) M (fun t => t • f t) := by
  have a := Arc.id.smul h.arc
  refine ⟨a, fun {t} ht => ?_, ?_⟩
  · rw [Cart.size_smul]
    exact (small ht).abs.mul_left (h.bound ht)
  rintro (_|j) hj
  · rw [coeffZ_zero, zero_smul, Cart.size_zero]; exact .zero
  rw [← a.coeffZ_shift, shift_smul h.arc]
  exact h.coeff _ (Nat.le_of_succ_le_succ hj)

omit [ArcTheory] in
theorem one : Fog b n 1 (fun _ => (1 : K)) := constK .rfl

theorem id : Fog b n 1 (fun t => t) :=
  ((unshift (n := n) one).down (Nat.le_succ n)).congr fun _ _ => mul_one _

end Fog

/-! ### Products and composition -/
namespace Fog
variable [Wispy b] {L : K}

theorem bilinear {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {f : K → A} {g : K → B} (hf : Fog b n M f) (hg : Fog b n N g)
    (B : A →ₗ[K] B →ₗ[K] C)
    (h : ∀ x y, size x ≲ₖ[b] M → size y ≲ₖ[b] N → size (B x y) ≲ₖ[b] L) :
    Fog b n L (fun t => B (f t) (g t)) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨hf.arc.bilinear hg.arc B, fun ht => h _ _ (hf.bound ht) (hg.bound ht), ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
    exact h _ _ hf.center hg.center
  | succ n ih =>
    have h₁ := ih hf.shift (hg.down (Nat.le_succ _))
    have h₂ := ih (.const hf.center) hg.shift
    refine (((h₁.add h₂).unshift).add (.const (h _ _ hf.center hg.center))).congr ?_
    intro t _
    beta_reduce
    rw [smul_add, ← map_smul (B (f 0)), smul_shiftZ, map_sub]
    rw [add_assoc, sub_add_cancel, ← LinearMap.smul_apply, ← map_smul B, smul_shiftZ,
      map_sub, LinearMap.sub_apply, sub_add_cancel]

theorem smul {f : K → K} {g : K → A} (h : Fog b n M f) (g' : Fog b n N g) :
    Fog b n (M*N) (fun t => f t • g t) := by
  refine h.bilinear g' (LinearMap.lsmul K A) ?_
  intro x y hx hy
  change size (x • y) ≲ₖ[b] M*N
  rw [Cart.size_k] at hx
  rw [Cart.size_smul]
  exact hx.mul hy

variable {f g : K → K}

theorem mul (h : Fog b n M f) (g' : Fog b n N g) :
    Fog b n (M*N) (fun t => f t * g t) := h.smul g'

theorem mul_left (h : Fog b n 1 f) (g' : Fog b n M g) :
    Fog b n M (fun t => f t * g t) :=
  one_mul M ▸ h.mul g'

theorem mul_right (h : Fog b n M f) (g' : Fog b n 1 g) :
    Fog b n M (fun t => f t * g t) :=
  mul_one M ▸ h.mul g'

theorem pow (h : Fog b n M f) (k : ℕ) : Fog b n (M^k) (fun t => f t ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ k ih => simp only [pow_succ]; exact ih.mul h

theorem comp {f : K → A} (hf : Fog b n M f) (hg : Fog b n 1 g) (d : Set.MapsTo g delta delta) :
    Fog b n M (fun t => f (g t)) := by
  induction n generalizing f with
  | zero =>
    refine ⟨hf.arc.comp hg.arc d, fun ht => hf.bound (d ht), ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
    exact hf.bound (d zero_mem_delta)
  | succ n ih =>
    have d₀ := d zero_mem_delta
    have h := hg.shift.smul (ih (hf.dd d₀) (hg.down (Nat.le_succ _)))
    rw [one_mul] at h
    refine (h.unshift.add (.const (hf.bound d₀))).congr ?_
    intro t _
    beta_reduce
    rw [← smul_assoc, smul_shiftZ, smul_ddZ, sub_add_cancel]

-- Stability of a unit

theorem same (h : Fog b n M f) (h₀ : M ≲ₖ[b] f 0) {t : K} (ht : t ∈ delta) :
    f t ≐ₖ[b] M := by
  refine ⟨h.val ht, ?_⟩
  by_cases e : M = 0
  · exact e ▸ KBound.zero
  obtain ⟨r,hr⟩ := exists_exact e
  have hs : f 0 - f t ≺ₖ[b] M :=
    ((high_iff_kstrict.mp (h.arc.high_sub (fun _ => h.price hr.price)
      zero_mem_delta ht)).trans_bound (exactPrice_iff_ksame.mp hr).2).mono Wispy.le_thin
  by_contra hh
  change f t ≺ₖ[b] M at hh
  have k := hs.add hh
  rw [sub_add_cancel] at k
  exact k h₀

theorem inv (h : Fog b n M f) (h₀ : M ≲ₖ[b] f 0) :
    Fog b n M⁻¹ (fun t => (f t)⁻¹) := by
  by_cases e : M = 0
  · subst M
    exact zero.congr (fun t ht => by rw [h.eq_zero ht, inv_zero])
  have s t (ht : t ∈ delta) := (h.same h₀ ht).symm
  have hp₀ := (s _ zero_mem_delta).1.nz e
  have b₀ := (s _ zero_mem_delta).inv.2
  induction n with
  | zero =>
    obtain ⟨r,hr⟩ := exists_exact e
    have low : Low r (f 0) := low_iff_kbound.mpr
      ((exactPrice_iff_ksame.mp hr).2.trans (h₀.mono Wispy.le_thin))
    refine fog_scalar_iff.mpr ⟨h.arc.inv (fun _ => h.price hr.price) low,
      fun _ ht => (s _ ht).inv.2, ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
    exact b₀
  | succ n ih =>
    have h₁ := h.shift.mul (ih (h.down (Nat.le_succ _)))
    rw [mul_inv_cancel₀ e] at h₁
    refine (sub (.constK b₀) ((constK b₀).mul_right h₁).unshift).congr ?_
    intro t ht
    beta_reduce
    rw [smul_eq_mul, mul_left_comm t, ← mul_assoc t, ← smul_eq_mul t,
      smul_shiftZ, sub_mul, mul_sub, mul_inv_cancel₀ ((s t ht).1.nz e),
      mul_one, inv_mul_cancel_left₀ hp₀, sub_sub_cancel]

theorem div (h : Fog b n M f) (g' : Fog b n N g) (h₀ : N ≲ₖ[b] g 0) :
    Fog b n (M/N) (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact h.mul (g'.inv h₀)

end Fog

/-!
### Newton interpolation

We use the Newton form of the interpolant (adding each **new** node at the
head of the list). Any nodes in the disc work; denominators need not be estimated.
We work on lists of *distinct* points, to let us apply bounds to as-yet
non-differentiable functions.
-/

@[expose] def nodeProd : List K → K → K
  | [], _ => 1
  | x::l, t => (t-x) * nodeProd l t

section
variable {X Y : Type} [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y]
omit [ArcTheory] [GenericAPI.SizeTheory]

/-- Polynomial of degree less than list length interpolating at the nodes
(used when the list has no repetitions). -/
@[expose] def newton (f : K → X) : List K → K → X
  | [], _ => 0
  | x::l, t => newton f l t + nodeProd l t •
      ((nodeProd l x)⁻¹ • (f x - newton f l x))

/-- Residual divided by the node product (used off-list). -/
@[expose] def newtonErr (f : K → X) (l : List K) (t : K) : X :=
  (nodeProd l t)⁻¹ • (f t - newton f l t)

variable {f : K → X} {l : List K} {t : K}

theorem newton_cons (f : K → X) (x) (l) (t) :
    newton f (x::l) t = newton f l t + nodeProd l t • newtonErr f l x := by
  rw [newton]; rfl

theorem nodeProd_zero : nodeProd l t = 0 ↔ t ∈ l := by
  induction l with
  | nil => simp [nodeProd]
  | cons _ _ ih => simp [nodeProd, sub_eq_zero, ih]

theorem newton_at (f : K → X) (ht : t ∈ l) : newton f l t = f t := by
  induction l with
  | nil => cases ht
  | cons x l ih =>
    rw [newton_cons]
    by_cases h : t ∈ l
    · rw [nodeProd_zero.mpr h, zero_smul, add_zero, ih h]
    obtain rfl := (List.mem_cons.mp ht).resolve_right h
    rw [newtonErr, smul_inv_smul₀ (nodeProd_zero.not.mpr h), add_sub_cancel]

theorem smul_newtonErr (f : K → X) (l) (t) :
    nodeProd l t • newtonErr f l t = f t - newton f l t := by
  by_cases ht : t ∈ l
  · rw [newton_at f ht, sub_self, nodeProd_zero.mpr ht, zero_smul]
  rw [newtonErr, smul_inv_smul₀ (nodeProd_zero.not.mpr ht)]

theorem newton_congr {g : K → X} (h : ∀ x ∈ l, f x = g x) :
    newton f l = newton g l := by
  induction l with
  | nil => funext t; rw [newton,newton]
  | cons x _ ih =>
    funext t
    rw [newton,newton, h _ List.mem_cons_self, ih (fun y hy => h y (.tail _ hy))]

theorem newtonErr_congr {g : K → X} (h : ∀ x ∈ t::l, f x = g x) :
    newtonErr f l t = newtonErr g l t := by
  rw [newtonErr, newtonErr, newton_congr (fun y hy => h y (.tail _ hy)), h _ List.mem_cons_self]

theorem newton_idem (f : K → X) (l) : newton (newton f l) l = newton f l :=
  newton_congr (fun _ => newton_at f)

theorem newton_on {p : X → Prop} (h : ∀ x ∈ l, p (f x)) (h0 : p 0)
    (ha : ∀ x y, p x → p y → p (x+y)) (hs : ∀ c : K, ∀ x, p x → p (c • x)) (t) :
    p (newton f l t) := by
  induction l generalizing t with
  | nil => rw [newton]; exact h0
  | cons x l ih =>
    rw [newton, sub_eq_add_neg, ← neg_one_smul K]
    have hi := ih (fun y hy => h y (.tail _ hy))
    exact ha _ _ (hi t) (hs _ _ (hs _ _ (ha _ _ (h _ List.mem_cons_self) (hs _ _ (hi x)))))

theorem newton_map (L : X →ₗ[K] Y) (f : K → X) (l t) :
    newton (fun s => L (f s)) l t = L (newton f l t) := by
  induction l generalizing t with
  | nil => rw [newton,newton,map_zero]
  | cons x l ih =>
    rw [newton,newton,map_add,map_smul,map_smul,map_sub,ih,ih]

theorem newtonErr_map (L : X →ₗ[K] Y) (f : K → X) (l t) :
    newtonErr (fun s => L (f s)) l t = L (newtonErr f l t) := by
  rw [newtonErr,newtonErr,map_smul,map_sub,newton_map]

theorem newton_sub (f g : K → X) (l t) :
    newton (fun s => f s - g s) l t = newton f l t - newton g l t := by
  induction l generalizing t with
  | nil => rw [newton,newton,newton, sub_self]
  | cons x l ih =>
    rw [newton,newton,newton, ih,ih]
    simp only [smul_sub]
    abel

theorem newtonErr_sub (f g : K → X) (l t) :
    newtonErr (fun s => f s - g s) l t = newtonErr f l t - newtonErr g l t := by
  rw [newtonErr,newtonErr,newtonErr,newton_sub]
  simp only [smul_sub]
  abel

theorem newtonErr_newton (f : K → X) (l t) :
    newtonErr (newton f l) l t = 0 := by
  rw [newtonErr,newton_idem,sub_self,smul_zero]

theorem newton_zero (h : ∀ x ∈ l, f x = 0) (t) : newton f l t = 0 :=
  newton_on (p := (· = 0)) h rfl
    (fun _ _ hx hy => by rw [hx, hy, add_zero]) (fun _ _ hx => by rw [hx,smul_zero]) t

-- Universal stencil

private def deposit (x : K) : K → K := fun y => if x = y then 1 else 0

private def consume (f : K → X) (l : List K) : (K → K) →ₗ[K] X where
  toFun g := ∑ x ∈ l.toFinset, g x • f x
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, RingHom.id_apply]

private theorem reproduce (f : K → X) (l : List K) {x} (hx : x ∈ l) :
    f x = consume f l (deposit x) := by
  change f x = ∑ y ∈ l.toFinset, deposit x y • f y
  simp [deposit, ite_smul, hx]

/-- Weights representing interpolation as a finite linear combination. -/
def newtonWeight (l : List K) (t : K) : K → K := newton deposit l t

/-- Weights representing divided difference as a finite linear combination. -/
def errWeight (l : List K) (t : K) : K → K := newtonErr deposit l t

theorem newton_sum (f : K → X) (l t) :
    newton f l t = ∑ x ∈ l.toFinset, newtonWeight l t x • f x := by
  change newton f l t = consume f l (newton deposit l t)
  rw [← newton_map, ← newton_congr (fun _ => reproduce f l)]

theorem newtonErr_sum (f : K → X) (l t) :
    newtonErr f l t = ∑ x ∈ (t::l).toFinset, errWeight l t x • f x := by
  change newtonErr f l t = consume f (t::l) (newtonErr deposit l t)
  rw [← newtonErr_map, ← newtonErr_congr (fun _ => reproduce f (t::l))]

end

/-- Distinct points of the open disc. -/
structure Nodes (l : List K) : Prop where
  nodup : l.Nodup
  mem {x} : x ∈ l → x ∈ delta

variable {l : List K} {t : K}

namespace Nodes

omit [ArcTheory] [GenericAPI.SizeTheory]

theorem nil : Nodes [] := ⟨.nil, fun h => nomatch h⟩

theorem cons (hl : Nodes l) (ht : t ∈ delta) (hn : t ∉ l) : Nodes (t::l) where
  nodup := List.nodup_cons.mpr ⟨hn,hl.nodup⟩
  mem h := (List.mem_cons.mp h).elim (· ▸ ht) hl.mem

theorem tail (h : Nodes (t::l)) : Nodes l :=
  ⟨(List.nodup_cons.mp h.nodup).2, fun he => h.mem (.tail _ he)⟩

theorem head (h : Nodes (t::l)) : t ∈ delta := h.mem List.mem_cons_self

theorem notMem (h : Nodes (t::l)) : t ∉ l := (List.nodup_cons.mp h.nodup).1

end Nodes

namespace Fog
variable [Wispy b] {f : K → A}

theorem vanishing (h : Fog b n M f) (hl : Nodes l) (hz : ∀ x ∈ l, f x = 0)
    (hn : l.length ≤ n) (ht : t ∈ delta) : size (f t) ≲ₖ[b] nodeProd l t * M := by
  induction l generalizing f n with
  | nil => rw [nodeProd, one_mul]; exact h.bound ht
  | cons x l ih =>
    cases n with
    | zero => cases hn
    | succ n =>
      have hz₀ := hz _ List.mem_cons_self
      have eq y : (y-x) • ddZ f x y = f y := by rw [smul_ddZ, hz₀, sub_zero]
      have hz' y (hy : y ∈ l) : ddZ f x y = 0 := by
        have hv := eq y
        rw [hz _ (.tail _ hy)] at hv
        exact (smul_eq_zero.mp hv).resolve_left
          (sub_ne_zero.mpr fun e => hl.notMem (e ▸ hy))
      have hi := ih (h.dd hl.head) hl.tail hz' (Nat.le_of_succ_le_succ hn)
      rw [← eq, Cart.size_smul, nodeProd, mul_assoc]
      exact .mul (.abs .rfl) hi

omit [Wispy b] [ArcTheory] in
theorem err_of_sub (h : size (f t - newton f l t) ≲ₖ[b] nodeProd l t * M) :
    size (newtonErr f l t) ≲ₖ[b] M := by
  rw [newtonErr]
  by_cases e : nodeProd l t = 0
  · rw [e,inv_zero,zero_smul,Cart.size_zero]
    exact .zero
  rw [Cart.size_smul]
  have k := (ksame_abs (nodeProd l t)⁻¹).1.mul h
  rwa [inv_mul_cancel_left₀ e] at k

theorem err_of_newton (h : Fog b n M f) (hl : Nodes l) (hn : l.length ≤ n)
    (hi : Fog b n M (newton f l)) (ht : t ∈ delta) : size (newtonErr f l t) ≲ₖ[b] M :=
  err_of_sub ((h.sub hi).vanishing hl
    (fun _ hx => sub_eq_zero.mpr (newton_at f hx).symm) hn ht)

theorem node (hl : Nodes l) : Fog b n 1 (nodeProd l) := by
  induction l with
  | nil => exact one.congr fun _ _ => by rw [nodeProd]
  | cons x l ih =>
    exact ((id.sub (.constK (small hl.head))).mul_left (ih hl.tail)).congr fun _ _ => by
      rw [nodeProd]

theorem term (hl : Nodes l) {a : A} (ha : size a ≲ₖ[b] M) :
    Fog b n M (fun t => nodeProd l t • a) := by
  simpa only [one_mul] using (node (n := n) hl).smul (.const ha)

theorem newton_short (h : Fog b n M f) (hl : Nodes l) (hn : l.length ≤ n+1) (m : ℕ) :
    Fog b m M (newton f l) := by
  induction l generalizing m with
  | nil => exact zero.congr fun _ _ => by rw [newton]
  | cons x l ih =>
    have le : l.length ≤ n := Nat.le_of_succ_le_succ hn
    have hi := ih hl.tail (le.trans (Nat.le_succ n))
    have he := h.err_of_newton hl.tail le (hi n) hl.head
    exact ((hi m).add (term hl.tail he)).congr (fun _ _ => by rw [newton_cons])

theorem err (h : Fog b n M f) (hl : Nodes l) (hn : l.length ≤ n) (ht : t ∈ delta) :
    size (newtonErr f l t) ≲ₖ[b] M :=
  h.err_of_newton hl hn (h.newton_short hl (hn.trans (Nat.le_succ n)) n) ht

theorem thin_all (h : Fog b n M f) (m) : Fog thin m M f :=
  of_thin h.arc (fun _ => (h.up Wispy.le_thin).bound)

theorem err_thin (h : Fog b n M f) (hl : Nodes l) (ht : t ∈ delta) :
    size (newtonErr f l t) ≲ₖ[thin] M :=
  (h.thin_all _).err hl le_rfl ht

theorem of_zero (h : Fog thin m M f) (ht : t ∈ delta) (hz : f t = 0) : Fog b 0 M f := by
  by_cases e : M = 0
  · subst M; exact zero.congr (fun _ ht => (h.eq_zero ht).symm)
  obtain ⟨r,hr⟩ := exists_exact e
  have hp : ∀ x ∈ delta, Price r (f x) := fun _ => h.price hr.price
  refine mk' hr h.arc hp ?_
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
  have hs := h.arc.high_sub hp zero_mem_delta ht
  rw [hz, sub_zero] at hs
  exact of_high hr hs

theorem mul_node (h : Fog b n M f) (ht : t ∈ delta) :
    Fog b (n+1) M (fun x => (x-t) • f x) :=
  ((h.translate ht).unshift.translate (mem_delta.mp ht).neg).congr (fun x _ => by
    beta_reduce; rw [add_neg_cancel_left, add_comm (-t) x, sub_eq_add_neg])

theorem term_late (hl : Nodes l) (hlt : n < l.length) {a : A} (ha : size a ≲ₖ[thin] M) :
    Fog b n M (fun t => nodeProd l t • a) := by
  induction l generalizing n with
  | nil => cases hlt
  | cons x l ih =>
    cases n with
    | zero =>
      refine (term (n := 0) hl ha).of_zero hl.head ?_
      rw [nodeProd_zero.mpr List.mem_cons_self, zero_smul]
    | succ n =>
      exact ((ih hl.tail (Nat.lt_of_succ_lt_succ hlt)).mul_node hl.head).congr
        (fun _ _ => by rw [nodeProd, mul_smul])

theorem longer {x : K} (hl : Nodes l) (h : Fog b n M (newton f l))
    (he : size (newtonErr f l x) ≲ₖ[thin] M)
    (he' : l.length ≤ n → size (newtonErr f l x) ≲ₖ[b] M) :
    Fog b n M (newton f (x::l)) := by
  rcases le_or_gt l.length n with le|gt
  · exact (h.add (term hl (he' le))).congr (fun _ _ => by rw [newton_cons])
  · exact (h.add (term_late hl gt he)).congr (fun _ _ => by rw [newton_cons])

theorem newton (h : Fog b n M f) (hl : Nodes l) :
    Fog b n M (newton f l) := by
  induction l with
  | nil => exact zero.congr fun _ _ => by rw [Mem.newton]
  | cons x l ih =>
    exact longer hl.tail (ih hl.tail) (h.err_thin hl.tail hl.head)
      (fun le => h.err hl.tail le hl.head)

end Fog

/-! ### Criteria -/

variable [Wispy b]

/-- Approximation to any price on each closed subdisc. -/
theorem fog_of_approx {f : K → A}
    (h : ∀ r : ℝ, 0 < r → ∀ p, ∃ g, Fog b n M g ∧ ∀ t, Price r t → Price p (f t - g t)) :
    Fog b n M f := by
  have a : Arc f := by
    refine arc_of_approx (fun r hr p => ?_)
    obtain ⟨g,hg,he⟩ := h r hr p
    exact ⟨g,hg.arc,he⟩
  by_cases e : M = 0
  · subst M
    refine Fog.zero.congr (fun t ht => (zero_of_price (fun p => ?_)).symm)
    obtain ⟨r,hr,hp⟩ := mem_delta.mp ht
    obtain ⟨g,hg,he⟩ := h r hr p
    have hh := he t hp
    rwa [hg.eq_zero ht,sub_zero] at hh
  obtain ⟨q,hq⟩ := exists_exact e
  refine Fog.mk' hq a (fun t ht => ?_) (fun j hj => ?_)
  · obtain ⟨r,hr,hp⟩ := mem_delta.mp ht
    obtain ⟨g,hg,he⟩ := h r hr q
    have s := (he _ hp).add (hg.price hq.price ht)
    rwa [sub_add_cancel] at s
  · obtain ⟨g,hg,he⟩ := h 1 zero_lt_one (q+1+j)
    have s := (a.sub hg.arc).price_coeffZ_of_bound zero_lt_one he j
    rw [a.coeffZ_sub hg.arc, mul_one, add_sub_cancel_right] at s
    have k := Fog.kadd (Fog.of_high hq (s.high (lt_add_one q))) (hg.coeff j hj)
    rwa [sub_add_cancel] at k

omit [ArcTheory] [GenericAPI.SizeTheory] in
private theorem fresh_node (l : List K) (r : ℝ) : ∃ x, Price r x ∧ x ∉ l := by
  have hi : (Set.range (fun n : ℕ => mon r * (n:K))).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h =>
      Nat.cast_injective (mul_left_cancel₀ (mon_pos r).ne' h))
  obtain ⟨_, ⟨n,rfl⟩,hn⟩ := hi.exists_notMem_finset l.toFinset
  simp only [List.mem_toFinset] at hn
  exact ⟨_,by simpa using (Price.mon r).mul (Price.natCast n),hn⟩

omit [ArcTheory] [GenericAPI.SizeTheory] in
theorem price_nodeProd (hl : ∀ x ∈ l, Price r x) (ht : Price r t) :
    Price (r*l.length) (nodeProd l t) := by
  induction l with
  | nil => simp only [List.length_nil, Nat.cast_zero, mul_zero, nodeProd]; exact .one
  | cons x l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one, mul_add, mul_one, add_comm, nodeProd]
    exact (ht.sub (hl _ List.mem_cons_self)).mul (ih fun _ hx => hl _ (.tail _ hx))

/-- Recover estimates from divided differences, with feedback hypothesis.
This form lets one handle an *implicit* analytic disc: the `f i` are components
of the solution; in `step` one can evaluate a residual at the polynomial
interpolant while **assuming** estimates on the interpolant. The residual then
vanishes on the nodes, so can be exceptionally small by `Fog.vanishing`. -/
theorem fog_of_nodes {ι : Type} {f : ι → K → A} {M : ι → K}
    (h0 : ∀ i, size (f i 0) ≲ₖ[b] M i)
    (step : ∀ (l : List K), Nodes l → 0 ∈ l →
      (∀ i, Fog b n (M i) (newton (f i) l)) →
      ∀ (c : Budget), (c = thin ∨ (c = b ∧ l.length ≤ n)) →
      ∀ t ∈ delta, t ∉ l → ∀ i, size (newtonErr (f i) l t) ≲ₖ[c] M i)
    (i : ι) : Fog b n (M i) (f i) := by
  refine fog_of_approx (fun r hr p => ?_)
  have claim (k : ℕ) :
      ∃ l : List K, Nodes l ∧ 0 ∈ l ∧ k ≤ l.length ∧ (∀ x ∈ l, Price r x) ∧
        ∀ i, Fog b n (M i) (newton (f i) l) := by
    induction k with
    | zero =>
      refine ⟨[0], Nodes.nil.cons zero_mem_delta List.not_mem_nil, List.mem_cons_self,
        Nat.zero_le _, ?_, fun i => (Fog.const (h0 i)).congr ?_⟩
      · intro x hx; rw [List.mem_singleton.mp hx]; exact .zero
      · intro x _; rw [newton,newton,nodeProd,newton,nodeProd]; simp
    | succ k ih =>
      obtain ⟨l,hl,hz,hlen,hp,hf⟩ := ih
      obtain ⟨t,ht,hn⟩ := fresh_node l r
      have e := step l hl hz hf
      refine ⟨t::l,hl.cons (ht.high hr) hn, .tail _ hz, Nat.succ_le_succ hlen, ?_, fun j =>
        Fog.longer hl (hf j) (e _ (.inl rfl) t (ht.high hr) hn j)
          (fun le => e _ (.inr ⟨rfl,le⟩) t (ht.high hr) hn j)⟩
      exact fun y hy => (List.mem_cons.mp hy).elim (· ▸ ht) (hp y)
  obtain ⟨q,hq⟩ := exists_price (M i)
  obtain ⟨k,hk⟩ := exists_nat_ge ((p-q)/r)
  obtain ⟨l,hl,hz,hlen,hp,hf⟩ := claim k
  refine ⟨_,hf i,fun t ht => ?_⟩
  by_cases e : t ∈ l
  · rw [newton_at _ e, sub_self]; exact .zero
  have h := step l hl hz hf thin (.inl rfl) _ (ht.high hr) e i
  have pe := Cart.price_size.mp (price_iff_kbound.mpr (h.trans (price_iff_kbound.mp hq)))
  rw [← smul_newtonErr]
  exact ((price_nodeProd hp ht).smul pe).mono
    (sub_le_iff_le_add.mp ((div_le_iff₀' hr).mp (hk.trans (Nat.cast_le.mpr hlen))))

theorem fog_of_err {f : K → A}
    (h : ∀ (l : List K), Nodes l → ∀ c, (c = thin ∨ (c = b ∧ l.length ≤ n)) →
      ∀ t ∈ delta, t ∉ l → size (newtonErr f l t) ≲ₖ[c] M) :
    Fog b n M f := by
  refine fog_of_nodes (ι := Unit) (M := fun _ => M) (f := fun _ => f) (fun _ => ?_)
    (fun l hl _ _ c hc t ht hn _ => h l hl c hc t ht hn) ()
  have he := h [] .nil b (.inr ⟨rfl, Nat.zero_le _⟩) 0 zero_mem_delta List.not_mem_nil
  rwa [newtonErr,newton,nodeProd, sub_zero, inv_one, one_smul] at he

/-- Transfer under bounded linear operations, only tested on finite
linear combinations of samples. -/
theorem fog_of_linear {ι : Type} {f : ι → K → A} {g : K → B} {M : ι → K}
    (hf : ∀ i, Fog b n (M i) (f i))
    (h : ∀ c, (c = thin ∨ c = b) →
      ∀ (s : Finset K) (a : K → K), (∀ t ∈ s, t ∈ delta) →
        (∀ i, size (∑ t ∈ s, a t • f i t) ≲ₖ[c] M i) →
        size (∑ t ∈ s, a t • g t) ≲ₖ[c] N) :
    Fog b n N g := by
  refine fog_of_err (fun l hl c hc t ht hn => ?_)
  rw [newtonErr_sum]
  have ht' := hl.cons ht hn
  refine h c (hc.imp id And.left) _ _ (fun _ hu => ht'.mem (List.mem_toFinset.mp hu))
    (fun i => ?_)
  rw [← newtonErr_sum]
  rcases hc with rfl|⟨rfl,le⟩
  · exact (hf i).err_thin hl ht
  · exact (hf i).err hl le ht

theorem fog_integralZ {α : Type} [Reps α R]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [GenericAPI.BoundTheory] {μ : MeasureZ α} [μ.Finite] {f : K → α → B}
    (h : ∀ x ∈ μ.set, Fog b n M (fun t => f t x))
    (hl : ∀ t ∈ delta, LiftsOn (f t) μ.set) :
    Fog b n (μ.mass*M) (fun t => integralZ μ (f t)) := by
  refine fog_of_linear (fun x : μ.set => h x.1 x.2) (fun _ _ s a hs htest => ?_)
  have hL : LiftsOn (fun x => ∑ t ∈ s, a t • f t x) μ.set :=
    .sum fun t ht => .smul (.const _) (hl _ (hs _ ht))
  simp only [← integralZ_smul, ← integralZ_sum]
  rcases size_integralZ_le_or_zero (μ := μ) hL with hzero|⟨x,hx,he⟩
  · rw [hzero, Cart.size_zero]; exact .zero
  · exact (KBound.of_le (Cart.size_nonneg _) he).trans
      (.mul (.abs .rfl) (htest ⟨x,hx⟩))

/-- To estimate the first few coefficients one need only match samples on short
lists. The length cutoff is useful when a preliminary interpolation of inputs
gains orders of control up to this length (see `Fog.newton_short`). -/
theorem fog_of_short {f : K → A} (hf : Fog thin m M f)
    (h : ∀ (l : List K), Nodes l → l.length ≤ n+1 →
      ∃ g, Fog b n M g ∧ ∀ x ∈ l, f x = g x) :
    Fog b n M f := by
  refine fog_of_err (fun l hl c hc t ht hn => ?_)
  rcases hc with rfl|⟨rfl,le⟩
  · exact hf.err_thin hl ht
  · obtain ⟨g,hg,he⟩ := h _ (hl.cons ht hn) (Nat.succ_le_succ le)
    rw [newtonErr_congr he]
    exact hg.err hl le ht

theorem fog_of_samples {f : K → A}
    (h : ∀ (l : List K), Nodes l → ∀ c, (c = thin ∨ (c = b ∧ l.length ≤ n+1)) →
      ∃ g, Fog c n M g ∧ ∀ x ∈ l, f x = g x) :
    Fog b n M f := by
  refine fog_of_err (fun l hl c hc t ht hn => ?_)
  obtain ⟨g,hg,he⟩ := h _ (hl.cons ht hn) c
    (hc.imp_right fun ⟨e,le⟩ => ⟨e,Nat.succ_le_succ le⟩)
  rw [newtonErr_congr he]
  rcases hc with rfl|⟨rfl,le⟩
  · exact hg.err_thin hl ht
  · exact hg.err hl le ht

/-! ### Parameter derivatives

Here is a way to avoid higher mixed derivative algebra. For an analytic
function of two variables, good bounds along many rays through the origin extend
to another ray. Moreover one can divide out a factor vanishing along a ray
at the cost of just **one** order of control.
-/

namespace Ray

/-- Coarse control on the bidisc. -/
structure Base (M : K) (f : K → K → A) : Prop where
  vert {t : K} : t ∈ delta → Fog thin 0 M (f t)
  horiz {u} : u ∈ delta → Arc (fun t => f t u)

@[expose] def ray (a : ℝ) (f : K → K → A) (t : K) : A := f t (K.real a * t)

@[expose] def cut (a : ℝ) (f : K → K → A) (t : K) : K → A := ddZ (f t) (K.real a * t)

omit [ArcTheory] [GenericAPI.SizeTheory] in
theorem rm (a : ℝ) (ht : t ∈ delta) : K.real a * t ∈ delta := by
  simpa only [zero_add, mem_delta] using (Price.real a).mul_high (mem_delta.mp ht)

variable {f : K → K → A}

theorem diagonal (h : Base M f) {g : K → K} (a : Arc g) (d : Set.MapsTo g delta delta) :
    Fog thin 0 M (fun t => f t (g t)) :=
  Fog.of_thin
    (arc_diag (fun t s => f t (g s)) (fun _ ht => (h.vert ht).arc.comp a d)
      (fun _ ht => h.horiz (d ht)))
    (fun _ ht => (h.vert ht).bound (d ht))

theorem raw (h : Base M f) (a) : Fog thin 0 M (ray a f) :=
  diagonal h (.mul (.const _) .id) (fun _ => rm a)

theorem cut_base (h : Base M f) (a) : Base M (cut a f) where
  vert ht := ((h.vert ht).thin_all _).dd (rm a ht)
  horiz {u} hu := by
    let x t := K.real a * t
    have xa : Arc x := .mul (.const _) .id
    have xd t ht : x t ∈ delta := rm a ht
    have hl t (ht : t ∈ delta) : Arc (fun q => f t (x t + q • (1:K))) := by
      simp only [smul_eq_mul,mul_one]
      exact ((h.vert ht).translate (xd t ht)).arc
    have hr q (hq : q ∈ delta) : Arc (fun t => f t (x t + q • (1:K))) := by
      simp only [smul_eq_mul,mul_one]
      exact (diagonal h (xa.add (.const _)) (fun t ht => (mem_delta.mp (xd t ht)).add hq)).arc
    refine (arc_slopeZ hl hr (xa.neg.add (.const u))
      (fun t ht => (mem_delta.mp (xd t ht)).neg.add hu)).congr (fun t _ => ?_)
    beta_reduce
    rw [slopeZ_eq_shiftZ]
    simp only [smul_eq_mul,mul_one]
    rfl

omit [ArcTheory] [GenericAPI.SizeTheory] [Arcs A] [Cart A] in
theorem formula (a c : ℝ) (f : K → K → A) (t : K) :
    K.real (c-a) • t • ray c (cut a f) t = ray c f t - ray a f t := by
  unfold ray cut
  rw [← mul_smul, map_sub, sub_mul, smul_ddZ]

omit [Wispy b] in
private theorem times {g : K → A} (h : Fog b n M g) (a : ℝ) :
    Fog b n M (fun t => K.real a • g t) :=
  h.linear (K.real a • LinearMap.id) (fun x hx => by
    change size (K.real a • x) ≲ₖ[b] M
    rw [Cart.size_smul]
    exact .mul_left (.abs (.real _)) hx)

theorem cut_other (h : Base M f) {a c} (ha : Fog b (n+1) M (ray a f))
    (hc : Fog b (n+1) M (ray c f)) (he : c ≠ a) : Fog b n M (ray c (cut a f)) := by
  have g : Fog b (n+1) M (fun t => t • ray c (cut a f) t) := by
    refine (times (hc.sub ha) ((c-a)⁻¹)).congr ?_
    intro t _
    beta_reduce
    rw [← formula, ← mul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr he),
      map_one,one_smul]
  have k := g.shift
  rwa [Fog.shift_smul (raw (cut_base h a) c).arc] at k

open Filter

/-- Polarization by dividing out rays. -/
theorem extend (h : Base M f) (hr : ∀ᶠ a in atTop, Fog b n M (ray a f))
    (c) : Fog b n M (ray c f) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,ha⟩ := hr.exists
    have p := raw h c
    have d := p.sub (ha.thin_all _)
    have k := d.of_zero (b := b) zero_mem_delta (by simp [ray])
    exact (k.add ha).congr fun t _ => sub_add_cancel ..
  | succ n ih =>
    obtain ⟨a,ha⟩ := hr.exists
    have q : Fog b n M (ray c (cut a f)) := by
      apply ih (cut_base h a)
      filter_upwards [hr, eventually_gt_atTop a] using fun _ hg he =>
        cut_other h ha hg he.ne'
    refine ((times q.unshift (c-a)).add ha).congr ?_
    intro t _
    beta_reduce
    rw [formula, sub_add_cancel]

theorem cut_all (h : Base M f) (hr : ∀ᶠ a in atTop, Fog b (n+1) M (ray a f))
    (a c) : Fog b n M (ray c (cut a f)) := by
  apply extend (cut_base h a) _ c
  have ha := extend h hr a
  filter_upwards [hr, eventually_gt_atTop a] using fun _ hg he => cut_other h ha hg he.ne'

end Ray

/-- Differentiation in the second variable at zero. -/
theorem fog_partial {f : K → K → A} (h : Ray.Base M f)
    (hr : ∀ a : ℝ, Fog b (n+1) M (fun t => f t (K.real a * t))) :
    Fog b n M (fun t => difZ (f t) 0 1) := by
  refine (Ray.cut_all h (Filter.Eventually.of_forall hr) 0 0).congr ?_
  intro t _
  simp only [Ray.ray, Ray.cut, ddZ, shiftZ, map_zero, zero_mul, zero_add, neg_zero, slopeZ_zero]

omit [GenericAPI.SizeTheory] [ArcTheory] [Arcs A] [Cart A] in
theorem coeff_succ (f : K → A) (n) :
    coeffZ f (n+1) = ((n:K)+1)⁻¹ • coeffZ (fun t => difZ f t 1) n := by
  rw [coeffZ, coeffZ, iterZ_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    mul_inv, mul_smul]

namespace Fog
variable {f : K → A}

theorem deriv (h : Fog b (n+1) M f) : Fog b n M (fun t => difZ f t 1) := by
  let f' := fun t => difZ f t 1
  have a : Arc f' := h.arc.hol.arc_difZ .delta .id (.const _) (fun _ ht => ht)
  have hp r (hr : Price r M) t (ht : t ∈ delta) : Price r (f' t) := by
    simpa using h.arc.price_difZ (fun _ => h.price hr) ht Price.one
  by_cases e : M = 0
  · subst M
    exact zero.congr (fun t ht => (zero_of_price (fun r => hp r .zero t ht)).symm)
  obtain ⟨r,hr⟩ := exists_exact e
  refine mk' hr a (hp r hr.price) (fun j hj => ?_)
  have eg : coeffZ f' j = (j+1 : K) • coeffZ f (j+1) := by
    rw [coeff_succ,smul_inv_smul₀ (by positivity)]
  rw [eg,Cart.size_smul]
  have hj' := KBound.real (b := b) (j+1)
  simp only [map_add, map_natCast, map_one] at hj'
  exact hj'.abs.mul_left (h.coeff _ (Nat.succ_le_succ hj))

omit [GenericAPI.SizeTheory] [ArcTheory] [Wispy b] in
private theorem val_small_fact (j : ℕ) : |((j:K)+1)⁻¹| ≲ₖ[b] 1 := by
  simpa using (KBound.real (b := b) ((j+1:ℝ)⁻¹)).abs

theorem of_deriv (a : Arc f) (h0 : size (f 0) ≲ₖ[b] M)
    (h : Fog b n M (fun t => difZ f t 1)) :
    Fog b (n+1) M f := by
  have hp r (hr : Price r M) t (ht : t ∈ delta) : Price r (f t) := by
    refine (a.convs_sum_range ht).price (Filter.Eventually.of_forall (fun k =>
      Price.sum fun j _ => ?_))
    have cp : size (coeffZ f j) ≲ₖ[thin] M := by
      cases j with
      | zero => rw [coeffZ_zero]; exact h0.mono Wispy.le_thin
      | succ j =>
        rw [coeff_succ, Cart.size_smul]
        exact (val_small_fact j).mul_left ((h.thin_all j).coeff _ le_rfl)
    have cp' := Cart.price_size.mp (price_iff_kbound.mpr (cp.trans (price_iff_kbound.mp hr)))
    simpa using ((mem_delta.mp ht).price.pow j).smul cp'
  by_cases e : M = 0
  · subst M
    exact zero.congr (fun t ht => (zero_of_price (fun r => hp r .zero t ht)).symm)
  obtain ⟨r,hr⟩ := exists_exact e
  refine mk' hr a (hp r hr.price) ?_
  rintro (_|j) hj
  · rwa [coeffZ_zero]
  rw [coeff_succ, Cart.size_smul]
  exact (val_small_fact j).mul_left (h.coeff _ (Nat.le_of_succ_le_succ hj))

/-! ### Elementary functions -/
variable [ElemTheory]
variable {g : K → K}

omit [ArcTheory] [Wispy b] [ElemTheory] in
private theorem order_zero (a : Arc g) (h : ∀ t ∈ delta, g t ≲ₖ[b] M) :
    Fog b 0 M g := by
  refine fog_scalar_iff.mpr ⟨a,h,fun j hj => ?_⟩
  rw [Nat.eq_zero_of_le_zero hj,coeffZ_zero]
  exact h 0 zero_mem_delta

private theorem trig (h : Fog b n 1 g) :
    Fog b n 1 (fun t => (g t).sin) ∧ Fog b n 1 (fun t => (g t).cos) := by
  have hp t (ht : t ∈ delta) : Price 0 (g t - g 0) :=
    (h.price .one ht).sub (h.price .one zero_mem_delta)
  have sa := h.arc.sin hp
  have ca := h.arc.cos hp
  have sf : Fog b 0 1 (fun t => (g t).sin) :=
    order_zero sa (fun t _ => .of_abs_le (by rw [abs_one]; apply K.abs_sin_le_one))
  have cf : Fog b 0 1 (fun t => (g t).cos) :=
    order_zero ca (fun t _ => .of_abs_le (by rw [abs_one]; apply K.abs_cos_le_one))
  induction n with
  | zero => exact ⟨sf,cf⟩
  | succ n ih =>
    obtain ⟨s,c⟩ := ih (h.down (Nat.le_succ n))
    exact ⟨of_deriv sa sf.center ((c.mul_left h.deriv).congr
      (fun t ht => (h.arc.hasDifZ ht 1).sin.difZ.symm)),
      of_deriv ca cf.center ((s.neg.mul_left h.deriv).congr
      (fun t ht => (h.arc.hasDifZ ht 1).cos.difZ.symm))⟩

theorem sin (h : Fog b n 1 g) : Fog b n 1 (fun t => (g t).sin) := (trig h).1

theorem cos (h : Fog b n 1 g) : Fog b n 1 (fun t => (g t).cos) := (trig h).2

theorem log (h : Fog b n M g) (h₀ : M ≲ₖ[b] g 0) (hc : K.log (g 0) ≲ₖ[b] 1) :
    Fog b n 1 (fun t => (g t).log) := by
  have cs : size (K.log (g 0)) ≲ₖ[b] 1 := by rw [Cart.size_k]; exact hc.abs
  by_cases e : M = 0
  · subst M
    exact (constK hc).congr (fun t ht => congrArg _ ((h.eq_zero zero_mem_delta).trans
      (h.eq_zero ht).symm))
  obtain ⟨r,hr⟩ := exists_exact e
  have low : Low r (g 0) :=
    low_iff_kbound.mpr ((exactPrice_iff_ksame.mp hr).2.trans (h₀.mono Wispy.le_thin))
  have a := h.arc.log low (fun t ht => (h.price hr.price ht).sub
    (h.price hr.price zero_mem_delta))
  cases n with
  | zero =>
    refine mk' .one a (fun _ _ => .log _) (fun j hj => ?_)
    rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
    exact cs
  | succ n =>
    have p := h.deriv.div (h.down (Nat.le_succ _)) h₀
    rw [div_self e] at p
    exact of_deriv a cs (p.congr fun t ht =>
      ((h.arc.hasDifZ ht 1).log ((h.same h₀ ht).2.nz e)).difZ.symm)

theorem sqrt (h : Fog b n M g) (h₀ : M ≲ₖ[b] g 0) (hg : 0 < g 0) :
    Fog b n (K.sqrt (g 0)) (fun t => (g t).sqrt) := by
  have e := (K.sqrt_pos.mpr hg).ne'
  have cs : size (K.sqrt (g 0)) ≲ₖ[b] K.sqrt (g 0) :=
    by rw [Cart.size_k]; exact KBound.rfl.abs
  obtain ⟨r,hr⟩ := exists_exact hg.ne'
  have hp t := (h.mono h₀).price hr.price (t := t)
  have a := h.arc.sqrt hr.low (fun t ht => (hp t ht).sub hr.price)
  have pos t (ht : t ∈ delta) : 0 < g t := by
    have q := h.arc.high_sub hp zero_mem_delta ht
    have k := ((high_iff_kstrict.mp q).trans_bound (exactPrice_iff_ksame.mp hr).2).lt
    rw [abs_of_pos hg] at k
    exact (sub_lt_self_iff _).mp ((le_abs_self _).trans_lt k)
  induction n with
  | zero =>
    refine mk' (hr.sqrt hg.le) a (fun t ht => (hp t ht).sqrt) (fun j hj => ?_)
    rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
    exact cs
  | succ n ih =>
    have f := ih (h.down (Nat.le_succ _))
    have d := (h.mono h₀).deriv.div f .rfl
    have eq : g 0 / K.sqrt (g 0) = K.sqrt (g 0) := by
      rw [div_eq_iff e, ← sq, K.sq_sqrt hg.le]
    rw [eq] at d
    have u : (2:K)⁻¹ ≲ₖ[b] 1 := by
      simpa only [map_inv₀,map_ofNat] using KBound.real (b := b) ((2:ℝ)⁻¹)
    refine of_deriv a cs (((constK u).mul_left d).congr ?_)
    intro t ht
    beta_reduce
    rw [((h.arc.hasDifZ ht 1).sqrt (pos t ht)).difZ, mul_comm 2, ← div_div,
      inv_mul_eq_div]

end Fog

/-! ### Cartesian operations -/

section
omit [Wispy b]

omit [ArcTheory] in
theorem fog_size_iff {x : A} : size x ≲ₖ[b] M ↔ ∀ i, Cart.coord x i ≲ₖ[b] M := by
  refine ⟨fun h i => (KBound.of_abs_le ((Cart.abs_coord_le_size x i).trans
    (le_abs_self _))).trans h, fun h => ?_⟩
  let := Fintype.ofFinite (Cart.Index A)
  have le : size x ≤ ∑ i, |Cart.coord x i| :=
    Cart.size_le_iff.mpr ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _),
      fun i => Finset.single_le_sum (f := (|Cart.coord x ·|))
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)⟩
  exact (KBound.of_le (Cart.size_nonneg _) le).trans (.sum fun i _ => (h i).abs)

theorem Fog.coord {f : K → A} (h : Fog b n M f) (i) :
    Fog b n M (fun t => Cart.coord (f t) i) :=
  h.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap) (fun _ hx => by
    rw [Cart.size_k]; exact (fog_size_iff.mp hx i).abs)

theorem fog_coord_iff {f : K → A} :
    Fog b n M f ↔ ∀ i, Fog b n M (fun t => Cart.coord (f t) i) := by
  refine ⟨Fog.coord, fun h => ?_⟩
  have a := Cart.arc_iff.mpr (fun i => (h i).arc)
  refine ⟨a, fun ht => fog_size_iff.mpr (fun i => (h i).val ht),
    fun j hj => fog_size_iff.mpr (fun i => ?_)⟩
  have e := a.coeffZ_linear ((LinearMap.proj i).comp Cart.coord.toLinearMap) j
  change coeffZ (fun t => Cart.coord (f t) i) j = Cart.coord (coeffZ f j) i at e
  rw [← e]
  exact (h i).coef j hj

theorem fog_prod_iff {f : K → A × B} :
    Fog b n M f ↔ Fog b n M (fun t => (f t).1) ∧ Fog b n M (fun t => (f t).2) := by
  rw [fog_coord_iff, fog_coord_iff (A := A), fog_coord_iff (A := B)]
  exact ⟨fun h => ⟨fun i => h (Sum.inl i), fun i => h (Sum.inr i)⟩,
    fun h => by rintro (i|i); exact h.1 i; exact h.2 i⟩

theorem fog_pi_iff {ι : Type} [Finite ι] {C : ι → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, Prices (C i)]
    [∀ i, Arcs (C i)] [∀ i, Cart (C i)]
    {f : K → ∀ i, C i} :
    Fog b n M f ↔ ∀ i, Fog b n M (fun t => f t i) := by
  rw [fog_coord_iff]
  exact ⟨fun h i => fog_coord_iff.mpr (fun j => h ⟨i,j⟩),
    fun h => by rintro ⟨i,j⟩; exact (h i).coord j⟩

theorem fog_kc_iff {f : K → KC} :
    Fog b n M f ↔ Fog b n M (fun t => (f t).re) ∧ Fog b n M (fun t => (f t).im) :=
  fog_coord_iff.trans ⟨fun h => ⟨h false,h true⟩, fun h => by rintro (_|_); exact h.1; exact h.2⟩

end

namespace Fog
variable {f g : K → KC}
open scoped ComplexConjugate

section
omit [Wispy b]

theorem re (h : Fog b n M f) : Fog b n M (fun t => (f t).re) := (fog_kc_iff.mp h).1
theorem im (h : Fog b n M f) : Fog b n M (fun t => (f t).im) := (fog_kc_iff.mp h).2

theorem ofK {f : K → K} (h : Fog b n M f) : Fog b n M (fun t => KC.ofK (f t)) :=
  fog_kc_iff.mpr (by
    simp only [KC.ofK_re, KC.ofK_im]
    exact ⟨h,.zero⟩)

theorem «conj» (h : Fog b n M f) : Fog b n M (fun t => conj (f t)) := by
  rw [fog_kc_iff]
  simp only [KC.conj_re, KC.conj_im]
  exact ⟨h.re,h.im.neg⟩

end

theorem cmul (h : Fog b n M f) (g' : Fog b n N g) : Fog b n (M*N) (fun t => f t * g t) := by
  rw [fog_kc_iff]
  simp only [KC.mul_re, KC.mul_im]
  exact ⟨(h.re.mul g'.re).sub (h.im.mul g'.im), (h.re.mul g'.im).add (h.im.mul g'.re)⟩

end Fog

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
