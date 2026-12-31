module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# Fourier calculus: basic notions

Coordinate pairing `pairZ` puts a Cartesian space in duality with a copy of itself.
`PhaseBand` controls **both** support and regularity of liftable functions.
`SoftZ` is the analogue of Schwartz space.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
noncomputable section

variable [Zoom]

/-! ## Phase space -/

section PhaseBand

variable {A B R S : Type} [Reps A R] [Reps B S]
variable [Sub A] [Prices A] [Arcs A] [Zero B] [Arcs B]

/-- Both position and frequency cost bounds. Larger prices = larger phase band.

A liftable function on `A` with support in the `-p` price ball and holomorphic
on each open `q`-disc. For liftable functions of bounded support between
Cartesian spaces (also Cartesian on raw representatives), with complex scalars
on `B`, this regularity condition is equivalent to Fourier support in the
`-q` price ball. -/
structure PhaseBand (p q : ℝ) (f : A → B) : Prop where
  lifts : Lifts f
  support : ∀ x, f x ≠ 0 → Price (-p) x
  hol : ∀ x, Hol f (disc q x)

/-- Liftable, bounded support, and regular at some fixed power scale.
Equivalently (in the Cartesian case) bounded support and bounded Fourier support,
with liftability. -/
@[expose] def SoftZ (f : A → B) : Prop :=
  ∃ p, PhaseBand p p f

variable {p q p' q' : ℝ} {f : A → B}

/-- Relax the phase cost bounds. -/
theorem PhaseBand.mono (hf : PhaseBand p q f) (hp : p ≤ p') (hq : q ≤ q') :
    PhaseBand p' q' f where
  lifts := hf.lifts
  support x hn := (hf.support x hn).mono (neg_le_neg hp)
  hol x _ hg hm := hf.hol x hg fun _ ht => High.mono (hm ht) hq

theorem PhaseBand.softZ (hf : PhaseBand p q f) : SoftZ f :=
  ⟨max p q, hf.mono (le_max_left ..) (le_max_right ..)⟩

theorem SoftZ.lifts (hf : SoftZ f) : Lifts f :=
  let ⟨_, h⟩ := hf
  h.lifts

theorem PhaseBand.eq_zero (hf : PhaseBand p q f) {x : A} (hx : ¬ Price (-p) x) : f x = 0 :=
  not_ne_iff.mp fun hn => hx (hf.support x hn)

end PhaseBand

/-! ## Coordinate pairing -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Cartesian pairing over `K` (dot product of coordinates).
Expand by `pairZ_eq`. -/
def pairZ (x y : A) : K :=
  letI := Fintype.ofFinite (Cart.Index A)
  ∑ i, Cart.coord x i * Cart.coord y i

theorem pairZ_eq [Fintype (Cart.Index A)] (x y : A) :
    pairZ x y = ∑ i, Cart.coord x i * Cart.coord y i := by
  have : Fintype.ofFinite (Cart.Index A) = ‹Fintype (Cart.Index A)› := Subsingleton.elim ..
  unfold pairZ
  rw [this]

theorem pairZ_comm (x y : A) : pairZ x y = pairZ y x := by
  simp only [pairZ, mul_comm]

theorem pairZ_add_left (x y z : A) : pairZ (x + y) z = pairZ x z + pairZ y z := by
  simp [pairZ, add_mul, Finset.sum_add_distrib]

theorem pairZ_smul_left (t : K) (x y : A) : pairZ (t • x) y = t * pairZ x y := by
  simp [pairZ, mul_assoc, Finset.mul_sum]

theorem pairZ_add_right (x y z : A) : pairZ x (y + z) = pairZ x y + pairZ x z := by
  rw [pairZ_comm, pairZ_add_left, pairZ_comm x y, pairZ_comm x z]

theorem pairZ_smul_right (x : A) (t : K) (y : A) : pairZ x (t • y) = t * pairZ x y := by
  rw [pairZ_comm, pairZ_smul_left, pairZ_comm]

/-- Curried bilinear pairing. -/
@[expose] def pairZLinear : A →ₗ[K] A →ₗ[K] K where
  toFun x := {
    toFun := pairZ x
    map_add' := pairZ_add_right x
    map_smul' := pairZ_smul_right x
  }
  map_add' x y := LinearMap.ext (pairZ_add_left x y)
  map_smul' t x := LinearMap.ext (pairZ_smul_left t x)

@[simp] theorem pairZLinear_apply (x y : A) : pairZLinear x y = pairZ x y := rfl

@[simp] theorem pairZ_zero_right (x : A) : pairZ x 0 = 0 :=
  map_zero (pairZLinear x)

@[simp] theorem pairZ_zero_left (x : A) : pairZ 0 x = 0 := by
  rw [pairZ_comm, pairZ_zero_right]

@[simp] theorem pairZ_neg_right (x y : A) : pairZ x (-y) = -pairZ x y :=
  map_neg (pairZLinear x) y

@[simp] theorem pairZ_neg_left (y x : A) : pairZ (-y) x = -pairZ y x := by
  rw [pairZ_comm, pairZ_neg_right, pairZ_comm x y]

theorem pairZ_sub_right (x y z : A) : pairZ x (y - z) = pairZ x y - pairZ x z :=
  map_sub (pairZLinear x) y z

theorem pairZ_sub_left (y z x : A) : pairZ (y - z) x = pairZ y x - pairZ z x := by
  rw [pairZ_comm, pairZ_sub_right, pairZ_comm x y, pairZ_comm x z]

theorem Price.pairZ {p q : ℝ} {x y : A} (hx : Price p x) (hy : Price q y) :
    Price (p + q) (pairZ x y) :=
  Price.sum fun i _ => (Cart.price_iff.mp hx i).mul (Cart.price_iff.mp hy i)

theorem High.pairZ {p q : ℝ} {x y : A} (hx : High p x) (hy : Price q y) :
    High (p + q) (pairZ x y) := by
  obtain ⟨_, hp, hx⟩ := hx
  exact (hx.pairZ hy).high (add_lt_add_left hp q)

theorem Price.pairZ_high {p q : ℝ} {x y : A} (hx : Price p x) (hy : High q y) :
    High (p + q) (ZoomCalc.pairZ x y) := by
  rw [pairZ_comm, add_comm]
  exact hy.pairZ hx

@[simp] theorem pairZ_k (x y : K) : pairZ x y = x * y := by
  let : Fintype (Cart.Index K) := inferInstanceAs (Fintype Unit)
  rw [pairZ_eq]
  change ∑ _i : Unit, x * y = _
  exact Fintype.sum_unique _

theorem pairZ_prod {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (x y : A × B) : pairZ x y = pairZ x.1 y.1 + pairZ x.2 y.2 := by
  let := Fintype.ofFinite (Cart.Index A)
  let := Fintype.ofFinite (Cart.Index B)
  let : Fintype (Cart.Index (A × B)) := inferInstanceAs (Fintype (_ ⊕ _))
  simp only [pairZ_eq]
  exact Fintype.sum_sum_type _

theorem pairZ_pi {ι : Type} [Fintype ι] {B : ι → Type}
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] [∀ i, Prices (B i)]
    [∀ i, Arcs (B i)] [∀ i, Cart (B i)] (x y : ∀ i, B i) :
    pairZ x y = ∑ i, pairZ (x i) (y i) := by
  let : ∀ i, Fintype (Cart.Index (B i)) := fun _ => Fintype.ofFinite _
  let : Fintype (Cart.Index (∀ i, B i)) := inferInstanceAs (Fintype ((i : ι) × Cart.Index (B i)))
  simp only [pairZ_eq]
  exact Fintype.sum_sigma _

section Renderer
open Ultra

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Raw renderer using Cartesian coordinates. -/
theorem Reads.pairZ [Fintype (Cart.Index A)]
    {x y : A} {u v : Hy R} (hx : Reads x u) (hy : Reads y v) :
    Reads (pairZ x y) (∑ i : Cart.Index A,
      RepsCart.coord (A := A) u i * RepsCart.coord (A := A) v i) := by
  rw [pairZ_eq]
  exact Reads.sum fun i _ => (RepsCart.reads_iff.mp hx i).mul (RepsCart.reads_iff.mp hy i)

theorem LiftsOn.pairZ {D S : Type} [Reps D S] {f g : D → A} {s : Set D}
    (hf : LiftsOn f s) (hg : LiftsOn g s) : LiftsOn (fun x => pairZ (f x) (g x)) s := by
  let := Fintype.ofFinite (Cart.Index A)
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨fun x => ∑ i, RepsCart.coord (A := A) (u x) i * RepsCart.coord (A := A) (v x) i,
    fun _ hx _ hr => (hu hx hr).pairZ (hv hx hr)⟩

end Renderer

/-! ## Nondegeneracy -/

theorem pairZ_self_nonneg (x : A) : 0 ≤ pairZ x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem mul_self_le_pairZ (x : A) (i : Cart.Index A) :
    Cart.coord x i * Cart.coord x i ≤ pairZ x x := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [pairZ_eq]
  exact Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem high_pairZ_self {p : ℝ} {x : A} :
    High (p + p) (pairZ x x) ↔ High p x := by
  refine ⟨fun h => Cart.high_iff.mpr fun i => not_low_iff.mp fun g => ?_,
    fun h => h.pairZ h.price⟩
  exact (g.mul g) (h.of_abs_le <| (abs_of_nonneg (mul_self_nonneg _)).le.trans
    ((mul_self_le_pairZ x i).trans (le_abs_self _)))

theorem low_pairZ_self {p : ℝ} {x : A} :
    Low (p + p) (pairZ x x) ↔ Low p x :=
  not_congr high_pairZ_self

theorem price_pairZ_self {p : ℝ} {x : A} :
    Price (p + p) (pairZ x x) ↔ Price p x :=
  ⟨fun h => Price.close fun _ hq =>
    (high_pairZ_self.mp (h.high (add_lt_add hq hq))).price, fun h => h.pairZ h⟩

theorem pairZ_self_eq_zero {x : A} : pairZ x x = 0 ↔ x = 0 :=
  ⟨fun h => zero_of_price fun _ => price_pairZ_self.mp (h ▸ Price.zero),
    fun h => h ▸ pairZ_zero_left _⟩

theorem pairZ_left_ext {x y : A} (h : ∀ z, pairZ x z = pairZ y z) : x = y :=
  sub_eq_zero.mp <| pairZ_self_eq_zero.mp (by rw [pairZ_sub_left, h, sub_self])

theorem pairZ_right_ext {x y : A} (h : ∀ z, pairZ z x = pairZ z y) : x = y :=
  sub_eq_zero.mp <| pairZ_self_eq_zero.mp (by rw [pairZ_sub_right, h, sub_self])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
