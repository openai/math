module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Arc calculus with explicit fees

`FairZ p x f` uses the same non-negative exponent `p` to bound both the
width of holomorphicity and the magnitude of the function there. It's useful
for calculations with generous polynomial slack in a hierarchy of scales.
For example,

* `hf.mul hg` adds fees;
* `hf.inv hl` for `hl : Low q (f x)` costs `2*p+q`;
* `hf.dif hv` (differentiate along constant direction of price zero)
  costs `2*p`.

We include:

* Second-order estimate `Hol.price_taylor₂Z` on discs;
  e.g. `FairZ.taylor` gives error price `2*q-3*p` for displacement
  of price `q`.
* Lemmas for matrices. Dot notation like `Arc.detZ`, `Price.detZ`,
  `Hol.detZ`, `HolAt.detZ`, `HasDifZ.detZ`. Also `.matrix_invZ`,
  `.dotZ`, `.transposeZ`, `.entryZ`, `.matMulZ`, `.mulVecZ`, `.vecMulZ`.
  For `FairZ` (and lemmas already in `Base.Complex`) drop the trailing
  `Z`: e.g. `FairZ.matMul`, `Price.matMul`.

For field-width calculations, aim write bottom-up chains like

```
(hf.det.plus (hg.minus hh)).mono (by rw [Fintype.card_fin]; rarith [hb])
```

(notice `.add`/`.sub` use common fee while `.plus`/`.minus` use sum).
Import `SmoothBranching.RealArith` if using that tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open scoped RealArith
open Set

variable [Zoom] {X A B C : Type} {p q r : ℝ}

section
variable [Prices X] [Arcs X] {x y : X}
variable [Prices A] [Arcs A] {f g : X → A}
variable [Prices B] [Arcs B]

section
variable [Sub X]

/-- Holomorphicity and price with a single nonnegative fee. -/
structure FairZ (p : ℝ) (x : X) (f : X → A) : Prop where
  nonneg : 0 ≤ p
  hol : Hol f (disc p x)
  bound : ∀ y ∈ disc p x, Price (-p) (f y)

namespace FairZ

theorem mono (hf : FairZ p x f) (h : p ≤ q) : FairZ q x f :=
  ⟨hf.nonneg.trans h, hf.hol.mono (disc_anti h),
    fun y hy => (hf.bound y (disc_anti h hy)).mono (neg_le_neg h)⟩

theorem congr (hf : FairZ p x f) (h : EqOn f g (disc p x)) : FairZ p x g :=
  ⟨hf.nonneg, hf.hol.congr h, fun y hy => h hy ▸ hf.bound y hy⟩

theorem holAt (hf : FairZ p x f) : HolAt f x :=
  ⟨p, hf.hol⟩

theorem const {a : A} (hp : 0 ≤ p) (ha : Price (-p) a) : FairZ p x (fun _ => a) :=
  ⟨hp, .const _, fun _ _ => ha⟩

theorem const₀ {a : A} (ha : Price 0 a) : FairZ 0 x (fun _ => a) :=
  .const le_rfl (by rw [neg_zero]; exact ha)

theorem zero [AddCommGroup A] [PriceGroup A] : FairZ 0 x (fun _ => (0:A)) :=
  .const₀ .zero

theorem one [One A] [PriceOne A] : FairZ 0 x (fun _ => (1:A)) :=
  .const₀ .one

theorem fst {f : X → A × B} (hf : FairZ p x f) : FairZ p x (fun y => (f y).1) :=
  ⟨hf.nonneg, hf.hol.fst, fun _ hy => (hf.bound _ hy).fst⟩

theorem snd {f : X → A × B} (hf : FairZ p x f) : FairZ p x (fun y => (f y).2) :=
  ⟨hf.nonneg, hf.hol.snd, fun _ hy => (hf.bound _ hy).snd⟩

theorem pair {g : X → B} (hf : FairZ p x f) (hg : FairZ p x g) :
    FairZ p x (fun y => (f y, g y)) :=
  ⟨hf.nonneg, hf.hol.pair hg.hol, fun _ hy => (hf.bound _ hy).pair (hg.bound _ hy)⟩

variable {ι : Type} {F : ι → Type} [∀ i, Prices (F i)] [∀ i, Arcs (F i)]

theorem apply {f : X → ∀ i, F i} (hf : FairZ p x f) (i : ι) : FairZ p x (fun y => f y i) :=
  ⟨hf.nonneg, hf.hol.apply i, fun _ hy => (hf.bound _ hy).apply i⟩

theorem pi {f : X → ∀ i, F i} (hp : 0 ≤ p) (hf : ∀ i, FairZ p x (fun y => f y i)) :
    FairZ p x f :=
  ⟨hp, hol_pi_iff.mpr (fun i => (hf i).hol),
    fun _ hy => price_pi_iff.mpr fun i => (hf i).bound _ hy⟩

theorem pi' [Nonempty ι] {f : X → ∀ i, F i} (hf : ∀ i, FairZ p x (fun y => f y i)) :
    FairZ p x f :=
  .pi (hf (Classical.arbitrary ι)).nonneg hf

theorem pull [Prices C] [Sub C] [Arcs C] {z : C} {g : C → X}
    (hf : FairZ p x f) (hg : Hol g (disc p z)) (hm : MapsTo g (disc p z) (disc p x)) :
    FairZ p z (fun w => f (g w)) :=
  ⟨hf.nonneg, hf.hol.comp hg hm, fun _ hw => hf.bound _ (hm hw)⟩

section
variable [AddCommGroup A] [Module K A] [Cart A]

theorem add (hf : FairZ p x f) (hg : FairZ p x g) : FairZ p x (fun y => f y + g y) :=
  ⟨hf.nonneg, hf.hol.add hg.hol, fun _ hy => (hf.bound _ hy).add (hg.bound _ hy)⟩

theorem neg (hf : FairZ p x f) : FairZ p x (fun y => -f y) :=
  ⟨hf.nonneg, hf.hol.neg, fun _ hy => (hf.bound _ hy).neg⟩

theorem sub (hf : FairZ p x f) (hg : FairZ p x g) : FairZ p x (fun y => f y - g y) :=
  ⟨hf.nonneg, hf.hol.sub hg.hol, fun _ hy => (hf.bound _ hy).sub (hg.bound _ hy)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : X → ι → A} (hp : 0 ≤ p)
    (hf : ∀ i ∈ s, FairZ p x (fun y => f y i)) : FairZ p x (fun y => ∑ i ∈ s, f y i) :=
  ⟨hp, .sum fun _ hi => (hf _ hi).hol,
    fun _ hy => .sum fun _ hi => (hf _ hi).bound _ hy⟩

theorem plus (hf : FairZ p x f) (hg : FairZ q x g) : FairZ (p+q) x (fun y => f y + g y) :=
  (hf.mono (le_add_of_nonneg_right hg.nonneg)).add (hg.mono (le_add_of_nonneg_left hf.nonneg))

theorem minus (hf : FairZ p x f) (hg : FairZ q x g) : FairZ (p+q) x (fun y => f y - g y) :=
  (hf.mono (le_add_of_nonneg_right hg.nonneg)).sub (hg.mono (le_add_of_nonneg_left hf.nonneg))

theorem linear [AddCommGroup B] [Module K B] [Cart B] (hf : FairZ p x f) (L : A →ₗ[K] B)
    (h : ∀ a, Price (-p) a → Price (-p) (L a)) : FairZ p x (fun y => L (f y)) :=
  ⟨hf.nonneg, hf.hol.linear L, fun _ hy => h _ (hf.bound _ hy)⟩

end

theorem binary [Prices C] [Arcs C] {g : X → B}
    (hf : FairZ p x f) (hg : FairZ q x g) (op : A → B → C)
    (h : ∀ {d : K → A} {e : K → B}, Arc d → Arc e → Arc (fun t => op (d t) (e t)))
    (hb : ∀ {a b}, Price (-p) a → Price (-q) b → Price (-p + -q) (op a b)) :
    FairZ (p+q) x (fun y => op (f y) (g y)) := by
  have l := disc_anti (x := x) (le_add_of_nonneg_right (a := p) hg.nonneg)
  have r := disc_anti (x := x) (le_add_of_nonneg_left (a := q) hf.nonneg)
  refine ⟨add_nonneg hf.nonneg hg.nonneg, ?_, fun y hy => ?_⟩
  · intro c hc hm
    exact h ((hf.hol.mono l).arc hc hm) ((hg.hol.mono r).arc hc hm)
  · rw [neg_add]
    exact hb (hf.bound _ (l hy)) (hg.bound _ (r hy))

theorem smul [AddCommGroup A] [Module K A] [Cart A] {c : X → K}
    (hc : FairZ p x c) (hf : FairZ q x f) : FairZ (p+q) x (fun y => c y • f y) :=
  hc.binary hf (· • ·) Arc.smul Price.smul

section
variable [Ring A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A] [Cart A] [PriceMul A]

theorem mul (hf : FairZ p x f) (hg : FairZ q x g) : FairZ (p+q) x (fun y => f y * g y) :=
  hf.binary hg (· * ·) Arc.mul Price.mul

theorem pow [PriceOne A] (hf : FairZ p x f) (n : ℕ) : FairZ (n*p) x (fun y => f y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using (one (x := x) (A := A))
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

end

end FairZ
end

namespace FairZ

section
variable [AddCommGroup X] [PriceGroup X]

theorem price (hf : FairZ p x f) : Price (-p) (f x) :=
  hf.bound x mem_disc_self

theorem center (hf : FairZ p x f) (hy : y ∈ disc p x) : FairZ p y f :=
  ⟨hf.nonneg, hf.hol.center hy, fun _ hz => hf.bound _ (disc_subset hy hz)⟩

theorem id (hp : 0 ≤ p) (hx : Price (-p) x) : FairZ p x (fun y => y) :=
  ⟨hp, .id, fun y hy => (sub_add_cancel y x) ▸
    (((mem_disc.mp hy).price.mono (by rarith [hp])).add hx)⟩

theorem id_zero : FairZ 0 (0:X) (fun y => y) :=
  .id le_rfl .zero

end

variable [ArcTheory] [AddCommGroup X] [Module K X] [Cart X]

section
variable [AddCommGroup A] [Module K A] [Cart A]

theorem price_sub (hf : FairZ p x f) (hy : y ∈ disc p x) (hd : Price q (y-x)) :
    Price (q-2*p) (f y - f x) :=
  (hf.hol.price_sub_disc hf.bound hy mem_disc_self hd).mono (by rarith)

theorem high_sub (hf : FairZ p x f) (hy : y ∈ disc p x) (hd : High q (y-x)) :
    High (q-2*p) (f y - f x) :=
  (hf.hol.high_sub_disc hf.bound hy mem_disc_self hd).mono (by rarith)

theorem mapsTo (hf : FairZ p x f) (h : -p ≤ q) :
    MapsTo f (disc (2*p+q) x) (disc q (f x)) :=
  fun _ hy => mem_disc.mpr
    ((hf.high_sub (disc_anti (by rarith [h]) hy) (mem_disc.mp hy)).mono (by rarith))

theorem comp {g : A → B} (hg : FairZ q (f x) g) (hf : FairZ p x f) :
    FairZ (2*p+q) x (fun y => g (f y)) := by
  have hm := hf.mapsTo (show -p ≤ q by rarith [hf.nonneg,hg.nonneg])
  have hh : p ≤ 2*p+q := by rarith [hf.nonneg,hg.nonneg]
  exact ⟨hf.nonneg.trans hh, hg.hol.comp (hf.mono hh).hol hm,
    fun _ hy => (hg.bound _ (hm hy)).mono (by rarith [hf.nonneg])⟩

theorem price_difZ (hf : FairZ p x f) {v} (hv : Price q v) :
    Price (q-2*p) (difZ f x v) :=
  (hf.hol.price_difZ_disc hf.bound mem_disc_self hv).mono (by rarith)

theorem dif_fair (hf : FairZ p x f) {v : X → X} (hv : FairZ q x v) :
    FairZ (2*p+q) x (fun y => difZ f y (v y)) := by
  have h : p ≤ 2*p+q := by rarith [hf.nonneg,hv.nonneg]
  have h' : q ≤ 2*p+q := by rarith [hf.nonneg]
  refine ⟨hf.nonneg.trans h, ?_, fun _ hy => ?_⟩
  · intro c hc hm
    exact (hf.mono h).hol.arc_difZ (.disc ..) hc ((hv.mono h').hol.arc hc hm) hm
  · exact ((hf.center (disc_anti h hy)).price_difZ
      (hv.bound _ (disc_anti h' hy))).mono (by rarith)

theorem dif (hf : FairZ p x f) {v : X} (hv : Price 0 v) :
    FairZ (2*p) x (fun y => difZ f y v) :=
  (hf.dif_fair (.const₀ hv)).mono (by rarith)

theorem low (hf : FairZ p x f) (hl : Low q (f x)) (hy : y ∈ disc (2*p+q) x) :
    Low q (f y) := by
  have := hl.sub (mem_disc.mp (hf.mapsTo (hf.price.le hl) hy)).sub_symm
  rwa [sub_sub_cancel] at this

theorem exact (hf : FairZ p x f) (he : ExactPrice q (f x)) (hy : y ∈ disc (2*p+q) x) :
    ExactPrice q (f y) := by
  have := he.sub (mem_disc.mp (hf.mapsTo (hf.price.le he.low) hy)).sub_symm
  rwa [sub_sub_cancel] at this

end

section
variable [Field A] [Module K A] [Cart A] [IsScalarTower K A A] [SMulCommClass K A A]
  [PriceOne A] [PriceMul A] [PriceInv A]

theorem inv (hf : FairZ p x f) (hl : Low q (f x)) :
    FairZ (2*p+q) x (fun y => (f y)⁻¹) := by
  have h : p ≤ 2*p+q := by rarith [hf.price.le hl]
  obtain ⟨r,hr⟩ := between hf.price hl
  refine ⟨hf.nonneg.trans h, (hf.mono h).hol.inv (p := r) ?_,
    fun _ hy => (hf.low hl hy).inv.mono (by rarith [hf.nonneg])⟩
  exact fun _ hy => hf.exact hr (disc_anti (by rarith [hr.price.le hl]) hy)

theorem div (hf : FairZ p x f) (hg : FairZ r x g) (hl : Low q (g x)) :
    FairZ (p+(2*r+q)) x (fun y => f y / g y) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hl)

end

variable {k : X → K}

theorem pos (hf : FairZ p x k) (hx : 0 ≤ k x) (hl : Low q (k x)) (hy : y ∈ disc (2*p+q) x) :
    0 < k y := by
  have := (mem_disc.mp (hf.mapsTo (hf.price.le hl) hy)).abs_lt hl
  rw [abs_of_nonneg hx, abs_lt, lt_sub_iff_add_lt, neg_add_cancel] at this
  exact this.1

theorem post₀ {g : K → A} (hf : FairZ p x k) (hg : Hol g (disc 0 (k x)))
    (hb : ∀ t, Price 0 (g t)) : FairZ (2*p) x (fun y => g (k y)) := by
  have : FairZ 0 (k x) g := ⟨le_rfl, hg, fun _ _ => (hb _).mono (by rarith)⟩
  exact (this.comp hf).mono (by rarith)

variable [ElemTheory]

theorem sqrt (hf : FairZ p x k) (hl : Low q (k x)) :
    FairZ (2*p+q) x (fun y => K.sqrt (k y)) := by
  have h : p ≤ 2*p+q := by rarith [hf.price.le hl]
  refine ⟨hf.nonneg.trans h, (hol_sqrt hl).comp (hf.mono h).hol
    (hf.mapsTo (hf.price.le hl)), fun _ hy => ?_⟩
  exact (hf.bound _ (disc_anti h hy)).sqrt.mono (by rarith [h,hf.nonneg])

theorem sin (hf : FairZ p x k) : FairZ (2*p) x (fun y => K.sin (k y)) :=
  hf.post₀ (hol_sin _) Price.sin

theorem cos (hf : FairZ p x k) : FairZ (2*p) x (fun y => K.cos (k y)) :=
  hf.post₀ (hol_cos _) Price.cos

theorem phase (hf : FairZ p x k) : FairZ (2*p) x (fun y => KC.phase (k y)) :=
  hf.post₀ (hol_phase _) Price.phase

theorem wave (hf : FairZ p x k) : FairZ (2*p) x (fun y => KC.wave (k y)) :=
  hf.post₀ (hol_wave _) Price.wave

theorem smoothTransition (hf : FairZ p x k) : FairZ (2*p) x (fun y => K.smoothTransition (k y)) :=
  hf.post₀ (hol_smoothTransition _) Price.smoothTransition

theorem flatGlue (hf : FairZ p x k) : FairZ (2*p) x (fun y => K.flatGlue (k y)) :=
  hf.post₀ (hol_flatGlue _) Price.flatGlue

end FairZ
end

/-! ## Matrix calculus -/

variable {l m n : Type}

open scoped Matrix

section
omit [Zoom]
variable [Prices A]

theorem Price.transposeZ {M : Matrix m n A} (h : Price p M) : Price p Mᵀ :=
  fun j i => h.entry i j

variable [Fintype n]

section
variable [CommRing A] [PriceGroup A] [PriceMul A]

theorem Price.dotZ {u v : n → A} (hu : Price p u) (hv : Price q v) :
    Price (p+q) (u ⬝ᵥ v) :=
  Price.sum fun i _ => (hu i).mul (hv i)

theorem Price.vecMulZ {u : n → A} {M : Matrix n m A} (hu : Price p u) (h : Price q M) :
    Price (p+q) (u ᵥ* M) :=
  fun j => Price.sum fun i _ => (hu i).mul (h i j)

variable [PriceOne A] [DecidableEq n] {M : Matrix n n A}

theorem price_det_colsZ {w : n → ℝ} (h : ∀ i j, Price (w j) (M i j)) :
    Price (∑ j, w j) M.det := by
  rw [Matrix.det_apply']
  apply Price.sum
  intro σ _
  exact ((Price.intCast _).mul (Price.prod (P := w) fun j _ => h (σ j) j)).mono (by rw [zero_add])

theorem price_det_rowsZ {w : n → ℝ} (h : ∀ i j, Price (w i) (M i j)) :
    Price (∑ i, w i) M.det := by
  rw [← Matrix.det_transpose]
  exact price_det_colsZ fun j i => h i j

theorem Price.detZ (h : Price p M) : Price (Fintype.card n * p) M.det := by
  simpa using price_det_colsZ (w := fun _ => p) h

theorem Price.adjugateZ (h : Price p M) :
    Price (((Fintype.card n:ℝ)-1)*p) M.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  let w (k : n) := p - if k = j then p else 0
  have : (∑ k, w k) = ((Fintype.card n:ℝ)-1)*p := by
    simp [w, Finset.sum_sub_distrib, sub_mul]
  rw [← this]
  apply price_det_rowsZ
  intro k l
  rw [Matrix.updateRow_apply]
  unfold w
  split
  · rw [sub_self, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  · rw [sub_zero]
    exact h k l

end

variable [Field A] [PriceGroup A] [PriceMul A] [PriceOne A] [PriceInv A]
  [DecidableEq n] {M : Matrix n n A}

theorem Price.matrix_invZ (h : Price p M) (hl : Low q M.det) :
    Price (-q + ((Fintype.card n:ℝ)-1)*p) M⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact fun i j => hl.inv.mul (h.adjugateZ.entry i j)

end

section
variable [Arcs A]

theorem Arc.transposeZ {f : K → Matrix m n A} (hf : Arc f) :
    Arc (fun t => (f t)ᵀ) :=
  fun j i => hf i j

variable [Prices A] [CommRing A] [Module K A] [Cart A]
  [SMulCommClass K A A] [IsScalarTower K A A]

theorem Arc.prodZ {ι : Type*} {s : Finset ι} {f : K → ι → A}
    (h : ∀ i ∈ s, Arc (fun t => f t i)) : Arc (fun t => ∏ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on
  · simp only [Finset.prod_empty]
    exact .const _
  · rename_i i s hi ih
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype n]

theorem Arc.dotZ {f : K → n → A} {g : K → n → A}
    (hf : Arc f) (hg : Arc g) : Arc (fun t => f t ⬝ᵥ g t) :=
  Arc.sum fun j _ => (hf j).mul (hg j)

theorem Arc.mulVecZ {f : K → Matrix m n A} {g : K → n → A}
    (hf : Arc f) (hg : Arc g) : Arc (fun t => f t *ᵥ g t) :=
  fun i => Arc.sum fun j _ => (hf i j).mul (hg j)

theorem Arc.vecMulZ {f : K → n → A} {g : K → Matrix n m A}
    (hf : Arc f) (hg : Arc g) : Arc (fun t => f t ᵥ* g t) :=
  fun j => Arc.sum fun i _ => (hf i).mul (hg i j)

theorem Arc.matMulZ {f : K → Matrix l n A} {g : K → Matrix n m A}
    (hf : Arc f) (hg : Arc g) : Arc (fun t => f t * g t) :=
  fun i k => Arc.sum fun j _ => (hf i j).mul (hg j k)

variable [DecidableEq n] {f : K → Matrix n n A}

theorem Arc.detZ (hf : Arc f) : Arc (fun t => (f t).det) := by
  simp only [Matrix.det_apply']
  exact .sum fun σ _ => (Arc.const _).mul (.prodZ fun j _ => hf (σ j) j)

theorem Arc.adjugateZ (hf : Arc f) : Arc (fun t => (f t).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply Arc.detZ
  intro k l
  simp only [Matrix.updateRow_apply]
  split
  · exact .const _
  · exact hf k l

end

section
variable [Arcs X] [Arcs A] {U : Set X}

theorem Hol.entryZ {f : X → Matrix m n A} (hf : Hol f U) (i j) :
    Hol (fun t => f t i j) U :=
  fun _ hc hm => (hf.arc hc hm).entry i j

theorem hol_matrix_iffZ {f : X → Matrix m n A} :
    Hol f U ↔ ∀ i j, Hol (fun t => f t i j) U :=
  ⟨fun h => h.entryZ, fun h _ hc hm i j => (h i j).arc hc hm⟩

theorem Hol.transposeZ {f : X → Matrix m n A}
    (hf : Hol f U) : Hol (fun t => (f t)ᵀ) U :=
  fun _ hc hm => (hf.arc hc hm).transposeZ

variable [Prices A] [CommRing A] [Module K A] [Cart A]
  [SMulCommClass K A A] [IsScalarTower K A A] [Fintype n]

theorem Hol.dotZ {f : X → n → A} {g : X → n → A}
    (hf : Hol f U) (hg : Hol g U) : Hol (fun t => f t ⬝ᵥ g t) U :=
  fun _ hc hm => (hf.arc hc hm).dotZ (hg.arc hc hm)

theorem Hol.mulVecZ {f : X → Matrix m n A} {g : X → n → A}
    (hf : Hol f U) (hg : Hol g U) : Hol (fun t => f t *ᵥ g t) U :=
  fun _ hc hm => (hf.arc hc hm).mulVecZ (hg.arc hc hm)

theorem Hol.vecMulZ {f : X → n → A} {g : X → Matrix n m A}
    (hf : Hol f U) (hg : Hol g U) : Hol (fun t => f t ᵥ* g t) U :=
  fun _ hc hm => (hf.arc hc hm).vecMulZ (hg.arc hc hm)

theorem Hol.matMulZ {f : X → Matrix l n A} {g : X → Matrix n m A}
    (hf : Hol f U) (hg : Hol g U) : Hol (fun t => f t * g t) U :=
  fun _ hc hm => (hf.arc hc hm).matMulZ (hg.arc hc hm)

variable [DecidableEq n]

theorem Hol.detZ {f : X → Matrix n n A}
    (hf : Hol f U) : Hol (fun t => (f t).det) U :=
  fun _ hc hm => (hf.arc hc hm).detZ

theorem Hol.adjugateZ {f : X → Matrix n n A}
    (hf : Hol f U) : Hol (fun t => (f t).adjugate) U :=
  fun _ hc hm => (hf.arc hc hm).adjugateZ

end

section
variable [Fintype n] [DecidableEq n]
  [Prices A] [Arcs A] [Field A] [Module K A] [Cart A] [SMulCommClass K A A]
  [IsScalarTower K A A]

theorem Arc.matrix_inv_of_arcZ {f : K → Matrix n n A} (hf : Arc f)
    (h : Arc (fun t => (f t).det⁻¹)) : Arc (fun t => (f t)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact fun i j => h.mul (hf.adjugateZ.entry i j)

variable [Arcs X] {U : Set X}

theorem Hol.matrix_inv_of_holZ {f : X → Matrix n n A} (hf : Hol f U)
    (h : Hol (fun t => (f t).det⁻¹) U) : Hol (fun t => (f t)⁻¹) U :=
  fun _ hc hm => (hf.arc hc hm).matrix_inv_of_arcZ (h.arc hc hm)

variable [ArcTheory] [PriceMul A] [PriceOne A] [PriceInv A]

theorem Arc.matrix_invZ {f : K → Matrix n n A} (hf : Arc f)
    (hp : ∀ t ∈ delta, Price p (f t).det) (hl : Low p (f 0).det) :
    Arc (fun t => (f t)⁻¹) :=
  hf.matrix_inv_of_arcZ (hf.detZ.inv hp hl)

theorem Hol.matrix_invZ {f : X → Matrix n n A} (hf : Hol f U)
    (hp : ∀ t ∈ U, ExactPrice p (f t).det) :
    Hol (fun t => (f t)⁻¹) U :=
  hf.matrix_inv_of_holZ (hf.detZ.inv hp)

end

section
variable [Prices X] [Arcs X] [Sub X] [Prices A] [Arcs A] {x : X}

theorem FairZ.entry {f : X → Matrix m n A} (hf : FairZ p x f) (i j) :
    FairZ p x (fun t => f t i j) :=
  ⟨hf.nonneg, hf.hol.entryZ i j, fun _ hy => (hf.bound _ hy).entry i j⟩

theorem FairZ.matrix {f : X → Matrix m n A} (hp : 0 ≤ p)
    (hf : ∀ i j, FairZ p x (fun t => f t i j)) : FairZ p x f :=
  ⟨hp, hol_matrix_iffZ.mpr fun i j => (hf i j).hol,
    fun y hy i j => (hf i j).bound y hy⟩

theorem FairZ.transpose {f : X → Matrix m n A} (hf : FairZ p x f) :
    FairZ p x (fun t => (f t)ᵀ) :=
  .matrix hf.nonneg fun j i => hf.entry i j

variable [CommRing A] [Module K A] [Cart A] [SMulCommClass K A A]
  [IsScalarTower K A A] [PriceMul A] [Fintype n]

theorem FairZ.dot {f : X → n → A} {g : X → n → A}
    (hf : FairZ p x f) (hg : FairZ q x g) : FairZ (p+q) x (fun t => f t ⬝ᵥ g t) :=
  hf.binary hg (· ⬝ᵥ ·) Arc.dotZ Price.dotZ

theorem FairZ.mulVec {f : X → Matrix m n A} {g : X → n → A}
    (hf : FairZ p x f) (hg : FairZ q x g) : FairZ (p+q) x (fun t => f t *ᵥ g t) :=
  hf.binary hg (· *ᵥ ·) Arc.mulVecZ Price.mulVec

theorem FairZ.vecMul {f : X → n → A} {g : X → Matrix n m A}
    (hf : FairZ p x f) (hg : FairZ q x g) : FairZ (p+q) x (fun t => f t ᵥ* g t) :=
  hf.binary hg (· ᵥ* ·) Arc.vecMulZ Price.vecMulZ

theorem FairZ.matMul {f : X → Matrix l n A} {g : X → Matrix n m A}
    (hf : FairZ p x f) (hg : FairZ q x g) : FairZ (p+q) x (fun t => f t * g t) :=
  hf.binary hg (· * ·) Arc.matMulZ Price.matMul

variable [DecidableEq n] [PriceOne A] {f : X → Matrix n n A}

omit [Zoom] in
private theorem le_card_mulZ [Nonempty l] [Fintype l] (hp : 0 ≤ p) : p ≤ Fintype.card l * p :=
  le_mul_of_one_le_left hp (by exact_mod_cast Fintype.card_pos (α := l))

theorem FairZ.det (hf : FairZ p x f) : FairZ (Fintype.card n*p) x (fun t => (f t).det) := by
  cases isEmpty_or_nonempty n
  · simpa only [Matrix.det_isEmpty, Fintype.card_eq_zero, Nat.cast_zero, zero_mul] using
      (FairZ.one (x := x) (A := A))
  · have h : p ≤ Fintype.card n * p := le_card_mulZ hf.nonneg
    exact ⟨hf.nonneg.trans h, (hf.mono h).hol.detZ,
      fun _ hy => (hf.bound _ (disc_anti h hy)).detZ.mono (by rarith)⟩

theorem FairZ.adjugate (hf : FairZ p x f) :
    FairZ (Fintype.card n*p) x (fun t => (f t).adjugate) := by
  cases isEmpty_or_nonempty n
  · exact .matrix (mul_nonneg (Nat.cast_nonneg _) hf.nonneg) (fun i => isEmptyElim i)
  · have h : p ≤ Fintype.card n * p := le_card_mulZ hf.nonneg
    exact ⟨hf.nonneg.trans h, (hf.mono h).hol.adjugateZ,
      fun _ hy => (hf.bound _ (disc_anti h hy)).adjugateZ.mono (by rarith [hf.nonneg])⟩

end

theorem FairZ.matrix_inv [ArcTheory] [Prices X] [Arcs X] [AddCommGroup X] [Module K X] [Cart X]
    [Prices A] [Arcs A] [Field A] [Module K A] [Cart A] [PriceMul A] [PriceOne A] [PriceInv A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    [Fintype n] [DecidableEq n]
    {x : X} {f : X → Matrix n n A} (hf : FairZ p x f) (hl : Low q (f x).det) :
    FairZ (2*(Fintype.card n*p)+q) x (fun t => (f t)⁻¹) := by
  have hd := hf.det
  have hi := hd.inv hl
  cases isEmpty_or_nonempty n
  · exact .matrix hi.nonneg fun i => isEmptyElim i
  · have h0 : p ≤ Fintype.card n * p := le_card_mulZ hf.nonneg
    have h : p ≤ 2*(Fintype.card n*p)+q := by rarith [h0,hd.price.le hl]
    refine ⟨hi.nonneg, (hf.mono h).hol.matrix_inv_of_holZ hi.hol, fun y hy => ?_⟩
    exact ((hf.bound _ (disc_anti h hy)).matrix_invZ (hd.low hl hy)).mono
      (by rarith [h0,hf.nonneg])

/-! ## Second-order estimate -/

section
variable [ArcTheory] [Prices X] [Arcs X] [AddCommGroup X] [Module K X] [Cart X]
  [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
  {x d : X} {f : X → A}

theorem Hol.price_taylor₂Z (hf : Hol f (disc r x)) (hp : ∀ y ∈ disc r x, Price p (f y))
    (hd : High r d) (hq : Price q d) :
    Price (p + 2*(q-r)) (f (x+d) - f x - difZ f x d) := by
  obtain ⟨s,hrs,hqs,hs⟩ : ∃ s, r < s ∧ q ≤ s ∧ Price s d := by
    obtain ⟨s,hs,h⟩ := hd
    rcases le_total q s with a|a
    · exact ⟨s,hs,a,h⟩
    · exact ⟨q,hs.trans_le a,le_rfl,hq⟩
  let z := mon (s-r)
  have hz : ExactPrice (s-r) z := .mon _
  let v := z⁻¹ • d
  have hv : Price r v := (hz.inv.price.smul hs).mono (by rarith)
  have hd' : z • v = d := smul_inv_smul₀ hz.ne_zero _
  have ht := (hf.line hv).price_sub_sum_range
    (fun _ ht => hp _ (mapsTo_line_disc x hv ht)) (sub_pos.mpr hrs) hz.price 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, one_smul,
    coeffZ_zero, zero_smul, add_zero, zero_add, pow_one, coeffZ_one, difZ_line,
    ← (hf.at_disc mem_disc_self).difZ_dir_smul, hd', Nat.cast_ofNat] at ht
  rw [sub_sub]
  exact ht.mono (by rarith [hqs])

theorem FairZ.taylor (hf : FairZ p x f) (hd : High p d) (hq : Price q d) :
    Price (2*q - 3*p) (f (x+d) - f x - difZ f x d) :=
  (hf.hol.price_taylor₂Z hf.bound hd hq).mono (by rarith)

end

/-! ## Differentials of matrix fields -/

section
variable [Add X] [SMul K X] {x v : X}

section
variable [Prices A] [Sub A] [SMul K A] {f : X → Matrix m n A} {a : Matrix m n A}

theorem HasDifZ.entryZ (h : HasDifZ f x v a) (i j) :
    HasDifZ (fun t => f t i j) x v (a i j) :=
  (HasDifZ.apply (f := fun t i j => f t i j) (a := fun i j => a i j) h i).apply j

variable [Finite m] [Finite n]

theorem hasDifZ_matrix_iffZ :
    HasDifZ f x v a ↔ ∀ i j, HasDifZ (fun t => f t i j) x v (a i j) := by
  change HasDifZ (fun t i j => f t i j) x v (fun i j => a i j) ↔ _
  simp only [hasDifZ_pi_iff]

theorem HasDifZ.transposeZ (h : HasDifZ f x v a) :
    HasDifZ (fun t => (f t)ᵀ) x v aᵀ :=
  hasDifZ_matrix_iffZ.mpr fun j i => h.entryZ i j

end

variable [CommRing A] [Prices A] [Module K A] [PriceGroup A] [PriceFinite A] [PriceMul A]
  [PriceSMul K A] [SMulCommClass K A A] [IsScalarTower K A A]
  [Fintype n]

theorem HasDifZ.dotZ {f g : X → n → A} {a b}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun t => f t ⬝ᵥ g t) x v (a ⬝ᵥ g x + f x ⬝ᵥ b) := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  exact .sum fun i _ => (hf.apply i).mul (hg.apply i)

theorem HasDifZ.mulVecZ [Finite m] {f : X → Matrix m n A} {g : X → n → A} {a b}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun t => f t *ᵥ g t) x v (a *ᵥ g x + f x *ᵥ b) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  exact HasDifZ.dotZ (hasDifZ_pi_iff.mpr (hf.entryZ i)) hg

theorem HasDifZ.vecMulZ [Finite m] {f : X → n → A} {g : X → Matrix n m A} {a b}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun t => f t ᵥ* g t) x v (a ᵥ* g x + f x ᵥ* b) := by
  apply hasDifZ_pi_iff.mpr
  intro j
  exact hf.dotZ (hasDifZ_pi_iff.mpr fun i => hg.entryZ i j)

theorem HasDifZ.matMulZ [Finite l] [Finite m] {f : X → Matrix l n A} {g : X → Matrix n m A} {a b}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun t => f t * g t) x v (a * g x + f x * b) := by
  apply hasDifZ_matrix_iffZ.mpr
  intro i k
  exact HasDifZ.dotZ (hasDifZ_pi_iff.mpr (hf.entryZ i))
    (hasDifZ_pi_iff.mpr fun j => hg.entryZ j k)

theorem HasDifZ.prodZ {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : X → ι → A} {a : ι → A}
    (hf : ∀ i ∈ s, HasDifZ (fun t => f t i) x v (a i)) :
    HasDifZ (fun t => ∏ i ∈ s, f t i) x v
      (∑ j ∈ s, ∏ i ∈ s, if i = j then a i else f x i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    apply ((hf i (Finset.mem_insert_self ..)).mul
      (ih (fun _ hj => hf _ (Finset.mem_insert_of_mem hj)))).congr_value
    rw [Finset.sum_insert hi, ite_eq_left rfl, Finset.mul_sum]
    have h j (hj : j ∈ s) : j ≠ i := fun e => hi (e ▸ hj)
    congr 1
    · congr 1
      exact Finset.prod_congr rfl fun j hj => (ite_eq_right (h j hj)).symm
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (h j hj).symm]

variable [DecidableEq n] {f : X → Matrix n n A} {a : Matrix n n A}

theorem HasDifZ.detZ (hf : HasDifZ f x v a) :
    HasDifZ (fun t => (f t).det) x v (((f x).adjugate * a).trace) := by
  simp only [Matrix.det_apply']
  have he (j : n) :
      ((f x).adjugate * a) j j = ((f x).updateCol j (fun i => a i j)).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  simp only [Matrix.trace, Matrix.diag_apply, he, Matrix.det_apply']
  rw [Finset.sum_comm]
  apply HasDifZ.sum
  intro σ _
  have g := HasDifZ.prodZ (s := Finset.univ) (fun i _ => hf.entryZ (σ i) i)
  apply ((HasDifZ.const _).mul g).congr_value
  rw [zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.updateCol_apply]
  split
  · subst i
    rfl
  · rfl

private theorem HasDifZ.adj_existsZ (hf : HasDifZ f x v a) :
    ∃ b, HasDifZ (fun t => (f t).adjugate) x v b := by
  have h (i j) : ∃ c, HasDifZ (fun t => (f t).adjugate i j) x v c := by
    simp only [Matrix.adjugate_apply]
    have w : HasDifZ (fun t => (f t).updateRow j (Pi.single i 1)) x v (a.updateRow j 0) := by
      apply hasDifZ_matrix_iffZ.mpr
      intro k l
      simp only [Matrix.updateRow_apply]
      split
      · exact .const _
      · exact hf.entryZ k l
    exact ⟨_,w.detZ⟩
  choose b hb using h
  exact ⟨Matrix.of b, hasDifZ_matrix_iffZ.mpr hb⟩

end

theorem HasDifZ.matrix_invZ [Add X] [SMul K X] {x v : X}
    [Field A] [Prices A] [Module K A] [PriceGroup A] [PriceFinite A] [PriceMul A] [PriceInv A]
    [PriceSMul K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [Fintype n] [DecidableEq n] {f : X → Matrix n n A} {a}
    (hf : HasDifZ f x v a) (hx : (f x).det ≠ 0) :
    HasDifZ (fun t => (f t)⁻¹) x v (- ((f x)⁻¹ * a * (f x)⁻¹)) := by
  have hd := hf.detZ
  obtain ⟨b,hb⟩ : ∃ b, HasDifZ (fun t => (f t)⁻¹) x v b := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    obtain ⟨_,hj⟩ := hf.adj_existsZ
    exact ⟨_, (hd.inv hx).smul' hj⟩
  have : a * (f x)⁻¹ + f x * b = 0 := by
    refine (hf.matMulZ hb).uniq (hasDifZ_iff_limZ.mpr ((LimZ.const 0).congr ?_))
    obtain ⟨_,hp⟩ := exists_low hx
    filter_upwards [hd.limZ_value.eventually_low hp] with t ht
    rw [Matrix.mul_nonsing_inv _ ht.ne_zero.isUnit, Matrix.mul_nonsing_inv _ hx.isUnit,
      sub_self, smul_zero]
  have e := congrArg ((f x)⁻¹ * ·) this
  rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc _ _ b, Matrix.nonsing_inv_mul _ hx.isUnit,
    one_mul] at e
  exact hb.congr_value (eq_neg_of_add_eq_zero_right e)

/-! For formulas on `difZ`, e.g. use `((hf.hasDifZ v).matMulZ (hg.hasDifZ v)).difZ`
with `hf hg` proving `HolAt`. -/

section
variable [Arcs X] [Prices X] [Arcs A] {x : X}

section
variable [Sub X]

theorem HolAt.entryZ {f : X → Matrix m n A} (hf : HolAt f x) (i j) :
    HolAt (fun t => f t i j) x :=
  holAt_iff.mpr (hf.discs.mono fun _ h => h.entryZ i j)

theorem holAt_matrix_iffZ [Finite m] [Finite n] {f : X → Matrix m n A} :
    HolAt f x ↔ ∀ i j, HolAt (fun t => f t i j) x := by
  change HolAt (fun t i j => f t i j) x ↔ _
  simp only [holAt_pi_iff]

theorem HolAt.transposeZ {f : X → Matrix m n A}
    (hf : HolAt f x) : HolAt (fun t => (f t)ᵀ) x :=
  holAt_iff.mpr (hf.discs.mono fun _ h => h.transposeZ)

variable [Prices A] [CommRing A] [Module K A] [Cart A]
  [SMulCommClass K A A] [IsScalarTower K A A] [Fintype n]

theorem HolAt.dotZ {f : X → n → A} {g : X → n → A}
    (hf : HolAt f x) (hg : HolAt g x) : HolAt (fun t => f t ⬝ᵥ g t) x :=
  holAt_iff.mpr ((hf.discs.and hg.discs).mono fun _ h => h.1.dotZ h.2)

theorem HolAt.mulVecZ {f : X → Matrix m n A} {g : X → n → A}
    (hf : HolAt f x) (hg : HolAt g x) : HolAt (fun t => f t *ᵥ g t) x :=
  holAt_iff.mpr ((hf.discs.and hg.discs).mono fun _ h => h.1.mulVecZ h.2)

theorem HolAt.vecMulZ {f : X → n → A} {g : X → Matrix n m A}
    (hf : HolAt f x) (hg : HolAt g x) : HolAt (fun t => f t ᵥ* g t) x :=
  holAt_iff.mpr ((hf.discs.and hg.discs).mono fun _ h => h.1.vecMulZ h.2)

theorem HolAt.matMulZ {f : X → Matrix l n A} {g : X → Matrix n m A}
    (hf : HolAt f x) (hg : HolAt g x) : HolAt (fun t => f t * g t) x :=
  holAt_iff.mpr ((hf.discs.and hg.discs).mono fun _ h => h.1.matMulZ h.2)

variable [DecidableEq n]

theorem HolAt.detZ {f : X → Matrix n n A}
    (hf : HolAt f x) : HolAt (fun t => (f t).det) x :=
  holAt_iff.mpr (hf.discs.mono fun _ h => h.detZ)

theorem HolAt.adjugateZ {f : X → Matrix n n A}
    (hf : HolAt f x) : HolAt (fun t => (f t).adjugate) x :=
  holAt_iff.mpr (hf.discs.mono fun _ h => h.adjugateZ)

end

theorem HolAt.matrix_invZ [ArcTheory] [AddCommGroup X] [Module K X] [Cart X]
    [Field A] [Prices A] [Module K A] [Cart A] [PriceOne A] [PriceMul A] [PriceInv A]
    [SMulCommClass K A A] [IsScalarTower K A A] [Fintype n] [DecidableEq n]
    {f : X → Matrix n n A} (hf : HolAt f x) (hx : (f x).det ≠ 0) :
    HolAt (fun t => (f t)⁻¹) x :=
  holAt_iff.mpr ((hf.discs.and (hf.detZ.inv hx).discs).mono fun _ h =>
    h.1.matrix_inv_of_holZ h.2)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
