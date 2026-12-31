module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Calculus with UniformZ

Some tools for manipulating the uniform regularity of fields.
A map has to be liftable, and holomorphic on all discs of a given width.
This condition, for instance, costs nothing for differentiation of a
regular field, and automatically gives the full hierarchy of price
bounds on a disc as soon as a zeroth order price bound is known.

Values are **not** assumed price bounded globally. So we are careful
about composition (see `comp`).

A prime on some names distinguishes the pointwise rules in this file,
like `add'`, from the function-operation interface of `RawTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc
open Set

variable [Zoom] {w v p q : ℝ}
variable {X T A R B S : Type} [Arcs X] [Arcs A] [Arcs B]
         [Reps X T] [Reps A R] [Reps B S]
         {f g : X → A}

/-! ## Basic operations -/

section

variable [Sub X] [Prices X]

theorem mono' (hf : UniformZ w f) (h : w ≤ v) : UniformZ v f :=
  ⟨hf.lifts, fun _ => (hf.hol _).mono (disc_anti h)⟩

theorem holAt (hf : UniformZ w f) (x : X) : HolAt f x :=
  ⟨_, hf.hol x⟩

theorem id : UniformZ w (fun x : X => x) :=
  ⟨.id, fun _ => .id⟩

theorem const (a : A) : UniformZ w (fun _ : X => a) :=
  ⟨.const a, fun _ => .const a⟩

theorem comp [Sub A] [Prices A] {g : A → B}
    (hg : UniformZ v g) (hf : UniformZ w f)
    (h : ∀ x, MapsTo f (disc w x) (disc v (f x))) :
    UniformZ w (fun x => g (f x)) :=
  ⟨hf.lifts.post hg.lifts, fun x => (hg.hol (f x)).comp (hf.hol x) (h x)⟩

theorem post {g : A → B} (hf : UniformZ w f) (hl : Lifts g) (hg : Hol g univ) :
    UniformZ w (fun x => g (f x)) :=
  ⟨hf.lifts.post hl, fun x => hg.comp_univ (hf.hol x)⟩

theorem pair {g : X → B} (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => (f x, g x)) :=
  ⟨hf.lifts.pair hg.lifts, fun x => (hf.hol x).pair (hg.hol x)⟩

theorem fst {f : X → A × B} (hf : UniformZ w f) : UniformZ w (fun x => (f x).1) :=
  ⟨hf.lifts.fst, fun x => (hf.hol x).fst⟩

theorem snd {f : X → A × B} (hf : UniformZ w f) : UniformZ w (fun x => (f x).2) :=
  ⟨hf.lifts.snd, fun x => (hf.hol x).snd⟩

section
variable {ι : Type} {E D : ι → Type} [∀ i, Arcs (E i)] [∀ i, Reps (E i) (D i)]
         {h : X → ∀ i, E i}

theorem apply (hh : UniformZ w h) (i : ι) : UniformZ w (fun x => h x i) :=
  ⟨hh.lifts.apply i, fun x => (hh.hol x).apply i⟩

theorem pi (hh : ∀ i, UniformZ w (fun x => h x i)) : UniformZ w h :=
  ⟨.pi fun i => (hh i).lifts, fun x => hol_pi_iff.mpr fun i => (hh i).hol x⟩

theorem pi_iff : UniformZ w h ↔ ∀ i, UniformZ w (fun x => h x i) := ⟨apply, pi⟩

end

section
variable {m n : Type} {h : X → Matrix m n A}

theorem matrix_iff : UniformZ w h ↔ ∀ i j, UniformZ w (fun x => h x i j) :=
  (pi_iff (h := fun x i j => h x i j)).trans (forall_congr' fun _ => pi_iff)

theorem entry (hh : UniformZ w h) : ∀ i j, UniformZ w (fun x => h x i j) :=
  matrix_iff.mp hh

theorem matrix (hh : ∀ i j, UniformZ w (fun x => h x i j)) : UniformZ w h :=
  matrix_iff.mpr hh

end

/-! ## Cartesian targets -/

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem add' (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x + g x) :=
  ⟨hf.lifts.add hg.lifts, fun x => (hf.hol x).add (hg.hol x)⟩

theorem neg' (hf : UniformZ w f) : UniformZ w (fun x => -f x) :=
  ⟨hf.lifts.neg, fun x => (hf.hol x).neg⟩

theorem sub' (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x - g x) :=
  ⟨hf.lifts.sub hg.lifts, fun x => (hf.hol x).sub (hg.hol x)⟩

/-- Pointwise sum rule (index last). -/
theorem sum' {ι : Type*} {s : Finset ι} {f : X → ι → A}
    (hf : ∀ i ∈ s, UniformZ w (fun x => f x i)) :
    UniformZ w (fun x => ∑ i ∈ s, f x i) :=
  ⟨LiftsOn.sum (f := fun i x => f x i) (fun i hi => (hf i hi).lifts),
   fun x => Hol.sum (fun i hi => (hf i hi).hol x)⟩

theorem ksmul {f : X → K} (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x • g x) :=
  ⟨hf.lifts.smul hg.lifts, fun x => (hf.hol x).smul (hg.hol x)⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
         [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem linear' (hf : UniformZ w f) (L : A →ₗ[K] B) : UniformZ w (fun x => L (f x)) :=
  ⟨hf.lifts.linear L, fun x => (hf.hol x).linear L⟩

/-- Apply a linear map whose coefficients are also regular. -/
theorem linear_fam (hf : UniformZ w f) (L : X → A →ₗ[K] B)
    (hL : ∀ a, UniformZ w (fun x => L x a)) :
    UniformZ w (fun x => L x (f x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  have h : UniformZ w (fun x => ∑ i, Cart.coord (f x) i • L x (Cart.unit i)) :=
    sum' (fun i _ => ((hf.linear' Cart.coord.toLinearMap).apply i).ksmul (hL _))
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using h

theorem bilinear {C D : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C D] [AddCommGroup D] [Module ℝ D] [RepsCart C D]
    {g : X → B} (hf : UniformZ w f) (hg : UniformZ w g) (L : A →ₗ[K] B →ₗ[K] C) :
    UniformZ w (fun x => L (f x) (g x)) :=
  hg.linear_fam _ (fun b => hf.linear' (L.flip b))

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem smul [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]
    {g : X → B} (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x • g x) :=
  hf.bilinear hg (LinearMap.mk₂ K (fun a b => a • b)
    add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm))

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem mul' (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x * g x) :=
  hf.smul hg

theorem pow (hf : UniformZ w f) (n : ℕ) : UniformZ w (fun x => (f x)^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const _
  | succ n ih =>
    simpa only [pow_succ] using ih.mul' hf

theorem dotProduct {m : Type} [Fintype m] {f g : X → m → A}
    (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x ⬝ᵥ g x) :=
  sum' (fun i _ => (hf.apply i).mul' (hg.apply i))

theorem matMul {m n l : Type} [Fintype n]
    {f : X → Matrix m n A} {g : X → Matrix n l A}
    (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x * g x) :=
  matrix (fun i j => dotProduct (pi (hf.entry i)) (pi fun _ => hg.entry _ j))

theorem mulVec {m n : Type} [Fintype n]
    {f : X → Matrix m n A} {g : X → n → A}
    (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => (f x).mulVec (g x)) :=
  pi (fun i => dotProduct (pi (hf.entry i)) hg)

end

end

/-! ## Products and inverses -/

section
variable [Sub X] [Prices X]

section
variable [CommRing A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]
         [IsScalarTower K A A] [SMulCommClass K A A]

theorem prod' {ι : Type*} {s : Finset ι} {f : X → ι → A}
    (hf : ∀ i ∈ s, UniformZ w (fun x => f x i)) :
    UniformZ w (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).mul' (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type} [Fintype n] [DecidableEq n]
         {f : X → Matrix n n A}

theorem det (hf : UniformZ w f) : UniformZ w (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  exact sum' (fun _ _ => mul' (.const _) (prod' (fun _ _ => hf.entry _ _)))

theorem adjugate (hf : UniformZ w f) : UniformZ w (fun x => (f x).adjugate) := by
  refine matrix (fun i j => ?_)
  simp only [Matrix.adjugate_apply]
  refine det (matrix (fun a b => ?_))
  by_cases h : a = j
  · simp only [h, Matrix.updateRow_self]
    exact .const _
  simp only [Matrix.updateRow_ne h]
  exact hf.entry _ _

end

section
variable [ArcTheory]
         [Field A] [Module K A] [Prices A] [Cart A]
         [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]
         [Inv R] [RepsInv A R]

theorem inv (hf : UniformZ w f) (hp : ∀ x, ExactPrice p (f x)) :
    UniformZ w (fun x => (f x)⁻¹) :=
  ⟨hf.lifts.inv (fun x _ => (hp x).low.ne_zero),
    fun x => (hf.hol x).inv fun y _ => hp y⟩

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem div (hf : UniformZ w f) (hg : UniformZ w g) (hp : ∀ x, ExactPrice p (g x)) :
    UniformZ w (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul' (hg.inv hp)

theorem inv_matrix {n : Type} [Fintype n] [DecidableEq n]
    {f : X → Matrix n n A} (hf : UniformZ w f) (hp : ∀ x, ExactPrice p (f x).det) :
    UniformZ w (fun x => (f x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hf.det.inv hp).smul hf.adjugate

end

/-! ## Scalars -/

open scoped ComplexConjugate

theorem ofK {f : X → K} (hf : UniformZ w f) :
    UniformZ w (fun x => (f x : KC)) :=
  hf.linear' (Algebra.linearMap K KC)

theorem mkKC {f g : X → K} (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => KC.mk (f x) (g x)) :=
  ⟨hf.lifts.mk hg.lifts, fun _ _ a b => (hf.hol _ a b).mk (hg.hol _ a b)⟩

theorem re {f : X → KC} (hf : UniformZ w f) : UniformZ w (fun x => (f x).re) :=
  ⟨hf.lifts.re, fun _ _ a b => (hf.hol _ a b).re⟩

theorem im {f : X → KC} (hf : UniformZ w f) : UniformZ w (fun x => (f x).im) :=
  ⟨hf.lifts.im, fun _ _ a b => (hf.hol _ a b).im⟩

theorem conjKC {f : X → KC} (hf : UniformZ w f) :
    UniformZ w (fun x => conj (f x)) :=
  hf.linear' (starLinearEquiv K (A := KC)).toLinearMap

section
variable [ElemTheory]

theorem phase : UniformZ 0 KC.phase :=
  ⟨LiftsOn.id.phase, hol_phase⟩

theorem wave : UniformZ 0 KC.wave :=
  ⟨LiftsOn.id.wave, hol_wave⟩

theorem smoothTransition : UniformZ 0 K.smoothTransition :=
  ⟨LiftsOn.id.smoothTransition, hol_smoothTransition⟩

end

/-! ## Limits -/

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem of_approx (h : ∀ p : ℝ, ∃ g, UniformZ w g ∧ Price p (g - f)) :
    UniformZ w f := by
  constructor
  · refine LiftsOn.limit (fun p => ?_)
    obtain ⟨g, hg, hp⟩ := h p
    exact ⟨g, hg.lifts, fun x _ => hp.apply x⟩
  · intro x a ha hx
    refine arc_of_approx (fun r hr p => ?_)
    obtain ⟨g, hg, hp⟩ := h p
    exact ⟨_, hg.hol x ha hx, fun t _ => hp.sub_symm.apply (a t)⟩

theorem of_convs {f : ℕ → X → A} (hf : ∀ n, UniformZ w (f n)) {g : X → A}
    (hg : Convs f g) :
    UniformZ w g :=
  of_approx fun p =>
    let ⟨n, h⟩ := (hg p).exists
    ⟨_, hf n, h⟩

end

/-! ## Width -/

section
variable [ArcTheory]
         [AddCommGroup X] [Module K X] [Prices X] [Cart X]
         [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem price_difZ (hf : UniformZ w f) (hp : Price p f) {v : X} (hv : Price q v) :
    Price (p+q-w) (fun x => difZ f x v) :=
  fun x => (hf.hol x).price_difZ_disc (fun y _ => hp y) mem_disc_self hv

/-- Global Lipschitz-type estimate for bounded maps. -/
theorem price_sub (hf : UniformZ w f) (hp : Price p f) {x y : X}
    (h : Price q (x - y)) :
    Price (p+q-w) (f x - f y) := by
  rcases le_or_gt q w with hq | hq
  · exact ((hp.apply x).sub (hp.apply y)).mono (sub_le_iff_le_add.mpr (by gcongr))
  exact (hf.hol y).price_sub_disc (fun z _ => hp z) (h.high hq) mem_disc_self h

theorem high_sub (hf : UniformZ w f) (hp : Price p f) {x y : X}
    (h : High q (x - y)) :
    High (p+q-w) (f x - f y) :=
  let ⟨_, _, h⟩ := h
  (hf.price_sub hp h).high (by gcongr)

theorem mapsTo_disc (hf : UniformZ w f) (hp : Price p f) (x : X) :
    MapsTo f (disc w x) (disc p (f x)) :=
  (hf.hol x).mapsTo_disc (fun y _ => hp y)

theorem comp_price {g : A → B} (hg : UniformZ v g) (hf : UniformZ w f) (hp : Price v f) :
    UniformZ w (fun x => g (f x)) :=
  hg.comp hf (hf.mapsTo_disc hp)

theorem sqrt [ElemTheory] {f : X → K} (hf : UniformZ w f) (hp : ∀ x, ExactPrice p (f x)) :
    UniformZ w (fun x => (f x).sqrt) :=
  ⟨hf.lifts.sqrt, fun x => (hol_sqrt (hp x).low).comp (hf.hol x)
    (hf.mapsTo_disc (fun y => (hp y).price) x)⟩

end

/-! ## Precompositions -/

section

variable [Sub X] [Prices X] [Sub A] [Prices A]

theorem pre_fst {f : X → B} (hf : UniformZ w f) :
    UniformZ w (fun p : X × A => f p.1) :=
  hf.comp (.fst .id) (fun _ _ hz => (mem_disc.mp hz).fst)

theorem pre_snd {f : A → B} (hf : UniformZ w f) :
    UniformZ w (fun p : X × A => f p.2) :=
  hf.comp (.snd .id) (fun _ _ hz => (mem_disc.mp hz).snd)

end

section

variable [AddCommGroup X] [Prices X] [PriceGroup X] {f : X × A → B} [Sub A] [Prices A]

theorem fix_fst (hf : UniformZ w f) (x : X) :
    UniformZ w (fun a => f (x, a)) :=
  hf.comp (.pair (.const _) .id)
    (fun a => by rw [disc_prod]; exact fun b hb => ⟨mem_disc_self, hb⟩)

theorem fix_snd {f : A × X → B} (hf : UniformZ w f) (x : X) :
    UniformZ w (fun a => f (a, x)) :=
  hf.comp (.pair .id (.const _))
    (fun a => by rw [disc_prod]; exact fun b hb => ⟨hb, mem_disc_self⟩)

end

section

variable [AddCommGroup X] [Module K X] [Prices X] [Cart X]
         [AddCommGroup T] [Module ℝ T] [RepsCart X T]

theorem translate (hf : UniformZ w f) (c : X) :
    UniformZ w (fun x => f (x + c)) :=
  hf.comp (.add' .id (.const _)) (fun x y hy => by
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact hy)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem pre_linear {f : A → B} (hf : UniformZ v f)
    (L : X →ₗ[K] A) (h : ∀ x, High w x → High v (L x)) :
    UniformZ w (fun x => f (L x)) :=
  hf.comp (.linear' .id L) (fun x y hy => by
    rw [mem_disc, ← map_sub]
    exact h _ hy)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ
