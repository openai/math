module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Slice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Profile calculus: provider

Two parts: algebra, then physical resolution and widening.

## Sparseness, algebra, and projection

A real contour field has sparse spectrum if for any K-linear
readout its Fourier coefficients at nonstandard frequencies
vanish. No finite standard truncation is required!

This gives an algebra class: convolution and the fact that two
standard integers cannot sum to a nonstandard one. Uniform limits
and integration preserve the class. We use it on the probe lines,
for the Thin test in Stitch.

Then we prove much of `Theory` (namespace Calc). Path estimates
related to phases and physical resolution are in the second part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc
open scoped FastAdd

variable [Zoom]

-- Internal calculus uniformly in Cartesian regime.

set_option linter.unusedSectionVars false

/-! ## Sparse contours -/

/-- Spectrum (on the contour) concentrated at standard integers. -/
structure Sparse {B B₀ : Type} [AddCommGroup B] [Module K B] [Reps B B₀]
    (f : K → B) : Prop where
  lift : Lifts f
  periodic : PeriodicZ f
  vanish (L : B →ₗ[K] KC) (n) : CartInt n → ¬ StdZ n →
    fourierCoeffZ (fun t => L (f t)) n = 0

variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {C C₀ : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C C₀] [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]
  {D D₀ : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D D₀] [AddCommGroup D₀] [Module ℝ D₀] [RepsCart D D₀]
  {f : K → B}

namespace Sparse

theorem congr (h : Sparse f) {g} (e : ∀ t, f t = g t) : Sparse g :=
  (funext e : f = g) ▸ h

theorem linear (h : Sparse f) (L : B →ₗ[K] C) :
    Sparse (fun t => L (f t)) where
  lift := h.lift.linear L
  periodic t z hz := congrArg L (h.periodic t z hz)
  vanish M := h.vanish (M.comp L)

theorem coord (h : Sparse f) (i) : Sparse (fun t => Cart.coord (f t) i) :=
  h.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)

theorem add (h : Sparse f) {g} (i : Sparse g) :
    Sparse (fun t => f t + g t) where
  lift := h.lift.add i.lift
  periodic t z hz := by dsimp only; rw [h.periodic t z hz, i.periodic t z hz]
  vanish L n hn ns := by
    simp_rw [map_add, fourierCoeffZ_add, h.vanish L n hn ns, i.vanish L n hn ns, add_zero]

variable [FourierTheory]

theorem const (b : B) : Sparse (fun _ => b) where
  lift := .const b
  periodic _ _ _ := rfl
  vanish L n hn ns := by
    rw [fourierCoeffZ_const _ hn, ite_eq_right (show n ≠ 0 from fun e => ns (e.symm ▸ StdZ.zero))]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K → B}
    (h : ∀ i ∈ s, Sparse (f i)) : Sparse (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact .const _
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem smul {c : K → K} (hc : Sparse c) (h : Sparse f) :
    Sparse (fun t => c t • f t) where
  lift := hc.lift.smul h.lift
  periodic t z hz := by dsimp only; rw [hc.periodic t z hz, h.periodic t z hz]
  vanish L n hn ns := by
    let A := Algebra.linearMap K KC
    simp_rw [map_smul, Algebra.smul_def]
    by_contra he
    have h₁ := hc.linear A
    have h₂ := h.linear L
    obtain ⟨m, hm, prod⟩ := exists_of_fourierCoeffZ_bilin_ne (LinearMap.mul KC KC)
      h₁.lift h₁.periodic h₂.lift h₂.periodic hn he
    have h₃ : StdZ m := by
      by_contra hm'
      exact prod (by rw [hc.vanish A m hm hm']; simp)
    apply prod
    have s : ¬ StdZ (n - m) := fun s => ns (by simpa using s.add h₃)
    rw [h.vanish L _ (hn.sub hm) s, map_zero]

theorem bilin (h : Sparse f) {g : K → C} (q : Sparse g)
    (L : B →ₗ[K] C →ₗ[K] D) :
    Sparse (fun t => L (f t) (g t)) := by
  let := Fintype.ofFinite (Cart.Index B)
  refine (sum (s := Finset.univ) (fun i _ =>
    (h.coord i).smul (q.linear (L (Cart.unit i))))).congr fun t => ?_
  conv => rhs; rw [← Cart.sum_coord (f t), map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem prod {ι : Type*} {s : Finset ι} {f : ι → K → K}
    (h : ∀ i ∈ s, Sparse (f i)) : Sparse (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.prod_empty]; exact .const _
  | insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    rw [Finset.forall_mem_insert] at h
    exact h.1.smul (ih h.2)

private theorem linear_cost (L : B →ₗ[K] C) :
    ∃ q, ∀ ⦃p x⦄, Price p x → Price (p+q) (L x) := by
  let := Fintype.ofFinite (Cart.Index B)
  obtain ⟨q, h⟩ := exists_price (fun i => L (Cart.unit i))
  refine ⟨q, fun p x hx => ?_⟩
  rw [← Cart.sum_coord x, map_sum]
  refine .sum fun i _ => ?_
  rw [map_smul]
  exact (Cart.price_iff.mp hx i).smul (h i)

theorem limit (h : ∀ q, ∃ g, Sparse g ∧ ∀ t, Price q (g t - f t)) : Sparse f := by
  have a : Lifts f := .limit fun q =>
    let ⟨g,hg,e⟩ := h q
    ⟨g,hg.lift,fun t _ => e t⟩
  refine ⟨a, ?_, ?_⟩
  · intro t z hz
    refine eq_of_price fun p => ?_
    obtain ⟨g,hg,e⟩ := h p
    simpa only [hg.periodic t z hz, sub_sub_sub_cancel_left] using
      (e t).sub (e (t+z))
  intro L n hn ns
  obtain ⟨q, hq⟩ := linear_cost L
  refine zero_of_price fun p => ?_
  obtain ⟨g,hg,e⟩ := h (p-q)
  have price : Price p (fourierCoeffZ (fun t => L (f t) - L (g t)) n) :=
    price_fourierCoeffZ (((a.linear L).sub (hg.lift.linear L)).mono (Set.subset_univ _))
      (fun t _ => by
        simpa only [sub_add_cancel, map_sub, neg_sub] using (hq (e t)).neg)
      n
  rwa [fourierCoeffZ_sub, hg.vanish _ _ hn ns, sub_zero] at price

theorem nonlinear [ArcTheory] {p q r : ℝ} (hr : r < p)
    (h : Sparse f) (hp : ∀ t, Price p (f t)) {g : B → C}
    (hg : Hol g (disc r 0)) (hq : ∀ y ∈ disc r 0, Price q (g y)) :
    Sparse (fun t => g (f t)) := by
  classical
  let := Fintype.ofFinite (Cart.Index B)
  refine limit fun w => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ((w-q)/(p-r))
  have en := (div_lt_iff₀ (sub_pos.mpr hr)).mp hn
  refine ⟨fun t => ∑ i ∈ Finset.range n, (i.factorial : K)⁻¹ •
    iterZ i g 0 (fun _ => f t), .sum (fun i _ => .smul (.const _) ?_), ?_⟩
  · conv => arg 1; ext t; rw [(show HolAt g 0 from ⟨_, hg⟩).iterZ_coord]
    exact .sum fun _ _ => .smul (.prod fun _ _ => h.coord _) (.const _)
  · intro t
    have d : Price p (f t - 0) := by rw [sub_zero]; exact hp t
    simpa only [neg_sub, sub_zero] using
      ((hg.price_taylor_disc hq (mem_disc.mpr ⟨_, hr, d⟩) d n).neg.mono
        (show w ≤ q + (n:ℝ) * (p-r) by rarith [en]))

end Sparse

variable {J J₀ : Type} [Reps J J₀]

section
variable [GenericTheory] [IntegrationTheory]
    {μ : MeasureZ J} [μ.Finite]

/-- FFT of an integral. -/
theorem coeff_integral [Module KC B] [IsScalarTower K KC B] {f : C → J → B}
    (h : LiftsOn (Function.uncurry f) (unitZ.set ×ˢ μ.set)) (k : C) :
    fourierCoeffZ (fun x => integralZ μ (f x)) k =
      ∫ᶻ j, fourierCoeffZ (fun x => f x j) k ∂μ := by
  simp only [fourierCoeffZ_apply, ← integralZ_csmul]
  exact integralZ_swap_finite
    (((LiftsOn.const (-k)).pairZ (.fst .id)).wave.csmul h)

theorem Sparse.integral {f : K → J → B}
    (h : LiftsOn (Function.uncurry f) (Set.univ ×ˢ μ.set))
    (hf : ∀ j ∈ μ.set, Sparse (fun t => f t j)) :
    Sparse (fun t => integralZ μ (f t)) where
  lift := .integralZ_finite h
  periodic t z hz := integralZ_congr' (fun j hj => (hf j hj).periodic t z hz)
  vanish L n hn ns := by
    simp_rw [map_integralZ]
    rw [coeff_integral ((h.linear L).mono fun _ hx => ⟨trivial, hx.2⟩)]
    exact (integralZ_congr' fun j hj => (hf j hj).vanish L n hn ns).trans (integralZ_zero _)

end

/-! ### Complex sparse criterion -/

section
variable [Module KC B] [IsScalarTower K KC B]
open scoped ComplexConjugate

private theorem split_phase (L : B →ₗ[K] KC) :
    ∃ U V : B →ₗ[K] KC, ∀ (z : KC) (v : B),
      z • L v = U (z • v) + V (conj z • v) := by
  let L' := L.comp ((LinearMap.lsmul KC B KC.I).restrictScalars K)
  let D := ((LinearMap.lsmul KC KC KC.I).restrictScalars K).comp L'
  refine ⟨(2:K)⁻¹ • (L - D), (2:K)⁻¹ • (L + D), fun z v => ?_⟩
  have a (r : K) (w : B) : (KC.ofK r) • w = r • w :=
    IsScalarTower.algebraMap_smul KC _ _
  change _ = (2:K)⁻¹ • (L (z • v) - D (z • v)) +
    (2:K)⁻¹ • (L (conj z • v) + D (conj z • v))
  have d : D (KC.I • v) = -(KC.I * L v) := by
    change KC.I * L (KC.I • KC.I • v) = _
    rw [← mul_smul, KC.I_mul_I, neg_one_smul, map_neg, mul_neg]
  rw [← KC.re_add_im z]
  simp only [smul_eq_mul, add_smul, mul_smul, a, map_add, map_smul, d, map_mul,
    KC.conj_ofK, KC.conj_I, neg_smul, map_neg]
  simp only [KC.smul_def, KC.ofK_inv, KC.ofK_ofNat]
  ring

/-- Testing with all real-linear readouts is equivalent to
vector Fourier testing at the symmetric set of frequencies. -/
theorem sparse_vanish_iff (f : K → B) :
    (∀ (L : B →ₗ[K] KC) n, IntK n → ¬ StdZ n →
      fourierCoeffZ (fun t => L (f t)) n = 0) ↔
      ∀ n, CartInt n → ¬ StdZ n → fourierCoeffZ f n = 0 := by
  constructor
  · intro h n hn ns
    let b := Module.Free.chooseBasis KC B
    apply b.repr.injective
    rw [map_zero]
    refine Finsupp.ext fun i => ?_
    change b.coord i _ = 0
    rw [map_fourierCoeffZ]
    exact h ((b.coord i).restrictScalars K) n (cartInt_k.mp hn) ns
  · intro h L n hn ns
    obtain ⟨U,V,e⟩ := split_phase L
    have h₁ := h n (cartInt_k.mpr hn) ns
    have h₂ := h (-n) (cartInt_k.mpr hn).neg
      (fun he => ns (by simpa only [neg_neg] using he.neg))
    simp only [fourierCoeffZ_apply, neg_neg] at h₁ h₂
    simp_rw [fourierCoeffZ_apply, e, conj_waveZ, neg_neg]
    rw [integralZ_add, ← map_integralZ, ← map_integralZ, h₁, h₂, map_zero, map_zero, add_zero]

theorem thin_complex (f : Ang → B) : Thin f ↔
    ∀ θ v, Probe v → ∀ n, CartInt n → ¬ StdZ n →
      fourierCoeffZ (fun t => f (θ + t • v)) n = 0 := by
  refine forall_congr' fun θ => forall_congr' fun v => forall_congr' fun _ => ?_
  exact sparse_vanish_iff _

theorem eigen_sparse [FourierTheory] {f : Ang → B}
    (h : ∀ θ v, Probe v →
      ∃ n, StdZ n ∧ ∀ t, f (θ + t • v) = KC.wave (n*t) • f θ) :
    Thin f := by
  refine (thin_complex f).mpr fun θ v hv n hn ns => ?_
  obtain ⟨m, sm, e⟩ := h θ v hv
  simp_rw [e, ← pairZ_k]
  change fourierCoeffZ (fun t => waveZ m t • f θ) n = _
  rw [fourierCoeffZ_waveZ_smul _ (cartInt_k.mpr sm.int) hn,
      ite_eq_right (show n ≠ m from fun h => ns (h.symm ▸ sm))]

end

/-! ## Sparse lines -/

theorem Probe.cycle {v} (h : Probe v) {t : K} (ht : CartInt t) : CartInt (t • v) :=
  cartInt_pi.mpr fun i => cartInt_k.mpr ((cartInt_k.mp ht).mul (h.std i).int)

theorem thin_of_sparse {f : Ang → B}
    (h : ∀ θ v, Probe v → Sparse (fun t => f (θ + t • v))) :
    Thin f :=
  fun θ _ hv L _ hn => (h θ _ hv).vanish L _ (cartInt_k.mpr hn)

variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {I I₀ : Type} [Reps I I₀]
  {P : Pad I} {M : Mesh X} {a : I → Prism X}
  {p q r : ℝ} {F : I → Ang → X → B}

theorem Probe.off {v} (h : Probe v) (a : Prism X) (x θ) (t : K) :
    a.off x (a.attach x θ + t • v) = θ + t • v := by
  rw [a.off_add, a.off_attach]
  intro p
  rw [map_smul, h.clk, smul_zero]

theorem Stitch.sparse (h : Stitch P M a p F) {i} (hi : i ∈ P.s) {x} (hx : x ∈ M.s)
    (θ) {v} (hv : Probe v) :
    Sparse (fun t => F i (θ + t • v) x) where
  lift := by
    refine (h.strip.lift.comp
      (.pair (.const i) (.pair ((LiftsOn.const ((a i).attach x θ)).add
        (.smul .id (.const v))) (.const x)))
      (fun _ _ => ⟨hi,trivial,hx⟩)).congr fun t _ => ?_
    simp only [Prism.strip, hv.off]
  periodic t z hz := by
    simp only [add_smul, ← add_assoc]
    exact h.periodic i hi x hx _ _ (hv.cycle hz)
  vanish L _ hn := h.thin i hi x hx θ hv L (cartInt_k.mp hn)

/-! ## Implementing the calculus: algebra -/

namespace Calc

variable [FourierTheory]

theorem soft {f : I → X → B}
    (h : Fringe (P.prod M.pad) p (Function.uncurry f)) :
    Stitch P M a p (fun i _ => f i) where
  strip := h.comp (.pair .left (.snd .right))
  periodic _ _ _ _ _ _ _ := rfl
  permission _ _ _ _ _ _ _ := rfl
  thin _ _ _ _ := thin_of_sparse fun _ _ _ => .const _

theorem bilinearMap {g : I → Ang → X → C}
    (h : Stitch P M a p F) (k : Stitch P M a q g) (L : B →ₗ[K] C →ₗ[K] D)
    (e : ∀ ⦃v w⦄, Price p v → Price q w → Price r (L v w)) :
    Stitch P M a r (fun i θ x => L (F i θ x) (g i θ x)) where
  strip := h.strip.bilinearMap k.strip L e
  periodic i hi x hx θ z hz := congrArg₂ (fun v w => L v w)
    (h.periodic i hi x hx θ z hz) (k.periodic i hi x hx θ z hz)
  permission i hi x hx _ _ hm := congrArg₂ (fun v w => L v w)
    (h.permission i hi x hx _ _ hm) (k.permission i hi x hx _ _ hm)
  thin _ hi _ hx := thin_of_sparse fun θ _ hv =>
    (h.sparse hi hx θ hv).bilin (k.sparse hi hx θ hv) L

variable [ArcTheory]

theorem nonlinear (h : Stitch P M a p F) (hr : r < p)
    (g : I → X → B → C)
    (k : Fringe ((P.prod M.pad).prod (Pad.whole (disc r 0))) q
      (fun t => g t.1.1 t.1.2 t.2)) :
    Stitch P M a q (fun i θ x => g i x (F i θ x)) where
  strip := k.comp (.pair (.pair .left (.snd .right))
    (h.strip.map fun _ hy => mem_disc.mpr ⟨_,hr,by rw [sub_zero]; exact h.strip.price hy⟩))

  periodic i hi x hx θ z hz := congrArg (g i x) (h.periodic i hi x hx θ z hz)
  permission i hi x hx _ _ hm := congrArg (g i x) (h.permission i hi x hx _ _ hm)
  thin i hi x hx :=
    let t := k.fixLeft (x := (i,x)) ⟨hi,hx⟩
    thin_of_sparse fun θ _ hv =>
      (h.sparse hi hx θ hv).nonlinear hr (fun _ => h.price i hi _ x hx)
        (fun _ hu e => t.arc ⟨hu,e⟩) (fun _ => t.price)

theorem limit (h : ∀ q, ∃ g, Stitch P M a p g ∧
      ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, Price q (g i θ x - F i θ x)) :
    Stitch P M a p F where
  strip := .limit fun q =>
    let ⟨_,k,e⟩ := h q
    ⟨_, k.strip, fun _ ht => e _ ht.1 _ _ ht.2.2⟩
  periodic i hi x hx θ z hz := eq_of_price fun q => by
    obtain ⟨g,k,e⟩ := h q
    have d := (e i hi θ x hx).sub (e i hi (θ+z) x hx)
    have m : g i (θ+z) x = _ := k.periodic i hi x hx θ z hz
    rwa [m, sub_sub_sub_cancel_left] at d
  permission i hi x hx θ ρ hm := eq_of_price fun q => by
    obtain ⟨_,k,e⟩ := h q
    have d := (e i hi ρ x hx).sub (e i hi θ x hx)
    rwa [k.permission i hi x hx θ ρ hm, sub_sub_sub_cancel_left] at d
  thin i hi x hx := thin_of_sparse fun θ _ hv => .limit fun q =>
    let ⟨_,k,e⟩ := h q
    ⟨_, k.sparse hi hx θ hv, fun _ => e i hi _ x hx⟩

theorem integrate [GenericTheory] [IntegrationTheory]
    {μ : MeasureZ J} [μ.Finite] {f : I × J → Ang → X → B}
    (h : Stitch (P.prod (Pad.loose μ.set)) M (fun ij => a ij.1) p f)
    (m : Price q μ.mass) :
    Stitch P M a (p + q) (fun i θ x => ∫ᶻ j, f (i,j) θ x ∂μ) where
  strip := by
    rw [add_comm]
    exact (h.strip.comp (.pair (.pair (.fst .left) .right) (.snd .left))).integral m
  periodic i hi x hx θ z hz := integralZ_congr' fun j hj =>
    h.periodic (i,j) ⟨hi,hj⟩ x hx θ z hz
  permission i hi x hx _ _ hm := integralZ_congr' fun j hj =>
    h.permission (i,j) ⟨hi,hj⟩ x hx _ _ hm
  thin i hi x hx := by
    refine thin_of_sparse fun θ v hv => .integral ?_
      (fun j hj => h.sparse (i := (i,j)) ⟨hi,hj⟩ hx θ hv)
    refine (h.strip.lift.comp
      (.pair (.pair (.const i) (.snd .id))
        (.pair ((LiftsOn.const ((a i).attach x θ)).add
          (.smul (.fst .id) (.const v))) (.const x)))
      (fun _ ht => ⟨⟨hi,ht.2⟩,trivial,hx⟩)).congr fun t _ => ?_
    simp only [Prism.strip, hv.off, Function.uncurry]

end Calc

/-! ## Lifts for the changes of angle variables -/

namespace Sound

variable (u : Sound P M a) {s : Set J} {z : J → I × X}
  (hz : LiftsOn z s) (m : Set.MapsTo z s (P.s ×ˢ M.s)) {θ : J → Ang}
include u hz m

theorem lift_C (d) :
    LiftsOn (fun j => (a (z j).1).C d (z j).2) s :=
  (u.C d).lift.comp hz m

theorem lift_psi (l) :
    LiftsOn (fun j => (a (z j).1).Ψ l (z j).2) s :=
  (u.psi l).lift.comp hz m

theorem lift_paint (d) {t} (ht : LiftsOn t s) :
    LiftsOn (fun j => (a (z j).1).paint d (t j) (z j).2) s :=
  (u.paint d).lift.comp (.pair hz.fst (.pair ht hz.snd))
    (fun _ hj => ⟨(m hj).1,trivial,(m hj).2⟩)

theorem lift_off (h : LiftsOn θ s) :
    LiftsOn (fun j => (a (z j).1).off (z j).2 (θ j)) s :=
  .pi fun
    | .clk d => (h.linear (clk d)).sub (u.lift_C hz m d)
    | .key d i => ((h.linear (key d)).sub
        (u.lift_paint hz m d (h.linear (clk d)))).apply i
    | .tag d i => h.apply (.tag d i)
    | .visitor l => (h.linear (visitor l)).sub (u.lift_psi hz m l)

theorem lift_attach (h : LiftsOn θ s) :
    LiftsOn (fun j => (a (z j).1).attach (z j).2 (θ j)) s :=
  let ck d := (h.linear (clk d)).add (u.lift_C hz m d)
  .pi fun
    | .clk d => ck d
    | .key d i => ((h.linear (key d)).add (u.lift_paint hz m d (ck d))).apply i
    | .tag d i => h.apply (.tag d i)
    | .visitor l => (h.linear (visitor l)).add (u.lift_psi hz m l)

end Sound

theorem Stitch.lift_phys (h : Stitch P M a p F) (u : Sound P M a)
    {s : Set J} {z : J → I × X}
    (hz : LiftsOn z s) (m : Set.MapsTo z s (P.s ×ˢ M.s))
    {θ : J → Ang} (ht : LiftsOn θ s) :
    LiftsOn (fun j => F (z j).1 (θ j) (z j).2) s :=
  (h.strip.lift.comp (.pair hz.fst (.pair (u.lift_attach hz m ht) hz.snd))
    (fun _ hj => ⟨(m hj).1,trivial,(m hj).2⟩)).congr
    (fun _ _ => by simp only [Prism.strip, Prism.off_attach])

theorem Stitch.torus_phys (h : Stitch P M a p F) (u : Sound P M a)
    {i} (hi : i ∈ P.s) {x} (hx : x ∈ M.s) :
    Torus (fun θ => F i θ x) :=
  ⟨h.lift_phys u (.const (i,x)) (fun _ _ => ⟨hi,hx⟩) .id, h.periodic i hi x hx⟩

/-! ## Translations

We will prove projection stability in two stages. We project
away hands before projecting away clocks; so, when doing the
latter, the hands in those planes are irrelevant.
-/

namespace Calc

private def hands (D : Set Plane) : Set Pin :=
  {i | match i with
    | .key d _ | .tag d _ => d ∈ D
    | _ => False}

section
variable {D : Set Plane}

/-- Relax permission test in ignored hands. -/
private theorem relaxed (h : Stitch P M a p F) {i} (hi : i ∈ P.s) {x} (hx : x ∈ M.s)
    (g : Ignores (hands D) (fun θ => F i θ x)) {θ ρ}
    (ec : ∀ d, x ∈ (a i).lit d → clk d θ = clk d ρ)
    (ev : ∀ l, x ∈ (a i).hosting l → visitor l θ = visitor l ρ)
    (lock : ∀ d, d ∉ D → x ∈ (a i).lit d → ∀ m,
      clk d θ + (a i).C d x ∈ (a i).mask d m →
      (a i).Shut d m (key d (θ - ρ) + m • tagAng d (θ - ρ))) :
    F i θ x = F i ρ x := by
  classical
  let w := build (fun d => clk d ρ)
    (fun d => if d ∈ D then key d θ else key d ρ)
    (fun d => if d ∈ D then tagAng d θ else tagAng d ρ)
    (fun l => visitor l ρ)
  have m : (a i).MatchHere x θ w := by
    refine ⟨ec, ev, fun d hd m hm => ?_⟩
    by_cases e : d ∈ D
    · exact Or.inl (by simp [w,e])
    simpa [w,e] using lock d e hd m hm
  refine (h.permission i hi x hx _ _ m).trans (g.eq ?_)
  intro i e
  cases i with
  | key d j => exact congrFun (ite_eq_right (show d ∉ D from e)) j
  | tag d j => exact congrFun (ite_eq_right (show d ∉ D from e)) j
  | _ => rfl

private theorem shifted_off (h : Stitch P M a p F) {i} (hi : i ∈ P.s)
    {x} (hx : x ∈ M.s) (u : (a i).Tuned M)
    (g : Ignores (hands D) (fun θ => F i θ x)) {δ}
    (hg : ∀ d, d ∉ D → ∀ m t,
      (t + clk d δ ∈ (a i).mask d m ↔ t ∈ (a i).mask d m)) (θ) :
    F i ((a i).off x (θ + δ)) x = F i ((a i).off x θ + δ) x := by
  apply relaxed h hi hx g
  · simp [Prism.off, add_sub_right_comm]
  · simp [Prism.off, add_sub_right_comm]
  intro d hd _ m hm
  have e : clk d θ + clk d δ ∈ (a i).mask d m := by simpa [Prism.off] using hm
  have e' := (hg d hd _ _).mp e
  left
  simp [Prism.off, u.ink d m _ e _ hx, u.ink d m _ e' _ hx, add_sub_right_comm]

theorem air_add {v w} (h : P.Map air.pad v) (g : P.Map air.pad w) :
    P.Map air.pad (fun i => v i + w i) where
  lift := h.lift.add g.lift
  path ht := by
    have a := (h.path ht).plot
    have b := (g.path ht).plot
    refine ⟨⟨a.1.add b.1, ?_⟩, fun _ _ => trivial⟩
    intro t et i
    simp only [Pi.add_apply, add_sub_add_comm]
    exact (a.2 et i).add (b.2 et i)

private theorem translate_relaxed {δ} (h : Stitch P M a p F) (u : Sound P M a)
    (k : P.Map air.pad δ)
    (g : ∀ i ∈ P.s, ∀ x ∈ M.s, Ignores (hands D) (fun θ => F i θ x))
    (hg : ∀ i ∈ P.s, ∀ d, d ∉ D → ∀ m t,
      (t + clk d (δ i) ∈ (a i).mask d m ↔ t ∈ (a i).mask d m)) :
    Stitch P M a p (fun i θ => F i (θ + δ i)) where
  strip :=
    (h.strip.comp (.pair .left (.pair
      (air_add (.fst .right) (k.comp .left)) (.snd .right)))).congr
      (fun _ ht => shifted_off h ht.1 ht.2.2 (u.tuned _ ht.1)
        (g _ ht.1 _ ht.2.2) (hg _ ht.1) _)
  periodic i hi x hx θ z hz := by
    dsimp only
    rw [add_right_comm]
    exact h.periodic i hi x hx _ _ hz
  permission i hi x hx θ ρ hm := by
    apply relaxed h hi hx (g i hi x hx)
    · intro d hd
      rw [map_add, map_add, hm.clk_eq d hd]
    · intro l hl
      rw [map_add, map_add, hm.visitor_eq l hl]
    intro d nd hd m em
    rw [add_sub_add_right_eq_sub]
    refine hm.lock d hd m ((hg i hi d nd _ _).mp ?_)
    rw [add_right_comm, ← map_add]
    exact em
  thin i hi x hx := (h.thin i hi x hx).translate _

private theorem empty_hands (f : Ang → B) : Ignores (hands ∅) f := by
  intro θ δ hd
  have : δ = 0 := funext fun i => hd i (by cases i <;> exact id)
  rw [this, add_zero]

theorem translate {δ} (h : Stitch P M a p F) (u : Sound P M a)
    (k : P.Map air.pad δ) (hg : ∀ i ∈ P.s, (a i).CanShift (δ i)) :
    Stitch P M a p (fun i θ => F i (θ + δ i)) :=
  translate_relaxed h u k (fun _ _ _ _ => empty_hands _) fun i hi d _ => hg i hi d

variable [GenericTheory] [IntegrationTheory] [FourierTheory] [ArcTheory]

private theorem project_relaxed (h : Stitch P M a p F) (u : Sound P M a)
    (g : ∀ i ∈ P.s, ∀ x ∈ M.s, Ignores (hands D) (fun θ => F i θ x))
    (s : Set Pin) (hs : ∀ d, d ∉ D → .clk d ∉ s) :
    Stitch P M a p (fun i θ x => proj s (fun ρ => F i ρ x) θ) := by
  have k : (Pad.loose unitZ.set).Map air.pad (keep s) :=
    .loose (LiftsOn.id.linear _) fun _ _ => trivial
  have e (a : Prism X) (δ d) (nd : d ∉ D) (m t) :
      (t + clk d (keep s δ) ∈ a.mask d m ↔ t ∈ a.mask d m) := by
    have z : clk d (keep s δ) = 0 := (keep_apply ..).trans (ite_eq_right (hs d nd))
    rw [z, add_zero]
  have t := translate_relaxed (h.reindex .left) (u.reindex .left) (k.comp .right)
    (fun _ hi => g _ hi.1) (fun _ _ => e _ _)
  rw [← add_zero p]
  exact integrate (μ := unitZ) t (by rw [unitZ_mass]; exact .one)

theorem project {s} (h : Stitch P M a p F) (u : Sound P M a) (hs : Closed s) :
    Stitch P M a p (fun i θ x => proj s (fun ρ => F i ρ x) θ) := by
  let D : Set Plane := {d | .clk d ∈ s}
  have sub : hands D ⊆ s := by
    rintro (_ | d | d | _) e
    · exact e.elim
    · exact (hs d e _).1
    · exact (hs d e _).2
    · exact e.elim
  have t := project_relaxed h u (fun _ _ _ _ => empty_hands _) (hands D) (fun _ _ => id)
  refine (project_relaxed t u (D := D)
    (fun _ hi _ hx => (h.torus_phys u hi hx).ignores_proj _) s (fun _ => id)).congr ?_
  intro i hi θ x hx
  exact congrFun (((h.torus_phys u hi hx).proj_proj ..).trans
    (by rw [Set.union_eq_self_of_subset_right sub])) θ

end

theorem eraseGuest (h : Stitch P M a p F) (_ : Sound P M a)
    (g : ∀ i ∈ P.s, ∀ x ∈ M.s, Ignores visitors (fun θ => F i θ x)) :
    Stitch P M (fun i => (a i).noGuest) p F where
  periodic := h.periodic
  thin := h.thin
  strip := h.strip.congr fun _ ht => (g _ ht.1 _ ht.2.2).eq (by
    intro i hi
    cases i with
    | visitor => exact (hi rfl).elim
    | _ => rfl)
  permission i hi x hx θ ρ hm := by
    let w := build (fun d => clk d ρ) (fun d => key d ρ) (fun d => tagAng d ρ)
      (fun l => visitor l θ)
    have m : (a i).MatchHere x θ w := ⟨hm.clk_eq, fun _ _ => rfl, hm.lock⟩
    refine (h.permission i hi x hx _ _ m).trans ((g i hi x hx).eq ?_)
    intro j hj
    cases j with
    | visitor => exact (hj rfl).elim
    | _ => rfl

end Calc

end

/-!
# Physical resolution of profiles

Making the phases visible again may cost spatial resolution.

A physical perturbation of Ang and X, very small even compared to
the guest frequency scale, leaves the *stripped* angles in the
same air neighborhood. This enables:

* realizing profiles at coarse physical (and intermediate) resolution;
* translating in space without changing profile criterion;
* hence taking physical derivatives (at fixed angles) without
  changing phases; one loses price but not width.

We also justify widening a prism under appropriate conditions:
the path test allows treating one mask at a time.

-/

section

open ZoomCalc
open scoped FastAdd

section
variable [Zoom]

set_option linter.unusedSectionVars false

variable [ArcTheory]
variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {I I₀ : Type} [Reps I I₀]
  {P : Pad I} {M : Mesh X} {a : I → Prism X}
  {p : ℝ} {F : I → Ang → X → B}

/-! ## Pointwise control -/

private theorem fringe_high {f : X → B} {q : ℝ}
    (h : Fringe M.pad p f) (c : M.Cozy)
    {x y} (hx : x ∈ M.s) (hq : M.cost ≤ q) (d : High q (y - x)) :
    High (p + q - M.cost) (f y - f x) :=
  (h.hol_disc c hx).high_sub_disc
    (fun _ hz => h.price (c.sub hx (c.disc hx hz)))
    (mem_disc.mpr (d.mono hq)) mem_disc_self d

namespace Sound

variable (u : Sound P M a)
include u

section
variable {i : I} (hi : i ∈ P.s) {x y : X} (hx : x ∈ M.s)
include hi hx

theorem high_C (dxy : High 100 (y - x)) (d) :
    High 90 ((a i).C d y - (a i).C d x) :=
  (fringe_high ((u.C d).fixLeft hi) u.cozy hx
    (by rarith [u.cost]) dxy).mono (by rarith [u.cost])

theorem high_psi (dxy : High ΛG (y - x)) (l) :
    High 0 ((a i).Ψ l y - (a i).Ψ l x) :=
  (fringe_high ((u.psi l).fixLeft hi) u.cozy hx
    (by rarith [u.cost]) dxy).mono (by rarith [u.cost])

theorem high_paint (dxy : High 100 (y - x)) {t v} (dt : High 90 (v - t)) (d) :
    High 0 ((a i).paint d v y - (a i).paint d t x) := by
  have c : clockMesh.Cozy := Mesh.cozy_disc fun _ _ _ _ => trivial
  have b : (clockMesh.prod M).cost ≤ 1 := max_le (by show μG ≤ _; rarith) u.cost
  have h := (u.paint d).fixLeft hi
  rw [← Mesh.pad_prod] at h
  have e : High 90 ((v,y) - (t,x)) := dt.pair (dxy.mono (by rarith))
  exact (fringe_high h (c.prod u.cozy) ⟨trivial,hx⟩ (by rarith [b]) e).mono (by rarith [b])

theorem attach_close (dxy : High 100 (y - x))
    (dpsi : ∀ l, High 0 ((a i).Ψ l y - (a i).Ψ l x))
    {θ ρ} (dt : High 100 (ρ - θ)) :
    (a i).attach y ρ ∈ air.hood ((a i).attach x θ) := by
  have ck d : High 90 ((clk d ρ + (a i).C d y) - (clk d θ + (a i).C d x)) := by
    rw [add_sub_add_comm]
    exact ((dt.apply (.clk d)).mono (by rarith)).add (u.high_C hi hx dxy d)
  intro j
  cases j with
  | clk d => exact (ck d).mono (by show μG ≤ _; rarith)
  | tag d k => exact (dt.apply (.tag d k)).mono (by show μG ≤ _; rarith)

  | key d k =>
    change High 0 ((key d ρ k + _ ) - (key d θ k + _))
    rw [add_sub_add_comm]
    exact ((dt.apply (.key d k)).mono (by rarith)).add ((u.high_paint hi hx dxy (ck d) d).apply k)
  | visitor l =>
    change High 0 ((visitor l ρ + _) - (visitor l θ + _))
    rw [add_sub_add_comm]
    exact ((dt.apply (.visitor l)).mono (by rarith)).add (dpsi l)

end

/-! ## Paths -/

section
variable {i : K → I} (hi : P.Path i) {x : K → X} (hx : M.pad.Path x)
include hi hx

theorem arc_C (d) : Arc (fun t => (a (i t)).C d (x t)) :=
  (u.C d).arc (hi.pair hx)

theorem arc_psi (l) : Arc (fun t => (a (i t)).Ψ l (x t)) :=
  (u.psi l).arc (hi.pair hx)

theorem arc_paint {b} (hb : clockMesh.pad.Path b) (d) :
    Arc (fun t => (a (i t)).paint d (b t) (x t)) :=
  (u.paint d).arc (hi.pair (hb.pair hx))

omit u hi hx in
theorem clock_path {θ} (h : air.pad.Path θ) (d) :
    clockMesh.pad.Path (fun t => clk d (θ t)) :=
  ⟨⟨h.plot.1.linear _, fun _ ht => h.plot.2 ht (.clk d)⟩, fun _ _ => trivial⟩

theorem arc_off {θ} (h : air.pad.Path θ) :
    Arc (fun t => (a (i t)).off (x t) (θ t)) := by
  rintro (d | ⟨d,j⟩ | ⟨d,j⟩ | l)
  · exact (h.plot.1.linear (clk d)).sub (u.arc_C hi hx d)
  · exact ((h.plot.1.linear (key d)).sub (u.arc_paint hi hx (clock_path h d) d)).apply j
  · exact h.plot.1.apply _
  · exact (h.plot.1.linear (visitor l)).sub (u.arc_psi hi hx l)

theorem path_attach {θ : K → Ang} (h : Arc θ)
    (c : ∀ t ∈ delta, (a (i t)).attach (x t) (θ t) ∈
        air.hood ((a (i 0)).attach (x 0) (θ 0))) :
    air.pad.Path (fun t => (a (i t)).attach (x t) (θ t)) := by
  have ck d : clockMesh.pad.Path (fun t => clk d (θ t) + (a (i t)).C d (x t)) :=
    ⟨⟨(h.linear _).add (u.arc_C hi hx d), fun _ ht => c _ ht (.clk d)⟩, fun _ _ => trivial⟩
  refine ⟨⟨?_, fun _ ht => c _ ht⟩, fun _ _ => trivial⟩
  intro n
  cases n with
  | clk d => exact (ck d).plot.1
  | key d j => exact ((h.linear (key d)).add (u.arc_paint hi hx (ck d) d)).apply j
  | tag d j => exact h.apply _
  | visitor l => exact (h.linear (visitor l)).add (u.arc_psi hi hx l)

end

theorem attach_map {q : ℝ} (dq : 100 ≤ q)
    (dpsi : ∀ i ∈ P.s, ∀ x ∈ M.s, ∀ y, High q (y - x) →
      ∀ l, High 0 ((a i).Ψ l y - (a i).Ψ l x)) :
    (P.prod ((Mesh.disc q Set.univ).pad.prod (Mesh.disc q M.s).pad)).Map
      (P.prod (air.pad.prod M.pad))
      (fun t => (t.1, (a t.1).attach t.2.2 t.2.1, t.2.2)) where
  lift := .pair (.fst .id) (.pair
    (u.lift_attach (.pair (.fst .id) (.snd (.snd .id)))
      (fun _ ht => ⟨ht.1, ht.2.2⟩) (.fst (.snd .id)))
    (.snd (.snd .id)))
  path {v} h := by
    have ht := h.snd.fst
    have hx := h.snd.snd
    have hx0 := hx.maps zero_mem_delta
    have hi0 := h.fst.maps zero_mem_delta
    have hx' : M.pad.Path (fun t => (v t).2.2) :=
      ⟨⟨hx.plot.1, fun _ e => u.cozy.disc hx0
        ((mem_disc.mp (hx.plot.2 e)).mono (by rarith [dq,u.cost]))⟩, hx.maps⟩
    refine h.fst.pair ((u.path_attach h.fst hx' ht.plot.1 (fun t e => ?_)).pair hx')
    have r : a (v t).1 = _ := u.rigid h.fst t e
    rw [r]
    have d := mem_disc.mp (hx.plot.2 e)
    exact u.attach_close hi0 hx0 (d.mono dq) (dpsi _ hi0 _ hx0 _ d)
      ((mem_disc.mp (ht.plot.2 e)).mono dq)

theorem soundNoGuest : Sound P M (fun i => (a i).noGuest) where
  cozy := u.cozy
  cost := u.cost
  rigid _ h _ e := congrArg Prism.noGuest (u.rigid h _ e)
  C := u.C
  psi _ := .const .zero
  paint := u.paint
  tuned i e :=
    { (u.tuned i e) with hosting := fun _ _ _ _ _ => .rfl }

end Sound

namespace Calc

theorem physical (h : Stitch P M a p F) (u : Sound P M a) :
    Fringe (P.prod ((Mesh.disc ΛG Set.univ).pad.prod (Mesh.disc ΛG M.s).pad))
      p (fun t => F t.1 t.2.1 t.2.2) :=
  (h.strip.comp (u.attach_map (by rarith) (fun _ hi _ hx _ => u.high_psi hi hx))).congr
    fun _ _ => by simp only [Prism.strip, Prism.off_attach]

theorem afterGuest (h : Stitch P M a p F) (u : Sound P M a) :
    Fringe (P.prod ((Mesh.disc 100 Set.univ).pad.prod (Mesh.disc 100 M.s).pad))
      p (fun t => (a t.1).stripGuest (F t.1) t.2.1 t.2.2) := by
  refine (h.strip.comp (u.soundNoGuest.attach_map le_rfl (fun _ _ _ _ _ _ _ => ?_))).congr ?_
  · simp only [Prism.noGuest, sub_self]
    exact .zero
  · intro t _
    dsimp only [Prism.strip, Prism.stripGuest]
    congr 2
    apply ang_ext <;> simp [Prism.attach, Prism.off, Prism.noGuest]

end Calc

/-! ## Arbitrary small spatial moves -/

namespace Sound
variable (u : Sound P M a)
include u

theorem air_move {i} (hi : P.Path i) {x y} (hx : M.pad.Path x) (hy : M.pad.Path y)
    (d : ∀ t ∈ delta, High ΛG (y t - x t)) {θ} (ht : air.pad.Path θ) :
    air.pad.Path (fun t => (a (i t)).attach (y t) ((a (i t)).off (x t) (θ t))) := by
  refine u.path_attach hi hy (u.arc_off hi hx ht) ?_
  have e t (te : t ∈ delta) :
      (a (i t)).attach (y t) ((a (i t)).off (x t) (θ t)) ∈ air.hood (θ 0) := by
    rw [← air_cozy.eq ht.zero (ht.plot.2 te)]
    conv => lhs; rw [← (a (i t)).attach_off (x t) (θ t)]
    exact u.attach_close (hi.maps te) (hx.maps te) ((d t te).mono (by rarith))
      (u.high_psi (hi.maps te) (hx.maps te) (d t te)) (θ := (a (i t)).off (x t) (θ t))
      (by rw [sub_self]; exact .zero)
  intro t te
  rw [air_cozy.eq ht.zero (e 0 zero_mem_delta)]
  exact e _ te

theorem permission_move {i} (hi : i ∈ P.s) {x y} (hx : x ∈ M.s)
    (d : High ΛG (y - x)) {θ ρ} (m : (a i).MatchHere x θ ρ) :
    (a i).MatchHere y θ ρ := by
  have c := u.tuned i hi
  have k := u.cozy.disc hx (mem_disc.mpr (d.mono (by rarith [u.cost])))
  refine ⟨fun p hp => m.clk_eq _ ((c.lit p hx k).mp hp),
          fun l hl => m.visitor_eq _ ((c.hosting l hx k).mp hl), ?_⟩
  intro p hp b hb
  apply m.lock p ((c.lit p hx k).mp hp)
  have e : clk p θ + (a i).C p y ∈ clockMesh.hood (clk p θ + (a i).C p x) := by
    apply mem_disc.mpr
    rw [add_sub_add_left_eq_sub]
    exact (u.high_C hi hx (d.mono (by rarith)) p).mono (by rarith)
  exact (c.stable p b trivial e).mp hb

end Sound

theorem Stitch.move_small (h : Stitch P M a p F) (u : Sound P M a)
    {y} (hy : (P.prod M.pad).Map M.pad y)
    (d : ∀ i ∈ P.s, ∀ x ∈ M.s, High ΛG (y (i,x) - x)) :
    Stitch P M a p (fun i θ x => F i θ (y (i,x))) where
  periodic i hi x hx := h.periodic i hi (y (i,x)) (hy.maps ⟨hi,hx⟩)
  thin i hi x hx := h.thin i hi (y (i,x)) (hy.maps ⟨hi,hx⟩)
  permission i hi x hx _ _ m := h.permission i hi (y (i,x)) (hy.maps ⟨hi,hx⟩) _ _
    (u.permission_move hi hx (d i hi _ hx) m)

  strip := by
    let T := P.prod (air.pad.prod M.pad)
    have b : T.Map (P.prod M.pad) (fun t => (t.1,t.2.2)) :=
      .pair .left (.snd .right)
    have m : T.Map (P.prod M.pad) (fun t => (t.1, y (t.1,t.2.2))) :=
      .pair .left (hy.comp b)
    refine ⟨h.lift_phys u m.lift m.maps (u.lift_off b.lift b.maps (.fst (.snd .id))),
      fun e => h.price _ e.1 _ _ (m.maps e).2, ?_⟩
    intro g hg
    have hy' := (m.path hg).snd
    have ht := u.air_move hg.fst hg.snd.snd hy'
      (fun _ e => d _ (hg.maps e).1 _ (hg.maps e).2.2) hg.snd.fst
    simpa only [Prism.strip, Prism.off_attach] using
      h.strip.arc (hg.fst.pair (ht.pair hy'))

/-! ## Differentiation -/

namespace Calc

theorem diff [FourierTheory] (h : Stitch P M a p F) (u : Sound P M a)
    {v : X} (hv : Price 0 v) :
    Stitch P M a (p - ΛG) (fun i θ x => difZ (F i θ) x v) := by
  have c := Mesh.cozy_disc fun _ hx _ hy => u.space hx hy
  have hol i (hi : i ∈ P.s) θ x (hx : x ∈ M.s) : Hol (F i θ) (disc ΛG x) :=
    (((physical h u).fixLeft hi).fixLeft (x := θ) trivial).hol c hx
  have price i (hi : i ∈ P.s) θ x (hx : x ∈ M.s) y (hy : y ∈ disc ΛG x) :=
    h.price i hi θ y (u.space hx hy)
  refine limit fun q => ?_
  obtain ⟨r, hr⟩ := exists_gt (max ΛG (q-p+2*ΛG))
  let w := mon r • v
  have hw : Price r w := by simpa only [add_zero] using (Price.mon r).smul hv
  have ed (x : X) : Price r (x + w - x) := by rw [add_sub_cancel_left]; exact hw
  have md (x : X) := (ed x).high (max_lt_iff.mp hr).1
  have plus : Stitch P M a p (fun i θ x => F i θ (x+w)) :=
    h.move_small u (.move_disc .right u.cozy (.const hw)
      (fun _ _ => hw.high (by rarith [(max_lt_iff.mp hr).1, u.cost])))
      (fun _ _ _ _ => md _)

  have sub : Stitch P M a (p+r-ΛG) (fun i θ x => F i θ (x+w) - F i θ x) :=
    (plus.sub h).reprice fun i hi θ x hx =>
      (hol i hi θ x hx).price_sub_disc (price i hi θ x hx)
        (mem_disc.mpr (md x)) mem_disc_self (ed x)
  refine ⟨(fun i θ x => mon (-r) • (F i θ (x+w) - F i θ x)),
    sub.linearMap (mon (-r) • LinearMap.id)
      (fun _ hp => ((Price.mon _).smul hp).mono (by rarith)), ?_⟩
  intro i hi θ x hx
  have j := hol i hi θ x hx
  have e := (Price.mon (-r)).smul
    (j.price_sub_difZ_disc (price i hi θ x hx) (mem_disc.mpr (md x)) (ed x))
  unfold w at e
  have k : HolAt (F i θ) x := ⟨_, j⟩
  rw [add_sub_cancel_left, k.difZ_dir_smul, smul_sub, mon_neg,
      inv_smul_smul₀ (mon_pos _).ne', ← mon_neg] at e
  exact e.mono (by rarith [(max_lt_iff.mp hr).2])

end Calc

/-! ## Widening a prism -/

private def subtractKeys (θ : Ang) (D : Plane → Palm) : Ang :=
  build (fun d => clk d θ) (fun d => key d θ - D d)
    (fun d => tagAng d θ) (fun l => visitor l θ)

namespace Prism.Widens

variable {a b : Prism X}

theorem permission (h : a.Widens b M) {x} (hx : x ∈ M.s) {θ ρ}
    (m : b.MatchHere x θ ρ) : a.MatchHere x θ ρ where
  clk_eq d hd := m.clk_eq _ (h.lit x hx d hd)
  visitor_eq l hl := m.visitor_eq _ (h.hosting x hx l hl)
  lock d hd p hp := by
    have e : clk d θ + b.C d x ∈ b.mask d p := by
      rw [← h.C x hx]
      exact h.mask d p hp
    rcases m.lock d (h.lit x hx d hd) p e with z|⟨t,v,hv,l⟩
    · exact Or.inl z
    exact Or.inr ⟨t,v,h.locks d p ⟨_,hp⟩ hv,l⟩

private theorem subtractKeys_matches (h : a.Widens b M) {x} (hx : x ∈ M.s)
    (θ) (D : Plane → Palm)
    (k : ∀ d p, clk d θ ∈ a.mask d p →
      D d = b.paint d (clk d θ) x - a.paint d (clk d θ) x) :
    a.MatchHere x (a.off x (subtractKeys θ D)) (b.off x θ) where
  clk_eq d _ := by simp [subtractKeys, off, h.C x hx]
  visitor_eq l hl := by simp [subtractKeys, off, h.psi x hx l hl]
  lock d _ p hp := by
    have e : clk d θ ∈ a.mask d p := by simpa [subtractKeys, off] using hp
    left
    simp [off, subtractKeys, k d p e, sub_sub]

end Prism.Widens

namespace Sound

variable {b : I → Prism X}
    (u : Sound P M a) (v : Sound P M b)
    (w : ∀ i ∈ P.s, (a i).Widens (b i) M)
    {i : K → I} (hi : P.Path i)
    {x : K → X} (hx : M.pad.Path x)
include u v w hi hx

/-- The hand correction on one plane. If the path sees any old
mask, it stays inside that mask; use the paint difference, which
is a difference of ink waves there. Otherwise use zero correction. -/
private theorem hand_adjust (d) {c : K → K} (ht : clockMesh.pad.Path c) :
    ∃ D : K → Palm,
      Arc D ∧
      (∀ t ∈ delta, High 0 (D t - D 0)) ∧
      (∀ t ∈ delta, ∀ m, c t ∈ (a (i t)).mask d m →
        D t = (b (i t)).paint d (c t) (x t) - (a (i t)).paint d (c t) (x t)) := by
  have a₀ := u.tuned _ hi.zero
  have b₀ := v.tuned _ hi.zero
  have mem (t) (et : t ∈ delta) (m) :=
    a₀.stable d m trivial (ht.plot.2 et)

  by_cases has : ∃ m, c 0 ∈ (a (i 0)).mask d m
  · obtain ⟨m,em⟩ := has
    have wa := w _ hi.zero
    refine ⟨_, (v.arc_paint hi hx ht d).sub (u.arc_paint hi hx ht d), ?_, fun _ _ _ _ => rfl⟩
    intro t et
    have et' := (mem t et m).mpr em
    rw [v.rigid hi t et, u.rigid hi t et,
        b₀.ink d m _ (wa.mask d m em) _ hx.zero,
        b₀.ink d m _ (wa.mask d m et') _ (hx.maps et),
        a₀.ink d m _ em _ hx.zero, a₀.ink d m _ et' _ (hx.maps et)]
    exact wa.ink d m ⟨_, em⟩ _ hx.zero _ (hx.plot.2 et)
  · refine ⟨_, Arc.const 0, fun _ _ => by rw [sub_self]; exact .zero, ?_⟩
    intro t et m em
    rw [u.rigid hi t et] at em
    exact (has ⟨m,(mem t et m).mp em⟩).elim

theorem widening_path {θ} (ht : air.pad.Path θ) :
    ∃ ρ, air.pad.Path ρ ∧ ∀ t ∈ delta, (a (i t)).MatchHere (x t)
      ((a (i t)).off (x t) (ρ t)) ((b (i t)).off (x t) (θ t)) := by
  choose D ha he hk using fun d => u.hand_adjust v w hi hx d (clock_path ht d)
  refine ⟨fun t => subtractKeys (θ t) (fun d => D d t),
    ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩, fun t et =>
      (w _ (hi.maps et)).subtractKeys_matches (hx.maps et) _ _ (fun d => hk d t et)⟩
  · intro j
    cases j with
    | key d k => exact ((ht.plot.1.linear (key d)).sub (ha d)).apply k
    | _ => exact ht.plot.1.apply _
  · intro t et j
    cases j with
    | key d k =>
      change High 0 ((key d (θ t) k - D d t k) - (key d (θ 0) k - D d 0 k))
      rw [sub_sub_sub_comm]
      exact (ht.plot.2 et (.key d k)).sub ((he d t et).apply k)
    | _ => exact ht.plot.2 et _

end Sound

theorem Calc.widen {b} (h : Stitch P M a p F)
    (u : Sound P M a) (v : Sound P M b)
    (w : ∀ i ∈ P.s, (a i).Widens (b i) M) :
    Stitch P M b p F where
  periodic := h.periodic
  thin := h.thin
  permission i hi x hx _ _ m := h.permission i hi x hx _ _ ((w i hi).permission hx m)

  strip := by
    have q : (P.prod (air.pad.prod M.pad)).Map (P.prod M.pad)
        (fun t => (t.1,t.2.2)) := .pair .left (.snd .right)
    refine ⟨h.lift_phys u q.lift q.maps (v.lift_off q.lift q.maps (.fst (.snd .id))),
      fun e => h.price _ e.1 _ _ e.2.2, ?_⟩
    intro g hg
    obtain ⟨ρ,r,m⟩ := u.widening_path v w hg.fst hg.snd.snd hg.snd.fst
    exact (h.strip.arc (hg.fst.pair (r.pair hg.snd.snd))).congr fun _ et =>
      h.permission _ (hg.maps et).1 _ (hg.maps et).2.2 _ _ (m _ et)

end

/-! ## Provider for the profile calculus -/

theorem theory [ArcTheory] [IntegrationTheory] [GenericTheory] [FourierTheory] :
    Theory where
  eigen := eigen_sparse
  soft := Calc.soft
  bilinearMap := Calc.bilinearMap
  nonlinear := Calc.nonlinear
  limit := Calc.limit
  integrate := Calc.integrate
  physical := Calc.physical
  afterGuest := Calc.afterGuest
  diff := Calc.diff
  widen := Calc.widen
  eraseGuest := Calc.eraseGuest
  translate := Calc.translate
  project := Calc.project

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Profile.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
