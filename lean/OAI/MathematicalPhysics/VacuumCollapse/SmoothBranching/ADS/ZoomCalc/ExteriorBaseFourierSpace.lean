module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Schwartz spaces

Closure operations for `PhaseBand` and `SoftZ` from `Band`. Independent of the
Fourier results.

`PhaseBand p q f`: position cost `p` (support has price `-p`), frequency cost
`q` (holomorphic on open `q`-discs). `SoftZ` means bandlimited at some cost.
Both include liftability, neither places any restriction on amplitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
public section
noncomputable section

open Filter
open scoped ComplexConjugate

-- Performance: shorter inference path for frequent additive typeclasses

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]
variable {X Y A B C W V R S T : Type} {p q p' q' r : ℝ}

/-! ## Basics -/

section

variable [Reps X W] [Sub X] [Prices X] [Arcs X]
variable [Reps A R] [Zero A] [Arcs A] {f : X → A}

theorem PhaseBand.zero : PhaseBand p q (fun _ : X => (0 : A)) where
  lifts := .const _
  support _ hn := (hn rfl).elim
  hol _ := .const _

theorem SoftZ.zero : SoftZ (fun _ : X => (0 : A)) :=
  ⟨0, .zero⟩

theorem PhaseBand.holAt (hf : PhaseBand p q f) (x : X) : HolAt f x :=
  ⟨_, hf.hol x⟩

theorem SoftZ.holAt (hf : SoftZ f) (x : X) : HolAt f x :=
  let ⟨_, h⟩ := hf
  h.holAt x

/-- Obtain a common cost for finitely many soft functions using `filter_upwards`. -/
theorem SoftZ.bands (hf : SoftZ f) : ∀ᶠ r in atTop, PhaseBand r r f :=
  let ⟨_, h⟩ := hf
  (eventually_ge_atTop _).mono fun _ hr => h.mono hr hr

variable [Reps B S] [Zero B] [Arcs B] {g : X → B}

/-- Postcomposition. -/
theorem PhaseBand.post (hf : PhaseBand p q f) {g : A → B}
    (hl : Lifts g) (ha : Hol g Set.univ) (h0 : g 0 = 0) :
    PhaseBand p q (fun x => g (f x)) where
  lifts := hf.lifts.post hl
  support x hn := hf.support x fun e => hn (by rw [e, h0])
  hol x := ha.comp_univ (hf.hol x)

theorem SoftZ.post (hf : SoftZ f) {g : A → B}
    (hl : Lifts g) (ha : Hol g Set.univ) (h0 : g 0 = 0) :
    SoftZ (fun x => g (f x)) :=
  let ⟨_, h⟩ := hf
  (h.post hl ha h0).softZ

/-- Precomposition. -/
theorem PhaseBand.comp [Reps Y V] [Sub Y] [Prices Y] [Arcs Y]
    (hf : PhaseBand p q f) {h : Y → X} (hl : Lifts h)
    (hs : ∀ y, Price (-p) (h y) → Price (-p') y)
    (ha : ∀ y, Hol h (disc q' y))
    (hd : ∀ y, Set.MapsTo h (disc q' y) (disc q (h y))) :
    PhaseBand p' q' (fun y => f (h y)) where
  lifts := hl.post hf.lifts
  support y hn := hs y (hf.support _ hn)
  hol y := (hf.hol _).comp (ha y) (hd y)

/-! ### Products -/

theorem PhaseBand.pair (hf : PhaseBand p q f) (hg : PhaseBand p q g) :
    PhaseBand p q (fun x => (f x, g x)) where
  lifts := hf.lifts.pair hg.lifts
  support x hn := by
    by_contra hx
    exact hn (Prod.ext (hf.eq_zero hx) (hg.eq_zero hx))
  hol x := (hf.hol x).pair (hg.hol x)

theorem SoftZ.pair (hf : SoftZ f) (hg : SoftZ g) :
    SoftZ (fun x => (f x, g x)) :=
  let ⟨_, h, h'⟩ := (hf.bands.and hg.bands).exists
  (h.pair h').softZ

theorem PhaseBand.fst {h : X → A × B} (hh : PhaseBand p q h) :
    PhaseBand p q (fun x => (h x).1) :=
  hh.post (.fst .id) (.fst .id) rfl

theorem SoftZ.fst {h : X → A × B} (hh : SoftZ h) :
    SoftZ (fun x => (h x).1) :=
  hh.post (.fst .id) (.fst .id) rfl

theorem PhaseBand.snd {h : X → A × B} (hh : PhaseBand p q h) :
    PhaseBand p q (fun x => (h x).2) :=
  hh.post (.snd .id) (.snd .id) rfl

theorem SoftZ.snd {h : X → A × B} (hh : SoftZ h) :
    SoftZ (fun x => (h x).2) :=
  hh.post (.snd .id) (.snd .id) rfl

variable {ι : Type} {E U : ι → Type} [∀ i, Reps (E i) (U i)] [∀ i, Zero (E i)]
  [∀ i, Arcs (E i)] {h : X → ∀ i, E i}

theorem PhaseBand.apply (hh : PhaseBand p q h) (i : ι) :
    PhaseBand p q (fun x => h x i) :=
  hh.post (.apply .id i) (.apply .id i) rfl

theorem SoftZ.apply (hh : SoftZ h) (i : ι) :
    SoftZ (fun x => h x i) :=
  hh.post (.apply .id i) (.apply .id i) rfl

theorem PhaseBand.pi (hh : ∀ i, PhaseBand p q (fun x => h x i)) :
    PhaseBand p q h where
  lifts := .pi fun i => (hh i).lifts
  support x hn := by
    by_contra hx
    exact hn (funext fun i => (hh i).eq_zero hx)
  hol x := hol_pi_iff.mpr fun i => (hh i).hol x

theorem SoftZ.pi [Finite ι] (hh : ∀ i, SoftZ (fun x => h x i)) :
    SoftZ h :=
  let ⟨_, h'⟩ := (eventually_all.mpr fun i => (hh i).bands).exists
  (PhaseBand.pi h').softZ

end

/-! ## Algebra -/

section

variable [Reps X W]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
variable {f : X → A} {g : X → B}

-- Helpers following `Arc.linear_fam`.

private theorem LiftsOn.band_linear_fam {s : Set X} (hf : LiftsOn f s)
    (L : X → A →ₗ[K] B) (hL : ∀ y, LiftsOn (fun x => L x y) s) :
    LiftsOn (fun x => L x (f x)) s := by
  let := Fintype.ofFinite (Cart.Index A)
  have hu : LiftsOn (fun x => ∑ i, Cart.coord (f x) i • L x (Cart.unit i)) s :=
    .sum fun i _ => (hf.coord.apply i).smul (hL _)
  exact hu.congr (fun x _ => by simp_rw [← map_smul, ← map_sum, Cart.sum_coord])

variable [Sub X] [Prices X] [Arcs X]

theorem PhaseBand.linear (hf : PhaseBand p q f) (L : A →ₗ[K] B) :
    PhaseBand p q (fun x => L (f x)) :=
  hf.post (.linear .id L) (.linear .id L) (map_zero L)

theorem SoftZ.linear (hf : SoftZ f) (L : A →ₗ[K] B) :
    SoftZ (fun x => L (f x)) :=
  hf.post (.linear .id L) (.linear .id L) (map_zero L)

theorem PhaseBand.neg (hf : PhaseBand p q f) :
    PhaseBand p q (fun x => -f x) :=
  hf.linear (-LinearMap.id)

theorem SoftZ.neg (hf : SoftZ f) :
    SoftZ (fun x => -f x) :=
  hf.linear (-LinearMap.id)

theorem PhaseBand.add {g : X → A} (hf : PhaseBand p q f) (hg : PhaseBand p q g) :
    PhaseBand p q (fun x => f x + g x) :=
  (hf.pair hg).linear (LinearMap.fst K A A + LinearMap.snd ..)

theorem SoftZ.add {g : X → A} (hf : SoftZ f) (hg : SoftZ g) :
    SoftZ (fun x => f x + g x) :=
  (hf.pair hg).linear (LinearMap.fst K A A + LinearMap.snd ..)

theorem PhaseBand.sub {g : X → A} (hf : PhaseBand p q f) (hg : PhaseBand p q g) :
    PhaseBand p q (fun x => f x - g x) :=
  (hf.pair hg).linear (LinearMap.fst K A A - LinearMap.snd ..)

theorem SoftZ.sub {g : X → A} (hf : SoftZ f) (hg : SoftZ g) :
    SoftZ (fun x => f x - g x) :=
  (hf.pair hg).linear (LinearMap.fst K A A - LinearMap.snd ..)

theorem PhaseBand.sum {ι : Type*} {s : Finset ι} {f : ι → X → A}
    (hf : ∀ i ∈ s, PhaseBand p q (f i)) :
    PhaseBand p q (fun x => ∑ i ∈ s, f i x) where
  lifts := .sum fun _ hi => (hf _ hi).lifts
  support x hn := by
    by_contra hx
    exact hn (Finset.sum_eq_zero fun _ hi => (hf _ hi).eq_zero hx)
  hol x := .sum fun _ hi => (hf _ hi).hol x

theorem SoftZ.sum {ι : Type*} {s : Finset ι} {f : ι → X → A}
    (hf : ∀ i ∈ s, SoftZ (f i)) :
    SoftZ (fun x => ∑ i ∈ s, f i x) := by
  have h : ∀ᶠ p in atTop, ∀ i : ↥s, PhaseBand p p (f i) :=
    eventually_all.mpr fun i => (hf i i.2).bands
  obtain ⟨p, hp⟩ := h.exists
  exact (PhaseBand.sum fun i hi => hp ⟨i, hi⟩).softZ

/-- A varying linear multiplier needn't have bounded support. -/
theorem PhaseBand.linear_fam (hf : PhaseBand p q f) (L : X → A →ₗ[K] B)
    (hl : ∀ y, Lifts (fun x => L x y))
    (ha : ∀ y x, Hol (fun z => L z y) (disc q x)) :
    PhaseBand p q (fun x => L x (f x)) where
  lifts := hf.lifts.band_linear_fam L hl
  support x hn := hf.support x fun e => hn (by rw [e, map_zero])
  hol x c hc d :=
    (hf.hol x hc d).linear_fam (fun t => L (c t)) fun y => ha y x hc d

theorem PhaseBand.bilinear_of_right (hg : PhaseBand p q g)
    (hl : Lifts f) (ha : ∀ x, Hol f (disc q x)) (L : A →ₗ[K] B →ₗ[K] C) :
    PhaseBand p q (fun x => L (f x) (g x)) :=
  hg.linear_fam (fun x => L (f x))
    (fun y => hl.linear (L.flip y)) (fun y x => (ha x).linear (L.flip y))

theorem PhaseBand.bilinear_of_left (hf : PhaseBand p q f)
    (hl : Lifts g) (ha : ∀ x, Hol g (disc q x)) (L : A →ₗ[K] B →ₗ[K] C) :
    PhaseBand p q (fun x => L (f x) (g x)) :=
  hf.bilinear_of_right hl ha L.flip

theorem PhaseBand.bilinear (hf : PhaseBand p q f) (hg : PhaseBand p q g) (L : A →ₗ[K] B →ₗ[K] C) :
    PhaseBand p q (fun x => L (f x) (g x)) :=
  hf.bilinear_of_left hg.lifts hg.hol L

theorem SoftZ.bilinear (hf : SoftZ f) (hg : SoftZ g) (L : A →ₗ[K] B →ₗ[K] C) :
    SoftZ (fun x => L (f x) (g x)) :=
  let ⟨_, h, h'⟩ := (hf.bands.and hg.bands).exists
  (h.bilinear h' L).softZ

variable [Reps Y V] [Sub Y] [Prices Y] [Arcs Y]

/-- External product. -/
theorem PhaseBand.tensor {g : Y → B} (hf : PhaseBand p q f) (hg : PhaseBand p q g)
    (L : A →ₗ[K] B →ₗ[K] C) :
    PhaseBand p q (fun z : X × Y => L (f z.1) (g z.2)) where
  lifts := .band_linear_fam (.post (.snd .id) hg.lifts) (fun z => L (f z.1))
    (fun y => .linear (.post (.fst .id) hf.lifts) (L.flip y))
  support z hn := ⟨hf.support _ (fun e => hn (by rw [e, map_zero]; rfl)),
    hg.support _ (fun e => hn (by rw [e, map_zero]))⟩
  hol z := by
    rw [disc_prod]
    exact .bilinear
      ((hf.hol z.1).comp (.fst .id) (fun _ h => h.1))
      ((hg.hol z.2).comp (.snd .id) (fun _ h => h.2)) L

theorem SoftZ.tensor {g : Y → B} (hf : SoftZ f) (hg : SoftZ g) (L : A →ₗ[K] B →ₗ[K] C) :
    SoftZ (fun z : X × Y => L (f z.1) (g z.2)) :=
  let ⟨_, h, h'⟩ := (hf.bands.and hg.bands).exists
  (h.tensor h' L).softZ

end

/-! ### Scalar actions -/

section

variable [Reps X W] [Sub X] [Prices X] [Arcs X]

/-- Scalar action as `K`-bilinear map. -/
@[expose] def smulBilinearZ (A B : Type) [Ring A] [Algebra K A] [AddCommGroup B]
    [Module K B] [Module A B] [IsScalarTower K A B] :
    A →ₗ[K] B →ₗ[K] B :=
  haveI : SMulCommClass K A B := IsScalarTower.to_smulCommClass
  LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)

variable [Ring A] [Algebra K A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [Module A B] [IsScalarTower K A B]
variable {f : X → A} {g : X → B}

theorem PhaseBand.const_smul (hg : PhaseBand p q g) (c : A) :
    PhaseBand p q (fun x => c • g x) :=
  hg.linear (smulBilinearZ A B c)

theorem SoftZ.const_smul (hg : SoftZ g) (c : A) :
    SoftZ (fun x => c • g x) :=
  hg.linear (smulBilinearZ A B c)

variable [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem PhaseBand.smul_const (hf : PhaseBand p q f) (b : B) :
    PhaseBand p q (fun x => f x • b) :=
  hf.linear ((smulBilinearZ A B).flip b)

theorem SoftZ.smul_const (hf : SoftZ f) (b : B) :
    SoftZ (fun x => f x • b) :=
  hf.linear ((smulBilinearZ A B).flip b)

theorem PhaseBand.smul (hf : PhaseBand p q f) (hg : PhaseBand p q g) :
    PhaseBand p q (fun x => f x • g x) :=
  hf.bilinear hg (smulBilinearZ A B)

theorem SoftZ.smul (hf : SoftZ f) (hg : SoftZ g) :
    SoftZ (fun x => f x • g x) :=
  hf.bilinear hg (smulBilinearZ A B)

theorem PhaseBand.smul_of_right (hg : PhaseBand p q g)
    (hl : Lifts f) (ha : ∀ x, Hol f (disc q x)) :
    PhaseBand p q (fun x => f x • g x) :=
  hg.bilinear_of_right hl ha (smulBilinearZ A B)

theorem PhaseBand.smul_of_left (hf : PhaseBand p q f)
    (hl : Lifts g) (ha : ∀ x, Hol g (disc q x)) :
    PhaseBand p q (fun x => f x • g x) :=
  hf.bilinear_of_left hl ha (smulBilinearZ A B)

theorem PhaseBand.mul {g : X → A} (hf : PhaseBand p q f) (hg : PhaseBand p q g) :
    PhaseBand p q (fun x => f x * g x) :=
  hf.smul hg

theorem SoftZ.mul {g : X → A} (hf : SoftZ f) (hg : SoftZ g) :
    SoftZ (fun x => f x * g x) :=
  hf.smul hg

theorem PhaseBand.mul_const (hf : PhaseBand p q f) (a : A) :
    PhaseBand p q (fun x => f x * a) :=
  hf.smul_const a

theorem SoftZ.mul_const (hf : SoftZ f) (a : A) :
    SoftZ (fun x => f x * a) :=
  hf.smul_const a

theorem PhaseBand.const_mul (hf : PhaseBand p q f) (a : A) :
    PhaseBand p q (fun x => a * f x) :=
  hf.const_smul a

theorem SoftZ.const_mul (hf : SoftZ f) (a : A) :
    SoftZ (fun x => a * f x) :=
  hf.const_smul a

variable {z : X → KC}

theorem PhaseBand.re (hz : PhaseBand p q z) :
    PhaseBand p q (fun x => (z x).re) :=
  hz.linear KC.reₗ

theorem SoftZ.re (hz : SoftZ z) :
    SoftZ (fun x => (z x).re) :=
  hz.linear KC.reₗ

theorem PhaseBand.im (hz : PhaseBand p q z) :
    PhaseBand p q (fun x => (z x).im) :=
  hz.linear KC.imₗ

theorem SoftZ.im (hz : SoftZ z) :
    SoftZ (fun x => (z x).im) :=
  hz.linear KC.imₗ

theorem PhaseBand.ofK {u : X → K} (hu : PhaseBand p q u) :
    PhaseBand p q (fun x => KC.ofK (u x)) :=
  hu.linear (Algebra.linearMap K KC)

theorem SoftZ.ofK {u : X → K} (hu : SoftZ u) :
    SoftZ (fun x => KC.ofK (u x)) :=
  hu.linear (Algebra.linearMap K KC)

theorem PhaseBand.conj (hz : PhaseBand p q z) :
    PhaseBand p q (fun x => conj (z x)) :=
  hz.linear (starLinearEquiv K (A := KC)).toLinearMap

theorem SoftZ.conj (hz : SoftZ z) :
    SoftZ (fun x => conj (z x)) :=
  hz.linear (starLinearEquiv K (A := KC)).toLinearMap

end

/-! ## Changes of variables -/

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

variable [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

private theorem price_linear_high (L : Y →ₗ[K] X)
    (h : ∀ y, Price q' y → Price q (L y)) {y} (hy : High q' y) :
    High q (L y) := by
  obtain ⟨r, hr, hy⟩ := hy
  have h₁ := (Price.mon (q'-r)).smul hy
  rw [sub_add_cancel] at h₁
  have h₂ := (ExactPrice.mon (q'-r)).low.inv.smul (h _ h₁)
  rw [map_smul, inv_smul_smul₀ (mon_pos _).ne'] at h₂
  exact h₂.high (lt_add_of_pos_left _ (neg_pos.mpr (sub_neg.mpr hr)))

private theorem price_linear_bound (L : Y →ₗ[K] X) :
    ∃ r : ℝ, ∀ s y, Price s y → Price (s+r) (L y) := by
  let := Fintype.ofFinite (Cart.Index Y)
  obtain ⟨r, hr⟩ := exists_price (fun i => L (Cart.unit i))
  refine ⟨r, fun s y hy => ?_⟩
  rw [← Cart.sum_coord y, map_sum]
  apply Price.sum
  intro i _
  rw [map_smul]
  exact (Cart.price_iff.mp hy i).smul (hr.apply i)

variable [Reps X W] [AddCommGroup W] [Module ℝ W] [RepsCart X W]
variable [Reps Y V] [AddCommGroup V] [Module ℝ V] [RepsCart Y V]

section

variable [Reps A R] [Zero A] [Arcs A] {f : X → A}

/-- Linear precomposition. The forward estimate gives the frequency cost;
the reverse estimate, position cost. -/
theorem PhaseBand.precomp (hf : PhaseBand p q f) (L : Y →ₗ[K] X)
    (hp : ∀ y, Price (-p) (L y) → Price (-p') y)
    (hq : ∀ y, Price q' y → Price q (L y)) :
    PhaseBand p' q' (fun y => f (L y)) := by
  refine hf.comp (.linear .id L) hp (fun _ => .linear .id L) (fun y z hz => ?_)
  rw [mem_disc, ← map_sub]
  exact price_linear_high L hq hz

theorem SoftZ.precomp (hf : SoftZ f) (L : Y →ₗ[K] X) (hL : Function.Injective L) :
    SoftZ (fun y => f (L y)) := by
  obtain ⟨p, hf⟩ := hf
  obtain ⟨M, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  obtain ⟨r, hr⟩ := price_linear_bound L
  obtain ⟨s, hs⟩ := price_linear_bound M
  refine PhaseBand.softZ (p := -(-p + s)) (q := p-r) (hf.precomp L ?_ ?_)
  · intro y hy
    have e' : M (L y) = y := LinearMap.congr_fun e y
    rw [neg_neg, ← e']
    exact hs _ _ hy
  · intro y hy
    simpa only [sub_add_cancel] using hr _ _ hy

theorem PhaseBand.translate (hf : PhaseBand p q f) {a : X} (ha : Price (-p) a) :
    PhaseBand p q (fun x => f (x + a)) := by
  refine hf.comp (.add .id (.const _)) (fun y hy => ?_)
    (fun _ => .add .id (.const _)) (fun y z hz => ?_)
  · simpa only [add_sub_cancel_right] using hy.sub ha
  · rwa [mem_disc, add_sub_add_right_eq_sub]

theorem SoftZ.translate (hf : SoftZ f) (a : X) :
    SoftZ (fun x => f (x + a)) := by
  obtain ⟨p, hp⟩ := exists_price a
  obtain ⟨_, h, h'⟩ := (hf.bands.and (eventually_ge_atTop (-p))).exists
  exact (h.translate (hp.mono (neg_le.mpr h'))).softZ

theorem PhaseBand.reflect (hf : PhaseBand p q f) :
    PhaseBand p q (fun x => f (-x)) :=
  hf.precomp (-LinearMap.id) (fun _ h => by simpa using h.neg) (fun _ h => h.neg)

theorem SoftZ.reflect (hf : SoftZ f) :
    SoftZ (fun x => f (-x)) :=
  let ⟨_, h⟩ := hf
  h.reflect.softZ

theorem PhaseBand.dilate (hf : PhaseBand p q f) {c : K} (hc : ExactPrice r c) :
    PhaseBand (p+r) (q-r) (fun x => f (c • x)) := by
  refine hf.precomp (c • LinearMap.id) ?_ ?_
  · intro y hy
    change Price (-p) (c • y) at hy
    have h := hc.low.inv.smul hy
    rwa [inv_smul_smul₀ hc.low.ne_zero, ← neg_add_rev] at h
  · intro y hy
    have h := hc.price.smul hy
    rwa [add_comm, sub_add_cancel] at h

theorem SoftZ.dilate (hf : SoftZ f) {c : K} (hc : c ≠ 0) :
    SoftZ (fun x => f (c • x)) :=
  let ⟨_, h⟩ := hf
  let ⟨_, hc⟩ := exists_exact hc
  (h.dilate hc).softZ

variable {h : X × Y → A}

section
omit [AddCommGroup W] [Module ℝ W] [RepsCart X W] [AddCommGroup V] [Module ℝ V] [RepsCart Y V]

omit [Module K Y] [Cart Y] in
theorem PhaseBand.fix_fst (hh : PhaseBand p q h) (x : X) :
    PhaseBand p q (fun y => h (x, y)) := by
  refine hh.comp (.pair (.const _) .id) (fun _ hp => hp.snd)
    (fun _ => .pair (.const _) .id) (fun y z hz => ?_)
  rw [disc_prod]
  exact ⟨mem_disc_self, hz⟩

omit [Module K X] [Cart X] in
theorem PhaseBand.fix_snd (hh : PhaseBand p q h) (y : Y) :
    PhaseBand p q (fun x => h (x, y)) := by
  refine hh.comp (.pair .id (.const _)) (fun _ hp => hp.fst)
    (fun _ => .pair .id (.const _)) (fun x z hz => ?_)
  rw [disc_prod]
  exact ⟨hz, mem_disc_self⟩

omit [Module K Y] [Cart Y] in
theorem SoftZ.fix_fst (hh : SoftZ h) (x : X) :
    SoftZ (fun y => h (x, y)) :=
  let ⟨_, h⟩ := hh
  (h.fix_fst x).softZ

omit [Module K X] [Cart X] in
theorem SoftZ.fix_snd (hh : SoftZ h) (y : Y) :
    SoftZ (fun x => h (x, y)) :=
  let ⟨_, h⟩ := hh
  (h.fix_snd y).softZ

end

theorem PhaseBand.swap (hh : PhaseBand p q h) :
    PhaseBand p q (fun z : Y × X => h (z.2, z.1)) :=
  hh.precomp (LinearEquiv.prodComm K Y X).toLinearMap
    (fun _ hp => ⟨hp.2, hp.1⟩) (fun _ hp => ⟨hp.2, hp.1⟩)

theorem SoftZ.swap (hh : SoftZ h) :
    SoftZ (fun z : Y × X => h (z.2, z.1)) :=
  let ⟨_, h⟩ := hh
  h.swap.softZ

end

/-! ## Modulation -/

section

variable [ElemTheory]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Module KC A] [IsScalarTower K KC A]
variable {f : X → A}

theorem PhaseBand.modulate (hf : PhaseBand p q f) {a : X} (ha : Price (-q) a) :
    PhaseBand p q (fun x => KC.phase (pairZ a x) • f x) := by
  refine hf.smul_of_right (.phase (.pairZ (.const a) .id)) (fun x => ?_)
  refine (hol_phase (pairZ a x)).comp (.linear .id (pairZLinear a)) (fun y hy => ?_)
  rw [mem_disc, ← pairZ_sub_right]
  simpa only [neg_add_cancel] using ha.pairZ_high (mem_disc.mp hy)

theorem SoftZ.modulate (hf : SoftZ f) (a : X) :
    SoftZ (fun x => KC.phase (pairZ a x) • f x) := by
  obtain ⟨p, hp⟩ := exists_price a
  obtain ⟨_, h, h'⟩ := (hf.bands.and (eventually_ge_atTop (-p))).exists
  exact (h.modulate (hp.mono (neg_le.mpr h'))).softZ

end

/-! ## Uncertainty -/

section

omit [AddCommGroup W] [Module ℝ W] [RepsCart X W]

theorem PhaseBand.eventually_eq_zero [Reps A R] [Zero A] [Arcs A] {f : X → A}
    (hf : PhaseBand p q f) {x : X} (hx : ¬ Price (-p) x) :
    f =ᶠ[nhdsZ x] fun _ => 0 := by
  filter_upwards [eventually_high_nhdsZ (-p)] with y hy
  refine hf.eq_zero (fun hp => hx ?_)
  simpa only [sub_sub_cancel] using hp.sub hy.price

/-- Uncertainty: a nonzero packet cannot have negative total cost.

Otherwise we could start a line arc outside the support and enter the support,
contradicting analytic continuation. -/
theorem PhaseBand.uncertainty [ArcTheory] [Nontrivial X]
    [Reps A R] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : X → A} (hf : PhaseBand p q f) {x : X} (hn : f x ≠ 0) : 0 ≤ p + q := by
  by_contra! h
  -- Choose a direction of price exactly q.
  obtain ⟨v, hv⟩ : ∃ v : X, ExactPrice q v := by
    obtain ⟨w, hw⟩ := exists_ne (0 : X)
    obtain ⟨r, hw⟩ := exists_exact hw
    exact ⟨_, by simpa only [sub_add_cancel] using (ExactPrice.mon (q-r)).smul hw⟩
  obtain ⟨r, hr, hr'⟩ := exists_between (neg_pos.mpr h)
  have hl : r + q < -p := by linarith
  let y := x - mon r • v
  have hy : ¬ Price (-p) y := by
    intro he
    apply hl.not_ge
    apply ((ExactPrice.mon r).smul hv).price_iff.mp
    simpa only [y, sub_sub_cancel] using (hf.support x hn).sub he
  have e := ((hf.hol y).line hv.price).eqOn_of_eventuallyEq (.const _)
    ((limZ_line y v).tendsto.eventually (hf.eventually_eq_zero hy))
    (mem_delta.mpr ((Price.mon r).high hr))
  apply hn
  simpa only [y, sub_add_cancel] using e

end

/-! ## Integration -/

section

variable [IntegrationTheory]
variable [Reps A R] [Zero A] [Arcs A] {f : X → A}

theorem PhaseBand.integrableZ (hf : PhaseBand p q f) : IntegrableZ f volumeZ :=
  hf.lifts.integrable_volumeZ ⟨_, hf.support⟩

theorem SoftZ.integrableZ (hf : SoftZ f) : IntegrableZ f volumeZ :=
  let ⟨_, h⟩ := hf
  h.integrableZ

end

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f : X → A}

section

variable [IntegrationTheory]

theorem PhaseBand.price_volumeZ (hf : PhaseBand p q f) (hp : ∀ x, Price r (f x)) :
    Price (r - Nat.card (Cart.Index X) * p) (integralZ volumeZ f) := by
  rw [sub_eq_add_neg, ← mul_neg]
  exact ZoomCalc.price_volumeZ hf.lifts hp hf.support

variable [GenericTheory]

theorem PhaseBand.exists_price (hf : PhaseBand p q f) :
    ∃ r, ∀ x, Price r (f x) := by
  obtain ⟨s, hs, _, h⟩ := hf.integrableZ.support
  obtain ⟨r, hr⟩ := hs.exists_price_image (hf.lifts.restrict s)
  refine ⟨r, fun x => ?_⟩
  by_cases e : f x = 0
  · rw [e]
    exact .zero
  · exact hr x (h x (Set.mem_univ _) e)

theorem SoftZ.exists_price (hf : SoftZ f) :
    ∃ r, ∀ x, Price r (f x) :=
  let ⟨_, h⟩ := hf
  h.exists_price

variable {g : X × Y → A}

/-- Partial integration. -/
theorem PhaseBand.integralZ_right (hg : PhaseBand p q g) :
    PhaseBand p q (fun x => ∫ᶻ y, g (x, y)) where
  lifts := by
    apply LiftsOn.integralZ
    · exact hg.lifts.restrict _
    apply SupportZ.family
    rw [volumeZ_set, Set.univ_prod_univ]
    exact hg.integrableZ.support
  support x hn := by
    by_contra h
    have e (y) : g (x, y) = 0 := (hg.fix_snd y).eq_zero h
    exact hn (by simp only [e, integralZ_zero])
  hol x := hol_integralZ (fun y _ => (hg.fix_snd y).hol x)
    (fun z _ => (hg.fix_fst z).integrableZ)

theorem SoftZ.integralZ_right (hg : SoftZ g) : SoftZ (fun x => ∫ᶻ y, g (x, y)) :=
  let ⟨_, h⟩ := hg
  h.integralZ_right.softZ

theorem PhaseBand.integralZ_left (hg : PhaseBand p q g) :
    PhaseBand p q (fun y => ∫ᶻ x, g (x, y)) :=
  hg.swap.integralZ_right

theorem SoftZ.integralZ_left (hg : SoftZ g) :
    SoftZ (fun y => ∫ᶻ x, g (x, y)) :=
  hg.swap.integralZ_right

end

/-! ## Calculus -/

variable [ArcTheory]

section
omit [AddCommGroup W] [Module ℝ W] [RepsCart X W] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem PhaseBand.hasDifZ (hf : PhaseBand p q f) (x v : X) :
    HasDifZ f x v (difZ f x v) :=
  (hf.holAt x).hasDifZ v

theorem SoftZ.hasDifZ (hf : SoftZ f) (x v : X) :
    HasDifZ f x v (difZ f x v) :=
  (hf.holAt x).hasDifZ v

/-- Global difference estimate. -/
theorem PhaseBand.price_sub (hf : PhaseBand p q f)
    (hp : ∀ x, Price r (f x)) {x y} (hd : Price q' (x-y)) :
    Price (r+q'-q) (f x - f y) := by
  rcases le_or_gt q' q with h | h
  · exact ((hp x).sub (hp y)).mono (sub_le_iff_le_add.mpr (by gcongr))
  exact (hf.hol y).price_sub_disc (fun _ _ => hp _) (hd.high h) mem_disc_self hd

theorem PhaseBand.price_difZ (hf : PhaseBand p q f)
    (hp : ∀ x, Price r (f x)) {v} (hv : Price q' v) (x : X) :
    Price (r+q'-q) (difZ f x v) :=
  (hf.hol x).price_difZ_disc (fun _ _ => hp _) mem_disc_self hv

end

variable [IntegrationTheory] [GenericTheory]

private theorem PhaseBand.lifts_difZ_small (hf : PhaseBand p q f) {v : X} (hv : Price q v) :
    Lifts (fun x => difZ f x v) := by
  obtain ⟨_, hb⟩ := hf.exists_price
  apply LiftsOn.limit
  intro r
  obtain ⟨n, u, c, _, _, h⟩ := arc_interp_coeffZ (fun x => (hf.hol x).line hv)
    (fun _ _ => ⟨_, fun _ => hb _⟩) one_pos r 1
  simp only [coeffZ_one, difZ_line] at h
  refine ⟨_, ?_, fun x _ => (h x).sub_symm⟩
  exact .sum fun _ _ => .smul (.const _) (.post (.add .id (.const _)) hf.lifts)

/-- Stability under differentiation at no cost in phase space. -/
theorem PhaseBand.difZ (hf : PhaseBand p q f) (v : X) :
    PhaseBand p q (fun x => difZ f x v) where
  lifts := by
    obtain ⟨s, hs⟩ := ZoomCalc.exists_price v
    have hv := (Price.mon (q-s)).smul hs
    rw [sub_add_cancel] at hv
    refine ((LiftsOn.const (mon (q-s))⁻¹).smul (hf.lifts_difZ_small hv)).congr (fun x _ => ?_)
    dsimp only
    rw [(hf.holAt x).difZ_dir_smul, inv_smul_smul₀ (mon_pos _).ne']
  support x hn := by
    by_contra hx
    exact hn ((difZ_congr (hf.eventually_eq_zero hx) v).trans (difZ_const _ _ _))
  hol x := (hf.hol x).hol_difZ_const (.disc ..) v

theorem SoftZ.difZ (hf : SoftZ f) (v : X) :
    SoftZ (fun x => difZ f x v) :=
  let ⟨_, h⟩ := hf
  (h.difZ v).softZ

theorem PhaseBand.iterZ (hf : PhaseBand p q f) (n : ℕ) (v : Fin n → X) :
    PhaseBand p q (fun x => iterZ n f x v) := by
  induction n with
  | zero => simpa only [iterZ_zero] using hf
  | succ n ih =>
    simp only [iterZ_succ]
    exact (ih _).difZ _

theorem SoftZ.iterZ (hf : SoftZ f) (n : ℕ) (v : Fin n → X) :
    SoftZ (fun x => iterZ n f x v) :=
  let ⟨_, h⟩ := hf
  (h.iterZ n v).softZ

theorem PhaseBand.price_iterZ (hf : PhaseBand p q f) (hp : ∀ x, Price r (f x))
    (n : ℕ) {w : Fin n → ℝ} {v : Fin n → X} (hv : ∀ i, Price (w i) (v i)) :
    ∀ x, Price (r + ∑ i, (w i - q)) (ZoomCalc.iterZ n f x v) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    intro x
    rw [iterZ_succ, Fin.sum_univ_succ, add_comm (w 0 - q), ← add_assoc, ← add_sub_assoc]
    exact (hf.iterZ _ _).price_difZ (ih (fun _ => hv _)) (hv _) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
