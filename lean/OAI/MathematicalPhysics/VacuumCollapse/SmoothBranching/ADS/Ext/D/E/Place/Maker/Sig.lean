module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker.Stage

/-!
# Phase bills and their calibration

Algebra of signatures: pay carrier momentum, chirp, shear. These suffice to pay
phases (once two auxiliary accounts for constants and clock ticks have also
been handled). We also record here general facts about the bells, and estimates
on prepared packets, derived in particular from chirp accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide G.Head

variable [Request] [Design] [Forecast] [Zoom]

-- Speeds up simp's dot-product side conditions.

local instance : Nonempty Dot := ⟨.head⟩

open Atlas MvPolynomial
open scoped Matrix

/-! ## Signatures -/

section
omit [Request] [Design] [Forecast]

/-- Carrier momentum, merged chirp, shear coefficients. -/
abbrev Sig := KV 4 × Glass.XS K × KV 4

lemma eval_smul (x) (c : K) (p : Glass.XS K) :
    eval x (c • p) = c * eval x p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

/-- Phase at a point, ignoring extras and ticks. -/
def fee (τ : K) (q : KV 4) : Sig →ₗ[K] K where
  toFun s := s.1 ⬝ᵥ q + eval (Glass.xs q) s.2.1 + τ^13 * (s.2.2 ⬝ᵥ q)
  map_add' := by intros; simp [add_dotProduct]; ring
  map_smul' := by intros; simp [smul_dotProduct]; ring

/-- Axial charge. (Shear index 1 is always zero.) -/
def axial (τ : K) : Sig →ₗ[K] K where
  toFun s := (s.1 0 + τ^3 * s.1 1) / τ^13 + s.2.2 0
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

end

variable {m : Menu} {b : Book}

/-- Shear coefficients. -/
def shear (l : Line m) (x : Chit m K) :=
  ![x ⬝ᵥ l.shearA, 0, x ⬝ᵥ l.shearX, x ⬝ᵥ l.shearS]

def signet (τ ω : K) (l : Line m) : Chit m K →ₗ[K] Sig where
  toFun x := ((ω * (x ⬝ᵥ l.level)) • l.momentum,
    (ω * (x ⬝ᵥ l.level)) • l.chirp τ, shear l x)
  map_add' := by
    intro x y
    rw [add_dotProduct, mul_add, add_smul, add_smul]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k
    fin_cases k <;> simp [shear, add_dotProduct]
  map_smul' := by
    intro c x
    rw [smul_dotProduct, smul_eq_mul, mul_left_comm, mul_smul c, mul_smul c]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k
    fin_cases k <;> simp [shear, smul_dotProduct]

/-- One digit. -/
def key (τ ω : K) (l : Line m) (i : Index m) : Sig :=
  ((ω * l.level i) • l.momentum, (ω * l.level i) • l.chirp τ,
    ![l.shearA i, 0, l.shearX i, l.shearS i])

lemma signet_single (τ ω) (l : Line m) (i : Index m) :
    signet τ ω l (Pi.single i 1) = key τ ω l i := by
  simp [signet, key, shear]

lemma axial_key (τ ω) (l : Line m) (i : Index m) :
    axial τ (key τ ω l i) =
      ω * l.level i * (1 - τ^3 * l.vZ) / τ^13 + l.shearA i := by
  simp [axial, key, Line.momentum]
  ring

lemma shear_dot (l : Line m) (x : Chit m K) (q) :
    shear l x ⬝ᵥ q =
      (x ⬝ᵥ l.shearA) * q 0 + (x ⬝ᵥ l.shearX) * q 2 + (x ⬝ᵥ l.shearS) * q 3 := by
  rw [dotProduct, Fin.sum_univ_four]
  simp [shear]

lemma notes_eq (τ ω u : K) (l : Line m) (x : Chit m K) (q) :
    x ⬝ᵥ l.notes τ ω u q =
    ((x ⬝ᵥ l.extra) +
      (ω * (x ⬝ᵥ l.level)) * l.pattern τ q + τ^13 * (shear l x ⬝ᵥ q)) +
      u * (x ⬝ᵥ l.tick) := by
  rw [shear_dot]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Line.notes]
  ring

lemma notes_fee (τ ω) (l : Line m) (x : Chit m K) (q) :
    x ⬝ᵥ l.notes τ ω 0 q =
      (x ⬝ᵥ l.extra) + fee τ q (signet τ ω l x) := by
  rw [notes_eq]
  simp [Line.pattern, signet, fee, smul_dotProduct]
  ring

section
variable (a : Atlas b) (c : a.Cell)

/-- Signature for a slate. -/
def stamp : Slate b.page K →ₗ[K] Sig where
  toFun y := ∑ r, signet a.lamp.τ (a.freq r.node) (a.line c r) (y r)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

lemma stamp_single (r) (x : Chit b.page K) :
    stamp a c (Pi.single r x) = signet a.lamp.τ (a.freq r.node) (a.line c r) x := by
  simp [stamp, Pi.single_apply, apply_ite]

lemma momentum (y) : (stamp a c y).1 = a.base • a.blade c y := by
  simp [stamp, signet, blade, freq, weight, Finset.smul_sum, mul_smul, Prod.fst_sum]

lemma tel_fee (y q) :
    a.tel c y q = (∑ r, y r ⬝ᵥ (a.line c r).extra) +
      fee a.lamp.τ q (stamp a c y) := by
  simp [tel, notes_fee, stamp, Finset.sum_add_distrib]

lemma listen {y j} (hy : Slate.Owned y j) (ξ p) :
    a.theme c y ξ p = a.tel c y (a.unroll c j ξ p) + a.time c j ξ p * a.timer c y := by
  rw [theme, tel, timer, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [note, notes]
  by_cases hyr : y r = 0
  · simp [hyr]
  · rw [hy _ hyr, notes_eq, notes_eq, zero_mul, add_zero]

end

/-! ## The graver -/

section
omit [Request] [Design] [Forecast]

/-- Spatial derivative in the 2D screen. -/
def dpi (p : Glass.XS K) (q : KV 4) : KV 4 :=
  ![0, 0, eval (Glass.xs q) (pderiv 0 p), eval (Glass.xs q) (pderiv 1 p)]

lemma dif_xs (q v) (j) :
    HasDifZ (fun q => Glass.xs q j) q v (Glass.xs v j) := by
  have h : HasDifZ (fun x => x) q v v := HasDifZ.id
  fin_cases j
  · exact h.apply 2
  · exact h.apply 3

lemma dif_dpi (p) (q v) :
    HasDifZ (fun q => eval (Glass.xs q) p) q v (dpi p q ⬝ᵥ v) := by
  convert HasDifZ.mv_eval p (dif_xs q v) using 1
  simp [dpi, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Glass.xs]

lemma dif_mul {f : KV 4 → K} {q v d} (c : K) (hf : HasDifZ f q v d) :
    HasDifZ (fun q => c * f q) q v (c * d) := by
  simpa using (HasDifZ.const c).mul hf

lemma dif_dot (z q v : KV 4) :
    HasDifZ (fun q => z ⬝ᵥ q) q v (z ⬝ᵥ v) :=
  .sum (fun i _ => dif_mul _ (HasDifZ.id.apply i))

lemma slide_xs (t z q) : Glass.xs (slide t z q) = Glass.xs q := by
  simp [Glass.xs, slide2, slide3]

lemma slide_dot (v) (t z q) : v ⬝ᵥ slide t z q = v ⬝ᵥ q + v 0*t + v 1*z := by
  simp [dotProduct, Fin.sum_univ_four, slide0, slide1, slide2, slide3]
  ring

end

lemma graver_eq (a : Atlas b) (c r x q) :
    a.graver c r x q =
      (a.freq r.node * a.weight c r x) •
        ((a.line c r).momentum + dpi ((a.line c r).chirp a.lamp.τ) q) +
      a.lamp.τ^13 • shear (a.line c r) x := rfl

section
variable (a : Atlas b)

lemma gradient (c y q v) : difZ (a.tel c y) q v = a.bell c y q ⬝ᵥ v := by
  rw [bell, sum_dotProduct]
  refine HasDifZ.difZ (.sum (fun r _ => ?_))
  rw [graver_eq, add_dotProduct, smul_dotProduct, smul_dotProduct, add_dotProduct]
  simp only [notes_eq, Line.pattern, zero_mul, add_zero, weight, smul_eq_mul]
  refine .add ?_ (dif_mul _ (dif_dot _ q v))
  rw [← zero_add (_ * (_+_))]
  exact (HasDifZ.const _).add (dif_mul _ ((dif_dot _ q v).add (dif_dpi _ q v)))

lemma slide_bell (c y q t z) : a.bell c y (slide t z q) = a.bell c y q := by
  simp only [bell, graver_eq, dpi, slide_xs]

lemma slide_tel (c y q t z) :
    a.tel c y (slide t z q) = a.tel c y q + a.bell c y q 0 * t + a.bell c y q 1 * z := by
  simp only [tel, bell, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [notes_eq, notes_eq, graver_eq]
  have e (p) : dpi p q 0 = 0 ∧ dpi p q 1 = 0 := ⟨rfl, rfl⟩
  simp only [Line.pattern, slide_dot, slide_xs, weight, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, e, zero_mul, add_zero]
  ring

end

section
omit [Request] [Design] [Forecast]
variable {A : Type} [Arcs A] {U : Set A} {q : A → KV 4}

lemma hol_xs (h : Hol q U) (j) : Hol (fun a => Glass.xs (q a) j) U := by
  fin_cases j
  · exact h.apply 2
  · exact h.apply 3

lemma hol_dot {ι : Type} [Fintype ι] {x y : A → ι → K}
    (hx : Hol x U) (hy : Hol y U) : Hol (fun a => x a ⬝ᵥ y a) U :=
  .sum (fun i _ => (hx.apply i).mul (hy.apply i))

lemma hol4 {t z x s : A → K}
    (ht : Hol t U) (hz : Hol z U) (hx : Hol x U) (hs : Hol s U) :
    Hol (fun a => ![t a, z a, x a, s a]) U := by
  refine hol_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact ht
  · exact hz
  · exact hx
  · exact hs

lemma hol_dpi (h : Hol q U) (p) : Hol (fun a => dpi p (q a)) U :=
  hol4 (.const _) (.const _) (.mv_eval _ (hol_xs h)) (.mv_eval _ (hol_xs h))

end

section
variable {A : Type} [Arcs A] {U : Set A} {q : A → KV 4}

lemma hol_shear {x : A → Chit m K} (hx : Hol x U) (l) : Hol (fun a => shear l (x a)) U :=
  hol4 (hol_dot hx (.const _)) (.const _) (hol_dot hx (.const _)) (hol_dot hx (.const _))

variable (a : Atlas b) {y : A → Slate b.page K}

lemma hol_bell (c) (hy : Hol y U) (hq : Hol q U) :
    Hol (fun z => a.bell c (y z) (q z)) U := by
  simp only [bell, graver_eq]
  exact .sum (fun r _ =>
    (((Hol.const _).mul (hol_dot (hy.apply r) (.const _))).smul
      ((Hol.const _).add (hol_dpi hq _))).add
      ((Hol.const _).smul (hol_shear (hy.apply r) _)))

lemma hol_tel (c) (hy : Hol y U) (hq : Hol q U) :
    Hol (fun z => a.tel c (y z) (q z)) U := by
  simp only [tel, notes_eq, zero_mul, add_zero]
  refine .sum (fun r _ => ?_)
  refine .add (.add (hol_dot (hy.apply r) (.const _))
    (.mul (.mul (.const _) (hol_dot (hy.apply r) (.const _))) ?_))
    (.mul (.const _) (hol_dot (hol_shear (hy.apply r) _) hq))
  exact (hol_dot (.const _) hq).add (.mv_eval _ (hol_xs hq))

end

/-! ## Axial frequency -/

lemma frequency (a : Atlas b) (c ℓ) :
    (a.lensAt c).tc.frequency b.ann ℓ = ℓ * unit b * (a.lensAt c).C := rfl

lemma freq_mul (a : Atlas b) (c ℓ) :
    (a.lensAt c).tc.frequency b.ann ℓ = ℓ * (a.lensAt c).tc.frequency b.ann 1 := by
  rw [frequency, frequency, one_mul, mul_assoc]

lemma coin_eq (a : Atlas b) (c r x) :
    a.coin c r x =
      (a.freq r.node * a.weight c r x * (1 - a.lamp.τ^3*(a.line c r).vZ) / a.lamp.τ^13 +
      (x ⬝ᵥ (a.line c r).shearA)) / (a.lensAt c).tc.frequency b.ann 1 := by
  simp only [coin, weight, dotProduct, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coins]
  ring

variable [FrameTheory] {a : Atlas b} {i : Program b} {c : a.Cell}

namespace Stage
variable (h : Stage i a)
include h

lemma toll_eq (c y q) :
    (a.lensAt c).tc.frequency b.ann (a.toll c y) * a.lamp.τ^13 =
      a.bell c y q 0 + a.lamp.τ^3 * a.bell c y q 1 := by
  rw [freq_mul, toll, Finset.sum_mul, Finset.sum_mul]
  simp only [bell, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [coin_eq, div_mul_cancel₀ _ (h.frequency_ne c), add_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ h.clear.pos.ne')]
  simp [graver_eq, dpi, shear, Line.momentum]
  ring

lemma tel_tram (c y q z) :
    a.tel c y (a.tram c z q) = a.tel c y q + z * unit b * a.toll c y := by
  rw [tram, slide_tel]
  calc
    _ = _ + (a.bell c y q 0 + a.lamp.τ^3 * a.bell c y q 1) * (z / a.ax c) := by ring
    _ = _ := by
      rw [← h.toll_eq, frequency, ax]
      field_simp [(h.tariff.C c).low.ne_zero, h.clear.pos.ne']

lemma theme_step {y j} (hy : Slate.Owned y j) (ξ) {p} (hp : p ∈ a.window c) (t z) :
    a.theme c y ξ (slide t z p) =
      a.theme c y ξ p + t * a.timer c y + z * unit b * a.toll c y := by
  rw [listen a c hy, listen a c hy, h.meter.unroll _ _ hp, h.meter.time, h.tel_tram]
  ring

lemma hol_theme {y j} (hy : Slate.Owned y j) (c) :
    Hol (Function.uncurry (a.theme c y)) (Set.univ ×ˢ a.window c) := by
  unfold Function.uncurry
  simp only [listen a c hy]
  exact (hol_tel a c (.const _) (h.hol_unroll ..)).add ((h.hol_time ..).mul (.const _))

lemma currency_ne (c) : a.currency c ≠ 0 := by
  rw [currency, freq_mul]
  exact mul_ne_zero h.tariff.mz.ne_zero (h.frequency_ne _)

lemma currency_price (c) : Price (-b.i 0) (a.currency c) :=
  ((h.tariff.cash_price.mul (h.tariff.C c).price).mono (add_zero _).symm.le)

end Stage

lemma Visible.bells (h : Visible i a) : a.Bells where
  tel := h.tel LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
  bell := h.bell LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
  hol c := hol_tel a c Hol.id.fst Hol.id.snd
  hol_bell c := hol_bell a c Hol.id.fst Hol.id.snd
  gradient := gradient a
  slide_bell := slide_bell a
  slide_tel := slide_tel a
  toll := h.toll_eq

/-! ## Prepared rays -/

/-- Line conditions independent of the remaining turf. -/
structure Tuned (a : Atlas b) (c : a.Cell) (r : Ray b.page) (l : Line b.page) : Prop where
  x : Price 0 l.vX
  z : Price b.narrow l.vZ
  pilot : Price 0 l.pilot
  close (j) : Price (b.i 13) (l.level j - if j = (r.node.date, .head) then l.pilot else 0)
  shearA (j) : Price 0 (l.shearA j / b.boost r.node.date)
  shearX (j) : Price 0 (l.shearX j / b.boost r.node.date)
  visible (j) : ¬ r.Sees j →
    l.level j = 0 ∧ l.shearA j = 0 ∧ l.shearX j = 0 ∧ l.extra j = 0 ∧ l.tick j = 0
  curve {k} : 1 ≤ k → k ≤ height →
    (l.curve k).totalDegree ≤ Song.cap k ∧ ∀ v, Price (-b.i 10) ((l.curve k).coeff v)
  null (k) : k ≤ height → Song.eik (a.form c) l.vX l.vZ l.curve k = 0
  lattice (j) : IntK (axial a.lamp.τ (key a.lamp.τ (a.freq r.node) l j) / a.currency c)

section
omit [Request] [Design] [Forecast] [FrameTheory]

lemma price_dot {ι : Type} [Fintype ι] {x y : ι → K} {p q}
    (hx : Price p x) (hy : Price q y) : Price (p + q) (x ⬝ᵥ y) :=
  .sum (fun j _ => (hx.apply j).mul (hy.apply j))

lemma price4 {t z x s : K} {p} (ht : Price p t) (hz : Price p z)
    (hx : Price p x) (hs : Price p s) : Price p ![t,z,x,s] := by
  refine price_pi_iff.mpr (fun j => ?_)
  fin_cases j
  · exact ht
  · exact hz
  · exact hx
  · exact hs

lemma int_sum {ι : Type} [Fintype ι] {x : ι → K}
    (h : ∀ j, IntK (x j)) : IntK (∑ j, x j) :=
  Finset.sum_induction x _ (fun _ _ => IntK.add) .zero (fun j _ => h j)

end

variable {r : Ray b.page} {l : Line b.page}

namespace Tuned
variable (g : Tuned a c r l)
include g

lemma update (t) : Tuned (Maker.update a t) c r l := { g with }

lemma key_zero {j} (hj : ¬ r.Sees j) (τ ω) : key τ ω l j = 0 := by
  obtain ⟨e, f, k, _, _⟩ := g.visible j hj
  simp only [key, e, f, k, Line.shearS, mul_zero, sub_self, zero_smul]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  fin_cases i <;> rfl

lemma z_bound : Price 0 l.vZ := g.z.mono narrow_pos.le

lemma cost : Price 0 l.cost := by
  rw [Line.cost]
  zprice [g.x, g.z_bound]

lemma momentum : Price 0 l.momentum := price4 .one g.z_bound.neg g.x.neg g.cost

lemma level : Price 0 l.level := by
  refine price_pi_iff.mpr (fun j => ?_)
  have e := (g.close j).mono (i_pos _).le
  split at e
  · simpa using e.add g.pilot
  · simpa using e

lemma shearS (j) : Price 0 (l.shearS j / b.boost r.node.date) := by
  rw [Line.shearS, sub_div, mul_div_assoc, mul_div_assoc]
  zprice [g.cost, g.shearA j, g.shearX j, g.x]

omit g [FrameTheory] in
lemma sheared {d} {f : Chit b.page K}
    (hf : ∀ j, Price 0 (f j / b.boost d)) : Price (-b.i 19) f := by
  obtain ⟨hp, hl⟩ := boost d
  refine price_pi_iff.mpr (fun j => ?_)
  rw [← div_mul_cancel₀ (f j) hl.ne_zero]
  simpa only [zero_add] using (hf j).mul hp

lemma shear {x : Chit b.page K} (hx : Price (-b.i 4) x) :
    Price (-b.i 21) (Maker.shear l x) := by
  apply Price.mono (price4 (price_dot hx (sheared g.shearA)) .zero
    (price_dot hx (sheared g.shearX)) (price_dot hx (sheared g.shearS)))
  eprice [b.yr.pos]

lemma boost {x : Chit b.page K} (hx : Price (-b.i 4) x) :
    Price (-b.i 21) (b.boost r.node.date * (x ⬝ᵥ l.level)) :=
  ((Maker.boost _).1.mul (price_dot hx g.level)).mono (by eprice [b.yr.pos])

end Tuned

lemma Tuned.ready (g : Tuned a c r (a.line c r)) : a.ReadyLine c r :=
  { g with }

lemma Tuned.int_coin (g : Tuned a c r (a.line c r)) {x} (hx : ∀ j, IntK (x j)) :
    IntK (a.coin c r x / b.mz) := by
  rw [coin, dotProduct, Finset.sum_div]
  refine int_sum fun j => ?_
  rw [mul_div_assoc]
  refine (hx j).mul ?_
  have hg := g.lattice j
  rw [axial_key, currency, freq_mul] at hg
  simp only [coins]
  rw [div_div, mul_comm _ b.mz]
  exact hg

/-! ## The cometric jet -/

abbrev cometric (a : Atlas b) (c : a.Cell) (q) :=
  ((a.lensAt c).metric b.ann a.lamp q)⁻¹

omit [Request] [Design] [Forecast] [Zoom] [FrameTheory] in
lemma degree_map_le {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le (fun v hv => le_totalDegree ?_)
  rw [mem_support_iff, coeff_map] at hv
  rw [mem_support_iff]
  intro e
  exact hv (by rw [e, map_zero])

omit [Request] [Design] [Forecast] [Zoom] [FrameTheory] in
lemma map_plane {R S : Type} [Ring R] [Ring S] (f : R →+* S) (u v) :
    f (Glass.plane u v) = Glass.plane u v := by
  fin_cases u <;> fin_cases v <;> simp [Glass.plane]

lemma flat (a : Atlas b) (c) : a.form c 0 = Glass.plane := by
  funext u v
  rw [form, Matrix.of_apply, Glass.Pattern.specialize, Glass.Pattern.flat]
  exact map_plane ..

lemma form_degree (a : Atlas b) (c k u v) :
    (a.form c k u v).totalDegree ≤ 100*k :=
  (degree_map_le _ _).trans (FrameTheory.copattern.degree ..)

namespace Stage
variable (h : Stage i a)
include h

lemma lift_form (k u v x) : Lifts (fun c => (a.form c k u v).coeff x) := by
  simp only [form, Matrix.of_apply, Glass.Pattern.specialize, coeff_map]
  exact .mv_aeval _ h.germ

lemma coeff (c k u v) (hk : k ≤ height) (x) :
    Price (-b.i 2) ((a.form c k u v).coeff x) := by
  apply ((h.array.cofits _ (h.eye c)).coeff k u v x).mono
  have hk' : (k : ℝ) ≤ height := by exact_mod_cast hk
  rw [h.ready.width, Book.fare]
  unfold height at hk'
  push_cast at hk'
  eprice [b.yr.pos, hk']

lemma error (c) (k : ℕ) {q} (hq : q ∈ Glass.patch) (u v) :
    Price ((k:ℝ) * (0.19*b.d)) (cometric a c q u v -
      ∑ j ∈ Finset.range k, a.lamp.τ^j * eval (Glass.xs q) (a.form c j u v)) := by
  apply ((h.array.cofits _ (h.eye c)).error k hq u v).mono
  exact mul_le_mul_of_nonneg_left
    (by linarith only [small h.ready, w_pos h.ready]) (by positivity)

lemma inverse (c) {q} (hq : q ∈ Glass.patch) : Price 0 (cometric a c q) := by
  refine price_matrix_iff.mpr (fun u v => ?_)
  simpa using h.error c 0 hq u v

end Stage

/-! ## Chirp calibration -/

section
omit [FrameTheory]

def nib (τ : K) (l : Line m) (q : KV 4) : KV 4 := l.momentum + dpi (l.chirp τ) q

lemma nib0 (τ) (l : Line m) (q) : nib τ l q 0 = l.momentum 0 := add_zero _

lemma mom (l : Line m) : Song.mom l.vX l.vZ = l.momentum := by
  rw [Song.mom, Line.momentum, Line.cost, map_div₀, map_ofNat, map_one]
  rw [add_comm (l.vX^2), one_div, inv_mul_eq_div]

lemma total (τ) (l : Line m) : Song.total height τ l.curve = l.chirp τ := by
  symm
  refine Finset.sum_bij' (fun j _ => j+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega

lemma cov (τ) (l : Line m) (q) :
    Song.cov height τ l.vX l.vZ l.curve (Glass.xs q) = nib τ l q := by
  rw [Song.cov, mom, total, nib]
  congr 1
  funext j
  fin_cases j <;> simp [Song.grad, dpi]

end

namespace Tuned
variable {q : KV 4} (g : Tuned a c r l) (h : Stage i a)
include g h

lemma audible (hq : q ∈ Glass.patch) :
    Song.Audible height (a.form c) l.vX l.vZ l.curve b.d a.lamp.τ (Glass.xs q)
      (cometric a c q) where
  nonneg := d_pos.le
  scale := h.clear.price.price
  at_point := price_pi_iff.mpr fun j => by
    fin_cases j
    · exact hq.1
    · exact hq.2
  null := g.null _
  x_bound := g.x.mono (by eprice [b.yr.pos])
  z_bound := g.z.mono (by eprice [b.yr.pos])
  bound hk hk' x := ((g.curve hk hk').2 x).mono (by eprice [b.yr.pos])
  coeff_g hk u v x := (h.coeff c _ u v hk x).mono (by eprice [b.yr.pos])
  error u v := by
    simpa only [Nat.cast_add, Nat.cast_one] using h.error c (height+1) hq u v

variable [Chirp]

lemma near (hq : q ∈ Glass.patch) : Price (0.19*b.d) (nib a.lamp.τ l q - l.momentum) := by
  simpa only [cov, mom] using (Chirp.evaluate (g.audible h hq)).near

lemma nib_bound (hq : q ∈ Glass.patch) : Price 0 (nib a.lamp.τ l q) := by
  simpa using ((g.near h hq).mono (by eprice [b.yr.pos])).add g.momentum

lemma defect (hq : q ∈ Glass.patch) :
    Price (((height:ℝ)+1)*(0.16*b.d))
      (nib a.lamp.τ l q ⬝ᵥ (cometric a c q *ᵥ nib a.lamp.τ l q)) := by
  simpa only [cov] using (Chirp.evaluate (g.audible h hq)).defect

end Tuned

omit [FrameTheory] in
lemma square {B w s : K} {n z : KV 4} {G : KMat 4 4}
    (hB : ExactPrice (-(Rung.freq * b.d)) B)
    (hs : Price ((13:ℕ)*(b.d/5)) s) (hw : Price (-b.i 21) w) (hz : Price (-b.i 21) z)
    (hn : Price 0 n) (hG : Price 0 G)
    (he : Price (((height:ℝ)+1)*(0.16*b.d)) (n ⬝ᵥ (G *ᵥ n))) :
    let k := (B*w) • n + s • z
    Price (0.1*b.d) ((k ⬝ᵥ (G *ᵥ k)) / B) := by
  intro k
  have e : (k ⬝ᵥ (G *ᵥ k))/B =
      B*w*w*(n ⬝ᵥ (G *ᵥ n)) +
      s*w*(n ⬝ᵥ (G *ᵥ z)) + s*w*(z ⬝ᵥ (G *ᵥ n)) +
      (s*s/B)*(z ⬝ᵥ (G *ᵥ z)) := by
    simp only [k, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [hB.low.ne_zero]
    ring
  rw [e]
  refine Price.add (Price.add (Price.add ?_ ?_) ?_) ?_
  · apply (((hB.price.mul hw).mul hw).mul he).mono
    have hF : 0 ≤ Rung.freq * b.d := mul_nonneg (by positivity) d_pos.le
    have hj : b.i 21 ≤ b.d/100 := by eprice [b.yr.pos]
    unfold height
    push_cast
    linarith only [hF, hj, d_pos (b := b)]
  · exact ((hs.mul hw).mul (price_dot hn (hG.mulVec hz))).mono (by eprice [b.yr.pos])
  · exact ((hs.mul hw).mul (price_dot hz (hG.mulVec hn))).mono (by eprice [b.yr.pos])
  · exact (((hs.mul hs).div hB.low).mul (price_dot hz (hG.mulVec hz))).mono
      (by eprice [b.yr.pos])

omit [FrameTheory] in
lemma graver_nib (a : Atlas b) (c r x q) :
    a.graver c r x q =
    (a.base * (b.boost r.node.date * a.weight c r x)) • nib a.lamp.τ (a.line c r) q +
    a.lamp.τ^13 • shear (a.line c r) x := by
  rw [← mul_assoc]
  rfl

/-- Calibration to a blade. -/
structure Matches (a : Atlas b) (k p : KV 4) : Prop where
  bound : Price (-b.i 21) p
  error : Price (0.1*b.d) (a.base⁻¹ • k - p)
  longitude : Price (0.9*Rung.freq*b.d) (k 0/a.base - p 0)

section
omit [FrameTheory]

lemma Matches.zero (a : Atlas b) : Matches a 0 0 :=
  ⟨.zero, by rw [smul_zero, sub_self]; exact .zero,
    by rw [Pi.zero_apply, zero_div, sub_self]; exact .zero⟩

lemma Matches.sum {ι : Type} [Fintype ι] {k p : ι → KV 4}
    (h : ∀ j, Matches a (k j) (p j)) :
    Matches a (∑ j, k j) (∑ j, p j) where
  bound := .sum (fun j _ => (h j).bound)
  error := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact .sum (fun j _ => (h j).error)
  longitude := by
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact .sum (fun j _ => (h j).longitude)

lemma compare {w s : K} {n m z : KV 4}
    (hB : ExactPrice (-(Rung.freq * b.d)) a.base)
    (hs : Price ((13:ℕ)*(b.d/5)) s) (hw : Price (-b.i 21) w) (hz : Price (-b.i 21) z)
    (hm : Price 0 m) (hn : Price (0.19*b.d) (n - m)) (he : n 0 = m 0) :
    Matches a ((a.base*w) • n + s • z) (w • m) where
  bound := (hw.smul hm).mono (add_zero _).symm.le
  error := by
    rw [smul_add, ← mul_smul, ← mul_smul, inv_mul_cancel_left₀ hB.low.ne_zero,
      add_sub_right_comm, ← smul_sub]
    exact Price.add ((hw.smul hn).mono (by
      have hj : b.i 21 ≤ b.d/100 := by eprice [b.yr.pos]
      linarith only [hj, d_pos (b := b)]))
      (((hB.inv.price.mul hs).smul hz).mono (by eprice [b.yr.pos]))
  longitude := by
    simp only [Pi.add_apply, Pi.smul_apply, he, smul_eq_mul]
    convert ((hs.mul (hz.apply 0)).div hB.low).mono
      (show 0.9*Rung.freq*b.d ≤ _ from by eprice [b.yr.pos]) using 1
    field_simp [hB.low.ne_zero]
    ring

end

namespace Tuned
variable [Chirp] (h : Stage i a) (g : Tuned a c r (a.line c r))
  {x : Chit b.page K} (hx : Price (-b.i 4) x) {q} (hq : q ∈ Glass.patch)
include h g hx hq

lemma calibrated : Matches a (a.graver c r x q)
    ((b.boost r.node.date * a.weight c r x) • (a.line c r).momentum) := by
  rw [graver_nib]
  exact compare h.tariff.base (h.clear.price.price.pow _) (g.boost hx) (g.shear hx)
    g.momentum (g.near h hq) (nib0 ..)

lemma residual :
    Price (0.1*b.d)
      ((a.graver c r x q ⬝ᵥ (cometric a c q *ᵥ a.graver c r x q)) / a.base) := by
  rw [graver_nib]
  exact square h.tariff.base (h.clear.price.price.pow _) (g.boost hx) (g.shear hx)
    (g.nib_bound h hq) (h.inverse c hq) (g.defect h hq)

end Tuned

omit [Request] [Design] [Forecast] [FrameTheory] in
lemma patch_zero : (0 : KV 4) ∈ Glass.patch := ⟨.zero, .zero⟩

omit [FrameTheory] in
lemma graver_zero (a : Atlas b) (c r q) : a.graver c r 0 q = 0 := by
  have e : shear (a.line c r) 0 = 0 := by
    simp [shear]
  simp [graver_eq, e, weight]

/-- Bell guarantees follow once we also calibrate timers. -/
lemma Stage.receipt [Chirp] (h : Stage i a) (j)
    (rays : ∀ r : Ray b.page, r.node.job = j → Tuned a c r (a.line c r))
    (timers : ∀ {y}, Slate.Owned y j →
      ((∀ r k, IntK (y r k)) → IntK (a.timer c y / b.timeUnit)) ∧
      (Price (-b.i 4) y → Price (-(0.01*Rung.freq*b.d)) (a.timer c y))) :
    a.Receipt c j where
  ticket {y} hy := by
    refine ⟨listen a c hy, h.theme_step hy, fun hg => ?_, (timers hy).1⟩
    rw [toll, Finset.sum_div]
    refine int_sum (fun r => ?_)
    by_cases e : y r = 0
    · simp [e, coin, IntK.zero]
    · exact (rays r (hy r e)).int_coin (hg r)
  clear {y} hy hp := by
    have cal : ∀ {q}, q ∈ Glass.patch → Matches a (a.bell c y q) (a.blade c y) := by
      intro q hq
      refine Matches.sum fun r => ?_
      by_cases e : y r = 0
      · simpa [e, graver_zero, weight] using Matches.zero a
      · exact (rays r (hy r e)).calibrated h (hp.apply r) hq
    exact ⟨(cal patch_zero).bound, fun hq => (cal hq).error,
      fun hq => (cal hq).longitude, (timers hy).2 hp⟩
  eik he _ hx q hq := (rays _ he).residual h hx hq

/-! ## Rewards

We need to make a number of payments. We describe here what will be
needed of our approximations to the loans (`Reward`). This interface
separates:

* Construction of the rewards by Taylor approximation;
* Exact payment of the rewards by the ray phases;
* Extraction of consequences for the actual transaction accuracy
  (done here).
-/

/-- A target phase in Penrose variables and cover time. -/
structure Reward (m : Menu) where
  sig : Slate m K →ₗ[K] Sig
  extra : Slate m K →ₗ[K] K
  tick : Slate m K →ₗ[K] K

/-- Price to allow even on a large but still relevant slate. -/
abbrev budget (b : Book) := -(0.01*Rung.freq*b.d)

/-- Accuracy and other requirements on one approximation (a phase to be
paid), for one slate y.

It has no shear. Its momentum and its polynomial on X,s are low-budget,
and so is its clock tick. Its difference from the loan is both axial/time
invariant and tiny. -/
structure Bounty (a : Atlas b) (c : a.Cell) (q : Sig) (extra tick : K)
    (loan : KV 4 → K) (small integral : Prop) : Prop where
  shear : q.2.2 = 0
  degree : q.2.1.totalDegree ≤ Song.cap Rung.freq
  mom : small → Price (budget b) q.1
  poly : small → ∀ v, Price (budget b) (q.2.1.coeff v)
  time : small → Price (budget b) tick
  lattice : integral → IntK (axial a.lamp.τ q / a.currency c)
  timer : integral → IntK (tick / b.timeUnit)
  hol : Hol loan (a.window c)
  tracks : ∃ f : (Fin 2 → K) → K, ∀ z ∈ Glass.patch,
    (∀ u, extra + u*tick + fee a.lamp.τ z q - loan (a.send c u z) = f (Glass.xs z)) ∧
    (small → Price (0.1*b.d) (f (Glass.xs z)))

/-- Valid reward schedule for one job, tied to the copy claims. -/
structure Promised (i : Program b) (a : Atlas b) (c : a.Cell) (j : Job b.page)
    (d : Reward b.page) : Prop where
  bounty (y) : Bounty a c (d.sig y) (d.extra y) (d.tick y) (loan i.s j y)
    (Price (-b.i 4) y) (∀ r k, IntK (y r k))
  vanish (y) : j.copy y = 0 → d.sig y = 0 ∧ d.extra y = 0 ∧ d.tick y = 0

abbrev Rewards (a : Atlas b) := a.Cell → Job b.page → Reward b.page

/-- Promise schedule for all cells and jobs. -/
structure Promises (i : Program b) (a : Atlas b) (R : Rewards a) : Prop where
  promised {c j} : a.works c j → Promised i a c j (R c j)
  mom (j y) : Lifts fun c => ((R c j).sig y).1
  poly (j y v) : Lifts fun c => ((R c j).sig y).2.1.coeff v
  extra (j y) : Lifts fun c => (R c j).extra y
  tick (j y) : Lifts fun c => (R c j).tick y

section
omit [FrameTheory]
variable {d : Reward b.page} {j : Job b.page}

lemma Promised.update (g : Promised i a c j d) (t) :
    Promised i (Maker.update a t) c j d :=
  ⟨fun y => { g.bounty y with }, g.vanish⟩

lemma Promises.update {R} (h : Promises i a R) (t) : Promises i (Maker.update a t) R :=
  ⟨fun g => (h.promised g).update _, h.mom, h.poly, h.extra, h.tick⟩

lemma copy_zero {y : Slate m K} (hy : tap y = 0) (job : Job m) : job.copy y = 0 := by
  cases job <;> simp [Job.copy, Slate.cut, hy]

abbrev chip (k : Index m) : Chit m K := Pi.single k 1

abbrev bit (s : Ray m) (k : Index m) : Slate m K := Pi.single s (chip k)

lemma cap_chip (s : Ray m) (k : Index m) :
    s.cap (chip k) = if s.Sees k then chip k else 0 := by
  funext i
  by_cases e : i = k
  · subst i; split <;> simp [Ray.cap_at, *]
  · split <;> simp [Ray.cap_at, chip, e]

variable [Wire]

lemma tap_bit {s : Ray m} {k} (h : ¬ s.Sees k) : tap (bit s k) = 0 := by
  rw [← Wire.law.tap_ok.cap]
  have e : (fun u : Ray m => u.cap (bit s k u)) = 0 := by
    funext u
    by_cases g : u = s <;> simp [bit, g, cap_chip, h]
  rw [e, map_zero]

lemma Promised.none (g : Promised i a c j d) (y) :
    d.sig (rect y) = 0 ∧ d.extra (rect y) = 0 ∧ d.tick (rect y) = 0 :=
  g.vanish _ (copy_zero (Wire.law.tap_rect _) _)

lemma Promised.dark (g : Promised i a c j d) {k} (hd : ¬ r.Sees k) :
    d.extra (bit r k) = 0 ∧ d.tick (bit r k) = 0 :=
  (g.vanish _ (copy_zero (tap_bit hd) _)).2

omit [Wire] in
def prices (m : Menu) (p : ℝ) : Fund m := fun _ => {
  carrier := {x | Price p x}
  zero_mem' := (Price.zero : Price p (0:K))
  add_mem' := fun {x _} => Price.add (p := p) (a := x)
  neg_mem' := fun {x} h => Price.neg (show Price p x from h)
}

lemma price_cut {p} {y : Slate m K} (hy : Price p y) (t) : Price p (Slate.cut t y) :=
  price_pi_iff.mpr (Wire.law.funded_cut (F := prices m p) (y := y)
    (fun r k => (hy.apply r).apply k) t)

lemma price_cash {p} {y : Slate m K} (hy : Price p y) : Price p (Slate.cash y) :=
  Price.sum (fun a _ => Wire.law.funded_tap (F := prices m p) (y := y)
    (fun r k => (hy.apply r).apply k) a (a.node.date, .cash))

lemma int_cut {y : Slate m K} (hy : ∀ r k, IntK (y r k)) (t k) : IntK (Slate.cut t y k) :=
  Wire.law.funded_cut (F := Fund.integral m) hy t k

end

/-! ## Local payments -/

/-- Shear fee for a cash digit. -/
def copper (a : Atlas b) (c : a.Cell) : Sig := (0, 0, ![a.currency c, 0, 0, 0])

/-- Signature owed on an invoice. -/
def due (a : Atlas b) (c : a.Cell) (d : Reward b.page) : Slate b.page K →ₗ[K] Sig :=
  d.sig + Slate.cash.smulRight (copper a c)

/-- One leg covers the constant and tick extras assigned to it.
Unlike the other debts these can be assigned leg-by-leg by the billing
projection. -/
structure Credit (a : Atlas b) (c : a.Cell) (d : Reward b.page)
    (r : Ray b.page) (l : Line b.page) : Prop extends Tuned a c r l where
  extra (k) : l.extra k = d.extra (bit r k)
  tick (k) : l.tick k = d.tick (bit r k)

abbrev strike (a : Atlas b) (r : Ray b.page) (l : Line b.page) :=
  key a.lamp.τ (a.freq r.node) l

/-- Payment to the older ray. -/
def carry (a : Atlas b) (p : Ray b.page → Line b.page) (e : Ask b.page) (k : Index b.page) : Sig :=
  e.copy?.elim 0 (fun r => strike a r (p r) k)

/-- Core local accounting identity. The signs of the chirps and the axial
roundings matter! Stated as a positive payment, including any possible
carry to the older ray. -/
def Bond (a : Atlas b) (c : a.Cell) (d : Reward b.page)
    (p : Ray b.page → Line b.page) {n : Node b.page} (L : Bazaar.Lines n) : Prop :=
  ∀ k e, dims.bill (fun u => strike a (n.ray u) (L u) k) e =
    due a c d ((n.ask e).invoice (chip k)) + carry a p (n.ask e) k

/-- Exact local accounting in a job. -/
structure Settled (i : Program b) (a : Atlas b) (c : a.Cell) (j : Job b.page)
    (d : Reward b.page) : Prop extends Promised i a c j d where
  credit (r : Ray b.page) : r.node.job = j → Credit a c d r (a.line c r)
  bond (n : Node b.page) : n.job = j → Bond a c d (a.line c) (a.lines c n)

variable {j : Job b.page} {d : Reward b.page} {y : Slate b.page K}

section
omit [FrameTheory]

lemma due_eq (d) (y) : due a c d y = d.sig y + Slate.cash y • copper a c := rfl

omit [Zoom] in
lemma prev_job {n : Node m} {u} (hu : n.prev? = some u) : u.1.node.job = n.job := by
  cases n using Node.cases <;> cases hu; rfl

omit [Zoom] in
lemma copied {e : Ask m} {s} (hs : e.copy? = some s) :
    ∃ u, e.node.prev? = some u ∧ u.1 = s := by
  rw [Ask.copy?] at hs
  split at hs
  · exact Option.map_eq_some_iff.mp hs
  · contradiction

lemma carry_congr {p p'} {e : Ask b.page}
    (h : ∀ u, e.node.prev? = some u → p u.1 = p' u.1) (k) :
    carry a p e k = carry a p' e k := by
  unfold carry
  cases hs : e.copy?
  · rfl
  · obtain ⟨u, hu, rfl⟩ := copied hs
    exact congrArg (fun w => strike a u.1 w k) (h _ hu)

lemma Bond.change {p p'} {n : Node b.page} {L : Bazaar.Lines n}
    (g : Bond a c d p L) (h : ∀ u, n.prev? = some u → p u.1 = p' u.1) :
    Bond a c d p' L := by
  intro k e
  rw [g]
  congr 1
  exact carry_congr h k

lemma chit_expand (x : Chit m K) : ∑ k, x k • chip k = x := by
  funext u
  simp [chip, Finset.sum_apply, Pi.single_apply]

lemma slate_expand (y : Slate m K) : ∑ r, ∑ k, y r k • bit r k = y := by
  funext s
  simp [bit, Finset.sum_apply, Pi.single_apply, chit_expand]

lemma slate_sum (hy : Slate.Owned y j)
    (f : Slate b.page K →ₗ[K] K) (x : Ray b.page → Chit b.page K)
    (hx : ∀ r : Ray b.page, r.node.job = j → ∀ k, x r k = f (bit r k)) :
    ∑ r, y r ⬝ᵥ x r = f y := by
  conv_rhs => rw [← slate_expand y]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases hr : y r = 0
  · simp [hr]
  · exact Finset.sum_congr rfl (fun k _ => by rw [hx r (hy r hr)])

end

lemma Credit.update (g : Credit a c d r l) (t) : Credit (Maker.update a t) c d r l :=
  ⟨g.toTuned.update _, g.extra, g.tick⟩

lemma Tuned.put (g : Tuned a c r (a.line c r)) (k) :
    stamp a c (r.put (chip k)) = strike a r (a.line c r) k := by
  change stamp a c (Pi.single r (r.cap (chip k))) = _
  rw [stamp_single, cap_chip]
  split
  · exact signet_single ..
  · next h => rw [map_zero]; exact (g.key_zero h ..).symm

namespace Settled
variable (g : Settled i a c j d)
include g

lemma ray (r) (e : r.node.job = j) : Tuned a c r (a.line c r) :=
  (g.credit r e).toTuned

lemma extra (hy : Slate.Owned y j) :
    (∑ r, y r ⬝ᵥ (a.line c r).extra) = d.extra y :=
  slate_sum hy _ _ (fun r e => (g.credit r e).extra)

lemma timer (hy : Slate.Owned y j) : a.timer c y = d.tick y :=
  slate_sum hy _ _ (fun r e => (g.credit r e).tick)

lemma receipt [Chirp] (h : Stage i a) : a.Receipt c j :=
  h.receipt _ g.ray (fun {y} hy => by
    rw [g.timer hy]
    exact ⟨(g.bounty y).timer, (g.bounty y).time⟩)

lemma carry_chip {e : Ask b.page} (he : e.node.job = j) (k) :
    stamp a c (e.carry (chip k)) = carry a (a.line c) e k := by
  unfold carry Ask.carry
  cases h : e.copy?
  · exact map_zero _
  · obtain ⟨u, hu, rfl⟩ := copied h
    exact (g.ray _ ((prev_job hu).trans he)).put k

lemma invoice_chip {e : Ask b.page} (he : e.node.job = j) (k) :
    stamp a c (e.invoice (chip k)) = due a c d (e.invoice (chip k)) := by
  conv_lhs => rw [Ask.invoice_eq, map_sub, map_sum, g.carry_chip he]
  rw [sub_eq_iff_eq_add]
  refine Eq.trans ?_ (g.bond e.node he k e.edge)
  exact Finset.sum_congr rfl (fun p _ => (g.ray (e.hit p) he).put k)

lemma invoice {e : Ask b.page} (he : e.node.job = j) (x) :
    stamp a c (e.invoice x) = due a c d (e.invoice x) := by
  rw [← chit_expand x]
  simp only [map_sum, Ask.invoice_smul, map_smul, g.invoice_chip he]

variable [Wire]

lemma due_none (y) : due a c d (rect y) = 0 := by
  rw [due_eq, (g.none y).1]
  simp [Slate.cash, Wire.law.tap_rect]

lemma balance (hy : Slate.Owned y j) :
    stamp a c y - stamp a c (rect y) = due a c d y := by
  conv_rhs => rw [← sub_zero (due a c d y), ← g.due_none y]
  rw [← map_sub, ← map_sub, rect_eq, sub_sub_cancel, pay_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases he : tap y e = 0
  · rw [he, map_zero, map_zero, map_zero]
  · exact g.invoice (Wire.law.owned_tap hy _ he) _

lemma blade (hy : Slate.Owned y j) :
    a.base • (a.blade c y - a.blade c (rect y)) = (d.sig y).1 := by
  have e := congrArg Prod.fst (g.balance hy)
  rw [smul_sub, ← momentum, ← momentum]
  simpa [due_eq, copper] using e

lemma remnant (h : Stage i a) (hy : Slate.Owned y j) (hp : Price (-b.i 4) y) :
    Price (0.5*Rung.freq*b.d) (a.blade c y - a.blade c (rect y)) := by
  rw [← inv_smul_smul₀ h.tariff.base.low.ne_zero (a.blade c y - _), g.blade hy]
  apply (h.tariff.base.inv.price.smul ((g.bounty y).mom hp)).mono
  unfold budget
  eprice [b.yr.pos]

lemma timer_rect (hy : Slate.Owned y j) : a.timer c (rect y) = 0 :=
  (g.timer (Wire.law.owned_rect hy)).trans (g.none y).2.2

lemma phases (hy : Slate.Owned y j) (ξ p) :
    a.theme c y ξ p - a.theme c (rect y) ξ p =
      d.extra y + a.time c j ξ p * d.tick y +
      fee a.lamp.τ (a.unroll c j ξ p) (d.sig y) +
      Slate.cash y * b.mz * unit b * (a.ax c * a.unroll c j ξ p 0) := by
  have hr := Wire.law.owned_rect hy
  rw [listen a c hy, listen a c hr, g.timer_rect hy, g.timer hy, mul_zero, add_zero,
    tel_fee, tel_fee, g.extra hy, g.extra hr, (g.none y).2.1, zero_add]
  rw [add_right_comm, add_sub_assoc, ← map_sub, g.balance hy, due_eq,
    map_add, map_smul, ← add_assoc]
  congr 1
  simp [fee, copper, dotProduct, Fin.sum_univ_four, currency, frequency, ax]
  ring

lemma copy_free (hy : Slate.Owned y j) (he : Slate.copy y = 0) (ξ p) :
    a.theme c y ξ p =
      a.theme c (rect y) ξ p + a.bar c j (b.mz * Slate.cash y) ξ p := by
  rw [Wire.law.copy_owned hy] at he
  obtain ⟨s, e, t⟩ := g.vanish y he
  rw [← sub_eq_iff_eq_add', g.phases hy, s, e, t, map_zero, bar, frequency, ax]
  ring

lemma change (h : Stage i a) (hy : Slate.Owned y j) : a.Change i.s c j y := by
  obtain ⟨f, hf⟩ := (g.bounty y).tracks
  have tip_eq (ξ) {p} (hp : p ∈ a.window c) :
      a.tip i.s c j y ξ p =
        f (Glass.xs (a.unroll c j ξ p)) -
          Slate.cash y * (b.mz * unit b) * (p 1 - a.ax c * a.unroll c j ξ p 0) := by
    have m := h.readout j ξ hp
    rw [tip, g.phases hy, ← (hf _ m.patch).1 (a.time c j ξ p), m.send]
    ring
  refine ⟨g.timer_rect hy, g.copy_free hy, ?_, ?_, ?_⟩
  · exact (((h.hol_theme hy c).sub (h.hol_theme (Wire.law.owned_rect hy) c)).sub
      ((Hol.const _).mul (Hol.id.snd.apply 1))).sub
      ((g.bounty y).hol.comp Hol.id.snd (fun _ hp => hp.2))
  · intro ξ p hp t z
    rw [tip_eq ξ hp, tip_eq ξ (slide_window hp _ _), h.meter.unroll _ _ hp,
      tram, slide_xs, slide0, slide1, mul_add, mul_div_cancel₀ _ (h.tariff.ax c).low.ne_zero,
      add_sub_add_right_eq_sub]
  · intro small ξ hx p hp
    have m := h.readout j ξ hp
    rw [tip_eq ξ hp]
    refine ((hf _ m.patch).2 small).sub ?_
    apply (((price_cash small).mul h.tariff.cash_price).mul (m.drift (m.vert hx)).2).mono
    have e : b.i 4 ≤ b.d/100 := by eprice [b.yr.pos]
    have e' : b.i 0 ≤ b.d/100 := by eprice [b.yr.pos]
    linarith only [e,e', d_pos (b := b)]

end Settled

/-! ## More on debts -/

section
omit [FrameTheory]

/-- A singleton request is always integer and small. -/
lemma request_small (e : Ask m) (k r u) :
    IntK (e.invoice (chip k) r u) ∧ Price 0 (e.invoice (chip k) r u) := by
  let F := Fund.fixed m 0
  have hf : F.Has (chip k) := Fund.fixed_has.mpr fun i => by
    by_cases hi : i = k
    · rw [chip, hi, Pi.single_eq_same]
      exact ⟨.one, .one⟩
    · rw [chip, Pi.single_eq_of_ne hi]
      exact ⟨.zero, .zero⟩
  have carry_h : F.Backs (e.carry (chip k)) := by
    unfold Ask.carry
    cases e.copy?
    · exact fun _ => F.zero
    · exact hf.put _
  rw [Ask.invoice_eq, Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  exact (F u).sub_mem ((F u).sum_mem (fun p _ => hf.put (e.hit p) r u)) (carry_h r u)

lemma request_price (e : Ask b.page) (k) : Price (-b.i 4) (e.invoice (chip k)) :=
  price_pi_iff.mpr fun r => price_pi_iff.mpr fun u =>
    (request_small e k r u).2.mono (neg_nonpos_of_nonneg (i_pos _).le)

variable [Wire]

lemma cash_chip (e : Ask m) (k) :
    Slate.cash (e.invoice (chip k)) = if k = (e.node.date, .cash) then 1 else 0 := by
  rw [Wire.law.cash_invoice, chip, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

open Place.Bazaar

omit [Wire] in
lemma copy_trivial (t : Target m) (x : Chit m K)
    (h : ∀ d, Kays.Mark d → x (0,d) = 0) : t.copy x = 0 := by
  change ((_,_), _) = _
  rw [h .knot trivial, h .tick trivial, map_zero,
    Finset.sum_eq_zero (fun u _ => h (.foil u) trivial)]
  rfl

lemma copy_request (j : Job m) (e : Ask m) (k)
    (h : ¬ (k.1 = e.node.date ∧ e.node.kind = .cut ∧ Kays.Mark k.2)) :
    j.copy (e.invoice (chip k)) = 0 := by
  cases j with
  | star => rfl
  | loom => rfl
  | cut t =>
    rw [Job.copy, LinearMap.comp_apply, LinearMap.comp_apply, Wire.law.cut_invoice]
    split
    · next he =>
        rw [copy_trivial, map_zero]
        intro f hf
        have hk : (0,f) ≠ k := by
          intro ek
          rw [← ek, he] at h
          exact h ⟨rfl, rfl, hf⟩
        simp [Node.dateCap, chip, hk]
    · rw [map_zero, map_zero]

lemma Promised.sig_void (g : Promised i a c j d) (e : Ask b.page) (k)
    (h : ¬ (k.1 = e.node.date ∧ e.node.kind = .cut ∧ Kays.Mark k.2)) :
    d.sig (e.invoice (chip k)) = 0 :=
  (g.vanish _ (copy_request j e k h)).1

lemma Promised.due_chip (g : Promised i a c j d) (e : Ask b.page) (k) :
    let s := d.sig (e.invoice (chip k))
    due a c d (e.invoice (chip k)) =
    (s.1, s.2.1, ![if k = (e.node.date, .cash) then a.currency c else 0, 0, 0, 0]) := by
  dsimp only
  rw [due_eq, cash_chip]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · split <;> simp [copper]
  · split <;> simp [copper]
  · rw [Prod.snd_add, Prod.snd_add, (g.bounty _).shear, zero_add]
    split
    · rw [one_smul]; rfl
    · rw [zero_smul]
      funext k
      fin_cases k <;> rfl

omit [Wire] in
lemma axial_copper (τ) : axial τ (copper a c) = a.currency c := by
  simp [axial, copper]

lemma Promised.due_lattice (g : Promised i a c j d) (nz : a.currency c ≠ 0)
    (e : Ask b.page) (k) :
    IntK (axial a.lamp.τ (due a c d (e.invoice (chip k))) / a.currency c) := by
  rw [due_eq, cash_chip, map_add, add_div, map_smul, axial_copper, smul_eq_mul,
    mul_div_cancel_right₀ _ nz]
  refine ((g.bounty _).lattice (fun r u => (request_small ..).1)).add ?_
  split
  · exact .one
  · exact .zero

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
