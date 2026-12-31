module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass.Supply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealTagging
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Sharpen scene estimates

Geometry (`LensTheory`) and rank (`BadgeTheory`) estimates at atlas cells,
then estimates for setting up the compact solver (`FocusTheory`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open Place Taylor Taylor.Oven ZoomCalc
open scoped Matrix

/-! ## Lens: bench calibration estimate -/

section
variable [Zoom]

lemma purePol_eq (l : Taylor.Rail) (i) : Pane.purePol (flatQ l) i = flatH l i := by
  rw [Pane.purePol, flatH, show Pane.pureCo (flatQ l) = flatCo l from rfl]
  unfold SW.pols
  split <;> ext a b : 1 <;>
    simp [EE.sym, Matrix.vecMulVec_apply, Pane.cv]

lemma square_plane : (Glass.plane : KMat 4 4) * Glass.plane = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> simp [Glass.plane]
  all_goals fin_cases j <;> simp

lemma close_inverse (z : Bench) (law : Pane.BenchLaw z) {t} (ht : 0 < t)
    (h : Price t (z.u⁻¹ - Glass.plane)) : Price t (z.u - Glass.plane) := by
  have unit : IsUnit z.u.det := by
    by_contra hh
    rw [z.u.nonsing_inv_apply_not_isUnit hh] at h
    have p : Price t ((1:K) - 0) := price_matrix_iff.mp h.sub_symm 1 1
    rw [sub_zero] at p
    exact ExactPrice.one.low (p.high ht)
  have flat : Price 0 (Glass.plane : KMat 4 4) := by
    simpa using ((h.mono ht.le).sub_symm).add law.m
  have p := (law.u.matMul h.sub_symm).matMul flat
  rwa [zero_add, add_zero, mul_sub, z.u.mul_nonsing_inv unit, sub_mul,
    one_mul, mul_assoc, square_plane, mul_one] at p

/-- Small-angle bench perturbation estimate required here. -/
lemma calibrate [Pane.Factory] (z : Bench) (l : Taylor.Rail) (t : ℝ) :
    0 < t → z.g.IsSymm →
    Price t (z.g - Glass.plane) → z.p 0 ≠ 0 → Price 0 (flatQ l) →
    Price t (z.q - flatQ l) → Price t (SW.sq z.g⁻¹ z.q) →
    z.Setup ∧ Price t (z.u - Glass.plane) ∧ ∀ i, Price t (z.h i - flatH l i) := by
  intro ht symm g ne flat q sq
  have qp : Price 0 z.q := by simpa using (q.mono ht.le).add flat
  have law : Pane.BenchLaw z := Pane.Factory.bench ⟨symm, g.high ht, ne, qp, sq.high ht⟩
  refine ⟨law.setup, close_inverse z law ht ((law.near sq).2.sub_trans g), fun i => ?_⟩
  rw [← purePol_eq]
  exact (law.polar ht.le sq g q).2.apply i

end

/-! ## Lens: setting up the scene -/

noncomputable section

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

variable [FrameTheory] {a : Atlas b} {r} {s : Sprite b r} {o tests}
  (h : a.Credential s o tests)

include h

public lemma currency_price (c : a.Cell) : Price (-b.i 4) (a.currency c) := by
  have low : Low 0 (3 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (show (3:ℝ) ≠ 0 by norm_num)).low
  refine ((h.ready.mz.mul (h.tariff.unit_price.div low)).mul
    (h.tariff.C c).price).mono ?_
  rw [h.ready.width, Book.fare]; eprice [b.yr.pos]

lemma glass_zeta (c n) {cash} (area) (hp : Price (-b.i 4) cash) :
    Price 0 (a.glasses c n cash area).ζ := by
  have z : (a.glasses c n cash area).ζ = a.lamp.τ^13 * (cash * a.currency c) := by
    simp only [Atlas.glasses, Touch.Chart.frequency, Atlas.currency, mul_assoc]
  rw [z]
  refine (((h.clear.price.price.pow 13).mul (hp.mul (currency_price h c)))).mono ?_
  eprice [b.yr.pos]

lemma glass_germ (c v) :
    Price (-(germFee v * b.i 4)) ((a.lensAt c).tc.germ b.ann b.lam v) := by
  rcases v with _ | ⟨⟨n, word⟩, i, j⟩
  · have ratio : Price 0 (a.lensAt c).tc.ratio := by
      refine (Price.ofNat 2).of_abs_le ?_
      rcases abs_le.mp (h.lit c).fair.ratio with ⟨_,_⟩
      rw [abs_of_pos (by norm_num : (0:K) < 2)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine (((ratio.mul h.tariff.unit_price).pow 2).mul h.ready.lam).mono ?_
    simp only [germFee, Nat.cast_one, Nat.cast_ofNat]
    rw [h.ready.width, Book.fare]; eprice [b.yr.pos]
  · obtain ⟨tc, -, read, ok⟩ := h.furnishes
    dsimp only [Atlas.lensAt]
    rw [ok.tc _ (h.eye c)]
    refine (read.price_germ _ (h.eye c) n word i j).mono ?_
    have le := mul_le_mul_of_nonneg_left (show 100*b.w ≤ b.i 4 by
        rw [h.ready.width, Book.fare]; eprice [b.yr.pos])
      (show (0:ℝ) ≤ n+1 by positivity)
    simp only [germFee, Nat.cast_add, Nat.cast_one]
    linarith only [le]

omit h [FrameTheory] in
public lemma tile_patch {area} (W : Wide b area) {x} (hx : x ∈ area) :
    Atlas.tile x ∈ Glass.patch :=
  ⟨(W.price x hx).apply 1, (W.price x hx).apply 2⟩

lemma sound (c n) {cash area} (hp : Price (-b.i 4) cash) (W : Wide b area) :
    (a.glasses c n cash area).Sound := by
  have lit := h.lit c
  obtain ⟨tc, -, -, ok⟩ := h.furnishes
  have t : 0 ≤ b.i 50 ∧ b.i 4 ≤ b.i 50 ∧ b.w ≤ b.i 50 := by
    constructor
    · eprice [b.yr.pos]
    constructor <;> (try rw [h.ready.width, Book.fare]) <;> eprice [b.yr.pos]
  have fee (m : ℕ) : (m:ℝ) * (b.d / 5 - 10000 * b.i 50) ≤ m * (b.d / 5 - 10000 * b.w) := by
    exact mul_le_mul_of_nonneg_left (by linarith only [t.2.2]) (by positivity)
  refine ⟨t.1, h.clear.price, (glass_zeta h c n area hp).mono (neg_nonpos.mpr t.1), ?_,
    ?_, rfl, W.price, W.wide, ?_, ?_, ?_, ?_⟩
  · exact fun i => (glass_germ h c i).mono (neg_le_neg <|
      mul_le_mul_of_nonneg_left t.2.1 (by positivity))
  · simp only [Atlas.glasses, Glass.unit, Lamp.D, Touch.Chart.germ, Touch.Chart.cosmo]
    ring
  · intro x hx
    have symm := h.ready.regular.pocket_symm (lit.band <| lit.into (tile_patch W hx))
    change ((a.lensAt c).metric _ _ _).IsSymm
    unfold Glass.metric
    refine Matrix.IsSymm.smul ?_ _
    rw [T.Glide.pull, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, symm, mul_assoc]
  · intro x hx
    refine lit.hol_metric.comp (f := Atlas.tile) ?_
      (fun _ hy => tile_patch W (W.wide x hx hy))
    rw [hol_pi_iff]
    intro i
    fin_cases i
    · exact Hol.const 0
    · exact (Hol.id (A := Pnt)).apply 0
    · exact (Hol.id (A := Pnt)).apply 1
    · exact (Hol.id (A := Pnt)).apply 2
  · intro m x hx i j
    exact ((ok.fits _ (h.eye c)).error m (tile_patch W hx) i j).mono (fee m)
  · intro m x hx i j
    exact ((ok.cofits _ (h.eye c)).error m (tile_patch W hx) i j).mono (fee m)

lemma glass_germ_lifts (v) : Lifts (fun c => (a.lensAt c).tc.germ b.ann b.lam v) := by
  obtain ⟨tc, -, read, ok⟩ := h.furnishes
  refine ((read.germ v).comp h.read.y (fun c _ => h.eye c)).congr ?_
  intro c _
  simp only [Atlas.lensAt, ok.tc _ (h.eye c)]

open Ultra in
omit h [FrameTheory] [Zoom] in
lemma getRay {A R B S : Type} [Reps A R] [Reps B S] {m : Menu}
    {p : A → Ray m → B} {i : A → Ray m} {U}
    (hp : LiftsOn p U) (hi : LiftsOn i U) : LiftsOn (fun a => p a (i a)) U :=
  ⟨fun x => hp.model x (hi.model x),
    fun a ha x hx => ((hp.models ha hx).apply (i a)).congr
      ((show Ev (hi.model x = i a) from hi.models ha hx).mono fun e => congrArg _ e.symm)⟩

lemma rail_knows_lifts (n cash area k) : LiftsOn
    (fun p : a.Cell × Ray b.page × Chit b.page K =>
      (a.rail p.1 p.2.1 p.2.2).knows (a.glasses p.1 n cash area) Rung.freq k)
    {p | (a.rail p.1 p.2.1 p.2.2).weight ≠ 0} := by
  let U : Set (a.Cell × Ray b.page × Chit b.page K) :=
    {p | (a.rail p.1 p.2.1 p.2.2).weight ≠ 0}
  have lp := LiftsOn.id (U := U)
  have lc := lp.fst
  have lr := lp.snd.fst
  have dot {f : a.Cell → Ray b.page → Chit b.page K} (hf : Lifts f) :
      LiftsOn (fun p => p.2.2 ⬝ᵥ f p.1 p.2.1) U :=
    LiftsOn.sum (U := U) (f := fun i p => p.2.2 i * f p.1 p.2.1 i)
      (fun i _ => (lp.snd.snd.apply i).mul ((getRay (lc.post hf) lr).apply i))
  have lev := dot h.read.level
  have a0 := dot h.read.shearA
  have x0 := dot h.read.shearX
  have weight : LiftsOn (fun p => (a.rail p.1 p.2.1 p.2.2).weight) U :=
    (getRay (.const (fun u : Ray b.page => b.boost u.node.date)) lr).mul
      lev
  cases k with
  | germ v => exact lc.post (glass_germ_lifts h v)
  | tau => exact LiftsOn.const a.lamp.τ
  | x => exact getRay (lc.post h.read.vX) lr
  | z => exact getRay (lc.post h.read.vZ) lr
  | weight => exact weight
  | invWeight => exact weight.inv (fun _ hp => hp)
  | shearA => exact (LiftsOn.const (a.lamp.τ^13)).mul a0
  | shearX => exact (LiftsOn.const (a.lamp.τ^13)).mul x0
  | curve j v =>
    simp only [Taylor.Rail.knows]
    split
    · exact getRay (lc.post (h.read.curve j v)) lr
    · exact LiftsOn.const 0

lemma rail_cap (c : a.Cell) (u : Ray b.page) (x) (hw : a.works c u.node.job) :
    a.rail c u (u.cap x) = a.rail c u x := by
  have dot (v : Chit b.page K) (hv : ∀ i, ¬u.Sees i → v i = 0) :
      u.cap x ⬝ᵥ v = x ⬝ᵥ v := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u.Sees i
    · simp [Ray.cap, hi]
    · simp [hv i hi]
  have vis := (h.line u hw).visible
  have level := dot (a.line c u).level (fun i hi => (vis i hi).1)
  have A := dot (a.line c u).shearA (fun i hi => (vis i hi).2.1)
  have X := dot (a.line c u).shearX (fun i hi => (vis i hi).2.2.1)
  have S := dot (a.line c u).shearS (fun i hi => by
    simp [Line.shearS, (vis i hi).2.1, (vis i hi).2.2.1])
  simp only [Atlas.rail, Atlas.graver, Atlas.weight, level, A, X, S]

/-! ## Lens: the full momentum formula on an aperture -/

section Fourier
omit h [FrameTheory]

omit [Request] [Design] [Forecast] in
lemma song_mom (l : Taylor.Rail) : Song.mom l.x l.z = flatQ l := by
  unfold Song.mom flatQ Taylor.Rail.cost
  congr 4
  rw [map_div₀, map_one, map_ofNat]
  ring

lemma chirp_eq (l : Line b.page) (τ) : l.chirp τ = Song.total height τ l.curve := by
  refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp
  · intro i _ j _; omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩

open MvPolynomial

lemma dpi (l : Line b.page) (τ) (y : Pnt) :
    let p := l.chirp τ
    let xs := Glass.xs (Atlas.tile y)
    ![0, 0, eval xs (pderiv 0 p), eval xs (pderiv 1 p)] =
      fun j => eval (Scene.xs y) (Song.grad (Song.total height τ l.curve) j) := by
  rw [chirp_eq]
  funext j
  fin_cases j <;> rfl

lemma rail_shear (c : a.Cell) (u : Ray b.page) (x) :
    let l := a.line c u
    a.lamp.τ^13 • ![x ⬝ᵥ l.shearA, 0, x ⬝ᵥ l.shearX, x ⬝ᵥ l.shearS] =
      (a.rail c u x).shear := by
  intro l
  funext j
  fin_cases j
  · rfl
  · exact mul_zero _
  · rfl
  · change _ * (x ⬝ᵥ l.shearS) =
      -l.cost * (a.lamp.τ^13 * (x ⬝ᵥ l.shearA)) - l.vX * (a.lamp.τ^13 * (x ⬝ᵥ l.shearX))
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, Line.shearS]
    exact Finset.sum_congr rfl fun _ _ => by ring

public lemma base_eq (a : Atlas b) c n cash area :
    a.base = ((a.glasses c n cash area).t Rung.freq)⁻¹ := by
  simp only [FieldData.base, Lamp.D, Atlas.glasses, Scene.t, pow_mul, inv_pow]

lemma rail_formula (c n cash area) (u : Ray b.page) (x) :
    (a.rail c u x).p = (a.rail c u x).formula (a.glasses c n cash area) Rung.freq := by
  funext y
  change a.graver c u x (Atlas.tile y) = _
  dsimp only [Atlas.graver]
  rw [rail_shear, dpi, Taylor.Rail.formula, Song.cov, song_mom,
      Atlas.freq, base_eq a c n cash area, mul_assoc]
  rfl

end Fourier

/-! ## Lens: leg estimates and small-angle normalization -/

structure Aimed (b : Book) (s : Taylor.Scene) (l : Taylor.Rail) : Prop where
  x : Price 0 l.x
  z : Price b.narrow l.z
  weight : Price (-b.i 21) l.weight
  low : Low (b.i 21) l.weight
  shearA : Price (2*b.d) l.shearA
  shearX : Price (2*b.d) l.shearX
  chirp {j} : 1 ≤ j → j ≤ height →
    (l.curve j).totalDegree ≤ Song.cap j ∧
      ∀ v, Price (-b.i 10) ((l.curve j).coeff v)
  null (k) : k ≤ height →
    Song.eik s.form l.x l.z l.curve k = 0
  formula : l.p = l.formula s Rung.freq

public lemma level_price {c} (u : Ray b.page) (hw : a.works c u.node.job) (i) :
    Price 0 ((a.line c u).level i) := by
  have width : 0 ≤ b.i 13 := by eprice [b.yr.pos]
  have L := h.line u hw
  have p := (L.close i).mono width
  have q : Price 0 (if i = (u.node.date, .head) then (a.line c u).pilot else 0) :=
    by split; exact L.pilot; exact .zero
  simpa only [sub_add_cancel] using p.add q

public lemma weight_price {c} (u : Ray b.page) (hw : a.works c u.node.job)
    {x} (hx : Bazaar.Small b x) :
    Price (-b.i 4) (a.weight c u x) :=
  Price.sum (fun i _ => ((hx i).2.mul (level_price h u hw i)).mono (by rw [add_zero]))

omit h [FrameTheory] in
public lemma cap_small (u : Ray b.page) {x} (hx : Bazaar.Small b x) :
    Bazaar.Small b (u.cap x) := by
  intro i
  change IntK (if u.Sees i then x i else 0) ∧ Price _ (if u.Sees i then x i else 0)
  split
  · exact hx i
  · exact ⟨.zero, .zero⟩

lemma aimed {c} (n cash area) (u : Ray b.page) (hw : a.works c u.node.job)
    {x} (hx : Bazaar.Small b x) (hne : u.cap x ≠ 0) :
    Aimed b (a.glasses c n cash area) (a.rail c u x) := by
  have L := h.line u hw
  have ok := (h.turf hw).line (r := u) rfl
  have boost := h.tariff.boost_price u.node.date
  have blot := h.tariff.boost_low u.node.date
  have shear (f : Chit b.page K) (hf : ∀ i, Price 0 (f i / b.boost u.node.date)) :
      Price (2*b.d) (a.lamp.τ^13 * (x ⬝ᵥ f)) := by
    have pf (i) : Price (-b.i 19) (f i) := by
      have := (hf i).mul boost
      rwa [div_mul_cancel₀ _ blot.ne_zero, zero_add] at this
    exact ((h.clear.price.price.pow 13).mul
      (Price.sum fun i _ => (hx i).2.mul (pf i))).mono (by
        push_cast
        have u1 : b.i 4 ≤ b.i 19 := by eprice [b.yr.pos]
        have t : b.i 19 ≤ b.d/10 := by eprice [b.yr.pos]
        linarith only [u1, t, h.tariff.d])
  refine ⟨ok.x, ok.z, (boost.mul (weight_price h u hw hx)).mono (by eprice [b.yr.pos]),
    ?_, shear _ L.shearA, shear _ L.shearX, L.curve, L.null, rail_formula ..⟩
  rw [← rail_cap h c u x hw]
  have wl := (h.blades hw).weight u _ rfl (u.visible x) (cap_small u hx) hne
  have le : 0 + b.i 15 ≤ b.i 21 := by eprice [b.yr.pos]
  exact (blot.mul wl).mono le

lemma rail_grad {c} (n cash area) (u : Ray b.page) (hw : a.works c u.node.job)
    {x} (hx : Bazaar.Small b x) (z) (hz : Atlas.tile z ∈ Glass.patch) :
    let l := a.rail c u x
    Price (0.1*b.d)
      ((a.glasses c n cash area).t Rung.freq • l.p z - l.weight • flatQ l) := by
  classical
  intro l
  let y : Slate b.page K := Pi.single u x
  have yu : y u = x := Pi.single_eq_same ..
  have yo (v) (hne : v ≠ u) : y v = 0 := Pi.single_eq_of_ne hne _
  have own : Slate.Owned y u.node.job := by
    intro v hv
    by_cases hv' : v = u
    · rw [hv']
    · exact (hv (yo _ hv')).elim
  have py : Price (-b.i 4) y := by
    intro v
    by_cases hv : v = u
    · rw [hv, yu]
      exact fun i => (hx i).2
    · rw [yo _ hv]
      exact .zero
  have grad := ((h.receipt hw).clear own py).bell hz
  have bell : a.bell c y (Atlas.tile z) = l.p z := by
    unfold Atlas.bell
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _), yu]
    · rfl
    · intro v _ hne
      rw [yo v hne]
      have zero : (![0,0,0,0] : KV 4) = 0 := by funext i; fin_cases i <;> rfl
      simp only [Atlas.graver, Atlas.weight, zero_dotProduct, zero, smul_zero, mul_zero,
        zero_smul, add_zero]
  have blade : a.blade c y = l.weight • flatQ l := by
    unfold Atlas.blade
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _), yu]
    · rfl
    · intro v _ hne
      rw [yo v hne, Atlas.weight, zero_dotProduct, mul_zero, zero_smul]
  rwa [bell, blade, base_eq a c n cash area, inv_inv] at grad

section
omit h [FrameTheory] [Request] [Design] [Forecast]

public lemma rail_cost {l : Taylor.Rail} (hx : Price 0 l.x) (hz : Price 0 l.z) :
    Price 0 l.cost := by
  have low : Low 0 (2:K) := by
    simpa only [map_ofNat] using (ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num)).low
  simpa only [Taylor.Rail.cost, mul_zero, sub_zero] using ((hz.pow 2).add (hx.pow 2)).div low

public lemma rail_flat {l : Taylor.Rail} (hx : Price 0 l.x) (hz : Price 0 l.z) :
    Price 0 (flatQ l) := by
  intro i
  fin_cases i
  · exact Price.one
  · exact hz.neg
  · exact hx.neg
  · exact rail_cost hx hz

lemma normalize (z : Bench) (l : Taylor.Rail) {base : K} {fee d : ℝ}
    (cost : 0 ≤ fee) (room : 1000*fee < d)
    (bt : Price 0 base⁻¹) (weight : Low fee l.weight)
    (grad : Price (0.1*d) (base⁻¹ • z.p - l.weight • flatQ l))
    (eik : Price (0.1*d) (SW.sq z.g⁻¹ z.p / base))
    (flat : Price 0 (flatQ l)) :
    z.p 0 ≠ 0 ∧ Price (0.09*d) (z.q - flatQ l) ∧ Price (0.09*d) (SW.sq z.g⁻¹ z.q) := by
  let v := base⁻¹ * z.p 0
  have err : Price (0.1*d) (v - l.weight) := by
    have h' : Price (0.1*d) (v - l.weight * 1) := grad.apply 0
    rwa [mul_one] at h'
  have low : Low fee v := by
    simpa using weight.add (err.high (by linarith))
  obtain ⟨bt0, hp⟩ := mul_ne_zero_iff.mp low.ne_zero
  have id : z.q = v⁻¹ • (base⁻¹ • z.p) := by
    rw [Bench.q, smul_smul, show v⁻¹ = (z.p 0)⁻¹ * base⁻¹⁻¹ from mul_inv_rev ..,
      mul_assoc, inv_mul_cancel₀ bt0, mul_one]
  rw [id]
  refine ⟨hp, ?_, ?_⟩
  · have step : Price (0.1*d) (base⁻¹ • z.p - v • flatQ l) := by
      have cut := err.smul flat
      rw [sub_smul, add_zero] at cut
      simpa using grad.sub cut
    have := (low.inv.smul step).mono (show 0.09*d ≤ _ by linarith)
    rwa [smul_sub, inv_smul_smul₀ low.ne_zero] at this
  · have cut : SW.sq z.g⁻¹ (v⁻¹ • (base⁻¹ • z.p)) =
        (v⁻¹ * v⁻¹ * base⁻¹) * (SW.sq z.g⁻¹ z.p / base) := by
      rw [smul_smul, SW.sq, SW.sq, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [cut]
    exact (((low.inv.mul low.inv).mul bt).mul eik).mono (by linarith)

end

lemma reading [Pane.Factory]
    (c) (n : Node b.page) {cash area} (u : Ray b.page) (x)
    (works : a.works c n.job) (hp : Price (-b.i 4) cash) (W : Wide b area)
    (job : u.node.job = n.job) (hx : Bazaar.Small b x) (hne : u.cap x ≠ 0) :
    Reading b (a.glasses c n cash area) (a.rail c u x) := by
  let l := a.rail c u x
  let z := a.glasses c n cash area
  have hw : a.works c u.node.job := job.symm ▸ works
  have aim : Aimed b z l := aimed h n cash area u hw hx hne
  have snd : z.Sound := sound h c n hp W
  have lz : Price 0 l.z := aim.z.mono (by eprice [b.yr.pos])
  have flat := rail_flat aim.x lz
  have d := h.tariff.d
  have fee : 0 ≤ b.i 21 := by eprice [b.yr.pos]
  have sharp : b.i 21 ≤ b.i 50 := by eprice [b.yr.pos]
  have grad (y) (hy : y ∈ area) := rail_grad h n cash area u hw hx y (tile_patch W hy)
  have tests' (y) (hy : y ∈ area) :
      let q := z.bench l.p y
      q.Setup ∧ Price (0.09*b.d) (q.q - flatQ l) ∧ Price (0.09*b.d) (q.u - Glass.plane) ∧
        ∀ i, Price (0.09*b.d) (q.h i - flatH l i) := by
    intro q
    have bt : Price 0 a.base⁻¹ := by
      refine h.tariff.base.low.inv.mono ?_
      rw [neg_neg]
      positivity
    obtain ⟨pn, qflat, sq⟩ := normalize q l fee (show _ < b.d by eprice [b.yr.pos]) bt aim.low
      (by rw [base_eq a c n cash area, inv_inv]; exact grad y hy)
      ((h.receipt hw).eik (r := u) rfl (x := x) (fun i => (hx i).2) _ (tile_patch W hy)) flat
    have p := calibrate q l _ (by linarith only [d]) (snd.symm y hy)
      (((h.lit c).flat (tile_patch W hy)).mono (by linarith only [d])) pn flat qflat sq
    exact ⟨p.1, qflat, p.2⟩
  have tilt : Price b.narrow (l.tilt z) := by
    refine aim.z.sub (((h.clear.price.price.pow 3).mul (rail_cost aim.x lz)).mono ?_)
    push_cast
    eprice [b.yr.pos]
  have A := aim.shearA.mono (show -b.i 21 ≤ _ by linarith only [d, fee])
  have X := aim.shearX.mono (show -b.i 21 ≤ _ by linarith only [d, fee])
  have curve {j} (hj : 1 ≤ j) (hj' : j ≤ height) (v) :
      Price (-b.i 21) ((l.curve j).coeff v) :=
    ((aim.chirp hj hj').2 v).mono (by eprice [b.yr.pos])
  have knobs (k) : Price (-(toll k * b.i 21)) (l.knows z Rung.freq k) := by
    cases k <;> simp only [toll, Nat.cast_one, one_mul, Taylor.Rail.knows]
    · exact (glass_germ h c _).mono (neg_le_neg <|
        mul_le_mul_of_nonneg_left (by eprice [b.yr.pos]) (by positivity))
    · exact h.clear.price.price.mono (by linarith only [fee, d])
    · exact aim.x.mono (neg_nonpos.mpr fee)
    · exact lz.mono (neg_nonpos.mpr fee)
    · exact aim.weight
    · exact aim.low.inv
    · exact A
    · exact X
    · split
      · rename_i h'
        exact curve h'.1 h'.2 _
      · exact .zero
  have down := neg_le_neg sharp
  refine ⟨snd, fun reach => ⟨aim.x, lz, aim.weight.mono down,
    aim.low.mono sharp, A.mono down, X.mono down,
    fun hj hj' v => (curve hj hj' v).mono down, fun hj hj' => (aim.chirp hj hj').1,
    aim.null _, fun y _ => congrFun aim.formula y, fun y hy => (tests' y hy).1, reach⟩,
    aim.x, aim.z, tilt, aim.weight, aim.low, knobs,
    fun y hy => (tests' y hy).1, fun y hy => (grad y hy).mono (by linarith only [d]),
    fun y hy => (tests' y hy).2.1, fun y hy => (tests' y hy).2.2.1,
    fun y hy => (tests' y hy).2.2.2⟩

end

public theorem makeLensTheory [Pane.Factory] [FrameTheory] : LensTheory where
  focused h :=
    ⟨fun c n {_ _} _ => sound h c n, reading h, rail_cap h, glass_zeta h,
      currency_price h, glass_germ h, glass_germ_lifts h, rail_knows_lifts h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass.makeLensTheory

end

/-! ## Badge readout: turning voltage tests into hard-edge rank receipts -/

section

open Place Symbol Place.Voltage ZoomCalc
open scoped Matrix

noncomputable section

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

section Test
variable [FrameTheory] {a : Atlas b} {r} {s : Sprite b r} {o tests}
  (h : a.Credential s o tests) {c : a.Cell} (n : Node b.page)
  (hw : a.works c n.job)

include h hw

lemma oldPrice : Supported (a.old c n) := by
  cases n using Node.cases with
  | root => trivial
  | kid r _ _ _ =>
    have hr := (h.turf hw).line (r:=r) rfl
    exact show Price 0 _ ∧ Price 0 _ from ⟨hr.x, hr.z.mono (by eprice [b.yr.pos])⟩

lemma designPrice (v) : Price 0 (a.design c n none v) := by
  rcases v with ⟨i,j⟩
  have hr := (h.turf hw).line (r:=n.ray i) rfl
  fin_cases j
  · exact hr.x
  · exact hr.z.mono (by eprice [b.yr.pos])
  · exact (h.line (n.ray i) hw).pilot

lemma close {x} (hx : Ink b n x) (v) :
    Price (0.99*b.i 13) (a.design c n x v - a.design c n none v) := by
  cases x with
  | none => rw [sub_self]; exact Price.zero
  | some x =>
  rcases v with ⟨i,j⟩
  fin_cases j
  · erw [sub_self]
    exact Price.zero
  · erw [sub_self]
    exact Price.zero
  let l := a.line c (n.ray i)
  let t := (n.date, Dot.head)
  have cst : (∑ j, x j * (if j = t then l.pilot else 0)) = l.pilot := by
    simp [mul_ite, show x t = 1 from hx.1]
  change Price _ ((∑ j, x j * l.level j) - l.pilot)
  rw [← cst, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Price.sum fun j _ => (hx.2.apply j).mul ((h.line _ hw).close j)).mono ?_
  eprice [b.yr.pos]

variable [Boards] [Wicket]
  {x} (hx : Ink b n x)

include hx

lemma fiberWarm (eq : o.cloth = squareProbe) (f) :
    Warm (k:=.square) b ((a.design c n x).fiber f) := by
  refine Wicket.square (s := (a.design c n none).fiber f) ?_
    (fun ⟨i,j⟩ => designPrice h n hw (dims.patch f i,j))
    (fun ⟨i,j⟩ => (close h n hw hx (dims.patch f i,j)).mono (by eprice [b.yr.pos]))
  rw [← eq]
  have t := (h.prepared n hw).tuned
  cases n using Node.cases with
  | root j =>
    cases j
    · cases f
    · cases f
    · exact t f
  | kid => exact t.2 f

lemma cornerWarm (eq : o.cut = cutProbe) (hk : n.kind = .cut ∨ n.kind = .pair) :
    Warm b (a.inset c n x) ∧ Pair b (a.old c n) (a.inset c n x) := by
  let p (i : Leg .cut) := dims.hit (dims.corner n.kind i.1) i.2
  refine Wicket.cut (s := a.inset c n none) (oldPrice h n hw) ?_
    (fun ⟨i,j⟩ => designPrice h n hw (p i,j))
    (fun ⟨i,j⟩ => (close h n hw hx (p i,j)).mono (by eprice [b.yr.pos]))
  rw [← eq]
  have t := (h.prepared n hw).tuned
  cases n using Node.cases with
  | root j =>
    cases j
    · exact t
    · rcases hk with (_|_) <;> contradiction
    · rcases hk with (_|_) <;> contradiction
  | kid => exact t.1

end Test

section Verified

lemma colPrice [Boards] {z} {q} (warm : Warm b z) (pair : Pair b q z)
    (old : Supported q) (e w) :
    Price (-(2*b.i 10)) ((z.edge e).action w • column q (z.edge e)) := by
  have q0 : Price 0 (q.getD (0,0)).1 ∧ Price 0 (q.getD (0,0)).2 := by
    cases q with
    | none => exact ⟨Price.zero, Price.zero⟩
    | some => exact old
  have pat (i) : Price 0 (pattern q (z.edge e) i) := by
    have x := (warm.price ((e,i),0)).sub q0.1
    have t := (warm.price ((e,i),1)).sub q0.2
    apply price_pi_iff.mpr
    intro j
    fin_cases j
    · exact ((t.pow 2).sub (x.pow 2)).mono (by simp)
    · exact (((Price.ofNat 2).mul t).mul x).mono (by simp)
  have col : Price ((0 - b.i 10) + 0) (column q (z.edge e)) :=
    Price.sum fun i _ => ((warm.price ((e,i),2)).div (pair.dot (e,i))).smul (pat i)
  exact ((warm.action e w).smul col).mono (by linarith)

omit [Request] [Design] [Forecast] in
lemma invTwo {p q} (m : KMat 2 2) (h : ∀ i j, Price p (m i j))
    (l : Low q m.det) : Price (-q+p) m⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  refine l.inv.smul ?_
  rw [Matrix.adjugate_fin_two]
  refine price_matrix_iff.mpr ?_
  intro i j
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

variable {a : Atlas b} {c : a.Cell} {n : Node b.page} {x : Option (Chit b.page K)}

omit [Request] [Design] [Forecast] in
lemma scale_det (f : Bool → KV 2) (s : Bool → K) :
    (Matrix.of fun i j => ![(s false • f false) i, (s true • f true) i] j).det =
      (Matrix.of fun i j => ![f false i, f true i] j).det * (s false * s true) := by
  simp [Matrix.det_fin_two]
  ring

lemma pennant_det :
    let z := a.inset c n x
    (a.pennant c n x).det = (pairCols (a.old c n) z).det *
      ((z.edge false).action 0 * (z.edge true).action 0) := by
  let z := a.inset c n x
  exact scale_det (fun e => column (a.old c n) (z.edge e)) (fun e => (z.edge e).action 0)

lemma verify [Boards] (old : Supported (a.old c n))
    (t : Warm b (a.inset c n x) ∧ Pair b (a.old c n) (a.inset c n x)) :
    Verified a c n x := by
  have col (e w) := colPrice t.1 t.2 old e w
  have l : Low (b.i 10 + (b.i 10 + b.i 10)) (a.pennant c n x).det := by
    rw [pennant_det]
    exact t.2.det.mul ((t.1.gap (.plus false)).mul (t.1.gap (.plus true)))
  refine ⟨old, t.1, t.2, col, l.mono (by eprice [b.yr.pos]), ?_⟩
  refine (invTwo (p := -(2*b.i 10)) _ ?_ l).mono (by eprice [b.yr.pos])
  intro i j
  fin_cases j
  · exact (col false 0).apply i
  · exact (col true 0).apply i

end Verified

section Models
variable {A R : Type} [Reps A R] {U : Set A}
open MvPolynomial

omit [Request] [Design] [Forecast] in
lemma model_poly {σ : Type} {s : A → σ → K}
    (l : ∀ i, LiftsOn (fun p => s p i) U) (q : MvPolynomial σ ℝ) :
    LiftsOn (fun p => aeval (s p) q) U := by
  induction q using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact LiftsOn.const _
  | add _ _ h g => simp only [map_add]; exact h.add g
  | mul_X _ i h => simp only [map_mul, aeval_X]; exact h.mul (l i)

lemma model_action [Boards] {k} (s : A → Sample (Leg k) K)
    (good : ∀ p ∈ U, Warm b (s p))
    (l : ∀ v, LiftsOn (fun p => s p v) U)
    (e w) : LiftsOn (fun p => ((s p).edge e).action w) U := by
  let g := board dims k
  have ne := fun p hp => (good p hp).fuel.ne_zero
  have values (i) : LiftsOn (fun p => g.values (s p) i) U := by
    cases i with
    | none => exact (model_poly l g.fuel).inv ne
    | some v => exact l v
  exact (model_poly values (g.action e w)).congr
    (fun p hp => (Boards.works _ (ne p hp)).action e w)

lemma model_col (q : A → Option (K × K)) (s : A → Sample (Leg .cut) K)
    (good : ∀ p ∈ U, Pair b (q p) (s p))
    (l : ∀ v, LiftsOn (fun p => s p v) U)
    (r : LiftsOn (fun p => receiver (q p)) U)
    (e) : LiftsOn (fun p => column (q p) ((s p).edge e)) U := by
  have x : LiftsOn (fun p => ((q p).getD (0,0)).1) U := by
    refine (r.apply 2).neg.congr ?_
    intro p hp
    dsimp only
    cases q p <;> simp [receiver]
  have z : LiftsOn (fun p => ((q p).getD (0,0)).2) U := by
    refine (r.apply 1).neg.congr ?_
    intro p hp
    dsimp only
    cases q p <;> simp [receiver]
  unfold column
  refine LiftsOn.sum ?_
  intro i _
  have lx := l ((e,i),0)
  have lz := l ((e,i),1)
  have k (j) : LiftsOn (fun p => (s p).k (e,i) j) U := by
    fin_cases j
    · exact ((LiftsOn.const EE.half).mul ((lz.pow 2).add (lx.pow 2))).neg
    · exact lz.neg
    · exact lx.neg
    · exact LiftsOn.const (-1)
  have d : LiftsOn (fun p => receiver (q p) ⬝ᵥ (s p).k (e,i)) U := by
    unfold dotProduct
    exact LiftsOn.sum (fun j _ => (r.apply j).mul (k j))
  have pat : LiftsOn (fun p => pattern (q p) ((s p).edge e) i) U := by
    refine LiftsOn.pi ?_
    intro j
    fin_cases j
    · exact ((lz.sub z).pow 2).sub ((lx.sub x).pow 2)
    · exact ((LiftsOn.const 2).mul (lz.sub z)).mul (lx.sub x)
  exact ((l ((e,i),2)).div d (fun p hp => ((good p hp).dot (e,i)).ne_zero)).smul pat
variable {a : Atlas b} (h : a.Readable)
include h

lemma old_model {c : A → a.Cell} (n : Node b.page) (lc : LiftsOn c U) :
    LiftsOn (fun p => receiver (a.old (c p) n)) U := by
  unfold Atlas.old
  cases n.prev? with
  | none => exact LiftsOn.const (receiver none)
  | some r =>
    have lx := (lc.post h.vX).apply r.1
    have lz := (lc.post h.vZ).apply r.1
    refine LiftsOn.pi ?_
    intro j
    fin_cases j
    · exact LiftsOn.const 1
    · exact lz.neg
    · exact lx.neg
    · exact (LiftsOn.const EE.half).mul ((lz.pow 2).add (lx.pow 2))

lemma badge_model [Boards] {c : A → a.Cell} (n : Node b.page)
    (x : A → Option (Chit b.page K))
    (lc : LiftsOn c U)
    (lx : (∀ p, x p = none) ∨ ∃ y, LiftsOn y U ∧ ∀ p, x p = some (y p))
    (verified : ∀ p ∈ U, Verified a (c p) n (x p)) (e w) :
    LiftsOn (fun p => a.badge (c p) n (x p) (dims.corner n.kind e) w) U := by
  let z := fun p => a.inset (c p) n (x p)
  have l (v) : LiftsOn (fun p => z p v) U := by
    rcases v with ⟨i,j⟩
    let r := n.ray (dims.hit (dims.corner n.kind i.1) i.2)
    fin_cases j
    · exact (lc.post h.vX).apply r
    · exact (lc.post h.vZ).apply r
    dsimp only [z]
    rcases lx with eq | ⟨y, l, eq⟩ <;> simp only [eq]
    · exact (lc.post h.pilot).apply r
    · change LiftsOn (fun p => a.weight (c p) r (y p)) U
      unfold Atlas.weight dotProduct
      exact LiftsOn.sum fun i _ => (l.apply i).mul (((lc.post h.level).apply r).apply i)
  exact (model_action z (fun p hp => (verified p hp).warm) l e w).smul
    (model_col _ z (fun p hp => (verified p hp).pair) l (old_model h n lc) e)

end Models

end

variable [Request] [Design]

public theorem makeBadgeTheory [FrameTheory] [Boards] [Wicket] : BadgeTheory := by
  constructor
  intro _ _ b a _ _ _ _ h cloth cut n
  have v {c x} (hw : a.works c n.job) (hx : Ink b n x) (hk) :=
    verify (oldPrice h n hw) (cornerWarm h n hw hx cut hk)
  exact {
    price hw := designPrice h n hw
    close hw hx := close h n hw hx
    fiber hw hx := fiberWarm h n hw hx cloth
    verified := v
    looks hk := badge_model (c := fun p : a.Cell => p) h.read n (fun _ => none) LiftsOn.id
      (.inl (fun _ => rfl)) (fun _ hw => v hw trivial hk)
    reads hk := badge_model (c := fun p : a.Cell × Chit b.page K => p.1) h.read n (fun p => some p.2) LiftsOn.id.fst
      (.inr ⟨_, LiftsOn.id.snd, fun _ => rfl⟩) (fun _ hp => v hp.1 hp.2 hk)
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass.makeBadgeTheory

end

/-!
# Compact solver prerequisites

Package the phase-space, test and geometry estimates for the solver on
an active packet. In particular we show:
* pass and tempest estimates, on the loom or each square fiber;
* sufficient fuel is retained after scaling (boosting);
* slow dependence of the stamp knobs in a varying-tag test,
  including the reciprocal fuel.

The last two are related because slow dependence of reciprocals can
fail without a suitable gap. Before boosting the gap tests give
lower bounds, stronger than the bounds on variation. The boost is
large but acts homogeneously on the fuel.
-/

section
open ZoomCalc Place Taylor Symbol WageMac Place.Voltage
open scoped ZoomCalc.Tablet

noncomputable section
open MvPolynomial

/-! ## Algebra for reciprocals -/

def gas {d : Dim} {k : Kind} [Boards] {R : Type} [CommRing R] [Algebra ℝ R]
    (s : Sample (d.Leg k) R) : R :=
  aeval s (board d k).fuel

section
variable {d : Dim} {k : Kind} [Boards]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]

lemma map_gas (φ : R →ₐ[ℝ] S) (s : Sample (d.Leg k) R) :
    φ (gas s) = gas (φ ∘ s) :=
  DFunLike.congr_fun (comp_aeval s φ) _

def Powers (s : Sample (d.Leg k) R) (a : R) (n : ℕ) : Prop :=
  gas (s.scale a) = a^n * gas s

lemma powers_iff (φ : R →ₐ[ℝ] S) {s : Sample (d.Leg k) R} {a : R} {n : ℕ} :
    Powers (φ ∘ s) (φ a) n ↔ φ (gas (s.scale a)) = φ (a^n * gas s) := by
  rw [map_mul, map_pow, map_gas, map_gas, Powers]
  have eq : φ ∘ s.scale a = Sample.scale (φ ∘ s) (φ a) := by
    funext ⟨i,j⟩
    fin_cases j
    · rfl
    · rfl
    · exact map_mul φ a _
  rw [eq]

lemma domain_scale [IsDomain R] (s : Sample (d.Leg k) R)
    (hs : gas s ≠ 0) {a : R} (ha : a ≠ 0) :
    ∃ n, Powers s a n := by
  let φ := IsScalarTower.toAlgHom ℝ R (FractionRing R)
  have := Algebra.charZero_of_charZero ℝ (FractionRing R)
  have inj : Function.Injective φ := IsFractionRing.injective R _
  have ne {x} (h : x ≠ 0) : φ x ≠ 0 := (map_ne_zero_iff φ inj).mpr h
  have h : gas (φ ∘ s) ≠ 0 := by rw [← map_gas]; exact ne hs
  obtain ⟨n,hn⟩ := Boards.scale (d:=d) (k:=k) (φ ∘ s) h (φ a) (ne ha)
  exact ⟨n, inj ((powers_iff φ).mp hn)⟩

/-- Consistency of the scaling exponent in the board law: one
exponent works on *all* settings, by testing generic samples. -/
lemma uniform_scale (d : Dim) (k : Kind) :
    ∃ n, ∀ (s : Sample (d.Leg k) R) (a : R), Powers s a n := by
  let z : Sample (d.Leg k) (MvPolynomial (Slot d k) ℝ) :=
    fun i => X (some i)
  have at_z (s : Sample (d.Leg k) R) (a : R) :
      ∃ φ : MvPolynomial (Slot d k) ℝ →ₐ[ℝ] R, φ ∘ z = s ∧ φ (X none) = a :=
    ⟨aeval (fun i => i.elim a s), funext fun _ => aeval_X _ _, aeval_X _ _⟩
  by_cases h : gas z = 0
  · have zero (s : Sample (d.Leg k) R) : gas s = 0 := by
      obtain ⟨φ,rfl,_⟩ := at_z s 0
      rw [← map_gas, h, map_zero]
    exact ⟨1, fun s a => by rw [Powers, zero, zero s, mul_zero]⟩
  obtain ⟨n, hn⟩ := domain_scale z h (X_ne_zero none)
  refine ⟨n, fun s a => ?_⟩
  obtain ⟨φ,rfl,rfl⟩ := at_z s a
  exact (powers_iff φ).mpr (congrArg φ hn)

end

section Slow
variable [Zoom] {c : Code}

def sweet (c : Code) (x : c.D → K) : Prop :=
  c.ok (fun w => x w)

variable {x y : c.D → K}

lemma sugar (c : Code) (a : K) : sweet c (fun _ => a) :=
  c.const _

lemma sweet.mul (hx : sweet c x) (hy : sweet c y) : sweet c (fun w => x w * y w) := by
  simp only [sweet, KC.ofK_mul]
  exact c.mul hx hy

lemma sweet.add (hx : sweet c x) (hy : sweet c y) : sweet c (fun w => x w + y w) := by
  simp only [sweet, KC.ofK_add]
  exact c.add hx hy

lemma sweet.sub (hx : sweet c x) (hy : sweet c y) : sweet c (fun w => x w - y w) := by
  simp only [sweet, sub_eq_add_neg, KC.ofK_add, KC.ofK_neg]
  exact c.add hx (c.neg hy)

lemma sweet_sum {ι : Type} [Fintype ι] (x : c.D → ι → K)
    (hx : ∀ i, sweet c (fun w => x w i)) :
    sweet c (fun w => ∑ i, x w i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using sugar c 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hx i).add ih

lemma sweet.inv (hx : sweet c x) {p q : ℝ} (gap : q < p)
    (low : ∀ w, Low q (x w)) {a} (ha : Low q a) (err : ∀ w, Price p (x w - a)) :
    sweet c (fun w => (x w)⁻¹) := by
  have app (n : ℕ) : ∃ y, sweet c y ∧ ∀ w, Price (n*(p-q)-q) ((x w)⁻¹ - y w) := by
    induction n with
    | zero =>
      exact ⟨_, sugar c 0, fun w => by simpa using (low w).inv⟩
    | succ n ih =>
      obtain ⟨y,s,h⟩ := ih
      let v := fun w => (a - x w) * a⁻¹
      have vs := ((sugar c a).sub hx).mul (sugar c a⁻¹)
      refine ⟨_, (sugar c a⁻¹).add (vs.mul s), fun w => ?_⟩
      have eq : (x w)⁻¹ - (a⁻¹ + v w * y w) = v w * ((x w)⁻¹ - y w) := by
        dsimp [v]
        field_simp [ha.ne_zero, (low w).ne_zero]
        ring
      rw [eq]
      exact (((err w).sub_symm.mul ha.inv).mul (h w)).mono (by push_cast; linarith only)
  apply c.close
  intro r
  obtain ⟨n,hn⟩ := exists_nat_gt ((r+q)/(p-q))
  have := (div_lt_iff₀ (by linarith : 0 < p-q)).mp hn
  obtain ⟨y,s,h⟩ := app n
  refine ⟨_, s, fun w => ?_⟩
  rw [Pi.sub_apply, ← KC.ofK_sub]
  exact price_ofK_iff.mpr ((h w).mono (by linarith))

variable {ι : Type}

lemma sweet_poly (x : c.D → ι → K) (hx : ∀ i, sweet c (fun w => x w i))
    (f : MvPolynomial ι ℝ) :
    sweet c (fun w => aeval (x w) f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact sugar c _
  | add _ _ h g => simp only [map_add]; exact h.add g
  | mul_X _ i h => simp only [map_mul, aeval_X]; exact h.mul (hx i)

lemma price_poly {x : ι → K} (h : ∀ i, Price 0 (x i)) (f : MvPolynomial ι ℝ) :
    Price 0 (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [aeval_C]; exact Price.real _
  | add _ _ h g => rw [map_add]; exact h.add g
  | mul_X _ i ih =>
    rw [map_mul, aeval_X]
    simpa only [add_zero] using ih.mul (h i)

lemma near_poly {x y : ι → K} (h : ∀ i, Price 0 (x i)) (g : ∀ i, Price 0 (y i))
    {p} (u : ∀ i, Price p (x i - y i)) (f : MvPolynomial ι ℝ) :
    Price p (aeval x f - aeval y f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [aeval_C, aeval_C, sub_self]; exact Price.zero
  | add _ _ h g => rw [map_add, map_add, add_sub_add_comm]; exact h.add g
  | mul_X f i ih =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    have v := ih.mul (h i)
    have w := (price_poly g f).mul (u i)
    rw [add_zero, sub_mul] at v
    rw [zero_add, mul_sub] at w
    exact v.sub_trans w

end Slow

/-! ## Table of sessions -/

section

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
variable {n : Node b.page} {k : Kind} {U : Set (Session a)}

lemma fee50 (b : Book) : b.i 50 ≤ Wage.fee b := by
  unfold Wage.fee
  eprice [b.yr.pos]

lemma fee21 (b : Book) : b.i 21 ≤ Wage.fee b :=
  le_trans (by eprice [b.yr.pos]) (fee50 b)

lemma vault_bound (z : b.vault.set) : Price (-b.i 4) z.val.val := by
  apply Price.mono (p := -8*b.i 2) _ (by eprice [b.yr.pos])
  exact .of_mon (by rw [← J.Zed.val_abs]; exact J.Zed.le_floor.mp z.property)

lemma cash_bound (s : Session a) : Price (-b.i 4) s.cash :=
  vault_bound _

def pays (n : Node b.page) (p : PS a) := p.1.pay n p.2

lemma small (n : Node b.page) (p : PS a) : Bazaar.Small b (pays n p) := by
  intro j
  refine ⟨p.1.int_pay n p.2 j, ?_⟩
  unfold pays Session.pay Session.fill
  split
  · cases j.2
    · exact Price.one.mono (by eprice [b.yr.pos])
    · exact cash_bound _
    all_goals first
      | exact Price.zero
      | exact (price_foil _).mono (by eprice [b.yr.pos])
  · exact vault_bound _

lemma ink_pay (n : Node b.page) (p : PS a) : Ink b n (some (pays n p)) :=
  ⟨p.1.pay_head .., fun i => (small n p i).2⟩

/-- Projection to one strip, unboosted. -/
def source (n : Node b.page) (m : Strip n.kind k) (p : PS a) : Sample (Leg k) K :=
  (a.design p.1.cell n (some (pays n p))).along m.leg

/-- Boosted source; also the strike on the strip and the Taylor rail sample. -/
def target (n : Node b.page) (m : Strip n.kind k) (p : PS a) : Sample (Leg k) K :=
  (source n m p).scale (b.boost n.date)

variable [Boards] [Wicket] [FrameTheory] [Ingot] [Touch.Battery]

omit [FrameTheory] [Ingot] [Touch.Battery] in
lemma warm_strip {k'} {m : Strip k' k} (hm : m.Proper)
    {s : Sample (Leg k') K} (h : ∀ f, Warm (k:=.square) b (s.fiber f)) :
    Warm (k:=k) b (s.along m.leg) := by
  cases hm with
  | loom => exact Wicket.loom h
  | pair f => exact h f

variable {r} {s : Sprite b r} {o : Assay}

structure SessionTable (s : Sprite b r) (o : Assay)
    (n : Node b.page) (U : Set (Session a)) : Prop where
  seal' : Seal a s
  kind : n.kind = .loom ∨ n.kind = .pair
  safe : Safe n U
  cred : a.Credential s o Touch.Battery.tests
  storm : o.storm = Ingot.checks b
  focused : Focused a
  prints : Prints a n

namespace SessionTable
variable (h : SessionTable s o n U)
include h
variable {m : Strip n.kind k} {p : PS a}

lemma works (p : PS a) (hp : p.1 ∈ U) : a.works p.1.cell n.job :=
  (h.safe _ hp).1

lemma warm (hm : m.Proper) (hp : p.1 ∈ U) : Warm (k:=k) b (source n m p) :=
  warm_strip hm (h.prints.fiber (h.works p hp) (ink_pay n p))

lemma gas_low (hm : m.Proper) (hp : p.1 ∈ U) :
    Low (b.i 10) (gas (target n m p)) := by
  obtain ⟨e, he⟩ := uniform_scale (R:=K) dims k
  have w : Low (b.i 10) (gas (source n m p)) := (h.warm hm hp).fuel
  rw [target, he]
  simpa using ((h.cred.tariff.boost_low n.date).pow e).mul w

lemma sound (t : Session a) (ht : t ∈ U) : (view n t).Sound :=
  h.focused.sound t.cell n (h.safe _ ht).1 (cash_bound t)
    (scene_wide (cash := t.cash) h.cred.toVenue (h.safe _ ht).1)

lemma read (p : PS a) (hp : p.1 ∈ U) (i) : Reading b (view n p.1) (track n p i) :=
  h.focused.reads _ n _ _ (h.works p hp) (cash_bound p.1)
    (scene_wide (cash := p.1.cash) h.cred.toVenue (h.works p hp)) rfl (small n p) (p.1.cap_pay_ne p.2 rfl)

lemma see {t} (ht : t ∈ U) (i : Leg n.kind) {x y : Tags b}
    (see : ∀ k, dims.sees (dims.part i) k → x k = y k) :
    track n (t,x) i = track n (t,y) i := by
  have w (z) := h.focused.cap _ (n.ray i) (t.pay n z) (h.safe _ ht).1
  exact (w x).symm.trans ((congrArg (a.rail t.cell _) (Session.cap_pay_congr (r:=n.ray i) rfl see)).trans (w y))

lemma low_weight (hp : p.1 ∈ U) (i : Leg n.kind) :
    Low (b.i 10) (a.weight p.1.cell (n.ray i) (pays n p)) := by
  have nc : n.kind ≠ .cut := by rcases h.kind with t|t <;> simp [t]
  have ns : n.kind ≠ .star := by rcases h.kind with t|t <;> simp [t]
  obtain ⟨f,x,rfl⟩ := dims.leg_fill i nc ns
  have hw := h.prints.fiber (h.works p hp) (ink_pay n p) f
  let e : Edge .square := (false, x.1)
  let j := dims.pointPart x
  have card : 2 ≤ Fintype.card Part := by
    simpa [Dim.Part] using (le_trans (by decide : 2 ≤ 40000) dims.big)
  have long := hw.gap (.long e ⟨{j}, by simpa using card⟩)
  rw [gap, Sample.long, Finset.sum_singleton] at long
  have eq : dims.hit e j = x := dims.atStripe_row x
  rw [Sample.w, Sample.edge, Sample.along, eq] at long
  exact long

/-! ## Varying one tag -/

lemma drift_design (hp : p.1 ∈ U) {q : PS a} (eq : p.1 = q.1) (i) :
    Price (0.99*b.i 13)
      (a.design q.1.cell n (some (pays n q)) i - a.design p.1.cell n (some (pays n p)) i) := by
  refine (h.prints.close (h.works q (eq ▸ hp)) (ink_pay n q) i).sub_trans ?_
  rw [← eq]
  exact (h.prints.close (h.works p hp) (ink_pay n p) i).sub_symm

section Plots
variable {path : (tracks a).code.D → PS a} (plot : (tracks a).plot path)
include plot

section
omit h [Boards] [Wicket] [FrameTheory] [Ingot] [Touch.Battery]
variable (n)

lemma plot_session (w w') : (path w).1 = (path w').1 := by
  obtain ⟨_,_,_,rfl⟩ := plot
  rfl

lemma sweet_session (f : Session a → K) :
    sweet (tracks a).code (fun w => f (path w).1) := by
  obtain ⟨t,_,_,rfl⟩ := plot
  exact sugar _ (f t)

set_option backward.isDefEq.respectTransparency.types false in
lemma sweet_pay (j) : sweet (tracks a).code (fun w => pays n (path w) j) := by
  obtain ⟨t,u,g,rfl⟩ := plot
  unfold pays Session.pay Session.fill
  by_cases hj : j.1 = n.date
  · simp only [ite_eq_left hj]
    cases j.2 <;> try exact sugar _ _
    rename_i k
    by_cases hk : k = g
    · subst k
      simp only [Function.update_self]
      exact Trolley.coord
    · simp only [Function.update_of_ne hk]
      exact sugar _ _
  · simp only [ite_eq_right hj]
    exact sugar _ _

lemma sweet_dot (f : a.Cell → Chit b.page K) :
    sweet (tracks a).code (fun w => pays n (path w) ⬝ᵥ f (path w).1.cell) :=
  sweet_sum _ fun j => (sweet_pay n plot j).mul (sweet_session plot (fun s => f s.cell j))

lemma sweet_weight (i) :
    sweet (tracks a).code (fun w => a.weight (path w).1.cell (n.ray i) (pays n (path w))) :=
  sweet_dot n plot (fun c => (a.line c (n.ray i)).level)

lemma sweet_source (m : Strip n.kind k) (i) :
    sweet (tracks a).code (fun w => source n m (path w) i) := by
  rcases i with ⟨i,j⟩
  fin_cases j
  · exact sweet_session plot (fun s => (a.lines s.cell n (m.leg i)).vX)
  · exact sweet_session plot (fun s => (a.lines s.cell n (m.leg i)).vZ)
  · exact sweet_weight n plot (m.leg i)
end

lemma sweet_knobs (hp : ∀ w, (path w).1 ∈ U) (i v) :
    sweet (tracks a).code (fun w => knobs n (path w) i v) := by
  let r := n.ray i
  cases v
  · rename_i v; exact sweet_session plot (fun s => (view n s).germ v)
  · exact sugar _ a.lamp.τ
  · exact sweet_session plot (fun s => (a.line s.cell r).vX)
  · exact sweet_session plot (fun s => (a.line s.cell r).vZ)
  · exact (sugar _ (b.boost n.date)).mul (sweet_weight n plot i)
  · let z w := a.weight (path w).1.cell r (pays n (path w))
    let first : (tracks a).code.D := (0 : b.cup.set)
    have slow : sweet (tracks a).code (fun w => (z w)⁻¹) :=
      (sweet_weight n plot i).inv (show b.i 10 < 0.99*b.i 13 by eprice [b.yr.pos])
        (fun w => h.low_weight (hp w) i)
        (h.low_weight (hp first) i)
        (fun w => h.drift_design (hp first) (plot_session plot first w) (i,2))
    change sweet _ (fun w => (b.boost n.date * z w)⁻¹)
    simp_rw [mul_inv_rev]
    exact slow.mul (sugar _ _)
  · exact (sugar _ (a.lamp.τ^13)).mul (sweet_dot n plot (fun c => (a.line c r).shearA))
  · exact (sugar _ (a.lamp.τ^13)).mul (sweet_dot n plot (fun c => (a.line c r).shearX))
  · rename_i r' v
    exact sweet_session plot (fun s => knobs n (s,0) i (.curve r' v))

lemma sweet_gas (hp : ∀ w, (path w).1 ∈ U) (hm : m.Proper) :
    sweet (tracks a).code (fun w => (gas (target n m (path w)))⁻¹) := by
  let first : (tracks a).code.D := (0 : b.cup.set)
  have warm (w) := h.warm hm (hp w)
  have slow : sweet (tracks a).code (fun w => (gas (source n m (path w)))⁻¹) :=
    (sweet_poly _ (sweet_source n plot m) _).inv
      (show b.i 10 < 0.99*b.i 13 by eprice [b.yr.pos]) (fun w => (warm w).fuel)
      (warm first).fuel
      (fun w => near_poly (warm w).price (warm first).price (fun i =>
        h.drift_design (hp first) (plot_session plot first w) _) _)
  obtain ⟨e, he⟩ := uniform_scale (R:=K) dims k
  unfold Powers at he
  simp only [target, he, mul_inv_rev]
  exact slow.mul (sugar _ _)

end Plots

/-! ## Lifts over the table -/

lemma knobs_model (i v) : LiftsOn (fun p => knobs n p i v) {p | p.1 ∈ U} := by
  let X := {p : PS a | p.1 ∈ U}
  have t : LiftsOn (fun p => (p.1.cell, n.ray i, pays n p)) X :=
    (Session.lifts_cell LiftsOn.id.fst).pair
      ((LiftsOn.const _).pair (Session.lifts_pay n LiftsOn.id.fst LiftsOn.id.snd))
  have mod := (h.focused.knows_lifts n 0 ∅ v).comp t (fun p hp => (h.read p hp i).low.ne_zero)
  refine mod.congr (fun p _ => ?_)
  cases v <;> rfl

lemma gas_model (m : Strip n.kind k) :
    LiftsOn (fun p => gas (target n m p)) {p | p.1 ∈ U} := by
  have v (i) : LiftsOn (fun p => target n m p i) {p | p.1 ∈ U} := by
    obtain ⟨i,j⟩ := i
    fin_cases j
    · exact h.knobs_model (m.leg i) .x
    · exact h.knobs_model (m.leg i) .z
    · exact h.knobs_model (m.leg i) .weight
  unfold gas
  induction (board dims k).fuel using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact LiftsOn.const _
  | add _ _ f g => simp only [map_add]; exact f.add g
  | mul_X _ i f => simp only [map_mul, aeval_X]; exact f.mul (v i)

lemma zeta_model : Lifts (fun p : PS a => (view n p.1).ζ) :=
  (LiftsOn.const _).mul ((((Session.lifts_cash LiftsOn.id.fst).mul (.const _)).mul (.const _)).mul
    ((Session.lifts_cell LiftsOn.id.fst).post h.cred.view.C))

/-! ## The stamp -/

omit h [Wicket] [FrameTheory] [Ingot] [Touch.Battery] in
lemma stamp_ζ (n : Node b.page) (m : Strip n.kind k) (z : Dept U) :
    ((stall n m U).stamp z).zeta = (view n (file z).1).ζ := by
  change a.lamp.τ^13 * (a.currency (file z).1.cell *
    ((file z).1.pay n z.2 (n.date,.cash))) =
    a.lamp.τ^13 * (a.lensAt (file z).1.cell).tc.frequency b.ann ((file z).1.cash * b.mz)
  rw [Session.pay_cash, Atlas.currency, Touch.Chart.frequency, Touch.Chart.frequency]
  ring

/-- Control over any one knob family on the strip, by referencing
the parameter table. -/
lemma dialed (hm : m.Proper) (v : Minor.Knob dims k) :
    ∃ f : PS a → K,
      (∀ z, ((stall n m U).stamp z).values v = f (file z)) ∧
      (∀ p, p.1 ∈ U → Price (-(Wage.Stall.cost v * b.i 21)) (f p)) ∧
      LiftsOn f {p | p.1 ∈ U} ∧
      (∀ path, (tracks a).plot path → (∀ w, (path w).1 ∈ U) →
        sweet (tracks a).code (fun w => f (path w))) := by
  classical
  by_cases hz : v = .zeta
  · subst v
    refine ⟨fun p => (view n p.1).ζ, stamp_ζ n m,
      fun p _ => ?_, h.zeta_model.mono (Set.subset_univ _),
      fun _ plot _ => sweet_session plot (fun t => (view n t).ζ)⟩
    refine (h.focused.zeta p.1.cell n (view n p.1).area (cash_bound p.1)).mono ?_
    simp only [Wage.Stall.cost, Nat.cast_one, one_mul]
    eprice [b.yr.pos]
  by_cases hr : v = .reciprocal
  · subst v
    refine ⟨fun p => (gas (target n m p))⁻¹, fun _ => rfl,
      fun p hp => ?_, (h.gas_model m).inv (fun _ hp => (h.gas_low hm hp).ne_zero),
      fun _ plot hp => h.sweet_gas plot hp hm⟩
    refine (h.gas_low hm hp).inv.mono ?_
    simp only [Wage.Stall.cost, Nat.cast_one, one_mul]
    eprice [b.yr.pos]
  suffices ∃ i w, Wage.Stall.cost v = toll w ∧
      ∀ z, ((stall n m U).stamp z).values v = knobs n (file z) i w by
    obtain ⟨i,w,c,eq⟩ := this
    rw [c]
    exact ⟨_, eq, fun p hp => (h.read p hp i).knows w, h.knobs_model i w,
      fun _ plot hp => h.sweet_knobs plot hp i w⟩
  let i₀ : Leg n.kind := Classical.ofNonempty
  cases v with
  | germ t => exact ⟨i₀, .germ t, by cases t <;> rfl, fun _ => rfl⟩
  | dial d =>
    cases d with
    | tau => exact ⟨i₀, .tau, rfl, fun _ => rfl⟩
    | velocity ij =>
      rcases ij with ⟨i,j⟩
      fin_cases j
      · exact ⟨m.leg i, .x, rfl, fun _ => rfl⟩
      · exact ⟨m.leg i, .z, rfl, fun _ => rfl⟩
      · exact ⟨m.leg i, .weight, rfl, fun _ => rfl⟩
    | curve i j t => exact ⟨m.leg i, .curve j t, rfl, fun _ => rfl⟩
    | shearA i => exact ⟨m.leg i, .shearA, rfl, fun _ => rfl⟩
    | shearX i => exact ⟨m.leg i, .shearX, rfl, fun _ => rfl⟩
  | zeta | reciprocal => contradiction

/-! ## Steering the stall -/

lemma battery (p : PS a) (hp : p.1 ∈ U) (t) (ht : t ∈ Touch.Battery.tests) :
    Low (0.01*b.d) (t.value (view n p.1).germ
      (a.currency p.1.cell * pays n p (n.date,.cash))) := by
  have val : pays n p (n.date,.cash) = p.1.cash := p.1.pay_cash ..
  have ne := (h.safe _ hp).2
  have int : IntK p.1.cash := val ▸ (small n p (n.date,.cash)).1
  let c := (a.lensAt p.1.cell).tc
  have freq : a.currency p.1.cell * pays n p (n.date,.cash) =
      c.frequency b.ann (b.mz * p.1.cash) := by
    rw [val]
    unfold Atlas.currency Touch.Chart.frequency
    dsimp only [c]
    ring
  obtain ⟨chart,f,_,ok⟩ := h.cred.furnishes
  have pass : Touch.Pass Touch.Battery.tests b.ann b.lam b.mz b.w c := by
    have eye := h.cred.eye p.1.cell
    dsimp only [c, Atlas.lensAt]
    rw [ok.tc _ eye]
    exact f.pass _ ⟨rfl,rfl,High.zero,eye⟩
  rw [freq]
  exact (pass.low t ht _ ne int).mono (by rw [h.cred.ready.width, Book.fare]; eprice [b.yr.pos])

omit h [Boards] [Wicket] [FrameTheory] [Ingot] [Touch.Battery] in
lemma choose_gust {d τ cash g} {storm : Storm 2} {k'} {ls : Leg k' → Line b.page}
    {m : Strip k' k} (hm : m.Proper)
    (lit : storm.Lit b τ) (stable : storm.Stable b τ d ls g cash) :
    (tempest k storm).Lit b τ ∧ (tempest k storm).Stable b τ d (ls ∘ m.leg) g cash := by
  cases hm with
  | loom => exact ⟨lit.1, stable⟩
  | pair f => exact ⟨lit.2, stable f⟩

lemma gust (hm : m.Proper) (z : Dept U) :
    let s := stall n m U
    let g := s.tempest (tempest k) z
    g.Lit b s.τ ∧ g.Stable b s.τ s.date (s.lines z) (s.form z) (s.cash z) := by
  have := choose_gust hm (h.cred.light _) (h.cred.prepared n (h.works (file z) z.1.prop)).stable
  rw [h.storm] at this
  exact this

lemma center_price (t : Session a) (ht : t ∈ U) : Price 0 (a.middle t.cell n) := by
  have cen := (h.cred.turf (h.safe _ ht).1).center (n:=n) rfl
  intro i
  fin_cases i
  · exact Price.zero
  · exact cen 2
  · exact cen 3

lemma mark_price (p : PS a) (hp : p.1 ∈ U) (i : Leg n.kind) :
    Price 0 ((layout a n).mark i p) := by
  have c := h.center_price _ hp
  have l := (h.read p hp i).x
  intro j
  fin_cases j
  · exact (c.apply 1).sub ((l.mul (c.apply 2)).mono (by norm_num))
  · exact Price.zero

lemma sep (p : PS a) (hp : p.1 ∈ U) (i j : Leg n.kind) (ne : i ≠ j) :
    Low 0 ((track n p i).x - (track n p j).x) :=
  (h.cred.turf (h.works p hp)).slope (r:=n.ray i) (r':=n.ray j) rfl rfl
    (by simpa [Node.ray] using ne)

lemma hit (p : PS a) (hp : p.1 ∈ U) (i : Leg n.kind) :
    ((layout a n).y i).fits p ((track n p i).Y (view n p.1) ((layout a n).center p)) := by
  have tilt := (h.read p hp i).tilt
  have c := h.center_price _ hp
  intro j
  fin_cases j
  · show Price _ (a.bias p.1.cell (n.ray i) - a.bias p.1.cell (n.ray i))
    rw [sub_self]
    exact Price.zero
  · refine Price.sub (Price.sub Price.zero ?_) Price.zero
    exact (tilt.mul (c.apply 2)).mono (by rw [add_zero]; exact (widths (shift n)).pulse.le)

lemma ready (hm : m.Proper) : (stall n m U).Ready (tempest k) (m.border n U) := by
  have t := widths (shift n)
  exact {
    pos := h.cred.tariff.f
    tau := h.cred.clear.price.price
    valid z := ⟨(ink_pay n (file z)).1, (ink_pay n (file z)).2, fun j _ => (small n (file z) j).1⟩
    germ z v := by
      have c : germFee v = Minor.Rotor.order v + 1 := by cases v <;> rfl
      have g := h.focused.germ (file z).1.cell v
      rw [c, Nat.cast_add, Nat.cast_one, ← neg_mul] at g
      exact g
    cash z := h.focused.currency (file z).1.cell
    pass z := h.battery (file z) z.1.prop
    lit z := (h.gust hm z).1
    stable z := (h.gust hm z).2
    fuel z := (h.gas_low hm (p:=file z) z.1.prop).ne_zero
    spot := t.py.le
    spot_x := t.pp.trans t.dayX
    pulse := t.py_lt.le
    pulse_b := add_lt_add_left t.dayX b.clock
    xWidth := le_add_of_nonneg_right t.clock.le
    bWidth := (t.narrow.trans t.budget).le.trans (fee50 b)
    center z := h.center_price _ z.1.prop
    hit z i := by
      rw [intercept_eq]
      exact h.hit (file z) z.1.prop (m.leg i)
    x z i := (h.read (file z) z.1.prop (m.leg i)).x
    drift z i := by
      rw [drift_eq]
      have p := (h.read (file z) z.1.prop (m.leg i)).tilt
      exact p.mono (max_le (le_trans (sub_le_self _ t.py.le) t.pulse.le)
        (le_trans (sub_le_self _ ((t.py.trans t.pp).trans t.dayX).le) t.narrow.le))
    sep z i j ne := h.sep (file z) z.1.prop _ _ (hm.leg_inj.ne ne)
    walk hp := hp
    tie hp := hp
    vary hp := by
      obtain ⟨t,u,g,rfl⟩ := hp
      intro i j
      refine ⟨rfl,rfl,rfl,fun w hw => Session.pay_congr ?_⟩
      intro k eq
      cases hw.symm.trans eq
    price v z := by
      obtain ⟨_,eq,p,-⟩ := h.dialed hm v
      rw [eq]
      exact (p _ z.1.prop).mono (neg_le_neg
        (mul_le_mul_of_nonneg_left (fee21 b) (by positivity)))
    lifts v := by
      obtain ⟨_,eq,-,l,-⟩ := h.dialed hm v
      simp only [eq]
      have lf : Lifts (file (U:=U)) := LiftsOn.id.fst.val.pair LiftsOn.id.snd
      exact l.comp lf (fun z _ => z.1.prop)
    slow v {p} hp := by
      obtain ⟨_,eq,-,-,slow⟩ := h.dialed hm v
      have plot : (tracks a).plot (fun w => file (p w)) := by
        obtain ⟨t,u,g,rfl⟩ := hp
        exact ⟨t.val,u,g,rfl⟩
      simp only [eq]
      exact slow _ plot (fun w => (p w).1.prop)
  }

/-! ## Filler momenta -/

lemma conserved (hm : m.Proper) (hp : p.1 ∈ U) (e : Edge k) :
    ((target n m p).edge e).moment Finset.univ = 0 := by
  have nc : n.kind ≠ .cut := by rcases h.kind with t|t <;> simp [t]
  have ns : n.kind ≠ .star := by rcases h.kind with t|t <;> simp [t]
  obtain ⟨f,j,hj⟩ := dims.edge_fill _ nc ns (hm.not_feature e)
  let L := fun i => a.lines p.1.cell n (m.leg (dims.hit e i))
  have stitch (v) : ∑ i, (L i).level v • (L i).momentum = 0 := by
    have := ((h.cred.prepared n (h.works p hp)).fabric f j v).1
    rw [hj, Dim.bill] at this
    simpa only [hm.hit] using this
  have vec (i) : ((target n m p).edge e).p i = (L i).momentum := by
    rw [Sample.p, Sample.cost, EE.half, map_inv₀, map_ofNat, mul_comm, ← div_eq_mul_inv]
    rfl
  simp only [Sample.moment, vec]
  change ∑ i, (b.boost n.date * ∑ v, pays n p v * (L i).level v) • (L i).momentum = 0
  simp_rw [mul_smul, ← Finset.smul_sum]
  simp_rw [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, stitch, smul_zero, Finset.sum_const_zero, smul_zero]

/-! ## Aperture mesh cost -/

lemma mark_model (i) : Lifts ((layout a n).mark i) := by
  have c : Lifts (fun p : PS a => p.1.cell) := LiftsOn.id.fst.fst
  apply LiftsOn.pi
  intro j
  fin_cases j
  · exact ((c.post h.cred.read.x).apply n).sub (((c.post h.cred.read.vX).apply (n.ray i)).mul
      ((c.post h.cred.read.s).apply n))
  · exact LiftsOn.const _

omit h [Boards] [Wicket] [FrameTheory] [Ingot] [Touch.Battery] in
lemma deck_iff (b : Book) (v t) : b.DeckT v t ↔ Round b.timeUnit
    (b.yr.time.slow * b.ann.pocketUnit * b.ann.red) v t := by
  constructor
  · intro h
    exact ⟨by simpa only [Book.timeUnit, mul_assoc, mul_comm, mul_left_comm] using h.fast,
      by simpa only [mul_assoc, mul_comm, mul_left_comm] using h.slow⟩
  · intro h
    exact ⟨by simpa only [Book.timeUnit, mul_assoc, mul_comm, mul_left_comm] using h.fast,
      by simpa only [mul_assoc, mul_comm, mul_left_comm] using h.slow⟩

lemma mesh {t} (ht : OnShift b t) :
    let q := b.dayT t
    let r := b.i 1
    let w := b.loomWidths t
    0 ≤ q ∧ 0 ≤ r ∧ Price 0 (b.yr.time.slow * b.ann.pocketUnit * b.ann.red) ∧
    Price (-q) b.timeUnit ∧ Low r b.timeUnit ∧
    w.x - w.spot + (w.b - w.pulse) + ((q + r) + q) ≤ 100*b.i 1 := by
  dsimp only [Book.loomWidths]
  have rt := Book.dayT_range h.cred.tariff.f ht
  have r : 0 ≤ b.i 1 := by eprice [b.yr.pos]
  have cost : 2*b.w ≤ b.dayT t := le_trans (by rw [h.cred.ready.width, Book.fare]; eprice [b.yr.pos]) rt.1
  have u := h.cred.tariff
  refine ⟨by linarith only [u.w,cost],r,?_,?_,?_,?_⟩
  · refine ((h.seal'.slow_price.mul u.unit_price).mul u.red.price).mono ?_
    rw [h.cred.ready.width, Book.fare]
    eprice [b.yr.pos]
  · exact ((h.cred.ready.time.mul u.unit_price).mul u.red.price).mono (by linarith only [cost])
  · refine ((h.seal'.time_low.mul u.unit_low).mul u.red.low).mono ?_
    rw [h.cred.ready.width, Book.fare]
    eprice [b.yr.pos]
  · have plan := widths ht
    have d : b.narrow ≤ b.i 1 := by eprice [b.yr.pos]
    have e : b.tz ≤ b.i 1 := by eprice [b.yr.pos]
    linarith only [plan.py, plan.pp, plan.clock, plan.narrow, r, d, rt.2.trans e]

lemma supply : Supply n U where
  sound := h.sound
  ref t hp := h.center_price t hp 2
  read := h.read
  valid p hp i := Reading.scene (h.read p hp i)
  center p hp := h.center_price _ hp
  mark := h.mark_price
  ready _ := h.ready
  joint _ hm p hp := {
    sound := h.sound _ hp
    valid i := Reading.scene (h.read p hp _)
    low := (h.gas_low hm (p:=p) hp).mono (show b.i 10 ≤ b.i 50 by eprice [b.yr.pos])
    conserved := h.conserved hm hp
  }
  stamp m z := by
    unfold Taylor.stamp Wage.Stall.stamp
    congr 1
    · exact (stamp_ζ n m z).symm
    funext v
    cases v with
    | dial d => cases d <;> rfl
    | zeta => exact (stamp_ζ n m z).symm
    | _ => rfl
  setup fluent := {
    compact := compactZ_tabular
    discrete := rfl
    fluent := fluent
    mark := h.mark_model
    plots _ _ plot := by obtain ⟨_,_,_,rfl⟩ := plot; intros; rfl
    spot := ((widths (shift n)).pp.trans (widths (shift n)).dayX).le
    pulse := add_le_add_left (widths (shift n)).dayX.le _
    mesh := by
      obtain ⟨q,r,μ,f,l,g⟩ := h.mesh (shift n)
      exact ⟨_,_,_,_,q,r,μ,f,l,rfl,fun _ _ => deck_iff b _ _,g⟩
  }
  rails_see := h.see
  knobs_see hp i _ _ see := by simp only [knobs, h.see hp i see]
  knobs_lifts := h.knobs_model
  knobs_slow i v _ plot hp := h.sweet_knobs plot hp i v

end SessionTable
end

public theorem makeFocusTheory [Request] [Design] [Boards] [FrameTheory]
    [Ingot] [Touch.Battery] [Wicket] [LensTheory] [BadgeTheory] :
    FocusTheory where
  supply s hk safe := by
    obtain ⟨_,cloth,cut,storm,c⟩ := s.cred
    exact SessionTable.supply ⟨s,hk,safe,c,storm,LensTheory.focused c,BadgeTheory.prints c cloth cut _⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass.makeFocusTheory

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass
