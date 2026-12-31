module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Erf
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Latitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.WGeoCuspGauss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CuspUnfold

/-! # Folding a density

The interior cusp profiles in `Latitude` are folds, i.e. integrals of
the absolute-value kernel against a quadrature density. First we get
`UnfoldTheory` from that calculation. Then we develop the fold
analysis to be used for understanding the actual slopes at the
angular resolution of a packet, including conormal estimates and the
Gaussian case.

* `signal`: slope of a fold. Its derivative is exactly twice the
  one-coordinate marginal `edge`, by the fundamental theorem on
  the line.
* `Cap`: we measure approximation of fold profiles by Schwartz
  caps on the density discrepancy. The signal and every fixed
  derivative have the same approximation quality. The derivatives
  even have Schwartz tails: multiplication by the coordinate pulls
  through `edge`, and differentiation of the signal just acts on
  the density.
* Gaussian profiles: the signal for a bell of width `w` is
  `kerf (x/w)`, where `kerf` models the real error function.
* `Dial`: both optical and compensating fold profiles come from
  `shroud`, a rescaled quadrature density. The certificate
  `Dial.Clear` lets us apply these Gaussian results to it. The
  Sobolev cap estimates on qDens are straightforward because in
  polar notation qDens uses a unitary rotation and dilation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pack Wave.Mem ZoomCalc

section
variable [Zoom]

def fold (g : Y → KC) (x : K) : KC :=
  ∫ᶻ y, |x + y 1| • g y

namespace Dial

def density (p : Dial) (U V : Screen) : Y → KC :=
  ∑ j, qDens p.a p.b (U · j) (V · j)

theorem Ready.ab {p : Dial} {ℓ : K} (h : p.Ready ℓ) :
    ExactPrice 0 (p.a, p.b) := by
  have e := h.quad_exact
  rw [quad] at e
  refine ⟨⟨e.price.fst.apply 1, e.price.snd.apply 1⟩, ?_⟩
  intro g
  apply e.low
  rcases g with ⟨q, hq, x, y⟩
  refine ⟨q, hq, fun i => ?_, fun i => ?_⟩
  · fin_cases i; exact .zero; exact x
  · fin_cases i; exact .zero; exact y

theorem pair_quad (p : Dial) (z : Y × Y) :
    pairZ p.quad z = (p.a • z.1 + p.b • z.2) 1 := by
  simp [quad, pairZ_prod, pairZ_pi, Fin.sum_univ_two]

theorem Show.fold [QuadTheory] {r m : ℝ} {p : Dial} {ℓ : K} {U V : Screen}
    (h : Show r m ℓ p U V) :
    p.wavelet U V = fold (p.density U V) := by
  funext x
  have l : Lifts (fun y : Y => KC.ofK |x+y 1|) := ((LiftsOn.const x).add (LiftsOn.id.apply 1)).abs.ofK
  simp only [wavelet, sweep, Cusp.fold, density, pair_quad, kwig_pi U V, Finset.sum_apply,
    Finset.smul_sum, integralZ_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Algebra.smul_def (|_| : K)]
  exact (integralZ_mul_qDens (h.ket.band.apply j).softZ (h.bra.band.apply j).softZ l h.ab.ne_zero).symm

end Dial
end

open Dial in
theorem unfold_provider [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen]
    [ElemTheory] [ShutterTheory] [KIPTheory] [PhaseTheory] [QuadTheory] :
    UnfoldTheory := by
  constructor
  intro _ r ℓ L l f U V h hr hp hl hL hfrm valid pos freq int u ux v vx hx
  cases l
  cases hfrm
  rename_i τ β
  let p : Beacon := ⟨τ, β, f⟩
  have run : Run r 0 ℓ p U V :=
    ⟨⟨hp, hl, le_rfl, by rwa [mul_zero]⟩, by rwa [mul_zero],
     ⟨valid.time, valid.radius, freq, pos, int⟩,
     ⟨u, by rwa [neg_zero]⟩, ⟨v, by rwa [neg_zero]⟩⟩
  have t : |ℓ*h| ≤ 1 := by
    have g := ((hl.price.mul hx).high (by rwa [add_zero])).abs_lt_mon
    rw [mon_zero] at g
    exact g.le
  have e := run.land_zero hL (KS2.longitude 0 (ℓ*h))
  have i := run.land_zero hL (KS2.longitude 0 (ℓ*0))
  rw [KS2.longitude_z _ t] at e
  rw [KS2.longitude_z _ (by simp)] at i
  nth_rw 1 [mul_zero] at i
  have eq := i.scaled hx e
  rw [(run.land hL).fold] at eq
  simp only [fold, Dial.density, Finset.sum_apply, Finset.smul_sum, integralZ_sum,
    zero_add, cusp, a, b, Beacon.land_u, Beacon.land_v, Beacon.land_N,
    show (p.land L).α = 1 from rfl, one_mul] at eq
  dsimp only
  simp only [sub_smul, integralZ_sub, Finset.sum_sub_distrib, mul_div_right_comm _ f]
  exact eq

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Cusp.unfold_provider

/-! ## Signal (the slope of a fold) -/

open Filter

variable [Zoom]

def signal (g : Y → KC) (t : K) :=
  difZ (fun x => (fold g x).re) t 1

def edge (g : Y → KC) (t : K) := ∫ᶻ u, (g (-arr2 u t)).re

private theorem swapY : Cart.Reindex (fun z : K × K => arr2 z.2 z.1) := by
  let e : (Σ _ : Fin 2, Unit) ≃ (Unit ⊕ Unit) :=
    { toFun := fun i => arr2 (.inr ()) (.inl ()) i.1
      invFun := Sum.elim (fun _ => ⟨1, ()⟩) (fun _ => ⟨0, ()⟩)
      left_inv := by rintro ⟨i, _⟩; fin_cases i <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  refine ⟨e, fun z => ?_⟩
  rintro ⟨i, _⟩
  fin_cases i <;> rfl

section
variable [IntegrationTheory] {g : Y → KC}

private theorem neg_int {w : Y → K} (hw : IntegrableZ w volumeZ) :
    IntegrableZ (fun y => w (-y)) volumeZ := by
  obtain ⟨p, h⟩ := hw.boundSupport
  refine (hw.lifts.comp LiftsOn.id.neg (fun _ _ => trivial)).integrable_volumeZ ⟨p, fun y hy => ?_⟩
  simpa using (h (-y) hy).neg

private theorem swap_int {w : Y → K} (hw : IntegrableZ w volumeZ) :
    IntegrableZ (fun z : K × K => w (arr2 z.2 z.1)) volumeZ := by
  obtain ⟨p, h⟩ := hw.boundSupport
  exact (hw.lifts.comp swapY.lifts (fun _ _ => trivial)).integrable_volumeZ
    ⟨p, fun z hz => swapY.price_iff.mp (h _ hz)⟩

omit [IntegrationTheory] in
theorem fold_real (g : Y → KC) (x : K) :
    (fold g x).re = ∫ᶻ y, |x+y 1| * (g y).re := by
  simp [fold, re_integralZ]

private theorem int_re (hg : IntegrableZ g volumeZ) :
    IntegrableZ (fun y => (g y).re) volumeZ := by
  obtain ⟨p, h⟩ := hg.boundSupport
  exact hg.lifts.re.integrable_volumeZ ⟨p, fun y hy => h y fun e => hy (by simp [e])⟩

private theorem int_fold (hg : IntegrableZ g volumeZ) (x : K) :
    IntegrableZ (fun y => |x+y 1| * (g y).re) volumeZ :=
  (int_re hg).smul_left (((LiftsOn.const x).add (LiftsOn.id.apply 1)).abs)

theorem edge_nonneg (hg : IntegrableZ g volumeZ) (hp : ∀ y, 0 ≤ (g y).re) (t : K) :
    0 ≤ edge g t := by
  apply volumeZ_nonneg _ (fun _ => hp _)
  have h := swap_int (neg_int (int_re hg))
  obtain ⟨p, s⟩ := h.boundSupport
  exact (h.lifts.comp ((LiftsOn.const t).pair .id) (fun _ _ => trivial)).integrable_volumeZ
    ⟨p, fun u hu => (s (t, u) hu).snd⟩

theorem edge_total (hg : IntegrableZ g volumeZ) :
    (∫ᶻ y, g y).re = ∫ᶻ x, edge g x := by
  rw [re_integralZ, ← volumeZ_neg (int_re hg),
    ← volumeZ_reindex swapY (neg_int (int_re hg)),
    volumeZ_prod (swap_int (neg_int (int_re hg)))]
  rfl

theorem fold_edge (hg : IntegrableZ g volumeZ) (x : K) :
    (fold g x).re = ∫ᶻ t, |x-t| * edge g t := by
  have hw := int_fold hg x
  rw [fold_real, ← volumeZ_neg hw, ← volumeZ_reindex swapY (neg_int hw),
    volumeZ_prod (swap_int (neg_int hw))]
  simp only [edge, Pi.neg_apply, arr2_1, sub_eq_add_neg, integralZ_const_mul]

variable [GenericTheory]

theorem edge_int (hg : IntegrableZ g volumeZ) :
    IntegrableZ (edge g) volumeZ := by
  have h := swap_int (neg_int (int_re hg))
  apply integrableZ_integralZ
  · rw [volumeZ_set, Set.univ_prod_univ]
    exact h.lifts
  · rw [volumeZ_set, Set.univ_prod_univ]
    exact h.support

omit [GenericTheory] in
private theorem abs_decomp {w : K → K} (hw : IntegrableZ w volumeZ) :
    ∃ a l k, ∀ x : K,
      (∫ᶻ t, |x-t| * w t) =
        x*l + k + 2 * (x*(∫ᶻ t in a..x, w t) - (∫ᶻ t in a..x, t*w t)) := by
  obtain ⟨p, h⟩ := hw.boundSupport
  let b := mon (p-1)
  let a := -b
  have supp (t) (ht : w t ≠ 0) : a < t ∧ t < b :=
    abs_lt.mp ((h t ht).high (sub_lt_self _ one_pos)).abs_lt_mon
  refine ⟨a, -(∫ᶻ t in a..b, w t), ∫ᶻ t in a..b, t*w t, fun x => ?_⟩
  let f (t) := (|x-t| + (x-t))*w t
  have lf : Lifts f :=
    let u := (LiftsOn.const x).sub LiftsOn.id
    (u.abs.add u).mul hw.lifts
  have rhs : (∫ᶻ t in x..b, f t) = 0 := by
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    intro t ht
    dsimp only [f]
    by_cases h0 : w t = 0
    · rw [h0, mul_zero]
    rw [boxZ_set_k, Set.mem_uIcc] at ht
    have le := ht.elim (fun g => g.1) (fun g => ((supp t h0).2.not_ge g.1).elim)
    rw [abs_of_nonpos (sub_nonpos.mpr le), neg_add_cancel, zero_mul]
  have eq : (∫ᶻ t in a..b, f t) = (∫ᶻ t in a..x, 2*(x*w t - t*w t)) := by
    rw [← boxZ_add_k (b := x) (lf.mono (Set.subset_univ _)), rhs, add_zero]
    refine integralZ_congr (fun t ht => ?_)
    dsimp only [f]
    by_cases h0 : w t = 0
    · rw [h0]; ring
    rw [boxZ_set_k, Set.mem_uIcc] at ht
    have le := ht.elim (fun g => g.2) (fun g => ((supp t h0).1.not_ge g.2).elim)
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    ring
  rw [volumeZ_eq_boxZ (a := a) (b := b)]
  · simp only [f, add_mul, sub_mul, integralZ_add, integralZ_sub, integralZ_const_mul] at eq
    linear_combination eq
  · exact ((LiftsOn.const x).sub LiftsOn.id).abs.mul hw.lifts
  · exact fun _ => neg_le_self (mon_pos _).le
  · intro t ht
    rw [boxZ_set_k, Set.mem_uIcc]
    have ⟨u, v⟩ := supp t (right_ne_zero_of_mul ht)
    exact .inl ⟨u.le, v.le⟩

theorem signal_bundle (hg : IntegrableZ g volumeZ) :
    (∀ t, HasDifZ (fun x => (fold g x).re) t 1 (signal g t)) ∧
    (∀ t, HasDifZ (signal g) t 1 (2*edge g t)) ∧
    Lifts (signal g) := by
  have hh := edge_int hg
  have l : Lifts (edge g) := hh.lifts
  obtain ⟨a, b, k, h⟩ := abs_decomp hh
  have d0 t := hasDifZ_primitive (a := a) (b := t) l (Set.subset_univ _) .univ
  have d (t) : HasDifZ (fun x => (fold g x).re) t 1 (b + 2*(∫ᶻ u in a..t, edge g u)) := by
    simp only [fold_edge hg, h]
    have d1 := hasDifZ_primitive (a := a) (b := t) (LiftsOn.id.mul l) (Set.subset_univ _) .univ
    have d2 := (HasDifZ.const 2).mul ((HasDifZ.id.mul (d0 t)).sub d1)
    have d3 := ((HasDifZ.id.mul (.const b)).add (.const k)).add d2
    refine d3.congr_value ?_
    ring
  rw [show signal g = _ from funext (fun t => (d t).difZ)]
  refine ⟨d, fun t => ?_, ?_⟩
  · have z := (HasDifZ.const b).add ((HasDifZ.const 2).mul (d0 t))
    exact z.congr_value (by ring)
  · exact (LiftsOn.const b).add ((LiftsOn.const 2).mul
      (liftsOn_boxZ (LiftsOn.const a) .id
        (l.comp LiftsOn.id.snd (fun _ _ => trivial))))

theorem signal_has (hg : IntegrableZ g volumeZ) (t : K) :
    HasDifZ (fun x => (fold g x).re) t 1 (signal g t) :=
  (signal_bundle hg).1 t

theorem signal_d (hg : IntegrableZ g volumeZ) (t : K) :
    HasDifZ (signal g) t 1 (2*edge g t) :=
  (signal_bundle hg).2.1 t

theorem signal_abs (hg : IntegrableZ g volumeZ) (t : K) :
    |signal g t| ≤ ∫ᶻ y, (g y).abs := by
  have h : IntegrableZ (fun y => (g y).abs) volumeZ := by
    obtain ⟨p, h⟩ := hg.boundSupport
    exact hg.lifts.norm.integrable_volumeZ ⟨p, fun y hy => h y fun e => hy (by simp [e])⟩
  apply slope_bound (signal_has hg t) (volumeZ_nonneg h fun _ => KC.abs_nonneg _)
  intro x z
  rw [fold_real, fold_real, ← integralZ_sub, ← integralZ_const_mul]
  refine integralZ_mono ((int_fold hg x).sub (int_fold hg z))
    (h.smul_left (.const |x-z|)) (fun y _ => ?_)
  rw [← sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul (by simpa using abs_abs_sub_abs_le_abs_sub (x+y 1) (z+y 1))
    (KC.abs_re_le_abs _) (abs_nonneg _) (abs_nonneg _)

theorem signal_add {f : Y → KC} (hf : IntegrableZ f volumeZ)
    (hg : IntegrableZ g volumeZ) (t : K) :
    signal (f+g) t = signal f t + signal g t := by
  apply HasDifZ.difZ
  simp only [fold, Pi.add_apply, smul_add, integralZ_add, KC.add_re]
  exact (signal_has hf t).add (signal_has hg t)

theorem signal_smul (hg : IntegrableZ g volumeZ) (c t : K) :
    signal (c • g) t = c * signal g t := by
  conv_lhs =>
    unfold signal
    simp only [fold_real, Pi.smul_apply, KC.smul_re, mul_left_comm _ c, integralZ_const_mul]
    simp only [← fold_real]
  exact (((HasDifZ.const c).mul (signal_has hg t)).congr_value (by ring)).difZ

theorem signal_zero_of_even (hg : IntegrableZ g volumeZ) (he : ∀ y, g (-y) = g y) :
    signal g 0 = 0 := by
  have e (x) : (fold g (-x)).re = (fold g x).re := by
    rw [fold_real, ← volumeZ_neg (int_fold hg _), fold_real]
    simp only [Pi.neg_apply, ← neg_add, abs_neg, he]
  have d := signal_has hg 0

  have u := d.uniq ((d.dir_smul (-1)).congr_line
    (Eventually.of_forall fun t => by simpa using e t))
  rw [neg_one_smul] at u
  exact eq_zero_of_neg_eq u.symm

/-! ## Commuting derivatives -/

def windward : Y := arr2 0 (-1)
def blow (g : Y → KC) (y : Y) := difZ g y windward

variable [ArcTheory]

omit [GenericTheory] in
theorem signal_fold (h : Band 0 g) (x : K) :
    Arc (fun t => fold g (x+t)) ∧ signal g x = (fold (blow g) x).re := by
  have p : Price 0 windward := by
    intro i; fin_cases i; exact .zero; exact Price.one.neg
  let w (t : K) (y : Y) := |x + y 1| • g (y+t • windward)
  have a : ∀ y ∈ volumeZ.set, Arc (fun t => w t y) := fun y _ =>
     (Arc.const _).smul
      (h.hol y ((Arc.const _).add (Arc.id.smul (.const _))) fun t ht => by
        rw [disc, Set.mem_ofPred_eq, add_sub_cancel_left]
        change High 0 t at ht
        zprice [ht, p])
  have i : ∀ t ∈ delta, IntegrableZ (w t) volumeZ :=
    (fun t _ => (h.softZ.translate _).integrableZ.smul_left
      (((LiftsOn.const x).add (LiftsOn.id.apply 1)).abs))
  have b := hasDifZ_integralZ_arc 1 a i zero_mem_delta

  have d (y) : difZ (fun t => w t y) 0 1 = |x+y 1| • blow g y := by
    apply HasDifZ.difZ
    apply HasDifZ.const_smul
    exact ((h.holAt y).hasDifZ windward).congr_line (Eventually.of_forall fun t => by simp)
  simp only [d] at b
  have e : (fun t => fold g (x+t)) = (fun t => integralZ volumeZ (w t)) := by
    funext t
    rw [fold,
      ← volumeZ_translate (t • windward)
        (h.softZ.integrableZ.smul_left (((LiftsOn.const _).add (LiftsOn.id.apply 1)).abs))]
    refine integralZ_congr fun y _ => ?_
    rw [show x+t+(y+t • windward) 1 = x+y 1 by
      simp [windward]; ring]
  refine ⟨e.symm ▸ arc_integralZ a i, ?_⟩
  rw [← e] at b
  have u : HasDifZ (fold g) x 1 (fold (blow g) x) :=
    b.congr_line (Eventually.of_forall fun t => by rw [zero_add])
  exact (u.linear KC.reₗ).difZ

theorem signal_hol (h : Band 0 g) (x : K) : Hol (signal g) (disc 0 x) := by
  rw [funext (fun y => (signal_fold h y).2)]
  intro t ht d
  have e := (signal_fold (h.difZ windward) x).1.comp (ht.sub (.const x)) (fun _ w => d w)
  simp only [add_sub_cancel] at e
  exact e.re

theorem has_signal_blow (h : Band 0 g) (x : K) :
    HasDifZ (signal g) x 1 (signal (blow g) x) := by
  rw [funext (fun y => (signal_fold h y).2)]
  exact signal_has (h.difZ _).softZ.integrableZ x

theorem signal_blow (h : Band 0 g) (x : K) :
    signal (blow g) x = 2 * edge g x :=
  (has_signal_blow h x).uniq (signal_d h.softZ.integrableZ x)

end

/-! ## Conormal estimates from Schwartz bounds -/

open Ultra

variable {g f : Y → KC} {b : Budget} {x y : K}

abbrev Cap (b : Budget) (x : K) (g : Y → KC) := SchwartzCap b x g

namespace Cap

variable [SobTheory]

theorem mk (h : Band 0 g) (p : ∀ j, sob j g ≲ₖ[b] x) : Cap b x g :=
  schwartzCap_iff_sob.mpr ⟨h, p⟩

theorem sobs (h : Cap b x g) : ∀ j, sob j g ≲ₖ[b] x :=
  (schwartzCap_iff_sob.mp h).2

theorem widen (h : Cap b x g) (e : x ≲ₖ[b] y) : Cap b y g :=
  mk h.band fun j => (h.sobs j).trans e

theorem relax (h : Cap b x g) {b' : Budget} (e : b ≤ b') : Cap b' x g :=
  mk h.band fun j => (h.sobs j).mono e

theorem add (h : Cap b x g) (k : Cap b x f) : Cap b x (g + f) :=
  mk (h.band.add k.band) fun j =>
    (KBound.of_le (sob_nonneg ..) (sob_add_le h.band.softZ k.band.softZ j)).trans
      ((h.sobs j).add (k.sobs j))

theorem scale (h : Cap b x g) {c : K} (hc : c ≲ₖ[b] y) :
    Cap b (y*x) (c • g) :=
  mk (h.band.const_smul c) fun j => by
    rw [sob_smulK]
    exact hc.abs.mul (h.sobs j)

theorem mul (h : Cap b x g) (k : Cap b y f) : Cap b (x*y) (g*f) :=
  mk (h.band.mul k.band) fun j =>
    ((sob_mul h.band.softZ k.band.softZ j).mono b.base_le).trans
      ((h.sobs _).mul (k.sobs _))

open scoped ComplexConjugate in
theorem conjugate (h : Cap b x g) : Cap b x (fun z => conj (g z)) :=
  mk h.band.conj (fun j => by rw [sob_conj h.band.softZ]; exact h.sobs _)

theorem coord (h : Cap b x g) : Cap b x (fun z => z 1 • g z) :=
  mk (h.band.smul_of_right (LiftsOn.id.apply 1) (fun _ => Hol.id.apply 1)) fun j =>
    ((sob_coord h.band.softZ j _).mono b.base_le).trans (h.sobs _)

variable [IntegrationTheory] [GenericTheory]

theorem signal_bound (h : Cap b x g) (t : K) : signal g t ≲ₖ[b] x :=
  (KBound.of_abs_le ((signal_abs h.band.softZ.integrableZ t).trans
    (le_abs_self _))).trans
    (((l1_sob h.band.softZ).mono b.base_le).trans (h.sobs _))

variable [ArcTheory]

theorem blow_cap (h : Cap b x g) : Cap b x (blow g) := by
  refine mk (h.band.difZ windward) fun j => ?_
  have s := sob_dif h.band.softZ j windward
  have w : knorm windward = 1 := by
    simp [windward, knorm, pairZ_pi, Fin.sum_univ_two]
  rw [w, one_mul] at s
  exact (s.mono b.base_le).trans (h.sobs _)

private theorem weighted (h : Cap b x g) (t : K) (m : ℕ) :
    (1+|t|)^m * (2 * edge g t) ≲ₖ[b] x := by
  induction m generalizing g with
  | zero =>
    rw [pow_zero, one_mul, ← signal_blow h.band]
    exact h.blow_cap.signal_bound t
  | succ m ih =>
    rw [pow_succ', mul_assoc, add_mul, one_mul]
    refine (ih h).add ?_
    have e : edge (fun z => z 1 • g z) t = -t * edge g t := by
      simp only [edge, KC.smul_re, Pi.neg_apply, arr2_1, integralZ_const_mul]
    apply KBound.trans (y := (1+|t|)^m * _)
      (KBound.of_abs_le ?_) (ih h.coord)
    rw [e, mul_left_comm 2 (-t), mul_left_comm (_^m) (-t), abs_mul |t|, abs_mul (-t),
      abs_neg, abs_abs]

theorem iter_pos (h : Cap b x g) (t : K) (n m : ℕ) :
    (1+|t|)^m * iterZ (n+1) (signal g) t 1 ≲ₖ[b] x := by
  induction n generalizing g with
  | zero =>
    rw [iterZ_one, Pi.one_apply, (signal_d h.band.softZ.integrableZ t).difZ]
    exact h.weighted t m
  | succ n ih =>
    simp only [iterZ_succ' (n+1), Pi.one_apply, (has_signal_blow h.band _).difZ]
    exact ih h.blow_cap

theorem conormal (h : Cap b x g) (t : K) (n : ℕ) :
    (1+|t|)^n * iterZ n (signal g) t 1 ≲ₖ[b] x := by
  obtain _|n := n
  · rw [pow_zero, iterZ_zero, one_mul]; exact h.signal_bound t

  · exact h.iter_pos t _ _

theorem iter (h : Cap b x g) (t : K) (n : ℕ) :
    iterZ n (signal g) t 1 ≲ₖ[b] x := by
  obtain _|n := n
  · rw [iterZ_zero]; exact h.signal_bound t
  · simpa only [pow_zero, one_mul] using h.iter_pos t n 0

end Cap

/-! ## Gaussian folds -/

def bell (w : K) (y : Y) : KC :=
  KC.ofK ((K.pi*w^2)⁻¹ * K.exp (-pairZ y y / w^2))

def curve (w t : K) : K :=
  (K.sqrt K.pi * w)⁻¹ * K.exp (-t^2 / w^2)

variable {w : K}

theorem bell_split (w : K) (t u : K) :
    (bell w (-arr2 u t)).re = curve w t * curve w u := by
  have e (x : K) : ExpOK (-x^2/w^2) :=
    .of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  rw [curve, curve, bell, mul_mul_mul_comm, ← sq, inv_pow, mul_pow, K.sq_sqrt K.pi_pos.le,
    ← K.exp_add (e _) (e _)]
  have h : pairZ (-arr2 u t) (-arr2 u t) = t^2 + u^2 := by
    simp [pairZ_pi, Fin.sum_univ_two]; ring
  rw [h, neg_add, add_div, KC.ofK_re]

theorem bell_even (w : K) (y : Y) : bell w (-y) = bell w y := by simp [bell]

section
variable [RotateTheory] [QuadTheory]

theorem bell_quad (h : 0 < w) : bell w = qDens w 0 kVac kVac := by
  funext y
  rw [qDens_kVac (by simpa using h.ne'), bell]; simp

theorem bell_soft (h : 0 < w) : SoftZ (bell w) :=
  (bell_quad h).symm ▸ soft_qDens softZ_kVac softZ_kVac (by simpa using h.ne')

variable [IntegrationTheory]

theorem bell_edge (h : 0 < w) (t : K) :
    edge (bell w) t = curve w t := by
  let c := ∫ᶻ x, curve w x
  have e (x : K) : edge (bell w) x = curve w x*c := by
    simp only [edge, bell_split, c, integralZ_const_mul]
  have m : (∫ᶻ y, bell w y) = 1 := by
    rw [bell_quad h, integralZ_qDens softZ_kVac softZ_kVac (by simpa using h.ne'), kip2_kVac]
  have a := edge_total (bell_soft h).integrableZ
  rw [m] at a
  simp only [e, integralZ_mul_const, KC.one_re] at a
  have b (y) : 0 ≤ (bell w y).re := by
    rw [bell, KC.ofK_re]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg K.pi_pos.le (sq_nonneg _))) (K.exp_nonneg
      (.of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pairZ_self_nonneg _))
        (sq_nonneg _))))
  have d := edge_nonneg (bell_soft h).integrableZ b 0
  rw [e, curve, zero_pow (by decide), neg_zero, zero_div, K.exp_zero, mul_one] at d
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_right d
    (inv_pos.mpr (mul_pos (K.sqrt_pos.mpr K.pi_pos) h))
  have : c = 1 := (sq_eq_sq₀ hc zero_le_one).mp (by rw [sq, one_pow]; exact a.symm)
  rw [e, this, mul_one]

end

def kerf : K → K := shadowZ K K erf

section
variable [TransferTheory]
open scoped Real

theorem model_erf : ModelsOn kerf erf Set.univ := by
  apply models_shadowZ_of_first
  intro _ _ x _
  refine ⟨(Moderate.const 1).of_bound (.of_le (Ev.of_forall (norm_nonneg _)) ?_),
    Ev.of_forall (hasDerivAt_erf _).differentiableAt,
    (Moderate.const (2/√π)).of_bound (.of_le (Ev.of_forall (norm_nonneg _)) ?_)⟩
  · exact Ev.of_forall (by intro; exact (abs_erf_lt_one x).le)
  apply Ev.of_forall
  intro
  rw [← toSpanSingleton_deriv, deriv_erf]

  rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

theorem reads_erf {x : Hy ℝ} {t : K} (h : Reads t x) :
    Reads (kerf t) (erf x) :=
  model_erf trivial h

theorem lifts_erf : Lifts kerf := ⟨_, model_erf⟩

theorem kerf_zero : kerf 0 = 0 := by
  have h := reads_erf Reads.zero
  simp only [erf_zero] at h
  exact h.uniq .zero

theorem kerf_d (t : K) :
    HasDifZ kerf t 1 (2/K.sqrt K.pi * K.exp (-t^2)) := by
  refine model_erf.hasDifZ_of_first .univ .one ?_
  intro x hx
  refine ⟨Ev.of_forall (hasDerivAt_erf _).differentiableAt, ?_⟩
  simp only [fderiv_apply_one_eq_deriv, deriv_erf]
  exact ((Reads.ofNat 2).div (Reads.real Real.pi).sqrt
    (K.sqrt_pos.mpr K.pi_pos).ne').mul ((hx.pow 2).neg.exp
      (.of_nonpos (neg_nonpos.mpr (sq_nonneg _))))

open scoped Topology

omit [TransferTheory] in
private theorem tame_erf {t : K} {u : ℝ} (ht : Shadows t u) :
    TameZ erf (disc 0 t) := by
  intro z hz x hx n
  have g := contDiff_erf.of_le (show (n : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)
  refine ⟨Ev.of_forall g.contDiffAt, ?_⟩
  have s : Shadows z u := by
    simpa using ((mem_disc.mp hz).shadows.add ht)
  have e := (((g.continuous_iteratedFDeriv le_rfl).norm.tendsto u).comp (s hx)).eventually
    (gt_mem_nhds (lt_add_one _))
  exact (Moderate.const _).of_bound (.of_le (Ev.of_forall (norm_nonneg _)) (e.mono (fun _ h => h.le)))

theorem kerf_iter {t v : K} {s c : ℝ} (ht : Shadows t s) (hv : Shadows v c) (n : ℕ) :
    Shadows (iterZ n kerf t (fun _ => v))
      (iteratedFDeriv ℝ n erf s (fun _ => c)) := by
  have rv : Reads (fun _ : Fin n => v) (fun _ => rep v) := fun _ => .rep _
  refine ((model_erf.mono (Set.subset_univ _)).reads_iterZ (tame_erf ht) (.disc ..)
    (.rep t) rv).shadows ?_
  have a := ((contDiff_erf.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).tendsto s).comp
    (ht (.rep _))
  have b := hv (.rep _)
  exact a.eval (tendsto_pi_nhds.mpr fun _ => b)

theorem kerf_scaled {t : K} {s u : ℝ} (ht : Shadows t s) (hw : Shadows w u)
    (hu : u ≠ 0) (n : ℕ) :
    Shadows (iterZ n (fun x => kerf (x/w)) t 1)
      (iteratedDeriv n (fun x => erf (x/u)) s) := by
  have e : (fun x => erf (x/u)) = fun x => erf (u⁻¹*x) :=
    funext fun x => by rw [div_eq_mul_inv, mul_comm]
  rw [e, iteratedDeriv_comp_const_mul (contDiff_infty.mp contDiff_erf n)]
  dsimp only
  have e : iteratedFDeriv ℝ n erf (s/u) (fun _ => u⁻¹) = u⁻¹ ^ n * iteratedDeriv n erf (s/u) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa using (iteratedFDeriv ℝ n erf (s/u)).map_smul_univ (fun _ => u⁻¹) (fun _ => 1)
  rw [mul_comm u⁻¹ s, ← div_eq_mul_inv, ← e]
  have h := kerf_iter (ht.div hw hu) (hw.inv hu) n
  rw [← iterZ_line] at h
  change Shadows (iterZ _ _ _ (fun _ => 1)) _
  rw [← iterZ_line]
  simpa only [smul_eq_mul, mul_one, div_eq_mul_inv, add_mul] using h

theorem kerf_huge {t : K} (ht : 0 ≤ t) (hu : ¬ Limited t) : Shadows (kerf t) 1 := by
  refine (reads_erf (.rep t)).shadows (tendsto_erf_atTop.comp ?_)
  refine tendsto_atTop.mpr (fun b => ?_)
  have : K.real b < t := lt_of_not_ge fun e => hu ((Limited.real b).of_le ht e)
  exact ((Reads.real b).ev_lt (.rep t) this).mono (fun a => a.le)

theorem kerf_d_scaled (w t : K) :
    HasDifZ (fun x => kerf (x/w)) t 1 (2*curve w t) := by
  have d := (kerf_d (t/w)).dir_smul w⁻¹
  rw [smul_eq_mul, mul_one, div_pow, ← neg_div, smul_eq_mul] at d
  apply HasDifZ.congr_line (d.congr_value (by unfold curve; ring))
  exact Eventually.of_forall fun s => by simp [add_mul, div_eq_mul_inv]

theorem signal_bell [IntegrationTheory] [GenericTheory] [RotateTheory] [QuadTheory] (h : 0 < w) :
    signal (bell w) = fun x => kerf (x/w) := by
  have a := (bell_soft h).integrableZ
  have e (x) : signal (bell w) x - kerf (x/w) = signal (bell w) 0 - kerf (0/w) := by
    apply eq_of_hasDifZ_zero (f := fun t => signal (bell w) t - kerf (t/w))
    · refine ((signal_bundle a).2.2.mono (Set.subset_univ _)).sub ?_
      exact lifts_erf.comp (LiftsOn.id.div (.const _) (fun _ _ => h.ne')) (fun _ _ => trivial)
    · intro y _
      exact ((signal_d a y).sub (kerf_d_scaled w y)).congr_value (by rw [bell_edge h, sub_self])
  funext x
  rw [← sub_eq_zero, e, signal_zero_of_even a (bell_even _), zero_div, kerf_zero, sub_self]

end

/-! ## Bounds on quadrature folds -/

namespace Cap

variable [SobTheory] [QuadTheory]

theorem dil (h : Cap b x g) (hb : b ≤ thin) {s : K} (hs : s ≐ₖ[b] 1) :
    Cap b x (qDil s g) := by
  have p : ExactPrice 0 s := by rw [exactPrice_iff_ksame, mon_zero]; exact hs.mono hb
  refine mk ?_ fun j => ?_
  · simpa only [add_zero] using band_qDil h.band (by rw [neg_zero]; exact p.price) p.low
  refine ((sob_qDil h.band.softZ s j).mono b.base_le).trans ?_
  have e : |s| + |s|⁻¹ ≲ₖ[b] 1 :=
    hs.1.abs.add (by rw [← abs_inv]; simpa using hs.inv.1.abs)
  simpa only [one_pow, one_mul] using (e.pow j).mul (h.sobs j)

theorem rot (h : Cap b x g) (t : K) : Cap b x (qRot t g) :=
  mk (band_qRot h.band le_rfl t) (fun _ => by rw [sob_qRot h.band.softZ]; exact h.sobs _)

theorem dens (h : Cap b x g) (k : Cap b y f) (hb : b ≤ thin)
    {A B : K} (hs : (KC.mk A B).abs ≐ₖ[b] 1) :
    Cap b (x*y) (qDens A B g f) := by
  let s := (KC.mk A B).abs
  have p : ExactPrice 0 s := by rw [exactPrice_iff_ksame, mon_zero]; exact hs.mono hb
  obtain ⟨t, -, e⟩ := (KC.mk A B).exists_phase_Ico
  have ha : s*K.cos t = A := by simpa using congrArg KC.re e
  have hb' : s*K.sin t = B := by simpa using congrArg KC.im e
  rw [← ha, ← hb', funext (qDens_eq h.band.softZ k.band.softZ p.ne_zero t),
    mul_comm x]
  exact ((k.rot t).dil hb hs).conjugate.mul ((h.rot t).dil hb hs)

theorem dens_error (h : Cap b 1 g) (k : Cap b 1 f) (e : Cap b x (g-f))
    (hb : b ≤ thin) {A B : K} (hs : (KC.mk A B).abs ≐ₖ[b] 1) :
    Cap b x (qDens A B g g - qDens A B f f) := by
  let l := qDensLinear A B
  have rw : l g g - l f f = l (g-f) g + l f (g-f) := by
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel
  change Cap b x (l g g - l f f)
  rw [rw]
  simp only [l, qDensLinear_apply]
  exact Cap.add (by simpa only [mul_one] using e.dens h hb hs)
    (by simpa only [one_mul] using k.dens e hb hs)

end Cap

theorem tiny : Shadows x 0 ↔ x ≺ₖ 1 :=
  shadows_zero_iff.trans kstrict_one_iff.symm

theorem mild : Limited x ↔ x ≲ₖ 1 :=
  Iff.trans
    ⟨fun h => let ⟨_, e⟩ := h.bound; ⟨_, e.le⟩, fun ⟨_, h⟩ => .of_bound h⟩
    kbound_one_iff.symm

theorem repaint {c : ℝ} (h : Shadows y c) (e : x-y ≺ₖ 1) : Shadows x c := by
  simpa only [sub_add_cancel, zero_add] using (tiny.mpr e).add h

namespace Dial

def shroud (p : Dial) (U : Screen) := p.f • p.density U U
def sway (p : Dial) (U : Screen) (t : K) := (fold (p.shroud U) t).re
def hum (p : Dial) (U : Screen) := signal (p.shroud U)

variable {p : Dial} {U : Screen} {r : ℝ} {ℓ : K}

section
variable [QuadTheory]

theorem q_pos {v : Y → KC} {A B : K} (h : SoftZ v) (e : (A, B) ≠ 0) (y : Y) :
    0 ≤ (qDens A B v v y).re := by
  let z := KC.mk A B
  have hs : z.abs ≠ 0 :=
    mt KC.abs_eq_zero.mp (fun hx => e (Prod.ext
      (by simpa [z] using congrArg KC.re hx)
      (by simpa [z] using congrArg KC.im hx)))
  obtain ⟨t, -, et⟩ := z.exists_phase_Ico
  have a : z.abs*K.cos t = A := by simpa [z] using congrArg KC.re et
  have b : z.abs*K.sin t = B := by simpa [z] using congrArg KC.im et
  rw [← a, ← b, qDens_eq h h hs, mul_comm, KC.mul_conj, KC.ofK_re]
  exact KC.normSq_nonneg _

namespace Show

variable (h : Show r 0 ℓ p U U)
include h

theorem shroud_nn (y : Y) : 0 ≤ (p.shroud U y).re := by
  rw [Dial.shroud, density, Pi.smul_apply, KC.smul_re, Finset.sum_apply, KC.re_sum]
  exact mul_nonneg h.pos.le (Finset.sum_nonneg (fun i _ =>
    q_pos (h.ket.band.apply i).softZ h.ab.ne_zero y))

theorem shroud_band : Band 0 (p.shroud U) := by
  suffices h : Band 0 (p.density U U) from h.const_smul p.f
  rw [density, Finset.sum_fn]
  refine PhaseBand.sum (fun j _ => ?_)
  have e := phaseBand_qDens (h.ket.band.apply j) (h.ket.band.apply j) le_rfl h.ab
  simpa only [sub_zero, add_zero] using e

theorem sway_eq :
    p.sway U = fun t => p.f * (p.wavelet U U t).re := by
  funext t
  rw [Dial.sway, Dial.shroud, h.fold, fold_real, fold_real]
  simp only [Pi.smul_apply, KC.smul_re, mul_left_comm _ p.toBeacon.f, integralZ_const_mul]

variable [IntegrationTheory]

theorem sway_hol [PhaseTheory] (x : K) : Hol (p.sway U) (disc 0 x) := by
  rw [h.sway_eq]
  intro t ht d
  exact (Arc.const _).mul ((h.ket.hol_sweep h.bra h.quad_exact x ht d).re)

variable [GenericTheory]

theorem sway_d (t : K) : HasDifZ (p.sway U) t 1 (p.hum U t) :=
  signal_has h.shroud_band.softZ.integrableZ t

theorem hum_hol [ArcTheory] (t : K) : Hol (p.hum U) (disc 0 t) := signal_hol h.shroud_band t

theorem hum_d (t : K) : HasDifZ (p.hum U) t 1 (2*edge (p.shroud U) t) :=
  signal_d h.shroud_band.softZ.integrableZ t

variable [PhaseTheory] [ArcTheory] [KIPTheory] [RotateTheory] [ElemTheory] [LinChangeTheory]

theorem hum_abs (t : K) : |p.hum U t| ≤ p.f * knorm2 U ^ 2 := by
  have e : p.hum U t = p.f * sweepD U p.quad t := by
    apply (h.sway_d t).uniq
    rw [h.sway_eq]
    exact (h.ket.hasD h.quad_exact t).const_smul _
  rw [e, abs_mul, abs_of_pos h.pos]
  exact mul_le_mul_of_nonneg_left (h.ket.boundD h.quad_exact t) h.pos.le

theorem hum_price (t : K) : Price 0 (p.hum U t) := by
  exact Price.of_abs_le (by zprice [h.freq, h.ket.norm]) ((h.hum_abs t).trans (le_abs_self _))

end Show
end

/-- Energy-normalized states and displacement coefficients. -/
def size (p : Dial) : K := K.sqrt (|p.β| * p.f)
def toned (p : Dial) (U : Screen) (j : Fin 2) :=
  K.sqrt p.f • qDil p.size (U · j)
def first (p : Dial) := p.a / p.size
def second (p : Dial) := p.b * p.size

def gauge (p : Dial) := (KC.mk p.first p.second).abs

theorem Ready.size_pos (h : p.Ready ℓ) : 0 < p.size :=
  K.sqrt_pos.mpr (mul_pos (abs_pos.mpr h.radius.ne_zero) h.pos)

theorem Ready.test (h : p.Ready ℓ) : (p.first, p.second) ≠ 0 := by
  simp only [Ne, first, second, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    div_eq_zero_iff, mul_eq_zero, h.size_pos.ne', or_false]
  exact fun k => h.ab.ne_zero (Prod.ext k.1 k.2)

theorem Show.toned_eq [QuadTheory] (h : Show r 0 ℓ p U U) :
    p.shroud U =
      ∑ j, qDens p.first p.second (p.toned U j) (p.toned U j) := by
  rw [shroud, density, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have u := (h.ket.band.apply j).softZ
  rw [toned, qDens_smulK_left, qDens_smulK_right, qDens_qDil u u h.test h.size_pos.ne',
    ← mul_smul, ← sq, K.sq_sqrt h.pos.le, first, second,
    div_mul_cancel₀ _ h.size_pos.ne', mul_div_cancel_right₀ _ h.size_pos.ne']

/-- Small discrepancy from a Gaussian, measured in Schwartz norms on
the displacement density (hence also useful after differentiation).
The amplitude `E` can be zero. -/
structure Clear (p : Dial) (U : Screen) (E w δ : K) : Prop where
  width : 0 < w
  cap : Cap .base 1 (p.shroud U)
  err : Cap .base δ (p.shroud U - E • bell w)

/-- Std deviation times √2. -/
def sigma (p : Dial) (s : K) :=
  K.sqrt ((p.first*s)^2 + (p.second/s)^2)

theorem Ready.sigma_pos (h : p.Ready ℓ) {s : K} (hs : s ≠ 0) :
    0 < p.sigma s := by
  rw [sigma, K.sqrt_pos]
  apply lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [Ne, eq_comm, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simpa [Prod.ext_iff, hs] using h.test

def shape (E s : K) : Y → KC := K.sqrt (E/2) • qDil s kVac

theorem Ready.shape_dens [QuadTheory] [RotateTheory] (h : p.Ready ℓ)
    {E s : K} (hE : 0 ≤ E) (hs : s ≠ 0) :
    qDens p.first p.second (shape E s) (shape E s) = (E/2) • bell (p.sigma s) := by
  rw [shape, qDens_smulK_left, qDens_smulK_right, ← mul_smul, ← sq, K.sq_sqrt (div_nonneg hE zero_le_two)]
  congr 1
  funext y
  rw [qDens_qDil_kVac h.test hs, bell, sigma,
    K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

section

variable [SobTheory] [QuadTheory] {E δ : K}

theorem Show.cap (h : Show r 0 ℓ p U U) (hb : b ≤ thin)
    (hr : p.gauge ≐ₖ[b] 1) (u : ∀ j, Cap b x (p.toned U j)) :
    Cap b (x*x) (p.shroud U) := by
  rw [h.toned_eq, Fin.sum_univ_two]
  exact ((u 0).dens (u 0) hb hr).add ((u 1).dens (u 1) hb hr)

theorem Show.clear [RotateTheory] (h : Show r 0 ℓ p U U)
    (hr : p.gauge ≐ₖ 1) (hE : 0 ≤ E) {s : K} (hs : s ≠ 0)
    (u : ∀ j, Cap .base 1 (p.toned U j)) (k : Cap .base 1 (shape E s))
    (e : ∀ j, Cap .base δ (p.toned U j - shape E s)) :
    Clear p U E (p.sigma s) δ where
  width := h.sigma_pos hs
  cap := by simpa only [mul_one] using h.cap thin.base_le hr u
  err := by
    have c (j) := (u j).dens_error k (e j) thin.base_le hr
    have a := (c 0).add (c 1)
    rw [sub_add_sub_comm, h.shape_dens hE hs, ← add_smul, add_halves] at a
    rw [h.toned_eq, Fin.sum_univ_two]
    exact a

end

namespace Clear

variable [SobTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
  {E w δ : K} (h : Clear p U E w δ)
include h

theorem conormal (t : K) (n : ℕ) :
    (1+|t|)^n * iterZ n (p.hum U) t 1 ≲ₖ 1 :=
  h.cap.conormal t n

variable [RotateTheory] [QuadTheory] [TransferTheory]

theorem precision (t : K) (n : ℕ) :
    iterZ n (p.hum U) t 1 - E * iterZ n (fun x => kerf (x/w)) t 1 ≲ₖ δ := by
  let err := p.shroud U - E • bell w
  have b := (bell_soft h.width).integrableZ
  have ibe : IntegrableZ (E • bell w) volumeZ := b.smul_left (.const E)
  have e (x) : E * kerf (x/w) = p.hum U x - signal err x := by
    have c := signal_add h.err.band.softZ.integrableZ ibe x
    rw [sub_add_cancel, signal_smul b, signal_bell h.width] at c
    rw [eq_sub_iff_add_eq, hum, c, add_comm]
  have hh : HolAt (p.hum U) t := ⟨0, signal_hol h.cap.band t⟩
  have he : HolAt (signal err) t := ⟨0, signal_hol h.err.band t⟩
  by_cases eq : E = 0
  · have := h.err.iter t n
    rw [eq, zero_mul, sub_zero]
    simpa only [eq, zero_smul, sub_zero, hum] using this
  have f : HolAt (fun x => kerf (x/w)) t := by
    simpa [← e, eq] using (HolAt.const E⁻¹).mul (hh.sub he)

  simp only [← smul_eq_mul] at e ⊢
  rw [← f.iterZ_const_smul, funext e, hh.iterZ_sub he, sub_sub_cancel]
  exact h.err.iter t n

theorem center :
    difZ (p.hum U) 0 1 - E * (2 / K.sqrt K.pi / w) ≲ₖ δ := by
  have a := h.precision 0 1
  rw [iterZ_one, iterZ_one, Pi.one_apply, (kerf_d_scaled w 0).difZ] at a
  rwa [curve, zero_pow (by decide), neg_zero, zero_div, K.exp_zero, mul_one,
    ← div_eq_mul_inv, show 2 / (K.sqrt K.pi * w) = 2 / K.sqrt K.pi / w by ring] at a

theorem finite {m s : ℝ} (hm : Shadows E m) (hs : Shadows w s) (s0 : 0 < s)
    (hd : δ ≺ₖ 1) {t : K} {u : ℝ} (ht : Shadows t u) (n : ℕ) :
    Shadows (iterZ n (p.hum U) t 1) (m * iteratedDeriv n (fun x => erf (x/s)) u) :=
  repaint (hm.mul (kerf_scaled ht hs s0.ne' n)) ((h.precision _ _).trans_strict hd)

theorem huge {m : ℝ} (hm : Shadows E m) (hs : Limited w)
    (hd : δ ≺ₖ 1) {t : K} (ht : 0 ≤ t) (hu : ¬ Limited t) :
    Shadows (p.hum U t) m := by
  have he : ¬ Limited (t/w) := fun hl => hu (by
    rw [← div_mul_cancel₀ t h.width.ne']
    exact hl.mul hs)
  have z := h.precision t 0
  simp only [iterZ_zero] at z
  simpa only [mul_one] using repaint (hm.mul (kerf_huge (div_nonneg ht h.width.le) he))
    (z.trans_strict hd)

end Clear
end Dial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
