module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeather
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Estimates on the wave operators

Converting soft/actual weather into symbol estimates on the wave systems.
Also low metric estimates and rich slabs.
See `WeatherAPI` (major consequences).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance Price
namespace Climate
open Ep (K)
open ER

/-! ### Calculating with `Soft`

The high bounds of `Soft` encode a `Band` (plus smoothness) on a one-point view.
Interpolating derivative costs up through any given order lets us derive
`Soft` estimates on combinations by testing symbol estimates (`soft`). -/

def spot (S : Scale) (x : ℋ (X 4)) : View S (X 4) :=
  ⟨fun y => @y = @x, fun _ => 1⟩

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℋ (X 4)} {n : ℕ} {f : ℋ (X 4 → F)}
    [Epoch] {R : Region} {S : Scale}

theorem band (h : Soft R S x n f) : (spot K x).Band n R.soft 0 f := by
  apply View.Band.intro
  · rintro y (hy : @y = @x)
    subst y
    exact h.tame.sym.uc
  · intro w y hy
    change @y = @x at hy
    subst y
    let r := w.length - n
    have ht := h.high (w.drop r) (by simp only [List.length_drop, r]; omega)
    have len : (w.take r).length = r :=
      List.length_take.trans (min_eq_left (Nat.sub_le _ _))
    have hw := ht.bound (w.take r)
    simp only [len, ← pds_append, List.take_append_drop, mul_comm R.soft] at hw
    simpa only [max_eq_left R.soft_pos.le, spot, one_mul] using hw.dom

end

variable [Epoch] {R : Region}

/-- A soft-bound test with reserve `n`. Takes estimates at order `len` with a cap.
We use only the low test, and one high pitch test per derivative order. -/
structure Probe (R : Region) (S : Scale) (x : ℋ (X 4)) (n : ℕ) where
  L : Scale
  lift : S.Lift L
  len : ℕ
  cap : ℋ ℝ
  supply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {m : ℕ} {f : ℋ (X 4 → F)} :
    Soft R S x m f → ∀ w : List (Fin 4), n + w.length ≤ m →
      L.g.Sym len (pds w f) x (fun _ => cap) 1

variable {S : Scale} {x : ℋ (X 4)} {n : ℕ}

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Probe.Test (t : Probe R S x n) (f : ℋ (X 4 → F)) :=
  t.L.g.Sym t.len f x (fun _ => t.cap) 1

theorem soft {f : ℋ (X 4 → F)} (l : S.Lift K) (hs : Ev (CAt ⊤ f x))
    (h : ∀ t : Probe R S x n, t.Test f) : Soft R S x n f := by
  constructor
  · apply h ⟨S, .refl, n, 1, ?_⟩
    intro E _ _ m g soft w hw
    have := soft.low.pds (l := n) w (by exact_mod_cast hw)
    simpa using this
  · have hb : (spot K x).Band n R.soft 0 f := by
      apply View.band_iff_pitch.mpr
      intro k y hy
      change @y = @x at hy
      subst y
      simp only [spot, one_mul, Real.rpow_zero]
      apply h ⟨K, l, k, K.val ^ View.pitch n R.soft k, ?_⟩
      intro E _ _ m g soft w hw
      have hg := ((band soft).lower hw).pds_free w
      simpa only [spot, one_mul, Real.rpow_zero] using hg.pitch_sym k x (show @x = @x from rfl)
    intro w hw
    have ht := View.Band.pds_free (n := 0) w (hb.lower (by omega))
    constructor
    · exact hs.mono fun hs => hs.pds w le_top
    · simpa only [spot, one_mul] using ht.sym R.soft_pos.le x (show @x = @x from rfl)

end

/-! ### Host operators -/

theorem lift (h : Weather R S x) : S.Lift K := .of_le h.le

theorem adm (h : Weather R S x) {L : Scale} (l : S.Lift L) :
    L.g.Adm (tensor R.host x) := by
  constructor
  · exact h.temporal.mono fun h => h.eventually_temporal.self_of_nhds
  · simpa only [Real.rpow_zero] using (l.bd h.size).dom

theorem input (h : Weather R S x) (t : Probe R S x 1) :
    t.Test (R.frozen.input R.host) :=
  Frozen.input_sym4 (t.supply h.host [] (by decide))
    (.pi fun i => t.supply h.host [i] (by simp))
    (.pi fun i => .pi fun j => t.supply h.host [i, j] (by simp))
    (Frozen.data_sym4 (t.supply h.aux [] (by decide))
      (.pi fun i => t.supply h.aux [i] (by simp)) .zero .zero)

def coeff : (k : Shape) → Inp ℝ → Wave.Coeff k.Idx
  | .red => Inp.eCoeff
  | .x => Inp.xCoeff
  | .c => Inp.cCoeff

omit [Epoch] in
theorem coeff_sym (k : Shape) {G : Gauge} {u : ℕ∞} {c : ℋ (Fin 4 → ℝ)}
    {j : ℋ (X 4 → Inp ℝ)}
    (hj : G.Sym u j x c 1) (hg : G.Adm (unpack (j x).g)) :
    G.Sym u (fun y => coeff k (j y)) x c 1 := by
  cases k with
  | red => exact (Inp.eCoeff_twin hj.twin hg hg).left
  | x => exact (Inp.xCoeff_twin hj.twin hg hg).left
  | c => exact (Inp.cCoeff_twin hj.twin hg hg).left

theorem smooth (h : Weather R S x) (k : Shape) {g : ℋ TenF}
    (hg : Ev (CAt ⊤ g x)) (ht : Ev (TemporalAt ⊤ (tensor g) x)) :
    Ev (CAt ⊤ (k.wave R.frozen g) x) := by
  evt [hg, ht, h.aux.tame.smooth] with hg ht ha
  have hp := ht.eventually_temporal.self_of_nhds
  cases k with
  | red =>
      exact Frozen.eWave_cAt (hg.lower le_top) hp
        (Frozen.data_cAt (ha.lower le_top) (.const _) (.const _))
  | x => exact Frozen.xWave_cAt (hg.lower le_top) hp (ha.lower le_top)
  | c => exact Frozen.cWave_cAt (hg.lower le_top) hp (ha.lower le_top)

omit [Epoch] in
theorem wave_eq (k : Shape) (s : Frozen) (g : TenF) :
    k.wave s g = fun y => coeff k (s.input g y) := by cases k <;> rfl

theorem wave (h : Weather R S x) (k : Shape) :
    Soft R S x 1 (k.wave R.frozen R.host) := by
  apply soft (lift h) (smooth h k h.host.tame.smooth h.temporal)
  intro t
  simp only [wave_eq]
  exact coeff_sym k (input h t) (adm h t.lift)

theorem principal (h : Weather R S x) :
    Soft R S x 3 (fun y => Wave.wpOf (tensor R.host y)) := by
  apply soft (lift h)
  · exact (wave h .x).tame.smooth.mono fun hw => hw.fst
  intro t
  let j : ℋ (X 4 → Inp ℝ) := fun y => Inp.mk (R.host y) 0 0 0
  -- Probe the principal coefficient with no loss (set all input
  -- slots not needed for `wpOf` to zero).
  have hj : t.Test j := by
    apply Gauge.Sym.pi
    rintro (i | _ | _ | _)
    · exact (t.supply h.host [] (by decide)).apply i
    all_goals exact Gauge.Sym.zero
  exact (coeff_sym .x hj (adm h t.lift)).fst

theorem elliptic (h : Weather R S x) :
    ∃ c : ℋ ℝ, S.Bd 0 c ∧ Ev (
      let wp := Wave.wpOf (tensor R.host x)
      0 < c ∧ wp.Good ∧ ∀ ξ, ‖ξ‖^2 ≤ c * wp.quad ξ) := by
  refine ⟨temporalSize (tensor R.host x) ^ 2, ?_, ?_⟩
  · dominance only [h.size]
  · evt [(adm h .refl).temporal] with ht
    have hp : 0 < temporalSize (tensor R.host x) :=
      add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) ht.lapse_pos
    exact ⟨pow_pos hp 2, ht.wpOf_good, ht.wpOf_quad_lo⟩

/-! ### Actual operators

For `coeff_costly`, scale out derivative costs of the inputs to work
directly with the bounded-input case `coeff_sym`. -/

section Scaling
open Gauge

omit [Epoch] in
private theorem scaled (k : Shape) (s : ℝ) (j : Inp ℝ) (h : s ≠ 0) :
    rescale s (coeff k (j.scale s⁻¹)) = coeff k j := by
  have e : (j.scale s⁻¹).scale s = j := by
    funext i
    simp only [Inp.scale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_mul]
  have he (j' : Inp ℝ) : rescale s (coeff k j') = coeff k (j'.scale s) := by
    symm
    cases k with
    | red => exact j'.eCoeff_scale s
    | x => exact j'.xCoeff_scale s
    | c => exact j'.cCoeff_scale s
  rw [he, e]

omit [Epoch] in
private theorem coeff_costly (k : Shape) {d : ℝ} (hd : 0 ≤ d) {j : ℋ (X 4 → Inp ℝ)}
    (hj : ∀ i : IdI, K.Sym d (i.weight * d) (fun y => j y i) x)
    (hg : K.g.Adm (unpack (j x).g)) :
    K.Sym d (2*d) (fun y => coeff k (j y)) x := by
  let w : ℋ ℝ := K.val ^ d
  have hw := K.pow_mag d
  let q : ℋ (X 4 → Inp ℝ) := fun y => (j y).scale w⁻¹
  have hq : K.Sym d 0 q x := by
    apply Sym.pi
    intro i
    have hi : K.Bd (-d * i.weight) (w⁻¹ ^ i.weight) := (hw.inv.pow _).bd
    exact ((Sym.kconst hi).kmul (hj i)).kmono (by price)
  have eg [Cur] : (q x).g = (j x).g := by
    funext i
    simp only [q, Inp.scale, Inp.g, IdI.weight, pow_zero, one_mul]
  have ag : K.g.Adm (unpack (q x).g) := by simpa only [eg] using hg
  have h0 : K.Sym d 0 (fun y => coeff k (q y)) x := by
    simp only [Scale.Sym, Real.rpow_zero] at hq ⊢
    exact coeff_sym k hq ag
  have hr : K.Sym d (2*d) (fun y => rescale w (coeff k (q y))) x := by
    refine Sym.prodMk (h0.fst.kmono (by price only [hd])) (Sym.pi ?_)
    rintro (_ | i)
    · exact ((Sym.kconst (hw.pow 2).bd).ksmul (h0.snd.apply none)).kmono (by price)
    · exact ((Sym.kconst hw.bd).ksmul (h0.snd.apply (some i))).kmono (by price only [hd])
  have e [Cur] (y) : rescale w (coeff k (q y)) = coeff k (j y) :=
    scaled _ _ _ (Real.rpow_pos_of_pos K.pos d).ne'
  simpa only [e] using hr

theorem wave_sym (R : Region) (k : Shape) {d : ℝ} {x : ℋ (X 4)} (hd : 0 ≤ d)
    (hg : K.Sym d 0 R.actual x) (ha : K.Sym d 0 R.aux x)
    (ag : K.g.Adm (tensor R.actual x)) :
    K.Sym d (2*d) (k.wave R.frozen R.actual) x := by
  simp only [wave_eq]
  apply coeff_costly k hd (x := x) (j := R.frozen.input R.actual) _ ag
  intro i
  cases i with
  | g i => exact (hg.apply i).kmono (by simp [IdI.weight])
  | p a i => exact ((hg.kpd a).apply i).kmono (by simp [IdI.weight])
  | q a b i => exact (((hg.kpd b).kpd a).apply i).kmono (by simp [IdI.weight, two_mul])
  | data i =>
      cases i with
      | a i => exact (ha.apply i).kmono (by simpa [IdI.weight, IdD.weight] using hd)
      | da a i =>
          exact ((ha.kpd a).apply i).kmono (by simpa [IdI.weight, IdD.weight, two_mul] using hd)
      | lam => exact Sym.zero
      | f _ => exact Sym.zero

theorem wave_actual (h : Weather R S x) (k : Shape) :
    K.Tame x coarse (100*coarse) (k.wave R.frozen R.actual) := by
  refine ⟨smooth h k h.actual.smooth h.temporal_actual, ?_⟩
  have hg : K.Sym coarse 0 R.actual x := h.actual.sym
  have ha : K.Sym coarse 0 R.aux x :=
    h.aux.tame.sym.kcost (by price only [R.base_le, Ep.a_pos])
  have ag : K.g.Adm (tensor R.actual x) :=
    ⟨h.temporal_actual.mono fun hp => hp.eventually_temporal.self_of_nhds,
      by simpa only [Real.rpow_zero] using ((lift h).bd h.size_actual).dom⟩
  have hc : 0 ≤ coarse := by price only [Ep.a_pos]
  exact (wave_sym R k hc hg ha ag).kmono (by price only [hc])

end Scaling

end Climate

namespace Clock

theorem zone_bd [Epoch] (c : Clock) {R : Region} {p x : ℋ (X 4)} {d : ℋ ℝ}
    (m : c.D.Mag (-1) d) (pos : Ev (0 < d)) (hx : Ev (x ∈ (R.slab d p).zone)) :
    c.D.Bd (-0.5) (x-p) := by
  have e : Ev (‖x-p‖ ≤ √d) := by
    have e : Ev (10*d ≤ √d) := by dominance only [m, pos]
    evt [hx, e]
    obtain ⟨⟨hl, hr⟩, hx⟩ := hx
    change p 0 - 10*d < x 0 at hl
    change x 0 < p 0 + 10*d at hr
    rw [← X.cons_tail (x-p), X.norm_cons]
    change dist (X.tail x) (X.tail p) ≤ √d at hx
    rw [dist_eq_norm] at hx
    refine max_le ?_ hx
    change |x 0 - p 0| ≤ √d
    price only [e, hl, hr]
  dominance only [e, m, pos]

theorem Good.zone_safe [Epoch] {R : Region} {c : Clock} {a b : ℝ} {p : ℋ (X 4)}
    (h : c.Good R) (hp : Ev (R.safeAt (b*c.δ) p)) (hab : a < b) :
    Ev (∀ x ∈ (R.slab c.d p).zone, R.safeAt (a*c.δ) x) := by
  exact Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx =>
    h.shift hp hab (c.zone_bd c.mag c.eventual hx) (by norm_num)

end Clock

namespace Climate
open ER Seam
open Ep (K)

/-! ### Rich slabs -/

section
variable [Epoch] {R : Region} {S : Scale} {x : ℋ (X 4)}

theorem tensor_host (h : Weather R S x) : Soft R S x 3 (tensor R.host) := by
  refine soft (lift h) (h.temporal.mono fun h => h.smooth) ?_
  intro t
  exact Gauge.Sym.pi fun i => .pi fun j =>
    (t.supply h.host [] (by decide)).apply s(i, j)

theorem size (h : Weather R S x) : S.Bd 0 (Ray.size (tensor R.host) x) := by
  have f := (tensor_host h).low.drift.fderiv_one (l := 2) le_rfl
  have g := f.drift.fderiv_one (l := 1) le_rfl
  rw [Scale.Bd.zero_iff]
  exact (((Scale.Bd.zero_iff.mp h.size).add f.val.norm).add g.val.norm)

end

theorem rich' [Epoch] {R : Region} {c : Clock} {p : ℋ (X 4)} (h : c.Good R)
    {d : ℋ ℝ} (m : c.D.Mag (-1) d) (pos : Ev (0 < d))
    (hp : Ev (R.safeAt (0.4*c.δ) p)) : Rich c.S K R.soft (R.slab d p) := by
  have weather (x : ℋ (X 4)) := Forecast.weather h.scope x
  have sky (x : ℋ (X 4)) (hx : Ev (x ∈ (R.slab d p).zone)) : Weather R c.S x := by
    apply weather
    exact h.shift hp (by norm_num) (c.zone_bd m pos hx) (by norm_num)
  have atCenter : Weather R c.S p := by
    apply weather
    evt [hp, h.scope.margin.pos] with hp pos
    exact hp.mono (by linarith only [pos])
  refine {
    radius := ?_
    interval := Ev.all Set.ordConnected_Ioo
    duration := ?_
    temporal := ?_
    size := fun x hx => size (sky x hx)
    r_le_k := atCenter.le
    center := ?_
    band := ?_
  }
  · change Ev (0 < √d ∧ √d ≤ 1)
    refine (pos.mono Real.sqrt_pos.mpr).and ?_
    dominance only [m, pos]
  · have e : Ev (20*d*c.S.val ≤ √d) := by
      dominance only [h.domS, m, pos]
    evt [e]
    change ∀ s ∈ Set.Ioo _ _, ∀ t ∈ Set.Ioo _ _, _
    rintro s ⟨ls, rs⟩ t ⟨lt, rt⟩
    apply le_trans _ e
    apply mul_le_mul_of_nonneg_right _ c.S.pos.le
    rw [abs_le]
    constructor <;> linarith only [ls, rs, lt, rt]
  · apply Ev.forall_iff.mpr
    intro x
    exact Ev.imp_iff.mpr fun hx => (sky x hx).temporal
  · change K.Bd 0 (X.tail p)
    dominance only [atCenter.center]
  · intro n x hx
    have hb := band (tensor_host (sky x hx))
    exact hb.lower (by decide : 2 ≤ 3) n x (show @x = @x from rfl)

theorem rich [Epoch] {R : Region} {c : Clock} {p : ℋ (X 4)} (h : c.Good R)
    (hp : Ev (R.safeAt (0.5*c.δ) p)) : Rich c.S K R.soft (R.slab c.d p) := by
  apply rich' h c.mag c.eventual
  evt [hp, h.scope.margin.pos] with hp pos
  exact hp.mono (by linarith only [pos])

end Climate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
