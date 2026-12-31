module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Glaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHallRender

/-!
# Rendering the equation

Assuming that we already have raw effective fields modeling those in the
zoomed calculation, here is how to pass equation accuracy between the two
levels.

* `Prize.Link.fits_of_link`: at a zoom point, pass from a raw test to
  accuracy at zoom on a slightly smaller cone. Realize tested directions
  using representatives of *unit* length on the raw side.
* `Prize.Link.test_of_link`: conversely raw test, at slightly relaxed
  price, from accuracy at zoom. Here we need to know that every raw
  direction to be tested is visible at zoom.
* For checkpoints of the compact iteration:
  * `check_of_tuck`: at zoom we verify what needs to travel to the
    next year, and this ensures the checkpoint test at real level.
    The test windows (time strip and radius) ensure every point to be
    tested is visible.
  * `entry_of_check`: assuming the checkpoint test, we can open
    zoomed accuracy to start the next year. The period argument gives
    access at any time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra Hall.TestRender

private theorem evAll {A : Type} [Finite A] {p : Hy (A → Prop)}
    (h : ∀ x : A, Ev (p x)) : Ev (∀ x : A, p x) :=
  (Filter.eventually_all (p := fun x i => @p i x)).mpr h

variable [Zoom]

namespace Prize.Link

variable {r : Prize K KC} {u : Hy (Prize ℝ ℂ)}
    {p : Plate K} {goal : Hy (Plate.Fn ℝ)}
    (L : r.Link u) (G : ModelsOn p.target goal Plate.band)
    {x : Fin 4 → K} {xs : Hy (Fin 4 → ℝ)}
    {h : Hall K} {a : Hy (Hall ℝ)}
    {m μ d : K} {μs ε : Hy ℝ} {e : ℝ}

include L G

theorem discrepancy
    {ξ : Fin 3 → K} {ps : Hy (Fin 3 → ℝ)}
    (hx : Reads x xs) (hξ : Reads ξ ps) (hu : ξ ⬝ᵥ ξ = 1) :
    Reads (p.target (x, ξ) - r.graph (x, ξ)) (goal (xs, ps) - u.graph (xs, ps)) := by
  have hb : (x, ξ) ∈ Plate.band := exactPrice_unit hu
  exact (G hb (hx.pair hξ)).sub (L.graph hb (hx.pair hξ))

theorem fits (hx : Reads x xs)
    (source : ∀ ξ : Fin 3 → K, ξ ⬝ᵥ ξ = 1 → h.Cone m x ξ →
      ∃ ps : Hy (Fin 3 → ℝ), Reads ξ ps ∧ Ev ((ps : Fin 3 → ℝ) ⬝ᵥ ps = 1 ∧ a.Cone μs xs ps))
    (test : Ev (u.Test a μs ε goal xs)) (hd : Reads d ε) (he : Price e d) :
    r.Fits h m e p x := by
  constructor
  · intro i j
    have w := ((L.density (Set.mem_univ _) hx).entry i j).norm.le hd
      (test.mono fun z => z.1 i j)
    exact price_norm_iff.mp (he.of_le (KC.abs_nonneg _) w)
  · intro ξ hu hc
    obtain ⟨ps,hξ,t⟩ := source ξ hu hc
    have w := (L.discrepancy G hx hξ hu).abs.le hd
      ((test.and t).mono fun z => z.1.2 ps z.2.1 z.2.2)
    exact price_abs_iff.mp (he.of_le (abs_nonneg _) w)

theorem test (hx : Reads x xs)
    (map : ∀ (ξ : Fin 3 → K) (ps : Hy (Fin 3 → ℝ)), Reads ξ ps →
      Ev ((ps : Fin 3 → ℝ) ⬝ᵥ ps = 1 ∧ a.Cone μs xs ps) → h.Cone m x ξ)
    (fit : r.Fits h m e p x) (hd : Reads d ε) (hp : 0 < d)
    (he : ∃ f < e, Low f d) : Ev (u.Test a μs ε goal xs) := by
  obtain ⟨f,hf,hl⟩ := he
  have pass : ∀ {b : K} {bs : Hy ℝ}, Price e b → Reads b bs → Ev ((bs : ℝ) ≤ ε) := by
    intro b bs hb hr
    have w := (le_abs_self b).trans_lt ((hb.high hf).abs_lt hl)
    rw [abs_of_pos hp] at w
    exact (hr.ev_lt hd w).mono fun z => z.le
  refine Ev.and (evAll fun i => evAll fun j => pass (fit.1 i j).norm
    ((L.density (Set.mem_univ _) hx).entry i j).norm) ?_
  refine ev_forall.mpr fun ps => ev_imp.mpr fun hu => ev_imp.mpr fun hc => ?_
  obtain ⟨ξ,hξ,t⟩ := exists_unit hu
  exact pass (fit.2 ξ t (map ξ ps hξ (hu.and hc))).abs (L.discrepancy G hx hξ t).abs

theorem fits_of_link (H : h.TestLink a)
    (hx : Reads x xs) (hr : Hall.radius x ≠ 0) (hμ : Reads μ μs) (hle : m < μ)
    (test : Ev (u.Test a μs ε goal xs)) (hd : Reads d ε) (he : Price e d) :
    r.Fits h m e p x :=
  L.fits G hx (fun _ hu hc => H.exists_unit hx hu hr hμ hc hle) test hd he

theorem test_of_link (H : h.TestLink a)
    (hx : Reads x xs) (hr : Hall.radius x ≠ 0) (hμ : Reads μ μs)
    (fit : r.Fits h μ e p x) (hd : Reads d ε) (hp : 0 < d)
    (he : ∃ f < e, Low f d) : Ev (u.Test a μs ε goal xs) :=
  L.test G hx (fun _ _ ht hc =>
    H.cone hx ht hr (exactPrice_unit (eq_unit ht (ev_and.mp hc).1)).ne_zero hμ (ev_and.mp hc).2)
    fit hd hp he

end Prize.Link

namespace Silo.Bowl

/-- Reading a scale computed by taking a real power. -/
theorem exists_rpow {x : K} {xs : Hy ℝ} (hx : Reads x xs)
    (hp : 0 < x) {p : ℝ} (he : ExactPrice p x) (s : ℝ) :
    ∃ d : K, Reads d ((xs : ℝ) ^ s) ∧ 0 < d ∧ ExactPrice (p*s) d := by
  have a : (fun [_] => (xs : ℝ)^s) ≐[thin] stepR (p*s) := by
    have e : @Eq (Hy ℝ) (stepR (p*s)) (fun [_] => stepR p ^ s) := by
      funext
      rw [stepR, stepR, ← neg_mul, Real.rpow_mul Zoom.big_pos.le]
    rw [e]
    exact Budget.SameOrder.rpow (hx.exactPrice_iff.mp he) (Budget.subpow_powers ..)
      (.const _) (hx.ev_pos hp) (.of_forall (stepR_pos _))
  obtain ⟨d,hd⟩ := ((moderate_stepR _).of_bound (a.1.mono thin_le_wide)).exists_value
  have de := hd.exactPrice_iff.mpr a
  have dn : 0 ≤ d := hd.nonneg ((hx.ev_pos hp).mono fun h => Real.rpow_nonneg h.le _)
  exact ⟨d, hd, dn.lt_of_ne de.ne_zero.symm, de⟩

variable [Request] [Design] [Forecast]

omit [Zoom] in
private theorem ppos (y : Year) (j : Year.Rank) : 0 < y.p j :=
  mul_pos (mul_pos y.f_pos (Nat.cast_pos.mpr (y.menu.pos (by decide +kernel)))) (by positivity)

variable {a : Slip} {as' : Hy (Almanac ℝ)}

theorem bar_price (L : a.Link as') (hX : 0 < a.X) (hx : ExactPrice (-a.x) a.X)
    (j : Year.Rank) :
    ∃ d : K, Reads d (bar as' j) ∧ 0 < d ∧ ExactPrice (54.5 * a.year.p j) d := by
  let u : Year := ⟨a.page, 1, zero_lt_one⟩
  have hp : a.year.p j = a.x * u.p j := by
    simp only [Year.p, Year.f, u, one_mul, mul_assoc]
  obtain ⟨d,hd,p,e⟩ := exists_rpow L.X hX hx (-(54.5 * u.p j))
  rw [neg_mul_neg, mul_left_comm a.x, ← hp] at e
  refine ⟨d, hd.congr (L.page.mono fun h => ?_), p, e⟩
  unfold bar
  rw [h]

variable {h : Hall K} {hs : Hy (Hall ℝ)}
    {reach : ℤ → (Fin 4 → K) → K}
    {rs : Hy (ℤ → (Fin 4 → ℝ) → ℝ)}
    {r : Prize K KC} {u : Hy (Prize ℝ ℂ)}
    {p : Plate K} {goal : Hy (Plate.Fn ℝ)}
    (cal : a.Link as') (hX : 0 < a.X) (hx : ExactPrice (-a.x) a.X)
    (ht : 0 < a.time.inherited)
    (geo : h.TestLink hs)
    (cover : ∀ i, ModelsOn (reach i) (rs i) Set.univ)
    (fields : r.Link u)
    (plate : ModelsOn p.target goal Plate.band)

omit [Request] [Design] [Forecast] in
private theorem reads_cut : Reads (0.975 : K) 0.975 := by
  convert Reads.real (0.975 : ℝ) using 1
  norm_num [map_ofNat]

section
include cal hX hx ht geo cover fields plate

theorem fits_of_check (H : Ev (Check as' hs rs u goal))
    (j : Year.Rank) {x : Fin 4 → K} (rlo : 2 < Hall.radius x) (rhi : Hall.radius x < 4)
    (t : |x 0| < 8 / a.time.inherited) (scan : h.Scan a.X 0.005 x)
    (low : reach ((j.val : ℤ) - 1) x ≤ 0.972) :
    r.Fits h (h.coneWidth a.X 0.005) (54.49 * a.year.p j) p x := by
  have X := Reads.rep x
  have rad := reads_radius X
  have pos : Hall.radius x ≠ 0 := (zero_lt_two.trans rlo).ne'
  have l := (Reads.ofNat 2).ev_lt rad rlo
  have h' := rad.ev_lt (.ofNat 4) rhi
  have t' := (X.apply 0).abs.ev_lt ((Reads.ofNat 8).div cal.time.inherited ht.ne') t
  have s := geo.ev_scan X cal.X .zero hX scan (by norm_num)
  have k := (cover _ (Set.mem_univ _) X).ev_lt reads_cut (low.trans_lt (by norm_num))
  obtain ⟨d,rd,_,e⟩ := bar_price cal hX hx j
  refine fields.fits_of_link plate geo X pos (geo.width cal.X .zero hX.ne')
    (coneWidth_strictAnti h hX (by norm_num)) ?_ rd
    (e.price.mono (mul_le_mul_of_nonneg_right (by norm_num) (ppos _ _).le))
  refine ((H.and (l.and h')).and (t'.and (s.and k))).mono ?_
  rintro _ ⟨⟨test,lo,hi⟩,time,s',k'⟩
  exact test j _ lo.le hi.le time.le s' k'.le

theorem check_of_tuck (H : Tuck a h reach r p) :
    Ev (Check as' hs rs u goal) := by
  refine evAll fun j => ev_forall.mpr fun xs =>
    ev_imp.mpr fun l => ev_imp.mpr fun hi => ev_imp.mpr fun t =>
    ev_imp.mpr fun s => ev_imp.mpr fun k => ?_
  obtain ⟨x,X⟩ := exists_coord
    ((Reads.ofNat 8).div cal.time.inherited ht.ne').moderate (.const 4) t hi
  have pos : Hall.radius x ≠ 0 :=
    (zero_lt_two.trans_le ((Reads.ofNat 2).le (reads_radius X) l)).ne'
  have d : (-0.01 : K) ≤ 0 := by norm_num
  have s' := geo.scan X cal.X .zero hX.ne' s
  have s'' : h.Scan a.X (-0.01) x :=
    ⟨((front_strictMono hX).monotone d).trans s'.1,
     fun hl => (s'.2 hl).trans ((rim_strictAnti hX).antitone d)⟩
  have k' := (cover _ (Set.mem_univ _) X).le reads_cut k
  have fit := (H j x s'' (k'.trans (by norm_num))).mono
    ((coneWidth_strictAnti h hX).antitone d) le_rfl
  obtain ⟨_,rd,pd,e⟩ := bar_price cal hX hx j
  exact fields.test_of_link plate geo X pos (geo.width cal.X .zero hX.ne') fit rd pd
    ⟨_, mul_lt_mul_of_pos_right (by norm_num) (ppos _ _), e.low⟩

end

/-! ## Removing the time strip by periodicity -/

section
omit [Request] [Design] [Forecast]

/-- Translate the time coordinate back onto the test strip.
Here we are considering a year with vanishing slow frequency. -/
theorem exists_shift {f μ : K} (hf : 0 < f) (hm : μ = 0) (z : K) :
    ∃ t : K, Round f μ 0 t ∧ |z + t| < 8 / f := by
  let d := (2 * K.pi) / f
  have hd : 0 < d := div_pos (mul_pos zero_lt_two K.pi_pos) hf
  obtain ⟨n,hn,l,u⟩ := IntK.exists_floor (z / d)
  refine ⟨-(n * d), ⟨?_, by simp [hm]⟩, ?_⟩
  · convert hn.neg using 1
    unfold d
    field_simp [K.pi_ne_zero]
  · rw [← sub_eq_add_neg, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp l))]
    have p : K.pi ≤ (4 : K) := by
      simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.pi_le_four
    calc
      _ < d := by
        rw [sub_lt_iff_lt_add, add_comm]
        simpa only [add_mul, one_mul] using (div_lt_iff₀ hd).mp u
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [p]) hf.le

theorem spatial_shift (x : Fin 4 → K) (t : K) :
    Hall.spatialPart (x + Pi.single 0 t) = Hall.spatialPart x := by
  funext i
  simp [Hall.spatialPart]

theorem radius_shift (x : Fin 4 → K) (t : K) :
    Hall.radius (x + Pi.single 0 t) = Hall.radius x :=
  congrArg Hall.length (spatial_shift x t)

theorem cone_shift (x : Fin 4 → K) (t : K) (μ : K) (ξ : Fin 3 → K) :
    h.Cone μ (x + Pi.single 0 t) ξ ↔ h.Cone μ x ξ := by
  simp only [Hall.Cone, Hall.signal, Hall.radial, Hall.inclination, Hall.R, radius_shift,
    spatial_shift, Hall.pPhi]
  simp

end

/-- Test fields invariant at a pure time translation; sufficient to pass
tests on the cone back along this translation. -/
structure Period (r : Prize K KC) (p : Plate K) (t : K) : Prop where
  E (x) : r.E (x + Pi.single 0 t) = r.E x
  graph : ∀ z ∈ Plate.band, r.graph (Plate.shift t z) = r.graph z
  target : ∀ z ∈ Plate.band, p.target (Plate.shift t z) = p.target z

omit [Request] [Design] [Forecast] in
theorem Period.fits {t μ : K} {x : Fin 4 → K} {e : ℝ}
    (a : Period r p t) (fit : r.Fits h μ e p (x + Pi.single 0 t)) :
    r.Fits h μ e p x := by
  refine ⟨fun i j => ?_, fun ξ hu hc => ?_⟩
  · rw [← a.E x]
    exact fit.1 i j
  · have hb : (x, ξ) ∈ Plate.band := exactPrice_unit hu
    rw [← a.graph _ hb, ← a.target _ hb]
    exact fit.2 ξ hu ((cone_shift ..).mpr hc)

omit [Forecast] in
theorem scan_shift {x : Fin 4 → K} {X θ t : K} (hx : h.Scan X θ x)
    (l : h.level (x + Pi.single 0 t) = h.level x)
    (g : h.off (x + Pi.single 0 t) = h.off x) :
    h.Scan X θ (x + Pi.single 0 t) := by
  simpa only [Hall.Scan, l, Hall.floor, radius_shift, g] using hx

include cal hX hx ht geo cover fields plate in
theorem entry_of_check (H : Ev (Check as' hs rs u goal))
    (rad : ∀ x, h.Scan a.X 0.005 x → 2 < Hall.radius x ∧ Hall.radius x < 4)
    (slow : a.time.slow = 0)
    (per : ∀ t, Round a.time.inherited a.time.slow 0 t →
      Period r p t ∧
      (∀ x, h.level (x + Pi.single 0 t) = h.level x) ∧
      (∀ x, h.off (x + Pi.single 0 t) = h.off x) ∧
      (∀ i x, reach i (x + Pi.single 0 t) = reach i x)) :
    Entry a h reach r p := by
  intro j x sc low
  obtain ⟨t,hr,b⟩ := exists_shift ht slow (x 0)
  obtain ⟨g,l,o,s⟩ := per t hr
  have scan := scan_shift sc (l x) (o x)
  obtain ⟨lo,hi⟩ := rad _ scan
  exact g.fits (fits_of_check cal hX hx ht geo cover fields plate H j lo hi
    (by simpa using b) scan (by rwa [s]))

end Silo.Bowl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
