module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.Water.Pump
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Forecast
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising

/-!
# Far deliveries and realizing the wet stages

The packet field has been placed in its group frame. We pose the field
in two ways: to the slot ambient frame and to the Main frame. In the
latter case we already incorporate factors for return. Then, in each
frame independently, we run a proxy Biot–Savart. These are the
deleted-core proxies of `CavityDisplay.BoxTheory`; the Helm law needs this
delivery to be exact at specified clearance.

Price and smooth dependence: the proxy maps need only order-zero input,
which is helpful because poses use actual composition varying with the
pose parameters. Chord estimate and oscillation below are used to
price and construct the stage on histories.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport.Raw.Water
open Set Filter Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel MemoryGeometry
open Ribbon
open scoped FastNormed FastVector

lemma join_clip {l : Leg} {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] [Zero D] {f : Clock l × B → C → D}
    (h : Continuous (fun x : (Clock l × B) × C => f x.1 x.2))
    {g : ℝ → B} {w : ℝ → C} (hg : IsCad g) (hw : IsCad w) :
    IsCad (fun t => if ht : t ∈ l.spin then f (tick ht, g t) (w t) else 0) :=
  clip_cad (k := fun t (x : B × C) => f (t, x.1) x.2)
    (h.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd))
    (hg.prod hw)

section
open scoped BoundedContinuousFunction

private def bcf : Sm 0 →ₗ[ℝ] (R3 →ᵇ R3) where
  toFun f := .ofNormedAddCommGroup f f.continuous ‖f‖ f.norm_apply_le
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_bcf (f) : ‖bcf f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr f.norm_apply_le

end

section

variable [Scale] [p : Params] {i : ℕ}

/-! ## Three proxies; in the delivery shorten one to lower grade -/

/-- The strong form at one instant; `Snip` has weaker norm on the first entry. -/
abbrev Far (i : ℕ) :=
  SolG (AmbientField.radiusHigh i) (AmbientField.P i) ×
  SolG (AmbientField.radiusLow i) (AmbientField.P i) ×
    SolG (AmbientField.radiusHigh i) (AmbientField.P i)

def shorten (i : ℕ) : Far i →L[ℝ] Snip i :=
  (SolX.castMap (scalePower_pos ..) _).prodMap (.id ..)

def tower (C : Cad (Far i)) : AmbientField.Raw.High i :=
  Cad.map _ continuous_fst C

def package : Cad (Far i) →ₗ[ℝ] Take i where
  toFun C := (AmbientField.High.rawEmbed i (tower C),
    Cad.map _ continuous_snd.fst C, Cad.map _ continuous_snd.snd C)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tower_fee (C : Cad (Far i)) : ‖tower C‖ ≤ ‖C‖ :=
  Cad.norm_le (fun t => le_trans (le_max_left ..) (C.norm_apply_le t))

variable [Separated p] [Funded i]

/-! ## Running a proxy -/

abbrev Cabin (i : ℕ) (x : R3) := ‖x‖ ≤ (Root.system i).e 218.4

/-- A priced CLM realizing the far velocity in our cabin.
`g` is ten times the gap needed; `d` is Gevrey radius. -/
structure Post (i : ℕ) (g d : ℝ) where
  map : Sm 0 →L[ℝ] SolG d (AmbientField.P i)
  fee : ‖map‖ ≤ budget i 820
  eval (f : Sm 0) {x} (hx : Cabin i x)
    (hy : ∀ y ∈ Function.support f, Cabin i y ∧ g / 10 ≤ ‖x - y‖) :
    map f x = biotSavart 0 f x

/-- Frame rule for a `Post`. We use it for each of the three posts. -/
lemma Post.exact {g d} (b : Post i g d) {M : Frame} (hM : M.seat.Bounds 10)
    (α : ℝ) (w : Wind) (hw : ∀ y ∈ Function.support w, ‖y‖ ≤ (Root.system i).e 219)
    (f : Sm 0) (hf : ∀ x, f x = (hull i).value x • α • transp M.R (w (M.space x)))
    {z} (hz : ‖M.space z‖ ≤ (Root.system i).e 218.5)
    (hgap : ∀ y ∈ Function.support w, g ≤ ‖M.space z - y‖) :
    M.seat.lin (b.map f z) = α • biotSavart 0 w (M.space z) := by
  let q : Wind := fun x => α • transp M.R (w (M.space x))
  have home (x) : ‖x‖ ≤ 10 * (‖M.space x‖ + 10) := by
    simpa only [← M.seat_place, Seat.home_place] using hM.home (M.space x)
  have supp (x) (hx : x ∈ Function.support q) :
      M.space x ∈ Function.support w := by
    intro hn; exact hx (by simp [q, hn])
  have small (x) (hx : x ∈ Function.support q) :
      ‖x‖ ≤ (hull i).r := (home x).trans (by
    change _ ≤ (Root.system i).e 218.8
    bank [hw _ (supp x hx)])
  have he : ⇑f = q := funext fun x => (hf x).trans ((hull i).smul_eq q small x)
  have post : b.map f z = biotSavart 0 f z := by
    apply b.eval f ((home z).trans (by bank [hz]))
    rw [he]
    intro y hy
    refine ⟨(small y hy).trans (by change (Root.system i).e 218.8 ≤ _; bank), ?_⟩
    rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 10)]
    refine (hgap _ (supp y hy)).trans ?_
    rw [← M.seat_place, Seat.place, Seat.place, add_sub_add_right_eq_sub, ← map_sub]
    exact M.seat.lin.le_of_opNorm_le hM.lin _
  have transform : q = α • M.l⁻¹ ^ 2 • M.vort w := by
    funext x
    rw [Pi.smul_apply, Pi.smul_apply, Frame.vort, inv_pow, inv_smul_smul₀ (pow_ne_zero _ M.ne)]
  rw [post, he, transform, biotSavart_smul, biotSavart_smul, M.bs_vort, ← M.seat_turn,
    Pi.smul_apply, Seat.turn, map_smul, Seat.lin_inv, M.seat_place]

variable [Width] [Roster] [PacketTravel.Direct] [Reservation] [Fuel i] [KernelTheory]
variable {l : Leg} {k : Crew}

theorem post_exists {g d : ℝ} (hg : 0 < g) (hl : g / 10 ≤ AmbientField.P i)
    (hd : 0 < d) (hr : crumb i * d ≤ g / 10) :
    Nonempty (Post i g d) := by
  obtain ⟨T, hT, he⟩ := CavityDisplay.BoxTheory.extend hd
    ((mul_le_mul_of_nonneg_right Fuel.box hd.le).trans hr) hl
  have hn : ‖T‖ ≤ budget i 820 :=
    hT.trans ((mul_le_mul_of_nonneg_right (Fuel.box (i := i)) Lpos.le).trans (by bank))
  have hb : 0 ≤ budget i 820 := by bank
  let T' := T.toLinearMap.comp bcf
  have h (f) : ‖T' f‖ ≤ budget i 820 * ‖f‖ :=
    (T.le_of_opNorm_le hn (bcf f)).trans (mul_le_mul_of_nonneg_left (norm_bcf f) hb)
  refine ⟨T'.mkContinuous _ h, LinearMap.mkContinuous_norm_le _ hb h, ?_⟩
  intro f x hx hy
  refine (he (bcf f) x (le_trans hx (by bank))).trans ?_
  refine CavityDisplay.BoxTheory.box_eq_bs (by positivity) ?_ (fun y h => by
    rw [dist_eq_norm]; exact (hy y h).2)
  intro y h
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_sub_le ..).trans ((add_le_add (hy y h).1 hx).trans (by bank))

def lowPost (i : ℕ) [Funded i] [Fuel i] : Post i (lowGap i) (AmbientField.radiusLow i) :=
  Classical.choice (post_exists (by bank) (by bank) (by bank) (by bank))

def highPost (i : ℕ) [Funded i] [Fuel i] : Post i (highGap i) (AmbientField.radiusHigh i) :=
  Classical.choice (post_exists (by bank) (by bank) (by bank) (by bank))

def relay (i : ℕ) [Funded i] [Fuel i] : Sm 0 × Sm 0 →L[ℝ] Far i :=
  (highPost i).map.prodMap ((lowPost i).map.prod (highPost i).map)

lemma relay_fee (x) : ‖relay i x‖ ≤ budget i 820 * ‖x‖ := by
  have h : 0 ≤ budget i 820 := by bank
  have bound {g d} (b : Post i g d) {z} (hz : ‖z‖ ≤ ‖x‖) :=
    (b.map.le_of_opNorm_le b.fee z).trans (mul_le_mul_of_nonneg_left hz h)
  exact max_le (bound _ (le_max_left ..))
    (max_le (bound _ (le_max_right ..)) (bound _ (le_max_right ..)))

/-! ## Instant of transmission -/

/-- One of the input fields of `relay`. -/
def source (t : Clock l) (q : Optic) : Holds k i grade →ₗ[ℝ] Sm 0 :=
  (Sm.lower (by decide : 0 ≤ grade)).toLinearMap.comp
    ((see (hull i) q).comp (feed t))

omit [KernelTheory] [Fuel i] in
lemma source_apply (t : Clock l) (q) (f : Holds k i grade) :
    source t q f = (see (hull i) q (feed t f)).atOrder 0 := rfl

/-- The three proxies, from input at one instant. -/
def launch (t : Clock l) (v : Vapor ℝ) : Holds k i grade →ₗ[ℝ] Far i :=
  (relay i).toLinearMap.comp ((source t (slot v)).prod (source t (wall v)))

lemma launch_apply (t : Clock l) (v) (f : Holds k i grade) :
    launch t v f = relay i (source t (slot v) f, source t (wall v) f) := rfl

omit [KernelTheory] in
lemma gentle_source {q} (hq : JetBoundOn 2 1 1 q pool (crumb i)) :
    Gentle (fun x : Clock l × pool => ⇑(source (k := k) (i := i) x.1 (q x.2))) := by
  have hu : UniformContinuous (fun v : pool => q v) :=
    CompactSpace.uniformContinuous_of_continuous
      (continuousOn_iff_continuous_domRestrict.mp
        (fun _ hv => (hq _ hv).smooth.continuousAt.continuousWithinAt))
  refine ⟨fun ht hf => ?_⟩
  exact ((feed_soft (by decide) (uniformContinuous_fst.comp ht) hf).remap (by decide) (hull i)
    (hu.comp (uniformContinuous_snd.comp ht)) (P := crumb i)
    (by bank) (fun _ => (hq _ (Subtype.property _)).norm_le)).uc

lemma gentle_launch :
    Gentle (fun x : Clock l × pool => ⇑(launch (k := k) (i := i) x.1 x.2)) :=
  ⟨fun ht hf => (relay i).uniformContinuous.comp
    (((gentle_source Fuel.slot).uc ht hf).prodMk ((gentle_source Fuel.wall).uc ht hf))⟩

lemma launch_chord (t : Clock l) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x y} (hx : x ∈ pool) (hy : y ∈ pool) {d} (hd : ‖y - x‖ ≤ d)
    {f g : Holds k i grade} {A} (hA : 1 ≤ A) (hf : ‖f‖ ≤ A) (hg : ‖g - f‖ ≤ d) :
    Along s d (budget i 870 * A) (launch t x f) (launch t y g)
      (launch t (via s x y) (via s f g)) := by
  have hd0 := (norm_nonneg _).trans hd
  have h0 : 0 ≤ budget i 840 := by bank
  have h1 : ‖feed t f‖ ≤ budget i 840 * A :=
    (feed_fee (by decide) t f).trans (mul_le_mul_of_nonneg_left hf h0)
  have h2 : ‖feed t g - feed t f‖ ≤ budget i 840 * A * d := by
    rw [← map_sub, mul_assoc]
    exact (feed_fee (by decide) t _).trans (mul_le_mul_of_nonneg_left
      (hg.trans (le_mul_of_one_le_left hd0 hA)) h0)
  simp only [launch_apply, source_apply,
    show feed t (via s f g) = via s (feed t f) (feed t g) by simp [via]]
  have h3 {q} (hq : JetBoundOn 2 1 1 q pool (crumb i)) :=
    along_see (by decide) (hull i) pool_convex hq (by bank) hs hx hy hd h1 h2
  refine (((h3 Fuel.slot).pair (h3 Fuel.wall)).map (by bank)
    (relay i).toLinearMap relay_fee).weaken hs.1 hd0 ?_
  dsimp [flex, hull]
  bank [hA]

/-! ## Exact delivery anywhere separated -/

lemma launch_eval (r : rides l k) (w : Trail l k i) (t : Clock l) {v} (hv : v ∈ pool) :
    let P := posed l i t (group v)
    Delivery r P (biotSavart 0 (emit r P w t)) v (shorten i (launch t v (tracksAt grade w t))) := by
  intro P
  let f := tracksAt grade w t
  let q := emit r P w t
  have size {p} (hp : ‖p - ident‖ ≤ 1 / 2) :
      (FrameRegistration.Raw.frame p).seat.Bounds 10 :=
    (FrameRegistration.Raw.frame_bounds (FrameRegistration.Raw.mem_goodSim.mpr hp)).mono (by norm_num)
  have small : ∀ y ∈ Function.support q, ‖y‖ ≤ (Root.system i).e 219 :=
    fun _ => posed_support (size (group_close hv))
  have far {g x} (hx : Gap r P g x) (y) (hy : y ∈ Function.support q) :
      g ≤ ‖x - y‖ := by
    obtain ⟨j, u, hu, rfl⟩ := emit_support hy
    exact hx.2 j u hu
  have hm := size (main_close hv)
  have wallPost {g d} (b : Post i g d) {z} (hz : Gap r P g ((mainFrame v).space z)) :=
    b.exact hm (1 + v.1) q small (source t (wall v) f) (fun x => by
      change see _ _ (feed t (tracksAt grade w t)) x = _
      rw [see_wall, feed_exact _ r, ← posed_eq])
      hz.1 (far hz)
  refine ⟨?_, fun hz => wallPost (lowPost i) hz, fun hz => wallPost (highPost i) hz⟩
  intro y hy
  have h : Gap r P (highGap i) (Frame.refl.space y) := by simpa using hy
  have hM : Frame.refl.seat.Bounds 10 := by
    rw [Frame.seat_refl]; exact Seat.Bounds.refl.mono (by norm_num)
  have hb := (highPost i).exact hM 1 q small (source t (slot v) f) (fun x => by
      change see _ _ (feed t (tracksAt grade w t)) x = _
      rw [see_slot, feed_exact _ r, ← posed_eq]
      simp [q, P])
      h.1 (far h)
  change (highPost i).map (source t (slot v) f) y = biotSavart 0 q y
  simpa using hb

/-! ## History version -/

/-- The strong delivery, clipped history. -/
def signals (v : Steam) (w : Trail l k i) : Cad (Far i) :=
  Cad.mk _ (join_clip (f := fun x : Clock l × pool => ⇑(launch x.1 x.2))
    gentle_launch.continuous ((isCad_vapor v).map continuous_cool) (tracks_cad w grade))

lemma signals_apply (v) (w : Trail l k i) (t) :
    signals v w t =
      if ht : t ∈ l.spin then launch (tick ht) (cool (vapor v t)) (tracksAt grade w t)
      else 0 := rfl

omit [KernelTheory] in
-- As in Pump, `bank` uses Funded even if no slack.
omit [Funded i] in
lemma package_bound (C : Cad (Far i)) : ‖package C‖ ≤ budget i 810 * ‖C‖ := by
  refine max_le (((AmbientField.High.rawEmbed i).le_of_opNorm_le Fuel.high (tower C)).trans
    (mul_le_mul_of_nonneg_left (tower_fee C) (by bank))) ?_
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg C) (by bank))
  exact max_le
    (Cad.norm_le (fun t => le_trans ((le_max_left ..).trans (le_max_right ..)) (C.norm_apply_le t)))
    (Cad.norm_le (fun t => le_trans ((le_max_right ..).trans (le_max_right ..)) (C.norm_apply_le t)))

/-- The proxy delivery compatibility form. -/
def reel (v : Steam) (w : Trail l k i) : Take i :=
  package (signals v w)

lemma reel_read (v) (w : Trail l k i) (t) :
    harvestAt (reel v w) t = shorten i (signals v w t) := rfl

lemma signals_chord {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x y} (hx : Damped l x) (hy : Damped l y) {d} (hd : ‖y - x‖ ≤ d)
    {w z : Trail l k i} {A} (hA : 1 ≤ A) (hw : ‖w‖ ≤ A) (hz : ‖z - w‖ ≤ d) :
    Along s d (budget i 870 * A) (signals x w) (signals y z)
      (signals (via s x y) (via s w z)) := by
  refine Along.test (fun t => (Cad.eval t).toLinearMap) (fun h => Cad.norm_le h) ?_
  intro t
  change Along _ _ _ (signals x w t) (signals y z t) (signals _ _ t)
  rw [signals_apply, signals_apply, signals_apply]
  split
  · next ht =>
      have hx1 := (pool_mem _).mpr (hx t ht)
      have hy1 := (pool_mem _).mpr (hy t ht)
      have hz1 := via_mem pool_convex hs hx1 hy1
      rw [cool_eq (hx t ht), cool_eq (hy t ht),
        show vapor (via s x y) t = via s (vapor x t) (vapor y t) from rfl,
        cool_eq ((pool_mem _).mp hz1)]
      exact launch_chord _ hs hx1 hy1 ((vapor_norm (y - x) t).trans hd) hA
        ((tracks_fee w t).trans hw) ((tracks_fee (z - w) t).trans hz)
  · exact Along.zero hs.1 ((norm_nonneg _).trans hd) (by bank [hA])

lemma signals_norm {v} (hv : Damped l v) (w : Trail l k i) :
    ‖signals v w‖ ≤ budget i 870 * ‖w‖ := by
  have z : signals v (0 : Trail l k i) = 0 := by
    refine Cad.ext fun t => ?_
    rw [signals_apply]
    split
    · exact map_zero _
    · rfl
  have h := (signals_chord (left_mem_Icc.mpr zero_le_one) hv hv (d := ‖w‖)
    (by simp) le_rfl (w := 0) (by simp) (z := w) (by simp)).lip
  simpa only [z, sub_zero, mul_one] using h

/-! ## Snapshot -/

lemma pair_gentle :
    Gentle (fun (a : Clock l × pool) (f : Holds k i grade) =>
      (localFlow a.1 f, shorten i (launch a.1 a.2 f))) :=
  ⟨fun ht hf => ((gentle_flow (by decide)).uc (uniformContinuous_fst.comp ht) hf).prodMk
    ((shorten i).uniformContinuous.comp (gentle_launch.uc ht hf))⟩

/-- Verifying all snapshot laws at a good index. -/
theorem snapshot : Snapshot l k i flood reel where
  shade_one := (hatch i).one
  lab_lin := flood.isLinear
  cast_chord hx hy _ hd _ _ _ hA hw hz _ hs :=
    ((signals_chord hs hx hy hd hA hw hz).map (by bank) package package_bound).weaken
      hs.1 ((norm_nonneg _).trans hd) (by bank [hA])
  lab_off := flood_off
  cast_off v w t ht := by rw [reel_read, signals_apply, dite_eq_right ht, map_zero]
  lab_fee := flood_fee
  lab_formula r w t ht j u := by
    rw [flood_eval w ht]
    exact flow_exact grade r _ (tick ht) _ _
  cast_formula r v w t ht hv := by
    rw [reel_read, signals_apply, dite_eq_left ht, cool_eq hv]
    exact launch_eval r _ (tick ht) ((pool_mem _).mpr hv)
  osc D ε hε := by
    obtain ⟨δ, hδ, hm⟩ := (pair_gentle (i := i) (l := l) (k := k)).modulus D hε
    refine ⟨δ, hδ, ?_⟩
    intro v v' w z t ht s hs hw hz h1 h2 h3 h4 h5
    have h : dist (tick ht, cool (vapor v t)) (tick hs, cool (vapor v' s)) < δ := by
      refine max_lt h3 ?_
      rw [Subtype.dist_eq, cool_eq h1, cool_eq h2]; exact h4
    rw [flood_read, flood_read]
    simp only [reel_read, flows, signals_apply, dite_eq_left ht, dite_eq_left hs]
    have hh := hm hw hz h h5
    rw [Prod.dist_eq, max_lt_iff] at hh
    exact hh

end

/-! ## Making the wet stages

Lift delivery histories to stages, priced via the chord criterion.
Also supply the extra blend quality using the Gevrey cover.
The constructions use the good indices; pad arbitrarily elsewhere.
-/

open Budget

variable [Scale] [p : Params] [Width] [Separated p]
variable {l : Leg} {k : Crew} {i : ℕ}

abbrev Input (l k) := CascadeTransport.Steam ×ₚ Track l k
abbrev Xray (l k i) := Steam × Trail l k i
variable {x : (Input l k).X} {X : ∀ i, Xray l k i}

abbrev cost := vp 929.35
abbrev Ok (x : (Input l k).X) := Warm l x.1 ∧ ‖x.2‖ ≤ fee 929.34
abbrev Ready (x : Xray l k i) := Damped l x.1 ∧ ‖x.2‖ ≤ budget i 929.341

lemma ready (ho : Ok x) (hx : Represents X x) : Ev i, Ready (X i) := by
  have h : ‖x.2‖ < Real.exp (vp 929.341) := ho.2.trans_lt (by pay)
  filter_upwards [ho.1.ev hx.1 (by norm_num : (0 : ℝ) < 1 / 4), hx.2.eventually_lt h] with i hi hi'
  exact ⟨hi, hi'.le⟩

lemma safe_ok {y} (ho : Ok x) (hy : ‖y - x‖ ≤ (Real.exp cost)⁻¹) : Ok y := by
  refine ⟨ho.1.move (le_trans (le_max_left ..) (hy.trans (by pay))), ?_⟩
  rw [← sub_add_cancel y.2 x.2]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (le_trans (le_max_right ..) (hy.trans (by pay))) ho.2)

variable [Roster] [PacketTravel.Direct] [Reservation] [KernelTheory]

open Classical in
def deliver (l k i) : Trail l k i →L[ℝ] (Near (route l)).raw i :=
  if _ : Funded i then
    if _ : Fuel i then (flood (i := i) (l := l) (k := k)).mkContinuous (wetFee i) flood_norm
    else 0
  else 0

open Classical in
def air (x : Xray l k i) : Cad (Far i) :=
  if _ : Funded i then
    if _ : Fuel i then signals x.1 x.2
    else 0
  else 0

def collect (x : Xray l k i) := package (air x)

lemma collect_eq [hf : Funded i] [hg : Fuel i] (x : Xray l k i) :
    collect x = reel x.1 x.2 := by
  rw [collect, air, dite_eq_left hf, dite_eq_left hg]
  rfl

def run (l k) : Input l k ⇝ Harvest :=
  Arrow.rising _ _ Ok (fun _ => collect)

lemma collect_chord [Funded i] [Fuel i] {x y : Xray l k i}
    (ha : Ready x) (hb : Ready y) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    Along t ‖y - x‖ (scalePower cost i) (collect x) (collect y) (collect (via t x y)) := by
  have h := snapshot.cast_chord ha.1 hb.1 (d := ‖y - x‖) (le_max_left ..) (by bank)
    ha.2 (z := y.2) (le_max_right ..) ht
  rw [collect_eq, collect_eq, collect_eq,
    show (via t x y).1 = via t x.1 y.1 from rfl,
    show (via t x y).2 = via t x.2 y.2 from rfl]
  exact h.weaken ht.1 (norm_nonneg _) (by bank)

variable [DirectOk] [Secure] [Roster.Sound] [PodLaw] [MemoryGeometry.Count]

lemma grows (ho : Ok x) (hx : Represents X x) : (fun i => collect (X i)) ≼ scalePower cost := by
  apply Growth.of_le_scalePower
  filter_upwards [eventually_funded, fueled, ready ho hx] with i hf hg hr
  rw [collect_eq]
  exact (package_bound _).trans (by bank [signals_norm hr.1 (X i).2, hr.2])

open scoped Arrow.RawVS
-- To synthesize the model norm instances for these large products.
set_option synthInstance.maxSize 1024
lemma chords (l k) : Arrow.ChordOK (Input l k) Harvest Ok (fun _ => collect) cost where
  nonneg := zero_le_one.trans (one_le_vp _)
  safe := safe_ok
  poly ho hx := (grows ho hx).polyGrowth
  chord {x y X Y} ho hy hx hr := by
    filter_upwards [eventually_funded, fueled, ready ho hx,
      ready (safe_ok ho hy) hr] with i hf hg ha hb
    refine ⟨(collect_chord ha hb (left_mem_Icc.mpr zero_le_one)).lip, fun t ht =>
      (collect_chord ha hb ht).defect.trans ?_⟩
    bank [ht.1]

lemma run_represents (ho : (run l k).Ok x) (hx : Represents X x) :
    Represents (fun i => collect (X i)) ((run l k).out x) :=
  (chords l k).rep ho hx

lemma run_blend (ho : (run l k).Ok x) : AmbientField.Blend ((run l k).out x).1 := by
  obtain ⟨X, hx⟩ := exists_represents x
  have g : (fun i => tower (air (X i))) ≼ scalePower cost := by
    apply Growth.of_le_scalePower
    filter_upwards [eventually_funded, fueled, ready ho hx] with i hf hg hr
    refine (tower_fee _).trans ?_
    rw [air, dite_eq_left hf, dite_eq_left hg]
    exact (signals_norm hr.1 _).trans (by bank [hr.2])
  exact AmbientField.High.blend g.polyGrowth (run_represents ho hx).1

lemma snaps : Ev i, ∀ l k, Snapshot l k i (deliver l k i) (fun v w => collect (v, w)) := by
  filter_upwards [eventually_funded, fueled] with i hf hg
  intro l k
  rw [deliver, dite_eq_left hf, dite_eq_left hg]
  simp only [collect_eq]
  exact snapshot

lemma run_clip (ho : (run l k).Ok x) (t : Hyper ℝ) (ht : t ∉ l.active) :
    SmTime.trace ((run l k).out x).1 t = 0 := by
  obtain ⟨T, rfl⟩ : ∃ T, Hyper.mk T = t := exists_represents t
  obtain ⟨X, hx⟩ := exists_represents x
  have he : Ev i, T i ∉ l.spin := holds_not.mpr (mt (l.mk_active T).mpr ht)
  refine (Rep.atMk (SmTime.trace_represents (run_represents ho hx).1) T).eq (Represents.zero.congr ?_)
  filter_upwards [snaps, he] with i hi ht
  exact (congrArg Prod.fst ((hi l k).cast_off (X i).1 (X i).2 ht)).symm

lemma assemble : ∃ _ : Wet, Wet.Price ∧ Wet.SnapLaw := by
  let : Wet :=
    ⟨fun l k => cLin _ _ (fun i => deliver l k i), run,
      fun l k i => deliver l k i, fun _ _ _ v w => collect (v, w)⟩

  refine ⟨inferInstance, ?_, ⟨snaps⟩⟩
  exact {
    desc := fun l k => cLin_desc_growth _ _ (f := deliver l k) (by
      apply Growth.of_le_scalePower
      filter_upwards [eventually_funded, fueled] with i hf hg
      rw [deliver, dite_eq_left hf, dite_eq_left hg]
      exact LinearMap.mkContinuous_norm_le _ (by bank) _)
    reg := fun _ _ => (chords ..).reg
    ok := fun _ => .rfl
    fee_out := fun ho => (run_represents ho (represents_reprSeq _)).norm_le_exp_iff.mpr
      (grows ho (represents_reprSeq _))
    clip := run_clip
    blend := run_blend
    represents_cast := fun ho hp hw => run_represents ho (hp.prod hw)
  }

end StableCascade.CascadeTransport.Raw.Water

namespace StableCascade.CascadeTransport
open Analysis.AsymptoticField PacketTravel MemoryGeometry

theorem makeWet [KernelTheory] :
    WStep (DirectOk Secure PodLaw Roster.Sound MemoryGeometry.Count)
      (Wet Wet.Price : Wet.SnapLaw) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  obtain ⟨w, h, p⟩ := Raw.Water.assemble
  exact ⟨w, h, p⟩

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
