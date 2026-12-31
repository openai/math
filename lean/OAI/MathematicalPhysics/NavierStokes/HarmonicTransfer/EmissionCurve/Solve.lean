module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.JumpOperatorOnFields
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Shoal.SymmetryAndComplexification
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.VacuumColumns
import OAI.Analysis.AsymptoticField.Periodic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField.Slide
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.EmissionCurve

open Analysis.AsymptoticField Set Filter LayerPotential FiberEquations Shoal
open FiberEquations.Column (reach)
open Gap (label coord)
open Air (Key)
open scoped Matrix Topology FastPack FastCol

variable [Scale]

/-! Expose some geometry essentials without publicly importing the whole development. -/

namespace SolveTheory
variable [EmissionCurve] [Params] [Props]

public theorem domain_open : IsOpen domain :=
  Shoal.domain_open

public theorem clear_iff {p} : (∃ Y, Clear p Y) ↔ p ∈ domain :=
  Shoal.clear_iff

public theorem clear_far (p) : span < ‖p‖ → Clear p ‖p‖ :=
  Shoal.clear_far p

public theorem chart_domain {y : AsymptoticVector3} :
    ‖y 2‖ < reach → y 2 ≠ 0 → chart y ∈ domain :=
  Shoal.chart_domain

end SolveTheory

variable {τ ξ α : Tile 𝓡}

local notation "deck" => sheet τ ξ α
local notation "Cargo" => Pair (TrigonometricField deck)

namespace JumpSolver

/-! ## Exterior solver -/

section

variable [Admits ξ] [Admits α] [EmissionCurve] [Params] [Props]
variable {u : 𝓒 →L[𝓡] 𝓡}

def readPhi (q : 𝓡 × AsymptoticVector3) (s : Flot τ.dom) := (s.wet q).1
def readV (k) (q : 𝓡 × AsymptoticVector3) (s : Flot τ.dom) := (s.wet q).2 k

/-- Candidate at exterior points (real solver complexified via `ink`). -/
def hull (f : Cargo) (q : 𝓡 × AsymptoticVector3) : Water 𝓒 :=
  (ink f (readPhi q), fun k => ink f (readV k q))

lemma hull_part (f : Cargo) (hu : u ∈ parts) (q) :
    part u (hull f q) = (seed u f).wet q :=
  Prod.ext (part_ink _ _ hu) (funext fun _ => part_ink _ _ hu)

omit [Params] [Props] in
lemma sea_reads {q} (hq : q ∈ τ.dom ×ˢ domain) :
    Reads (τ := τ) (readPhi q) ∧ ∀ k, Reads (τ := τ) (readV k q) :=
  ⟨⟨_, hq.1, .sea _ hq.2, LinearMap.fst .., rfl⟩,
    fun k => ⟨_, hq.1, .sea _ hq.2, (LinearMap.proj k).comp (.snd ..), rfl⟩⟩

lemma swell (f : Cargo) {D q M V}
    (h : ∀ u ∈ parts, Swell D (seed u f).wet q M V) :
    JetBound D (fun y => (hull f y).1) q M ∧
    JetBound D (fun y => (hull f y).2) q V :=
  ⟨jet_ink f readPhi (fun u hu => (h u hu).φ),
    JetBound.pi (h _ cre_mem).v.nonneg (fun k =>
      jet_ink f (readV k) (fun u hu => (h u hu).v.apply k))⟩

lemma bounded {q} (hq : q ∈ τ.dom ×ˢ domain) (f : Cargo) :
    ‖hull f q‖ ≤ base⁻¹ * ‖f‖ := by
  obtain ⟨Y, hc⟩ := clear_iff.mpr hq.2
  obtain ⟨hp, hv⟩ := swell f (fun u hu => ((ship_basic f hu hq.1).some.exterior hc).1)
  rw [Prod.norm_def]
  exact max_le (hp.norm.trans (by trop)) (hv.norm.trans (by trop))

lemma linear {q} (hq : q ∈ τ.dom ×ˢ domain) :
    ∃ L : Cargo →L[𝓒] Water 𝓒, ∀ f, L f = hull f q := by
  obtain ⟨hp, hv⟩ := sea_reads hq
  let L : Cargo →ₗ[𝓒] Water 𝓒 := {
    toFun := fun f => hull f q
    map_add' := fun _ _ => Prod.ext (hp.add ..) (funext fun k => (hv k).add ..)
    map_smul' := fun _ _ => Prod.ext (hp.smul ..) (funext fun k => (hv k).smul ..)
  }
  exact ⟨L.mkContinuous _ (bounded hq), fun _ => rfl⟩

public theorem sea_spec (t p) : SeaSpec τ ξ α t p (sea t p) := by
  apply Classical.epsilon_spec
  by_cases h : (t, p) ∈ τ.dom ×ˢ domain
  · obtain ⟨L, e⟩ := linear (ξ := ξ) (α := α) h
    exact ⟨L, fun f _ hu _ _ => (congrArg _ (e f)).trans (hull_part f hu _)⟩
  · exact ⟨0, fun _ _ _ ht hp => (h ⟨ht, hp⟩).elim⟩

lemma wet_eq (f : Cargo) (hu : u ∈ parts) :
    EqOn (water u f) (seed u f).wet (τ.dom ×ˢ domain) :=
  fun _ h => sea_spec _ _ f u hu h.1 h.2

lemma sea_agree (f : Cargo) :
    EqOn (fun q => sea q.1 q.2 f) (hull f) (τ.dom ×ˢ domain) :=
  fun _ h => parts_water (fun _ hu => (wet_eq f hu h).trans (hull_part f hu _).symm)

public theorem reg_sea (f : Cargo) : RegularOn (fun q => sea q.1 q.2 f) (τ.dom ×ˢ domain) :=
  ((reg_ink f readPhi (fun u _ => (seed u f).reg_wet.fst)).prod
    (RegularOn.pi fun k => reg_ink f (readV k) (fun u _ =>
      (seed u f).reg_wet.snd.apply k))).congr (sea_agree f)

lemma cert (f : Cargo) {t U X A M p Y} (ht : t ∈ τ.dom) (hc : Clear p Y)
    (h : ∀ u ∈ parts, Nonempty (Invoice (seed u f) t U X A M)) :
    SeaBound f (t, p) Y U X A M :=
  let e := (sea_agree f).eventuallyEq_of_mem
    ((τ.isOpen.prod domain_open).mem_nhds (x := (t, p)) ⟨ht, hc.mem⟩)
  let J := swell f (fun u hu => ((h u hu).some.exterior hc).1)
  let D := swell f (fun u hu => ((h u hu).some.exterior hc).2)
  let a := e.fun_comp Prod.fst
  let b := e.fun_comp Prod.snd
  ⟨J.1.congr a, J.2.congr b, D.1.congr a, D.2.congr b⟩

public theorem sea_bound {f : Cargo} {l F g t U X A M p Y}
    (b : Budget f l F g t U X A M) (ht : t ∈ τ.dom) (hc : Clear p Y) :
    SeaBound f (t, p) Y U X A M :=
  cert f ht hc (fun _ hu => ⟨b.invoice hu ht⟩)

public theorem sea_basic (f : Cargo) {t p Y} (ht : t ∈ τ.dom) (hc : Clear p Y) :
    SeaBound f (t, p) Y τ.cap base base ‖f‖ :=
  cert f ht hc (fun _ hu => ship_basic f hu ht)

end

/-! ## Collar solver -/

section

/-- Cylindrical readout. -/
def look (a : 𝓡) (y : Water 𝓡) := Air.cyl a y.1 y.2

lemma look_add (a) (y z) : look a (y + z) = look a y + look a z :=
  Prod.ext rfl (Trip.cyl_add ..)

lemma look_smul (a) (c : 𝓡) (y) : look a (c • y) = c • look a y :=
  Prod.ext rfl (Trip.cyl_smul ..)

abbrev Point := Node × 𝓡

def unpack (q : Point) : 𝓡 × AsymptoticVector3 :=
  (q.1.1.1, coord (q.1.1.2, q.1.2) q.2)

def angle (q : Point) := q.1.2

lemma regular_unpack : Regular unpack :=
  RegularOn.id.fst.fst.fst.prod (Gap.regular_coord.after ((RegularOn.id.fst.fst.snd.prod
    RegularOn.id.fst.snd).prod RegularOn.id.snd))

lemma reg_look {S : Set Point} {y} (hy : RegularOn y S) (w : Key) :
    RegularOn (fun q => w.get (look (angle q) (y q))) S := by
  have ha := regular_wave.after (show RegularOn angle S from RegularOn.id.fst.snd)
  cases w
  · exact hy.fst
  · exact (ha.cre.mul (hy.snd.apply 0)).add (ha.cim.mul (hy.snd.apply 1))
  · exact hy.snd.apply 2
  · exact (ha.cim.neg.mul (hy.snd.apply 0)).add (ha.cre.mul (hy.snd.apply 1))

omit [Scale] in
def fee (M V : ℝ) : Key → ℝ
  | .pot => M
  | _ => V

variable {q : Point} {U : Set 𝓡} {X A M V : ℝ} [Params]

lemma jet_look (hw : Range U X A) {y}
    (hy : Swell (rudder U X A base) y (unpack q) M V) (w : Key) :
    JetBound (box U X A ×ˢ rad base)
      (fun p => w.get (look (angle p) (y (unpack p)))) q (fee M V w) := by
  let D : Set Point := box U X A ×ˢ rad base
  have h0 : 0 ∈ D := ⟨hw.zero_box, rad_zero base_pos.le⟩
  have hu : PositiveOrderJetBound D unpack q (rudder U X A base) :=
    aff h0 fun v h => ⟨unpack v, fun _ => HasRegularDerivAlongAt.id.fst.fst.fst.prod
      (Gap.cd_coord (HasRegularDerivAlongAt.id.fst.fst.snd.prod
        HasRegularDerivAlongAt.id.fst.snd) HasRegularDerivAlongAt.id.snd),
      h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have ha : PositiveOrderJetBound D angle q (rad 1) :=
    aff h0 fun _ h => ⟨_, fun _ => HasRegularDerivAlongAt.id.fst.snd, le_trans h.1.2 hw.alarge⟩
  have c := (cjet_ccos _).comp ha
  have s := (cjet_csin _).comp ha
  have v := JetBound.comp (hf := hu) hy.v
  cases w
  · have p := JetBound.comp (hf := hu) hy.φ; exact p
  · exact ((c.mul (v.apply 0)).add (s.mul (v.apply 1))).mono (by simp [fee])
  · exact v.apply 2
  · exact ((s.neg.mul (v.apply 0)).add (c.mul (v.apply 1))).mono (by simp [fee])

variable [Admits ξ] [Admits α]

omit [Params] in
lemma sky_mem {t} (ht : t ∈ τ.dom) (x a) {h} (hh : h ∈ low) :
    (((t, x), a), h) ∈ (deck).sky.dom := ⟨deck_mem ht _ _, hh⟩

variable [EmissionCurve] (b : Side)

/-- Real observation of one cylindrical component on the collar. -/
def light (w : Key) (q) (s : Flot τ.dom) :=
  w.get (look (angle q) (s.lee b (unpack q)))

omit [Params] [Admits ξ] [Admits α] in
lemma reads (w) (hq : q ∈ (deck).sky.dom) :
    Reads (τ := τ) (light b w q) :=
  ⟨_, hq.1.1.1, .bank b (q.1.1.2, q.1.2) q.2 hq.2, {
    toFun := fun y => w.get (look (angle q) y)
    map_add' := fun _ _ => by rw [look_add, Key.get_add]
    map_smul' := fun _ _ => by rw [look_smul, Key.get_smul]; rfl
  }, rfl⟩

variable [Props]

/-- Candidate solution, component by component, before bundling. -/
def vapor (w) (f : Cargo) (q) := ink f (light b w q)

lemma jet_vapor (w) (f : Cargo) (hw : Range U X A)
    (h : ∀ u ∈ parts, Swell (rudder U X A base) ((seed u f).lee b) (unpack q) M V) :
    JetBound (box U X A ×ˢ rad base) (vapor b w f) q (fee M V w) :=
  jet_ink f (light b w) (fun u hu => jet_look hw (h u hu) w)

lemma reg_vapor (w) (f : Cargo) :
    RegularOn (vapor b w f) (deck).sky.dom :=
  reg_ink f (light b w) (fun _ hu =>
    reg_look (((seeded f hu).reg b).comp (regular_unpack.mono (subset_univ _))
      (fun _ hp => ⟨hp.1.1.1, hp.2⟩)) w)

-- At the tile's own widths and size we always have enough control
-- (even for non-periodic fields). Thus the outputs indeed live in the
-- field space, linearly and continuously in the data.
lemma cap_vapor (w) (f : Cargo) (hq : q ∈ (deck).sky.dom) :
    JetBound (deck).sky.cap (vapor b w f) q (‖f‖ / base) := by
  obtain ⟨X, A, hw, e⟩ := cap_box τ ξ α
  have j := jet_vapor b w f (q := q) hw
    (fun _ hu => (seeded f hu).cost (ship hw e.subset f hu hq.1.1.1).some b (y := (unpack q).2) hq.2)
  refine (j.mono_set (fun _ h => ⟨e.symm.subset h.1,
    (lt_trans h.2 reach_lt).le⟩)).mono ?_
  have hs := hw.base_scale ((unpack q).2 0)
  unfold fee
  split <;> trop [hs]

lemma lifted (w) :
    ∃ L : Cargo →L[𝓒] TrigonometricField (deck).sky,
      ∀ f, EqOn (L f) (vapor b w f) (deck).sky.dom := by
  let F (f : Cargo) : TrigonometricField (deck).sky := TrigonometricField.of _
    ⟨reg_vapor b w f, _, fun _ => cap_vapor b w f⟩
  have e (f) : EqOn (F f) (vapor b w f) (deck).sky.dom :=
    fun _ h => TrigonometricField.of_apply _ _ h
  let L : Cargo →ₗ[𝓒] TrigonometricField (deck).sky := {
    toFun := F
    map_add' := fun _ _ => TrigonometricField.ext fun _ h => by
      rw [TrigonometricField.add_apply, e _ h, e _ h, e _ h]
      exact (reads b w h).add ..
    map_smul' := fun _ _ => TrigonometricField.ext fun _ h => by
      rw [TrigonometricField.smul_apply, e _ h, e _ h]
      exact (reads b w h).smul ..
  }
  refine ⟨L.mkContinuous base⁻¹ (fun f => TrigonometricField.norm_le (fun _ h => ?_)), e⟩
  change ‖F f _‖ ≤ _
  rw [e f h, ← div_eq_inv_mul]
  exact (cap_vapor b w f h).norm

/-- The specification characterizing each component. -/
public theorem solve_spec : SolverSpec τ ξ α b (solve b) := by
  choose L e using lifted (τ := τ) (ξ := ξ) (α := α) b
  refine Classical.epsilon_spec ⟨Key.bundle L, fun f u hu t ht x a h hh => Key.ext (fun w => ?_)⟩
  rw [Key.via, Key.get_bundle]
  rw [e w f (sky_mem ht x a hh)]
  exact part_ink f (light b w _) hu

lemma sees (f : Cargo) {u} (hu : u ∈ parts) (hq : q ∈ (deck).sky.dom) (w : Key) :
    u (w.get (solve b f) q) = light b w q (seed u f) := by
  have h := congrArg w.get (solve_spec b f u hu _ hq.1.1.1 q.1.1.2 q.1.2 _ hq.2)
  rw [Key.via] at h
  exact h

lemma sky_agree (w : Key) (f : Cargo) :
    EqOn ⇑(w.get (solve b f)) (vapor b w f) (deck).sky.dom :=
  fun _ hq => parts_ext fun _ hu => (sees b f hu hq w).trans (part_ink f _ hu).symm

public theorem solve_star (f : Cargo) : solve b (star f) = star (solve b f) := by
  refine Key.ext fun w => TrigonometricField.ext fun _ h => ?_
  rw [← Key.star_get, TrigonometricField.star_apply, sky_agree b w _ h, sky_agree b w _ h]
  exact (reads b w h).conj f

lemma bounds (f : Cargo) (hq : q ∈ (deck).sky.dom) (hw : Range U X A)
    (h : ∀ u ∈ parts, Swell (rudder U X A base) ((seed u f).lee b) (unpack q) M V) :
    SkyBound (solve b f) q U X A M V := by
  have j (w : Key) : JetBound (box U X A ×ˢ rad base) ⇑(w.get (solve b f)) q (fee M V w) :=
    (jet_vapor b w f hw h).congr
      ((sky_agree b w f).eventuallyEq_of_mem ((deck).sky.isOpen.mem_nhds hq))
  exact ⟨j .pot, j .r, j .z, j .a⟩

public theorem sky_bound {f : Cargo} {l F g t}
    (c : Budget f l F g t U X A M) (ht : t ∈ τ.dom) (x a h) (hh : ‖h‖ < reach) :
    SkyBound (solve b f) (((t, x), a), h) U X A M (M / scale X A x) :=
  bounds b f (sky_mem ht x a hh) c.widths fun _ hu =>
    (seeded f hu).cost (c.invoice hu ht) b (y := coord (x, a) h) hh

public theorem inactive {f : Cargo} {l F g t x Y}
    (c : Budget f l F g t U X A M) (ht : t ∈ τ.dom)
    (hy : base ≤ Y) (hs : Y ≤ span)
    (hj : Absent t x Y f.1) (hl : Absent t x Y l)
    (hF : Absent t x Y F) (hg : Absent t x Y g)
    (a h) (hh : ‖h‖ < reach) :
    SkyBound (solve b f) (((t, x), a), h) U Y A M (M / Y) :=
  bounds b f (sky_mem ht x a hh)
    ⟨c.widths.zero, hy, hs, c.widths.asmall, c.widths.alarge⟩ fun _ hu =>
      (seeded f hu).inactive (c.invoice hu ht) b (y := coord (x, a) h) hh hy hs
        (c.gap hu ht hj hl hF hg)

end

/-! ## Angular behavior of the jump solver -/

section

lemma look_rot (a c) (y) : look (a + c) (turn c y) = look a y := by
  refine Prod.ext rfl ?_
  change Trip.cyl (a + c) (rot c y.2) = Trip.cyl a y.2
  rw [← Trip.cyl_cart (a + c) (Trip.cyl a y.2)]
  suffices rot c y.2 = Trip.cart (a + c) (Trip.cyl a y.2) from congrArg _ this
  have e (v : Trip 𝓡) : Trip.cart (a + c) v = rot c (Trip.cart a v) := by
    have eq (d) : Trip.cart d v = rot d ![v.r, v.a, v.z] := by rw [rot_apply]; rfl
    rw [eq, eq, add_comm, rot_add]
  rw [e, Trip.cart_cyl]

lemma look_angle (a) : look (a + 2 * cpi) = look a := by
  funext y
  simp [look, Air.cyl, Trip.cyl, ccos_periodic _, csin_periodic _]

lemma slide (t x a c : 𝓡) : ((t, x), a) + c • ea = ((t, x), a + c) := by
  simp [ea]

variable [Admits ξ] [Admits α]

variable [EmissionCurve] {k : ℤ} {t h : 𝓡}

lemma page_mode {f : TrigonometricField deck}
    (hf : f.Mode ea k) (ht : t ∈ τ.dom) (z : Coord) (c : 𝓡) :
    printout f t (z + (0, c)) = wave (k * c) * printout f t z := by
  have he : f.Periodic (0, 2 * cpi) := by
    rw [show ((0, 2 * cpi) : Node) = (2 * cpi) • ea by simp [ea]; rfl]
    intro n hn hm
    rw [hf n hn _ hm, mul_comm (k : 𝓡), wave_two_pi_mul (intCast_mem _ _), one_mul]
  have m (x a) : f ((t, x), a + c) = wave (k * c) * f ((t, x), a) := by
    rw [← slide]
    exact hf _ (deck_mem ht ..) _ (by rw [slide]; exact deck_mem ht ..)
  simp only [printout, stamp, unstamped two_mul_cpi_pos f he ht, Prod.snd_add, Prod.fst_add, add_zero,
    m, fold_mul]

variable [Params] [Props] (b : Side)

lemma through (w : Key) (f : Cargo) {u} (hu : u ∈ parts) (ht : t ∈ τ.dom) (x a)
    (hh : h ∈ low) :
    u (w.get (solve b f) (((t, x), a), h)) =
      w.get (look a ((seed u f).lee b (t, coord (x, a) h))) :=
  sees b f hu (sky_mem ht x a hh) w

-- Rotated instantaneous data yield rotated outputs, without a
-- periodic-input hypothesis as long as we check the rotation relation
-- on the *periodized* inputs. Thus we get mode preservation.
lemma turns {f g : Cargo} (ht : t ∈ τ.dom) {c : 𝓡}
    (hj : ∀ z, printout f.1 t (z + (0, c)) = printout g.1 t z)
    (hd : ∀ z, printout f.2 t (z + (0, c)) = printout g.2 t z)
    (w : Key) (x a) (hh : h ∈ low) :
    w.get (solve b f) (((t, x), a + c), h) = w.get (solve b g) (((t, x), a), h) := by
  refine parts_ext (fun u hu => ?_)
  rw [through b w f hu ht _ _ hh, through b w g hu ht _ _ hh]
  rw [show (x, a + c) = (x, a) + (0, c) by simp,
    lee_rot ht (seeded g hu) (seeded g hu) (c := 1) (d := 0) _ _ _ hh,
    zero_smul, add_zero, one_smul, look_rot]
  intro z
  rw [one_smul, zero_smul, add_zero]
  exact Prod.ext (congrArg u (hj z)) (congrArg u (hd z))

public theorem mode {f : Cargo} (hj : f.1.Mode ea k) (hd : f.2.Mode ea k) :
    (solve b f).All (fun g => TrigonometricField.Mode (ea, 0) g k) := by
  refine Key.all_of_get fun w => ?_
  rintro ⟨⟨⟨t, x⟩, a⟩, h⟩ hq c _
  rw [show (((t, x), a), h) + c • (ea, 0) = (((t, x), a + c), h) by simp [slide]]
  rw [turns b hq.1.1.1 (g := wave (k * c) • f)
    (fun _ => (page_mode hj hq.1.1.1 ..).trans (page_smul ..).symm)
    (fun _ => (page_mode hd hq.1.1.1 ..).trans (page_smul ..).symm)
    _ _ _ hq.2, map_smul, Key.get_smul]
  rfl

public theorem trig {f : Cargo} (hj : f.1.Trig ea) (hd : f.2.Trig ea) :
    (solve b f).All (TrigonometricField.Trig (ea, 0)) := by
  refine Key.all_of_get fun w => ?_
  rw [show f = (f.1, 0) + (0, f.2) from Prod.ext (add_zero _).symm (zero_add _).symm,
    map_add, Key.get_add]
  exact (hj.mapL ((w.pick.comp (solve b)).comp (.inl ..))
    (fun g _ h => w.all (mode b (f := (g, 0)) h .zero))).add
      (hd.mapL ((w.pick.comp (solve b)).comp (.inr ..))
        (fun g _ h => w.all (mode b (f := (0, g)) .zero h)))

lemma same (f : Cargo) (ht : t ∈ τ.dom) (hh : h ∈ low) {x a y c}
    (hc : Gap.Like per (x, a) (y, c))
    (he : look a = look c) (w : Key) :
    w.get (solve b f) (((t, x), a), h) = w.get (solve b f) (((t, y), c), h) := by
  refine parts_ext fun u hu => ?_
  rw [through b w f hu ht _ _ hh, through b w f hu ht _ _ hh,
    lee_period hc b, he]

public theorem rounds (f : Cargo) : (solve b f).All RoundsSky := by
  refine Key.all_of_get fun w => ?_
  constructor
  · rintro ⟨⟨⟨t, x⟩, a⟩, h⟩ hq _
    rw [show (((t, x), a), h) + per • Frame.ez = (((t, x + per), a), h) by
      simp [Frame.ez_prod, Frame.ez_base]]
    exact same b f hq.1.1.1 hq.2 (.meridian per_pos ..) rfl w
  · rintro ⟨⟨⟨t, x⟩, a⟩, h⟩ hq _
    rw [show (((t, x), a), h) + ((0, 2 * cpi), 0) = (((t, x), a + 2 * cpi), h) by simp]
    exact same b f hq.1.1.1 hq.2 (.turn ..) (look_angle a) w

end

/-! ## Vacuum and jump laws -/

section

def now (s : Gap.Spot) := (s.1.1, s.2)

-- Gap carries an extra parameter (dummy here).
lemma floating {P : AsymptoticVector3 → AsymptoticVector3}
    {D : Set (𝓡 × AsymptoticVector3)} {y z : 𝓡 × AsymptoticVector3 → Water 𝓡}
    (h : IsOpen D) (e : EqOn y z D) (hr : RegularOn z D)
    (hs : ∀ t x, (t, x) ∈ D →
      HarmonicAt P (fun v => (z (t, v)).1) (fun v => (z (t, v)).2) x) :
    Gap.Fluid (fun s => P s.2) (now ⁻¹' D) (y ∘ now) :=
  have k : Gap.Fluid (fun s => P s.2) (now ⁻¹' D) (z ∘ now) :=
    ⟨hr.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ h => h), fun h => hs _ _ h⟩
  k.congr (h.preimage (continuous_fst.fst.prodMk continuous_snd)) (fun _ h => e h)

variable [Admits ξ] [Admits α]

variable [EmissionCurve] [Params] [Props]
variable {u : 𝓒 →L[𝓡] 𝓡} {t : 𝓡}

variable (b : Side) (f : Pair (TrigonometricField (sheet τ ξ α))) (hu : u ∈ parts)

section
include hu

lemma agrees :
    EqOn (shore u b f) ((seed u f).lee b) (patch τ.dom) := by
  rintro ⟨t, y⟩ h
  have e := solve_spec b f u hu _ h.1 (y 0) (y 1) _ h.2
  dsimp only at e
  rw [show coord (y 0, y 1) (y 2) = y from Gap.coord_label y] at e
  dsimp only [shore]
  rw [e, Air.cyl, Air.mk]
  exact Prod.ext rfl (Trip.cart_cyl ..)

public theorem shore_eq (ht : t ∈ τ.dom) {y : AsymptoticVector3} (hy : ‖y 2‖ < reach)
    (hs : Gap.onSide b 0 (y 2)) :
    shore u b f (t, y) = water u f (t, chart y) :=
  have h : (t, y) ∈ patch τ.dom := ⟨ht, hy⟩
  (agrees b f hu h).trans (((seeded f hu).agree ⟨h, hs⟩).trans
    (wet_eq f hu ⟨ht, chart_domain hy (own_ne hs)⟩).symm)

lemma branch :
    Gap.Fluid (fun s => chart s.2) (now ⁻¹' patch τ.dom) (shore u b f ∘ now) :=
  floating (P := chart) (patch_open τ.isOpen) (agrees b f hu) ((seeded f hu).reg b)
    (fun t x h => (seeded f hu).still b (q := (t, x)) h)

public theorem shore_harm (ht : t ∈ τ.dom) {y : AsymptoticVector3} (hy : ‖y 2‖ < reach) :
    HarmonicAt chart (fun z => (shore u b f (t, z)).1) (fun z => (shore u b f (t, z)).2) y :=
  (branch b f hu).harm (p := (t, 0)) (x := y) ⟨ht, hy⟩

lemma fromSlice (ht : t ∈ τ.dom) {y : AsymptoticVector3} (hy : y 2 ∈ low) :
    FromReal (fun z => (fldSlice (solve b f) t z).via u) y :=
  ⟨_, _, shore_harm b f hu ht hy, Eventually.of_forall fun _ => Prod.ext rfl (Trip.cyl_cart ..).symm⟩

lemma per_shore (ht : t ∈ τ.dom) {x y : AsymptoticVector3}
    (hx : x 2 ∈ low) (hy : y 2 ∈ low)
    (hl : Gap.Like per (label x) (label y)) (e : x 2 = y 2) :
    shore u b f (t, x) = shore u b f (t, y) := by
  rw [agrees b f hu ⟨ht, hx⟩, agrees b f hu ⟨ht, hy⟩]
  conv_lhs => rw [← Gap.coord_label x, e]
  conv_rhs => rw [← Gap.coord_label y]
  exact lee_period hl b

omit hu [Params] [Props] [EmissionCurve] in
public lemma low_tube {y : 𝓡} (h : |y - 0| < EmissionCurve.width) : ‖y‖ < reach := by
  rw [sub_zero] at h
  rw [← norm_abs_eq_norm]
  exact lt_of_le_of_lt (norm_mono (abs_nonneg _) h.le) (by trop)

omit hu [Params] [Props] in
lemma outside {s} (hs : s ∈ (collar (τ.dom ×ˢ univ)).outside (collar (τ.dom ×ˢ univ)).center) :
    s.2 ∈ domain :=
  fun ⟨z, e⟩ => hs.2 z e

lemma exterior :
    Gap.Fluid Prod.snd (now ⁻¹' (τ.dom ×ˢ domain)) (water u f ∘ now) :=
  floating (P := id) (τ.isOpen.prod domain_open) (wet_eq f hu) ((seed u f).reg_wet)
    (fun _ _ h => (seed u f).wet_harm h.1 h.2)

public theorem pool_good : (collar (τ.dom ×ˢ univ)).Good (pool u f) where
  physical := (exterior f hu).mono (fun _ h => ⟨h.1.1, outside h⟩)
  branch b := (branch b f hu).mono (fun _ h => ⟨h.1.1, low_tube h.2⟩)
  per b _ _ _ hx hy := per_shore b f hu hx.1.1 (low_tube hx.2) (low_tube hy.2)
  agree h hs := (shore_eq _ f hu h.1.1 (low_tube h.2) hs).symm

end

public theorem vacuum : (columnF deck).Vacuum (deck).dom (surface deck) (solve b f) :=
  haveI := Admits.fits τ ξ
  Bridge.fld_vacuum_split subset_rfl fun _ _ h hy =>
    ⟨fromSlice b f cre_mem h.1.1 hy, fromSlice b f cim_mem h.1.1 hy⟩

-- Reading traces in terms of the primitive real branches (so that
-- the jump law from `Ink` applies).
include hu in
lemma landing {x a} (hn : ((t, x), a) ∈ (deck).dom) :
    u ((columnF deck).tr (solve b f).φ ((t, x), a)) =
      ((seed u f).lee b (t, coord (x, a) 0)).1 ∧
    u ((columnF deck).N (surface deck) (solve b f).v ((t, x), a)) =
      ((seed u f).lee b (t, coord (x, a) 0)).2 ⬝ᵥ normal boundary (x, a) := by
  have := Admits.fits τ ξ
  have e := solve_spec b f u hu _ hn.1.1 x a _ low_zero
  rw [columnF, Column.fld_tr _ _ _ _ hn, Shoal.normal_eq]
  exact ⟨congrArg Air.φ e, Bridge.fld_N u _ _ hn (congrArg Air.v e)⟩

variable {f}

public theorem potential_jump (hj : Rounds f.1) :
    (columnF deck).tr (solve .outer f).φ - (columnF deck).tr (solve .inner f).φ = f.1 := by
  refine TrigonometricField.ext ?_
  rintro ⟨⟨t, x⟩, a⟩ hn
  refine parts_ext (fun u hu => ?_)
  rw [TrigonometricField.sub_apply, map_sub, (landing _ f hu hn).1, (landing _ f hu hn).1]
  exact ((seeded f hu).jump hn.1.1 (x, a)).1.trans (view_eq u hj hn.1.1 _)

public theorem flux_jump (hd : Rounds f.2) :
    (columnF deck).N (surface deck) (solve .outer f).v -
      (columnF deck).N (surface deck) (solve .inner f).v = f.2 := by
  refine TrigonometricField.ext ?_
  rintro ⟨⟨t, x⟩, a⟩ hn
  refine parts_ext (fun u hu => ?_)
  rw [TrigonometricField.sub_apply, map_sub, (landing _ f hu hn).2, (landing _ f hu hn).2]
  exact ((seeded f hu).jump hn.1.1 (x, a)).2.trans (view_eq u hd hn.1.1 _)

end
end JumpSolver

variable [EmissionCurve] [Admits ξ] [Admits α] [Params] [Props]

/-! ## Localization to snapshots, synchronization across tiles. -/

section
variable {τ' ξ' α' : Tile 𝓡} [Admits ξ'] [Admits α']
variable {t t' : 𝓡}

omit [Params] [Props] [Admits ξ] [Admits α] [Admits ξ'] [Admits α'] in
lemma view_congr (u) {f : TrigonometricField (sheet τ ξ α)} {g : TrigonometricField (sheet τ' ξ' α')}
    (h : ∀ x a, f ((t, x), a) = g ((t', x), a)) :
    view u f t = view u g t' := by
  unfold view
  simp only [h]

variable {f : Pair (TrigonometricField (sheet τ ξ α))}
  {g : Pair (TrigonometricField (sheet τ' ξ' α'))}

public theorem sea_congr (ht : t ∈ τ.dom) (ht' : t' ∈ τ'.dom)
    (hj : ∀ x a, f.1 ((t, x), a) = g.1 ((t', x), a))
    (hd : ∀ x a, f.2 ((t, x), a) = g.2 ((t', x), a))
    {p} (hp : p ∈ domain) :
    sea t p f = sea t' p g := by
  refine parts_water fun u hu => ?_
  rw [JumpSolver.sea_spec t p f u hu ht hp, JumpSolver.sea_spec _ _ g u hu ht' hp,
    view_congr u hj, view_congr u hd]

public theorem solve_congr (s) (ht : t ∈ τ.dom) (ht' : t' ∈ τ'.dom)
    (hj : ∀ x a, f.1 ((t, x), a) = g.1 ((t', x), a))
    (hd : ∀ x a, f.2 ((t, x), a) = g.2 ((t', x), a))
    (x a : 𝓡) {h : 𝓡} (hh : ‖h‖ < Column.reach) :
    (solve s f).via (TrigonometricField.ev (((t, x), a), h)) =
      (solve s g).via (TrigonometricField.ev (((t', x), a), h)) := by
  refine parts_air fun u hu =>
    (JumpSolver.solve_spec s f u hu _ ht x a _ hh).trans
      (Eq.trans ?_ (JumpSolver.solve_spec s g u hu _ ht' x a _ hh).symm)
  rw [view_congr u hj, view_congr u hd]

end

/-! ## Time derivative commutation: a consequence of localization and continuity.
To differentiate a solution with given input, telescope to one fixed observation time,
translating the input instead (possible in field norm). -/

namespace JumpSolver

section
omit [Params] [Props] [EmissionCurve]

lemma replay (f : TrigonometricField deck) {t} (ht : t ∈ τ.dom) :
    ∃ w : 𝓡 → TrigonometricField deck, HasDerivAt w (TrigonometricField.pd et f) t ∧
      ∀ᶠ s in 𝓝 t, ∀ x a, f ((s, x), a) = w s ((t, x), a) := by
  refine ⟨_, HasDerivAt.comp_sub_const t t
    (show HasDerivAt (fun u => f.slideBy (u • et)) _ _ by
      rw [sub_self]
      exact f.hasDerivAt_slideBy et), ?_⟩
  have h : Tendsto (· - t) (𝓝 t) (𝓝 0) := by
    rw [← sub_self t]; exact tendsto_id.sub_const t
  filter_upwards [h.eventually (f.eventually_slideBy et)] with s hs x a
  rw [(hs _ ⟨⟨ht, Admits.mem ..⟩, Admits.mem ..⟩).2]
  simp [et]

lemma differentiate {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {y : 𝓡 → E} {y' : E} (L : Cargo →L[𝓡] E) {t}
    (f : Cargo) (ht : t ∈ τ.dom) (dy : HasDerivAt y y' t)
    (matchData : ∀ s ∈ τ.dom, ∀ g : Cargo,
      (∀ x a, f.1 ((s, x), a) = g.1 ((t, x), a)) →
      (∀ x a, f.2 ((s, x), a) = g.2 ((t, x), a)) → y s = L g) :
    y' = L (derivative f) := by
  obtain ⟨j, hj, ej⟩ := replay f.1 ht
  obtain ⟨d, hd, ed⟩ := replay f.2 ht
  refine dy.unique ((L.hasFDerivAt.comp_hasDerivAt t (hj.prodMk hd)).congr_of_eventuallyEq ?_)
  filter_upwards [τ.isOpen.mem_nhds ht, ej, ed] with s hs e h
  exact matchData s hs _ e h

end

public theorem sea_dt (f : Cargo) {t p} (ht : t ∈ τ.dom) (hp : p ∈ domain) :
    dirDerivWithin univ (1, 0) (fun q => sea q.1 q.2 f) (t, p) = sea t p (derivative f) :=
  have hn := (τ.isOpen.prod SolveTheory.domain_open).mem_nhds (x := (t, p)) ⟨ht, hp⟩
  differentiate ((sea t p).restrictScalars 𝓡) f ht
    (hasDerivAt_dirDerivWithin_left ((reg_sea f).regAt hn).diff)
    (fun _ hs _ hj hd => sea_congr hs ht hj hd hp)

public theorem solve_dt (s) (f : Cargo) :
    (solve s f).via (TrigonometricField.pd (et, 0)) = solve s (derivative f) := by
  refine Key.ext fun w => TrigonometricField.ext ?_
  rintro ⟨⟨⟨t, x⟩, a⟩, h⟩ hm
  rw [Key.via]
  let L : Cargo →L[𝓒] 𝓒 := (TrigonometricField.evL (((t, x), a), h)).comp (w.pick.comp (solve s))
  have dy : HasDerivAt (fun r => (((r, x), a), h)) (et, 0) t :=
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).prodMk (hasDerivAt_const t a)).prodMk
      (hasDerivAt_const t h)
  refine differentiate (L.restrictScalars 𝓡) f hm.1.1.1 ((w.get (solve s f)).along dy hm)
    (fun _ hr _ hj hd => ?_)
  have e := congrArg w.get (solve_congr s hr hm.1.1.1 hj hd x a hm.2)
  rw [Key.via, Key.via] at e
  exact e

end JumpSolver

end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
