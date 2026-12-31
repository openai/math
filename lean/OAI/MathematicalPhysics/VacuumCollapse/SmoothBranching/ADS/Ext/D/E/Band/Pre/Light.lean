module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Burn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.LabTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI

/-!
# Actual era pages

ADS dann; F.D10. Transfer of the bare estimates to pages satisfying balance,
then assembling the burner.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Place Engine Engine.Aurora

private theorem iterate (P : ℝ → Prop) (mono : ∀ {p q}, q ≤ p → P p → P q)
    {p q r : ℝ} (hr : 0 < r) (seed : P p) (step : ∀ x, x ≤ q → P x → P (x+r)) :
    P q := by
  by_contra h
  have loop (n : ℕ) : P (p + n*r) := by
    induction n with
    | zero => simpa using seed
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ (le_of_not_ge (fun ge => h (mono ge ih))) ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/r)
  exact h (mono (by linarith only [(div_lt_iff₀ hr).mp hn]) (loop n))

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! ## Sky average -/

def spin (b : Book) (s : K) : Air := Pi.single 1 (s * (2 * K.pi / b.mz))

def calm (b : Book) (d : Air → MF) : Air → MF :=
  fun a X => ∫ᶻ s, d (a + spin b s) X ∂unitZ

section Calm
variable {d : Air → MF}

theorem calm_symm (b) (h : ∀ a X, (d a X).IsSymm) (a X) : (calm b d a X).IsSymm := by
  change (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K KC).toLinearMap (calm b d a X) = _
  unfold calm
  rw [map_integralZ]
  congr 1
  funext s
  exact h _ _

theorem calm_flowing (h : b.Flowing d) : b.Flowing (calm b d) := by
  intro a a' φ hd X hx
  let f : Rotate.Map := ⟨φ, false⟩
  change _ = f.mat.toLinearMap _
  rw [calm, calm, map_integralZ]
  congr 1
  funext s
  refine h ?_ hx
  cases hd
  · apply Dance.beat <;> simp_all only [add_sub_add_right_eq_sub]
  · apply Dance.rest <;> simp_all only [add_sub_add_right_eq_sub]

private theorem spin_add (b) (s t : K) : spin b (s+t) = spin b s + spin b t := by
  rw [spin, add_mul, Pi.single_add]
  rfl

private theorem calm_period (h : b.Flowing d) (hm : b.mz ≠ 0) (a X) :
    PeriodicZ (fun s => d (a + spin b s) X) := by
  intro s n hn
  dsimp only
  rw [spin_add, ← add_assoc]
  let a' := a + spin b s
  have hd : Dance b (a' + spin b n) a' .ident := by
    refine .beat ?_ rfl
    rw [add_sub_cancel_left]
    constructor
    · have e : b.mz * (n * (2*K.pi / b.mz)) / (2*K.pi) = n := by
        field_simp [K.pi_ne_zero, hm]
      rw [spin, Pi.single_eq_same, e]
      exact cartInt_k.mp hn
    · constructor <;> simp [spin]
  have e : d a' (Rotate.Iso.ident.pos X) = Rotate.Map.ident.mat (d (a' + spin b n) X) :=
    h hd (Set.mem_univ _)
  simpa using e.symm

private theorem lifts_spin (b : Book) : Lifts (spin b) :=
  (LiftsOn.id.mul (.const (2 * K.pi / b.mz))).linear (LinearMap.single K (fun _ : Fin 3 => K) 1)

variable (hd : Lifts (Function.uncurry d))
include hd

private theorem lifts_spin_d (b) (a X) : Lifts (fun s => d (a + spin b s) X) :=
  hd.comp (((LiftsOn.const a).add (lifts_spin b)).pair (.const X)) (Set.mapsTo_univ _ _)

variable [FourierTheory]

theorem calm_axis (h : b.Flowing d) (hm : b.mz ≠ 0) (a t) :
    calm b d (a + Pi.single 1 t) = calm b d a := by
  have ea : Pi.single 1 t = spin b (t / (2*K.pi / b.mz)) := by
    rw [spin, div_mul_cancel₀ _ (by simp [K.pi_ne_zero, hm])]
  rw [ea]
  funext X
  rw [calm, calm, ← fourierCoeffZ_zero_index, ← fourierCoeffZ_zero_index]
  simp_rw [add_right_comm a (spin b (t / (2*K.pi / b.mz))), add_assoc, ← spin_add]
  rw [fourierCoeffZ_translate (lifts_spin_d hd b a X) (calm_period h hm a X) _ .zero]
  simp

theorem calm_price (b) {q} (h : Price q d) : Price q (calm b d) := by
  intro a X
  rw [calm, ← fourierCoeffZ_zero_index]
  exact price_fourierCoeffZ ((lifts_spin_d hd b a X).mono (Set.subset_univ _))
    (fun _ _ => h _ _) _

theorem calm_gap (b) {q} (h : ∀ a t, Price q (d (a + Pi.single 1 t) - d a)) :
    Price q (calm b d - d) := by
  intro a X
  change Price q (calm b d a X - d a X)
  rw [calm, ← fourierCoeffZ_zero_index]
  have ec : fourierCoeffZ (fun _ : K => d a X) 0 = d a X := by
    rw [fourierCoeffZ_const _ .zero, ite_eq_left rfl]
  rw [← ec, ← fourierCoeffZ_sub]
  exact price_fourierCoeffZ (((lifts_spin_d hd b a X).sub (.const _)).mono (Set.subset_univ _))
    (fun _ _ => h _ _ _) _

omit hd

variable [IntegrationTheory]

theorem calm_uniform (b) {w} (hd : UniformZ w (Function.uncurry d)) :
    UniformZ w (Function.uncurry (calm b d)) := by
  constructor
  · change Lifts (fun z : Air × K4 => calm b d z.1 z.2)
    simp_rw [calm, ← fourierCoeffZ_zero_index]
    refine liftsOn_fourierCoeffZ ?_ (.const _)
    exact hd.lifts.comp ((LiftsOn.id.fst.fst.add ((lifts_spin b).comp
      LiftsOn.id.snd (Set.mapsTo_univ _ _))).pair LiftsOn.id.fst.snd) (Set.mapsTo_univ _ _)
  · intro z f ha hm
    simp only [Function.uncurry, calm]
    refine arc_integralZ_finite (fun s _ => ?_) (fun _ _ => (lifts_spin_d hd.lifts b _ _).mono
      (Set.subset_univ _))
    let h := (spin b s, (0 : K4))
    have := hd.hol (z+h) (ha.add (.const h)) (fun t ht => by
      change High w (f t + h - (z+h))
      rw [add_sub_add_right_eq_sub]
      exact hm ht)
    simpa [Function.uncurry, h] using this

omit [FourierTheory] in
include hd in
theorem calm_test (b) {ann scopes} (ht : G.Wx.Test ann scopes d) :
    G.Wx.Test ann scopes (calm b d) := by
  intro sc hsc a p hp
  simp only [calm]
  refine arc_integralZ_finite (fun s _ => ?_) (fun _ _ =>
    (lifts_spin_d hd b _ _).mono (Set.subset_univ _))
  refine ht hsc (a := fun t => a t + spin b s) {hp with fair := ?_}
  exact
    { arc := hp.fair.arc.add (.const _)
      time h := by simpa using hp.fair.time h
      axis h := by simpa using hp.fair.axis h
      pass h := by simpa using hp.fair.pass h }

end Calm

/-! ## Transferring bare prices -/

section
variable [E.Size] [Socket] (o : Office b)

open Engine.Kiln

/-- Actual page backed by bare transactions up to a high price.
We will need gauge balance in addition, for *differences* of two pages. -/
structure Current (Y : Page b) (F : Stove o.a) : Prop where
  fire : Fire o F
  legal : Legal o age Y
  moving : OnBeat b Y
  price : Price (rate b 233.7) (coat o .wall .full Y - pile o F)

local notation "hh" => o.hearth age
local notation "ff" => o.rig.furnace Ret.wall
local notation "L" => Raw.L o.oracle.Λ

/-- Setup for actual price recovery. -/
structure Credit : Prop extends AtDawn o where
  forge : Forge o age .wall
  shelter : Shelter o.a
  width : 10^5 * o.oracle.w ≤ rate b 220
  cost (l) : rate b 233.7 ≤ o.oracle.cost l
  mz : b.mz ≠ 0
  axial (a a') : Set.EqOn (o.oracle.venue a) (o.oracle.venue a') (tent b)
  day : ∃ u, ∀ g, (hh).Met g ↔
    UniformZ o.oracle.w (Function.uncurry g) ∧ G.Wx.Test b.ann u g
  lip {k k' l l' p} : (hh).Paid ff l k → (hh).Paid ff l' k' →
    ((ff).solve l k).Close o.oracle.Ω p ((ff).solve l' k') →
    ∀ v x, Walk b x → Price (p - Ark.cut b.yr)
      (feeZ b (arrow b ((ff).solve l k).J) v x - feeZ b (arrow b ((ff).solve l' k').J) v x)

/-- Gain hypothesis supplied by gauge balance for the page change. -/
def Gain (d f : Air → MF) : Prop :=
  ∀ p a a', Price p (d a - d a') →
    (∀ X ∈ tent b, Price p ((f a - f a' - L (o.oracle.venue 0) (d a - d a')) X)) →
    Price (p + b.d/2) (d a - d a')

variable {o}

namespace Credit

variable {Y : Page b} {F : Stove o.a} {g : Air → MF} {p : ℝ} (h : Credit o)
include h

private theorem net (a) (hg : (hh).Met g) : UniformZ o.oracle.w (g a) := by
  obtain ⟨_, d⟩ := h.day
  have g₁ := ((d _).mp hg).1
  refine g₁.comp ((UniformZ.const a).pair .id) fun _ _ hd => ?_
  exact High.pair (a := a-a) (by rw [sub_self]; exact .zero) hd

private theorem paid (y : Current o Y F) (hg : Flat o g) (l) :
    (hh).Paid ff l (g, pile o F) := by
  obtain ⟨m, c⟩ := h.keeps _ y.fire
  have hf := h.forge
  have hl := (hf.lit l).valid
  have fl := (hl.floor_le l).trans hf.budget_ge
  refine ⟨⟨hg.met, fun a => ⟨hg.symm a, h.net a hg.met, (hg.price a).mono fl⟩⟩, m, c.mono ?_⟩
  change o.oracle.floor l + o.oracle.w ≤ opening b
  change o.oracle.floor l ≤ _ at fl
  linarith only [fl, hf.opening_ge, hf.sound.valid.pos]

omit h in
private theorem diff (y : Current o Y F)
    (hp : p ≤ flash b) (hq : Price p (Y.1-g)) :
    Price p (clad o .wall .full Y - (g, pile o F)) :=
  ⟨hq, y.price.mono (hp.trans (by eprice [b.yr.pos]))⟩

private theorem toggle [AfterTheory] (y : Current o Y F) (hg : Flat o g) :
    ((ff).solve .full (g, pile o F)).Close o.oracle.Ω (flash b)
      ((ff).solve .bare (g, pile o F)) := by
  have step (l : Load) :=
    ((h.forge.lit l).toggle_solve (h.forge.lit _) (h.paid y hg _)).mono
      (show flash b ≤ o.oracle.cost l - 10^5 * o.oracle.w from
        le_trans (by eprice [b.yr.pos]) (sub_le_sub (h.cost l) h.width))
  exact ((step .full).trans (step .second)).trans (step .first)

section Compare

variable [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory]

private theorem compare [ClockTheory] (y : Current o Y F) (hg : Flat o g)
    (hp : Price (flash b) (Y.1-g)) :
    Report o F (warmth b) (out o .full Y) := by
  let p := flash b - rate b 220
  rw [← h.forge.fuel_out y.legal .full]
  have l := h.estimate _ _ y.fire hg
  have py := h.forge.paid y.legal .full .full
  have pg := h.paid y hg .bare
  have close := (((h.forge.lit .full).stability py (h.paid y hg .full)
    (diff y le_rfl hp)).mono (show p ≤ _ from sub_le_sub_left h.width _)).trans
    ((h.toggle y hg).mono (by unfold p; eprice [b.yr.pos]))
  have w : warmth b ≤ flash b := by eprice [b.yr.pos]
  constructor
  · intro m hm hn a
    refine Price.sub_trans ?_ ((l.hard m hm hn a).mono w)
    exact (mode_sub_price h.forge ((h.forge.lit _).ticket py).graded.F
      ((h.forge.lit _).ticket pg).graded.F close.F a _).mono (by unfold p; eprice [b.yr.pos])
  · intro v x hx
    refine Price.sub_trans ?_ ((l.bill v x hx).mono w)
    exact (h.lip py pg close v x hx).mono (by unfold p; eprice [b.yr.pos])

omit [RawTheory] [GraftTheory] in
private theorem lin (y : Current o Y F) (hg : Flat o g) (hp : Price p (Y.1-g)) (a) :
    Price p (Raw.E o.oracle.Λ (Y.1 a) - Raw.E o.oracle.Λ (g a) -
      L (o.oracle.venue a) (Y.1 a - g a)) := by
  have hl := h.forge.lit .bare
  have done {g} (hg : (hh).Accepts ff .bare g) : (hh).Done ff .bare g 0 :=
    hl.done hg hl.zero_feedback.wave .zero
  have cmp := hl.warm.linearization (done (h.forge.done y.legal _).metric)
    (done (h.paid y hg _).metric) h.forge.venue (p := p) (by
      intro a z
      simpa only [Pi.sub_apply, overlay, Pi.zero_apply, add_zero] using! hp a z.2)
  have le : p ≤ p + o.oracle.floor .bare - 10^5 * o.oracle.w := by
    rw [Oracle.floor]
    linarith only [h.forge.sound.valid.pos]
  intro X
  have h := cmp.mono le a (0, X)
  simp only [overlay, driver, Raw.lin, Pi.sub_apply, Pi.zero_apply, add_zero, freeze_sub,
    freeze_inert, Furnace.serve, freeze_zero, hl.valid.bare] at h
  exact h

private theorem deposit (y : Current o Y F) (hg : Flat o g) (hq : p ≤ flash b)
    (hp : Price p (Y.1-g)) (a) :
    Price p ((out o .full Y).eff a - ((ff).solve .bare (g, pile o F)).eff a -
      L (o.oracle.venue a) (Y.1 a - g a)) := by
  have pay := (h.forge.lit .full).rebate (h.forge.paid y.legal .full .full) (h.paid y hg _)
    (diff y hq hp)
  rw [h.forge.fuel_out y.legal] at pay
  have le : p ≤ p + o.oracle.floor .full - 10^5 * o.oracle.w := by
    change p ≤ p + o.oracle.base - _
    linarith only [h.forge.sound.valid.large, h.forge.sound.valid.pos]
  have q : Price p ((out o .full Y).eff a - ((ff).solve .full (g, pile o F)).eff a -
      (Raw.E o.oracle.Λ (Y.1 a) - Raw.E o.oracle.Λ (g a))) := by
    rw [sub_sub_sub_comm]
    exact pay.mono le a
  have r := q.sub_trans (h.lin y hg hp a)
  rw [← sub_add_sub_cancel ((out o .full Y).eff a) (((ff).solve .full (g, pile o F)).eff a),
    add_sub_right_comm]
  exact r.add ((h.toggle y hg).eff.mono hq a)

end Compare

private theorem wide : WideZ (tent b) := by
  refine ⟨Shelter.radius b, fun X (hx : Fuzzy _ _) Y hy => ?_⟩
  change Fuzzy _ _
  have m := twice_H b
  rcases abs_choice (b.ann.level Y) with e | e
  · rw [e]
    exact h.shelter.upper_width (m.low.mono (small_cost b)) (hx.trans_left (le_abs_self _)) hy
  rw [e]
  have l := h.shelter.lower_width (m.neg.low.mono (small_cost b))
    (by simpa using (hx.trans_left (neg_le_abs _)).neg) hy
  simpa using l.neg

variable [Cal.ZoomTheory]

open Filter in
private theorem move (a d) {X} (hx : X ∈ tent b) :
    L (o.oracle.venue a) d X = L (o.oracle.venue 0) d X := by
  have nice : Cal.niceM (o.oracle.venue a) X := Cal.niceM_zoom.mpr
    ((h.forge.venue a).width.holAt X)
  have eq : o.oracle.venue a =ᶠ[Cal.hood X] o.oracle.venue 0 := by
    obtain ⟨p, w⟩ := h.wide
    exact mem_nhdsZ.mpr ⟨p, fun _ hy => h.axial a 0 (w _ hx hy)⟩
  unfold Raw.L EE.Spot.linDensity Raw.vol
  rw [EE.Spot.dm_congr nice eq, EE.Spot.ddm_congr nice eq, h.axial a 0 hx]

variable [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory]

/-- One current: the sky difference in the effective density, less
L of the sky difference of the metric gap. -/
private theorem single (y : Current o Y F) (hg : Flat o g) (hq : p ≤ flash b)
    (hp : Price p (Y.1-g)) (a t) {X} (hx : X ∈ tent b) :
    let a' := a + Pi.single 1 t
    Price p (((out o .full Y).eff a' - (out o .full Y).eff a -
      L (o.oracle.venue 0) ((Y.1-g) a' - (Y.1-g) a)) X) := by
  intro a'
  let f := ((ff).solve .bare (g, pile o F)).eff
  have loc s : Price p (((out o .full Y).eff s - f s) X -
      L (o.oracle.venue 0) ((Y.1-g) s) X) := by
    rw [← h.move s _ hx]
    exact h.deposit y hg hq hp s X
  have w (a) : UniformZ o.oracle.w ((Y.1-g) a) :=
    (h.net a y.legal.met).sub' (h.net a hg.met)
  rw [(w _).L_sub (w _)]
  have bare : Price p ((f a' - f a) X) :=
    ((h.estimate _ _ y.fire hg).eff a t X hx).mono hq
  have r := ((loc a').sub (loc a)).add bare
  simp only [Pi.sub_apply] at r
  rw [sub_sub_sub_comm, sub_sub_sub_comm _ (f a' X), sub_add_eq_add_sub, sub_add_cancel] at r
  exact r

variable {Y₀ : Page b} {F₀ : Stove o.a} {g₀ : Air → MF}
variable (y₀ : Current o Y₀ F₀) (y : Current o Y F)
variable (gain : Gain o (Y.1-Y₀.1) ((out o .full Y).eff - (out o .full Y₀).eff))
include y₀ y gain

private theorem pair (hg₀ : Flat o g₀) (hg : Flat o g) (hq : p ≤ flash b)
    (hp₀ : Price p (Y₀.1-g₀)) (hp : Price p (Y.1-g)) (a t)
    (ec : (g - g₀) (a + Pi.single 1 t) = (g - g₀) a)
    (old : Price p ((Y.1-Y₀.1) (a + Pi.single 1 t) - (Y.1-Y₀.1) a)) :
    Price (p + b.d/2) ((Y.1-Y₀.1) (a + Pi.single 1 t) - (Y.1-Y₀.1) a) := by
  let s := a + Pi.single 1 t
  refine gain p s a old (fun X hx => ?_)
  have ed : (Y.1-Y₀.1) s - (Y.1-Y₀.1) a =
      ((Y.1-g) s - (Y.1-g) a) - ((Y₀.1-g₀) s - (Y₀.1-g₀) a) := by
    symm
    rw [sub_sub_sub_comm, ← Pi.sub_apply, ← Pi.sub_apply, sub_sub_sub_comm]
    rw [Pi.sub_apply _ (g - g₀), Pi.sub_apply _ (g - g₀), ec, sub_sub_sub_cancel_right]
  have w (a) : UniformZ o.oracle.w ((Y.1-g) a) :=
    (h.net a y.legal.met).sub' (h.net a hg.met)
  have w₀ (a) : UniformZ o.oracle.w ((Y₀.1-g₀) a) :=
    (h.net a y₀.legal.met).sub' (h.net a hg₀.met)
  rw [ed, ((w _).sub (w _)).L_sub ((w₀ _).sub (w₀ _))]
  rw [Pi.sub_apply (out o .full Y).eff, Pi.sub_apply (out o .full Y).eff,
    sub_sub_sub_comm ((out o .full Y).eff s), sub_sub_sub_comm]
  exact (h.single y hg hq hp a t hx).sub (h.single y₀ hg₀ hq hp₀ a t hx)

variable [IntegrationTheory] [FourierTheory] [ClockTheory]

/-- Transfer to a balanced page. Use the sky mean of the *difference*
as comparison metric correction. By gain, the non-axial remainder improves
its own price, right up to the price of the bare estimates. -/
theorem report (hg₀ : Flat o g₀) (hp₀ : Price (flash b) (Y₀.1-g₀)) :
    Report o F₀ (warmth b) (out o .full Y₀) ∧ Report o F (warmth b) (out o .full Y) := by
  let d := Y.1-Y₀.1
  have pf : Price (budget b) d := (h.forge.price y.legal y₀.legal).1
  have df : b.Flowing d := fun _ _ _ e =>
    Rotate.AdditiveMatch.sub (y.moving.1 e) (y₀.moving.1 e)
  obtain ⟨u, day⟩ := h.day
  have wy := (day _).mp y.legal.met
  have wy₀ := (day _).mp y₀.legal.met
  have wd : UniformZ o.oracle.w (Function.uncurry d) := wy.1.sub' wy₀.1
  have td : G.Wx.Test b.ann u d := fun _ s _ _ e => (wy.2 s e).sub (wy₀.2 s e)
  have sd (a X) : (d a X).IsSymm := (y.legal.symm a X).sub (y₀.legal.symm a X)
  have axis := calm_axis wd.lifts df h.mz
  have hg : Flat o (g₀ + calm b d) :=
    { met := h.forge.met_add hg₀.met
        ((day _).mpr ⟨calm_uniform b wd, calm_test wd.lifts b td⟩)
      symm := fun a X => (hg₀.symm a X).add (calm_symm b sd a X)
      price := by
        rw [add_sub_right_comm]
        exact hg₀.price.add (calm_price wd.lifts b pf)
      flowing := fun _ _ _ e => Rotate.AdditiveMatch.add (hg₀.flowing e) (calm_flowing df e)
      axis := fun a t X hx => congrArg₂ (· + ·) (hg₀.axis a t hx) (congrFun (axis a t) X) }
  let P p := ∀ a t, Price p (d (a + Pi.single 1 t) - d a)
  have paid {p} (hp : p ≤ flash b) (w : P p) : Price p (Y.1 - (g₀ + calm b d)) := by
    have r := (calm_gap wd.lifts b w).sub_symm.add (hp₀.mono hp)
    rw [sub_add_sub_comm, show d + Y₀.1 = Y.1 from sub_add_cancel _ _, add_comm] at r
    exact r
  refine ⟨h.compare y₀ hg₀ hp₀, h.compare y hg (paid le_rfl ?_)⟩
  refine iterate P (fun le w a t => (w a t).mono le) (half_pos (d_pos b))
    (p := budget b) (fun a t => (pf _).sub (pf _)) (fun p hp w a t => ?_)
  exact h.pair y₀ y gain hg₀ hg hp (hp₀.mono hp) (paid hp w) a t
    (by rw [add_sub_cancel_left, axis]) (w a t)

end Credit

end

/-! ## Getting credit -/

private theorem tent_zone {a : Atlas b} (h : Shelter a) :
    (Pin.home a).zone ⊆ tent b := by
  have lo : 0 < (Pin.home a).l := (near_mark b _ (by norm_num)).pos
  have hi : (Pin.home a).u < b.dial.Hdiam := by
    have bound : (-3 : ℝ) < Rung.steps b.page + 2 := by
      exact lt_trans (by norm_num : (-3 : ℝ) < 0) (by positivity)
    simpa only [map_neg, map_ofNat] using! (h.floor_day bound).right.le_H
  intro X hx
  change Fuzzy |(Pin.home a).b.level X| _
  rw [abs_of_pos (hx.1.pos lo)]
  rw [two_mul]
  exact hx.2.trans_right (hi.le.trans (le_add_of_nonneg_right b.yr.nextScale.Hdiam_pos.le))

open G.Wx in
private theorem test_day (b : Book) {d : Air → MF}
    (hd : Test b.ann (warm b.yr) d) :
    Test b.ann (day b.yr (b.dayT age.t) (b.dayX age.t)) d := by
  intro s hs a p hp
  obtain rfl : s = _ := hs
  apply warmOn_test.mp hd
  refine hp.mono ?_ rfl ⟨⟨hp.zone, trivial⟩, le_rfl⟩
  have ag := age_valid b
  have t := (ag.width_time (f_pos b)).1
  have x := (ag.width_x (f_pos b)).1
  change Wider (warmGauge ..) (dayGauge ..)
  constructor
  · exact le_trans (by change 0.76 * largeCost b ≤ _; eprice [b.yr.pos]) t
  · exact le_trans (by change b.yr.x * c 170 ≤ _; eprice [b.yr.pos]) t
  · refine le_trans ?_ (add_le_add le_rfl x)
    apply max_le
    · change 0.78 * largeCost b ≤ b.d + b.blank
      linarith only [blank_pos b, large_d b, large_pos b]
    · exact add_le_add ((div_le_iff₀' (by norm_num)).mpr (kappa_le ..)) (by eprice [b.yr.pos])
  · exact fun h => h.elim

variable [Touch.Battery] {i : G.Issue} {z : Slip} {r : Oracle}

private theorem credit_width (h : Prerequisites i z r) :
    10^5 * r.w ≤ rate (volume i) 220 := by
  rw [h.legacy.width]
  change _ ≤ i.y.f * i.y.page.v 220
  eprice [i.y.pos]

private theorem credit_cost (h : Prerequisites i z r) (l) :
    rate (volume i) 233.7 ≤ r.cost l := by
  change i.y.f * i.y.page.v 233.7 ≤ _
  rw [h.legacy.cost, ← h.x]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.page.le _)) z.pos.le) ?_
  eprice [z.pos]

private theorem credit_axial (h : Prerequisites i z r) (a a') :
    Set.EqOn (r.venue a) (r.venue a') (tent (volume i)) := by
  intro X hx
  have halo : Campaign.halo i X :=
    hx.trans_right (mul_le_mul_of_nonneg_right (by norm_num) i.y.nextScale.Hdiam_pos.le)
  ext j k : 1
  exact (h.legacy.venue_exact a X halo j k).trans (h.legacy.venue_exact a' X halo j k).symm

variable [E.Size] [Socket] {o : Office (volume i)}
  {bat : Campaign.Bat i} {down : G.Wx.Roof i.y}

private theorem flat_initial
    (h : Prerequisites i z o.oracle) (charged : bat.Charged z o.oracle.venue down)
    (day : ∀ g, (o.hearth age).Met g ↔
      UniformZ o.oracle.w (Function.uncurry g) ∧
      G.Wx.Test (volume i).ann
        (G.Wx.day i.y ((volume i).dayT age.t) ((volume i).dayX age.t)) g) :
    Flat o bat.h := by
  have c := charged.h_fit
  refine ⟨(day _).mpr ⟨?_, test_day (volume i) charged.h_test⟩,
    c.symm, ?_, ?_, ?_⟩
  · rw [h.legacy.width]
    exact c.joint
  · intro a
    refine (c.price a).mono ?_
    change i.y.f * i.y.page.v 224.8 ≤ _
    rw [← h.x]
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.page.le _)) z.pos.le)
      (by eprice [z.pos])
  · intro a a' φ d X _
    have : bat.h a = φ.pull (bat.h a') := by
      cases d with
      | beat b e =>
        rw [e, Rotate.Iso.pull_ident]
        simpa using c.beat b a'
      | rest u e =>
        rw [e]
        simpa using c.shift u a'
    have mat (m : KM) : m.map (Rotate.Map.scalar ⟨φ, false⟩) = m :=
      Matrix.ext fun _ _ => Rotate.Map.scalar_apply ..
    rw [Rotate.Map.mat_apply, mat]
    exact (Rotate.Iso.pull_eq_iff ..).mp this.symm X
  · intro a t X hx
    have lvl : i.h.level X ∈ G.Wx.field i.y :=
      hx.trans_right (mul_le_mul_of_nonneg_right (by norm_num) i.y.nextScale.Hdiam_pos.le)
    have e := charged.h_axis lvl (a 0) (a 1 + t) (a 1) (a 2)
    rwa [show ![a 0, a 1 + t, a 2] = a + Pi.single 1 t by
           funext j; fin_cases j <;> simp,
         show ![a 0, a 1, a 2] = a by funext j; fin_cases j <;> rfl] at e

omit [Touch.Battery] in
private theorem initial_gap (charged : bat.Charged z o.oracle.venue down)
    {s k} (arm : Arm bat z o s k) :
    Price (flash (volume i)) ((plate o k).1 - bat.h) := by
  have p : Price (rate (volume i) 233.74) ((plate o k).1 - bat.g) := arm.price.1
  have q : Price (rate (volume i) 234) (bat.g - bat.h) := charged.price
  let b := volume i
  exact (p.mono (by eprice [b.yr.pos])).sub_trans (q.mono (by eprice [b.yr.pos]))

end

/-!
# Entering the stepping phase

ADS dann, F.D10. Assembly of the burner.
-/

section

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln Engine.Microwave Step Elastic Elastic.Symbol
open G.Head

variable [Request] [Design] [Forecast] [Zoom]

private theorem dawnRunning (b : Book) : Running b dawn :=
  ⟨Age.dawn_valid Nat.zero_lt_one (Nat.succ_pos _), fun h => by cases h⟩

private theorem scanValid [E.Size] {b : Book} (o : Office b) : (scan o.toJar).Valid :=
  (age_valid b).showing (f_pos b) _

-- Here we collect the credentials provided by our several suppliers.
-- Keep assumptions uniform to avoid micromanaging dependencies of
-- individual lemmas.

set_option linter.unusedSectionVars false

variable [E.Size] [Socket] [Charter]
  [Flute] [Touch.Battery] [FrameTheory] [Boards] [Quill] [Wicket] [Ingot]
  [VentTheory] [Axis.Theory] [GraftTheory] [AfterTheory] [RawTheory] [BoilerTheory]
  [FourierTheory] [IntegrationTheory] [ClockTheory] [Wire] [ArcTheory]
  [Geo.Camera] [G.Bank] [World] [G.Shell] [GenericTheory] [Calder] [LabTheory] [Fore]
  [Archery] [ElemTheory] [RegisterTheory] [Cal.ZoomTheory] [Geo.PostTheory] [BuyerLaw] [MatchLaw]

variable {i : G.Issue} {z : Slip} {o : Office (volume i)}

local notation "hh" => o.hearth age
local notation "ff" => o.rig.furnace Ret.wall

section
variable (h : Badge i z o)
include h

/-! ## Credit -/

private theorem credit : Credit o :=
  { Fore.dawn h.honest with
    shelter := h.shelter
    forge := (h.station (running (volume i))).wall.forge
    width := credit_width h.honest.package.guide.toPrerequisites
    cost := credit_cost h.honest.package.guide.toPrerequisites
    mz := h.honest.package.guide.ready.mz_pos.ne'
    axial := credit_axial h.honest.package.guide.toPrerequisites
    day := ⟨_, fun _ => (h.radial (running (volume i))).met⟩
    lip hk hk' close v x hx := by
      have f := (h.station (running (volume i))).wall.forge
      have q : QuiverLaw o := h.honest.quiver
      have t : Thermal o (scan o.toJar) .warm .wall :=
        h.honest.thermal (t := .wall) (scanValid o) Season.warm_valid (by decide)
      have tune {l k} (hk : (hh).Paid ff l k) :
          Tuned (volume i) ((ff).solve l k).J := by
        rw [Furnace.solve_finish]
        exact q.tune (f.lit l).warm ((f.lit l).solve_done hk)
      have rest {w : Aurora.Widths} {F} (hf : Fletch (volume i) w F) :
          LiftsOn (Function.uncurry (restJet F)) {z | Walk (volume i) z.2} :=
        hf.lift.comp ((LiftsOn.id.fst.post lift_rest).pair LiftsOn.id.snd) (fun _ => id)
      have eq (J) : arrow (volume i) J = restJet (sight (volume i) J) := rfl
      -- Lift jet via restriction to rest.
      rw [eq, eq, ← Pi.sub_apply, ← Pi.sub_apply, ← feeZ_sub]
      have lift {l k} (hk : (hh).Paid ff l k) :
          LiftsOn (Function.uncurry (restJet (sight (volume i) ((ff).solve l k).J)))
            {z | Walk (volume i) z.2} :=
        rest (t.fletch ((f.lit l).ticket hk).graded.J)
      exact price_feeZ hx ((lift hk).sub (lift hk'))
        fun z => q.lip (a := Sky.rest v) (a' := Sky.rest v) (tune hk) (tune hk') (hx.slide 0 z)
          fun _ hΩ _ => close.J _ _ hΩ }

/-! ## Burner credentials -/

private theorem tapes : Tapes o :=
  have g := h.honest.package.guide
  have au := h.honest.package.authentic
  { session :=
      { shed := h.shelter
        venue :=
          let ⟨_, _, c⟩ := g.sprite
          c.toVenue
        geo := au.lens.geometry
        sound := (scanValid o).sound
        admission := au.admission (scanValid o).sound }
    valid := scanValid o
    hot := h.honest.hot
    guard := h.honest.guarded
    tour := (h.yard.wall (running (volume i))).tour
    soft := by
      intro X m active
      obtain ⟨sh, _⟩ := (g.soft X m ⟨0, ∅, 0, ∅⟩).mp active
      obtain ⟨u, v⟩ := (g.credible.suite.fuzzy _ _).mp sh
      exact ⟨u.1, v⟩
    held := fun m n =>
      let r := h.honest.package.held m n
      ⟨r.1, r.2.2.2⟩
    voice := fun g => (au.debut (scanValid o) g).voice }

private theorem widening : Widens o := by
  have run := dawnRunning (volume i)
  have valid := (h.daily run).valid
  have forge := (h.station run).wall.forge
  have au := h.honest.package.authentic
  have w := au.fanfare.widens (age_valid (volume i)) run.1 (age_valid (volume i)).next
  refine ⟨forge, ?_, ?_⟩
  · intro p hp bearing i j
    refine ⟨w.canvas (hp i j).1 (fun _ d l c g n => ?_), fun e => by cases e⟩
    have past : Past o.a d.2.2 := by
      intro u
      refine c (.inr ?_)
      exact UpTo.strict.mp (u.trans (.of_le (by norm_num)))
    obtain rfl := bearing.entry i j g n past
    exact (au.admission valid.sound).affordable.zero d
  intro F fire
  have wavesum {α} (u : Finset α) (p : α → Packet (volume i).page)
      (hp : ∀ d, (o.hearth dawn).Wave (p d)) :
      (o.hearth dawn).Wave (∑ d ∈ u, p d) :=
    Finset.sum_induction _ _ (fun _ _ => forge.wave_add)
      ((forge.lit .full).zero_feedback.wave) (fun d _ => hp d)
  exact wavesum _ _ fun d => wavesum _ _ fun i =>
    h.honest.seed_wave valid Season.warm_valid (w.contract (fire.good d i))
      (fun e => by cases e)

private theorem crate : Crate o z :=
  { tapes h with
    goods := Fore.dawn h.honest
    lab := h.station (running (volume i))
    mask := (wick.lid h.shelter).fits (h.daily (running (volume i)))
    widens := widening h
    spot := fun y y' c a t =>
      h.yard.beyondF (running (volume i)) (running (volume i)) y' y
        (Crate.chop (volume i)) c a t.1 t.2
    law := fun y =>
      let r := h.yard.finish y.running y.running y.legal y.legal .full
      ⟨(r.moves y.moving.1 y.moving.2).F, (r.real y.real.1 y.real.2).F⟩ }

end

section
variable {s : Flame o.a} {bat : Campaign.Bat i} {k : Page (volume i)}
variable (h : Mooring i z o s bat k)
include h

private theorem cashier : Cashier o s :=
  have g := RegisterTheory.guild h.toBadge (running (volume i))
  { tapes h.toBadge with
    linear := h.honest.package.authentic.linear
    stable := h.stable
    register := RegisterTheory.register h.toBadge h.stable
    add := fun u v => u.add v (h.toBadge.station (running (volume i))).wall.forge
    launch := fun f pair p u =>
      let ⟨c, m, r⟩ := g.buy f pair (p.mono (by rw [cut_leaf]; eprice [(volume i).yr.pos]))
      ⟨c, g.tidy f, m, r, u⟩
    paid := fun f p => (g.price f p).mono (by rw [cut_leaf]; eprice [(volume i).yr.pos])
    seed_wave := fun f => h.honest.seed_wave (scanValid o) Season.warm_valid f
      (fun e => by cases e) }

/-- At idle we have a full start; its seed is known exactly. -/
private theorem coated :
    coat o .full .full (plate o k) = k.2 := by
  have hot := h.honest.hot
  have place := hot.place (l := .full) (t := .full)
    ((Age.idle_valid (volume i)).showing (f_pos (volume i)) _) (τ := .active 1.2)
    (by constructor <;> norm_num) (fun _ e => by cases e)
  have fb := ((hot.sound.lit place).ticket h.arm.paid).feedback
  funext a
  rw [coat, plate, Forge.out_start]
  exact Assay.seed_eq_iff.mpr (fb.fixed a)

variable {σ : G.Lyre.Skin (volume i).page} {T : Tinder o.a}

private theorem start (stock : Stock o s σ T) :
    Bank o z (plate o k) (plate o k) T.bank := by
  refine (crate h.toBadge).start h.gantry stock.bank stock.cool ?_ ?_
  · rw [coated h, stock.reserve]
    exact h.arm.price.2
  · rw [coated h, stock.reserve]
    intro a
    rw [Dock.trim, Pi.sub_apply, h.arm.tune, sub_self]

/-- Prices for a blaze at this arm. -/
private theorem pay {F₀ Y Y' F} (u : Bank o z (plate o k) (plate o k) F₀)
    (v : Blaze o z (plate o k) Y Y' F) :
    Report o F₀ (warmth (volume i)) (out o .full (plate o k)) ∧
    Report o F (warmth (volume i)) (out o .full Y') := by
  obtain ⟨_, c⟩ := h.charged
  have fire := crate h.toBadge
  refine (credit h.toBadge).report
    ⟨u.fire, u.fits.legal, u.fits.moving, ?_⟩ ⟨v.fire.toFire, v.fits.legal, v.fits.moving, ?_⟩
    ?_ (flat_initial h.honest.package.guide.toPrerequisites c
      (fun _ => (h.toBadge.radial (running (volume i))).met))
    (initial_gap c h.arm)
  · rw [fire.coat_wall u, add_sub_cancel_left]
    exact (fire.mild u).price
  · rw [v.coat, add_sub_cancel_left]
    exact fire.ash_price v.mild
  · intro p a a' hp hf
    refine fire.lab.balance_gift a a' 0 v.change.balance hp ?_
    exact fun X hx => hf X (tent_zone h.toBadge.shelter hx)

private theorem launch :
    ∃ Y F, Entry z o s (plate o k) Y F := by
  have buyer := BuyerLaw.buy h.honest ⟨0, ∅, 0, ∅⟩
  obtain ⟨Q, sg⟩ := MatchLaw.sell h.honest _ buyer.access
  have f := cashier h
  have stock := f.stock sg
  have bank := start h stock
  exact Equipped.steer ⟨crate h.toBadge, stock, buyer, f.register, bank, pay h bank⟩

end

omit [Zoom]

/-- Under the track marker (also needed transitively upstream). -/
theorem provider [Block] : Theory where
  enter h := launch h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Pre.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
