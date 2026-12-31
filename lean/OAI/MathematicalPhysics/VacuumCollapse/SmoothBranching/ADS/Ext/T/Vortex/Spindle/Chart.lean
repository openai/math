module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle.Cylinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Strip/dress: plane versus cylinder

Swap between waves on the meridian plane and profiles on the
cylinder. Separate variables for the Laplacian. Use this for the
`pot` interaction kernel by inferring the Fourier coefficients
and even the polar mass formula directly from a Poisson equation
with far condition.

For landmarks and the comparison to ADS `ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc

attribute [local instance] Radii.seedSpec

variable [Request] [Design] [Block] [Ridge] [Radii.Seed]
variable [TransferTheory] [RenderIntegrationTheory]
  [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [ElemTheory]

-- We use these theories as a package throughout the solver.

set_option linter.unusedSectionVars false

variable {σ : Strip} {p : ℝ}

section

open scoped ComplexConjugate

/-- Center shift, log radius, radius. -/
def center := -(β true).log / (2*t)
def lam (x : K) := t*(x+center)
def R (x : K) := (lam x).exp
def circle : K := 2 * K.pi
def Z (x θ : K) := Luma.polar (R x) (circle * θ)

variable {x y : K}

theorem circ : ExactPrice 0 circle := by unfold circle; zprice []
theorem cn : circle ≠ 0 := circ.low.ne_zero

theorem center_price : Price 0 center := by
  have d : β true ∈ disc 0 1 := β_close.high wpos
  have h := (hol_log (by zprice [])).price_sub_disc
    (fun _ h => ((Shadows.one.on_disc h).log one_ne_zero).price) d mem_disc_self β_close
  have g : Price w (β true).log := by simpa using h
  unfold center; zprice [g, tprice]

structure Zone (x : K) : Prop where
  ok : ExpOK (lam x)
  neg : ExpOK (-lam x)

theorem Zone.pos (h : Zone x) : 0 < R x := (K.exp_pos_iff h.ok).mpr h.neg
theorem Zone.log (h : Zone x) : (R x).log = lam x := K.log_exp h.ok h.pos
theorem Zone.radius (h : Zone x) (θ) : Luma.radius (Z x θ) = R x :=
  Luma.radius_polar h.pos.le _
theorem Zone.height (h : Zone x) (θ) : Luma.height (Z x θ) = x + center := by
  rw [Luma.height, h.radius, h.log]
  exact mul_div_cancel_left₀ _ tn

theorem zone_of_small (h : High 0 (lam x)) : Zone x := ⟨h.expOK, h.neg.expOK⟩

theorem zone (h : Price 0 x) : Zone x :=
  zone_of_small (Luma.log_arg (h.add center_price))

theorem ring (h : Price 0 x) (θ) : Luma.Ring (Z x θ) :=
  Luma.ring_polarLog (h.add center_price) _

theorem Zone.onRing (h : Zone x) {θ} (g : Luma.Ring (Z x θ)) : Price 0 x := by
  simpa [h.height] using g.height_price.sub center_price

def absc (Y : KV 2) := Luma.height Y - center
def arg (Y : KV 2) := Luma.angle Y / circle

variable {Y : KV 2}

theorem absc_lam (Y) : lam (absc Y) = (Luma.radius Y).log := by
  rw [lam, absc, sub_add_cancel]
  exact mul_div_cancel₀ _ tn

theorem absc_R (h : 0 < Luma.radius Y) : R (absc Y) = Luma.radius Y := by
  rw [R, absc_lam, K.exp_log h]

theorem absc_zone (h : 0 < Luma.radius Y) : Zone (absc Y) :=
  let e := absc_lam Y ▸ (ExpOK.log _)
  ⟨e, (K.exp_pos_iff e).mp (show 0 < R (absc Y) from (absc_R h).symm ▸ h)⟩

theorem absc_price (h : Luma.Ring Y) : Price 0 (absc Y) := h.height_price.sub center_price

theorem absc_Z (h : 0 < Luma.radius Y) : Z (absc Y) (arg Y) = Y := by
  rw [Z, arg, absc_R h, mul_div_cancel₀ _ cn, Luma.polar_angle]

theorem absc_ring (h : 0 < Luma.radius Y) (g : Price 0 (absc Y)) : Luma.Ring Y :=
  (absc_Z h) ▸ ring g (arg Y)

theorem Zone.absc_eq (h : Zone x) (θ) : absc (Z x θ) = x := by rw [absc, h.height, add_sub_cancel_right]

theorem Z_period (x) : PeriodicZ (Z x) := by
  intro θ n hn
  simp only [Z, mul_add, mul_comm circle n]
  exact Luma.polar_period (cartInt_k.mp hn) _ _

theorem Z_neg (x θ) : Z x (-θ) = Ell.Mer.swap (Z x θ) := by
  apply ext2 <;> simp [Z, Luma.polar] <;> rfl

theorem lam_lifts : Lifts lam := (LiftsOn.const _).mul (LiftsOn.id.add (.const _))

theorem R_lifts : LiftsOn R {x | Zone x} := (lam_lifts.restrict _).exp (fun _ h => Zone.ok h)

theorem Z_lifts : LiftsOn (Function.uncurry Z) {z | Zone z.1} := by
  have h := R_lifts.comp (U := {z : K × K | Zone z.1}) LiftsOn.id.fst (fun _ h => h)
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact h.mul ((LiftsOn.const _).mul LiftsOn.id.snd).cos
  · exact h.mul ((LiftsOn.const _).mul LiftsOn.id.snd).sin

theorem Z_slice (hx : Zone x) : Lifts (Z x) :=
  Z_lifts.comp ((LiftsOn.const x).pair .id) (fun _ _ => hx)

theorem R_exact (hx : Price 0 x) : ExactPrice 0 (R x) := by
  rw [← (zone hx).radius 0]
  exact (ring hx 0).exact

theorem R_hol (hx : Price 0 x) : Hol R (disc 0 x) :=
  (Luma.hol_level (hx.add center_price)).comp (Hol.id.add (.const center))
    (fun _ h => by simpa [disc] using h)

/-! ## Weight and carrier -/

def yard := (circle*t).sqrt
def weight (x) := yard * R x

theorem yard_sq : yard^2 = circle*t := K.sq_sqrt (by unfold circle; zprice +sign [tpos])

theorem yard_exact : ExactPrice τVal yard := by
  have tp := tprice; unfold w at tp
  zprice [tp, circ, yard_sq]

theorem wt_exact (hx : Price 0 x) : ExactPrice τVal (weight x) := by
  simpa [weight] using yard_exact.mul (R_exact hx)

theorem Zone.wt (h : Zone x) : weight x ≠ 0 := mul_ne_zero yard_exact.low.ne_zero h.pos.ne'

def pitch (i : Hand) (k : ℕ) := k * Round.wind i

theorem pitch_int (i k) : IntK (pitch i k) := (IntK.natCast _).mul (Round.wind_int i)

def mask (i : Hand) (k : ℕ) (Y : KV 2) := KC.wave (-(k : K) * Luma.turn Round.wind Y i)

theorem mask_wave (i k Y) : mask i k Y = Luma.wave (-pitch i k) Y := by
  simp only [mask, Luma.turn, Pi.smul_apply, smul_eq_mul, KC.wave, Luma.wave, pitch]
  congr 1
  change circle * (_ * (_ / circle * _)) = _
  field_simp [cn]

theorem mask_Z (i k) (h : Zone x) (θ) : mask i k (Z x θ) = waveZ (-pitch i k) θ := by
  rw [mask_wave, Z, Luma.wave_polar (pitch_int i k).neg h.pos, waveZ, pairZ_k, KC.wave]
  congr 1; unfold circle; ring

/-- Weighted polar lift demodulated at pitch n. The argument x will
usually be on the ring. -/
def view (n : K) (u : Wave) : Cylinder := fun x θ =>
  weight x • (waveZ (-n) θ * u (Z x θ))

theorem view_period {n} (hn : IntK n) (u x) : PeriodicZ (view n u x) :=
  fun θ m hm => by
    rw [view, view, Z_period _ _ _ hm, periodicZ_waveZ (cartInt_k.mpr hn.neg) _ _ hm]

theorem view_lifts (n) {u} (hu : Lifts u) :
    LiftsOn (Function.uncurry (view n u)) {z | Zone z.1} := by
  unfold Function.uncurry view
  simp only [waveZ, pairZ_k]
  exact ((LiftsOn.const _).mul (R_lifts.comp LiftsOn.id.fst (fun _ h => h))).smul
    (((LiftsOn.const _).mul LiftsOn.id.snd).wave.mul (hu.comp Z_lifts (fun _ _ => trivial)))

theorem view_add (n u v) : view n (u+v) = view n u + view n v :=
  funext fun _ => funext fun _ => by simp [view, mul_add]

theorem view_scale (n) (a : K) (u) : view n (a • u) = a • view n u :=
  funext fun _ => funext fun _ => by simp [view, smul_comm _ a]

/-! ## From plane -/

open Classical in
@[no_expose] def strip (i : Hand) (k : ℕ) (u : Wave) : Cylinder :=
  fun x => if Price 0 x then view (pitch i k) u x else 0

variable {i : Hand} {k : ℕ} {u : Wave}

theorem strip_add (i k u v) : strip i k (u+v) = strip i k u + strip i k v := by
  funext x; simp [strip, view_add]; split <;> simp

theorem strip_scale (i k) (a : K) (u) : strip i k (a • u) = a • strip i k u := by
  funext x; simp [strip, view_scale]

theorem strip_face (i k u) (hx : Price 0 x) : strip i k u x = view (pitch i k) u x := by
  rw [strip, ite_eq_left hx]

theorem far (h : Rapid i k u) (hy : ¬Luma.Ring Y) : u Y = 0 := by
  by_contra e; exact hy (h.ring Y e)

theorem strip_zone (h : Rapid i k u) (hx : Zone x) :
    strip i k u x = view (pitch i k) u x := by
  rw [strip]; split
  · rfl
  next g =>
    funext θ
    rw [view, far h (mt hx.onRing g), mul_zero, smul_zero]
    rfl

theorem strip_price (i k) (hu : Price p u) : Price (τVal+p) (strip i k u) := by
  intro x θ
  rw [strip]; split
  · next h =>
      have e := (wt_exact h).price.smul ((Price.waveZ (-pitch i k) θ).mul (hu (Z x θ)))
      rw [zero_add] at e; exact e
  exact .zero

theorem conj_scale (a : K) (z : KC) : conj (a • z) = a • conj z :=
  KC.ext (by simp) (by simp)

theorem strip_clear (i k) (h : Reversible u) : Clear (strip i k u) := by
  intro x θ
  rw [strip]; split
  · rw [view, view, Z_neg, h, conj_scale]
    simp [conj_waveZ, waveZ_neg_right, waveZ_neg_left]
  simp

private theorem patches {A R : Type} [Reps A R] {P Q : A → Prop}
    (d : DetectOn Set.univ P) (e : DetectOn Set.univ Q) (cov : ∀ a, ¬Q a → P a)
    {u : A → KC} (h : LiftsOn u {a | P a}) (g : ∀ a, Q a → u a = 0) : Lifts u := by
  apply LiftsOn.glue (fun b : Bool => cond b Q P)
  · rintro (_|_)
    · exact d
    exact e
  · intro a _
    by_cases h : Q a
    · exact ⟨true, h⟩
    exact ⟨false, cov _ h⟩
  · rintro (_|_)
    · exact h.mono (fun _ ha => ha.2)
    · exact (LiftsOn.const 0).congr (fun _ ha => (g _ ha.2).symm)

theorem strip_fine (h : Rapid i k u) : Fine (strip i k u) where
  period x := by
    rw [strip]; split
    · exact view_period (pitch_int i k) u x
    exact fun _ _ _ => rfl
  far e θ := by rw [strip, ite_eq_right e]; rfl
  lifts := by
    apply patches
      (.high (lam_lifts.comp LiftsOn.id.fst (fun _ _ => trivial)) 0)
      (.not_price LiftsOn.id.fst 0) (fun _ g => Luma.log_arg ((not_not.mp g).add center_price))
    · exact ((view_lifts _ h.lifts).mono (fun _ a => zone_of_small a)).congr
        (fun _ a => congrFun (strip_zone h (zone_of_small a)).symm _)
    · intro z g; rw [Function.uncurry, strip, ite_eq_right g]; rfl
  hol z := by
    rw [disc_prod]
    intro a ha g
    by_cases hz : Price 0 z.1
    · have e := Luma.polarLog_curve (hz.add center_price)
        (ha.fst.add (.const center)) (fun _ ht => by simpa [disc] using (g ht).1)
        (θ := circle*z.2) ((Arc.const circle).mul ha.snd) (fun _ ht => by
          change High 0 _; rw [← mul_sub]; zprice [circ, (g ht).2])
      refine (((Arc.const yard).mul (R_hol hz ha.fst (fun _ ht => (g ht).1))).smul
        (h.core e)).congr (fun t ht => ?_)
      have px := (face_disc (g ht).1).mpr hz
      rw [Function.uncurry, strip_face _ _ _ px, view, ← mask_Z _ _ (zone px)]; rfl
    · exact (Arc.const 0).congr (fun _ ht => by
        rw [Function.uncurry, strip, ite_eq_right (mt (face_disc (g ht).1).mp hz)]; rfl)

/-! ## From cylinder -/

open Classical in
@[no_expose] def dress (i : Hand) (k : ℕ) (f : Cylinder) : Wave := fun Y =>
  if Luma.Ring Y then
    (weight (absc Y))⁻¹ • (waveZ (pitch i k) (arg Y) * f (absc Y) (arg Y))
  else 0

theorem dress_add (i k f g) : dress i k (f+g) = dress i k f + dress i k g := by
  funext Y; simp only [dress, Pi.add_apply]; split <;> simp [mul_add]

theorem dress_scale (i k) (a : K) (f) : dress i k (a • f) = a • dress i k f := by
  funext Y; simp only [dress, Pi.smul_apply]; split <;> simp [smul_comm _ a]

theorem dress_far (i k f) (e : ¬Luma.Ring Y) : dress i k f Y = 0 := by rw [dress, ite_eq_right e]

variable {f : Cylinder}

theorem dress_price (i k) (hp : Price p f) : Price (-τVal+p) (dress i k f) := by
  intro Y; rw [dress]; split
  · next h =>
    apply (wt_exact (absc_price h)).low.inv.smul
    simpa using (Price.waveZ (pitch i k) (arg Y)).mul (hp (absc Y) (arg Y))
  exact .zero

theorem dress_angle (i k) (h : Fine f) (hy : 0 < Luma.radius Y)
    {θ} (e : Luma.polar (Luma.radius Y) (circle * θ) = Y) :
    dress i k f Y = (weight (absc Y))⁻¹ • (waveZ (pitch i k) θ * f (absc Y) θ) := by
  rw [dress]; split
  · have d : CartInt (arg Y - θ) := cartInt_k.mpr (by
      have u : IntK ((Luma.angle Y - circle*θ) / circle) :=
        (Luma.polar_eq hy.ne').mp ((Luma.polar_angle Y).trans e.symm)
      rwa [sub_div, mul_div_cancel_left₀ _ cn] at u)
    rw [show arg Y = θ + (arg Y - θ) by ring, h.period _ _ _ d,
      periodicZ_waveZ (cartInt_k.mpr (pitch_int i k)) _ _ d]
  next g => rw [h.far (mt (absc_ring hy) g), mul_zero, smul_zero]

theorem dress_Z (i k) (h : Fine f) (hx : Zone x) (θ) :
    dress i k f (Z x θ) = (weight x)⁻¹ • (waveZ (pitch i k) θ * f x θ) := by
  rw [dress_angle i k h (by rw [hx.radius]; exact hx.pos) (θ := θ)
    (by rw [hx.radius]; rfl), hx.absc_eq]

theorem dress_mask (i k) (h : Fine f) (hx : Zone x) (θ) :
    waveZ (-pitch i k) θ * dress i k f (Z x θ) = (weight x)⁻¹ • f x θ := by
  rw [dress_Z i k h hx, mul_smul_comm, waveZ_neg_left, inv_mul_cancel_left₀ (waveZ_ne_zero _ _)]

theorem dress_view (i k) (h : Fine f) (hx : Zone x) :
    view (pitch i k) (dress i k f) x = f x := by
  funext θ
  rw [view, dress_mask i k h hx, smul_inv_smul₀ hx.wt]

theorem swap_ring : Luma.Ring (Ell.Mer.swap Y) ↔ Luma.Ring Y := by
  simp [Luma.Ring, Luma.gap, Ell.Mer.swap]

theorem dress_rev (i k) (h : Fine f) (hc : Clear f) : Reversible (dress i k f) := by
  intro Y
  by_cases hy : Luma.Ring Y
  · have hx := absc_zone hy.pos
    rw [← absc_Z hy.pos, ← Z_neg, dress_Z i k h hx, dress_Z i k h hx,
      hc, conj_scale, map_mul, conj_waveZ, waveZ_neg_right, waveZ_neg_left]
  rw [dress_far _ _ _ hy, dress_far _ _ _ (mt swap_ring.mp hy), map_zero]

theorem radLift : Lifts Luma.radius := by
  unfold Luma.radius
  simp only [Luma.dot_two]
  exact (((LiftsOn.id.apply 0).mul (LiftsOn.id.apply 0)).add
    ((LiftsOn.id.apply 1).mul (LiftsOn.id.apply 1))).sqrt

def punct : Set (KV 2) := {Y | 0 < Luma.radius Y}

theorem abscLift : LiftsOn absc punct :=
  (((radLift.restrict _).log (fun _ h => ne_of_gt h)).div
    (.const _) (fun _ _ => tn)).sub (.const _)

open Ultra in
private theorem polarLift {u : Wave} {g : KV 2 × K → KC}
    (h : LiftsOn g (punct ×ˢ Set.univ))
    (e : ∀ Y ∈ punct, ∀ θ, Luma.polar (Luma.radius Y) (circle * θ) = Y → u Y = g (Y, θ)) :
    LiftsOn u punct := by
  refine ⟨fun y => h.model (y, Complex.arg ⟨y 0, y 1⟩ / rep circle), ?_⟩
  intro Y hy y hry
  obtain ⟨a, r, k⟩ := Luma.exists_angle_reads hry
  rw [e Y hy (a / circle) (by rw [mul_div_cancel₀ _ cn]; exact k)]
  exact h.models ⟨hy, trivial⟩ (hry.pair (r.div (.rep _) cn))

theorem detect : DetectOn Set.univ (fun Y => ¬ Luma.Ring Y) :=
  (DetectOn.not_price (radLift.sub (.const 1)) _).congr (fun _ _ => not_congr Luma.ring_radius.symm)

theorem dress_lifts (i k) (h : Fine f) : Lifts (dress i k f) := by
  apply patches (.lt (.const 0) radLift) detect (fun _ g => (not_not.mp g).pos)
  · apply polarLift (g := fun z => (weight (absc z.1))⁻¹ •
      (waveZ (pitch i k) z.2 * f (absc z.1) z.2)) _ (fun _ a _ => dress_angle i k h a)
    have x := abscLift.comp (U := punct ×ˢ (Set.univ : Set K))
      LiftsOn.id.fst (fun _ g => g.1)
    simp only [waveZ, pairZ_k]
    exact (((LiftsOn.const _).mul (R_lifts.comp x (fun _ g => absc_zone g.1))).inv
      (fun _ g => (absc_zone g.1).wt)).smul (((LiftsOn.const _).mul LiftsOn.id.snd).wave.mul
        (h.lifts.comp (x.pair LiftsOn.id.snd) (fun _ _ => trivial)))
  · exact fun _ => dress_far i k f

private theorem core_of {u : Wave} (s : ∀ Y, ¬ Luma.Ring Y → u Y = 0)
    (h : ∀ x θ, Price 0 x → Hol (fun z => u (Z z.1 z.2)) (disc 0 (x, θ))) :
    Luma.SmoothCore u := by
  rw [Luma.smoothCore_ring s]
  intro x θ hx
  let b (z : K × K) := (z.1 - center, circle⁻¹ * z.2)
  have eq (z) : Luma.polarLog z.1 z.2 = Z (b z).1 (b z).2 := by
    simp [b, Z, Luma.polarLog, R, lam, t, mul_inv_cancel_left₀ cn]
  simp only [eq]
  refine (h (x - center) (circle⁻¹ * θ) (hx.sub center_price)).comp
    ((Hol.id.fst.sub (.const _)).pair ((Hol.const _).mul Hol.id.snd)) ?_
  rw [disc_prod, disc_prod]
  intro z hz
  refine ⟨?_, ?_⟩
  · simpa [disc, b] using hz.1
  · change High 0 (circle⁻¹ * z.2 - circle⁻¹ * θ)
    have d : High 0 (z.2 - θ) := hz.2; rw [← mul_sub]; zprice [d, circ]

theorem dress_rapid (i k) (h : Fine f) : Rapid i k (dress i k f) where
  lifts := dress_lifts i k h
  ring _ := not_imp_comm.mp (dress_far i k f)
  core := by
    change Luma.SmoothCore (fun Y => mask i k Y * dress i k f Y)
    apply core_of (fun Y e => by rw [dress_far i k f e, mul_zero])
    intro x θ hx z a m
    have m₁ u (hu : u ∈ delta) : (z u).1 ∈ disc 0 x := by
      rw [disc_prod] at m; exact (m hu).1
    have px u hu := (face_disc (m₁ u hu)).mpr hx
    have g := (((Arc.const yard).mul (R_hol hx a.fst (fun _ => m₁ _))).inv
      (fun u hu => (wt_exact (px u hu)).price) (wt_exact (px _ zero_mem_delta)).low).smul
        (h.hol _ a m)
    exact g.congr (fun u hu => by beta_reduce; rw [mask_Z i k (zone (px u hu))]; exact
      (dress_mask i k h (zone (px u hu)) _).symm)

/-! ## Regularity -/

theorem pitch_price (i k) : Price (-v) (pitch i k) := by
  unfold v pitch; zprice [Round.wind_exact i, ltag]

theorem rapidHol (h : Rapid i k u) (Y) : Hol u (disc v Y) := by
  have step {X} (g : X ∈ disc v Y) : High (2*τVal) (X-Y) :=
    High.mono g (by unfold v; karith [ltag, tau_pos])
  by_cases r : Luma.Ring Y
  · have a := (Luma.smoothCore_iff.mp h.core r.core).mono
      (show disc v Y ⊆ _ from fun _ g => Luma.Friend.of_tiny r.price (step g))
    refine ((Luma.hol_wave (pitch_int i k) r.exact vpos.le (pitch_price i k)).mul a).congr
      (fun X _ => ?_)
    change _ * (mask _ _ _ * _) = _
    rw [mask_wave, Luma.wave, Luma.wave, neg_mul, ← mul_assoc, ← KC.phase_add]
    simp
  exact (Hol.const 0).congr (fun _ g => (far h (mt (Luma.ring_iff (step g)).mp r)).symm)

theorem rapidReg (h : Rapid i k u) : RegularZ v u Set.univ :=
  ⟨h.lifts.restrict _, fun _ _ => rapidHol h _⟩

end

/-!
# Polar-mode Laplacian formula
-/

section

open Soft (lap2)
variable [FourierTheory]

structure Sheet (u : Wave) : Prop where
  lifts : Lifts u
  hol (Y) : Hol u (disc v Y)

theorem rapidSheet {i k u} (h : Rapid i k u) : Sheet u := ⟨h.lifts, rapidHol h⟩

variable {u : Wave}

theorem sheet_iff : Sheet u ↔ RegularZ v u Set.univ :=
  ⟨fun h => ⟨h.lifts.restrict _, fun _ _ => h.hol _⟩,
   fun h => ⟨h.liftsOn, fun _ => h.hol _ trivial⟩⟩

def e (j : Fin 2) : KV 2 := Pi.single j 1

@[no_expose] def pd (j : Fin 2) (u : Wave) : Wave := fun Y => difZ u Y (e j)

def expand (u : Wave) : Wave := fun Y => Y 0 • pd 0 u Y + Y 1 • pd 1 u Y
def rotate (u : Wave) : Wave := fun Y => Y 0 • pd 1 u Y - Y 1 • pd 0 u Y

theorem lap_eq (u Y) : lap2 u Y = pd 0 (pd 0 u) Y + pd 1 (pd 1 u) Y :=
  Fin.sum_univ_two _

namespace Sheet
variable {f g : Wave}

theorem germ (h : Sheet u) (Y) : HolAt u Y := ⟨_, h.hol Y⟩

theorem grad (h : Sheet u) (j) : Sheet (pd j u) where
  lifts := by
    have a := (h.lifts.difZ_local (fun Y _ => ⟨Set.subset_univ _, h.hol Y⟩)).comp
      (U := Set.univ) (LiftsOn.id.pair (.const (e j))) (fun _ _ => ⟨trivial, trivial⟩)
    exact a
  hol Y := (h.hol Y).hol_difZ_const (.disc _ _) (e j)

theorem add (h : Sheet f) (k : Sheet g) : Sheet (f+g) :=
  ⟨h.lifts.add k.lifts, fun _ => (h.hol _).add (k.hol _)⟩

theorem sub (h : Sheet f) (k : Sheet g) : Sheet (f-g) :=
  ⟨h.lifts.sub k.lifts, fun _ => (h.hol _).sub (k.hol _)⟩

theorem coord (h : Sheet u) (j) : Sheet (fun Y => Y j • u Y) :=
  ⟨(LiftsOn.id.apply j).smul h.lifts, fun _ => (Hol.id.apply j).smul (h.hol _)⟩

theorem lap (h : Sheet u) : Sheet (lap2 u) := by
  rw [funext (lap_eq u)]
  exact ((h.grad 0).grad 0).add ((h.grad 1).grad 1)

theorem expd (h : Sheet u) : Sheet (expand u) :=
  ((h.grad 0).coord 0).add ((h.grad 1).coord 1)

theorem rot (h : Sheet u) : Sheet (rotate u) :=
  ((h.grad 1).coord 0).sub ((h.grad 0).coord 1)

theorem pd_exp (h : Sheet u) (Y j) :
    pd j (expand u) Y =
      (e j 0 • pd 0 u Y + Y 0 • pd j (pd 0 u) Y) +
      (e j 1 • pd 1 u Y + Y 1 • pd j (pd 1 u) Y) := by
  have id : HasDifZ (fun z => z) Y (e j) (e j) := .id
  have c k := (id.apply k).smul (((h.grad k).germ Y).hasDifZ (e j))
  have d := ((c 0).add (c 1)).difZ
  exact d

theorem pd_rot (h : Sheet u) (Y j) :
    pd j (rotate u) Y =
      (e j 0 • pd 1 u Y + Y 0 • pd j (pd 1 u) Y) -
      (e j 1 • pd 0 u Y + Y 1 • pd j (pd 0 u) Y) := by
  have id : HasDifZ (fun z => z) Y (e j) (e j) := .id
  have c k l := (id.apply k).smul (((h.grad l).germ Y).hasDifZ (e j))
  have d := ((c 0 1).sub (c 1 0)).difZ
  exact d

theorem polar (h : Sheet u) (Y) :
    expand (expand u) Y + rotate (rotate u) Y = (Y ⬝ᵥ Y) • lap2 u Y := by
  rw [expand, rotate, h.pd_exp, h.pd_exp, h.pd_rot, h.pd_rot, lap_eq, Luma.dot_two]
  simp [e]
  module

theorem slope (h : Sheet u) (Y d) :
    difZ u Y d = d 0 • pd 0 u Y + d 1 • pd 1 u Y := by
  change (h.germ Y).difZLinear d =
    _ • (h.germ Y).difZLinear (e 0) + _ • (h.germ Y).difZLinear (e 1)
  rw [← map_smul, ← map_smul, ← map_add]
  exact congrArg _ (ext2 (by simp [e]) (by simp [e]))

end Sheet

variable {x y m : K}

theorem lam_slope (x) : Slope x lam t :=
  (((show Slope x X 1 from HasDifZ.id).add (.const center)).scale t).value (by ring)

theorem Zone.slope (h : Zone x) : Slope x R (R x*t) :=
  HasDifZ.exp (lam_slope x) h.ok

theorem Zone.wt_slope (h : Zone x) : Slope x weight (weight x*t) :=
  (h.slope.scale yard).value (mul_assoc _ _ _).symm

theorem Z_radial (hx : Zone x) (θ) :
    HasDifZ (fun y => Z y θ) x 1 (t • Z x θ) := by
  have q a := (hx.slope.mul (.const a)).value (show _ = t*(R x*a) by simp; ring)
  apply hasDifZ_pi_iff.mpr
  intro j; fin_cases j
  · exact q (circle*θ).cos
  · exact q (circle*θ).sin

theorem Z_rotate (x θ) :
    HasDifZ (Z x) θ circle⁻¹ (vec2 (-Z x θ 1) (Z x θ 0)) := by
  have id : HasDifZ (fun a => a) θ circle⁻¹ circle⁻¹ := .id
  have g := (HasDifZ.const circle).mul id
  rw [zero_mul, zero_add, mul_inv_cancel₀ cn] at g
  apply hasDifZ_pi_iff.mpr
  intro j; fin_cases j
  · have a := (HasDifZ.const (R x)).mul g.cos
    rw [zero_mul, zero_add, mul_one, mul_neg] at a; exact a
  · have a := (HasDifZ.const (R x)).mul g.sin
    rw [zero_mul, zero_add, mul_one] at a; exact a

theorem Sheet.radial (h : Sheet u) (hx : Zone x) (θ) :
    HasDifZ (fun y => u (Z y θ)) x 1 (t • expand u (Z x θ)) :=
  ((Z_radial hx θ).comp (h.germ _)).congr_value (by rw [h.slope, expand]; simp [smul_add, smul_smul])

theorem Sheet.angular (h : Sheet u) (x θ) :
    HasDifZ (fun a => u (Z x a)) θ circle⁻¹ (rotate u (Z x θ)) :=
  ((Z_rotate x θ).comp (h.germ _)).congr_value (by rw [h.slope, rotate]; simp; abel)

theorem Zone.discAt (h : Zone x) (hy : y ∈ disc 0 x) : Zone y := by
  have a : High 0 (lam y - lam x) := by
    unfold lam; rw [← mul_sub, add_sub_add_right_eq_sub]
    simpa using (tprice.price.mono wpos.le).mul_high hy
  exact ⟨h.ok.disc a, h.neg.disc (by simpa [disc, sub_eq_add_neg, add_comm] using a.sub_symm)⟩

theorem Zone.near (h : Zone x) : NearZ x {y | Zone y} :=
  ⟨0, fun _ => h.discAt⟩

/-! ## Fourier coefficient formula -/

def note (b : Bool) (u : Wave) (m : K) : Profile :=
  threadAt b (fun x θ => u (Z x θ)) m

theorem note_eq (b u m x) :
    note b u m x = part b (fourierCoeffZ (fun θ => u (Z x θ)) m) :=
  threadAt_eq ..

theorem note_lifts (b) {u} (h : Lifts u) (m) :
    LiftsOn (note b u m) {x | Zone x} := by
  simp only [funext (note_eq b u m)]
  exact part_lifts b (liftsOn_fourierCoeffZ
    ((h.comp Z_lifts (fun _ _ => trivial)).mono (fun _ a => a.1)) (.const m))

/-- Scaling on one radius. -/
theorem note_scale (b m) {u f : Wave} {c : K} (e : ∀ θ, u (Z x θ) = c • f (Z x θ)) :
    note b u m x = c * note b f m x := by
  rw [note_eq, note_eq, funext e, fourierCoeffZ_smul_k, part_scale]

theorem note_add (b u f m) : note b (u+f) m = note b u m + note b f m :=
  threadAt_add b (fun x θ => u (Z x θ)) (fun x θ => f (Z x θ)) m

theorem Sheet.note_slope (h : Sheet u) (b m) (hx : Zone x) :
    Slope x (note b u m) (t * note b (expand u) m x) := by
  rw [funext (note_eq b u m), note_eq, ← part_scale, ← fourierCoeffZ_smul_k]
  apply HasDifZ.linear (L := partMap b)
  simp only [fourierCoeffZ_apply, waveZ, pairZ_k]
  apply hasDifZ_integralZ (g := fun y θ => KC.wave (-m*θ) • t • expand u (Z y θ)) hx.near
  · exact ((LiftsOn.const _).mul LiftsOn.id.snd).wave.mul
      ((h.lifts.comp Z_lifts (fun _ _ => trivial)).mono (fun _ a => a.1))
  · exact ((LiftsOn.const _).mul LiftsOn.id.snd).wave.mul
      ((LiftsOn.const _).smul
        ((h.expd.lifts.comp Z_lifts (fun _ _ => trivial)).mono (fun _ a => a.1)))
  · intro y hy θ _
    have d := (HasDifZ.const (KC.wave (-m*θ))).mul (h.radial hy θ)
    rw [zero_mul, zero_add] at d; exact d

theorem Sheet.coeff_rot (h : Sheet u) (hx : Zone x) (hm : IntK m) :
    fourierCoeffZ (fun θ => rotate u (Z x θ)) m =
      (KC.I * KC.ofK m) * fourierCoeffZ (fun θ => u (Z x θ)) m := by
  have q : 2*K.pi*pairZ m circle⁻¹ = m := by
    change circle * _ = m
    rw [pairZ_k, mul_left_comm, mul_inv_cancel₀ cn, mul_one]
  rw [fourierCoeffZ_of_hasDifZ (h.lifts.comp (Z_slice hx) (fun _ _ => trivial))
    (fun a j g => congrArg u (Z_period _ _ _ g))
    (h.rot.lifts.comp (Z_slice hx) (fun _ _ => trivial)) (h.angular x) (cartInt_k.mpr hm), q]
  rfl

theorem Sheet.note_rot (h : Sheet u) (hx : Zone x) (b) (hm : IntK m) :
    note b (rotate (rotate u)) m x = (-m^2) * note b u m x := by
  rw [note_eq, note_eq, h.rot.coeff_rot hx hm, h.coeff_rot hx hm,
    ← mul_assoc, ← sq, mul_pow, KC.I_sq, neg_one_mul, ← part_scale]
  simp [Algebra.smul_def]

theorem Sheet.note_polar (h : Sheet u) (hx : Zone x) (b) (hm : IntK m) :
    note b (expand (expand u)) m x = m^2 * note b u m x + (R x)^2 * note b (lap2 u) m x := by
  have d θ : (expand (expand u) + rotate (rotate u)) (Z x θ) =
      (R x)^2 • lap2 u (Z x θ) := by
    rw [Pi.add_apply, h.polar, ← Luma.sq_radius, hx.radius]
  have e := note_scale b m d
  rw [note_add, Pi.add_apply, h.note_rot hx b hm] at e
  rw [← e]; ring

/-! ## Demodulated coefficients -/

def tone (n : K) (u : Wave) (b : Bool) (m : K) := threadAt b (view n u) m

theorem tone_eq (n u b m x) :
    tone n u b m x = weight x * note b u (m+n) x := by
  rw [tone, threadAt_eq, note_eq]
  unfold view
  simp only [← smul_eq_mul]
  rw [fourierCoeffZ_smul_k, fourierCoeffZ_modulate, sub_neg_eq_add, part_scale, smul_eq_mul]

theorem tone_add (n u f b m) : tone n (u+f) b m = tone n u b m + tone n f b m := by
  unfold tone
  rw [view_add, threadAt_add]

theorem tone_scale (n b m) {u f : Wave} {c : K} (e : ∀ θ, u (Z x θ) = c • f (Z x θ)) :
    tone n u b m x = c * tone n f b m x := by
  rw [tone_eq, tone_eq, note_scale _ _ e, mul_left_comm]

theorem Sheet.tone_slope (h : Sheet u) (hx : Zone x) (n b m) :
    Slope x (tone n u b m) (t * (tone n u b m x + tone n (expand u) b m x)) := by
  rw [tone_eq, tone_eq, funext (tone_eq n u b m)]
  exact (hx.wt_slope.mul (h.note_slope b (m+n) hx)).value (by ring)

theorem Slope.zone {f g : Profile} {d} (h : Slope x f d) (hx : Zone x)
    (e : ∀ y, Zone y → f y = g y) : Slope x g d :=
  HasDifZ.congr h (Filter.eventually_of_mem (disc_mem_nhdsZ 0) (fun _ hy => e _ (hx.discAt hy)))

theorem Sheet.tone_second (h : Sheet u) (hx : Zone x) (hm : IntK m)
    {n} (hn : IntK n) (b) {f : Profile} (e : ∀ y, Zone y → tone n u b m y = f y) :
    second true f x =
      t^2 * ((m+n)^2 * f x + (R x)^2 * tone n (lap2 u) b m x) := by
  have d y (hy : Zone y) := ((h.tone_slope hy n b m).zone hy e).eq
  have s := (h.tone_slope hx n b m).add (h.expd.tone_slope hx n b m)
  have j := ((s.scale t).zone hx (g := D f) (fun y hy => (d y hy).symm)).eq
  simp only [second, ht_t, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, C_apply]
  rw [j, d x hx, ← e x hx]
  simp only [tone_eq, h.note_polar hx b (hm.add hn)]
  karith

theorem tone_dress (i k) {f} (h : Fine f) (hx : Zone x) (b m) :
    tone (pitch i k) (dress i k f) b m x = threadAt b f m x := by
  rw [tone, threadAt_eq, threadAt_eq, dress_view _ _ h hx]

theorem tone_strip (i k u) (hx : Price 0 x) (b m) :
    tone (pitch i k) u b m x = threadAt b (strip i k u) m x := by
  rw [tone, threadAt_eq, threadAt_eq, strip_face _ _ _ hx]

theorem note_ext {u f} (hu : Lifts u) (hf : Lifts f) (hx : Zone x)
    (eq : ∀ b m, IntK m → note b u m x = note b f m x) :
    ∀ θ, u (Z x θ) = f (Z x θ) :=
  congrFun (fourierCoeffZ_inj (hu.comp (Z_slice hx) (fun _ _ => trivial))
    (fun _ _ h => congrArg u (Z_period _ _ _ h)) (hf.comp (Z_slice hx) (fun _ _ => trivial))
    (fun _ _ h => congrArg f (Z_period _ _ _ h))
    (fun m hm => part_ext (fun b => by
      have k := eq b m (cartInt_k.mp hm); rw [note_eq, note_eq] at k; exact k)))

structure Audible (u : Wave) : Prop where
  lifts : Lifts u
  far {Y} : ¬ Luma.Ring Y → u Y = 0

theorem rapidAudible {i k u} (h : Rapid i k u) : Audible u :=
  ⟨h.lifts, far h⟩

namespace Audible
variable {f : Wave}

theorem zero : Audible 0 := ⟨.const _, fun _ => rfl⟩

theorem add (h : Audible u) (k : Audible f) : Audible (u+f) :=
  ⟨h.lifts.add k.lifts, fun e => by simp [h.far e, k.far e]⟩

theorem smul (h : Audible u) {a : KV 2 → K} (k : Lifts a) :
    Audible (fun Y => a Y • u Y) :=
  ⟨k.smul h.lifts, fun e => by simp [h.far e]⟩

theorem mul (h : Audible u) {a : KV 2 → KC} (k : Lifts a) :
    Audible (fun Y => a Y * u Y) :=
  ⟨k.mul h.lifts, fun e => by simp [h.far e]⟩

theorem grad (h : Audible u) (s : Sheet u) (j) : Audible (pd j u) where
  lifts := (s.grad j).lifts
  far hy := (difZ_congr
    (Filter.eventually_of_mem (disc_mem_nhdsZ (2*τVal)) (fun _ g => h.far (mt (Luma.ring_iff g).mp hy)))
    (e j)).trans (difZ_const _ _ _)

theorem lap (h : Audible u) (s : Sheet u) : Audible (lap2 u) := by
  rw [funext (lap_eq u)]
  have q j := (h.grad s j).grad (s.grad j) j
  exact (q 0).add (q 1)

theorem ext (h : Audible u) (k : Audible f) {n} (hn : IntK n)
    (eq : ∀ b m, IntK m → ∀ x, Price 0 x → tone n u b m x = tone n f b m x) : u = f := by
  funext Y
  by_cases r : Luma.Ring Y
  · rw [← absc_Z r.pos]
    have hx := absc_zone r.pos
    refine note_ext h.lifts k.lifts hx (fun b m hm => ?_) _
    have q := eq b (m-n) (hm.sub hn) _ (absc_price r)
    rw [tone_eq, tone_eq, sub_add_cancel] at q
    exact mul_left_cancel₀ hx.wt q
  rw [h.far r, k.far r]

end Audible

end

/-!
# Kernel formula from polar boundary conditions
-/

section

structure Ode (m : K) (u d ρ : Profile) (charge : K) : Prop where
  source : Fleet ρ
  lift : LiftsOn u {x | Zone x}
  nextLift : LiftsOn d {x | Zone x}
  first {x} : Zone x → Slope x u (t * d x)
  next {x} : Zone x → Slope x d (t*m^2*u x + ρ x)
  origin {x} (hx : Zone x) (p : ℝ) :
    ∃ y, Zone y ∧ y ≤ x ∧ Beyond (-y) ∧ Price p (d y) ∧ (m ≠ 0 → Price p (u y))
  outer {x} (hx : Zone x) (p : ℝ) :
    ∃ y, Zone y ∧ x ≤ y ∧ Beyond y ∧ Price p (d y - charge) ∧
      Price p (u y - lam y * charge)

variable {m x y : K} {u d ρ : Profile} {charge : K}

theorem lam_mono : Monotone lam :=
  fun _ _ h => mul_le_mul_of_nonneg_left (add_le_add_left h _) tpos.le

theorem Zone.segment (hx : Zone x) (hy : Zone y) : Set.uIcc x y ⊆ {z | Zone z} := by
  intro z hz
  rcases Set.mem_uIcc.mp hz with h|h
  · exact ⟨hy.ok.of_le (lam_mono h.2), hx.neg.of_le (neg_le_neg (lam_mono h.1))⟩
  exact ⟨hx.ok.of_le (lam_mono h.2), hy.neg.of_le (neg_le_neg (lam_mono h.1))⟩

theorem Fleet.wall_right (h : Fleet ρ) (hx : Beyond x) : wall ρ x = x * tot ρ := by
  rw [wall_eq]; simp [future, h.past_right hx, h.weight.past_right hx]

namespace Ode

private theorem fixed (h : LiftsOn u {x | Zone x}) (hx : Zone x) (hy : Zone y)
    (e : ∀ z, Zone z → Slope z u 0) : u x = u y :=
  eq_of_hasDifZ_zero (h.mono (hy.segment hx))
    (fun _ g => e _ (hy.segment hx ⟨g.1.le, g.2.le⟩))

theorem slope_zero (h : Ode 0 u d ρ charge) (hx : Zone x) : d x = past ρ x := by
  apply sub_eq_zero.mp; apply zero_of_price; intro p
  obtain ⟨y, hy, _, b, k, _⟩ := h.origin hx p
  have g := fixed (h.nextLift.sub (h.source.past_lifts.restrict _)) hx hy
    (fun z hz => ((h.next hz).sub (h.source.past_has z)).value (by ring))
  rw [g, h.source.past_left b, sub_zero]; exact k

theorem charge_zero (h : Ode 0 u d ρ charge) : tot ρ = charge := by
  apply sub_eq_zero.mp; apply zero_of_price; intro p
  obtain ⟨y, hy, _, b, k, _⟩ := h.outer (zone (x := 0) .zero) p
  rwa [h.slope_zero hy, h.source.past_right b] at k

theorem solution_zero (h : Ode 0 u d ρ charge) (hx : Zone x) :
    u x = t * (wall ρ x + center * charge) := by
  apply sub_eq_zero.mp; apply zero_of_price; intro p
  obtain ⟨y, hy, _, b, _, k⟩ := h.outer hx p
  have g := fixed (h.lift.sub ((LiftsOn.const t).mul
    ((h.source.wall_lifts.restrict _).add (.const (center*charge))))) hx hy
    (fun z hz => ((h.first hz).sub
      ((Slope.add (h.source.wall_has z) (.const _)).scale t)).value (by rw [h.slope_zero hz]; ring))
  rw [g, h.source.wall_right b, h.charge_zero, ← add_mul, ← mul_assoc]; exact k

/-! ### Wronskians -/

private def test (x a : K) : Profile := fun z => (t*a*(z-x)).exp

private theorem test_has {a z} (g : t*a*(z-x) ≤ 0) :
    Slope z (test x a) (test x a z * (t*a)) :=
  HasDifZ.exp
    ((((show Slope z X 1 from HasDifZ.id).sub (.const x)).scale (t*a)).value (by ring))
    (.of_nonpos g)

private theorem test_price {a z} (g : t*a*(z-x) ≤ 0) : Price 0 (test x a z) := by
  apply Price.one.of_abs_le
  rw [test, abs_of_nonneg (K.exp_nonneg (.of_nonpos g)), abs_one, ← K.exp_zero]
  exact K.exp_le_exp .zero g

private theorem wr (h : Ode m u d ρ 0) (hx : Zone x) (a) (ea : a^2 = m^2)
    (hy : Zone y) (l : ∀ z ∈ Set.uIcc y x, t*a*(z-x) ≤ 0) (s : Fleet (test x a * ρ)) :
    d x - a * u x - past (test x a * ρ) x =
      test x a y * (d y - a*u y) - past (test x a * ρ) y := by
  let f := test x a * (d - C a * u) - past (test x a * ρ)
  have lift : LiftsOn (test x a) (Set.uIcc y x) :=
    ((LiftsOn.const _).mul (LiftsOn.id.sub (.const _))).exp (fun _ g => .of_nonpos (l _ g))
  have e : f x = f y := by
    refine eq_of_hasDifZ_zero
      ((lift.mul ((h.nextLift.sub ((LiftsOn.const _).mul h.lift)).mono (hy.segment hx))).sub
        (s.past_lifts.restrict _)) ?_
    intro z g
    have b : z ∈ Set.uIcc y x := ⟨g.1.le, g.2.le⟩
    have hz := hy.segment hx b
    refine (((test_has (l z b)).mul ((h.next hz).sub ((h.first hz).scale a))).sub
      (s.past_has z)).value ?_
    simp only [Pi.sub_apply, Pi.mul_apply, C_apply, ← ea]
    karith
  simpa [f, show test x a x = 1 from by simp [test]] using e

private theorem wr_price (x a : K) (p : ℝ) :
    ∃ q, ∀ y, t*a*(y-x) ≤ 0 → Price q (d y) → Price q (u y) →
      Price p (test x a y * (d y - a*u y)) := by
  obtain ⟨r, hr⟩ := PriceFinite.exists_price a
  refine ⟨max p (p-r), fun y g v w => ?_⟩
  have z := hr.mul (w.mono (le_max_right _ _))
  rw [add_sub_cancel] at z
  simpa using (test_price g).mul ((v.mono (le_max_left _ _)).sub z)

private theorem wr_left (h : Ode m u d ρ 0) (hx : Zone x) (hm : 0 < m)
    (s : Fleet (test x m * ρ)) :
    d x - m * u x = past (test x m * ρ) x := by
  apply sub_eq_zero.mp; apply zero_of_price; intro p
  obtain ⟨q, v⟩ := wr_price (u := u) (d := d) x m p
  obtain ⟨y, hy, l, b, k, j⟩ := h.origin hx q
  have g z (e : z ∈ Set.uIcc y x) : t*m*(z-x) ≤ 0 := by
    rw [Set.uIcc_of_le l] at e
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos tpos hm).le (sub_nonpos.mpr e.2)
  rw [h.wr hx m rfl hy g s, s.past_left b, sub_zero]
  exact v y (g y Set.left_mem_uIcc) k (j hm.ne')

private theorem wr_right (h : Ode m u d ρ 0) (hx : Zone x) (hm : 0 < m)
    (s : Fleet (test x (-m) * ρ)) :
    d x - -m * u x = -future (test x (-m) * ρ) x := by
  apply sub_eq_zero.mp; apply zero_of_price; intro p
  obtain ⟨q, v⟩ := wr_price (u := u) (d := d) x (-m) p
  obtain ⟨y, hy, l, b, k, j⟩ := h.outer hx q
  have g z (e : z ∈ Set.uIcc y x) : t*(-m)*(z-x) ≤ 0 := by
    rw [Set.uIcc_of_ge l] at e
    rw [mul_neg, neg_mul, neg_nonpos]
    exact mul_nonneg (mul_pos tpos hm).le (sub_nonneg.mpr e.1)
  rw [future, Pi.sub_apply, C_apply, neg_sub, sub_sub_eq_add_sub, add_sub_right_comm,
    h.wr hx (-m) (neg_sq _) hy g s, s.past_right b, sub_add_cancel]
  exact v y (g y Set.left_mem_uIcc) (by simpa using k) (by simpa using j)

private theorem green_raw (h : Ode m u d ρ 0) (hx : Zone x) (hm : 0 < m)
    (s : Fleet (test x m * ρ)) (r : Fleet (test x (-m) * ρ)) :
    u x = -(Orbit.link m * (past (test x m * ρ) x + future (test x (-m) * ρ) x)) := by
  rw [Orbit.link, ← h.wr_left hx hm s, ← neg_eq_iff_eq_neg.mpr (h.wr_right hx hm r)]
  field_simp [hm.ne']
  ring

private theorem past_zero : past 0 = 0 := by simpa using past_sub 0 0
private theorem future_zero : future 0 = 0 := by simpa using future_sub 0 0

theorem homogeneous (h : Ode m u d 0 0) (hx : Zone x) (hm : 0 < m) : u x = 0 := by
  have s a : Fleet (test x a * 0) := by rw [mul_zero]; exact h.source
  rw [h.green_raw hx hm (s _) (s _)]
  simp [past_zero, future_zero]

private theorem test_shift (hx : Price 0 x) (hr : Fleet ρ) {a} (ha : Price 0 a) :
    test x a * ρ = C (fan true (-a) x) * (fan true a * ρ) := by
  funext z
  simp only [Pi.mul_apply, test, C_apply, fan_true]
  by_cases hz : Price 0 z
  · rw [show t*a*(z-x) = t*(-a)*x+t*a*z from by ring,
      K.exp_add (tiny ha.neg hx).expOK (tiny ha hz).expOK, mul_assoc]
  simp [hr.far hz]

theorem green (h : Ode m u d ρ 0) (hx : Price 0 x) (hm : 0 < m)
    (lim : Price 0 m ∨ ρ = 0) : u x = Orbit.J m ρ x := by
  rcases lim with g|rfl
  · have s {a} (ha : Price 0 a) : Fleet (test x a * ρ) := by
      rw [test_shift hx h.source ha]
      exact (Orbit.fan_fleet ha h.source).scaled _
    rw [h.green_raw (zone hx) hm (s g) (s g.neg), test_shift hx h.source g,
      test_shift hx h.source g.neg, Orbit.past_C, Orbit.future_C, neg_neg]
    rfl
  · have j : Orbit.J m 0 = 0 := by simpa using Orbit.J_sub m 0 0
    rw [j]; exact h.homogeneous (zone hx) hm

end Ode

theorem Zone.select (p : ℝ) : ∃ x, Zone x ∧ ExactPrice p (R x) := by
  let Y := Luma.polar (mon p) 0
  have e : Luma.radius Y = mon p := Luma.radius_polar (mon_pos p).le _
  have h : 0 < Luma.radius Y := e.symm ▸ mon_pos p
  exact ⟨_, absc_zone h, by rw [absc_R h, e]; exact .mon _⟩

theorem Zone.lt (hx : Zone x) (hy : Zone y) {p q} (h : Price p (R x))
    (g : Low q (R y)) (l : q < p) : x < y := by
  have e := (h.high l).abs_lt g
  rw [abs_of_pos hx.pos, abs_of_pos hy.pos] at e
  exact lt_of_not_ge (fun r => e.not_ge (K.exp_le_exp hx.ok (lam_mono r)))

theorem Zone.inner (hx : Zone x) (r : ℝ) :
    ∃ y, Zone y ∧ y ≤ x ∧ Beyond (-y) ∧ ∃ p, 0 < p ∧ r ≤ p ∧ Price p (R y) := by
  obtain ⟨q, j⟩ := exists_exact hx.pos.ne'
  obtain ⟨p, h⟩ := exists_gt (max q (max r 0))
  rw [max_lt_iff, max_lt_iff] at h
  obtain ⟨y, hy, g⟩ := Zone.select p
  refine ⟨y, hy, (hy.lt hx g.price j.low h.1).le, ?_, p, h.2.2, h.2.1.le, g.price⟩
  intro z hz
  exact lt_neg.mpr (hy.lt (zone hz.neg) g.price (R_exact hz.neg).low h.2.2)

theorem Zone.outer (hx : Zone x) (r : ℝ) :
    ∃ y, Zone y ∧ x ≤ y ∧ Beyond y ∧ ∃ p, p < 0 ∧ p ≤ r ∧ ExactPrice p (R y) := by
  obtain ⟨q, j⟩ := exists_exact hx.pos.ne'
  obtain ⟨p, h⟩ := exists_lt (min q (min r 0))
  rw [lt_min_iff, lt_min_iff] at h
  obtain ⟨y, hy, g⟩ := Zone.select p
  refine ⟨y, hy, (hx.lt hy j.price g.low h.1).le, ?_, p, h.2.2, h.2.1.le, g⟩
  exact fun z hz => (zone hz).lt hy (R_exact hz).price g.low h.2.2

/-! ## Potential estimates at radial ends -/

open Soft (lap2 pot kernel)
variable [Soft.LogTheory] [FourierTheory]

structure Ink (f : Wave) : Prop where
  smooth : Sheet f
  ring (Y) : f Y ≠ 0 → Luma.Ring Y

def stamp (f : Wave) := circle⁻¹ • ∫ᶻ Y, f Y

namespace Ink
variable {f : Wave}

theorem bound (h : Ink f) (Y) (e : f Y ≠ 0) : Price 0 (Y - 0) := by
  simpa using (h.ring Y e).price

theorem int (h : Ink f) : IntegrableZ f volumeZ :=
  h.smooth.lifts.integrable_volumeZ ⟨0, fun _ e => (h.ring _ e).price⟩

theorem laws (h : Ink f) : Soft.Pot.Laws f := Soft.pot_laws h.int

theorem gain (h : Ink f) : ∃ p, Soft.Pot.Gain f p p := by
  obtain ⟨s, c, _, g⟩ := h.int.support
  rw [volumeZ_set] at g
  obtain ⟨p, r⟩ := c.exists_price_image (h.smooth.lifts.restrict _)
  have d Y : Price p (f Y) := by
    by_cases e : f Y = 0
    · rw [e]; exact .zero
    exact r Y (g Y trivial e)
  exact ⟨p, by simpa using h.laws.ball d h.bound⟩

theorem field (h : Ink f) : Sheet (pot f) :=
  sheet_iff.mpr (h.laws.regular (sheet_iff.mp h.smooth))

theorem lap (h : Ink f) : lap2 (pot f) = f :=
  funext (h.laws.lap ⟨_, sheet_iff.mp h.smooth⟩)

theorem expand_eq (h : Ink f) (Y) : difZ (pot f) Y Y = expand (pot f) Y :=
  h.field.slope Y Y

variable {r : ℝ} {Y : KV 2}

theorem small (h : Ink f) (g : Soft.Pot.Gain f p p) (hr : 0 < r) (hy : Price r Y) :
    Price (p+r) (pot f Y - pot f 0) ∧ Price (p+r) (expand (pot f) Y) := by
  have l : Hol (pot f) (disc 0 0) := h.laws.hol_off (fun X e => by
    rw [zero_sub]; exact (Luma.low_radius.mp (h.ring X e).exact.low).neg)
  have d : Y ∈ disc 0 0 := by simpa [disc] using hy.high hr
  rw [← h.expand_eq]
  constructor
  · simpa using l.price_sub_disc (fun _ _ => g.value _) d mem_disc_self
      (by simpa using hy : Price r (Y - 0))
  · simpa using l.price_difZ_disc (fun _ _ => g.value _) d hy

private theorem kernel_slope (hy : Low r Y) (b : KC) :
    HasDifZ (fun X => kernel X • b) Y Y (circle⁻¹ • b) := by
  have d : Y ⬝ᵥ Y ≠ 0 := by
    rw [← Luma.sq_radius]; exact pow_ne_zero _ (Luma.low_radius.mpr hy).ne_zero
  have germ : HolAt kernel Y := ⟨_, Soft.hol_kernel hy⟩
  have e := (germ.hasDifZ Y).smul (.const b)
  rw [Soft.dif_kernel hy.ne_zero, div_self d, one_div, smul_zero, add_zero] at e
  exact e

theorem large (h : Ink f) (g : Soft.Pot.Gain f p p) (hr : r < 0) (hy : ExactPrice r Y) :
    Price (p-r) (pot f Y - kernel Y • ∫ᶻ X, f X) ∧
      Price (p-r) (expand (pot f) Y - stamp f) := by
  have l := h.laws.hol_off (fun X e => hy.low.sub ((h.ring X e).price.high hr))
  let b := ∫ᶻ X, f X
  have near X (hx : X ∈ disc r Y) : Price (p-r) (pot f X - kernel X • b) := by
    have d : Low r X := by simpa using hy.low.sub (High.sub_symm hx)
    simpa using g.far h.bound (x := X) (t := r) (by simpa using d)
  refine ⟨near _ mem_disc_self, ?_⟩
  have hol := l.sub ((Soft.hol_kernel hy.low).smul (.const b))
  have e := hol.price_difZ_disc near mem_disc_self hy.price
  rw [add_sub_cancel_right,
    (((h.field.germ Y).hasDifZ Y).sub (kernel_slope hy.low b)).difZ, h.expand_eq] at e
  exact e

end Ink

theorem Zone.zprice (h : Zone x) (θ) : Price p (Z x θ) ↔ Price p (R x) := by
  rw [← Luma.price_radius, h.radius]

theorem Zone.exact (h : Zone x) (r : ExactPrice p (R x)) (θ) : ExactPrice p (Z x θ) :=
  ⟨(h.zprice θ).mpr r.price, by rw [← Luma.low_radius, h.radius]; exact r.low⟩

theorem Zone.kernel_Z (h : Zone x) (θ) : kernel (Z x θ) = lam x * circle⁻¹ := by
  rw [kernel, ← Luma.sq_radius, h.radius, sq, K.log_mul h.pos.ne' h.pos.ne', h.log, circle]
  norm_num; ring

/-- Note of constant. -/
def silentAt (b : Bool) (n : K) (a : KC) : K := if n = 0 then part b a else 0

theorem silent_scale (b n) (c : K) (a) : silentAt b n (c • a) = c * silentAt b n a := by
  unfold silentAt; split
  · exact part_scale ..
  · rw [mul_zero]

theorem zero_silent (b n) : silentAt b n 0 = 0 := by simp [silentAt, part_zero]

theorem note_constant (b) {n} (hn : IntK n) {a f} (e : ∀ θ, f (Z x θ) = a) :
    note b f n x = silentAt b n a := by
  rw [note_eq, funext e, fourierCoeffZ_const _ (cartInt_k.mpr hn), silentAt]
  split
  · rfl
  exact part_zero _

theorem near_note (b) {n} (hn : IntK n) {a f} (h : Sheet f) (hx : Zone x)
    (g : ∀ θ, Price p (f (Z x θ) - a)) : Price p (note b f n x - silentAt b n a) := by
  rw [← note_constant (x := x) b hn (f := fun _ => a) (fun _ => rfl),
    note_eq, note_eq, ← part_sub, ← fourierCoeffZ_sub]
  exact part_price b (price_fourierCoeffZ
    (((h.lifts.comp (Z_slice hx) (fun _ _ => trivial)).sub (.const a)).restrict _)
    (fun _ _ => g _) n)

theorem Ink.ode {f} (h : Ink f) (b) {n} (hn : IntK n) (hm : n^2 = m^2)
    (r : Fleet ρ) (jac : ∀ x, Zone x → t * ((R x)^2 * note b f n x) = ρ x) :
    Ode m (note b (pot f) n) (note b (expand (pot f)) n) ρ (silentAt b n (stamp f)) where
  source := r
  lift := note_lifts b h.field.lifts n
  nextLift := note_lifts b h.field.expd.lifts n
  first hx := h.field.note_slope b n hx
  next hx := (h.field.expd.note_slope b n hx).value (by
    rw [h.field.note_polar hx b hn, hm, h.lap, mul_add, jac _ hx, mul_assoc])
  origin hx p := by
    obtain ⟨q, g⟩ := h.gain
    obtain ⟨y, hy, l, e, r, a, c, d⟩ := hx.inner (p-q)
    have k θ := h.small g a ((hy.zprice θ).mpr d)
    refine ⟨y, hy, l, e, ?_, fun ne => ?_⟩
    · have e := near_note b hn h.field.expd hy (a := 0) (p := q+r) (fun θ => by simpa using (k θ).2)
      rw [zero_silent, sub_zero] at e
      exact e.mono (by karith [c])
    · have e := near_note b hn h.field hy (fun θ => (k θ).1)
      have n0 : n ≠ 0 := by simpa using (hm.symm ▸ pow_ne_zero 2 ne : n^2 ≠ 0)
      rw [silentAt, ite_eq_right n0, sub_zero] at e
      exact e.mono (by karith [c])
  outer hx p := by
    obtain ⟨q, g⟩ := h.gain
    obtain ⟨y, hy, l, e, r, a, c, d⟩ := hx.outer (q-p)
    have k θ := h.large g a (hy.exact d θ)
    have le : p ≤ q-r := by karith [c]
    refine ⟨y, hy, l, e, (near_note b hn h.field.expd hy (fun θ => (k θ).2)).mono le, ?_⟩
    rw [← silent_scale]
    refine (near_note b hn h.field hy (fun θ => ?_)).mono le
    rw [stamp, smul_smul, ← hy.kernel_Z θ]
    exact (k θ).1

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
