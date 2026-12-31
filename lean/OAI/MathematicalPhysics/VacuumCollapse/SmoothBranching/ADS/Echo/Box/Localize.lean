module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveEchoBoxChangeProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Region
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.OnTile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Localizing to one patch

Two ingredients:

* Integrate in lens coordinates via the stereographic change of variables.
* Insert a cutoff using feature maps. We split into two colors, the first
  convenient for Cartesian analysis, the second for polar analysis. On each
  color we have features whose quiet boxes single out a patch; one can
  sweep a cutoff over all possible feature values, recovering constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Area
open ZoomCalc Rays Set

variable [Zoom]

def sPro (b : Bool) (y : KESU) : Patch := (y.1, KSph.stereo b y.2)
def sInv (b : Bool) (u : Patch) : KESU := (u.1, KSph.unstereo b u.2)

variable {L : K → K} {p : ℝ} {x : KESU} {F : Patch → KESU} {B : KESU → Patch}

def V (b : Bool) (U : Set KESU) : Set Patch := sInv b ⁻¹' U

lemma thick {U : Set Patch} (w : WideZ U) : ∃ r, kThick r U ⊆ U :=
  let ⟨r, w⟩ := w
  ⟨r, by rintro _ ⟨x, hx, hy⟩; rw [kBall_eq_disc] at hy; exact w x hx hy⟩

lemma smooth {U : Set Patch} (w : WideZ U) {f : Patch → Patch}
    (l : LiftsOn f U) (h : Hol f U) : SmoothZ f U :=
  let ⟨r, j⟩ := thick w
  ⟨r, l.mono j, fun _ hx => h.mono (fun _ hy => j ⟨_, hx, hy⟩)⟩

lemma wide : WideZ (tile Patch) :=
  ⟨0, fun _ hx _ hy => (Price.also (mem_tile.mp hx) (mem_disc.mp hy).price)⟩

def Visible (b : Bool) (U : Set KESU) := ∀ y ∈ U, Low 0 (KSph.denom b y.2)

lemma visible [KGeom] (h : Width L) (hp : 0 < p) (x) : ∃ b, Visible b (patchSet L p x) := by
  by_cases t : Low 0 (KSph.denom true x.2) ∨ Low 0 (KSph.denom false x.2)
  · obtain ⟨b, hb⟩ : ∃ b, Low 0 (KSph.denom b x.2) :=
      t.elim (fun a => ⟨_, a⟩) fun a => ⟨_, a⟩
    refine ⟨b, fun y hy h' => hb ?_⟩
    have d := (tightZ_denom 3 b).mapsTo le_rfl x.2 trivial
      (show y.2 ∈ kBall 0 x.2 from ⟨_, hp, Adj.price_val_base hy h⟩)
    rw [kBall_eq_disc, mem_disc] at d
    exact h'.also (by simpa using d.neg)
  · simp only [Low, not_or, not_not] at t
    have d := t.1.add t.2
    simp [KSph.denom, KSph.sign] at d
    ring_nf at d
    exact (exactPrice_two.2 d).elim

variable {b : Bool} {U : Set KESU}

lemma right (b : Bool) (u) : sPro b (sInv b u) = u :=
  Prod.ext rfl (KSph.stereo_unstereo _ _)

namespace Visible

variable (h : Visible b U)
include h

lemma left : LeftInvOn (sInv b) (sPro b) U :=
  fun _ hy => Prod.ext rfl (KSph.unstereo_stereo _ _ (h _ hy).ne_zero)

lemma maps : MapsTo (sPro b) U (V b U) :=
  fun _ hy => show sInv b _ ∈ U by rwa [h.left hy]

lemma bounded {u} (hu : u ∈ V b U) : Price 0 u.2 := by
  rw [← right b u]
  intro i
  let y := sInv b u
  simpa only [neg_zero, add_zero] using! (h y hu).inv.mul (y.2.exactPrice_val.price i.castSucc)

variable [KGeom]

lemma region (w : ∃ r, kThick r U ⊆ U) : WideZ (V b U) := by
  obtain ⟨r, w⟩ := w
  refine ⟨max 0 r, fun u hu v hv => w (kThick_anti (le_max_right 0 r)
    ⟨sInv b u, hu, ?_⟩)⟩
  rw [←kBall_eq_disc, kBall_prod] at hv
  rw [kBall_prod]
  exact ⟨hv.1, (tightZ_unstereo 3 b).mapsTo (le_max_left ..) _ (h.bounded hu) hv.2⟩

lemma lp : LiftsOn (sPro b) U :=
  LiftsOn.id.fst.pair ((tightZ_stereo 3 b).lifts.comp LiftsOn.id.snd
    fun _ hy => subset_kThick (h _ hy))

lemma hp : Hol (sPro b) U :=
  Hol.id.fst.pair ((tightZ_stereo 3 b).hol.comp Hol.id.snd
    fun _ hy => subset_kThick (h _ hy))

lemma li : LiftsOn (sInv b) (V b U) :=
  LiftsOn.id.fst.pair ((tightZ_unstereo 3 b).lifts.comp LiftsOn.id.snd
    fun _ hy => subset_kThick (h.bounded hy))

lemma hi : Hol (sInv b) (V b U) :=
  Hol.id.fst.pair ((tightZ_unstereo 3 b).hol.comp Hol.id.snd
    fun _ hy => subset_kThick (h.bounded hy))

end Visible

def factor (u : Patch) := KSph.factor u.2 ^ 3

variable [KGeom]

lemma lf (h : Visible b U) : LiftsOn factor (V b U) :=
  ((tightZ_factor 3).lifts.comp LiftsOn.id.snd fun _ hu => subset_kThick (h.bounded hu)).pow 3

lemma fh (h : Visible b U) : Hol factor (V b U) :=
  ((tightZ_factor 3).hol.comp Hol.id.snd fun _ hu => subset_kThick (h.bounded hu)).pow 3

variable [GenericTheory] [IntegrationTheory] [KAreaPolar] [ChangeTheory] [ChartTheory]

lemma rule (h : Lens L p x F B) {φ} (hφ : Window L p x φ) :
    ∃ ψ, Test ψ ∧ ∀ {f : KESU → KC}, LiftsOn f (patchSet L p x) →
      ∫ᶻ y, φ y * f y ∂kVol = ∫ᶻ u, ψ u * f (F u) := by
  let U := patchSet L p x
  obtain ⟨b, v⟩ := visible h.width h.pos x
  have w := wide_patch h.width h.pos x
  have m : MapsTo (sInv b) (V b U) U := fun _ hu => hu
  let g := sPro b ∘ F
  have lg : LiftsOn g (tile Patch) := v.lp.comp h.quiet.lifts h.maps_tile
  have hg : Hol g (tile Patch) := v.hp.comp h.quiet.hol h.maps_tile
  have hi := h.hol_patch.comp v.hi m
  have j : ChangeZ g (B ∘ sInv b) (tile Patch) (V b U) := by
    refine ⟨wide, v.region w, v.maps.comp h.maps_tile, h.maps_patch.comp m, ?_, ?_, smooth wide lg hg,
      smooth (v.region w) (h.lifts_patch.comp v.li m) hi⟩
    · intro u hu
      simp only [g, Function.comp_apply, v.left (h.maps_tile hu), h.left_tile hu]
    · intro z hz
      simp only [g, Function.comp_apply, h.right_patch (m hz), right]
  let ψ := (tile Patch).indicator fun u => |jacZ g u| • factor (g u) • φ (F u)
  refine ⟨ψ, ?_, ?_⟩
  · have k : PackedZ ψ (tile Patch) := by
      refine hφ.packed.transport h.lifts_patch h.maps_patch (fun u hu => ?_)
      unfold ψ at hu
      by_cases t : u ∈ tile Patch
      · rw [indicator_of_mem t] at hu
        exact ⟨F u, fun e => hu (by rw [e, smul_zero, smul_zero]), h.left_tile t⟩
      exact (hu (indicator_of_notMem t _)).elim
    refine ⟨k.lifts (thick wide) ?_, ?_, k⟩
    · exact (j.lifts_jac.abs.smul (((lf v).comp lg j.maps).smul
        (h.quiet.lifts.post hφ.lifts))).congr fun _ hu => by unfold ψ; rw [indicator_of_mem hu]
    · exact ((j.hol_abs_jac hg hi).smul (((fh v).comp hg j.maps).smul
        (hφ.hol.comp h.quiet.hol h.maps_tile))).congr fun _ hu => by unfold ψ; rw [indicator_of_mem hu]
  · intro f hf
    let e y := φ y * f y
    have ke : PackedZ e U := hφ.packed.of_support fun _ he => by unfold e; rw [he, zero_mul]
    have le' : Lifts e := ke.lifts w ((hφ.lifts.mono (subset_univ _)).mul hf)
    let d u := factor u • e (sInv b u)
    have kd : PackedZ d (V b U) :=
      ke.transport v.lp v.maps fun u hu =>
        ⟨_, fun t => hu (by unfold d; rw [t, smul_zero]), right b u⟩
    have ld : LiftsOn d (V b U) := (lf v).smul (v.li.post le')
    have id' : IntegrableZ d volumeZ :=
      ⟨kd.lifts (thick j.wide') ld, kd.compact⟩
    have r : integralZ kVol e = integralZ volumeZ d := by
      rw [volumeZ_prod id', kVol, integralZ_prod]
      apply congrArg (integralZ volumeZ)
      funext t
      exact kArea_stereo b 0 (((LiftsOn.const t).pair LiftsOn.id).post le')
        (fun _ hq => v _ (ke.mem hq))
    refine (r.trans (j.cov ld kd)).trans (congrArg (integralZ volumeZ) (funext fun u => ?_))
    unfold ψ
    by_cases hu : u ∈ tile Patch
    · rw [indicator_of_mem hu, indicator_of_mem hu]
      simp only [d, e, g, Function.comp_apply, v.left (h.maps_tile hu), smul_mul_assoc]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]

lemma partner [LocalTheory] (h : Lens L p x F B)
    {φ} {b : KESU → KC} {k : Patch → KESU → KC} {ξ}
    (hφ : Window L p x φ)
    (hb : LiftsOn b (patchSet L p x))
    (hk : LiftsOn (Function.uncurry k) (tile Patch ×ˢ patchSet L p x))
    (w : WF (fun u => ∫ᶻ y, φ y * b y * k u y ∂kVol) ξ) :
    ∃ η, WF (b ∘ F) η ∧ WF (fun z => k z.1 (F z.2)) (ξ, -η) := by
  obtain ⟨ψ, t, r⟩ := rule h hφ
  let c (z : Patch × Patch) := b (F z.2)
  let g (z : Patch × Patch) := k z.1 (F z.2)
  have lf : LiftsOn (fun z : Patch × Patch => F z.2) (tile _) :=
    h.quiet.lifts.comp LiftsOn.id.snd fun _ hz => hz.2
  have lc : LiftsOn c (tile _) := hb.comp lf fun _ hz => h.maps_tile hz.2
  have lg : LiftsOn g (tile _) :=
    hk.comp (LiftsOn.id.fst.pair lf) fun _ hz => ⟨hz.1, h.maps_tile hz.2⟩
  have a : Quiet (fun z : Patch × Patch => ψ z.2) :=
    ⟨LiftsOn.id.snd.post t.lifts, t.hol.comp Hol.id.snd fun _ hz => hz.2⟩
  have d : WF (fun z => c z * g z) (ξ, 0) := by
    obtain ⟨s, ks, j, hs⟩ := t.support
    refine WF.of_quiet_mul (WF.of_volumeZ (w.congr ?_)
      (a.lifts.mul (lc.mul lg)) ks j ?_) a
    · intro u hu
      simp only [mul_assoc]
      exact r (hb.mul (hk.comp ((LiftsOn.const u).pair LiftsOn.id) fun _ hy => ⟨hu, hy⟩))
    · exact fun _ _ _ h => hs _ (left_ne_zero_of_mul h)
  obtain ⟨α, β, wc, wg, e⟩ := d.of_mul lc lg
  obtain ⟨_, _, wc'⟩ := wc.snd lc
  refine ⟨α.2, wc', wg.saturate ?_⟩
  obtain ⟨_, _, wc'⟩ := wc.fst lc
  rw [show (ξ, -α.2) - β = (α.1, 0) by
    rw [eq_sub_of_add_eq' e]
    apply Prod.ext <;> simp]
  dsimp only [c] at wc'
  exact ⟨(hol_tile_iff_wf (.const _)).mp (.const _) _ wc', .zero⟩

end Area
end

/-! ## Sweeping a cutoff -/

section
namespace Features
open ZoomCalc Rays Set

variable [Zoom]

/-- A feature and resolution scale; the latter may vary. Use at resolution
`mon p * D`. Both need to be globally liftable; analytic behavior
will only be needed locally. -/
structure Sensor where
  field : KESU → K
  scale : KESU → K
  lifts : Lifts field
  lifts_scale : Lifts scale
  pos (x) : 0 < scale x

namespace Sensor

variable (s : Sensor) (p : ℝ)

def reading (x) (c : K) := (c - s.field x) / (mon p * s.scale x)

/-- Pair of points responding to a common feature cutoff. -/
def Close (x y : KESU) : Prop :=
  ∃ c, Price 0 (s.reading p x c) ∧ Price 0 (s.reading p y c)

/-- Local behavior: field, scale analytically regular;
scale has fixed price and field varies within resolution. -/
def QuietNear (L : K → K) (p : ℝ) (x : KESU) : Prop :=
  Hol s.field (patchSet L p x) ∧ Hol s.scale (patchSet L p x) ∧
  ∃ a, ∀ y, Adj L p x y → ExactPrice a (s.scale y) ∧ Price (p+a) (s.field y - s.field x)

lemma inc {x c a} (h : Price 0 (s.reading p x c)) (e : Price a (s.scale x)) :
    Price (p+a) (c - s.field x) := by
  have d := h.mul ((Price.mon p).mul e)
  rwa [zero_add, reading, div_mul_cancel₀ _ (mul_ne_zero (mon_pos _).ne' (s.pos _).ne')] at d

lemma delta {x y a} (h : s.Close p x y) (ex : Price a (s.scale x)) (ey : Price a (s.scale y)) :
    Price (p+a) (s.field y - s.field x) :=
  let ⟨_, hx, hy⟩ := h
  by simpa using (s.inc p hx ex).sub (s.inc p hy ey)

def bump (t : K) : K := K.smoothTransition (1 - t^2)

def pulse (x) (c) := (mon p * s.scale x)⁻¹ * bump (s.reading p x c)

lemma hit {x c} (h : s.pulse p x c ≠ 0) : s.reading p x c ^ 2 < 1 :=
  lt_of_not_ge fun he => right_ne_zero_of_mul h (K.smoothTransition.zero_of_nonpos (by linarith))

lemma bound {t : K} (h : t^2 ≤ 1) : Price 0 t :=
  Price.one.of_abs_le (by rw [abs_one, abs_le]; constructor <;> nlinarith)

lemma quiet [ElemTheory] [ArcTheory] {x L c} (h : s.QuietNear L p x)
    (hx : s.pulse p x c ≠ 0) : Hol (fun y => s.pulse p y c) (patchSet L p x) := by
  obtain ⟨f, g, a, e⟩ := h
  have b := s.inc p (bound (s.hit p hx).le) (e x (.refl _)).1.price
  intro y hy hm
  have d t (ht : t ∈ ZoomCalc.delta) := (ExactPrice.mon p).mul (e _ (hm ht)).1
  have i := ((Arc.const (mon p)).mul (g hy hm)).inv (fun t ht => (d t ht).price)
    (d 0 zero_mem_delta).low
  have r : Arc (fun t => s.reading p (y t) c) := by
    simp only [reading, div_eq_mul_inv]
    exact ((Arc.const c).sub (f hy hm)).mul i
  refine i.mul (((Arc.const 1).sub (r.pow 2)).smoothTransition ?_)
  have m t (ht : t ∈ ZoomCalc.delta) : Price 0 ((s.reading p (y t) c)^2) := by
    have n : Price 0 (s.reading p (y t) c) :=
      (d t ht).div_price_zero_iff.mpr (by simpa using b.sub (e _ (hm ht)).2)
    simpa [sq] using n.mul n
  exact fun t ht => (Price.one.sub (m t ht)).sub (Price.one.sub (m 0 zero_mem_delta))

lemma delay : Lifts (fun x => (mon p * s.scale x)⁻¹) :=
  ((LiftsOn.const _).mul s.lifts_scale).inv fun _ _ => mul_ne_zero (mon_pos _).ne' (s.pos _).ne'

lemma signal : Lifts (Function.uncurry (s.reading p)) := by
  unfold Function.uncurry reading
  simp only [div_eq_mul_inv]
  exact (LiftsOn.id.snd.sub (LiftsOn.id.fst.post s.lifts)).mul (LiftsOn.id.fst.post (s.delay p))

lemma lift_bump : Lifts bump := ((LiftsOn.const 1).sub (LiftsOn.id.pow 2)).smoothTransition

lemma lift : Lifts (Function.uncurry (s.pulse p)) :=
  (LiftsOn.id.fst.post (s.delay p)).mul ((s.signal p).post lift_bump)

lemma unit (x : K) (h : x^2 < 1) : x ∈ (boxZ (-1) 1).set := by
  rw [boxZ_set_k, uIcc_of_le (by norm_num)]
  constructor <;> nlinarith

lemma bump_support (x) (h : bump x ≠ 0) : x ∈ (boxZ (-1) 1).set :=
  unit x (lt_of_not_ge fun he => h (K.smoothTransition.zero_of_nonpos (by linarith)))

variable [IntegrationTheory]

lemma total : integralZ volumeZ bump ≠ 0 :=
  (volumeZ_pos ⟨lift_bump, _, MeasureZ.compact_set _, subset_univ _, fun _ _ => bump_support _⟩
    (fun _ => K.smoothTransition.nonneg _)
    (show 0 < bump 0 by simp [bump])).ne'

variable [GenericTheory]

lemma normalize (x) : integralZ volumeZ (s.pulse p x) = integralZ volumeZ bump := by
  have d := mul_pos (mon_pos p) (s.pos x)
  let c := (mon p * s.scale x)⁻¹
  have hc : 0 < c := inv_pos.mpr d
  have i := ChangeProof.affine bump lift_bump (MeasureZ.compact_set _) bump_support
    (-(s.field x * c)) hc.ne'
  rw [abs_of_pos hc, show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = 1; simp,
    pow_one, ← integralZ_smul] at i
  refine (congrArg (integralZ volumeZ) (funext fun t => ?_)).trans i
  simp only [pulse, reading, div_eq_mul_inv, smul_eq_mul, c]
  ring_nf

lemma pick {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Local] {w : X → KC} {g : X → KESU}
    (hg : LiftsOn g μ.set) (hw : IntegrableZ w μ) (h : integralZ μ w ≠ 0) :
    ∃ c, (∫ᶻ x, s.pulse p (g x) c • w x ∂μ) ≠ 0 := by
  let f x c := s.pulse p (g x) c • w x
  have l : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ) :=
    (((hg.comp LiftsOn.id.fst fun _ hx => hx.1).pair LiftsOn.id.snd).post (s.lift p)).smul
      (hw.lifts.comp LiftsOn.id.fst fun _ hx => hx.1)
  obtain ⟨_, k, ck, sub, t⟩ := hw
  let i (z : X × K) := (z.1, s.field (g z.1) + mon p * s.scale (g z.1) * z.2)
  have a : LiftsOn (fun z : X × K => g z.1) (k ×ˢ (boxZ (-1) 1).set) :=
    hg.comp LiftsOn.id.fst fun _ hx => sub hx.1
  have li : LiftsOn i (k ×ˢ (boxZ (-1) 1).set) :=
    LiftsOn.id.fst.pair ((a.post s.lifts).add
      (((LiftsOn.const _).mul (a.post s.lifts_scale)).mul LiftsOn.id.snd))
  have m : SupportZ (Function.uncurry f) (μ.set ×ˢ univ) := by
    refine ⟨_, (ck.prod (MeasureZ.compact_set _)).image li,
      image_subset_iff.mpr (fun _ hx => ⟨sub hx.1, trivial⟩), ?_⟩
    rintro ⟨x, c⟩ hx hn
    obtain ⟨hu, hv⟩ := smul_ne_zero_iff.mp (show s.pulse p (g x) c • w x ≠ 0 from hn)
    refine ⟨(x, _), ⟨t x hx.1 hv, unit _ (s.hit p hu)⟩, Prod.ext rfl ?_⟩
    simp only [i, mul_div_cancel₀ _ (mul_ne_zero (mon_pos p).ne' (s.pos (g x)).ne')]
    abel
  by_contra! z
  have e : integralZ volumeZ bump • integralZ μ w = 0 := by
    rw [← integralZ_smul]
    refine (congrArg (integralZ μ) (funext fun x => ?_)).trans
      ((integralZ_swap (μ := μ) (ν := volumeZ) l m).trans
        ((congrArg (integralZ volumeZ) (funext z)).trans (integralZ_zero _)))
    simp only [f, integralZ_smul_const, s.normalize]
  exact smul_ne_zero total h e

end Sensor

variable {L : K → K} {p : ℝ} {color : KESU → K}

/-- Sensors operating in one color. We ask for separation from *every*
point (not just those with that color). -/
structure Separating (L : K → K) (p : ℝ) (color : KESU → K) (S : Set Sensor) : Prop where
  finite : S.Finite
  lifts : Lifts color
  hol (x) : color x ≠ 0 → Hol color (patchSet L p x)
  quiet (x) : color x ≠ 0 → ∀ s ∈ S, s.QuietNear L p x
  separate (x y) : color x ≠ 0 → (∀ s ∈ S, s.Close p x y) → Adj L p x y

section
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Local]
variable {w : X → KC} {g : X → KESU} {S : Set Sensor}
variable (hg : LiftsOn g μ.set) (hw : IntegrableZ w μ)
variable (h : Separating L p color S) (hc : (∫ᶻ x, color (g x) • w x ∂μ) ≠ 0)
include hg hw h hc

lemma sweep_aux {T : Set Sensor} (sub : T ⊆ S) :
    ∃ φ r : KESU → K, Lifts φ ∧ Lifts r ∧ (∫ᶻ x, φ (g x) • w x ∂μ) ≠ 0 ∧
      ∀ x, φ x ≠ 0 → color x ≠ 0 ∧ Hol φ (patchSet L p x) ∧ r x < 1 ∧
        ∀ y, r y ≤ 1 → ∀ s ∈ T, s.Close p x y := by
  have tf := h.finite.subset sub
  induction T, tf using Set.Finite.induction_on with
  | empty =>
    exact ⟨_, _, h.lifts, .const 0, hc, fun x hx =>
      ⟨hx, h.hol x hx, zero_lt_one, fun _ _ _ hs => hs.elim⟩⟩
  | @insert s T _ _ ih =>
    obtain ⟨hs, t⟩ := insert_subset_iff.mp sub
    obtain ⟨φ, r, l, j, e, a⟩ := ih t
    have i : IntegrableZ (fun x => φ (g x) • w x) μ :=
      let ⟨d, k, ck, u, n⟩ := hw
      ⟨(hg.post l).smul d, k, ck, u, fun x hx hn => n x hx (smul_ne_zero_iff.mp hn).2⟩
    obtain ⟨c, hc⟩ := s.pick p hg i e
    refine ⟨fun x => s.pulse p x c * φ x, fun x => max (s.reading p x c ^ 2) (r x),
      ((LiftsOn.id.pair (.const c)).post (s.lift p)).mul l,
      (((LiftsOn.id.pair (.const c)).post (s.signal p)).pow 2).max j,
      by simpa only [mul_smul], fun x hx => ?_⟩
    obtain ⟨hp, hφ⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨u, v, t, m⟩ := a x hφ
    refine ⟨u, (s.quiet p (h.quiet x u s hs) hp).mul v,
      max_lt (s.hit p hp) t, ?_⟩
    rintro y hy s' (rfl | h')
    · exact ⟨c, Sensor.bound (Sensor.hit _ p hp).le, Sensor.bound (max_le_iff.mp hy).1⟩
    · exact m y (max_le_iff.mp hy).2 s' h'

lemma sweep [KAreaRender] (l : Width L) (hp : 0 < p) :
    ∃ x φ, Window L p x φ ∧ (∫ᶻ z, w z * φ (g z) ∂μ) ≠ 0 := by
  obtain ⟨φ, r, f, j, e, a⟩ := sweep_aux hg hw h hc (Subset.refl S)
  obtain ⟨x, n⟩ : ∃ x, φ x ≠ 0 := by
    by_contra! hn
    simp only [hn, zero_smul, integralZ_zero, ne_eq, not_true_eq_false] at e
  obtain ⟨c, b, _, t⟩ := a x n
  have d y hy := h.separate x y c (t y hy)
  have k := (boxZ (x.1-1) (x.1+1)).compact_set.prod kArea3.compact_set
  obtain ⟨u, m, in', out⟩ := k.sandwich (j.mono (subset_univ _)) 1
  refine ⟨x, _, ⟨f.smul (.const 1), b.smul (.const _), _, m,
    fun y hy => d y (out hy).2, ?_⟩, ?_⟩
  · intro y hn
    have t := (a y (smul_ne_zero_iff.mp hn).1).2.2.1
    refine in' ⟨⟨?_, by rw [kArea3, kArea_set]; trivial⟩, t⟩
    rw [boxZ_set_k, uIcc_of_le (by linarith)]
    have z := (d y t.le).price_time_base l
    have q : |y.1 - x.1| < 1 :=
      lt_of_not_ge fun hz => ExactPrice.one.low ((z.high hp).of_abs_le (by simpa using hz))
    obtain ⟨_, _⟩ := abs_lt.mp q
    constructor <;> linarith
  · simpa [KC.smul_def, mul_comm] using e

end

end Features
end

/-! ## Applying on the cylinder -/

section
namespace Features
open ZoomCalc Rays Set Box.Region Wave

section
variable [Request] [Design] [Block]

/-- Cartesian color. One near poles, vanishes before losing homogeneity. -/
def white (r : Strip) (x : KESU) :=
  K.smoothTransition (1 - (8 * (Rays.s x / r.L x.1))^2)

def blue (r : Strip) (x : KESU) := 1 - white r x

variable {r : Strip} {k : ℝ} {x : KESU}

lemma blue_not_core (hx : blue r x ≠ 0) : ¬Core r.L x := by
  intro h
  have b := (Price.ofNat 8).mul_high h
  rw [add_zero] at b
  apply hx
  rw [blue, white, K.smoothTransition.one_of_small, sub_self]
  simpa [sq] using b.mul b

lemma window_pole (h : r.OK k) (hx : Rays.s x < r.L x.1 / 4) :
    ∃ a, Pole r.L x a := by
  obtain ⟨a, e⟩ := h.width.exactAt x.1
  have ha := (h.price x.1).le e.low
  have hj : 0 < Jj := by unfold Jj; exact_mod_cast c_pos (q := 80) (by decide)
  have hp : 0 < 3 * Jj := by positivity
  have b : Price a (Rays.s x) := e.price.of_le (s_nonneg x)
    (by linarith [h.pos x.1])
  refine ⟨a, h.width, b.high (hp.trans_le ha), b, e, fun σ => ?_⟩
  have j := h.lip x.1 (co x σ)
  rw [sin_sub_co, abs_mul, Dir.abs_val, abs_of_nonneg (s_nonneg _)] at j
  have e' : Low a (r.L x.1 / 2) := by simpa using (e.div exactPrice_two).low
  exact ⟨h.width.price_co b e.price _, e'.of_abs_le (by
    rw [abs_of_pos (half_pos (h.pos _)), abs_of_pos (h.pos _)]
    linarith [(le_abs_self _).trans j])⟩

lemma white_small (h : r.OK k) (hx : white r x ≠ 0) : Rays.s x < r.L x.1 / 8 := by
  have g : 8 * (Rays.s x / r.L x.1) < 1 :=
    lt_of_not_ge fun hg => hx (K.smoothTransition.zero_of_nonpos (by nlinarith))
  rw [←mul_div_assoc, (div_lt_iff₀ (h.pos _))] at g
  linarith

lemma white_pole (h : r.OK k) (hx : white r x ≠ 0) : ∃ a, Pole r.L x a :=
  window_pole h (by linarith [white_small h hx, h.pos x.1])

lemma lifts_s {X R : Type} [Reps X R] {U : Set X} {y : X → KESU} (hy : LiftsOn y U) :
    LiftsOn (fun i => Rays.s (y i)) U :=
  (lifts_chi hy).sin

lemma lifts_white {X R : Type} [Reps X R] {U : Set X} {y : X → KESU} {r : X → Strip}
    (hy : LiftsOn y U) (hl : LiftsOn (fun i => (r i).L (y i).1) U)
    (hn : ∀ i ∈ U, (r i).L (y i).1 ≠ 0) : LiftsOn (fun i => white (r i) (y i)) U :=
  ((LiftsOn.const 1).sub (((LiftsOn.const 8).mul ((lifts_s hy).div hl hn)).pow 2)).smoothTransition

lemma arc_white [KGeom] [ArcTheory] [ElemTheory]
    {r : K → Strip} {y : K → KESU} (hy : Arc y)
    (hl : Arc (fun t => (r t).L (y t).1)) {a}
    (h : ∀ t ∈ delta, Pole (r t).L (y t) a) :
    Arc (fun t => white (r t) (y t)) := by
  have u : Arc (fun t => Rays.s (y t)^2) :=
    ((Arc.const 1).sub ((tightZ_kesu_z.hol_univ hy fun _ _ => mem_univ _).pow 2)).congr
      fun t _ => by linarith [sq_s_add_sq_z (y t)]
  have f : Arc (fun t => (8 * (Rays.s (y t) / (r t).L (y t).1))^2) := by
    simp only [div_eq_mul_inv, mul_pow]
    exact (Arc.const _).mul (u.mul ((hl.inv (fun t ht => (h t ht).center.price)
      (h 0 zero_mem_delta).center.low).pow 2))
  apply ((Arc.const 1).sub f).smoothTransition
  have g t (ht : t ∈ delta) :
      Price 0 (1-(8 * (Rays.s (y t) / (r t).L (y t).1))^2) := by
    have d := (Price.ofNat 8).mul
      ((h t ht).center.div_price_zero_iff.mpr (h t ht).radius)
    exact Price.one.sub (by simpa [sq] using d.mul d)
  exact fun t ht => (g t ht).sub (g 0 zero_mem_delta)

variable (h : r.OK k)

/-- Width-scaled feature. -/
def string (h : r.OK k) (f : KESU → K) (l : Lifts f) : Sensor :=
  ⟨f, fun x => r.L (f x), l, l.post h.liftL, fun _ => h.pos _⟩

def clock := string h Prod.fst LiftsOn.id.fst

def ray (σ : Dir) := string h (fun x => co x σ)
  (LiftsOn.id.fst.sub ((LiftsOn.const _).mul (lifts_chi LiftsOn.id)))

def cart (i : Fin 4) : Sensor :=
  ⟨fun x => x.2.1 i, fun x => r.L x.1, LiftsOn.id.snd.ksph_val.apply i,
    (clock h).lifts_scale, (clock h).pos⟩

def node (r : Strip) (x : KESU) := Rays.s x + r.L (co x .plus)

def radial (i : Fin 4) : Sensor :=
  ⟨(cart h i).field, node r, (cart h i).lifts, (lifts_s LiftsOn.id).add (ray h .plus).lifts_scale,
    fun x => add_pos_of_nonneg_of_pos (s_nonneg x) (h.pos _)⟩

lemma coord (i : Fin 4) (U : Set KESU) : Hol (fun y => y.2.1 i) U :=
  fun _ hy _ => hy.snd.ksph_val.apply i

variable {y : KESU} {p a : ℝ} (hp : 0 < p)

include hp in
lemma track {f l} (g : (string h f l).Close p x y) : Price p ((f y - f x) / r.L (f x)) := by
  have j {x c} (g : Price 0 ((string h f l).reading p x c)) :
      Price p ((c - f x) / r.L (f x)) := by
    obtain ⟨_, e⟩ := h.width.exactAt (f x)
    exact e.div_price_iff.mpr ((string h f l).inc p g e.price)
  obtain ⟨_, gx, gy⟩ := g
  exact h.width.trans_rel hp (j gx) (h.width.symm_rel hp (j gy))

include h in
lemma node_cost (hx : ¬Core r.L x) (e : ExactPrice a (Rays.s x)) :
    ExactPrice a (node r x) :=
  ⟨e.price.add (polar_co hx h.width e _), e.low.of_abs_le (by
    rw [abs_of_nonneg (s_nonneg _), node]
    exact (le_add_of_nonneg_right (h.pos _).le).trans (le_abs_self _))⟩

include hp

lemma separate_ray (hx : ¬Core r.L x)
    (t : ∀ σ, (ray h σ).Close p x y) (q : ∀ i, (radial h i).Close p x y) :
    Adj r.L p x y := by
  obtain ⟨a, e⟩ := exists_exact (s_ne hx)
  have c σ : Price p ((co y σ - co x σ) / r.L (co x σ)) := track h hp (t σ)
  have g σ := polar_co hx h.width e σ
  have d := price_s_sub (price_χ_sub (fun σ => by
    have d := (c σ).mul (g σ)
    rw [div_mul_cancel₀ _ (h.width.ne _)] at d
    exact d))
  have v : Price a (node r y) := by
    refine (e.price.also (d.mono (by linarith))).add ?_
    have m := (h.width.exact_rel hp (c .plus)).price.mul (g .plus)
    rwa [zero_add, div_mul_cancel₀ _ (h.width.ne _)] at m
  have b : Price (p+a) (y.2.1 - x.2.1) := fun i =>
    (radial h i).delta p (q i) (node_cost h hx e).price v
  refine Adj.of_polar hx c ?_
  rw [← inv_smul_smul₀ e.ne_zero (n y - n x)]
  refine e.inv_smul_price_iff.mpr ?_
  rw [show Rays.s x • (n y - n x) =
      Rays.s y • n y - Rays.s x • n x - (Rays.s y - Rays.s x) • n y by module,
    s_smul_n, s_smul_n]
  exact b.imQ.sub (by simpa only [add_zero] using d.smul (price_n y))

variable [StepTheory]
include h

lemma pole_width (e : Pole r.L x a) :
    Hol (fun y => r.L y.1) (patchSet r.L p x) :=
  (h.hol_width x.1).comp Hol.id.fst fun _ hy =>
    e.center.div_high_zero_iff.mpr ((Price.high (e.close.mp hy).1) (by linarith))

variable [KGeom] [ArcTheory] [ElemTheory]

lemma hol_white : Hol (white r) (patchSet r.L p x) := by
  by_cases g : ∃ a, Pole r.L x a
  · obtain ⟨a, e⟩ := g
    exact fun _ hy m => arc_white hy (pole_width h hp e hy m)
      fun _ ht => e.stable (patch_subset hp (m ht))
  · refine (Hol.const 0).congr fun y hy => (not_ne_iff.mp fun n => g ?_).symm
    obtain ⟨_, e⟩ := white_pole h n
    exact ⟨_, e.stable (near_symm h.width (patch_subset hp hy))⟩

lemma cart_good : Separating r.L p (white r) (insert (clock h) (range (cart h))) where
  finite := (finite_range _).insert _
  lifts := lifts_white LiftsOn.id (clock h).lifts_scale fun _ _ => h.width.ne _
  hol _ _ := hol_white h hp
  quiet x n := by
    obtain ⟨a, e⟩ := white_pole h n
    have c y (hy : Adj r.L p x y) := (e.stable (patch_subset hp hy)).center
    have l := pole_width h hp e
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨Hol.id.fst, l, a, fun y hy => ⟨c y hy, (e.close.mp hy).1⟩⟩
    · exact ⟨coord i _, l, a, fun y hy => ⟨c y hy, (e.close.mp hy).2 i⟩⟩
  separate x y n t := by
    obtain ⟨a, e⟩ := white_pole h n
    have c : Price p ((y.1 - x.1) / r.L x.1) := track h hp (t _ (Or.inl rfl))
    exact e.close.mpr ⟨e.center.div_price_iff.mp c, fun i =>
      (cart h i).delta p (t _ (Or.inr ⟨i, rfl⟩)) e.center.price
        (h.width.exact_of_rel hp e.center c).price⟩

lemma ray_good [KPolarAPI] : Separating r.L p (blue r) (range (ray h) ∪ range (radial h)) where
  finite := (finite_range _).union (finite_range _)
  lifts := (LiftsOn.const 1).sub (cart_good h hp).lifts
  hol _ _ := (Hol.const 1).sub (hol_white h hp)
  quiet x n := by
    have hx := blue_not_core n
    obtain ⟨a, e⟩ := exists_exact (s_ne hx)
    have ch : Hol χ (patchSet r.L p x) :=
      fun _ hy m => arc_chi hy fun _ ht => Adj.exact_s (m ht) h.width hp hx e
    have w σ : (ray h σ).QuietNear r.L p x := by
      have f : Hol (fun y => co y σ) (patchSet r.L p x) :=
        Hol.id.fst.sub ((Hol.const _).mul ch)
      obtain ⟨b, d⟩ := h.width.exactAt (co x σ)
      exact ⟨f, (h.hol_width (co x σ)).comp f
          (fun _ hy => (Adj.price_rel hy h.width σ).high hp),
        b, fun y hy => ⟨hy.exact_co h.width hp σ d, hy.price_co h.width d.price⟩⟩
    have s : Hol Rays.s (patchSet r.L p x) := by
      intro y hy m
      apply (ch hy m).sin
      have b t (ht : t ∈ delta) := Adj.price_χ (m ht) h.width (fun _ => h.width.price _)
      intro t ht
      have g := (b t ht).sub (b 0 zero_mem_delta)
      rw [sub_sub_sub_cancel_right] at g
      exact g.mono (by linarith)
    rintro _ (⟨σ, rfl⟩ | ⟨i, rfl⟩)
    · exact w σ
    refine ⟨coord i _, s.add (w .plus).2.1, a, fun y hy => ?_⟩
    exact ⟨node_cost h (mt (hy.core_iff h.width hp).mpr hx) (hy.exact_s h.width hp hx e),
      hy.price_val h.width e.price ((not_core_iff h.width e).mp hx) i⟩
  separate x y n t :=
    separate_ray h hp (blue_not_core n)
      (fun σ => t _ (Or.inl ⟨σ, rfl⟩)) (fun i => t _ (Or.inr ⟨i, rfl⟩))

end

end Features
end

section
open ZoomCalc Features

theorem provideWindow [ChartTheory] [StepTheory] [ChangeTheory] [LocalTheory]
    [ArcTheory] [ElemTheory] [KmanTheory] [KPolarAPI] [KBridgeTheory]
    [GenericTheory] [IntegrationTheory] : WindowTheory where
  as_test h _ hw := Area.rule h hw
  partner h _ _ _ _ hw := Area.partner h hw
  localize := by
    intro _ _ _ r _ _ h hp _ _ _ μ _ g w hg hw hn
    by_cases u : (∫ᶻ x, white r (g x) • w x ∂μ) ≠ 0
    · exact sweep hg hw (cart_good h hp) u h.width hp
    apply sweep hg hw (ray_good h hp) _ h.width hp
    push Not at u
    simpa only [blue, sub_smul, one_smul, integralZ_sub, u, sub_zero] using hn

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.provideWindow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
