module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
import Mathlib.Tactic.ScopedNS

/-!
# Reading the plate

Proof of contract `Theory`. We work directly with the small generator,
its coordinate changes, and inversion in homogeneous families.

* First we develop the inverse theorem (`Flight`). To preserve
  widths we want an inverse map that preserves all discs at the given
  scale and is just as analytic as the map. It will suffice to have
  smallness in **low** derivatives in Cartesian size on a belt.
* Then we have the coordinate changes from the mixed generating
  function, and the resulting estimates.
* Finally we verify the symplectic properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Flight
open ZoomCalc Ultra Set

variable [Zoom]

open ZoomCalc.Cart

section Size
variable [GenericTheory]
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

variable {x : A} {r : K} {d : ℝ}

theorem prod_le (x : A × B) :
    size x ≤ r ↔ size x.1 ≤ r ∧ size x.2 ≤ r := by
  rw [size_le_iff, size_le_iff, size_le_iff]
  exact ⟨fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, ⟨h.1, fun i => h.2 (.inr i)⟩⟩,
    fun h => ⟨h.1.1, Sum.rec h.1.2 h.2.2⟩⟩

theorem fst_le (x : A × B) : size x.1 ≤ size x := ((prod_le _).mp le_rfl).1

theorem snd_le (x : A × B) : size x.2 ≤ size x := ((prod_le _).mp le_rfl).2

theorem vec_le {n : ℕ} {v : Fin n → K} :
    size v ≤ r ↔ 0 ≤ r ∧ ∀ i, |v i| ≤ r := by
  rw [size_le_iff]
  exact and_congr_right' ⟨fun h i => h ⟨i,()⟩, fun h i => h i.1⟩

theorem size_pos (hx : x ≠ 0) : 0 < size x :=
  lt_of_le_of_ne (size_nonneg x) (Ne.symm fun h => hx (size_eq_zero.mp h))

theorem size_sub_comm (x y : A) : size (x-y) = size (y-x) := by
  rw [← size_neg, neg_sub]

theorem triangle (x y z : A) : size (x-z) ≤ size (x-y) + size (y-z) := by
  simpa only [sub_add_sub_cancel] using size_add_le (x-y) (y-z)

theorem size_change (x y : A) : |size x - size y| ≤ size (x-y) := by
  rw [abs_sub_le_iff]
  constructor
  · simpa using triangle x y 0
  · rw [size_sub_comm]
    simpa using triangle y x 0

theorem price_of_size (hx : size x ≤ r) (hr : Price d r) : Price d x :=
  price_size.mp (hr.of_abs_le (by
    rw [abs_of_nonneg (size_nonneg _)]; exact hx.trans (le_abs_self _)))

theorem exact_size : ExactPrice d (size x) ↔ ExactPrice d x := by
  exact ⟨fun h => ⟨price_size.mp h.price, fun g => h.low (high_size.mpr g)⟩,
    fun h => ⟨price_size.mpr h.price, fun g => h.low (high_size.mp g)⟩⟩

theorem exact_pair (y : B) (hx : size x ≤ 2*size y) (hy : size y ≤ 2*size x) :
    ExactPrice d x ↔ ExactPrice d y := by
  have hp (e) : Price e x ↔ Price e y :=
    ⟨fun h => price_of_size hy (by simpa using (Price.ofNat 2).mul (price_size.mpr h)),
     fun h => price_of_size hx (by simpa using (Price.ofNat 2).mul (price_size.mpr h))⟩
  have hl : Low d x ↔ Low d y := by simp only [Low, High, hp]
  exact ⟨fun h => ⟨(hp d).mp h.price, hl.mp h.low⟩,
    fun h => ⟨(hp d).mpr h.price, hl.mpr h.low⟩⟩

theorem exact_on_belt (hx : 1/2 ≤ size x) (hy : size x ≤ 2) : ExactPrice 0 x :=
  (exact_pair (1:K) (by simpa [size_k]) (by rw [size_k, abs_one]; linarith)).mpr .one

/-! ## A mean value estimate -/

def Linking (U : Set A) : Prop :=
  ∀ y ∈ U, ∀ x ∈ U, ∀ t ∈ Icc (0:K) 1, y + t • (x-y) ∈ U

theorem link_ball (o : A) (r : K) : Linking {x | size (x-o) ≤ r} := by
  intro y hy x hx t ht
  change size (y + t • (x-y) - o) ≤ r
  have h1 := sub_nonneg.mpr ht.2
  rw [show y + t • (x-y) - o = (1-t) • (y-o) + t • (x-o) by module]
  apply (size_add_le ..).trans
  rw [size_smul, size_smul, abs_of_nonneg ht.1, abs_of_nonneg h1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hy h1)
    (mul_le_mul_of_nonneg_left hx ht.1)).trans (le_of_eq (by ring))

theorem lip [ArcTheory] [IntegrationTheory] {R S : Type}
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : A → B} {U : Set A} {c : K}
    (hu : Linking U) (fl : LiftsOn f U) (fh : ∀ x ∈ U, HolAt f x)
    (fd : ∀ x ∈ U, ∀ v, size (difZ f x v) ≤ c * size v) : SizeLip c f U := by
  intro x hx y hy
  apply size_le_iff.mpr
  refine ⟨(size_nonneg _).trans (fd x hx (x-y)), fun i => ?_⟩
  let L := (LinearMap.proj i).comp (coord (A:=B)).toLinearMap
  let a (t : K) := y + t • (x-y)
  have h (t : K) (ht : t ∈ Ioo (0:K) 1) :
      HasDifZ (fun t => L (f (a t))) t 1 (L (difZ f (a t) (x-y))) := by
    have da : HasDifZ a t 1 (x-y) := by
      simpa using (HasDifZ.const y (x:=t) (v:=1)).add (.smul .id (.const (x-y)))
    exact (da.comp (fh _ (hu y hy x hx _ (Ioo_subset_Icc_self ht)))).linear L
  obtain ⟨t, ht, he⟩ := mean_valueZ zero_lt_one
    ((fl.comp ((LiftsOn.const y).add (LiftsOn.id.smul (.const (x-y))))
      (fun _ hm => hu y hy x hx _ hm)).linear L) h
  change L (f (a 1)) - L (f (a 0)) = L (difZ f (a t) (x-y)) * _ at he
  rw [show a 1 = x by simp [a], show a 0 = y by simp [a], sub_zero, mul_one] at he
  change |L (f x - f y)| ≤ _
  rw [map_sub, he]
  exact (abs_coord_le_size _ i).trans (fd _ (hu y hy x hx _ (Ioo_subset_Icc_self ht)) _)

end Size

/-! ## Family geometry -/

abbrev Space := K × Pt K
def radius (x : Space) := size x.2.2
def scale (r : K) (x : Space) : Space := (x.1, zoom r x.2)
def region : Set Space := {x | x.2 ∈ slit}
def level : Set Space := {x | radius x = 1}

variable {x y : Space} {r η : K} {d w : ℝ}

theorem thick (hx : x ∈ familyBand) (hd : 0 ≤ d) : disc d x ⊆ familyBand := by
  intro y hy
  rw [disc_prod] at hy
  exact disc_subset_band hx hd hy.2

theorem to_region : familyBand ⊆ region := fun _ hx => band_subset_slit hx

theorem scale_region (hx : x ∈ region) (hr : 0 < r) : scale r x ∈ region := zoom_slit hx hr

theorem scale_sub (r : K) (x y : Space) : scale r (x-y) = scale r x - scale r y :=
  Prod.ext rfl (Prod.ext rfl (smul_sub ..))

theorem scale_un (hr : r ≠ 0) (x : Space) : scale r (scale r⁻¹ x) = x := by
  simp [scale, ← zoom_mul, hr]

theorem un_scale (hr : r ≠ 0) (x : Space) : scale r⁻¹ (scale r x) = x := by
  simp [scale, ← zoom_mul, hr]

theorem price_scale (hr : Price 0 r) (hx : Price d x) : Price d (scale r x) :=
  hx.fst.pair (hx.snd.fst.pair (by simpa using hr.smul hx.snd.snd))

theorem price_scale_iff (hr : ExactPrice 0 r) : Price d (scale r x) ↔ Price d x := by
  refine ⟨fun h => ?_, price_scale hr.price⟩
  rw [← un_scale hr.ne_zero x]
  exact price_scale (by simpa using hr.inv.price) h

theorem level_belt : level ⊆ familyBelt := by
  intro x hx
  change _ ≤ radius x ∧ radius x ≤ _
  rw [show radius x = 1 from hx]
  norm_num

section

variable [GenericTheory]

theorem belt_band : familyBelt ⊆ familyBand :=
  fun _ hx => exact_on_belt hx.1 hx.2

theorem level_band : level ⊆ familyBand := level_belt.trans belt_band

theorem radius_pos (hx : x ∈ region) : 0 < radius x := size_pos hx

theorem radius_exact (hx : x ∈ familyBand) : ExactPrice 0 (radius x) :=
  exact_size.mpr hx

theorem normal (hx : x ∈ region) : scale (radius x)⁻¹ x ∈ level := by
  change size ((radius x)⁻¹ • x.2.2) = 1
  have hp := radius_pos hx
  rw [size_smul, abs_of_pos (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

theorem radius_le (x : Space) : radius x ≤ size x :=
  (snd_le _).trans (snd_le x)

theorem radius_diff (x y : Space) : |radius x - radius y| ≤ radius (x-y) :=
  size_change _ _

theorem extend_lifts {F : Space → Space}
    (h : ∀ x ∈ region, ∀ r, 0 < r → F (scale r x) = scale r (F x))
    (hl : LiftsOn F level) : LiftsOn F region := by
  have expand : ∀ {f : Space → Space} {r : Space → K},
      LiftsOn f region → LiftsOn r region → LiftsOn (fun x => scale (r x) (f x)) region :=
    fun hf hr => hf.fst.pair (hf.snd.fst.pair (hr.smul hf.snd.snd))
  have hr : LiftsOn radius region :=
    lifts_size.comp LiftsOn.id.snd.snd (fun _ _ => trivial)
  have hi : LiftsOn (fun x => (radius x)⁻¹) region :=
    hr.inv (fun _ hx => (radius_pos hx).ne')
  apply (expand (hl.comp (expand .id hi) (fun _ => normal)) hr).congr
  intro x hx
  have hp := radius_pos hx
  simp only [h _ hx _ (inv_pos.mpr hp), scale_un hp.ne']

end

/-! ## Small motions -/

structure Motion (w : ℝ) (F : Space → Space) : Prop where
  nonneg : 0 ≤ w
  scales (x : Space) : x ∈ region → ∀ r, 0 < r → F (scale r x) = scale r (F x)
  hol (x : Space) : x ∈ familyBand → Hol F (disc w x)
  lifts : LiftsOn F familyBand

def residual (F : Space → Space) (x : Space) := F x - x

structure Near (η : K) (F : Space → Space) : Prop where
  size_le (x : Space) : x ∈ familyBelt → size (residual F x) ≤ η
  deriv (x : Space) : x ∈ familyBelt → ∀ v, size (difZ (residual F) x v) ≤ η * size v

structure Small (w : ℝ) (F : Space → Space) : Prop extends
    Motion w F, Near (1/1000) F

structure FlightMap (w : ℝ) (F : Space → Space) : Prop extends Motion w F where
  region_mem (x : Space) : x ∈ region → F x ∈ region
  band_mem (x : Space) : x ∈ familyBand → F x ∈ familyBand
  price {x y : Space} : x ∈ familyBand → y ∈ Flight.region → ∀ {d}, 0 < d →
    (Price d (F x - F y) ↔ Price d (x-y))

variable {F G : Space → Space}

theorem FlightMap.disc (h : FlightMap w F) (hx : x ∈ familyBand)
    (hd : 0 ≤ d) (hy : y ∈ disc d x) : F y ∈ disc d (F x) := by
  obtain ⟨e, he, hp⟩ := mem_disc.mp hy
  exact mem_disc.mpr ⟨e, he,
    (h.price (thick hx hd hy) (to_region hx) (hd.trans_lt he)).mpr hp⟩

theorem FlightMap.comp (h : FlightMap w G) (k : FlightMap w F) :
    FlightMap w (G ∘ F) where
  nonneg := k.nonneg
  region_mem _ hx := h.region_mem _ (k.region_mem _ hx)
  band_mem _ hx := h.band_mem _ (k.band_mem _ hx)
  price hx hy _ hd := (h.price (k.band_mem _ hx) (k.region_mem _ hy) hd).trans (k.price hx hy hd)
  lifts := h.lifts.comp k.lifts (fun _ => k.band_mem _)
  hol _ hx := (h.hol _ (k.band_mem _ hx)).comp (k.hol _ hx) fun _ => k.disc hx k.nonneg
  scales x hx r hr := by
    simp only [Function.comp_apply, k.scales _ hx _ hr, h.scales _ (k.region_mem _ hx) _ hr]

section Inversion
variable [GenericTheory]

theorem Motion.move (h : Motion w F) (k : Near η F) (hx : x ∈ region) :
    size ((F x).1 - x.1) ≤ η ∧ size ((F x).2.1 - x.2.1) ≤ η ∧ radius (F x - x) ≤ η * radius x := by
  have hp := radius_pos hx
  have hl := k.size_le _ (level_belt (normal hx))
  rw [residual, h.scales _ hx _ (inv_pos.mpr hp), ← scale_sub, prod_le, prod_le] at hl
  refine ⟨hl.1, hl.2.1, ?_⟩
  have he : size ((radius x)⁻¹ • (F x - x).2.2) ≤ η := hl.2.2
  rw [size_smul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at he
  exact (div_le_iff₀ hp).mp he

namespace Small

theorem compare (h : Small w F) (hx : x ∈ region) :
    radius x ≤ 2 * radius (F x) ∧ radius (F x) ≤ 2 * radius x := by
  have ha := abs_le.mp ((radius_diff (F x) x).trans (h.move h.toNear hx).2.2)
  constructor <;> linarith [radius_pos hx]

theorem region_mem (h : Small w F) (hx : x ∈ region) : F x ∈ region := by
  have hp : 0 < radius (F x) := by linarith [(h.compare hx).1, radius_pos hx]
  exact fun he => hp.ne' (size_eq_zero.mpr he)

theorem band_iff (h : Small w F) (hx : x ∈ region) :
    F x ∈ familyBand ↔ x ∈ familyBand :=
  exact_pair x.2.2 (h.compare hx).2 (h.compare hx).1

def ball (x : Space) := { y | size (y-x) ≤ 1/10 }

theorem ball_self (x : Space) : x ∈ ball x := by
  change size (x-x) ≤ _
  rw [sub_self, size_zero]
  norm_num

theorem ball_belt (hx : x ∈ level) : ball x ⊆ familyBelt := by
  intro y hy
  have ha := abs_le.mp (((radius_diff y x).trans (radius_le _)).trans hy)
  change _ ≤ radius y ∧ radius y ≤ _
  rw [show radius x = 1 from hx] at ha
  constructor <;> linarith

theorem recover (h : Small w F) (hx : x ∈ level) (hy : y ∈ region)
    (hd : size (F x - F y) ≤ 1/100) : y ∈ ball x := by
  have hx1 := h.size_le x (level_belt hx)
  unfold residual at hx1
  rw [size_sub_comm] at hd
  have hx2 : size (F y - x) ≤ 2/100 :=
    (triangle (F y) (F x) x).trans ((add_le_add hd hx1).trans (by norm_num))
  have ha := abs_le.mp (((radius_diff (F y) x).trans (radius_le _)).trans hx2)
  rw [show radius x = 1 from hx] at ha
  obtain ⟨h1,h2,h3⟩ := h.move h.toNear hy
  have hx3 : size (y - F y) ≤ 1/100 := by
    rw [size_sub_comm, prod_le, prod_le]
    refine ⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans ?_⟩
    linarith [(h.compare hy).1]
  exact (triangle y (F y) x).trans ((add_le_add hx3 hx2).trans (by norm_num))

def step (F : Space → Space) (x z : Space) := x - residual F z

theorem step_mem (h : Small w F) (hx : x ∈ level) :
    GuardZ (step F x '' ball x) (ball x) := by
  apply (GuardZ.ball _ _).mono_left
  rintro _ ⟨z,hz,rfl⟩
  change size (x - residual F z - x) < _
  rw [sub_sub_cancel_left, size_neg]
  exact (h.size_le z (ball_belt hx hz)).trans_lt (by norm_num)

variable [ArcTheory] [IntegrationTheory]

theorem residual_lip (h : Small w F) {U} (hu : Linking U) (hb : U ⊆ familyBelt) :
    SizeLip (1/1000) (residual F) U :=
  lip hu ((h.lifts.mono (hb.trans belt_band)).sub .id)
    (fun _ hx => ⟨_, (h.hol _ (belt_band (hb hx))).sub .id⟩) fun _ hx => h.deriv _ (hb hx)

theorem step_lip (h : Small w F) (hx : x ∈ level) : SizeLip (1/2) (step F x) (ball x) := by
  apply SizeLip.weaken (c:=1/1000) _ (by norm_num)
  intro y hy z hz
  rw [step, step, sub_sub_sub_cancel_left, size_sub_comm]
  exact h.residual_lip (link_ball _ _) (ball_belt hx) y hy z hz

theorem level_price (h : Small w F) (hx : x ∈ level) (hy : y ∈ region) (hd : 0 < d) :
    Price d (F x - F y) ↔ Price d (x-y) := by
  by_cases hyb : y ∈ ball x
  · rw [(h.step_lip hx).price_iff (by norm_num) _ (ball_self x) hyb]
    · simp only [step,residual]
      rw [← price_neg_iff]
      apply iff_of_eq; apply congrArg; abel
    · exact (exact_on_belt (x:=1-(1:K)/2) (by rw [size_k]; norm_num)
        (by rw [size_k]; norm_num)).low
  have tiny {z : Space} (hp : Price d z) : size z ≤ 1/100 := by
    have l : Low 0 ((1:K)/100) := by
      simpa using ExactPrice.one.low.div (Price.ofNat 100) (by norm_num : (100:K) ≠ 0)
    simpa only [abs_of_nonneg (size_nonneg _), abs_of_pos (by positivity : 0 < (1:K)/100)]
      using ((high_size.mpr (hp.high hd)).abs_lt l).le
  exact iff_of_false (fun hp => hyb (h.recover hx hy (tiny hp))) fun hp =>
    hyb ((tiny hp.sub_symm).trans (by norm_num))

theorem price (h : Small w F) (hx : x ∈ familyBand) (hy : y ∈ region) (hd : 0 < d) :
    Price d (F x - F y) ↔ Price d (x-y) := by
  have hp := inv_pos.mpr (radius_pos (to_region hx))
  have hr : ExactPrice 0 (radius x)⁻¹ := by simpa using (radius_exact hx).inv
  simpa only [h.scales _ (to_region hx) _ hp, h.scales _ hy _ hp, ← scale_sub,
    price_scale_iff hr] using h.level_price (normal (to_region hx)) (scale_region hy hp) hd

theorem flight (h : Small w F) : FlightMap w F where
  toMotion := h.toMotion
  region_mem _ hx := h.region_mem hx
  band_mem _ hx := (h.band_iff (to_region hx)).mpr hx
  price hx hy _ hd := h.price hx hy hd

theorem inj (h : Small w F) : InjOn F region := by
  intro x hx y hy eq
  have hp := inv_pos.mpr (radius_pos hx)
  have he : scale (radius x)⁻¹ x = scale (radius x)⁻¹ y := by
    apply eq_of_price
    intro d
    apply Price.mono _ (le_max_left d 1)
    rw [← h.level_price (normal hx) (scale_region hy hp) ((le_max_right d 1).trans_lt' zero_lt_one),
      h.scales _ hx _ hp, h.scales _ hy _ hp, eq, sub_self]
    exact Price.zero
  simpa only [scale_un (radius_pos hx).ne'] using congrArg (scale (radius x)) he

@[no_expose] def solve (F : Space → Space) (x : Space) :=
  fixedZ (step F x) (ball x)

theorem solves (h : Small w F) (hx : x ∈ level) :
    solve F x ∈ region ∧ F (solve F x) = x := by
  have hs : LiftsOn (step F x) (ball x) :=
    .sub (.const _) ((h.lifts.mono ((ball_belt hx).trans belt_band)).sub .id)
  obtain ⟨hm,he⟩ := ((h.step_lip hx).shrinks (by norm_num)).spec_guard
    ⟨_,ball_self x⟩ (h.step_mem hx) hs
  refine ⟨to_region (belt_band (ball_belt hx hm)), ?_⟩
  change x - (F (solve F x) - solve F x) = solve F x at he
  rw [← sub_add, add_eq_right, sub_eq_zero] at he
  exact he.symm

theorem surj (h : Small w F) : SurjOn F region region := by
  intro x hx
  obtain ⟨hm,he⟩ := h.solves (normal hx)
  have hp := radius_pos hx
  exact ⟨_, scale_region hm hp, by rw [h.scales _ hm _ hp, he, scale_un hp.ne']⟩

theorem solves_lifts (h : Small w F) : LiftsOn (solve F) level := by
  obtain ⟨g,hg⟩ := h.lifts
  refine ⟨fun x => Render.fixed (fun y => x - (g y - y)) x, ?_⟩
  intro x hx z hz
  exact ((h.step_lip hx).shrinks (by norm_num)).render (h.step_mem hx)
    (g:=fun y => z - (g y - y))
    (fun _ hy _ hu => hz.sub ((hg (belt_band (ball_belt hx hy)) hu).sub hu)) (ball_self _) hz

theorem right (h : Small w F) (hl : LeftInvOn G F region) : RightInvOn G F region := by
  rintro x hx
  obtain ⟨y,hy,rfl⟩ := h.surj hx
  rw [hl hy]

/-- Analytic inversion all the way up to the width. -/
theorem inverse (h : Small w F) (hl : LeftInvOn G F region) : FlightMap w G := by
  have hr := h.right hl
  have sc : ∀ x ∈ region, ∀ r, 0 < r → G (scale r x) = scale r (G x) := by
    intro x hx r hp
    obtain ⟨y,hy,rfl⟩ := h.surj hx
    rw [← h.scales _ hy _ hp, hl (scale_region hy hp), hl hy]
  have gm : MapsTo G region region := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := h.surj hx
    rwa [hl hy]
  have gb : MapsTo G familyBand familyBand := by
    intro x hx
    rwa [← h.band_iff (gm (to_region hx)), hr (to_region hx)]
  have pr {x y} (hx : x ∈ familyBand) (hy : y ∈ region) {d} (hd : 0 < d) :
      Price d (G x - G y) ↔ Price d (x-y) := by
    rw [← h.price (gb hx) (gm hy) hd, hr (to_region hx), hr hy]
  refine {
    nonneg := h.nonneg
    scales := sc
    region_mem := fun _ hx => gm hx
    band_mem := fun _ hx => gb hx
    price := pr
    hol := ?_
    lifts := (extend_lifts sc (h.solves_lifts.congr ?_)).mono to_region
  }

  · intro x hx a ha ma
    have mb : MapsTo a delta familyBand := fun _ ht => thick hx h.nonneg (ma ht)
    have hs : ∀ t ∈ delta, F (G (a t)) = a t := fun _ ht => hr (to_region (mb ht))
    apply arc_implicit w w (fun t z => F z - a t) (Arc.const (G x))
    · obtain ⟨e,he,hp⟩ := mem_disc.mp (ma zero_mem_delta)
      exact mem_disc.mpr ⟨_,he,(pr (mb zero_mem_delta) (to_region hx)
        (h.nonneg.trans_lt he)).mpr hp⟩
    · exact fun _ ht => sub_eq_zero.mpr (hs _ ht)
    · exact fun _ hy hm => (h.hol _ (gb hx) hy (fun t => hm t)).sub ha
    · intro t ht z hz
      have p := mem_disc.mp (h.flight.disc (gb hx) h.nonneg hz)
      rw [hr (to_region hx)] at p
      exact (p.sub_trans (mem_disc.mp (ma ht)).sub_symm).price
    · intro t ht z hz q hq hp
      have hm := thick (gb hx) h.nonneg hz
      exact (h.price (gb (mb ht)) (to_region hm) (add_pos_of_nonneg_of_pos h.nonneg hq)).mp
        (by rw [hs _ ht]; exact hp.sub_symm)
  · intro x hx
    obtain ⟨hm,he⟩ := h.solves hx
    exact (hl hm).symm.trans (congrArg G he)

end Small

end Inversion

/-! ## Differential estimates -/

theorem Motion.holAt (h : Motion w F) (hx : x ∈ familyBand) :
    HolAt F x := ⟨_, h.hol _ hx⟩

theorem scale_tangent (r : K) (x v : Space) :
    HasDifZ (scale r) x v (scale r v) :=
  .pair HasDifZ.id.fst (.pair HasDifZ.id.snd.fst (HasDifZ.id.snd.snd.const_smul r))

theorem near_region (hx : x ∈ familyBand) : ∀ᶠ y in nhdsZ x, y ∈ region :=
  mem_nhdsZ.mpr ⟨0, (thick hx le_rfl).trans to_region⟩

theorem Motion.dif [ArcTheory] (h : Motion w F) (hx : x ∈ familyBand)
    (hr : 0 < r) (hrx : scale r x ∈ familyBand) (v : Space) :
    difZ F (scale r x) (scale r v) = scale r (difZ F x v) := by
  rw [← ((scale_tangent _ _ _).comp (h.holAt hrx)).difZ]
  have hf := (h.holAt hx).hasDifZ v
  have hh : HasDifZ (fun y => scale r (F y)) x v (scale r (difZ F x v)) :=
    .pair hf.fst (.pair hf.snd.fst (hf.snd.snd.const_smul r))
  rw [← hh.difZ]
  apply difZ_congr
  filter_upwards [near_region hx] with y hy
  exact h.scales y hy r hr

section
variable [GenericTheory]

theorem size_scale {a : K} (ha : 1 ≤ a) (hr : |r| ≤ a) (x : Space) :
    size (scale r x) ≤ a * size x := by
  have he := le_mul_of_one_le_left (size_nonneg x) ha
  rw [prod_le, prod_le]
  refine ⟨(fst_le x).trans he, (fst_le x.2).trans ((snd_le x).trans he), ?_⟩
  change size (r • x.2.2) ≤ _
  rw [size_smul]
  exact mul_le_mul hr (radius_le x) (size_nonneg _) (abs_nonneg _ |>.trans hr)

variable [ArcTheory]

theorem Motion.dev (h : Motion w F) (hx : x ∈ familyBelt) (hn : Near η F) (v) :
    size (difZ F x v - v) ≤ η * size v := by
  rw [← (((h.holAt (belt_band hx)).hasDifZ v).sub HasDifZ.id).difZ]
  exact hn.deriv x hx v

variable [IntegrationTheory] {I : Space → Space}

theorem Small.relate_level (h : Small w F) (k : Small w G)
    (hn : Near η F) (kn : Near η G) (hi : LeftInvOn I F region) (hx : x ∈ level) (v : Space) :
    size (difZ (G ∘ I) x v - v) ≤ 4 * η * size v := by
  have im := h.inverse hi
  have hb := level_band hx
  have ib := im.band_mem _ hb
  have hi' := h.right hi
  have ib' : I x ∈ familyBelt := by
    obtain ⟨h₁,h₂⟩ := h.compare (to_region ib)
    rw [hi' (to_region hb), show radius x = 1 from hx] at h₁ h₂
    change _ ≤ radius (I x) ∧ radius (I x) ≤ _
    constructor <;> linarith
  let v' := difZ I x v
  have he : difZ F (I x) v' = v := by
    unfold v'
    rw [← (h.holAt ib).difZ_comp (im.holAt hb)]
    exact (difZ_congr ((near_region hb).mono fun _ hy => hi' hy) v).trans HasDifZ.id.difZ
  have eh : 0 ≤ η := (size_nonneg _).trans (hn.size_le _ ib')
  have ev : size v' ≤ 2 * size v := by
    have hd := h.dev ib' h.toNear v'
    rw [he] at hd
    linarith [abs_le.mp (size_change v v')]
  rw [Function.comp_def, (k.holAt ib).difZ_comp (im.holAt hb)]
  apply (triangle _ v' _).trans
  rw [size_sub_comm v' v]
  have hd := h.dev ib' hn v'
  rw [he] at hd
  apply (add_le_add (k.dev ib' kn v') hd).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left ev eh) (mul_le_mul_of_nonneg_left ev eh)).trans
    (le_of_eq (by ring))

omit [ArcTheory] [IntegrationTheory] in
theorem band_of_radius (hl : 1/8 ≤ radius x) (hu : radius x ≤ 8) : x ∈ familyBand := by
  have hr : |radius x| = radius x := abs_of_pos (by linarith)
  have h : Low 0 ((1:K)/8) := by
    simpa using ExactPrice.one.low.div (Price.ofNat 8) (by norm_num : (8:K) ≠ 0)
  have p := (Price.ofNat 8).of_abs_le (a:=radius x)
    (by rw [hr]; exact hu.trans (le_abs_self _))
  exact exact_size.mp ⟨p,h.of_abs_le (b:=radius x)
    (by rwa [hr, abs_of_pos (by positivity : (0:K)<1/8)])⟩

theorem Small.relate (h : Small w F) (k : Small w G)
    (hn : Near η F) (kn : Near η G) (hi : LeftInvOn I F region)
    (hl : 1/8 ≤ radius x) (hu : radius x ≤ 8) (v : Space) :
    size (difZ (G ∘ I) x v - v) ≤ 10^6 * η * size v := by
  have hb := band_of_radius hl hu
  have hx := normal (to_region hb)
  have hp := radius_pos (to_region hb)
  have eh : 0 ≤ η := (size_nonneg _).trans (hn.size_le _ (level_belt hx))
  have hd := h.relate_level k hn kn hi hx (scale (radius x)⁻¹ v)
  rw [(k.flight.comp (h.inverse hi)).dif hb (inv_pos.mpr hp) (level_band hx), ← scale_sub] at hd
  rw [← scale_un hp.ne' (difZ _ _ _ - v)]
  apply (size_scale (a:=8) (by norm_num) (by rwa [abs_of_pos hp]) _).trans
  have hs := size_scale (by norm_num : (1:K) ≤ 8)
    (show |(radius x)⁻¹| ≤ 8 by
      rw [abs_inv, abs_of_pos hp, inv_le_comm₀ hp (by norm_num)]
      simpa using hl) v
  have hd := hd.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  linarith [mul_nonneg eh (size_nonneg v)]

end

/-! ## Specializing the family -/

theorem same_disc (s : K) {z q : Pt K} (h : q ∈ disc d z) :
    (s,q) ∈ disc d (s,z) := by
  rw [disc_prod]
  exact ⟨by simp,h⟩

theorem FlightMap.special (h : FlightMap w F) (s : K) :
    ShiftMap w (fun z => (F (s,z)).2) where
  zoom_eq {z} hz _ hr := congrArg Prod.snd (h.scales (s,z) hz _ hr)
  slit_mem {z} hz := h.region_mem (s,z) hz
  band_mem {z} hz := h.band_mem (s,z) hz
  lifts := h.lifts.snd.comp ((LiftsOn.const s).pair .id) fun _ hz => hz
  hol {z} hz := (h.hol (s,z) hz).snd.comp ((Hol.const s).pair .id) fun _ => same_disc s
  preserves hz _ hd hy := by
    have hm := h.disc hz hd (same_disc s hy)
    rw [disc_prod] at hm
    exact hm.2

/-- Pull back a regular quantity, including preserving its width. -/
theorem FlightMap.pull (h : FlightMap w F) {Q : Family K} (hq : Joint w Q) :
    Joint w (fun s z => Q (F (s,z)).1 (F (s,z)).2) where
  nonneg := h.nonneg
  conic s z hz r hr := by
    change Q (F (scale r (s,z))).1 (F (scale r (s,z))).2 = _
    rw [h.scales (s,z) hz _ hr]
    exact hq.conic _ (h.region_mem (s,z) hz) hr
  hol _ hx := (hq.hol _ (h.band_mem _ hx)).comp (h.hol _ hx) fun _ => h.disc hx h.nonneg
  lifts := hq.lifts.comp h.lifts (fun _ => h.band_mem _)
  paid s z hz := hq.paid _ _ (h.band_mem (s,z) hz)

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

omit [IntegrationTheory] in
theorem bound_pt {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {F : K × A → K × A} {x} (hx : HolAt F x) (v : A) (c : K)
    (hd : ∀ u, size (difZ F x u - u) ≤ c * size u) :
    size (difZ (fun z => (F (x.1,z)).2) x.2 v - v) ≤ c * size v := by
  have hpair : HasDifZ (fun z => F (x.1,z)) x.2 v (difZ F x (0,v)) :=
    ((HasDifZ.const (x:=x.2) (v:=v) x.1).pair .id).comp hx
  have he := hpair.snd
  have hv : size ((0 : K),v) = size v :=
    le_antisymm ((prod_le ((0:K),v)).mpr ⟨by rw [size_zero]; exact size_nonneg _, le_rfl⟩)
      (snd_le ((0:K),v))
  specialize hd (0,v)
  simp only [prod_le, Prod.snd_sub, hv] at hd
  rw [he.difZ]
  exact hd.2

theorem Small.relatePt (h : Small w F) (k : Small w G)
    (hn : Near η F) (kn : Near η G) {I} (hi : LeftInvOn I F region)
    (hl : 1/8 ≤ radius x) (hu : radius x ≤ 8) (v : Pt K) :
    size (difZ (fun z => (G (I (x.1,z))).2) x.2 v - v) ≤ 10^6 * η * size v := by
  have im := k.flight.comp (h.inverse hi)
  have hh := im.holAt (band_of_radius hl hu)
  exact bound_pt hh v _ (h.relate k hn kn hi hl hu)

/-! ## Inverting in position only

For rendering a plate we need only render the position component
of a particular inverse. Fixing the momentum simplifies rendering
as the iteration stays on the band without any normalization.
-/

abbrev Site := Fin 4 → K

def replace (x : Space) (y : Site) : Space := (x.1,y,x.2.2)
def loop (F : Space → Space) (x : Space) (y : Site) : Site :=
  x.2.1 - (residual F (replace x y)).2.1

omit [GenericTheory] [IntegrationTheory] [ArcTheory] in
theorem Small.loop_scale (h : Small w F) (hx : x ∈ region) (hr : 0 < r) (y : Site) :
    loop F (scale r x) y = loop F x y := by
  unfold loop residual
  rw [show replace (scale r x) y = scale r (replace x y) from rfl,
    h.scales (replace x y) hx _ hr]
  rfl

omit [GenericTheory] [IntegrationTheory] [ArcTheory] in
private theorem link_sheet (x : Space) : Linking {z : Space | z.2.2 = x.2.2} := by
  intro y hy z hz t _
  change y.2.2 = x.2.2 at hy
  change z.2.2 = x.2.2 at hz
  change y.2.2 + t • (z.2.2 - y.2.2) = x.2.2
  rw [hz, hy, sub_self, smul_zero, add_zero]

theorem Small.loop_lip (h : Small w F) (hx : x ∈ region) :
    SizeLip (1/1000) (loop F x) Set.univ := by
  intro y _ z _
  let x' := scale (radius x)⁻¹ x
  have hb : x' ∈ familyBelt := level_belt (normal hx)
  have hp := inv_pos.mpr (radius_pos hx)
  rw [← h.loop_scale hx hp, ← h.loop_scale hx hp, loop, loop,
    sub_sub_sub_cancel_left, size_sub_comm]
  have hl := h.residual_lip (U:={z : Space | z.2.2 = x'.2.2}) (link_sheet x') (by
      intro q hq
      change q.2.2 = x'.2.2 at hq
      change _ ≤ size q.2.2 ∧ size q.2.2 ≤ _
      rw [hq]; exact hb)
    (replace x' y) rfl (replace x' z) rfl
  have hu : size (replace x' y - replace x' z) ≤ size (y-z) := by
    rw [prod_le, prod_le]
    have h1 := size_nonneg (y-z)
    simp [replace, size_zero, h1]
  have hl := hl.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  rw [prod_le, prod_le] at hl
  exact hl.2.1

theorem Small.render_loop (h : Small w F) (hx : x ∈ region)
    {g : Hy ((Fin 4 → ℝ) → (Fin 4 → ℝ))} {z : Hy (Fin 4 → ℝ)}
    (hg : ModelsOn (loop F x) g univ) (hz : Reads x.2.1 z)
    {v : Site} (hv : loop F x v = v) :
    Reads v (Render.fixed g z) := by
  let T := {u | size (u - x.2.1) ≤ 1}
  have ht : x.2.1 ∈ T := by simp [T,size_zero]
  have hs : GuardZ (loop F x '' T) T := by
    apply (GuardZ.ball _ _).mono_left
    rintro _ ⟨u,-,rfl⟩
    change size (loop F x u - x.2.1) < _
    rw [loop, sub_sub_cancel_left, size_neg]
    exact (h.move h.toNear (show replace x u ∈ region from hx)).2.1.trans_lt (by norm_num)
  have hl := (h.loop_lip hx).shrinks (by norm_num)
  rw [← hl.eq trivial hv]
  exact (hl.spec_render (subset_univ _) hs (hg.mono (subset_univ _)) ht hz).2.2

end Flight
end

section
open ZoomCalc Ultra Flight ZoomCalc.Cart

variable [Zoom]
variable {η κ : K} {f : Fn K} {F G : Family K} {w e : ℝ}

/-! ## Neatness -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {U : Set A} {H : A → K} {x u : A}

theorem zero_neat (U : Set A) : Neat U 0 (fun _ => 0) := by
  intro _ _ _ _ _ _
  simp

theorem Neat.val (h : Neat U η H) (hx : x ∈ U) : |H x| ≤ η := by
  simpa using h x hx 0 (by decide) 0 (fun i => i.elim0)

theorem Neat.first (h : Neat U η H) (hx : x ∈ U) (hu : size u ≤ 1) :
    |difZ H x u| ≤ η := by
  simpa only [iterZ_one] using h x hx 1 (by decide) (fun _ => u) (fun _ => hu)

theorem Neat.second [GenericTheory] [ArcTheory] (h : Neat U η H) (hx : x ∈ U)
    (ha : HolAt H x) (hu : size u ≤ 1) (v : A) :
    |difZ (fun y => difZ H y u) x v| ≤ η * size v := by
  have hv := ha.holAt_difZ_const u
  by_cases he : v = 0
  · rw [he, size_zero, mul_zero]
    change |hv.difZLinear 0| ≤ 0
    simp
  have hp := size_pos he
  let w := (size v)⁻¹ • v
  have hs : size w ≤ 1 := by
    rw [size_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hb := h x hx 2 le_rfl (Fin.cons w (fun _ => u)) (by
    intro i
    cases i using Fin.cases
    · simpa
    · simpa)
  rw [iterZ_succ] at hb
  simp only [iterZ_one, Fin.cons_zero, Fin.cons_succ] at hb
  dsimp only [w] at hb
  rw [hv.difZ_dir_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
    ← div_eq_inv_mul] at hb
  exact (div_le_iff₀ hp).mp hb

theorem Safe.small (h : Safe U H) : Neat U (1/1000) H := by
  have hl : Low 0 ((1:K)/10000) := by
    simpa using ExactPrice.one.low.div (Price.ofNat 10000) (by norm_num : (10000:K) ≠ 0)
  exact (h _ (by positivity) hl).mono (by norm_num)

end

variable {p : Plate K} {P : Suite K}
section
variable [GenericTheory]

theorem Neat.specialize (h : Neat familyBelt η (Function.uncurry F)) (s : K) :
    Neat belt η (F s) := by
  intro x hx n hn d hd
  let v := fun i => ((0:K),d i)
  have he : iterZ n (F s) x d = iterZ n (Function.uncurry F) (s,x) v :=
    iterZ_change (P:=fun x => (s,x)) (v:=d) (w:=v)
      (by intro i z t; exact Prod.ext (by simp [v]) rfl)
      (Function.uncurry F) x
  rw [he]
  apply h (s,x) hx n hn v
  exact fun i => (prod_le (v i)).mpr ⟨by change size (0:K) ≤ _; rw [size_zero]; norm_num, hd i⟩

theorem Neat.extend (h : Neat belt η f) : Neat familyBelt η (fun x => f x.2) := by
  intro x hx n hn d hd
  rw [iterZ_change (P:=Prod.snd) (w:=fun i => (d i).2) (fun _ _ _ => rfl)]
  exact h _ hx n hn _ fun i => (snd_le (d i)).trans (hd i)

theorem Valid.family (h : Valid w p) : Works w (fun _ => p) :=
  ⟨h.mix.joint, h.graph.joint, fun η hη hl => (h.safe η hη hl).extend⟩

theorem Works.single (h : Works w P) (s : K) : Valid w (P s) :=
  ⟨h.mix.regular s, h.graph.regular s, fun η hη hl =>
    Neat.specialize (F:=fun t => (P t).S) (h.safe η hη hl) s⟩

variable [ArcTheory]

theorem Neat.improve (hf : Joint w F) (hg : Joint w G)
    (hp : ∀ v, Paid e (G v - F v)) (he : ∃ d, Low d κ ∧ d < e - 2*w) (hk : 0 < κ)
    (h : Neat familyBelt η (Function.uncurry F)) :
    Neat familyBelt (η+κ) (Function.uncurry G) := by
  intro x hx n hn v hv
  have hb := belt_band hx
  have hm : x ∈ disc w x := by simp
  have vp : Price 0 v := fun i => price_of_size (hv i) Price.one
  have ha := ((hg.hol _ hb).sub (hf.hol _ hb)).price_iterZ_disc'
    (fun y hy => hp y.1 y.2 (thick hb hf.nonneg hy)) hm n vp
  rw [((hg.hol _ hb).at_disc hm).iterZ_sub ((hf.hol _ hb).at_disc hm)] at ha
  obtain ⟨d,hl,hd⟩ := he
  have ht : d < e + n * (0-w) := by
    apply hd.trans_le
    rw [zero_sub,mul_neg,← sub_eq_add_neg]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hf.nonneg) _
  have hh := (ha.high ht).abs_lt hl
  rw [abs_of_pos hk] at hh
  rw [← add_sub_cancel (iterZ n (Function.uncurry F) x v)
    (iterZ n (Function.uncurry G) x v)]
  exact (abs_add_le _ _).trans (add_le_add (h x hx n hn v hv) hh.le)

end

/-! ## Maps and their coordinate formulas -/

def srcMap (F : Family K) (x : Space) : Space := (x.1, src (F x.1) x.2)
def dstMap (F : Family K) (x : Space) : Space := (x.1, dst (F x.1) x.2)
def srcI (F : Family K) (x : Space) : Space := (x.1, ofSrc (F x.1) x.2)
def dstI (F : Family K) (x : Space) : Space := (x.1, ofDst (F x.1) x.2)

/-- A directional partial of a family. -/
def probeDir (F : Family K) (d : Pt K) (x : Space) : K := difZ (F x.1) x.2 d

theorem probe_eq (F : Family K) (d : Pt K) :
    probeDir F d = fun x => difZ (Function.uncurry F) x (0,d) := by
  funext x
  simpa only [iterZ_one] using! iterZ_change
    (P:=fun y => (x.1,y)) (v:=fun _ : Fin 1 => d) (w:=fun _ => (0,d))
    (by intro _ _ _; exact Prod.ext (by simp) rfl) (Function.uncurry F) x.2

private def UnitProbe (F : Family K) (g : Space → K) : Prop :=
  ∃ d : Pt K, size d ≤ 1 ∧ g = probeDir F d

section
variable [GenericTheory]

private theorem unit_zero {g : Space → K} (h : ∀ x, g x = 0) : UnitProbe F g :=
  ⟨0, by rw [size_zero]; norm_num, by ext x; rw [h, probeDir, difZ_dir_zero]⟩

private theorem single_size {n} (i : Fin n) : size (Pi.single i 1 : Fin n → K) ≤ 1 := by
  refine vec_le.mpr ⟨zero_le_one, fun j => ?_⟩
  by_cases h : j = i <;> simp [h]

theorem dx_dir_size (i : Fin 4) : size ((Pi.single i 1,0) : Pt K) ≤ 1 :=
  (prod_le ((Pi.single i 1,0) : Pt K)).mpr ⟨single_size i, by simp [size_zero]⟩

theorem dp_dir_size (i : Fin 3) : size ((0,Pi.single i 1) : Pt K) ≤ 1 :=
  (prod_le ((0,Pi.single i 1) : Pt K)).mpr ⟨by simp [size_zero],single_size i⟩

private theorem src_formula (F : Family K) (i : Index Space) :
    UnitProbe F (fun x => coord (residual (srcMap F) x) i) := by
  have e (x) : residual (srcMap F) x = (0, 0, dx (F x.1) x.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Flight.residual,srcMap,src]
  simp_rw [e]
  rcases i with i|⟨i|⟨i,_⟩⟩
  · exact unit_zero (fun _ => rfl)
  · exact unit_zero (fun _ => rfl)
  · exact ⟨_, dx_dir_size i.succ, rfl⟩

private theorem dst_formula (F : Family K) (i : Index Space) :
    UnitProbe F (fun x => coord (residual (dstMap F) x) i) := by
  have e (x) : residual (dstMap F) x = (0, Fin.cons 0 (dp (F x.1) x.2), 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Flight.residual,dstMap,dst]
  simp_rw [e]
  rcases i with i|⟨⟨i,_⟩|i⟩
  · exact unit_zero (fun _ => rfl)
  · change UnitProbe F (fun x => Fin.cons (α:=fun _ => K) 0 (dp (F x.1) x.2) i)
    cases i using Fin.cases
    · simp only [Fin.cons_zero]
      exact unit_zero (fun _ => rfl)
    · rename_i i _
      simp only [Fin.cons_succ]
      exact ⟨_, dp_dir_size i, rfl⟩
  · exact unit_zero (fun _ => rfl)

theorem dir_size {d : Pt K} (h : size d ≤ 1) : size ((0:K), d) ≤ 1 :=
  (prod_le ((0:K), d)).mpr ⟨by simp [size_zero], h⟩

end

/-! ## Motion and width -/

variable {x : Space} {R : Space → Space}

variable [ArcTheory]

theorem Joint.hol_probe (h : Joint w F) (hx : x ∈ familyBand) (d : Pt K) :
    Hol (probeDir F d) (disc w x) := by
  rw [probe_eq]
  exact (h.hol x hx).hol_difZ_const (.disc ..) (0,d)

variable [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem Joint.lifts_probe (h : Joint w F) (d : Pt K) :
    LiftsOn (probeDir F d) familyBand := by
  rw [probe_eq]
  exact (h.lifts.difZ_local (fun x hx => ⟨thick hx h.nonneg, h.hol x hx⟩)).comp
    (f:=fun x => (x,0,d)) (LiftsOn.id.pair (.const (0,d))) (fun _ hy => ⟨hy,trivial⟩)

private theorem Joint.motion (h : Joint w F)
    (hr : ∀ i, UnitProbe F (fun x => coord (residual R x) i))
    (sc : ∀ x ∈ region, ∀ r, 0 < r → R (scale r x) = scale r (R x)) :
    Motion w R := by
  have e : R = fun x => residual R x + x := funext fun _ => (sub_add_cancel ..).symm
  refine ⟨h.nonneg, sc, fun x hx => ?_, ?_⟩
  · rw [e]
    refine Hol.add ?_ .id
    intro a ha ma
    refine Cart.arc_iff.mpr fun i => ?_
    obtain ⟨d,-,ed⟩ := hr i
    have h' := h.hol_probe hx d
    rw [← ed] at h'
    exact h' ha ma
  · rw [e]
    refine LiftsOn.add (LiftsOn.coord_iff.mpr fun i => ?_) .id
    obtain ⟨d,-,ed⟩ := hr i
    rw [ed]
    exact h.lifts_probe d

variable [GenericTheory]

omit [TransferTheory] [FilterTheory] in
private theorem Joint.near (h : Joint w F)
    (hn : Neat familyBelt η (Function.uncurry F))
    (hr : ∀ i, UnitProbe F (fun x => coord (residual R x) i))
    (hm : Motion w R) :
    Near η R := by
  constructor
  · intro x hx
    have he := (abs_nonneg _).trans (hn.val hx)
    refine size_le_iff.mpr ⟨he, fun i => ?_⟩
    obtain ⟨d,hd,ed⟩ := hr i
    rw [probe_eq] at ed
    change |(fun y => coord (residual R y) i) x| ≤ _
    rw [ed]
    exact hn.first hx (dir_size hd)
  · intro x hx v
    have he := (abs_nonneg _).trans (hn.val hx)
    refine size_le_iff.mpr ⟨mul_nonneg he (size_nonneg v), fun i => ?_⟩
    let L : Space →ₗ[K] K := (LinearMap.proj i).comp coord.toLinearMap
    have hres : HolAt (residual R) x := (hm.holAt (belt_band hx)).sub .id
    change |L _| ≤ _
    rw [← hres.difZ_linear]
    obtain ⟨d,hd,ed⟩ := hr i
    change (fun y => L (residual R y)) = _ at ed
    rw [ed,probe_eq]
    exact hn.second hx ⟨_,h.hol _ (belt_band hx)⟩ (dir_size hd) v

variable [ElemTheory]

theorem Joint.srcMotion (h : Joint w F) : Motion w (srcMap F) :=
  h.motion (src_formula F) fun x hx _ hr => Prod.ext rfl
    (src_zoom (h.conic x.1) hx ((h.regular x.1).holAt_slit hx) hr)

theorem Joint.srcNear (h : Joint w F) (hn : Neat familyBelt η (Function.uncurry F)) :
    Near η (srcMap F) :=
  h.near hn (src_formula F) h.srcMotion

theorem Joint.srcSmall (h : Joint w F)
    (hs : Safe familyBelt (Function.uncurry F)) : Small w (srcMap F) :=
  ⟨h.srcMotion, h.srcNear hs.small⟩

theorem Joint.dstMotion (h : Joint w F) : Motion w (dstMap F) :=
  h.motion (dst_formula F) fun x hx _ hr => Prod.ext rfl
    (dst_zoom (h.conic x.1) hx ((h.regular x.1).holAt_slit hx) hr)

theorem Joint.dstNear (h : Joint w F) (hn : Neat familyBelt η (Function.uncurry F)) :
    Near η (dstMap F) :=
  h.near hn (dst_formula F) h.dstMotion

theorem Joint.dstSmall (h : Joint w F)
    (hs : Safe familyBelt (Function.uncurry F)) : Small w (dstMap F) :=
  ⟨h.dstMotion, h.dstNear hs.small⟩

/-- Sharp regularity for the time correction to the graph. -/
theorem Joint.time (h : Joint w F) (hs : Safe familyBelt (Function.uncurry F)) :
    Joint w (fun s => dt (F s)) where
  nonneg := h.nonneg
  conic s _ hz _ hr := dt_zoom (h.conic s) hz ((h.regular s).holAt_slit hz) hr
  hol _ hx := h.hol_probe hx (Pi.single 0 1,0)
  lifts := h.lifts_probe (Pi.single 0 1,0)
  paid s z hz := by
    let r := radius (s,z)
    have hp : 0 < r := radius_pos (x:=(s,z)) (to_region hz)
    have hp' : Price 0 r := (radius_exact (x:=(s,z)) hz).price
    have hb := level_belt (normal (x:=(s,z)) (to_region hz))
    have he : |dt (F s) (zoom r⁻¹ z)| ≤ 1 :=
      ((Neat.specialize hs.small s).first hb (dx_dir_size 0)).trans (by norm_num)
    have pr := hp'.mul (Price.one.of_abs_le (he.trans (le_abs_self _)))
    rw [dt_zoom (h.conic s) (band_subset_slit hz) ((h.regular s).holAt hz)
      (inv_pos.mpr hp), mul_inv_cancel_left₀ hp.ne', zero_add] at pr
    exact pr.mono (neg_nonpos.mpr h.nonneg)

/-! ## Inversion -/

variable [IntegrationTheory]

omit [TransferTheory] [FilterTheory] [ElemTheory] in
theorem srcI_left (h : Small w (srcMap F)) :
    Set.LeftInvOn (srcI F) (srcMap F) region := by
  intro x hx
  refine Prod.ext rfl (OpticK.nearInv_eq (x:=x.2) rfl ?_)
  intro z hsize he
  suffices hz : z ∈ slit by
    have e := congrArg Prod.snd (h.inj (x₁:=(x.1,z)) hz hx (Prod.ext rfl he))
    exact e
  let y := (srcMap F x).2
  have hm := (h.move h.toNear hx).2.2
  have hu : size (x.2 - y) ≤ 1/1000 * radius x := by
    rw [size_sub_comm, prod_le]
    refine ⟨?_, hm⟩
    change size (x.2.1 - x.2.1) ≤ _
    rw [sub_self, size_zero]
    exact mul_nonneg (by norm_num) (radius_pos hx).le
  intro hz
  have hd : size (z.2 - y.2) ≤ _ := (snd_le (z-y)).trans (hsize.trans hu)
  rw [hz,zero_sub,size_neg] at hd
  change radius (srcMap F x) ≤ _ at hd
  linarith [(h.compare hx).1, radius_pos hx]

omit [TransferTheory] [FilterTheory] [ElemTheory] in
theorem dstI_left (h : Small w (dstMap F)) :
    Set.LeftInvOn (dstI F) (dstMap F) region := by
  intro x hx
  refine Prod.ext rfl (OpticK.nearInv_eq (x:=x.2) rfl ?_)
  intro z _ he
  have ez := congrArg Prod.snd he
  change z.2 = x.2.2 at ez
  have hz : z.2 ≠ 0 := fun hn => hx (ez.symm.trans hn)
  have e := congrArg Prod.snd (h.inj (x₁:=(x.1,z)) hz hx (Prod.ext rfl he))
  exact e

theorem Works.fly (h : Works w P) : Joint w (fun s => (P s).target) := by
  have a := (h.mix.srcSmall h.safe).flight
  have b := h.mix.dstSmall h.safe
  exact (b.inverse (dstI_left b)).pull ((a.pull h.graph).add (h.mix.time h.safe))

/-- Valid, in proof mode here as opposed to using the abstract contract. -/
def Pilot (w : ℝ) (p : Plate K) := Valid w p

namespace Pilot
variable {m z : Pt K}

omit [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [GenericTheory]
    [IntegrationTheory] in
theorem valid (h : Pilot w p) : Valid w p := h

theorem regular (h : Pilot w p) : Regular w p.target :=
  h.valid.family.fly.regular 0

omit [IntegrationTheory] in
theorem srcSmall (h : Pilot w p) : Small w (srcMap (fun _ => p.S)) :=
  h.valid.family.mix.srcSmall h.valid.family.safe

omit [IntegrationTheory] in
theorem srcNear (h : Pilot w p) (hn : Neat belt η p.S) :
    Near η (srcMap (fun _ => p.S)) :=
  h.valid.family.mix.srcNear hn.extend

theorem srcInv (h : Pilot w p) : FlightMap w (srcI (fun _ => p.S)) :=
  h.srcSmall.inverse (srcI_left h.srcSmall)

theorem src_map (h : Pilot w p) : ShiftMap w (src p.S) :=
  h.srcSmall.flight.special 0

theorem ofSrc_map (h : Pilot w p) : ShiftMap w (ofSrc p.S) :=
  h.srcInv.special 0

theorem ofSrc_src (h : Pilot w p) (hm : m ∈ slit) : ofSrc p.S (src p.S m) = m := by
  have e := congrArg Prod.snd (srcI_left h.srcSmall (show (0,m) ∈ region from hm))
  exact e

theorem src_ofSrc (h : Pilot w p) (hz : z ∈ slit) : src p.S (ofSrc p.S z) = z := by
  have e := congrArg Prod.snd (h.srcSmall.right (srcI_left h.srcSmall) (show (0,z) ∈ region from hz))
  exact e

omit [IntegrationTheory] in
theorem dstSmall (h : Pilot w p) : Small w (dstMap (fun _ => p.S)) :=
  h.valid.family.mix.dstSmall h.valid.family.safe

omit [IntegrationTheory] in
theorem dstNear (h : Pilot w p) (hn : Neat belt η p.S) :
    Near η (dstMap (fun _ => p.S)) :=
  h.valid.family.mix.dstNear hn.extend

theorem dstInv (h : Pilot w p) : FlightMap w (dstI (fun _ => p.S)) :=
  h.dstSmall.inverse (dstI_left h.dstSmall)

theorem dst_map (h : Pilot w p) : ShiftMap w (dst p.S) :=
  h.dstSmall.flight.special 0

theorem ofDst_map (h : Pilot w p) : ShiftMap w (ofDst p.S) :=
  h.dstInv.special 0

theorem ofDst_dst (h : Pilot w p) (hm : m ∈ slit) : ofDst p.S (dst p.S m) = m := by
  have e := congrArg Prod.snd (dstI_left h.dstSmall (show (0,m) ∈ region from hm))
  exact e

theorem dst_ofDst (h : Pilot w p) (hz : z ∈ slit) : dst p.S (ofDst p.S z) = z := by
  have e := congrArg Prod.snd (h.dstSmall.right (dstI_left h.dstSmall) (show (0,z) ∈ region from hz))
  exact e

theorem pos_map (h : Pilot w p) : ShiftMap w p.pos :=
  (h.dstSmall.flight.comp h.srcInv).special 0

theorem back_map (h : Pilot w p) : ShiftMap w p.back :=
  (h.srcSmall.flight.comp h.dstInv).special 0

theorem pos_src (h : Pilot w p) (hm : m ∈ slit) : p.pos (src p.S m) = dst p.S m := by
  rw [pos,h.ofSrc_src hm]

theorem back_dst (h : Pilot w p) (hm : m ∈ slit) : p.back (dst p.S m) = src p.S m := by
  rw [back,h.ofDst_dst hm]

theorem target_dst (h : Pilot w p) (hm : m ∈ slit) :
    p.target (dst p.S m) = p.H (src p.S m) + dt p.S m := by
  rw [target,h.back_dst hm,h.ofDst_dst hm]

theorem pos_back (h : Pilot w p) (hz : z ∈ slit) : p.pos (p.back z) = z := by
  rw [back, h.pos_src (h.ofDst_map.slit_mem hz), h.dst_ofDst hz]

theorem back_pos (h : Pilot w p) (hz : z ∈ slit) : p.back (p.pos z) = z := by
  rw [pos, h.back_dst (h.ofSrc_map.slit_mem hz), h.src_ofSrc hz]

theorem ofDst_snd (h : Pilot w p) (hz : z ∈ slit) : (ofDst p.S z).2 = z.2 := by
  have e := congrArg Prod.snd (h.dst_ofDst hz)
  exact e

theorem pos_deriv (h : Pilot w p) (hl : 1/8 ≤ size z.2) (hu : size z.2 ≤ 8)
    (hn : Neat belt η p.S) (v) : size (difZ p.pos z v - v) ≤ 10^6 * η * size v :=
  h.srcSmall.relatePt (x:=(0,z)) h.dstSmall (h.srcNear hn)
    (h.dstNear hn) (srcI_left h.srcSmall) hl hu v

omit [IntegrationTheory] in
theorem nudge (h : Pilot w p) (hm : m ∈ slit) (hn : Neat belt η p.S) :
    Nudge (2*η) (src p.S m) (dst p.S m) ∧ Nudge (2*η) (dst p.S m) (src p.S m) := by
  have hx : (0,m) ∈ region := hm
  have ha : size ((dst p.S m).1 - (src p.S m).1) ≤ η :=
    (h.dstSmall.move (h.dstNear hn) hx).2.1
  have hb : size ((src p.S m).2 - (dst p.S m).2) ≤ η * size (dst p.S m).2 :=
    (h.srcSmall.move (h.srcNear hn) hx).2.2
  have he := (size_nonneg _).trans ha
  have hk : η ≤ 2 * η := by linarith
  have ht : (dst p.S m).1 0 = (src p.S m).1 0 := by simp [dst,src]
  refine ⟨⟨ht,ha.trans hk,?_⟩,
    ⟨ht.symm, by rw [size_sub_comm]; exact ha.trans hk,
      hb.trans (mul_le_mul_of_nonneg_right hk (size_nonneg _))⟩⟩
  rw [size_sub_comm, mul_comm 2, mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left (h.srcSmall.compare hx).1 he)

theorem pos_move (h : Pilot w p) (hz : z ∈ slit) (hn : Neat belt η p.S) :
    Nudge (2*η) z (p.pos z) := by
  have hu := (h.nudge (h.ofSrc_map.slit_mem hz) hn).1
  rw [h.src_ofSrc hz] at hu
  exact hu

theorem back_move (h : Pilot w p) (hz : z ∈ slit) (hn : Neat belt η p.S) :
    Nudge (2*η) z (p.back z) := by
  have hu := (h.nudge (h.ofDst_map.slit_mem hz) hn).2
  rw [h.dst_ofDst hz] at hu
  exact hu

/-! ## Equivariance and locality -/

theorem dst_elim (h : Pilot w p) {D : Pt K → Prop}
    (hd : ∀ m ∈ slit, D (dst p.S m)) : ∀ z ∈ slit, D z := by
  intro z hz
  rw [← h.dst_ofDst hz]
  exact hd _ (h.ofDst_map.slit_mem hz)

variable {w' : ℝ} {q : Plate K}

theorem equiv (h : Pilot w p) (k : Pilot w' q) {t θ} (l : Alike t θ p q) :
    Like t θ p.target q.target := by
  refine h.dst_elim fun m hm => ?_
  have hx := rigid_mem_slit t θ hm
  have ha := k.valid.mix.holAt_slit hx
  rw [h.target_dst hm, ← l.mix.dst hm ha, k.target_dst hx, l.mix.src hm ha,
    (l.mix.partials hm ha).1, l.graph _ (h.src_map.slit_mem hm)]

theorem still (h : Pilot w p) (hz : z ∈ slit) (he : ∀ᶠ x in nhdsZ z, p.S x = 0) :
    p.back z = z ∧ p.target z = p.H z := by
  have hd (v) : difZ p.S z v = 0 := (difZ_congr (g:=fun _ => 0) he v).trans (difZ_const ..)
  have es : src p.S z = z := by
    refine Prod.ext rfl ?_; funext i; simp [src,dx,hd]
  have et : dst p.S z = z := by
    refine Prod.ext ?_ rfl; funext i
    cases i using Fin.cases <;> simp [dst,dp,hd]
  have a := h.back_dst hz
  have b := h.target_dst hz
  rw [et,es] at a b
  rw [dt,hd,add_zero] at b
  exact ⟨a,b⟩

theorem local_eq (h : Pilot w p) (k : Pilot w' q) (hz : z ∈ slit)
    (he : ∀ᶠ x in nhdsZ (ofDst p.S z), p.S x = q.S x) :
    q.target z - p.target z = q.H (p.back z) - p.H (p.back z) := by
  let m := ofDst p.S z
  have hm : m ∈ slit := h.ofDst_map.slit_mem hz
  have hd : difZ p.S m = difZ q.S m := funext (difZ_congr he)
  have a : src p.S m = src q.S m := by unfold src dx; rw [hd]
  have b : dst p.S m = dst q.S m := by unfold dst dp; rw [hd]
  rw [← show dst p.S m = z from h.dst_ofDst hz, h.target_dst hm, h.back_dst hm, b,
    k.target_dst hm, a, dt, dt, hd, add_sub_add_right_eq_sub]

omit [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory] [ElemTheory] in
private theorem price_gap (hm : m ∈ band) (he : 2*w < e)
    (hf : Regular w f) (hp : Price (e-w) (z-m)) :
    Price (e-3*w) (f z - f m) := by
  have hz := mem_disc.mpr (hp.high (by linarith : w < e-w))
  have ha := (hf.hol m hm).price_sub_disc
    (fun y hy => hf.paid _ (disc_subset_band hm hf.nonneg hy)) hz (by simp : m ∈ disc w m) hp
  exact ha.mono (by linarith)

theorem local_price (h : Pilot w p) (k : Pilot w q) (hz : z ∈ band) (he : 2*w < e)
    (hp : ∀ x ∈ disc w (ofDst p.S z), Price e (q.S x - p.S x)) :
    Price (e-3*w) ((q.target z - p.target z) - (q.H (p.back z) - p.H (p.back z))) := by
  let m := ofDst p.S z
  have hm : m ∈ band := h.ofDst_map.band_mem hz
  have hs := band_subset_slit hm
  have hd (v : Pt K) (hv : size v ≤ 1) :
      Price (e-w) (difZ q.S m v - difZ p.S m v) := by
    have hr := ((k.valid.mix.hol m hm).sub (h.valid.mix.hol m hm)).price_difZ_disc hp
      (by simp : m ∈ disc w m) (price_of_size hv Price.one)
    rwa [add_zero, (k.valid.mix.holAt hm).difZ_sub (h.valid.mix.holAt hm)] at hr
  have hsrc : Price (e-w) (src q.S m - src p.S m) := by
    constructor
    · change Price _ (m.1 - m.1)
      rw [sub_self]; exact Price.zero
    · change Price _ ((m.2 + _) - (m.2 + _))
      rw [add_sub_add_left_eq_sub]
      exact fun i => hd _ (dx_dir_size i.succ)
  have hdst : Price (e-w) (dst q.S m - dst p.S m) := by
    constructor
    · change Price _ ((m.1 + _) - (m.1 + _))
      rw [add_sub_add_left_eq_sub]
      intro i
      cases i using Fin.cases
      · simp
      · rename_i i; simp only [Pi.sub_apply, Fin.cons_succ]
        exact hd _ (dp_dir_size i)
    · change Price _ (m.2 - m.2)
      rw [sub_self]; exact Price.zero
  have ha := price_gap (h.dst_map.band_mem hm) he k.regular hdst
  rw [k.target_dst hs] at ha
  have hb := price_gap (h.src_map.band_mem hm) he k.valid.graph hsrc
  have hc : Price (e-3*w) (dt q.S m - dt p.S m) :=
    (hd _ (dx_dir_size 0)).mono (by linarith [h.valid.nonneg])
  rw [← show dst p.S m = z from h.dst_ofDst (band_subset_slit hz),
    h.target_dst hs, h.back_dst hs]
  have ee :
      q.H (src q.S m) - q.H (src p.S m) + (dt q.S m - dt p.S m) -
        (q.H (src q.S m) + dt q.S m - q.target (dst p.S m)) =
      q.target (dst p.S m) - (p.H (src p.S m) + dt p.S m) -
        (q.H (src p.S m) - p.H (src p.S m)) := by abel
  rw [← ee]
  exact (hb.add hc).sub ha

/-! ## Rendering -/

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [TransferTheory]
    [FilterTheory] in
private theorem reads_dir {n} (i : Fin n) :
    Reads (Pi.single i 1 : Fin n → K) (Pi.single i 1) := by
  rw [reads_pi_iff]
  intro j
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same]
    exact Reads.one
  · simp only [Pi.single_eq_of_ne h]
    exact Reads.zero

theorem renders (h : Pilot w p) {r : Hy (Plate ℝ)} {s : Hy ℝ} {σ : K} {d : ℝ}
    (hp : Models p r) (hs : Reads σ s) (he : ExactPrice d σ) (hd : 0 < d) (hw : w ≤ d) :
    ModelsOn p.target (targetR s r) band := by
  have diff {y : Pt K} (hy : y ∈ band) {v} {b c : Hy (Pt ℝ)}
      (hb : Reads y b) (hc : Reads v c) :
      Reads (difZ p.S y v) (Render.difZ s r.S b c) :=
    (hp.mix.mono (disc_subset_band hy h.valid.nonneg)).render_difZ
      (h.valid.mix.hol y hy) hs he hd hw hb hc
  intro z hz a ha
  let m := ofDst p.S z
  have hx : m ∈ band := h.ofDst_map.band_mem hz
  have heq : dst p.S m = z := h.dst_ofDst (band_subset_slit hz)
  have ep : m.2 = z.2 := h.ofDst_snd (band_subset_slit hz)

  let f := loop (dstMap (fun _ => p.S)) (0,z)
  let g : Hy ((Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
    fun u => a.1 - Fin.cons 0 (dpR s r.S (u,a.2))
  have eq (u) : f u = z.1 - Fin.cons 0 (dp p.S (u,z.2)) := by
    simp [f,loop,Flight.residual,Flight.replace,dstMap,dst]
  have hf : f m.1 = m.1 := by
    rw [eq, ← ep, sub_eq_iff_eq_add]
    have e := congrArg Prod.fst heq.symm
    exact e
  have hg : ModelsOn f g Set.univ := by
    intro u _ b hb
    have pr : Reads (dp p.S (u,z.2)) (dpR s r.S (b,a.2)) :=
      fun i => by
        have hi := diff (y:=(u,z.2)) hz (hb.pair ha.snd)
          (Reads.zero.pair (reads_dir i))
        exact hi
    rw [eq]
    exact ha.fst.sub (Reads.zero.ktx pr)
  have mm := h.dstSmall.render_loop (show (0,z) ∈ region from band_subset_slit hz)
    hg ha.fst hf
  have hm : Reads m (ofDstR s r.S a) :=
    mm.pair (show Reads m.2 a.2 by rw [ep]; exact ha.snd)
  have dxm : Reads (dx p.S m) (dxR s r.S (ofDstR s r.S a)) :=
    fun i => by
      have hi := diff hx hm ((reads_dir i.succ).pair .zero)
      exact hi
  have hd := hp.graph (h.src_map.band_mem hx) (hm.fst.pair (hm.snd.add dxm))
  have hh := hd.add (diff hx hm ((reads_dir 0).pair .zero))
  exact hh

end Pilot
end

section
open ZoomCalc Ultra

/-! ## Suspension and action

We now use symplectic calculus to read the dynamics. The most direct
way is to put in the suppressed temporal covariable; then the generator
pulls back to an ordinary mixed generator for a canonical relation.
-/

section

variable [Zoom] [ArcTheory] {w : ℝ} {p : Plate K} {f : Fn K}
    {z m : Pt K} {u : Full K}

theorem ShiftMap.holAt_slit {Y : Pt K → Pt K} (h : ShiftMap w Y)
    (hz : z ∈ slit) : HolAt Y z := by
  obtain ⟨r,hr,hb⟩ := exists_zoom_mem_band hz
  have ha : HolAt Y (zoom r z) := ⟨_,h.hol hb⟩
  have hj (a) (x) : HolAt (zoom a) x := ⟨0,(hol_zoom _).mono (Set.subset_univ _)⟩
  refine ((hj r⁻¹ _).comp (ha.comp (hj r _))).congr ?_
  filter_upwards [eventually_slit hz] with x hx
  rw [h.zoom_eq hx hr, zoom_inv hr.ne']

theorem nearby_drop (hu : drop u ∈ slit) :
    ∀ᶠ v in nhdsZ u, drop v ∈ slit :=
  holAt_drop.contAtZ.tendsto.eventually (eventually_slit hu)

theorem generated_hang (h : HolAt f m) (τ : K) :
    OpticK.Generated (f ∘ drop)
      (hang (src f m) (τ + dt f m)) (hang (dst f m) τ) := by
  have ha : HolAt f (drop (hang m τ)) := by rwa [drop_hang]
  constructor
  · funext i
    rw [Pi.add_apply]
    change _ = _ + OpticK.dx (f ∘ drop) (hang m τ) i
    rw [OpticK.dx, dif_drop ha, drop_hang]
    cases i using Fin.cases
    · rw [hang_zero,hang_zero]; rfl
    · rw [hang_succ,hang_succ]; rfl
  · change m.1 + _ = m.1 + OpticK.dp (f ∘ drop) (hang m τ)
    congr 1
    funext i
    rw [OpticK.dp, dif_drop ha, drop_hang]
    cases i using Fin.cases
    · rw [drop_τ,difZ_dir_zero, Fin.cons_zero]
    · rw [drop_p, Fin.cons_succ]; rfl

variable [ElemTheory]

theorem Regular.euler_drop (h : Regular w f) (hu : drop u ∈ slit) :
    OpticK.EulerGerm 1 (f ∘ drop) u := by
  refine ⟨(h.holAt_slit hu).comp holAt_drop, ?_⟩
  filter_upwards [nearby_drop hu] with v hv
  rw [dif_drop (h.holAt_slit hv), one_smul]
  exact Conic.euler h.conic hv (h.holAt_slit hv)

/-- Reverse relation on extended phase space. -/
def rewind (p : Plate K) (u : Full K) : Full K :=
  hang (p.back (drop u)) (u.2 0 + (p.target (drop u) - p.H (p.back (drop u))))

omit [ArcTheory] [ElemTheory] in
theorem drop_rewind (p : Plate K) (u : Full K) :
    drop (rewind p u) = p.back (drop u) := drop_hang ..

omit [ArcTheory] [ElemTheory] in
theorem over_rewind (p : Plate K) :
    (fun u => over p.H (rewind p u)) = over p.target := by
  funext u
  rw [over,drop_rewind,rewind,hang_zero,over]
  abel

namespace Pilot

variable [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]

theorem generates (h : Pilot w p) (hu : drop u ∈ slit) :
    OpticK.Generated (p.S ∘ drop) (rewind p u) u := by
  have hm := h.ofDst_map.slit_mem hu
  have hg := generated_hang (h.valid.mix.holAt_slit hm) (u.2 0)
  rw [h.dst_ofDst hu,hang_drop] at hg
  rw [rewind,target,add_sub_cancel_left]
  exact hg

theorem rewind_hol (h : Pilot w p) (hu : drop u ∈ slit) :
    HolAt (rewind p) u := by
  have hb := h.back_map.holAt_slit hu
  exact ((hb.comp holAt_drop).pair ((HolAt.id.snd.apply 0).add (((h.regular.holAt_slit hu).sub
    ((h.valid.graph.holAt_slit (h.back_map.slit_mem hu)).comp hb)).comp holAt_drop))).linear hangLin

theorem liouville (h : Pilot w p) (hu : drop u ∈ slit) (v) :
    OpticK.liouville (rewind p u) (difZ (rewind p) u v) = OpticK.liouville u v := by
  simpa only [difZ_id] using
    OpticK.liouville_generated (h.rewind_hol hu) HolAt.id (h.valid.mix.euler_drop (u:=((rewind p u).1,u.2)) hu)
      ((nearby_drop hu).mono fun _ => h.generates) v

theorem canon (h : Pilot w p) (hu : drop u ∈ slit) :
    OpticK.HCanonAt (rewind p) u :=
  .of_liouville (h.rewind_hol hu) ((nearby_drop hu).mono fun _ => h.liouville)

theorem drop_rewind_dif (h : Pilot w p) (hu : drop u ∈ slit) (v) :
    drop (difZ (rewind p) u v) = difZ p.back (drop u) (drop v) := by
  have hg := ((h.rewind_hol hu).hasDifZ v).linear dropLin
  change HasDifZ (fun x => drop (rewind p x)) u v _ at hg
  simp_rw [drop_rewind] at hg
  exact hg.difZ.symm.trans ((hasDifZ_drop u v).comp (h.back_map.holAt_slit hu)).difZ

theorem drift_drop (h : Pilot w p) (hu : drop u ∈ slit) :
    difZ p.back (drop u) (charVec p.target (drop u)) =
      charVec p.H (p.back (drop u)) := by
  have ha : HolAt p.H (drop (rewind p u)) := by
    rw [drop_rewind]
    exact h.valid.graph.holAt_slit (h.back_map.slit_mem hu)
  have hx := congrArg drop ((h.canon hu).X_comp (holAt_over ha))
  rwa [over_rewind, h.drop_rewind_dif hu, drop_X_over (h.regular.holAt_slit hu),
    drop_X_over ha, drop_rewind] at hx

theorem drift_back (h : Pilot w p) (hz : z ∈ slit) :
    difZ p.back z (charVec p.target z) = charVec p.H (p.back z) := by
  simpa only [drop_hang] using h.drift_drop (u:=hang z 0) (by rwa [drop_hang])

theorem rate (h : Pilot w p) (hz : z ∈ slit) (hy : HolAt f (p.back z)) :
    drift p.target (f ∘ p.back) z = drift p.H f (p.back z) := by
  rw [drift,Function.comp_def, hy.difZ_comp (h.back_map.holAt_slit hz), h.drift_back hz, drift]

theorem dif_back_pos (h : Pilot w p) (hz : z ∈ slit) (v) :
    difZ p.back (p.pos z) (difZ p.pos z v) = v := by
  have hp := h.pos_map
  rw [← (h.back_map.holAt_slit (hp.slit_mem hz)).difZ_comp (hp.holAt_slit hz),
    difZ_congr (g:=fun y => y) ((eventually_slit hz).mono fun _ => h.back_pos), difZ_id]

omit [ArcTheory] [ElemTheory] [FilterTheory] [TransferTheory] [GenericTheory] [IntegrationTheory] in
theorem form (u v : Full K) :
    OpticK.liouville u v = action (drop u) (drop v) + u.2 0 * (drop v).1 0 := by
  rw [OpticK.liouville,dotProduct,Fin.sum_univ_succ,add_comm]
  rfl

theorem payment (h : Pilot w p) (hz : z ∈ slit) (v) :
    action (p.pos z) (difZ p.pos z v) =
      action z v + (p.target (p.pos z) - p.H z) * v.1 0 := by
  have hu : drop (hang (p.pos z) 0) ∈ slit := by
    rw [drop_hang]; exact h.pos_map.slit_mem hz
  have e := (h.liouville hu (hang (difZ p.pos z v) 0)).symm
  rw [form, form, drop_rewind, h.drop_rewind_dif hu, rewind] at e
  simpa only [hang_zero,drop_hang,h.back_pos hz,h.dif_back_pos hz,zero_mul,zero_add,add_zero] using e

/-! ## Contract -/

theorem read (h : Pilot w p) : Reading w p where
  src_map := h.src_map
  dst_map := h.dst_map
  ofSrc_map := h.ofSrc_map
  ofDst_map := h.ofDst_map
  pos_map := h.pos_map
  back_map := h.back_map
  src_ofSrc := h.src_ofSrc
  dst_ofDst := h.dst_ofDst
  ofSrc_src := h.ofSrc_src
  ofDst_dst := h.ofDst_dst
  pos_back := h.pos_back
  back_pos := h.back_pos
  pos_move := h.pos_move
  back_move := h.back_move
  ofDst_fst _ := rfl
  ofDst_snd := h.ofDst_snd
  pos_deriv_move _ := h.pos_deriv
  pos_action := h.payment
  regular := h.regular
  drift_back := h.drift_back
  drift := h.rate
  renders := h.renders
  equiv k l := h.equiv k l
  still := h.still
  local_eq := h.local_eq
  local_price := h.local_price

end Pilot
end

theorem readingTheory [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
    [ArcTheory] [ElemTheory] : Theory where
  reading h := Pilot.read h
  target h := h.fly
  valid h := h.single
  works h := h.family
  special_neat _ h := h.specialize
  neat_const _ h := h.extend
  neat_price := Neat.improve
  neat_zero := zero_neat _
  rigid_regular h t θ := h.rigid_comp (t:=t) (θ:=θ)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Plate.readingTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
