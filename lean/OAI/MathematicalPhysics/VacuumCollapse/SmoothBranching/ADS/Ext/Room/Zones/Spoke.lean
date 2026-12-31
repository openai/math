module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Radial chambers: common toolbox

Short strips run along radial segments. Here we develop:

* Sliding along a radius and the `pace` anisotropy.
* Test arcs for tangential motions on a sphere.
* A builder of the short strip hypotheses.
* A socket for the `Travel` conditions when moving a test arc along
  a chord.
* A radial shutter cutoff.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped D.Geo.Shore

open Ultra ZoomCalc

open Radial hiding Loc radius ray
open AxK
variable [Zoom]

section
/-! ## Radial identities -/

theorem ray_eq : ray = dr := by
  funext x
  simpa only [mul_zero] using! (ktx_smul (srad x)⁻¹ 0 (ksp x)).symm

theorem ray_time (x : Point) : ray x 0 = 0 := by rw [ray_eq]; rfl

theorem ray_ksp (x : Point) : ksp (ray x) = sdir x := by
  rw [ray_eq, dr, ksp_ktx]; rfl

variable {x y : Point} {p q : ℝ}

theorem dir_dot (hx : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  have sq : srad x ^ 2 = ksp x ⬝ᵥ ksp x :=
    K.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  rw [sdir, smul_dotProduct, dotProduct_smul, ← sq]
  simp only [smul_eq_mul]; field_simp

theorem radius_dir (hx : 0 < srad x) : srad x • sdir x = ksp x :=
  smul_inv_smul₀ hx.ne' _

/-- Radial displacement of an event, in contrast to `shifted` on pins. -/
def slid (x : Point) (d : K) : Point := x + d • ray x

theorem slid_time (x : Point) (d : K) : slid x d 0 = x 0 := by
  simp [slid, ray_time]

theorem slid_zero (x : Point) : slid x 0 = x := by simp [slid]
theorem shifted_zero (X : Pin) : shifted X 0 = X := Prod.ext rfl (slid_zero _)

structure StepTo (x : Point) (d : K) : Prop where
  src : 0 < srad x
  out : 0 < srad x + d

namespace StepTo
variable {d : K}

private theorem ksp_slid (h : StepTo x d) :
    ksp (slid x d) = (srad x + d) • sdir x := by
  rw [slid, ksp_add, ksp_smul, ray_ksp, add_smul, radius_dir h.src]

theorem rad (h : StepTo x d) : srad (slid x d) = srad x + d := by
  unfold srad at *
  rw [h.ksp_slid, smul_dotProduct, dotProduct_smul, dir_dot h.src]
  simpa only [smul_eq_mul, pow_two, mul_one] using! K.sqrt_sq h.out.le

theorem dir (h : StepTo x d) : sdir (slid x d) = sdir x := by
  rw [sdir, h.rad, h.ksp_slid, inv_smul_smul₀ h.out.ne']

theorem points (h : StepTo x d) : ray (slid x d) = ray x :=
  ktx_ext (by rw [ray_time, ray_time]) (by rw [ray_ksp, ray_ksp, h.dir])

theorem twice (h : StepTo x d) (d' : K) :
    slid (slid x d) d' = slid x (d+d') := by
  rw [slid, h.points, slid, slid, add_smul, add_assoc]

end StepTo

variable [AxK.Theory]

theorem round_pos (hx : Low 0 (srad x)) : 0 < srad x :=
  (srad_nonneg _).lt_of_ne hx.ne_zero.symm

theorem step_small {d} (hx : Low 0 (srad x)) (hd : High 0 d) : StepTo x d :=
  ⟨round_pos hx, by zprice +sign [round_pos hx, hx, hd]⟩

theorem rad_high (h : High p (y-x)) : High p (srad y - srad x) := by
  obtain ⟨_, hp, hu⟩ := h
  exact ⟨_, hp, price_srad_sub hu⟩

theorem dot_ray (hx : 0 < srad x) : ray x ⬝ᵥ ray x = 1 := by
  rw [ray_eq]; exact dr_dot_self hx

theorem price_ray (x : Point) : Price 0 (ray x) := by
  rw [ray_eq]; exact price_dr _

theorem hol_ray (hx : Low 0 (srad x)) : Hol ray (disc 0 x) := by
  rw [ray_eq]; exact hol_dr hx

theorem lift_ray : LiftsOn ray {x | 0 < srad x} := by
  rw [ray_eq]; exact ⟨_, model_dr⟩

variable [ArcTheory]

theorem ray_high (hx : Low 0 (srad x)) (hp : 0 ≤ p) (h : High p (y-x)) :
    High p (ray y - ray x) := by
  simpa only [zero_add, sub_zero] using
    (hol_ray hx).high_sub_disc (fun _ _ => price_ray _) (h.mono hp) mem_disc_self h

theorem arc_round {a : K → Point} (ha : Arc a)
    (hr : ∀ t ∈ delta, ExactPrice 0 (srad (a t))) :
    Arc (fun t => srad (a t)) ∧ Arc (fun t => ray (a t)) := by
  let g t := ktx 0 (ksp (a t))
  have hg : Arc g := (Arc.const 0).ktx ha.ksp
  have pg t (ht : t ∈ delta) : Price 0 (g t) :=
    Price.zero.ktx (price_srad_iff.mp (hr t ht).price)
  have mv : Set.MapsTo g delta (disc 0 (g 0)) :=
    fun _ ht => hg.high_sub pg ht High.zero
  have eq t : srad (g t) = srad (a t) := by simp only [g, srad, ksp_ktx]
  have h0 : Low 0 (srad (g 0)) := by rw [eq]; exact (hr 0 High.zero).low
  refine ⟨(hol_srad h0 hg mv).congr (fun _ _ => eq _), ?_⟩
  refine (hol_ray h0 hg mv).congr (fun t _ => ?_)
  change ray (g t) = ray (a t)
  simp only [ray_eq, dr, eq, show ksp (g t) = ksp (a t) from ksp_ktx _ _]

end

/-! ## Tangential test -/

theorem price_e (i : Fin 4) : Price 0 (Pi.single i 1 : Point) := by
  rw [price_pi_iff]
  intro j; rw [Pi.single_apply]; split; exact Price.one; exact Price.zero

theorem sphere_test [ArcTheory] [AxK.Theory] {x : Point} (hx : Low 0 (srad x))
    (i : Fin 4) {p : ℝ} (hp : 0 ≤ p) :
    ∃ a : K → Point, a 0 = x ∧ Arc a ∧
      (∀ t ∈ delta, High p (a t - x) ∧ srad (a t) = srad x) ∧
      HasDifZ a 0 1 (mon p •
        (Pi.single i 1 - (ray x ⬝ᵥ Pi.single i 1) • ray x)) := by
  let e : Point := Pi.single i 1
  let w := mon p • e
  let g (t : K) := x + t • w
  have g0 : g 0 = x := by simp [g]
  have near t (ht : t ∈ delta) : High p (g t - x) := by
    dsimp only [g, w, e]
    rw [add_sub_cancel_left]
    zprice [ht, price_e i]
  have mv : Set.MapsTo g delta (disc 0 x) := fun _ ht => (near _ ht).mono hp
  have ag : Arc g := (Arc.const x).add (Arc.id.smul (.const w))
  let d t := srad x - srad (g t)
  have d0 : d 0 = 0 := by unfold d; rw [g0, sub_self]
  have ad : Arc d := (Arc.const _).sub (hol_srad hx ag mv)
  refine ⟨fun t => slid (g t) (d t), by simp only [d0, g0, slid_zero],
    ag.add (ad.smul (hol_ray hx ag mv)), ?_, ?_⟩
  · intro t ht; dsimp only
    have h := rad_high (near t ht)
    have l : Low 0 (srad (g t)) := by zprice [h, hx, hp]
    have hd : High p (d t) := by simpa only [neg_sub] using h.neg
    constructor
    · rw [slid, add_sub_right_comm]
      zprice [hd, price_ray (g t), near t ht]
    · rw [(step_small l (hd.mono hp)).rad]
      exact add_sub_cancel _ _
  have dg : HasDifZ g 0 1 w := by
    simpa only [one_smul, smul_zero, zero_add, add_zero] using!
      (HasDifZ.const x).add ((HasDifZ.id (x := (0:K)) (v := 1)).smul (.const w))
  have r : HolAt srad (g 0) := g0.symm ▸ ⟨_, hol_srad hx⟩
  have rr : HolAt ray (g 0) := g0.symm ▸ ⟨_, hol_ray hx⟩
  have D := r.hasDifZ_comp dg
  rw [g0, difZ_srad (round_pos hx), ← ray_eq] at D
  have dd : HasDifZ d 0 1 (0 - ray x ⬝ᵥ w) := (HasDifZ.const _).sub D
  have out := dg.add (dd.smul (rr.hasDifZ_comp dg))
  simp only [d0, zero_smul, add_zero, g0, zero_sub, neg_smul, ← sub_eq_add_neg, w,
    dotProduct_smul, smul_assoc] at out
  rw [smul_sub]
  exact out

/-! ## Pace -/

omit [Zoom] in
theorem high_rev {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x y : A} {p : ℝ} (h : High p (y-x)) : High p (x-y) := by
  simpa only [neg_sub] using h.neg

omit [Zoom] in
theorem high_follow {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x y z : A} {p : ℝ} (h : High p (y-x)) (g : High p (z-y)) : High p (z-x) := by
  simpa only [sub_add_sub_cancel] using g.add h

theorem high_pin {x y : Point} {p : ℝ} (h : High p (y-x)) (v : K) :
    High p ((v, y) - (v, x)) := by
  change High p (v-v, y-x)
  rw [sub_self]; zprice [h]

theorem near_pin {x : Point} {p : ℝ} {S : Set Point} (v : K)
    (h : ∀ y : Pin, High p (y - (v, x)) → y.1 = v → y.2 ∈ S) : NearZ x S :=
  ⟨p, fun _ hy => h _ (high_pin hy v) rfl⟩

namespace Frame.pace
variable {f : Frame} {x y z : Pin} {p w : ℝ}

theorem refl (f : Frame) (x : Pin) : f.pace x x := by
  simp only [pace, stride, sub_self, zero_div]; exact ⟨High.zero, High.zero⟩

theorem symm (h : f.pace x y) : f.pace y x := by
  refine ⟨high_rev h.1, ?_⟩
  simpa only [stride, ← neg_div, neg_sub] using h.2.neg

theorem trans (h : f.pace x y) (g : f.pace y z) : f.pace x z := by
  refine ⟨high_follow h.1 g.1, ?_⟩
  simpa only [stride, ← add_div, sub_add_sub_cancel] using g.2.add h.2

theorem pin {x y : Point} (v : K) (h : High f.T (y-x))
    (hr : High f.T ((srad y - srad x) / f.σ)) : f.pace (v, x) (v, y) :=
  ⟨high_pin h v, hr⟩

theorem repin {x y : Point} {v : K} (h : f.pace (v, x) (v, y)) (w : K) :
    f.pace (w, x) (w, y) := pin w h.1.snd h.2

theorem fine [AxK.Theory] (hp : 0 ≤ p) (hl : Low p f.σ)
    (le : f.T + p ≤ w) (h : High w (y-x)) : f.pace x y := by
  refine ⟨h.mono (by linarith), ?_⟩
  change High f.T ((srad y.2 - srad x.2) / f.σ)
  zprice [rad_high (show High w (y.2 - x.2) from h.snd), hl, le]

end Frame.pace

/-- Follow a radial displacement in broad pace. -/
theorem pace_slide [AxK.Theory] [ArcTheory]
    {f : Frame} (ht : 0 ≤ f.T) {x y : Pin}
    (hx : Low 0 (srad x.2)) (h : f.pace x y)
    {d d' : K} (hd : Price 0 d)
    (step : StepTo x.2 d) (step' : StepTo y.2 d')
    (h1 : High f.T (d'-d)) (h2 : High f.T ((d'-d)/f.σ)) :
    f.pace (shifted x d) (shifted y d') := by
  constructor
  · change High f.T (y.1-x.1, slid y.2 d' - slid x.2 d)
    have hf : High f.T (y.1 - x.1) := h.1.fst
    have hs : High f.T (y.2 - x.2) := h.1.snd
    rw [show slid y.2 d' - slid x.2 d =
          y.2-x.2 + ((d'-d) • ray y.2 + d • (ray y.2 - ray x.2)) by
        rw [slid, slid, sub_smul, smul_sub]; abel]
    zprice [hf, hs, h1, hd, price_ray y.2, ray_high hx ht hs]
  · change High f.T ((srad (slid y.2 d') - srad (slid x.2 d)) / f.σ)
    rw [step'.rad, step.rad, add_sub_add_comm, add_div]
    exact h.2.add h2

/-- Thick equivalence classes (on a set). -/
structure Pack (S : Set Pin) (P : Pin → Pin → Prop) (w : ℝ) : Prop where
  stay : ∀ {x y}, x ∈ S → P x y → y ∈ S
  symm : ∀ {x y}, x ∈ S → P x y → P y x
  trans : ∀ {x y z}, x ∈ S → P x y → P y z → P x z
  fine : ∀ {x y}, x ∈ S → High w (y-x) → P x y

namespace Pack
variable {S : Set Pin} {P : Pin → Pin → Prop} {w : ℝ} (h : Pack S P w)
include h

theorem stable {x} (hx : x ∈ S) : disc w x ⊆ S :=
  fun _ hy => h.stay hx (h.fine hx hy)

theorem stays {a} (ha : a ∈ travels S P) : Set.MapsTo a delta S :=
  fun t ht => h.stay ha.2.1 (ha.2.2 t ht)

theorem cell {x} (hx : x ∈ S) {a : K → Pin} (ha : Arc a)
    (hp : ∀ t ∈ delta, P x (a t)) : a ∈ travels S P :=
  have h0 := hp 0 High.zero
  ⟨ha, h.stay hx h0, fun t ht =>
    h.trans (h.stay hx h0) (h.symm hx h0) (hp t ht)⟩

theorem broad {x} (hx : x ∈ S) {a : K → Pin} (ha : Arc a)
    (hm : Set.MapsTo a delta (disc w x)) : a ∈ travels S P :=
  h.cell hx ha fun _ ht => h.fine hx (hm ht)

theorem test : Test (travels S P) where
  arc _ ha := ha.1
  fat _ ha := by
    refine ⟨w, fun b hb => h.cell ha.2.1 (ha.1.add (Arc.const b)) ?_⟩
    intro t ht
    exact h.trans ha.2.1 (ha.2.2 t ht)
      (h.fine (h.stays ha ht) (by rwa [add_sub_cancel_left]))

end Pack

/-! ## Short radial strip builder -/

abbrev spanZ : Set K := Set.Icc 0 1

theorem span_zero : (0 : K) ∈ spanZ := ⟨le_rfl, zero_le_one⟩
theorem span_one : (1 : K) ∈ spanZ := ⟨zero_le_one, le_rfl⟩

theorem span_price {t : K} (ht : t ∈ spanZ) : Price 0 t := by
  zprice +sign [ht.1, ht.2]

theorem span_sub {t : K} (ht : t ∈ spanZ) : 1-t ∈ spanZ :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem dif_back (d t : K) :
    HasDifZ (fun t => (1-t)*d) t 1 (-d) := by
  simpa using
    ((HasDifZ.const 1).sub (HasDifZ.id (x := t) (v := 1))).mul (.const d)

theorem lifts_back (d : K) :
    LiftsOn (fun t => (1-t)*d) spanZ :=
  ((LiftsOn.const _).sub .id).mul (.const d)

/-- Duties on a strip with boxes around each point. -/
structure Rib (s : Strip) (U : Point → Set Point) : Prop where
  n : s.n = ray
  rate : ∀ x, s.rate x = s.base
  base : 0 ≤ s.base
  fee : 0 < s.fee
  len : s.base + 100000 * s.fee ≤ s.len
  inlet : s.inlet ⊆ s.zone
  round : ∀ x ∈ s.zone, ExactPrice 0 (srad x)
  chord : ∀ x ∈ s.zone, ∃ r : K, Price s.len r ∧ slid x r ∈ s.inlet ∧
    ∀ t ∈ spanZ, slid x (t*r) ∈ s.zone
  boxes : s.boxes = U '' s.zone
  stay : ∀ x ∈ s.zone, U x ⊆ s.zone
  stable : ∀ x ∈ s.zone, ∀ y ∈ U x, disc s.width y ⊆ U x

structure Rib.More (s : Strip) (U : Point → Set Point) : Prop where
  hol : ∀ x ∈ s.zone, Hol s.c (U x)
  lift : LiftsOn s.c s.zone
  dot : ∀ x ∈ s.zone, s.c x ⬝ᵥ ray x = 1
  pay : ∀ x ∈ s.zone, Price 0 (s.c x)
  dn : ∀ x ∈ s.zone, Price (-s.base) (difZ s.c x (ray x))
  test : ∀ x ∈ s.zone, ∀ i : Fin 4,
    ∃ a : K → Point, a 0 = x ∧ Arc a ∧ Set.MapsTo a delta (U x) ∧
      HasDifZ a 0 1 (mon s.base • s.tangent x (Pi.single i 1))

namespace Rib
variable [ArcTheory] [AxK.Theory]
variable {s : Strip} {U : Point → Set Point} (h : Rib s U)
include h

private theorem hol (x) (hx : x ∈ s.zone) : Hol ray (U x) :=
  fun _ ha hm => (arc_round ha fun _ ht => h.round _ (h.stay x hx (hm ht))).2

omit [ArcTheory] in
private theorem lifts : LiftsOn ray s.zone :=
  lift_ray.mono fun _ hx => round_pos (h.round _ hx).low

private theorem dn : s.Pays (-s.base) (EE.Spot.dv ray) := by
  intro x hx
  apply price_pi_iff.mpr; intro i
  apply price_pi_iff.mpr; intro j
  have hy : Hol (fun y => ray y j) (disc 0 x) :=
    fun _ ha hm => (hol_ray (h.round _ hx).low ha hm).apply j
  exact (hy.price_difZ_disc (fun _ _ => (price_ray _).apply j)
    mem_disc_self (price_e i)).mono (by linarith [h.base])

theorem short (m : More s U) : s.Short where
  fee := h.fee
  base := h.base
  len := h.len
  inlet := h.inlet
  boxes := by rw [h.boxes]; exact Set.forall_mem_image.mpr h.stay
  stable := by rw [h.boxes]; exact Set.forall_mem_image.mpr h.stable
  n := by
    rw [h.n]
    exact ⟨by rw [h.boxes]; exact Set.forall_mem_image.mpr h.hol, h.lifts,
      0, fun _ _ => price_ray _⟩
  c := ⟨by rw [h.boxes]; exact Set.forall_mem_image.mpr m.hol, m.lift, 0, m.pay⟩
  normed := by rw [h.n]; exact m.dot
  pay_n := by rw [h.n]; exact fun _ _ => (price_ray _).mono (neg_nonpos.mpr h.fee.le)
  pay_c _ hx := (m.pay _ hx).mono (neg_nonpos.mpr h.fee.le)
  pay_dn := by rw [h.n]; exact h.dn
  pay_Nc x hx := by rw [Strip.N, h.n]; exact m.dn x hx
  test x hx i := by
    obtain ⟨a, ha⟩ := m.test x hx i
    rw [h.boxes, h.rate]
    exact ⟨U x, ⟨x, hx, rfl⟩, a, mon s.base, by zprice [], ha⟩
  path x hx := by
    obtain ⟨d, pd, b, c⟩ := h.chord x hx
    refine ⟨fun t => slid x ((1-t)*d), fun _ => -d,
      (LiftsOn.const _).add ((lifts_back d).smul (.const _)), .const _,
      by simpa only [sub_zero, one_mul], by simp [slid_zero],
      fun _ ht => c _ (span_sub ht), ?_, ?_⟩
    · intro t ht; dsimp only
      have l : 0 < s.len := by linarith [h.base, h.fee, h.len]
      have pt := span_price (span_sub (Set.Ioo_subset_Icc_self ht))
      have small : High 0 ((1-t)*d) := by zprice [pt, pd, l]
      rw [h.n, (step_small (h.round x hx).low small).points]
      simpa only [smul_zero, add_zero, zero_add] using!
        (HasDifZ.const x).add ((dif_back d t).smul (.const (ray x)))
    · intro t ht
      rw [h.rate, max_eq_left h.len]; exact pd.neg

theorem simple (eq : s.c = ray) (fits :
    ∀ x ∈ s.zone, ∀ y, High s.base (y-x) → srad y = srad x → y ∈ U x) : s.Short := by
  apply h.short
  constructor
  · rw [eq]; exact h.hol
  · rw [eq]; exact h.lifts
  · rw [eq]; exact fun _ hx => dot_ray (round_pos (h.round _ hx).low)
  · rw [eq]; exact fun _ _ => price_ray _
  · rw [eq]; intro x hx
    exact ((hol_ray (h.round x hx).low).price_difZ_disc (fun _ _ => price_ray _)
      mem_disc_self (price_ray x)).mono (by linarith [h.base])
  · intro x hx i
    obtain ⟨a, e, ha, d, g⟩ := sphere_test (h.round x hx).low i h.base
    unfold Strip.tangent
    rw [eq, h.n]
    exact ⟨a, e, ha, fun _ ht => fits x hx _ (d _ ht).1 (d _ ht).2, g⟩

end Rib

/-! ## Travel -/

theorem reach_chord {upper : Bool} {p : Pattern K Pin} {P : Roger} {a : K → Pin}
    (r : K → K)
    (belt : ∀ b ∈ P, ∀ u ∈ delta, Belt (b u))
    (put : Arc (fun u => p.put (a u)))
    (ar : Arc r) (high : ∀ u ∈ delta, High 0 (r u))
    (path : ∀ t ∈ spanZ,
      (fun u => shifted (a u) (t*r u)) ∈ P ∧
      Arc (fun u => p.take (shifted (a u) (t*r u))))
    (clear : ∀ u ∈ delta, cleared upper p (shifted (a u) (r u))) :
    reach upper p P a := by
  right
  have ha : a ∈ P := by simpa only [zero_mul, shifted_zero] using (path 0 span_zero).1
  refine ⟨belt a ha, put, fun u t => (1-t)*r u, fun u _ => -r u, ?_⟩
  exact {
    lifts := fun _ _ => lifts_back _
    liftsVel := fun _ _ => .const _
    velocity := fun _ _ _ _ => dif_back _ _
    start := fun u hu => by simpa only [sub_zero, one_mul] using clear u hu
    stop := fun _ _ => by simp
    belt := fun _ ht => belt _ (path _ (span_sub ht)).1
    test := fun _ ht => .inl (path _ (span_sub ht)).1
    forward := fun u hu t ht => by
      zprice +sign [span_price (span_sub ht), high u hu]
    arc := fun _ _ => (Arc.const _).mul ar
    arcVel := fun _ _ => ar.neg
    arcTake := fun _ ht => (path _ (span_sub ht)).2 }

/-! ## Shutter -/

theorem support_broad {A R : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    [Arcs A] [Reps A R]
    {f : A → K} {w : ℝ} (l : Lifts f)
    (h : ∀ x, f x ≠ 0 → Hol f (disc w x)) : UniformZ w f := by
  refine ⟨l, fun x a ha hm => ?_⟩
  by_cases z : ∀ t ∈ delta, f (a t) = 0
  · exact (Arc.const 0).congr fun _ ht => (z _ ht).symm
  push Not at z
  obtain ⟨t, ht, hv⟩ := z
  exact h _ hv ha (fun _ hu => high_follow (high_rev (hm ht)) (hm hu))

theorem price_mul {x y : K} (hx : Price 0 x) (hy : Price 0 y) :
    Price 0 (x*y) := (hx.mul hy).mono (by rw [add_zero])

theorem transition [ElemTheory] {f : K → K} (a : Arc f)
    (h : ∀ t ∈ delta, Price 0 (f t)) :
    Arc (fun t => K.smoothTransition (f t)) :=
  a.smoothTransition fun _ ht => (h _ ht).sub (h _ High.zero)

theorem st_pos {x : K} (h : K.smoothTransition x ≠ 0) : 0 < x :=
  lt_of_not_ge fun hx => h (K.smoothTransition.zero_of_nonpos hx)

theorem price_shutter (x : Point) : Price 0 (shutter x) :=
  price_mul (.smoothTransition _) (.smoothTransition _)

theorem shutter_one {x : Point} (h : |srad x - 3| ≤ 0.30) : shutter x = 1 := by
  change |radius x - 3| ≤ 0.30 at h
  rw [shutter, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
  all_goals kshore [h]

theorem shutter_supp {x : Point} (h : shutter x ≠ 0) :
    2.64 < srad x ∧ srad x < 3.36 := by
  change 2.64 < radius x ∧ radius x < 3.36
  unfold shutter at h
  obtain ⟨l, r⟩ := mul_ne_zero_iff.mp h
  kshore [st_pos l, st_pos r]

theorem shutter_belt {x : Pin} (h : shutter x.2 ≠ 0) : Belt x := by
  change 2.6 ≤ srad x.2 ∧ srad x.2 ≤ 3.4
  kshore [shutter_supp h]

theorem round_bounds {x : Point} (l : 2 ≤ srad x) (r : srad x ≤ 4) :
    ExactPrice 0 (srad x) := by zprice +sign [l, r]

theorem model_shutter [AxK.Theory] :
    ModelsOn shutter (fun [UIdx] => shutterR) Set.univ := by
  have c : Reads (2.64 : K) (fun [UIdx] => (2.64 : ℝ)) := by
    rw [show (2.64 : K) = K.real 2.64 by kshore []]; exact Reads.real _
  have d : Reads (3.36 : K) (fun [UIdx] => (3.36 : ℝ)) := by
    rw [show (3.36 : K) = K.real 3.36 by kshore []]; exact Reads.real _
  intro x hx y hy
  have r := model_srad hx hy
  exact ((Reads.ofNat 20).mul (r.sub c)).smoothTransition.mul
    ((Reads.ofNat 20).mul (d.sub r)).smoothTransition

theorem arc_shutter [ArcTheory] [ElemTheory] [AxK.Theory] {a : K → Point} (ha : Arc a)
    (hr : ∀ t ∈ delta, ExactPrice 0 (srad (a t))) :
    Arc (fun t => shutter (a t)) := by
  have r : Arc (fun t => radius (a t)) := (arc_round ha hr).1
  change ∀ t ∈ delta, ExactPrice 0 (radius (a t)) at hr
  refine (transition ((Arc.const _).mul (r.sub (.const _))) ?_).mul
    (transition ((Arc.const _).mul ((Arc.const _).sub r)) ?_)
  all_goals intro t ht; zprice [hr t ht]

theorem round_disc [AxK.Theory] {x y : Point} (hx : ExactPrice 0 (srad x))
    (h : High 0 (y-x)) : ExactPrice 0 (srad y) := by zprice [rad_high h, hx]

theorem shutter_broad [ArcTheory] [ElemTheory] [AxK.Theory] : UniformZ 0 shutter := by
  refine support_broad ⟨_, model_shutter⟩ (fun x hx a ha hm => ?_)
  have h := shutter_supp hx
  have r : ExactPrice 0 (srad x) := round_bounds (by kshore [h]) (by kshore [h])
  exact arc_shutter ha fun _ ht => round_disc r (hm ht)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
