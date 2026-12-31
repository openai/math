module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh.WBaseDetuneRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Taylor

/-!
# Variational identities in the lab

## Ledger: Energy on truncated shells

* `Trunc.rate_naked`: first variation of the Einstein-Hilbert integral
  `naked`, with the raw boundary term (`corner`).
* `ward_shell`: applying this to a phase velocity, the energy is constant.
  Thus `pay` (residual bulk work) is determined by the two corners. Going
  along the path g+th, these corners stay unchanged under `Rim`; taking
  two derivatives at a vacuum with linearized vacuum variation gives the
  quadratic identity.
* `Port` is a good surface; `Port.rate_counter` and `Basin.rate_action`
  include GHY and (on one surface) the area counterterm. Variation of
  `action` is `work` (bulk and inner) minus `charge` (outer).
* `Basin.phase`: specializing again to a phase velocity, when neutral at
  the inner surface, `charge = pay`.
* `Port.twist`, from Codazzi: `charge` for velocity of a helical rigid
  motion is the outer flux `skin r torque`.

No passage to infinity in this part.

## Bill: The wall term

Completes `DetuneTheory`.

* `Cut.charge_bill`, `bill_cf`: in a radial collar the charge in the
  action variation (outer momentum and area contribution, negated)
  equals `y⁻² * bill`. Its finite part is `amount`, the pairing of
  momentum with drive variation, times the normalization.
* `Farm`, `Run` finite parts on metrics and affine variations. Cleanliness
  lets us read the selfsame finite-part identities on the full shell
  even for the bulk residual work; we don't assume it holds along the path.
* `Run.green`: antisymmetrize two variations of the action; take finite
  parts; this leaves us with work on one side and a curl of the amount on
  the other side.
* Ward: for variations by symmetries, the amount equals `owing`, writing
  the pair with the symmetry acting on momentum rather than drive. It
  vanishes (torque case) or equals the bulk work under natural conditions
  at fixed wall or screen. Linearization at fixed momentum (`Freeze`)
  makes just the same calculation, taking finite part of a *derivative*.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZPatch

/-! ## Part: Ledger -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

variable {R r : K} {x : KV 4} {g h : LabTen} {k : K → LabTen} {t : K}

namespace Rate
variable {F : K → FG.Disk K K} {H : FG.Disk K K}
open WAction WAction.Raw

def rev {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (P : EE.Rel A B) : EE.Rel B A where
  r p b a := P.r p a b
  mono := P.mono
  add := P.add
  mul := P.mul
  neg := P.neg
  zero := P.zero
  one := P.one
  half := P.half

open Ext.EE.Spot (lagr linLagr vol)

theorem energy (p : Rate F t x H) (d : (F t x).det ≠ 0) (Λ : K) :
    HasDifZ (fun s => lagr Λ (vol (F s)) (F s) x) t 1 (linLagr Λ (vol (F t)) (F t) H x) := by
  suffices (rev (dotRel t)).r 0
      (EE.duo (lagr Λ (vol (F t)) (F t) x) (linLagr Λ (vol (F t)) (F t) H x))
      (fun s => lagr Λ (vol (F s)) (F s) x) by
    rw [← show Cal.dot (fun s => lagr Λ (vol (F s)) (F s) x) t =
        linLagr Λ (vol (F t)) (F t) H x from congrArg TrivSqZeroExt.snd this.2, Cal.dot_zoom]
    exact (Cal.niceAt_zoom.mp this.1).hasDifZ _
  have m := moves_vol p.joint d
  have j := dotRel_jet p.joint
  rw [p.vel_same.jet.eq] at j
  unfold lagr linLagr
  rw [← EE.lagr_duo]
  refine (rev (dotRel t)).lagr_pi (p := 0) (dotRel_const Λ t) ?_ ?_ j.2 j.3
  · rw [← dvol_eq,← p.vel_same.eq]
    · exact (m.rel kZ).3
    · exact (mem_of_mem_nhdsZ p.sym).inv
  · rw [← p.vel_same.eq]
    exact (m.rel kZ).2

end Rate

open Ext.EE.Spot (vol)
variable {X T : Type} [Reps X T] [Arcs X] [KClose X] [KModel X] {z : X} {F : X → LabTen}

/-- The physical metric (or variation), in the standing phase at (θ,x). -/
def gaze (ν : Phase) (g : LabTen) (θ : Phase) (x : KV 4) :=
  stamp ν (phys g) (θ - x 0 • ν)

theorem gaze_here (ν g θ x) : gaze ν g θ x x = phys g θ x := by
  rw [gaze, stamp_apply, sub_add_cancel]

theorem gaze_roam (ν b g t θ x) : gaze ν (roam b g t) θ x = gaze ν g (θ + t • b) x := by
  funext y
  simp [gaze, stamp_apply, phys, roam, sub_eq_add_neg, add_right_comm]

abbrev shadow {A : Type} (ν : Phase) (f : TField A) := unstamp ν f

theorem leak_shadow (ν : Phase) (j : Job) (θ x) :
    leak ν (shadow ν j) θ x = WAction.Skin.divergence (j (θ - x 0 • ν)) x := by
  simp only [leak, stamped_apply, shadow, stamp_unstamp]

theorem outward_eq : outward = FG.dr := by funext y; rw [outward, normal_dr, neg_neg]

def cost (ν : Phase) (g : LabTen) (θ : Phase) (x : KV 4) :=
  EE.Spot.lagr (-3) (vol (gaze ν g θ x)) (gaze ν g θ x) x

def naked (ν : Phase) (R r : K) (g : LabTen) := bulk R r (cost ν g)

def coin (ν : Phase) (g h : LabTen) (θ : Phase) (x : KV 4) :=
  EE.pair (res ν g θ x) (h θ x)

def pay (ν : Phase) (R r : K) (g h : LabTen) := bulk R r (coin ν g h)

def changeCoin (ν : Phase) (g h j : LabTen) (θ : Phase) (x : KV 4) :=
  EE.pair (linRes ν g h θ x) (j θ x)

def dPay (ν : Phase) (R r : K) (g h j : LabTen) := bulk R r (changeCoin ν g h j)

def trail (ν : Phase) (g h : LabTen) : Job :=
  shadow ν fun θ =>
    EE.Spot.boundary (vol (stamp ν (phys g) θ)) (stamp ν (phys g) θ) (stamp ν (phys h) θ)

abbrev Normal := KV 4 → KV 4

def corner (ν : Phase) (r : K) (ξ : Normal) (g h : LabTen) :=
  skin r fun θ x => ξ x ⬝ᵥ trail ν g h θ x

theorem Layer.fixed (p : Layer R r g) (t : K) :
    Pack (fun _ => g) {t} (plate R r) := by
  zpatch [p.patch]
  exact fun _ h => h.2

structure Trunc (R r : K) : Prop where
  inner : 0 ≤ R
  le : R ≤ r
  lt : r < 1

namespace Trunc

variable (d : Trunc R r)
include d

theorem sep (hx : x ∈ shell R r) : kZ x ≠ 0 := (inside d.lt hx).ne'
theorem outer : 0 ≤ r := d.inner.trans d.le

theorem metric (p : Anchor R r g) (ν θ) (hx : x ∈ shell R r) :
    EE.Spot.IsMetricAt (gaze ν g θ x) x :=
  p.region_metric ν _ hx (d.sep hx)

theorem patch_cost (p : Pack F {z} (plate R r)) (q : Anchor R r (F z)) (ν) :
    Pack (fun s => cost ν (F s)) {z} (plate R r) := by
  zpatch [p] unfolding [cost, gaze]
  all_goals rintro ⟨_,_,_⟩ ⟨rfl,_,hx⟩
  · exact d.sep hx
  · exact ⟨rfl,trivial,hx⟩
  · exact (d.metric q ν _ hx).det_ne

theorem patch_naked (p : Pack F {z} (plate R r)) (q : Anchor R r (F z)) (ν) :
    PatchZ (fun s => naked ν R r (F s)) {z} :=
  patchBulk d.inner d.le (d.patch_cost p q ν)

theorem roam_naked (p : Anchor R r g) (ν b t) :
    naked ν R r (roam b g t) = naked ν R r g := by
  have per : PerT (cost ν g) (shell R r) := perT_of_step fun a s e θ x hx => by
    have h : Slide _ _ (gaze ν g (θ+a) (x + ktx s 0)) (gaze ν g θ x) :=
      (p.lap e ν θ hx).phys.slide
    unfold cost EE.Spot.lagr
    rw [h.vol.eq,h.dm.eq,h.ddm.eq,h.eq]
  rw [naked, show cost ν (roam b g t) = fun θ => cost ν g (θ + t • b) from by
    funext θ x; rw [cost, cost, gaze_roam]]
  exact bulk_phase (f := cost ν g) d.inner d.le
    ((d.patch_cost (F := fun _ => g) (p.fixed 0) p ν).right
      (x := 0) (fun _ h => ⟨rfl,h⟩)) per.phase _

theorem trail_current (p : Anchor R r g) (q : Layer R r h) (ν) :
    Current (trail ν g h) (shell R r) := by
  constructor
  · refine perT_of_step fun a s e θ x hx => ?_
    have u := (p.lap e ν θ hx).phys.slide
    exact (u.boundary u.vol (q.lap e ν θ hx).phys.slide).eq
  · zpatch [p.patch,q.patch] unfolding [trail,shadow]
    · exact fun _ hx => d.sep hx.2
    · exact fun _ hx => ⟨trivial,hx.2⟩
    all_goals exact fun _ hx => (d.metric p ν _ hx.2).det_ne

theorem sym (p : Layer R r h) (ν θ) (hx : x ∈ shell R r) :
    WAction.SymAt (gaze ν h θ x) x :=
  (p.stamp_sym ν _ hx).phys Rate.z_nice (d.sep hx)

variable [EE.Theory] [WAction.Theory]

theorem density (p : Anchor R r g) (ν θ) (hx : x ∈ shell R r) :
    res ν g θ x = (kZ x ^ 2)⁻¹ •
      EE.Spot.density (-3) (vol (gaze ν g θ x)) (gaze ν g θ x) x := by
  rw [res_off (d.sep hx), gaze, stamp_phys, WAction.vol_phys (by simp), S, stamped_apply,
    (WAction.Theory.interior (by simp) Rate.z_nice (p.stamp_metric ν _ hx)
      (d.sep hx)).phys_S, smul_smul]
  congr 1
  field_simp [d.sep hx]

theorem rate_cost (p : Stroke R r k t h) (q : Anchor R r (k t)) (ν θ) (hx : x ∈ shell R r) :
    HasDifZ (fun s => cost ν (k s) θ x) t 1
      (coin ν (k t) h θ x + leak ν (trail ν (k t) h) θ x) := by
  have v : Rate (fun s => gaze ν (k s) θ x) t x (gaze ν h θ x) :=
    (p.stamp_rate ν _ hx).physical (d.sep hx)
  have m := d.metric q ν θ hx
  have b := d.sym p.velocity ν θ hx
  have a := v.energy m.det_ne (-3)
  rw [m.first_variation (-3) m.isVolumeAt ⟨b.1,b.2⟩, gaze_here] at a
  rw [trail, leak_shadow, coin, d.density q ν θ hx, pair_scale_l, ← pair_scale_r]
  exact a

theorem rate_naked (p : Stroke R r k t h) (q : Anchor R r (k t)) (ν) :
    HasDifZ (fun s => naked ν R r (k s)) t 1
      (pay ν R r (k t) h + (corner ν r FG.dr (k t) h + corner ν R conormal (k t) h)) := by
  rw [corner, corner, ← outward_eq]
  have n (j : Job) : skin R (fun θ x => conormal x ⬝ᵥ j θ x) =
      -skin R (fun θ x => outward x ⬝ᵥ j θ x) := by
    rw [← neg_one_mul, ← skin_scale]
    simp [outward]
  rw [n, ← sub_eq_add_neg, ← (d.trail_current q p.velocity ν).stokes d.inner d.le, pay,
    ← bulk_add]
  exact difBulk d.inner d.le (d.patch_cost p.patch q ν) (fun θ _ => d.rate_cost p q ν θ)

theorem zero_phase {b} (p : Anchor R r g) (q : Stroke R r (roam b g) 0 h) (ν) :
    pay ν R r g h + (corner ν r FG.dr g h + corner ν R conormal g h) = 0 := by
  have e := d.rate_naked q (by simpa) ν
  simp only [roam_zero, d.roam_naked p] at e
  exact e.uniq (.const _)

theorem patch_cut {G : X → LabTen} (p : Pack F {z} (plate R r))
    (e : ∀ s θ x, kZ x ≠ 0 → G s θ x = (kZ x ^ 4)⁻¹ • F s θ x) :
    Pack G {z} (plate R r) := by
  intro U c u
  obtain ⟨w,h⟩ := (compact_pos (f := fun y => kZ y.2.2) (by zpatch) c
    (fun _ m => inside d.lt (u m).2.2)).exists
  have q : PatchZ (fun y => (kZ y.2.2 ^ 4)⁻¹ • F y.1 y.2.1 y.2.2) U := by
    zpatch [p]
    · exact fun _ m => pow_ne_zero _ (d.sep (u m).2.2)
    · exact u
  exact (q.congr (r := w) (fun _ m => (e _ _ _ (h _ m).ne').symm)).smoothZ c

theorem patch_res (p : Pack F {z} (plate R r)) (q : Anchor R r (F z)) (ν) :
    Pack (fun s => res ν (F s)) {z} (plate R r) := by
  refine d.patch_cut (F := fun s => S ν (F s)) ?_ (fun _ _ _ n => res_off n _)
  zpatch [p]
  all_goals rintro ⟨_,_,_⟩ ⟨rfl,_,hx⟩
  · exact ⟨rfl,trivial,hx⟩
  · exact q.det _ _ hx

theorem patch_lin (p : Pack F {z} (plate R r)) (q : Anchor R r (F z))
    (v : Layer R r h) (ν) :
    Pack (fun s => linRes ν (F s) h) {z} (plate R r) := by
  refine d.patch_cut (F := fun s => dS ν (F s) h) ?_ (fun _ _ _ n => lin_off n _)
  zpatch [p,v.patch]
  all_goals rintro ⟨_,_,_⟩ ⟨rfl,_,hx⟩
  · exact ⟨rfl,trivial,hx⟩
  · exact ⟨trivial,hx⟩
  · exact q.det _ _ hx

theorem rate_pay {J : K → LabTen} {l}
    (p : Stroke R r k t h) (q : Anchor R r (k t)) (v : Stroke R r J t l) (ν) :
    HasDifZ (fun s => pay ν R r (k s) (J s)) t 1
      (dPay ν R r (k t) h (J t) + pay ν R r (k t) l) := by
  rw [dPay, pay, ← bulk_add]
  refine difBulk d.inner d.le ?_ (fun θ _ hx =>
    rate_pair (p.res_rate q ν θ hx) (v.speed θ hx))
  zpatch [d.patch_res p.patch q ν, v.patch] unfolding [coin, EE.pair]

end Trunc

/-! ## Second shell phase identity -/

open WAction in
theorem vacuum_delta {G H : FG.Disk K K}
    (p : EE.IsMetric (G x)) (q : (H x).IsSymm)
    (v : WAction.B kZ G x = 0) (w : WAction.dB kZ G H x = 0) :
    WAction.dS kZ (vol G) G H x = 0 := by
  have i := (sound_data kZ 0 p).injective_convertOut (o := .ein) (by simp) (by simp)
  have n : WAction.N kZ G x = 0 := i (by
    rw [← convert_T _ _ _ (by simp) p, Raw.convertOut_zero]; exact v)
  have z : WAction.dN kZ G H x = 0 := i (by
    rw [← convert_dT _ _ _ (by simp) p q n, Raw.convertOut_zero]; exact w)
  rw [WAction.dS, convert_dT _ _ _ (by simp) p q n, z, Raw.convertOut_zero]

open WAction in
theorem Rate.rate_again {G : K → FG.Disk K K} {H} (p : Rate G t x H)
    (d : (G t x).det ≠ 0) (q : Cal.niceM H x) (o) :
    HasDifZ (fun s => WAction.dT o kZ (vol (G s)) (G s) H x) t 1
      (d2T o kZ (vol (G t)) (G t) H H x) := by
  have n := rateM (niceJoint_dT o Rate.z_nice (niceJoint_vol p.joint d) p.joint d q.toJoint).time
  rwa [dotM_dT _ _ (moves_vol p.joint d) q.toJoint, vel_const,
    (dT_slot ..).zero, add_zero,
    (slide_refl.d2T slide_refl slide_refl p.vel_same slide_refl _).eq] at n

variable [EE.Theory] [WAction.Theory]

theorem Trunc.rate_lin (d : Trunc R r)
    (p : Stroke R r k t h) (q : Anchor R r (k t)) (ν θ) (hx : x ∈ shell R r) :
    HasDifZ (fun s => linRes ν (k s) h θ x) t 1 ((kZ x ^ 4)⁻¹ • quadS ν (k t) h θ x) := by
  simp only [lin_off (d.sep hx)]
  exact ((p.stamp_rate ν _ hx).rate_again (q.det _ _ hx)
    (p.velocity.stamp_sym ν _ hx).1 .den).const_smul _

theorem pay_zero (ν R r g) : pay ν R r g 0 = 0 := by
  unfold pay coin
  simp only [Pi.zero_apply, pair_zero_r, bulk_zero]

/-- Derivative of the first payment variation on a straight metric path
(taking the test direction through a path as well). -/
theorem Trunc.second (d : Trunc R r) {J : K → LabTen} {ν l}
    (p : Stroke R r k t h) (q : Anchor R r (k t)) (v : Stroke R r J t l)
    (e : ∀ θ x, x ∈ shell R r → linRes ν (k t) h θ x = 0) :
    HasDifZ (fun s => dPay ν R r (k s) h (J s) + pay ν R r (k s) l) t 1
      (bulk R r (fun θ x => EE.pair ((kZ x ^ 4)⁻¹ • quadS ν (k t) h θ x) (J t θ x))) := by
  have a : HasDifZ (fun s => pay ν R r (k s) l) t 1 0 := by
    have z : dPay ν R r (k t) h l = 0 :=
      (bulk_through d.inner d.le (fun θ x hx => by
        rw [changeCoin, e θ x hx, pair_zero_l])).trans (bulk_zero ..)
    simpa only [z, pay_zero, add_zero] using d.rate_pay p q (v.velocity.stroke_still t) ν
  rw [← add_zero (bulk ..)]
  refine HasDifZ.add (difBulk d.inner d.le ?_ ?_) a
  · zpatch [d.patch_lin p.patch q p.velocity ν, v.patch] unfolding [changeCoin, EE.pair]
  · intro θ x hx
    simpa only [e θ x hx, pair_zero_l, add_zero] using!
      rate_pair (d.rate_lin p q ν θ hx) (v.speed θ hx)

variable {ν b θ : Phase}

theorem gaze_slide
    (e : ∀ᶠ p : Phase × KV 4 in nhdsZ (θ,x), g p.1 p.2 = h p.1 p.2) (ν) :
    Slide x x (gaze ν g θ x) (gaze ν h θ x) := by
  rw [Slide.same]
  have p : Tendsto (fun y => (θ - x 0 • ν + y 0 • ν, y)) (nhdsZ x) (nhdsZ (θ,x)) := by
    simpa using! (((LimZ.const (θ - x 0 • ν)).add
      (((LimZ.id (x := x)).apply 0).smul (.const ν))).pair LimZ.id).tendsto
  exact (p.eventually e).mono fun _ i => congrArg (_ • ·) i

theorem trail_zero
    (e : ∀ᶠ p : Phase × KV 4 in nhdsZ (θ,x), h p.1 p.2 = 0) :
    trail ν g h θ x = 0 := by
  have z : Slide x x (gaze ν h θ x) 0 := by
    simpa [show gaze ν 0 θ x = 0 from funext fun y => smul_zero _] using gaze_slide (h := 0) e ν
  exact (slide_refl.boundary slide_refl z).eq.trans ((EE.Spot.boundary_linear ..).zero x)

theorem phase_zero (e : ∀ᶠ p : Phase × KV 4 in nhdsZ (θ,x), h p.1 p.2 = 0) (b) :
    ∀ᶠ p : Phase × KV 4 in nhdsZ (θ,x), dPhase b h p.1 p.2 = 0 := by
  refine (eventually_eventually_nhdsZ e).mono ?_
  rintro ⟨φ,y⟩ u
  have m : (fun ψ => h ψ y) =ᶠ[nhdsZ φ] (fun _ => 0) :=
    (LimZ.id.pair (.const y)).tendsto.eventually u
  rw [dPhase]
  change difZ (fun ψ => h ψ y) φ b = 0
  rw [difZ_congr m, difZ_const]

theorem rim_corner (n : 0 ≤ r) (e : 0 < r → Rim b r g h) (ν ξ t) :
    corner ν r ξ (bend g h t) (bend (dPhase b g) (dPhase b h) t) =
      corner ν r ξ g (dPhase b g) := by
  rcases n.eq_or_lt with z|pos
  · subst r; simp [corner, skin_at_zero]
  refine skin_through n fun θ x hx => congrArg (ξ x ⬝ᵥ ·) ?_
  rcases e pos θ x hx with m | m
  · have a := gaze_slide (g := bend g h t) (h := g) (θ := θ) (x := x)
      ((show ∀ᶠ p : Phase × KV 4 in nhdsZ (θ,x), h p.1 p.2 = 0 from m).mono
        fun _ v => by rw [bend_eq,v,smul_zero,add_zero]) ν
    exact (a.boundary a.vol (gaze_slide ((phase_zero m b).mono
      (fun _ v => by rw [bend_eq,v,smul_zero,add_zero])) ν)).eq
  · have a : ∀ᶠ p : Phase × KV 4 in nhdsZ (θ,x),
        dPhase b g p.1 p.2 = 0 ∧ dPhase b h p.1 p.2 = 0 := m
    rw [trail_zero, trail_zero (a.mono fun _ v => v.1)]
    exact a.mono fun _ v => by rw [bend_eq,v.1,v.2,smul_zero,add_zero]

theorem Trunc.ward (d : Trunc R r) (p : Anchor R r g) (q : Layer R r h)
    (m : 0 < R → Rim b R g h) (n : Rim b r g h)
    (e : ∀ θ x, x ∈ shell R r → linRes ν g h θ x = 0) :
    bulk R r (fun θ x => EE.pair ((kZ x ^ 4)⁻¹ • quadS ν g h θ x) (dPhase b g θ x)) = 0 := by
  let G := bend g h
  let J := bend (dPhase b g) (dPhase b h)
  let c := -(corner ν r FG.dr g (dPhase b g) + corner ν R conormal g (dPhase b g))
  have flat : ∀ᶠ s in nhdsZ 0, c = pay ν R r (G s) (J s) := by
    refine (p.bending q).mono fun s a => ?_
    have st : Stroke R r (roam b (G s)) 0 (J s) := by
      rw [← Wind.phase_act]
      exact Wind.test_bend _ (Wind.phase_test b p.toLayer) (Wind.phase_test b q) s
    have z := d.zero_phase a st ν
    unfold J at z
    rw [rim_corner d.inner m, rim_corner d.outer (fun _ => n)] at z
    exact (eq_neg_of_add_eq_zero_left z).symm
  have j (s) : Stroke R r J s (dPhase b h) := (p.d_phase b).stroke_bend (q.d_phase b) s
  have i (s) : Stroke R r G s h := p.stroke_bend q s
  have u : G 0 = g := by simp [G]
  have a0 := d.second (i 0) (u.symm ▸ p) (j 0) (ν := ν) (by rw [u]; exact e)
  rw [u, show J 0 = dPhase b g by simp [J]] at a0
  refine a0.uniq ((HasDifZ.const 0).congr ?_)
  filter_upwards [eventually_eventually_nhdsZ flat,p.bending q] with s f a
  exact ((HasDifZ.const c).congr f).uniq (d.rate_pay (i s) a (j s) ν)

/-- Quadratic cancellation in an interior shell. -/
theorem ward_shell (l : 0 ≤ R) (t : R ≤ r) (u : r < 1)
    (pg : SmoothT g (shell R r)) (ph : SmoothT h (shell R r))
    (sg : ∀ θ x, x ∈ shell R r → (g θ x).IsSymm)
    (sh : ∀ θ x, x ∈ shell R r → (h θ x).IsSymm)
    (dg : ∀ θ x, x ∈ shell R r → (g θ x).det ≠ 0)
    (v : ∀ θ x, x ∈ shell R r → B ν g θ x = 0)
    (w : ∀ θ x, x ∈ shell R r → dB ν g h θ x = 0)
    (m : 0 < R → Rim b R g h) (n : Rim b r g h) :
    bulk R r (fun θ x => EE.pair ((kZ x ^ 4)⁻¹ • quadS ν g h θ x) (dPhase b g θ x)) = 0 := by
  rcases t.eq_or_lt with rfl|a
  · exact bulk_self ..
  have p : Anchor R r g := ⟨make_layer l a pg sg,dg⟩
  refine Trunc.ward ⟨l,t,u⟩ p (make_layer l a ph sh) m n fun θ x hx => ?_
  have e : dS ν g h θ x = 0 :=
    vacuum_delta (p.stamp_metric ν _ hx).isMetric (sh _ _ hx) (v θ x hx) (w θ x hx)
  rw [lin_off (inside u hx).ne', e, smul_zero]

/-! ## Counterterms and corrected action -/

open WAction WAction.Skin

variable [Skin.Theory]
variable {ξ : Normal} {σ : Speed}

structure Port (ν : Phase) (r : K) (ξ : Normal) (g : LabTen) : Prop
    extends Trunc r r, Anchor r r g where
  pos : 0 < r
  orient : ξ = FG.dr ∨ ξ = conormal
  good (θ : Phase) {x : KV 4} : x ∈ shell r r → Good (stamp ν (Lab.phys g) θ) ξ x

def curvature (ν : Phase) (ξ : Normal) (g : LabTen) (θ : Phase) (x : KV 4) :=
  meanNum (gaze ν g θ x) ξ x

def juice (ν : Phase) (ξ : Normal) (g : LabTen) (θ : Phase) (x : KV 4) :=
  4 * (vol (gaze ν g θ x) x * curvature ν ξ g θ x)

def counter (ν : Phase) (r : K) (ξ : Normal) (g : LabTen) :=
  skin r (juice ν ξ g)

def tension (ν : Phase) (ξ : Normal) (g h : LabTen) (θ : Phase) (x : KV 4) :=
  EE.pair (Skin.mom (vol (gaze ν g θ x)) (gaze ν g θ x) ξ x)
    (gaze ν h θ x x)

def edge (ν : Phase) (r : K) (ξ : Normal) (g h : LabTen) :=
  skin r (tension ν ξ g h)

def froth (ν : Phase) (ξ : Normal) (g h : LabTen) :=
  shadow ν fun θ =>
    Skin.corner (vol (stamp ν (Lab.phys g) θ)) (stamp ν (Lab.phys g) θ)
      ξ (stamp ν (Lab.phys h) θ)

def scaleDensity (ν : Phase) (ξ : Normal) (g : LabTen) (θ : Phase) (x : KV 4) :=
  area (vol (gaze ν g θ x)) (gaze ν g θ x) ξ x

def scaleD (ν : Phase) (ξ : Normal) (g h : LabTen) (θ : Phase) (x : KV 4) :=
  dArea (vol (gaze ν g θ x)) (gaze ν g θ x) ξ (gaze ν h θ x) x

def size (ν : Phase) (r : K) (ξ : Normal) (g : LabTen) :=
  skin r (scaleDensity ν ξ g)

def sizeD (ν : Phase) (r : K) (ξ : Normal) (g h : LabTen) :=
  skin r (scaleD ν ξ g h)

namespace Port
section basic
variable (p : Port ν r ξ g)
include p

theorem ok (θ) (hx : x ∈ shell r r) : Good (gaze ν g θ x) ξ x :=
  p.good _ hx

theorem slide {x'} (e : space x = space x') : Slide x x' ξ ξ := by
  have d : Slide x x' conormal conormal :=
    Slide.spatial e fun v => ktx 0 (-(krad v)⁻¹ • v)
  rcases p.orient with rfl | rfl
  · rw [← outward_eq]; exact d.map (- ·)
  · exact d

theorem surface : PatchZ ξ (shell r r) := by
  have n : PatchZ conormal (shell r r) := by
    zpatch
    exact fun _ hx => space_ne p.pos hx
  rcases p.orient with rfl | rfl
  · rw [← outward_eq]
    zpatch [n] unfolding [outward]
  · exact n

theorem near (θ) (hx : x ∈ shell r r) :
    ∀ᶠ y in nhdsZ x, Good (stamp ν (Lab.phys g) θ) ξ y := by
  have m := p.good θ hx
  have n : Cal.nice (lsq (stamp ν (Lab.phys g) θ) ξ) x :=
    m.nice.dot ((m.metric.nice.inv m.metric.det_ne).mulVec m.nice)
  rw [← Cal.hood_zoom]
  filter_upwards [m.metric.eventually,m.nice.eventually,n.eventually_ne m.nonnull,
    Cal.hood_hood m.closed] with _ a b c d using ⟨a,b,d,c⟩

/-- Skin tangent criterion in terms of standing good data. -/
theorem tangent {j : Job} (v : Current (shadow ν j) (shell r r))
    (tan : ∀ θ x, Good (stamp ν (Lab.phys g) θ) ξ x → ξ x ⬝ᵥ j θ x = 0) :
    skin r (leak ν (shadow ν j)) = 0 := by
  refine v.tangent p.pos ν (fun θ x hx => ?_)
  rw [shadow, stamp_unstamp]
  refine (p.near θ hx).mono fun y m => ?_
  rcases p.orient with rfl | rfl
  · rw [outward_eq]; exact tan θ y m
  · rw [outward, neg_dotProduct, tan θ y m, neg_zero]

theorem current (q : Layer r r h) : Current (froth ν ξ g h) (shell r r) := by
  constructor
  · refine perT_of_step fun a s e θ x hx => ?_
    have m := (p.lap e ν θ hx).phys
    exact (m.slide.corner (p.slide m.spatial) m.slide.vol (q.lap e ν θ hx).phys.slide).eq
  · zpatch [p.patch,q.patch,p.surface] unfolding [froth,shadow]
    all_goals intro y hy
    · exact p.sep hy.2
    · exact ⟨trivial,hy.2⟩
    · exact (p.good _ hy.2).metric.det_ne
    · exact hy.2
    · exact (p.good _ hy.2).metric.det_ne
    · exact (p.good _ hy.2).nonnull

theorem leak_zero (q : Layer r r h) : skin r (leak ν (froth ν ξ g h)) = 0 := by
  have c := p.current q
  unfold froth at *
  refine p.tangent c (fun θ _ m => ?_)
  exact (facts m m.metric.isVolumeAt).corner_tan (stamp ν (Lab.phys h) θ)

end basic

section
variable (p : Port ν r ξ (F z)) (q : Pack F {z} (plate r r))
include p q

theorem patch_curvature : Pack (fun s => curvature ν ξ (F s)) {z} (plate r r) := by
  zpatch [q,p.surface] unfolding [curvature,gaze]
  all_goals rintro ⟨_,_,_⟩ ⟨rfl,_,hx⟩
  · exact hx
  · exact p.sep hx
  · exact ⟨rfl,trivial,hx⟩
  · exact (p.ok _ hx).metric.det_ne
  · exact (p.ok _ hx).nonnull

theorem patch_juice : Pack (fun s => juice ν ξ (F s)) {z} (plate r r) := by
  zpatch [q, p.patch_curvature q] unfolding [juice,gaze]
  all_goals rintro ⟨_,_,_⟩ ⟨rfl,_,hx⟩
  · exact p.sep hx
  · exact ⟨rfl,trivial,hx⟩
  · exact (p.ok _ hx).metric.det_ne

theorem patch_area : Pack (fun s => scaleDensity ν ξ (F s)) {z} (plate r r) := by
  zpatch [q,p.surface] unfolding [scaleDensity,gaze]
  all_goals rintro ⟨_,_,_⟩ ⟨rfl,_,hx⟩
  · exact p.sep hx
  · exact ⟨rfl,trivial,hx⟩
  · exact (p.ok _ hx).metric.det_ne
  · exact hx
  · exact (p.ok _ hx).nonnull

theorem patch_counter : PatchZ (fun s => counter ν r ξ (F s)) {z} :=
  patchSkin p.inner (p.patch_juice q)

theorem patch_size : PatchZ (fun s => size ν r ξ (F s)) {z} :=
  patchSkin p.inner (p.patch_area q)

end

theorem scale_eq {x' : KV 4} {G H : FG.Disk K K}
    (p : Slide x x' G H) (e : Slide x x' ξ ξ) :
    area (vol G) G ξ x = area (vol H) H ξ x' := by
  unfold area unitLen lsq
  rw [p.vol.eq,(p.w e).eq,e.eq]

theorem roam_counter (p : Port ν r ξ g) (b t) :
    counter ν r ξ (roam b g t) = counter ν r ξ g := by
  have q := patch_juice (F := fun _ => g) p (p.fixed 0)
  have per : PerT (juice ν ξ g) (shell r r) := perT_of_step fun a s e θ x hx => by
    have m := (p.lap e ν θ hx).phys
    have u : Slide _ _ (gaze ν g (θ+a) (x + ktx s 0)) (gaze ν g θ x) := m.slide
    have v := p.slide m.spatial
    unfold juice curvature meanNum
    rw [u.vol.eq,(u.tangent v).eq,(u.second v).eq]
  rw [counter, show juice ν ξ (roam b g t) = fun θ => juice ν ξ g (θ+t • b) by
    funext θ x; unfold juice curvature; rw [gaze_roam]]
  exact skin_phase (f := juice ν ξ g) p.inner
    (q.right (x := 0) (fun _ h => ⟨rfl,h⟩)) per.phase _

theorem roam_size (p : Port ν r ξ g) (b t) :
    size ν r ξ (roam b g t) = size ν r ξ g := by
  have q := patch_area (F := fun _ => g) p (p.fixed 0)
  have per : PerT (scaleDensity ν ξ g) (shell r r) := perT_of_step fun a s e θ x hx => by
    have m := (p.lap e ν θ hx).phys
    exact scale_eq m.slide (p.slide m.spatial)
  rw [size, show scaleDensity ν ξ (roam b g t) = fun θ => scaleDensity ν ξ g (θ+t • b) by
    funext θ x; unfold scaleDensity; rw [gaze_roam]]
  exact skin_phase (f := scaleDensity ν ξ g) p.inner
    (q.right (x := 0) (fun _ h => ⟨rfl,h⟩)) per.phase _

theorem leak_froth : leak ν (froth ν ξ g h) θ x =
    divergence (Skin.corner (vol (gaze ν g θ x)) (gaze ν g θ x) ξ (gaze ν h θ x)) x := by
  simp only [froth, leak_shadow, gaze]

theorem trail_eq : trail ν g h θ x =
    EE.Spot.boundary (vol (gaze ν g θ x)) (gaze ν g θ x) (gaze ν h θ x) x := rfl

section
variable (p : Port ν r ξ (k t)) (q : Stroke r r k t h)
include p q

theorem rate (θ) (hx : x ∈ shell r r) :
    Rate (fun s => gaze ν (k s) θ x) t x (gaze ν h θ x) :=
  (q.stamp_rate ν _ hx).physical (p.sep hx)

omit p q in
theorem pack_dot {f : K → TField K} (u : Pack f {t} (plate r r))
    (θ) (hx : x ∈ shell r r) {c} (e : Cal.dot (fun s => f s θ x) t = c) :
    HasDifZ (fun s => f s θ x) t 1 c := by
  rw [← e, Cal.dot_zoom]
  exact ((u.left (s := {t}) (a := (θ,x)) (fun _ m => ⟨m,trivial,hx⟩)).holAt rfl).hasDifZ _

theorem rate_size :
    HasDifZ (fun s => size ν r ξ (k s)) t 1 (sizeD ν r ξ (k t) h) :=
  difSkin p.inner (p.patch_area q.patch) (fun θ _ hx => pack_dot
    (p.patch_area q.patch) θ hx (((p.rate q θ hx).surface (p.ok θ hx)).area_dot))

theorem rate_juice (θ) (hx : x ∈ shell r r) :
    HasDifZ (fun s => juice ν ξ (k s) θ x) t 1
      (ξ x ⬝ᵥ trail ν (k t) h θ x - tension ν ξ (k t) h θ x -
        leak ν (froth ν ξ (k t) h) θ x) := by
  have a := p.rate q θ hx
  have m := p.ok θ hx
  have u := of_eventually_nhdsZ a.speed
  have d := rate_vol u a.joint.time m.metric.det_ne m.metric.isSymm
  have n := p.patch_curvature q.patch
  -- Avoid comparing dot-expressions with different presentations in the kernel
  unfold curvature at n
  have e := pack_dot (f := fun s θ x => meanNum (gaze ν (k s) θ x) ξ x)
    n θ hx (a.surface m).meanNum_dot
  have b := facts m m.metric.isVolumeAt
  rw [leak_froth, trail_eq, b.boundary (p.toTrunc.sym q.velocity ν θ hx),
    add_sub_right_comm, tension, add_sub_cancel_right, add_sub_cancel_right]
  rw [dVol]
  simpa only [juice,curvature,vol,smul_eq_mul] using! (d.mul e).const_smul 4

theorem rate_counter :
    HasDifZ (fun s => counter ν r ξ (k s)) t 1
      (corner ν r ξ (k t) h - edge ν r ξ (k t) h) := by
  rw [← sub_zero (corner .. - _), ← p.leak_zero q.velocity, corner, edge,
    ← skin_sub, ← skin_sub]
  exact difSkin p.inner (p.patch_juice q.patch) (fun θ _ hx => p.rate_juice q θ hx)
end

end Port

structure Basin (ν : Phase) (R r : K) (g : LabTen) : Prop
    extends Trunc R r, Anchor R r g where
  timeLike : timelike R g
  upper : Port ν r FG.dr g

def action (ν : Phase) (R r : K) (g : LabTen) :=
  naked ν R r g - counter ν r FG.dr g - counter ν R conormal g + 8 * size ν r FG.dr g

def charge (ν : Phase) (r : K) (g h : LabTen) :=
  -(edge ν r FG.dr g h + 8 * sizeD ν r FG.dr g h)

def work (ν : Phase) (R r : K) (g h : LabTen) :=
  pay ν R r g h + edge ν R conormal g h

namespace Basin
section
variable (p : Basin ν R r g)
include p
theorem left : shell R R ⊆ shell R r := shell_sub le_rfl p.le
theorem right : shell r r ⊆ shell R r := shell_sub p.le le_rfl
theorem lo : R < 1 := p.le.trans_lt p.lt
theorem lower (pos : 0 < R) : Port ν R conormal g :=
  ⟨⟨p.inner,le_rfl,p.lo⟩, p.toAnchor.mono p.left, pos, .inr rfl,
    fun θ _ hx => (p.toAnchor.mono p.left).skin_good ν θ hx pos p.lo p.timeLike⟩

theorem invariant (b t) : action ν R r (roam b g t) = action ν R r g := by
  rw [action, action, p.upper.roam_counter,p.upper.roam_size,p.roam_naked p.toAnchor]
  rcases p.inner.eq_or_lt with z|pos
  · subst R; simp [counter, skin_at_zero]
  · rw [(p.lower pos).roam_counter]

end

theorem patch_action (p : Basin ν R r (F z)) (q : Pack F {z} (plate R r)) :
    PatchZ (fun s => action ν R r (F s)) {z} := by
  have a := q.mono (Set.prod_mono .rfl (Set.prod_mono .rfl p.right))
  refine (((p.patch_naked q p.toAnchor ν).sub (p.upper.patch_counter a)).sub ?_).add
    ((PatchZ.const 8).mul (p.upper.patch_size a))
  rcases p.inner.eq_or_lt with m|pos
  · subst R; simp only [counter, skin_at_zero]; exact .const _
  · exact (p.lower pos).patch_counter (q.mono (Set.prod_mono .rfl (Set.prod_mono .rfl p.left)))

theorem rate_action (p : Basin ν R r (k t)) (q : Stroke R r k t h) :
    HasDifZ (fun s => action ν R r (k s)) t 1 (work ν R r (k t) h - charge ν r (k t) h) := by
  have a : HasDifZ (fun s => counter ν R conormal (k s)) t 1
      (corner ν R conormal (k t) h - edge ν R conormal (k t) h) := by
    rcases p.inner.eq_or_lt with m|pos
    · subst R; simp only [counter,corner,edge,skin_at_zero,sub_self]; exact .const _
    · exact (p.lower pos).rate_counter (q.mono p.left)
  have b := (p.rate_naked q p.toAnchor ν).sub (p.upper.rate_counter (q.mono p.right))
  have c := (b.sub a).add ((p.upper.rate_size (q.mono p.right)).const_smul 8)
  simp only [smul_eq_mul] at c
  convert! c using 1
  unfold work charge
  abel

theorem phase (p : Basin ν R r g) (q : Stroke R r (roam b g) 0 h)
    (e : 0 < R → ∀ θ x, x ∈ shell R R → h θ x = 0) :
    charge ν r g h = pay ν R r g h := by
  have z : edge ν R conormal g h = 0 := by
    rcases p.inner.eq_or_lt with m|pos
    · subst R; exact skin_at_zero _
    refine (skin_through p.inner (fun θ x hx => ?_)).trans (skin_zero ..)
    rw [tension, gaze_here, Lab.phys, WAction.phys, e pos θ x hx, smul_zero, pair_zero_r]
  have d := rate_action (ν := ν) (by simpa) q
  simp only [roam_zero,p.invariant,work,z,add_zero] at d
  exact (sub_eq_zero.mp (d.uniq (.const _))).symm

theorem edge_eq (ν R g j) :
    edge ν R conormal g j =
      skin R (fun θ x => EE.pair (momIn ν g θ x) (Lab.phys j θ x)) := by
  unfold edge tension
  simp only [gaze_here]
  rfl

theorem rate_work (p : Basin ν R r (k t)) (q : Stroke R r k t h)
    {j} (v : Layer R r j) :
    HasDifZ (fun s => work ν R r (k s) j) t 1 (dWork R r ν (k t) h j) := by
  have a := p.rate_pay q p.toAnchor (v.stroke_still t) ν
  rw [pay_zero, add_zero] at a
  refine a.add ?_
  simp only [edge_eq]
  rcases p.inner.eq_or_lt with m|pos
  · subst R; simp only [skin_at_zero]; exact .const _
  have b := q.mono p.left
  have c := p.toAnchor.mono p.left
  refine difSkin p.inner ?_ (fun θ x hx => ?_)
  · zpatch [v.patch,b.patch_momIn c pos p.lo p.timeLike ν] unfolding [EE.pair]
    · exact fun _ m => p.sep (p.left m.2.2)
    · exact fun _ m => ⟨trivial,p.left m.2.2⟩
  · simpa only [pair_zero_r,add_zero] using
      rate_pair (b.surface_rate c pos p.lo p.timeLike ν θ hx) (.const (Lab.phys j θ x))

end Basin

/-! ## Torque from the surface momentum -/

def press (w : Wind) (f g : LabTen) (θ : Phase) (x : KV 4) :=
  2 * (FG.dr x ⬝ᵥ ((f θ x * g θ x) *ᵥ w.axis x))

def torque (w : Wind) (ν : Phase) (g : LabTen) :=
  press w (res ν g) g

namespace Port

def force (w : Wind) (ξ : Normal) (G : FG.Disk K K) (x : KV 4) :=
  (Skin.mom (vol G) G ξ x * G x) *ᵥ w.axis x

def forceA (w : Wind) (ξ : Normal) (G : FG.Disk K K) (x : KV 4) :=
  area (vol G) G ξ x • ((Skin.tangent G ξ x * G x) *ᵥ w.axis x)

def send (ν : Phase) (g : LabTen) (j : FG.Disk K K → Normal) :=
  shadow ν (fun θ => j (stamp ν (Lab.phys g) θ))

theorem leak_send (j) : leak ν (send ν g j) θ x = divergence (j (gaze ν g θ x)) x := by
  simp only [send, leak_shadow, gaze]

theorem sideways {M : KMat 4 4} {u : KV 4} (s : M.IsSymm) (t : M *ᵥ u = 0)
    (A : KMat 4 4) (v) : u ⬝ᵥ ((M * A) *ᵥ v) = 0 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← s.eq,
    Matrix.vecMul_transpose, t, zero_dotProduct]

theorem force_zero (p : Port ν r ξ g) (w) :
    skin r (leak ν (send ν g (force w ξ))) = 0 := by
  rw [send]
  refine p.tangent ⟨perT_of_step fun a s e θ x hx => ?_,?_⟩ ?_
  · have m := (p.lap e ν θ hx).phys
    change force _ _ _ _ = force _ _ _ _
    rw [force, force, (m.slide.mom (p.slide m.spatial) m.slide.vol).eq, m.slide.eq, w.shift_axis]
  · zpatch [p.patch,p.surface,w.patch_axis] unfolding [shadow,force]
    all_goals intro y hy
    · exact p.sep hy.2
    · exact ⟨trivial,hy.2⟩
    · exact (p.good _ hy.2).metric.det_ne
    · exact hy.2
    · exact (p.good _ hy.2).metric.det_ne
    · exact (p.good _ hy.2).nonnull
    · exact p.sep hy.2
    · exact ⟨trivial,hy.2⟩
  · intro θ x m
    have f := facts m m.metric.isVolumeAt
    exact sideways f.symm f.tan _ _

theorem area_zero (p : Port ν r ξ g) (w) :
    skin r (leak ν (send ν g (forceA w ξ))) = 0 := by
  rw [send]
  refine p.tangent ⟨perT_of_step fun a s e θ x hx => ?_,?_⟩ ?_
  · have m := (p.lap e ν θ hx).phys
    have d := p.slide m.spatial
    change forceA _ _ _ _ = forceA _ _ _ _
    rw [forceA, forceA, scale_eq m.slide d, (m.slide.tangent d).eq, m.slide.eq, w.shift_axis]
  · zpatch [p.patch,p.surface,w.patch_axis] unfolding [shadow,forceA]
    all_goals intro y hy
    · exact p.sep hy.2
    · exact ⟨trivial,hy.2⟩
    · exact (p.good _ hy.2).metric.det_ne
    · exact hy.2
    · exact (p.good _ hy.2).metric.det_ne
    · exact (p.good _ hy.2).nonnull
    · exact p.sep hy.2
    · exact ⟨trivial,hy.2⟩
  · intro θ x m
    rw [forceA, dotProduct_smul, sideways (tangent_symm m.metric.isSymm)
      (tangent_normal m.nonnull), smul_zero]

variable {w : Wind} (p : Port ν r FG.dr g)
include p

theorem torque_here (w : Wind) (θ) (hx : x ∈ shell r r) :
    torque w ν g θ x =
      2 * (FG.dr x ⬝ᵥ ((EE.Spot.density (-3) (vol (gaze ν g θ x)) (gaze ν g θ x) x *
        gaze ν g θ x x) *ᵥ w.axis x)) := by
  rw [torque, press, p.density p.toAnchor ν θ hx, gaze_here,
    Lab.phys, WAction.phys, Matrix.smul_mul, Matrix.mul_smul]

variable (e : w.Helix ν) (q : w.Test r r g h)
include e q

theorem drag (θ) (hx : x ∈ shell r r) :
    gaze ν h θ x x = EE.Spot.lieCov w.axis (gaze ν g θ x) x :=
  q.helix p.toAnchor e _ hx (p.sep hx)

theorem traction (θ) (hx : x ∈ shell r r) :
    tension ν FG.dr g h θ x + torque w ν g θ x =
      2 * leak ν (send ν g (force w FG.dr)) θ x := by
  have m := p.ok θ hx
  rw [tension, p.drag e q θ hx, p.torque_here w θ hx, leak_send]
  exact (facts m m.metric.isVolumeAt).codazzi (w.nice_axis x) (w.tangent x) _

theorem area_drag : sizeD ν r FG.dr g h = 0 := by
  refine (skin_through p.inner (fun θ x hx => ?_)).trans (p.area_zero w)
  have m := p.ok θ hx
  rw [scaleD, dArea, p.drag e q θ hx, leak_send]
  exact area_lie m m.metric.isVolumeAt (w.nice_axis x) (w.tangent x)

theorem twist : charge ν r g h = skin r (torque w ν g) := by
  rw [charge,p.area_drag e q,mul_zero,add_zero,edge,neg_eq_iff_add_eq_zero,
    ← skin_add]
  have z := (skin_through p.inner (fun θ _ => p.traction e q θ))
  rw [skin_scale,p.force_zero,mul_zero] at z
  exact z

end Port

def dTorque (w : Wind) (ν : Phase) (g h : LabTen) (θ : Phase) (x : KV 4) :=
  press w (linRes ν g h) g θ x + press w (res ν g) h θ x

theorem sandwich {f : K → KMat 4 4} {L} (d : HasDifZ f t 1 L) (u v) :
    HasDifZ (fun s => u ⬝ᵥ (f s *ᵥ v)) t 1 (u ⬝ᵥ (L *ᵥ v)) := by
  simpa using! (HasDifZ.const u).dotZ (d.mulVecZ (.const v))

theorem Port.rate_torque (p : Port ν r FG.dr (k t)) (q : Stroke r r k t h) (w : Wind) :
    HasDifZ (fun s => skin r (torque w ν (k s))) t 1 (skin r (dTorque w ν (k t) h)) := by
  refine difSkin p.inner ?_ (fun θ x hx => ?_)
  · zpatch [q.patch,p.patch_res q.patch p.toAnchor ν,p.surface,w.patch_axis]
      unfolding [torque,press]
    exact fun _ m => m.2.2
  · rw [dTorque, press, press, ← mul_add, ← dotProduct_add, ← Matrix.add_mulVec]
    exact (sandwich ((q.res_rate p.toAnchor ν θ hx).matMulZ (q.speed θ hx)) _ _).const_smul 2

end

/-! ## Part: Bill -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

variable [EE.Theory] [WAction.Theory] [WAction.Skin.Theory] [LinearTheory]

variable {R u y : K} {σ : Speed} {g h j : LabTen} {k : K → LabTen}

abbrev M := KMat 3 3

def block (g : LabTen) (θ : Phase) (a : KCyl) (y : K) :=
  FG.gamma (g θ) y a.1 a.2.1

def fare (g h : LabTen) (y : K) (θ : Phase) (a : KCyl) :=
  EE.pair (wallDensity (block g θ a y) (Cal.dotM (block g θ a) y))
    (block h θ a y)

def bill (g h : LabTen) (y : K) := wholeW (fare g h y)

abbrev rim := Collar.rad (F := K)

structure Cut (R u y : K) : Prop where
  inner : 0 ≤ R
  low : R < u
  pos : 0 < y
  two : y < 2
  zone : u < rim y

@[scoped simp] theorem rim_zero : rim 0 = 1 := by norm_num [rim,Collar.rad]

def side : Filter K := nhdsZ 0 ⊓ 𝓟 (Set.Ioi 0)

theorem patch_rim : PatchZ rim {0} := by zpatch unfolding [rim]; simp

theorem cuts (l : 0 ≤ R) (a : u ∈ Set.Ioo R 1) :
    ∀ᶠ y in side, Cut R u y := by
  rw [side, eventually_inf_principal]
  have m := (contAtZ_iff_limZ.mp (patch_rim.holAt (x := 0) rfl).contAtZ).tendsto
  rw [rim_zero] at m
  filter_upwards [near_right (show (0 : K) < 2 by norm_num), m.eventually (near_left a.2)]
    with y n z p using ⟨l,a.1,p,n,z⟩

theorem is_pole {r x} (l : 0 < r) (hx : x ∈ shell r r) :
    ∃ a, x = pole r a := by
  have e := hx.2.antisymm hx.1
  have d : (r⁻¹ • space x) ⬝ᵥ (r⁻¹ • space x) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, ← krad_sq, e, smul_eq_mul, smul_eq_mul]
    field_simp
  refine ⟨(x 0, ⟨_,d⟩),?_⟩
  change x = ktx (x 0) (r • r⁻¹ • space x)
  rw [smul_inv_smul₀ l.ne']
  exact (ktx_ksp x).symm

theorem radial_band {r x} (l : 0 < r) (a : u < r) (b : r < 1) (hx : x ∈ shell r r) :
    ∀ᶠ z in nhdsZ x, z ∈ shell u 1 := by
  have p : PatchZ (fun z => Collar.radius (space z)) {x} := by
    zpatch
    rintro _ rfl
    exact space_ne l hx
  simp only [← krad_eq] at p
  have e := (contAtZ_iff_limZ.mp (p.holAt (x := x) rfl).contAtZ).tendsto
  rw [hx.2.antisymm hx.1] at e
  exact e (near_Icc a b)

namespace Cut
variable (d : Cut R u y)
include d
theorem inside : rim y < 1 := by
  have := d.pos
  exact (div_lt_one (by linarith)).mpr (by linarith)
theorem reaches : R < rim y := d.low.trans d.zone
theorem edge : 0 < rim y := lt_of_le_of_lt d.inner d.reaches
theorem trunc : Trunc R (rim y) := ⟨d.inner,d.reaches.le,d.inside⟩
theorem sub : shell R (rim y) ⊆ shell R 1 := shell_sub le_rfl d.inside.le
theorem top : shell (rim y) (rim y) ⊆ shell R 1 := shell_sub d.reaches.le d.inside.le

variable (p : FitG σ R g) (q : radial g u)
include p q

theorem outer (ν θ) (a : KCyl) :
    FG.Outer (stamp ν g θ) y a.1 a.2.1 := by
  have hx := at_mem d.edge.le a
  refine FG.Theory.outer d.pos d.two a.2.property (p.anchor.stamp_metric ν θ (d.top hx)) ?_
  rw [Cal.hood_zoom]
  exact (radial_band d.edge d.zone d.inside hx).mono fun _ m => q _ _ m

theorem basin (ν) : Basin ν R (rim y) g where
  toTrunc := d.trunc
  toAnchor := p.anchor.mono d.sub
  timeLike := p.timelike
  upper := {
    toTrunc := ⟨d.edge.le,le_rfl,d.inside⟩
    toAnchor := p.anchor.mono d.top
    pos := d.edge
    orient := .inl rfl
    good θ x hx := by
      obtain ⟨a,rfl⟩ := is_pole d.edge hx
      exact (d.outer p q ν θ a).good
  }

omit d p q in
theorem block_gaze (ν θ) (a : KCyl) (g y) :
    FG.gamma (stamp ν g (θ - a.1 • ν)) y a.1 a.2.1 = block g θ a y := by
  simp only [block, FG.gamma, FG.pack, stamp_apply,
    show Collar.pt y a.1 a.2.1 0 = a.1 by rfl, sub_add_cancel]

theorem balance (ν h θ) (a : KCyl) :
    (rim y)^2 *
      (tension ν FG.dr g h θ (pole (rim y) a) +
        8 * scaleD ν FG.dr g h θ (pole (rim y) a)) =
      (-(y^2)⁻¹) * fare g h y θ a := by
  have e := (d.outer p q ν (θ - a.1 • ν) a).mom (stamp ν h (θ - a.1 • ν))
  dsimp only at e
  simp only [block_gaze] at e
  refine e.trans ?_
  rw [fare, wallDensity, pair_scale_l]
  unfold FG.stress
  ring

theorem charge_bill (ν h) :
    charge ν (rim y) g h = (y^2)⁻¹ * bill g h y := by
  rw [charge, Weigh.edge, sizeD, ← skin_scale, ← skin_add, skin_eq, ← wholeW_scale]
  simp only [d.balance p q]
  rw [wholeW_scale, neg_mul, neg_neg, bill]

end Cut

theorem block0 (g θ a) : block g θ a 0 = coef 0 g θ a := by
  rw [coef, FG.coef_zero]
  rfl

theorem block_cf (n g θ a) :
    Cal.coeffM n (block g θ a) 0 = coef n g θ a := rfl

/-! ## Density algebra -/

section

open Cal

def dual (b h : M) : M :=
  rt b.det • ((b⁻¹)ᵀ * h * (b⁻¹)ᵀ - EE.pair b⁻¹ h • b⁻¹)

theorem sandwich_eq (P C Q H : M) :
    EE.pair (P * C * Q) H = EE.pair C (Pᵀ * H * Qᵀ) := by
  rw [EE.pair_eq_trace, EE.pair_eq_trace,
    Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Qᵀ]
  simp only [mul_assoc]

theorem to_dual (b c h) :
    EE.pair (wallDensity b c) h = EE.pair c (dual b h) := by
  rw [wallDensity, dual, EE.raise, pair_scale_l, pair_scale_r,
    EE.sub_pair, EE.pair_sub, pair_scale_l, pair_scale_r, sandwich_eq, EE.pair_comm c b⁻¹,
    mul_comm (EE.pair b⁻¹ c)]

theorem frame (P b c h : M) (d : 0 < P.det) :
    EE.pair (wallDensity (Pᵀ * b * P) (Pᵀ * c * P)) (Pᵀ * h * P) =
      P.det * EE.pair (wallDensity b c) h := by
  have a := d.ne'.isUnit
  have len : rt (Pᵀ * b * P).det = P.det * rt b.det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm,
      ← pow_two,rt_mul,rt_sq_abs,abs_of_pos d]
  have rev (u v : M) : EE.pair (P⁻¹ * u * (P⁻¹)ᵀ) (Pᵀ * v * P) = EE.pair u v := by
    rw [sandwich_eq, Matrix.transpose_transpose]
    simp only [← mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ a,
      Matrix.transpose_one,one_mul]
    rw [mul_assoc, Matrix.mul_nonsing_inv _ a, mul_one]
  have z (u : M) : (P⁻¹ * u * (P⁻¹)ᵀ) * (Pᵀ * c * P) * (P⁻¹ * u * (P⁻¹)ᵀ) =
      P⁻¹ * (u * c * u) * (P⁻¹)ᵀ := by
    simp only [mul_assoc]
    rw [← mul_assoc (P⁻¹)ᵀ, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ a,
      Matrix.transpose_one,one_mul, ← mul_assoc P,Matrix.mul_nonsing_inv _ a,one_mul]
  unfold wallDensity EE.raise
  simp only [pair_scale_l,len,EE.sub_pair]
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,
    ← mul_assoc P⁻¹, z, rev, rev, rev, mul_assoc]

theorem panel_eq (p : 0 < 1 + σ.d0) (θ a) :
    EE.pair (wallDensity (coef 0 g θ a) (coef 3 g θ a)) (coef 0 h θ a) =
      (1 + σ.d0) * EE.pair (panel σ g θ a) (dDrive σ h θ a) := by
  let P := wCo σ a.2
  have d : P.det = 1 + σ.d0 := Collar.det_wtilt _ _ a.2.property
  have u (n h) :
      Pᵀ * inert σ (coef n h) θ a * P = coef n h θ a :=
    Brush.setFrame_cancel' _ (Brush.unit_wCo p _)
  unfold panel dDrive
  rw [← d, ← frame _ _ _ _ (d.symm ▸ p), u, u, u]

theorem second_scalar {f v : K → K} (p : niceAt f 0) (q : niceAt v 0)
    (n : dot f 0 = 0) (m : dot v 0 = 0) :
    coeff 2 (fun y => dot f y * v y) 0 = 3 * coeff 3 f 0 * v 0 := by
  rw [coeff_mul p.diff q, Finset.sum_eq_single_of_mem (2,0) (by simp)]
  · simp only [coeff_dot, coeff_zero]
    norm_num
  · rintro ⟨i,j⟩ h e
    have a : i+j = 2 := Finset.mem_antidiagonal.mp h
    rcases show i = 0 ∨ j = 1 by by_contra!; exact e (Prod.ext (by dsimp; omega)
      (by dsimp; omega)) with rfl|rfl
    · simp only [coeff_zero,n,zero_mul]
    · simp only [coeff_one,m,mul_zero]

theorem second_pair {f v : K → M} (p : niceAtM f 0) (q : niceAtM v 0)
    (n : dotM f 0 = 0) (m : dotM v 0 = 0) :
    coeff 2 (fun y => EE.pair (dotM f y) (v y)) 0 =
      3 * EE.pair (coeffM 3 f 0) (v 0) := by
  have a (i j) : niceAt (fun y => dot (fun s => f s i j) y * v y i j) 0 :=
    (p i j).diff.mul (q i j)
  simp only [EE.pair, dotM_apply, coeffM_apply]
  rw [coeff_sum (fun i => niceAt_sum (a i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_sum (a i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  exact second_scalar (p i j) (q i j)
    (by rw [←dotM_apply,n]; rfl) (by rw [←dotM_apply,m]; rfl)

theorem second_density {f h : K → M} (p : niceAtM f 0) (q : niceAtM h 0)
    (d : (f 0).det ≠ 0) (n : dotM f 0 = 0) (m : dotM h 0 = 0) :
    coeff 2 (fun y => EE.pair (wallDensity (f y) (dotM f y)) (h y)) 0 =
      3 * EE.pair (wallDensity (f 0) (coeffM 3 f 0)) (h 0) := by
  have z : HolAt (Function.uncurry dual) (f 0, h 0) := by
    apply PatchZ.holAt (s := {(f 0,h 0)}) _ rfl
    zpatch unfolding [dual,EE.pair]
    rintro _ rfl; exact d
  have b : niceAtM (fun y => dual (f y) (h y)) 0 := niceAtM_zoom.mpr
    (z.comp (f := fun y => (f y,h y)) ((niceAtM_zoom.mp p).pair (niceAtM_zoom.mp q)))
  have v := ((rateM p).pair (rateM q)).comp z
  rw [n,m,show ((0:M),(0:M)) = 0 by rfl] at v
  simp only [to_dual]
  exact second_pair p b n (((rateM b).uniq v).trans
    (((HasDifZ.const (x := (0:K)) (v := 1) (f 0,h 0)).comp z).uniq (.const _)))

end

/-! ## Regularity and finite part -/

theorem origin (l : R ≤ 1) (a : KCyl) :
    Collar.pt 0 a.1 a.2.1 ∈ shell R 1 := by
  change pole (rim 0) a ∈ _
  rw [rim_zero]
  exact pole_mem one_pos.le l le_rfl a

theorem nice_block (l : R ≤ 1) (p : Layer R 1 g) (θ a) :
    Cal.niceAtM (block g θ a) 0 := by
  apply Cal.niceAtM_zoom.mpr
  apply PatchZ.holAt (s := {0}) _ rfl
  zpatch [p.patch] unfolding [block]
  · simp
  · rintro _ rfl; exact ⟨trivial,origin l a⟩

theorem fare_cf (p : FitG σ R g) (q : FitH σ R h) (θ a) :
    Cal.coeff 2 (fun y => fare g h y θ a) 0 =
      (3 * (1+σ.d0)) * EE.pair (panel σ g θ a) (dDrive σ h θ a) := by
  unfold fare
  rw [mul_assoc, ← panel_eq p.pos, second_density, block0, block0, block_cf]
  · exact nice_block p.radii.2.le p.anchor.toLayer θ a
  · exact nice_block p.radii.2.le q.layer θ a
  · rw [block0]; exact coef0_det p θ a
  · rw [←Cal.coeffM_one,block_cf,p.coef1]; rfl
  · rw [←Cal.coeffM_one,block_cf,q.coef1]; rfl

section
variable {X T : Type} [Reps X T] [Arcs X] [KClose X] [KModel X]
variable {z : X} {G J : X → LabTen} {f : X → K}

theorem patch_fare (pg : Pack G {z} (plate R 1)) (pj : Pack J {z} (plate R 1))
    (p : FitG σ R (G z)) (n : PatchZ f {z}) (e : f z = 0) :
    Pack (fun s => fare (G s) (J s) (f s)) {z} Set.univ := by
  zpatch [pg,pj,n] unfolding [fare,block,EE.pair,Cal.dotM]
  all_goals
    first
    | rintro ⟨_,_,a⟩ ⟨rfl,_⟩
    | rintro _ _ ⟨_,_,a⟩ ⟨rfl,_⟩
  · rfl
  · rw [e]; norm_num
  · rw [e]; exact ⟨rfl,trivial,origin p.radii.2.le a⟩
  · rw [e]; norm_num
  · rw [e]; exact ⟨rfl,trivial,origin p.radii.2.le a⟩
  · rfl
  · rw [e, block0]; exact coef0_det p _ _

theorem bill_good (pg : Pack G {z} (plate R 1)) (pj : Pack J {z} (plate R 1))
    (p : FitG σ R (G z)) (n : PatchZ f {z}) (e : f z = 0) :
    PatchZ (fun s => bill (G s) (J s) (f s)) {z} :=
  patchWhole (patch_fare pg pj p n e)

end

def amount (σ : Speed) (g h : LabTen) :=
  (3 * (1 + σ.d0)) * pairW (mom σ g) (dDrive σ h)

theorem fare_fixed (p : FitG σ R g) (q : FitH σ R h) : Pack (fare g h) {0} Set.univ :=
  patch_fare (f := fun x => x) (G := fun _ => g) (J := fun _ => h)
    (p.anchor.fixed 0) (q.layer.fixed 0) p .id rfl

theorem bill_cf (p : FitG σ R g) (q : FitH σ R h) :
    Cal.coeff 2 (bill g h) 0 = amount σ g h := by
  rw [amount,show mom σ g = project (panel σ g) from rfl,
    project_pair (lens_panel p) (dDrive_signal q),pairW_eq]
  unfold bill
  rw [Cal.coeff_zoom, coeffWhole _ (fare_fixed p q), ← wholeW_scale]
  simp only [← Cal.coeff_zoom, fare_cf p q]

/-! ## Scalar finite parts -/

open Cal (niceAt coeff dot)

/-- Finite part of F(r) at infinity. In the compact coordinate y
(`r = rim y`), it has at most a double pole. -/
def FP (F : K → K) (c : K) : Prop :=
  ∃ v : K → K, niceAt v 0 ∧ coeff 2 v 0 = c ∧
    ∀ᶠ y in side, v y = y^2 * F (rim y)

/-- For a path of metrics we can differentiate the finite-radius accounts at
path time zero on all sufficiently large spheres. `c` is the finite part of
this **derivative**. In particular this does not require a finite part of
the accounts along the whole path. -/
def Slope (F : K → K → K) (c : K) : Prop :=
  ∃ D : K → K, FP D c ∧
    ∀ᶠ y in side, HasDifZ (fun s => F s (rim y)) 0 1 (D (rim y))

theorem side_small : side ≤ nhdsZ 0 := inf_le_left

variable {a b : K}
namespace FP
variable {F G : K → K}

theorem uniq (p : FP F a) (q : FP G b)
    (e : ∀ᶠ y in side, F (rim y) = G (rim y)) : a = b := by
  obtain ⟨u,hu,rfl,eu⟩ := p
  obtain ⟨v,hv,rfl,ev⟩ := q
  refine Cal.coeff_of_pos hu hv ?_ _
  rw [Cal.hoodAt_zoom]
  have m : ∀ᶠ y in side, u y = v y := by
    filter_upwards [eu,ev,e] with y i j k
    rw [i,j,k]
  exact eventually_inf_principal.mp m

theorem congr (p : FP F a) (e : ∀ᶠ y in side, F (rim y) = G (rim y)) :
    FP G a :=
  let ⟨u,m,n,i⟩ := p
  ⟨u,m,n,(i.and e).mono fun _ h => by rw [h.1,h.2]⟩

theorem regular (n : PatchZ F {1}) : FP F (F 1) := by
  have m : niceAt (fun y => F (rim y)) 0 := Cal.niceAt_zoom.mpr
    (PatchZ.holAt (by zpatch [n,patch_rim]; simp) (Set.mem_singleton _))
  refine ⟨_, (Cal.niceAt.id.pow 2).smul m, ?_, .of_forall fun _ => rfl⟩
  rw [Cal.coeff_pow_smul m, ite_eq_left le_rfl, Nat.sub_self, Cal.coeff_zero, rim_zero]

theorem const (c : K) : FP (fun _ => c) c :=
  regular (.const _)

theorem add (p : FP F a) (q : FP G b) : FP (fun r => F r + G r) (a+b) := by
  obtain ⟨u,m,rfl,i⟩ := p
  obtain ⟨v,n,rfl,j⟩ := q
  exact ⟨_,m.add n,Cal.coeff_add m n 2,(i.and j).mono fun _ h => by rw [h.1,h.2,mul_add]⟩

theorem sub (p : FP F a) (q : FP G b) : FP (fun r => F r - G r) (a-b) := by
  obtain ⟨u,m,rfl,i⟩ := p
  obtain ⟨v,n,rfl,j⟩ := q
  exact ⟨_,m.sub n,Cal.coeff_sub m n 2,(i.and j).mono fun _ h => by rw [h.1,h.2,mul_sub]⟩

end FP

namespace Slope
variable {F G : K → K → K}

theorem uniq (p : Slope F a) (q : Slope G b)
    (e : ∀ᶠ y in side, ∀ᶠ s in nhdsZ 0, F s (rim y) = G s (rim y)) : a = b := by
  obtain ⟨_,u,m⟩ := p
  obtain ⟨_,v,n⟩ := q
  apply u.uniq v
  filter_upwards [m,n,e] with y i j k using (i.congr k).uniq j

theorem sub (p : Slope F a) (q : Slope G b) :
    Slope (fun s r => F s r - G s r) (a-b) := by
  obtain ⟨_,u,m⟩ := p
  obtain ⟨_,v,n⟩ := q
  exact ⟨_,u.sub v,(m.and n).mono fun _ h => h.1.sub h.2⟩

abbrev Box (H : K → K → K) := PatchZ (Function.uncurry H) {(0,0)}

theorem coord (n : Box F) :
    Cal.niceJoint (fun y s => F (s ()) y) 0 (fun _ => 0) := by
  unfold Box at n
  rw [Cal.niceJoint_zoom]
  exact PatchZ.holAt (by zpatch [n]; rintro _ rfl; rfl) (Set.mem_singleton _)

theorem through (n : Box F) {k} :
    HasDifZ (fun s => coeff k (F s) 0) 0 1 (coeff k (fun y => dot (fun s => F s y) 0) 0) := by
  have m : niceAt (fun s => coeff k (F s) 0) 0 := (coord n).nice_taylor k
  rw [show coeff k (fun y => dot (fun s => F s y) 0) 0 =
    dot (fun s => coeff k (F s) 0) 0 from Cal.coeff_D (coord n) k ()]
  exact rate_scalar m

/-- Commute the y² coefficient and path derivative after clearing
a second-order pole. -/
theorem cleared (n : Box G)
    (d : HasDifZ (fun s => coeff 2 (G s) 0) 0 1 a)
    (e : ∀ᶠ y in side, ∀ᶠ s in nhdsZ 0, F s (rim y) = (y^2)⁻¹ * G s y) : Slope F a := by
  let v (y) := dot (fun s => G s y) 0
  have m : niceAt v 0 := ((coord n).diff ()).time
  have h : ∀ᶠ y in side, HasDifZ (fun s => F s (rim y)) 0 1 ((y^2)⁻¹ * v y) := by
    have k : ∀ᶠ y in nhdsZ 0, niceAt (fun s => G s y) 0 := by
      rw [← Cal.hoodAt_zoom]
      exact (Cal.hoodJoint_time.eventually (coord n).eventually).mono fun _ q => q.space
    filter_upwards [k.filter_mono side_small,e] with y i j
    exact ((rate_scalar i).const_smul ((y^2)⁻¹)).congr (j.mono fun _ z => z.symm)
  refine ⟨fun r => difZ (fun s => F s r) 0 1, ⟨v,m,(through n).uniq d,?_⟩,?_⟩
  · have w : ∀ᶠ y in side, 0 < y := mem_inf_of_right (Set.Subset.refl _)
    filter_upwards [h,w] with y i pos
    rw [i.difZ,mul_inv_cancel_left₀ (pow_ne_zero _ pos.ne')]
  · exact h.mono fun _ i => by dsimp only; rw [i.difZ]; exact i

theorem mixed (n : Box F) :
    HasDifZ (fun s => dot (F s) 0) 0 1 (dot (fun t => dot (fun s => F s t) 0) 0) := by
  simpa only [Cal.coeff_one] using through (k := 1) n

theorem curl (p : Slope F a) (q : Slope G b) (h : ∀ᶠ y in side,
    ∃ H, Box H ∧
      (∀ᶠ s in nhdsZ 0, HasDifZ (H s) 0 1 (F s (rim y))) ∧
      (∀ᶠ t in nhdsZ 0, HasDifZ (fun s => H s t) 0 1 (G t (rim y)))) : a = b := by
  obtain ⟨_,u,m⟩ := p
  obtain ⟨_,v,n⟩ := q
  apply u.uniq v
  filter_upwards [h,m,n] with y z i j
  obtain ⟨H,e,f,g⟩ := z
  have d := mixed e
  simp only [Cal.dot_zoom] at d
  exact (i.uniq (d.congr (f.mono fun _ l => l.difZ))).trans
    (j.congr (g.mono fun _ l => l.difZ.symm)).difZ

end Slope

/-! ## Finite parts of the shell terms -/

theorem side_rim (l : 0 ≤ R) (m : R < 1) :
    ∀ᶠ y in side, rim y ∈ Set.Icc R 1 := by
  obtain ⟨u,a,b⟩ := exists_between m
  exact (cuts l (u := u) ⟨a,b⟩).mono fun _ d => ⟨d.reaches.le,d.inside.le⟩

theorem fp_bulk (l : 0 ≤ R) (m : R < 1) {f} (p : faces R 1 f) :
    FP (fun r => bulk R r f) (bulk R 1 f) := by
  have n : (1 : K) ∈ Set.Icc R 1 := ⟨m.le,le_rfl⟩
  rw [wedge_eq l p n]
  exact (FP.regular ((patchWedge l p).mono (Set.singleton_subset_iff.mpr n))).congr
    ((side_rim l m).mono fun _ h => (wedge_eq l p h).symm)

/-- Hypotheses on the metric at which we evaluate the finite parts. -/
structure Farm (σ : Speed) (R : K) (g : LabTen) : Prop extends FitG σ R g where
  clean : Clean σ.ν g

structure Run (σ : Speed) (R : K) (g h : LabTen) : Prop extends Farm σ R g where
  var : FitH σ R h
  cleanVar : CleanVar σ.ν g h

namespace Farm
variable (p : Farm σ R g)
include p

theorem crop :
    ∀ᶠ y in side, Basin σ.ν R (rim y) g := by
  obtain ⟨u,m,n⟩ := p.radial
  exact (cuts p.radii.1 m).mono fun _ d => d.basin p.toFitG n _

theorem output : Output R (res σ.ν g) :=
  output_res p.toFitG p.clean

theorem fp_charge (q : FitH σ R h) :
    FP (fun r => charge σ.ν r g h) (amount σ g h) := by
  refine ⟨bill g h,Cal.niceAt_zoom.mpr ((patchWhole (fare_fixed p.toFitG q)).holAt rfl),
    bill_cf p.toFitG q,?_⟩
  obtain ⟨u,m,n⟩ := p.radial
  refine (cuts p.radii.1 m).mono fun y d => ?_
  dsimp only
  rw [d.charge_bill p.toFitG n,mul_inv_cancel_left₀ (pow_ne_zero _ d.pos.ne')]

theorem fp_pay (q : Layer R 1 j) : FP (fun r => pay σ.ν R r g j) (pay σ.ν R 1 g j) := by
  refine fp_bulk p.radii.1 p.radii.2 ?_
  unfold faces
  zpatch [p.output.patchZ,q.patch] unfolding [coin,EE.pair]

end Farm

theorem dry_press (l : R ≤ 1) {f} (q : Layer R 1 g) (p : Output R f)
    (e : Dry f) (w : Wind) : FP (fun r => skin r (press w f g)) 0 := by
  have d : skin 1 (press w f g) = 0 := by
    refine (skin_through zero_le_one (fun θ x hx => ?_)).trans (skin_zero ..)
    simp [press, e θ hx]
  rw [← d]
  refine FP.regular ((radialSkin (R := 1) (r := 1) zero_le_one ?_).mono (by simp))
  unfold press
  rw [← outward_eq]
  zpatch [p.patchZ,q.patch,w.patch_axis] unfolding [outward]
  · exact fun _ m => space_ne one_pos m.2
  all_goals exact fun _ m => ⟨trivial,shell_sub l le_rfl m.2⟩

theorem Farm.fp_torque (p : Farm σ R g) (e : Dry (res σ.ν g)) (w : Wind) :
    FP (fun r => skin r (torque w σ.ν g)) 0 :=
  dry_press p.radii.2.le p.anchor.toLayer p.output e w

def rebate (σ : Speed) (g h j : LabTen) :=
  (3 * (1+σ.d0)) * pairW (dmom σ g h) (dDrive σ j)

theorem rate_amount {J l} (p : Stroke R 1 k 0 h) (q : Stroke R 1 J 0 l)
    (v : FitG σ R (k 0)) :
    HasDifZ (fun s => amount σ (k s) (J s)) 0 1
      (rebate σ (k 0) h (J 0) + amount σ (k 0) l) := by
  rw [rebate,amount,←mul_add]
  refine HasDifZ.const_smul (Wind.difPair ?_ ?_ (p.mom_rate v)
    (q.inert_rate v.radii.2.le σ 0)) _
  all_goals
    unfold Wind.Roll
    zpatch [p.patch,q.patch]
  all_goals
    rintro ⟨_,_,_⟩ ⟨rfl,_⟩
    first
    | exact v.pos
    | exact face_det v _ _
    | exact ⟨rfl,trivial,shell_wall v.radii.2.le _ _⟩

namespace Run
variable (p : Run σ R g h)
include p

theorem output' : Output R (linRes σ.ν g h) :=
  output_linRes p.toFitG p.var p.clean p.cleanVar

theorem st : Stroke R 1 (bend g h) 0 h :=
  p.anchor.stroke_bend p.var.layer 0

theorem fits : ∀ᶠ s in nhdsZ 0, FitG σ R (bend g h s) :=
  bend_fit p.toFitG p.var

theorem collar : ∃ u ∈ Set.Ioo R 1, ∀ s, radial (bend g h s) u := by
  obtain ⟨a,m,n⟩ := p.radial
  obtain ⟨b,x,y⟩ := p.var.radial
  exact ⟨max a b,⟨m.1.trans_le (le_max_left ..),max_lt m.2 x.2⟩,
    radial_bend (fun _ _ hx => n _ _ (shell_sub (le_max_left ..) le_rfl hx))
      (fun _ _ hx => y _ _ (shell_sub (le_max_right ..) le_rfl hx))⟩

theorem bend_crop :
    ∀ᶠ y in side, ∀ᶠ s in nhdsZ 0, Basin σ.ν R (rim y) (bend g h s) := by
  obtain ⟨u,m,n⟩ := p.collar
  exact (cuts p.radii.1 m).mono fun _ d => p.fits.mono fun _ v => d.basin v (n _) _

variable {J : K → LabTen} {l : LabTen}

theorem slope_charge (q : Stroke R 1 J 0 l) (n : ∀ᶠ s in nhdsZ 0, FitH σ R (J s)) :
    Slope (fun s r => charge σ.ν r (bend g h s) (J s))
      (rebate σ g h (J 0) + amount σ g l) := by
  have v : FitG σ R (bend g h 0) := by simpa using p.toFitG
  refine Slope.cleared (G := fun s y => bill (bend g h s) (J s) y) ?_ ?_ ?_
  · unfold Slope.Box Function.uncurry
    refine bill_good (f := fun s => s.2) (z := ((0:K),(0:K))) (G := fun s => bend g h s.1)
      (J := fun s => J s.1) ?_ ?_ v (by zpatch) rfl
    all_goals
      zpatch [p.st.patch,q.patch]
      rintro ⟨_,_⟩ ⟨rfl,hx⟩
      exact ⟨rfl,hx⟩
  · have d := rate_amount p.st q v
    rw [bend_zero] at d
    exact d.congr ((p.fits.and n).mono fun _ i => (bill_cf i.1 i.2).symm)
  · obtain ⟨u,m,e⟩ := p.collar
    exact (cuts p.radii.1 m).mono fun _ d =>
      p.fits.mono fun _ i => d.charge_bill i (e _) _ _

theorem fp_dPay (q : Layer R 1 j) :
    FP (fun r => dPay σ.ν R r g h j) (dPay σ.ν R 1 g h j) := by
  refine fp_bulk p.radii.1 p.radii.2 ?_
  unfold faces
  zpatch [p.output'.patchZ,q.patch] unfolding [changeCoin,EE.pair]

theorem slope_pay (q : Stroke R 1 J 0 l) :
    Slope (fun s r => pay σ.ν R r (bend g h s) (J s))
      (dPay σ.ν R 1 g h (J 0) + pay σ.ν R 1 g l) := by
  refine ⟨_,(p.fp_dPay q.base).add (p.fp_pay q.velocity),?_⟩
  refine p.bend_crop.mono fun y n => ?_
  have d := of_eventually_nhdsZ n
  have m := shell_sub (le_refl R) d.lt.le
  have e := d.rate_pay (p.st.mono m) d.toAnchor (q.mono m) σ.ν
  rw [bend_zero] at e
  exact e

theorem slope_work (q : Layer R 1 j) :
    Slope (fun s r => work σ.ν R r (bend g h s) j) (dWork R 1 σ.ν g h j) := by
  refine ⟨fun r => dWork R r σ.ν g h j, (p.fp_dPay q).add (.const _), ?_⟩
  refine p.bend_crop.mono fun y n => ?_
  have d := of_eventually_nhdsZ n
  have m := shell_sub (le_refl R) d.lt.le
  have e := d.rate_work (p.st.mono m) (q.mono m)
  rw [bend_zero] at e
  exact e

theorem slope_torque (d : Dry (res σ.ν g)) (e : Dry (linRes σ.ν g h)) (w : Wind) :
    Slope (fun s r => skin r (torque w σ.ν (bend g h s))) 0 := by
  refine ⟨fun r => skin r (dTorque w σ.ν g h), ?_, ?_⟩
  · unfold dTorque
    simp only [skin_add]
    simpa using (dry_press p.radii.2.le p.anchor.toLayer p.output' e w).add
      (dry_press p.radii.2.le p.var.layer p.output d w)
  · refine p.bend_crop.mono fun y n => ?_
    have v := of_eventually_nhdsZ n
    have t := v.upper.rate_torque (p.st.mono (shell_sub v.le v.lt.le)) w
    rw [bend_zero] at t
    exact t

end Run

/-! ## Reciprocity -/

def account (ν : Phase) (R r : K) (g j : LabTen) :=
  work ν R r g j - charge ν r g j

def fork (g h j : LabTen) (s t : K) := bend (bend g h s) j t

theorem fork_swap (g h j s t) : fork g h j s t = fork g j h t s :=
  add_right_comm ..

theorem Basin.box {R r : K} {ν} (p : Basin ν R r g) (u : Layer R r h) (v : Layer R r j) :
    Slope.Box (fun s t => action ν R r (fork g h j s t)) := by
  unfold Slope.Box Function.uncurry
  refine Basin.patch_action (R := R) (r := r) (ν := ν) (z := ((0:K),(0:K)))
    (F := fun s => fork g h j s.1 s.2)
    (by simpa [fork] using p) ?_
  simp only [fork,bend_eq]
  zpatch [p.patch,u.patch,v.patch]
  exact fun _ m => m.2

namespace Run
variable (p : Run σ R g h)
include p

theorem accounts (v : FitH σ R j) :
    Slope (fun s r => account σ.ν R r (bend g h s) j)
      (dWork R 1 σ.ν g h j - rebate σ g h j) := by
  apply (p.slope_work v.layer).sub
  have e := p.slope_charge (v.layer.stroke_still 0) (.of_forall fun _ => v)
  rwa [amount,dDrive_zero,pairW_flip,pairW_zero_l,mul_zero,add_zero] at e

theorem part (v : FitH σ R j) :
    ∀ᶠ y in side, ∀ᶠ s in nhdsZ 0,
      HasDifZ (fun t => action σ.ν R (rim y) (fork g h j s t)) 0 1
        (account σ.ν R (rim y) (bend g h s) j) := by
  refine p.bend_crop.mono fun y m => m.mono fun s d => ?_
  have n := d.stroke_bend (v.layer.mono (shell_sub le_rfl d.lt.le)) 0
  have e := Basin.rate_action (ν := σ.ν) (by simpa using d) n
  rw [bend_zero] at e
  exact e

theorem green (q : Run σ R g j) :
    dWork R 1 σ.ν g h j - dWork R 1 σ.ν g j h =
      3 * (1 + σ.d0) *
        (pairW (dmom σ g h) (dDrive σ j) - pairW (dmom σ g j) (dDrive σ h)) := by
  rw [mul_sub, sub_eq_sub_iff_sub_eq_sub]
  refine (p.accounts q.var).curl (q.accounts p.var) ?_
  filter_upwards [p.crop,p.part q.var,q.part p.var] with y d e f
  have m := shell_sub (le_refl R) d.lt.le
  refine ⟨_,d.box (p.var.layer.mono m) (q.var.layer.mono m),e,?_⟩
  simp only [fork_swap g h j]
  exact f

end Run

/-! ## Ward identities -/

open Wind
variable {w : Wind}

def owing (σ : Speed) (g : LabTen) (w : Wind) (f : WallTen) :=
  -(3 * (1+σ.d0) * pairW (w.drift (mom σ g)) f)

theorem Farm.overdue (p : Farm σ R g) {f} (e : owing σ g w f = 0) :
    pairW (w.drift (mom σ g)) f = 0 :=
  (mul_eq_zero.mp (neg_eq_zero.mp e)).resolve_left
    (mul_ne_zero (by norm_num) p.pos.ne')

theorem Farm.due (p : Farm σ R g) {f} (v : SignalW f)
    (e : dDrive σ j = w.drift f) : amount σ g j = owing σ g w f := by
  have a := w.anti (mom_signal p.toFitG).toSmoothW v.toSmoothW
  rw [amount,e,owing,eq_neg_of_add_eq_zero_right a, mul_neg]

theorem Farm.fp_due (p : Farm σ R g) (v : w.Aligns σ) (t : w.Test R 1 g j) :
    FP (fun r => charge σ.ν r g j) (owing σ g w (drive σ g)) := by
  rw [← p.due (drive_signal p.toFitG) (t.drives v p.toFitG)]
  exact p.fp_charge (t.speed_fit v p.toFitG)

structure Freeze (σ : Speed) (R : K) (g h : LabTen) : Prop extends Run σ R g h where
  fixed : dmom σ g h = 0

theorem Freeze.slope_due (p : Freeze σ R g h) (v : w.Aligns σ)
    {l} (t : w.Test R 1 g j) (z : w.Test R 1 h l) :
    Slope (fun s r => charge σ.ν r (bend g h s) (bend j l s))
      (owing σ g w (dDrive σ h)) := by
  have e := p.slope_charge (t.velocity.stroke_bend z.velocity 0)
    (p.fits.mono fun s i => (w.test_bend t z s).speed_fit v i)
  rwa [rebate,p.fixed,pairW_zero_l,mul_zero,zero_add,
    p.due (dDrive_signal p.var) (z.d_drives v p.var)] at e

theorem Basin.twist {ν r} (d : Basin ν R r g)
    (e : w.Helix ν) (t : w.Test R 1 g j) :
    charge ν r g j = skin r (torque w ν g) :=
  d.upper.twist e (t.mono (shell_sub d.le d.lt.le))

theorem Farm.twist (p : Farm σ R g) (v : w.Aligns σ) (e : w.Helix σ.ν)
    (d : Dry (res σ.ν g)) :
    pairW (w.drift (mom σ g)) (drive σ g) = 0 :=
  let t := w.test p.anchor.toLayer
  p.overdue ((p.fp_due v t).uniq (p.fp_torque d w) (p.crop.mono fun _ m => m.twist e t))

theorem Freeze.twist (p : Freeze σ R g h) (v : w.Aligns σ) (e : w.Helix σ.ν)
    (d : Dry (res σ.ν g)) (n : Dry (linRes σ.ν g h)) :
    pairW (w.drift (mom σ g)) (dDrive σ h) = 0 := by
  have t := w.test p.anchor.toLayer
  have z := w.test p.var.layer
  refine p.overdue ((p.slope_due v t z).uniq (p.slope_torque d n w) ?_)
  exact p.bend_crop.mono fun _ m => m.mono fun s i => i.twist e (w.test_bend t z s)

theorem Basin.period {ν r b} (d : Basin ν R r g)
    (t : (Wind.phase b).Test R 1 g j)
    (n : 0 < R → ∀ θ x, x ∈ shell R R → j θ x = 0) :
    charge ν r g j = pay ν R r g j := by
  rw [Wind.Test, phase_act] at t
  exact d.phase (t.mono (shell_sub le_rfl d.lt.le)) n

theorem Farm.ward {b} (p : Farm σ R g) (n : Neutral R b g) :
    3 * (1+σ.d0) * pairW (dPhase b (mom σ g)) (drive σ g) =
      -phasePair R g (res σ.ν g) b := by
  have t := phase_test b p.anchor.toLayer
  have e := (p.fp_due (phase_aligns b _) t).uniq (p.fp_pay t.velocity)
    (p.crop.mono fun _ m => m.period t (fun pos _ _ hx => n pos _ hx))
  rw [owing, phase_drift] at e
  exact neg_eq_iff_eq_neg.mp e

theorem Freeze.ward {b} (p : Freeze σ R g h) (n : Neutral R b g) (m : Neutral R b h) :
    3 * (1+σ.d0) * pairW (dPhase b (mom σ g)) (dDrive σ h) =
      -(phasePair R h (res σ.ν g) b + phasePair R g (linRes σ.ν g h) b) := by
  have t := phase_test b p.anchor.toLayer
  have z := phase_test b p.var.layer
  have e := p.slope_pay (t.velocity.stroke_bend z.velocity 0)
  have v := p.slope_due (phase_aligns b _) t z
  rw [owing, phase_drift] at v
  rw [bend_zero] at e
  rw [add_comm (phasePair ..)]
  refine neg_eq_iff_eq_neg.mp (v.uniq e ?_)
  refine p.bend_crop.mono fun _ f => f.mono fun s i =>
    i.period ((phase b).test_bend t z s) (fun pos θ x hx => ?_)
  rw [bend_eq,n pos θ hx,m pos θ hx]
  simp

end

section
open Wind

theorem detune [Environment] [Ext.EE.Theory] [WAction.Theory] [WAction.Skin.Theory]
    [LinearTheory] :
    DetuneTheory where
  drive_signal := drive_signal
  dDrive_signal := dDrive_signal
  mom_signal := mom_signal
  dmom_signal := dmom_signal
  output_res := output_res
  output_linRes := output_linRes
  div_res := div_res
  div_linRes := div_linRes
  track := track
  axial p _ := axial_laws p
  green p q r c d e := Run.green ⟨⟨p,c⟩,q,d⟩ ⟨⟨p,c⟩,r,e⟩
  ward p c := Farm.ward ⟨p,c⟩
  wardAxle p c d e := by
    rw [←spin_drift _ (mom_signal p).toSmoothW]
    exact Farm.twist ⟨p,c⟩ (spin_aligns e) (spin_helix _ _) d
  wardTime p c d := by
    rw [←pairW_add_l, ←clock_drift _ (mom_signal p).toSmoothW]
    exact Farm.twist ⟨p,c⟩ (clock_aligns _ _) (clock_helix _) d
  ward_var p q c d e := Freeze.ward ⟨⟨⟨p,c⟩,q,d⟩,e⟩
  wardAxle_var p q c d e m n h := by
    rw [←spin_drift _ (mom_signal p).toSmoothW]
    exact Freeze.twist ⟨⟨⟨p,c⟩,q,d⟩,e⟩ (spin_aligns h) (spin_helix _ _) m n
  wardTime_var p q c d e m n := by
    rw [←pairW_add_l, ←clock_drift _ (mom_signal p).toSmoothW]
    exact Freeze.twist ⟨⟨⟨p,c⟩,q,d⟩,e⟩ (clock_aligns _ _) (clock_helix _) m n
  wardShell := ward_shell

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Lab.Weigh.detune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh
