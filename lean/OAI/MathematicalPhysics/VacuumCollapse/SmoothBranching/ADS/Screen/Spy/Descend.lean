module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Oval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.TurboMute

/-!
# Extracting and reading time polynomials

Given a relation at one of the two stages, we approximate its field
(sum in compatible gauges) by a time polynomial on the inner side.
We must realize the coefficients as genuine stationary profiles,
with growth control; here we use the overlap and its neck expansions.
This step uses no smallness from the measurement relation
except to discard a tiny residual cosmological parameter variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Tests Scroll Neck

variable [Request] [Design] [Block]

structure Still (p : Pilot) (d : Page) : Prop where
  static : ∀ t x, d.1 (shiftT t x) = d.1 x
  constant : ∀ t, d.2.1 t = d.2.1 0
  knob : RegularZ p.width (d.2.1 0) Set.univ
  parity : ∀ n, d.2.1 0 (-n) = d.2.1 0 n
  cheap : ∃ q, ∀ n, Price q (d.2.1 0 n)
  scalar : d.2.2 = 0

/-- Snapshots (or combinations) of inner fields, stationary,
with control on a long overlap. -/
structure Frame (p : Pilot) (d : Page) : Prop extends Still p d where
  lifts : LiftsOn d.1 (room p)
  hol : ∀ x ∈ room p, Hol d.1 (discAF p.width x)
  symm : ∀ x ∈ room p, (d.1 x).IsSymm
  even : ∀ x ∈ room p, EvenAt d.1 x
  neck : ∀ n, Both spanGap (fun y => d.1 (beam 0 n y))

/-- After passing from the overlap to a single end. -/
structure Card (p : Pilot) (k : ℤ) (d : Page) : Prop extends Still p d where
  ear : Ear p.width p.width 1 k d.1
  symm : ∀ x ∈ extAF p.width, (d.1 x).IsSymm
  even : ∀ x ∈ extAF p.width, EvenAt d.1 x

variable {p : Pilot} {d d' : Page} {k : ℤ}

theorem Still.add (h : Still p d) (h' : Still p d') : Still p (d + d') where
  static t x := congrArg₂ (· + ·) (h.static t x) (h'.static t x)
  constant t := congrArg₂ (· + ·) (h.constant t) (h'.constant t)
  knob := h.knob.add h'.knob
  parity n := congrArg₂ (· + ·) (h.parity n) (h'.parity n)
  cheap :=
    let ⟨_, a⟩ := h.cheap
    let ⟨_, b⟩ := h'.cheap
    ⟨_, fun n => ((a n).mono (min_le_left ..)).add ((b n).mono (min_le_right ..))⟩
  scalar := by simp only [Prod.snd_add, h.scalar, h'.scalar, add_zero]

theorem Still.smul (h : Still p d) (c : K) : Still p (c • d) where
  static t x := congrArg (c • ·) (h.static t x)
  constant t := congrArg (c • ·) (h.constant t)
  knob := .smul (.const c) h.knob
  parity n := congrArg (c • ·) (h.parity n)
  cheap :=
    let ⟨_, hc⟩ := exists_price c
    let ⟨_, a⟩ := h.cheap
    ⟨_, fun n => hc.smul (a n)⟩
  scalar := by simp only [Prod.smul_snd, h.scalar, smul_zero]

theorem even_add {f g : Inn} {x} (hf : EvenAt f x) (hg : EvenAt g x) :
    EvenAt (f + g) x := by
  rw [EvenAt, Pi.add_apply, Pi.add_apply, hf, hg, mul_add, add_mul]

theorem Card.add [Tip.EarTheory] (h : Card p k d) (h' : Card p k d') : Card p k (d+d') :=
  ⟨h.toStill.add h'.toStill, h.ear.add h'.ear,
    fun x hx => (h.symm x hx).add (h'.symm x hx),
    fun x hx => even_add (h.even x hx) (h'.even x hx)⟩

namespace Frame
variable [Neck.ExpansionTheory]

theorem add (h : Frame p d) (h' : Frame p d') : Frame p (d+d') :=
  ⟨h.toStill.add h'.toStill, h.lifts.add h'.lifts, fun x hx => (h.hol x hx).add (h'.hol x hx),
    fun x hx => (h.symm x hx).add (h'.symm x hx),
    fun x hx => even_add (h.even x hx) (h'.even x hx),
    fun n => (h.neck n).add (h'.neck n)⟩

theorem smul (h : Frame p d) (c : K) : Frame p (c • d) :=
  ⟨h.toStill.smul c, .smul (.const c) h.lifts, fun x hx => .smul (.const c) (h.hol x hx),
    fun x hx => (h.symm x hx).smul c, fun x hx => by
      rw [Prod.smul_fst, EvenAt, Pi.smul_apply, Pi.smul_apply, h.even x hx,
        mul_smul_comm, smul_mul_assoc],
    fun n => (h.neck n).const_smul c⟩

theorem sub (h : Frame p d) (h' : Frame p d') : Frame p (d-d') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem zero : Frame p 0 :=
  ⟨⟨fun _ _ => rfl, fun _ => rfl, .const _, fun _ => rfl, ⟨0, fun _ => .zero⟩, rfl⟩,
   .const _, fun _ _ => .const _, fun _ _ => Matrix.isSymm_zero,
   fun _ _ => by simp [EvenAt], fun _ => .const span_gap _⟩

theorem sum {ι : Type} {s : Finset ι} {u : ι → Page}
    (h : ∀ i ∈ s, Frame p (u i)) : Frame p (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Frame

theorem Card.paid [AFTheory] [AxK.Theory] (h : Card p k d) (hp : p.Worthy) :
    ∃ r, Paid p.width r d := by
  obtain ⟨q, hq⟩ := h.ear.bounded
  obtain ⟨r, hr⟩ := h.cheap
  refine ⟨min (q - |(k:ℝ)| * p.width) r, h.ear.reg.lifts.mono (fun _ hx => hx.1),
    fun x hx => (h.ear.reg.hol x hx.1).mono (disc_sub hp.width hx.1),
    fun x hx => h.symm x hx.1,
    fun t _ => by rw [h.constant t]; exact h.knob, ?_, ?_, by rw [h.scalar]; exact .zero⟩
  · intro x hx
    obtain ⟨s, hs, hb, hx'⟩ := cost hp.width hx
    refine (hq.val hx.1 hx').mono ((min_le_left ..).trans ?_)

    linarith [mul_le_mul (le_abs_self (k:ℝ)) hb.le hs (abs_nonneg _)]
  · intro t _ n
    rw [h.constant t]
    exact (hr n).mono (min_le_right ..)

/-! ### Snapshots -/

def stamp (t : K) (x : KV 4) := ktx t (ksp x)

def snap (d : Page) (t : K) : Page :=
  (fun x => d.1 (stamp t x), fun _ => d.2.1 t, 0)

theorem stamp_beam (t T : K) (n : KS2) (y) :
    stamp t (beam T n y) = beam t n y := by rw [stamp, beam_space]; rfl

theorem stamp_self (x) : stamp (x 0) x = x := ktx_ksp _

theorem stamp_shift (t t' : K) (x) :
    stamp t (shiftT t' x) = stamp t x := by rw [stamp, shiftT, ksp_ktx, stamp]

theorem stamp_eq (t) (x) : stamp t x = shiftT (t - x 0) x := by
  simp only [stamp, shiftT, add_sub_cancel]

theorem srad_stamp (t) (x) : srad (stamp t x) = srad x := by
  simp only [srad_krad, stamp, ksp_ktx]

variable {x : KV 4} {t y : K}

theorem stamp_parity (t x) : stamp t (parity x) = parity (stamp t x) := by
  simp only [stamp, parity, ksp_ktx, ktx_zero]

theorem stamp_room (ht : t ∈ wait) (hx : x ∈ room p) : stamp t x ∈ room p := by
  constructor
  · rw [extAF, Set.mem_ofPred, srad_stamp]; exact hx.1
  exact (mem_wait.mp ht).ktx hx.2.ksp

theorem stamp_disc (t w x) : Set.MapsTo (stamp t) (discAF w x) (discAF w (stamp t x)) := by
  intro z hz
  rw [discAF, Set.mem_ofPred, srad_stamp, stamp, stamp, ← ktx_sub, ← ktx_smul, sub_self, mul_zero,
    ← ksp_sub, ← ksp_smul]
  exact High.zero.ktx (High.ksp hz)

theorem stamp_hol (t) (U) : Hol (stamp t) U :=
  fun _ h _ => (Arc.const t).ktx h.ksp

theorem lift_ktx {A R : Type} [Reps A R] {U : Set A} {f : A → K} {g : A → KV 3}
    (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun a => ktx (f a) (g a)) U := by
  apply LiftsOn.pi
  intro i
  induction i using Fin.cases with
  | zero => simp only [ktx_zero]; exact hf
  | succ i => simp only [ktx_succ]; exact hg.apply i

theorem stamp_lift (t U) : LiftsOn (stamp t) U :=
  lift_ktx (.const t) (.pi fun i => LiftsOn.id.apply i.succ)

/-- Room control of time evolution. -/
structure History (p : Pilot) (d : Page) : Prop where
  frame : ∀ t ∈ wait, Frame p (Spy.snap d t)
  time : ∀ x ∈ room p, Hol (fun t => (Spy.snap d t).1 x) wait
  knob : ∀ n, Hol (fun t => d.2.1 t n) wait
  price : ∀ x ∈ room p, ∀ t ∈ wait, Price (-1) ((Spy.snap d t).1 x)
  inner : ∀ x ∈ nook p.width, ∀ t ∈ wait, Price (2*life-600*lumen) ((Spy.snap d t).1 x)
  inner_knob : ∀ t ∈ wait, ∀ n, Price (2*life-600*lumen) (d.2.1 t n)

section

variable [ArcTheory] [AFTheory] [ToolsTheory] [AxK.Theory] [Cal.ZoomTheory] {X : Vec}

namespace Bend

theorem snap_time (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (hx : x ∈ room p) :
    Hol (fun t => (snap (writeOn s X) t).1 x) wait := by
  simp only [snap, stamp_eq]
  exact ((h.book hp s).time x hx).comp (.sub .id (.const _)) (fun _ ht =>
    mem_wait.mpr ((mem_wait.mp ht).sub (hx.2.apply 0)))

theorem snap_inner (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (hx : x ∈ nook p.width)
    (ht : t ∈ wait) :
    Price (2*life-500*lumen) ((snap (writeOn s X) t).1 x) := by
  simp only [snap, stamp_eq]
  exact (h.book hp s).inner _ hx _
    (mem_wait.mpr ((mem_wait.mp ht).sub ((nook_room hp hx).2.apply 0)))

theorem snap_price (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (hx : x ∈ room p)
    (ht : t ∈ wait) : Price 0 ((snap (writeOn s X) t).1 x) := by
  have hz := stamp_room ht hx
  have hg := (Sound.pilot_crisp ⟨hp.toGood, le_rfl⟩ hz.1).price
  simpa [field, snap] using ((h.book hp s).crisp _ hz).price.sub hg

end Bend

variable [Neck.ExpansionTheory] [NeckTheory] [FamilyTheory] [Tip.EarTheory] [EarOpsTheory]

theorem Bend.snap_frame (h : Bend p X) (hp : p.Worthy) (s : Shelf p)
    (ht : t ∈ wait) : Frame p (snap (writeOn s X) t) := by
  have hc := wait_sub ht
  have hb := h.book hp s
  exact ⟨⟨fun u x => by simp only [snap, stamp_shift], fun _ => rfl,
      s.property.adjustment t hc, s.property.parity t hc, ⟨_, s.property.cost t hc⟩, rfl⟩,
    hb.lifts.comp (stamp_lift t _) (fun _ => stamp_room ht),
    fun _ hx => (hb.hol _ (stamp_room ht hx)).comp (stamp_hol ..) (stamp_disc ..),
    fun _ hx => hb.symm _ (stamp_room ht hx),
    fun _ hx => by simp only [snap, EvenAt, stamp_parity]; exact hb.even _ (stamp_room ht hx),
    fun n => by simp only [snap, stamp_beam]; exact h.both_write hp s ht n⟩

theorem Stage.history {σ : Type} [Fintype σ] {J : Tests} {s : σ → Shelf p} {X : σ → Vec}
    {a : σ → K} (h : Stage J k s X a) (hp : p.Worthy) :
    History p (record s X a) := by
  have hs (t : K) :
      snap (record s X a) t = ∑ i, a i • snap (writeOn (s i) (X i)) t := by
    apply Prod.ext
    · funext x
      simp only [record, settled, snap, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply]
      rfl
    · refine Prod.ext (funext fun x => ?_) ?_ <;>
        simp [record, settled, snap, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
  have hg (t) (x) : (snap (record s X a) t).1 x =
      ∑ i, a i • (snap (writeOn (s i) (X i)) t).1 x := by
    simp only [hs, Prod.fst_sum, Finset.sum_apply]; rfl
  have hf (t n) : (record s X a).2.1 t n = ∑ i, a i • ((s i).val.a t).1 n := by
    simp only [record, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]; rfl
  constructor
  · intro t ht
    rw [hs]
    exact .sum fun i _ => ((h.bend i).snap_frame hp (s i) ht).smul _
  · intro x hx
    simp only [hg]
    exact .sum fun i _ => .smul (.const _) ((h.bend i).snap_time hp (s i) hx)
  · intro n
    simp only [hf]
    exact .sum fun i _ => .smul (.const _) (((s i).property.wide_a n).mono wait_sub)

  · intro x hx t ht
    rw [hg]
    exact .sum fun i _ => ((h.pay.apply i).smul ((h.bend i).snap_price hp _ hx ht)).mono (by simp)
  · intro x hx t ht
    rw [hg]
    exact .sum fun i _ => ((h.pay.apply i).smul ((h.bend i).snap_inner hp _ hx ht)).mono (by zprice [])
  · intro t ht n
    rw [hf]
    exact .sum fun i _ =>
      ((h.pay.apply i).smul ((s i).property.cost t (wait_sub ht) n)).mono (by zprice [])

end

/-! ### Passing to a single end

We know a coefficient at time degree j has price j times
the overlap length near the far side. After dividing by
the desired growth power, cut off the negative tail (using
`mute`). On the near side this change gains one further
power. Thus with a target total degree k, imposing growth
k-j is compatible with degree k+1 errors.
-/

def heading (x : KV 4) := KSph.toSph (ksp x)

def radial (m : ℕ) (d : Page) (n : KS2) (y : K) :=
  y^m • d.1 (beam 0 n y)

def trim (m : ℕ) (d : Page) : Page :=
  (fun x => srad x ^ m • mute spanGap (radial m d (heading x)) (srad x)⁻¹, d.2)

variable {m : ℕ}

theorem heading_val {x} (hx : srad x ≠ 0) :
    (heading x).1 = (srad x)⁻¹ • ksp x := by
  rw [srad_krad] at hx ⊢
  exact KSph.val_toSph (mt krad_eq_zero.mpr hx)

theorem heading_beam (n : KS2) (hy : 0 < y) : heading (beam 0 n y) = n := by
  apply Subtype.ext
  rw [heading_val, beam_rad hy, inv_inv, beam_space, smul_smul,
    mul_inv_cancel₀ hy.ne', one_smul]
  rw [beam_rad hy]
  exact inv_ne_zero hy.ne'

theorem heading_encode (x) : beam 0 (heading x) (srad x)⁻¹ = stamp 0 x := by
  simpa [stamp_beam, heading] using congrArg (stamp 0) (beam_encode x)

theorem trim_still (h : Frame p d) : Still p (trim m d) := by
  refine ⟨?_, h.constant, h.knob, h.parity, h.cheap, h.scalar⟩
  intro t x
  simp only [trim, srad_krad, heading, shiftT, ksp_ktx]

theorem room_encode (hx : x ∈ extAF p.width)
    (h : High 0 (spanGap / (srad x)⁻¹)) :
    beam 0 (heading x) (srad x)⁻¹ ∈ room p := by
  rw [heading_encode]
  have hm : High (-reach) (srad x) := by
    zprice [h]
  rw [srad_krad, high_krad_iff] at hm
  exact ⟨by rw [extAF, Set.mem_ofPred, srad_stamp]; exact hx,
    High.zero.ktx hm⟩

section
variable [Neck.ExpansionTheory] [NeckTheory]

namespace Frame

theorem both_radial (h : Frame p d) (n : KS2) : Both spanGap (radial m d n) :=
  ((Both.id span_gap).pow _).smul (h.neck n)

variable [AFTheory]

theorem trim_map (h : Frame p d) (hp : p.Worthy)
    (L : KMat 4 4 →ₗ[K] KMat 4 4) (hx : x ∈ extAF p.width)
    {z} (hr : srad z = srad x)
    (he : ∀ y, beam 0 (heading x) y ∈ room p →
      L (d.1 (beam 0 (heading x) y)) = d.1 (beam 0 (heading z) y)) :
    L ((trim m d).1 x) = (trim m d).1 z := by
  have he' (y) (hy : beam 0 (heading x) y ∈ room p) :
      L (radial m d (heading x) y) = radial m d (heading z) y := by
    rw [radial, map_smul, he y hy, radial]
  simp only [trim, map_smul, hr]
  rw [(h.both_radial _).mute_map L
    (fun _ hy => he' _ (beam_room mem_disc_self hy _)) (mon_pos _)
    (inv_pos.mpr (srad_pos hp.width hx)) (fun hy => he' _ (room_encode hx hy))]

theorem trim_symm (h : Frame p d) (hp : p.Worthy) (hx : x ∈ extAF p.width) :
    ((trim m d).1 x).IsSymm :=
  h.trim_map hp (Matrix.transposeLinearEquiv _ _ K K).toLinearMap hx rfl
    (fun _ hy => h.symm _ hy)

variable [AxK.Theory]

theorem trim_even (h : Frame p d) (hp : p.Worthy) (hx : x ∈ extAF p.width) :
    EvenAt (trim m d).1 x := by
  let L := (LinearMap.mulRight K parityM).comp (LinearMap.mulLeft K parityM)
  refine (h.trim_map hp L hx (srad_parity x) (fun y hy => ?_)).symm
  have he : beam 0 (heading (parity x)) y = parity (beam 0 (heading x) y) := by
    have hr := (srad_pos hp.width hx).ne'
    have hrad : srad (parity x) ≠ 0 := by rw [srad_parity]; exact hr
    rw [beam, beam, heading_val hrad, heading_val hr, srad_parity]
    simp only [parity, ksp_ktx, ktx_zero, smul_neg]
  rw [he]
  exact (h.even _ hy).symm

end Frame

end

section

variable [AxK.Theory] [AFTheory]

theorem heading_high {z} {w s : ℝ} (hw : 0 ≤ w) (hr : ExactPrice (-s) (srad x))
    (hz : z ∈ discAF w x) :
    High w ((heading z).1 - (heading x).1) := by
  have hz' := cost_discAF hr hw hz
  rw [discAF_eq hr, mem_disc] at hz
  have hd : High (w-s) (srad z - srad x) :=
    let ⟨_, hh, h⟩ := hz
    (price_srad_sub h).high hh
  have he : (heading z).1 - (heading x).1 =
      (srad z)⁻¹ • (ksp (z-x) - (srad z - srad x) • (heading x).1) := by
    rw [heading_val hz'.ne_zero, heading_val hr.ne_zero, ksp_sub, sub_smul,
      smul_inv_smul₀ hr.ne_zero, sub_sub_sub_cancel_right,
      smul_sub, inv_smul_smul₀ hz'.ne_zero]
  rw [he]
  zprice [hz', hz.ksp, hd, sphere_unit (heading x)]

namespace Frame

variable [Neck.ExpansionTheory] [NeckTheory] [FamilyTheory] [ArcTheory] [ElemTheory]

theorem trim_hol (h : Frame p d) (hp : p.Worthy) (hx : x ∈ extAF p.width) :
    Hol (trim m d).1 (discAF p.width x) := by
  obtain ⟨s, _, hr⟩ := exists_cost hp.width hx
  intro z hz hm
  have hr' (t) (ht : t ∈ delta) := cost_discAF hr hp.width (hm ht)
  have ha : Arc (fun t => srad (z t)) :=
    hol_srad (hr.low.mono (show -s ≤ p.width - s by linarith [hp.width])) hz (by
      rw [← discAF_eq hr]; exact hm)
  have hay : Arc (fun t => (srad (z t))⁻¹) :=
    ha.inv (fun _ ht => (hr' _ ht).price) (hr' _ zero_mem_delta).low
  refine (ha.pow m).smul
    (arc_mute (fun _ _ => h.both_radial _) (mon_pos _) ?_ ?_ hay
      (fun _ ht => inv_pos.mpr (srad_pos hp.width (discAF_subset hp.width hx (hm ht))))
      (fun t ht => (hr' t ht).inv) ?_)
  · intro t _; rw [div_self span_ne]; exact .one
  · intro y hy
    have had : Arc (fun t => (heading (z t)).1) :=
      (hay.smul hz.ksp).congr fun t ht => (heading_val (hr' t ht).ne_zero).symm
    exact .smul (.const _) (h.hol _ (beam_room mem_disc_self hy (heading x))
      ((Arc.const _).ktx (.smul (.const _) had))
      (fun _ ht => cone_inc hy (heading x) _ _ (heading_high hp.width hr (hm ht))))

  · intro he
    have hm' := room_encode hx (by zprice [hr, hr' 0 zero_mem_delta, he])
    rw [heading_encode] at hm'
    simp only [radial, heading_encode]
    exact (hay.pow _).smul (h.hol _ hm' (stamp_hol _ _ hz hm)
      (fun _ ht => stamp_disc _ _ _ (hm ht)))

end Frame
end

namespace Frame

/-- Raw coefficient price, uniform throughout the overlap. -/
def Light (p : Pilot) (q : ℝ) (d : Page) : Prop :=
  ∀ x ∈ room p, Price q (d.1 x)

variable {q : ℝ}

theorem Light.radial_price (h : Light p q d) (n : KS2) (y) (hy : y ∈ belt spanGap) :
    Price q (radial m d n y) :=
  (((hy.2.1.price.pow _).smul (h _ (beam_room mem_disc_self hy n)))).mono (by simp)

variable [AxK.Theory] [AFTheory] [Neck.ExpansionTheory] [NeckTheory] [FamilyTheory]

theorem trim_lifts (h : Frame p d) (hp : p.Worthy) (hl : Light p q d) :
    LiftsOn (trim m d).1 (extAF p.width) := by
  have hr := model_srad.lifts.mono (Set.subset_univ (extAF p.width))
  have hy := hr.inv (fun _ hx => (srad_pos hp.width hx).ne')
  refine (hr.pow m).smul (lifts_mute (.const spanGap) (fun x _ => h.both_radial (heading x)) ?_
    (fun _ _ => mon_pos _) ⟨q, fun _ _ => hl.radial_price _⟩ hy
    (fun _ hx => inv_pos.mpr (srad_pos hp.width hx)) ?_)
  · let U := extAF p.width ×ˢ belt spanGap
    have hl : LiftsOn (fun x => (heading x).1) (extAF p.width) :=
      (hy.smul (.pi fun (i : Fin 3) => LiftsOn.id.apply i.succ)).congr
        fun _ hx => (heading_val (srad_pos hp.width hx).ne').symm
    have hyr := (LiftsOn.id (U := U)).snd.inv (fun _ hv => hv.2.1.ne')

    have hb : LiftsOn (fun v => beam 0 (heading v.1) v.2) U :=
      lift_ktx (.const _) (hyr.smul (hl.comp LiftsOn.id.fst (fun _ hv => hv.1)))
    exact (LiftsOn.id.snd.pow m).smul
      (h.lifts.comp hb (fun _ hv => beam_room mem_disc_self hv.2 _))
  · simp only [radial, heading_encode]
    exact ((hy.mono (fun _ hx => hx.1)).pow m).smul
      (h.lifts.comp (stamp_lift _ _) (fun x hx => heading_encode x ▸ room_encode hx.1 hx.2))

theorem card [Tip.EarTheory] [ArcTheory] [ElemTheory]
    (h : Frame p d) (hp : p.Worthy) (hl : Light p q d) (m : ℕ) :
    Card p m (trim m d) := by
  have hs := trim_still (m := m) h
  refine ⟨hs, ?_, fun _ => h.trim_symm hp, fun _ => h.trim_even hp⟩
  refine ⟨⟨h.trim_lifts hp hl, fun _ => h.trim_hol hp⟩, fun x _ t => hs.static t x, ⟨q, ?_⟩, ?_,
    fun _ hx _ => h.trim_hol hp hx⟩
  · rw [boundAF_iff hp.width]
    intro x hx
    have hr := srad_pos hp.width hx
    simp only [trim, zpow_neg, zpow_natCast, inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
    apply (h.both_radial _).price_mute (hl.radial_price _) (inv_pos.mpr hr)
    intro he
    obtain ⟨s, hs, hx'⟩ := exists_cost hp.width hx
    have h0 : Price 0 (srad x)⁻¹ := by zprice [hs, hx']
    exact ((h0.pow _).smul (hl _ (room_encode hx he))).mono (by simp)
  · intro n
    refine (h.both_radial (m := m) n).end_mute.congr fun y hy => ?_
    simp only [Ear.ray, one_div]
    rw [← beam]
    simp only [trim, heading_beam n hy.1, beam_rad hy.1, zpow_neg, zpow_natCast,
      inv_smul_smul₀ (pow_ne_zero _ (inv_ne_zero hy.1.ne')), inv_inv]

omit [FamilyTheory] [AxK.Theory] [AFTheory] in
private theorem delta_mute (h : Frame p d) (hl : Light p q d) (n : KS2) (m : ℕ)
    (hy : 0 < y) {r} (hr : 0 < r) (he : Price r (spanGap / y)) :
    Price (q + m * (reach - lumen) + r)
      (mute spanGap (radial m d n) y - radial m d n y) := by
  let f := fun u => radial m d n (spanGap / u)
  have hb := h.both_radial (m := m) n
  have hf : Both spanGap f := hb.reflect (mon_pos _)
  have hp : ∀ u ∈ belt 0, Price (q + m * (reach-lumen)) (mute spanGap f u) := by
    intro u hu
    rw [mute_high _ _ hu.2.1]
    refine hf.price_outer (fun q' hq => ⟨lumen, by zprice [], fun v hv hn => ?_⟩) u hu
    have hy' : Price (reach-lumen) (spanGap/v) := by zprice [hn]
    refine ((hy'.pow m).smul (hl _
      (beam_room mem_disc_self (belt_reflect (mon_pos _) hv) n))).mono ?_
    linarith
  rw [hb.mute_split (mon_pos _) hy (he.high hr), add_sub_cancel_left,
    ← hb.coeff_mute le_rfl, hb.coeff_mute_reflect (mon_pos _) hy]
  simpa using (price_pad y).smul ((hf.end_mute.price_sub_log_end hp
    (mem_belt_zero.mpr ⟨div_pos (mon_pos _) hy, he.high hr⟩) he).sub_symm)

omit [FamilyTheory] in
theorem trim_approx (h : Frame p d) (hp : p.Worthy) (hl : Light p q d)
    (m : ℕ) (hx : x ∈ nook p.width) :
    Price (q + (m+1)*(reach-2*lumen)) (d.1 x - (trim m d).1 x) := by
  obtain ⟨s, _, hs, hx'⟩ := cost hp.width hx
  have hr := srad_pos hp.width hx.1
  have hm := h.delta_mute hl (heading x) m (inv_pos.mpr hr)
    (show 0 < reach-s by zprice [hs, hp.width_hi]) (by zprice [hx'])
  have he := (hx'.price.pow m).smul hm.sub_symm
  rw [smul_sub, radial, heading_encode, stamp_eq, h.static, inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ hr.ne')] at he
  have hsl : s ≤ lumen := by zprice [hs, hp.width_hi]
  exact he.mono (by
    linarith [mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg m),
      show 0 < lumen by zprice []])

end Frame

/-! ### Reconstruction of the page -/

/-- Multiply by a power of time. We use this on pages with
zero scalar entry. -/
def power (j : ℕ) (d : Page) : Page :=
  (fun x => (x 0)^j • d.1 x, fun t => t^j • d.2.1 t, 0)

theorem power_add (j : ℕ) (a b : Page) :
    power j (a+b) = power j a + power j b := by
  simp [power, smul_add]
  exact ⟨rfl, rfl⟩

theorem Paid.power {w q : ℝ} (h : Paid w q d) (j : ℕ) :
    Paid w (q - j*w) (power j d) where
  lift := .smul ((LiftsOn.id.apply 0).pow j) h.lift
  hol x hx := .smul (fun _ a _ => (a.apply 0).pow j) (h.hol x hx)
  symm x hx := (h.symm x hx).smul _
  knob t ht := .smul (.const _) (h.knob t ht)
  price x hx :=
    (((hx.2.price.apply 0).pow j).smul (h.price x hx)).mono (by linarith)
  price_knob t ht n :=
    ((ht.price.pow j).smul (h.price_knob t ht n)).mono (by linarith)
  scalar := .zero

def Affordable (p : Pilot) (d : Page) : Prop := ∃ r, Paid p.width r d

namespace Affordable

theorem add (h : Affordable p d) (g : Affordable p d') : Affordable p (d+d') :=
  let ⟨_, hh⟩ := h
  let ⟨_, hg⟩ := g
  ⟨_, (hh.mono (min_le_left ..)).add (hg.mono (min_le_right ..))⟩

theorem sub (h : Affordable p d) (g : Affordable p d') : Affordable p (d-d') :=
  let ⟨_, hh⟩ := h
  let ⟨_, hg⟩ := g
  ⟨_, (hh.mono (min_le_left ..)).sub (hg.mono (min_le_right ..))⟩

theorem power (h : Affordable p d) (j : ℕ) : Affordable p (power j d) :=
  let ⟨_, hh⟩ := h
  ⟨_, hh.power j⟩

end Affordable

variable [AFTheory] [AxK.Theory]

theorem Card.affordable (h : Card p k d) (hp : p.Worthy) : Affordable p d :=
  h.paid hp

namespace History

variable [ArcTheory] [Neck.ExpansionTheory] [NeckTheory] [FamilyTheory] [Tip.EarTheory]
  [ElemTheory]

theorem freeze (h : History p d) (hp : p.Worthy) (hd : Affordable p d)
    (hs : Price (quota 2) d.2.2) :
    ∃ a, Card p 2 a ∧ Paid p.width (quota 2) (d - a) := by
  have h0 := h.frame 0 mem_disc_self
  have hl : Frame.Light p (-1) (snap d 0) := fun _ hx => h.price _ hx 0 mem_disc_self
  have hc := h0.card hp hl 2
  obtain ⟨_, ha⟩ := hd.sub (hc.affordable hp)
  have hw : -reach < -p.width := by zprice [hp.width_hi]
  refine ⟨_, hc, ha.improve ?_ ?_ ?_⟩
  · intro x hx
    have hh := h.time _ (nook_room hp hx)
    have ht := hx.2.price.apply 0
    have he := hh.price_sub_disc (h.inner x hx) (mem_wait.mpr (ht.high hw)) mem_disc_self
      (by simpa only [sub_zero] using ht : Price (-p.width) (x 0-0))
    have he' : Price (quota 2) (d.1 x - (snap d 0).1 x) := by
      simpa only [snap, stamp_self] using he.mono (show quota 2 ≤ _ by rw [quota_two]; zprice [hp.width_hi])
    exact he'.sub_trans ((h0.trim_approx hp hl 2 hx).mono (by rw [quota_two]; push_cast; zprice []))

  · intro t ht n
    exact ((h.knob n).price_sub_disc (fun t ht => h.inner_knob t ht n)
      (mem_wait.mpr (ht.mono hw.le)) mem_disc_self (ht.price.sub .zero)).mono
      (by rw [quota_two]; zprice [hp.width_hi])
  · simpa only [Prod.snd_sub, hc.scalar, sub_zero]

theorem quadratic (h : History p d) (hp : p.Worthy) (hd : Affordable p d)
    (hs : Price (quota 4) d.2.2) :
    ∃ a b c, Card p 4 a ∧ Card p 3 b ∧ Card p 2 c ∧
      Paid p.width (quota 4) (d - (a + power 1 b + power 2 c)) := by
  have hr : -reach < 0 := neg_lt_zero.mpr reach_pos
  have h0 := h.frame 0 mem_disc_self
  have h1 := h.frame 1 (mem_wait.mpr (Price.one.high hr))
  have h2 := h.frame (-1) (mem_wait.mpr ((Price.one.high hr).neg))
  have hf : Frame p (first (snap d)) := (h1.sub h2).smul _
  have hg : Frame p (second (snap d)) := ((h1.add h2).smul _).sub h0
  have h0' : Frame.Light p (-1) (snap d 0) := fun _ hx => h.price _ hx 0 mem_disc_self
  have hf' : Frame.Light p (-1 - -reach) (first (snap d)) :=
    fun x hx => (time_nodes (h.time x hx) (h.price x hx) hr).1
  have hg' : Frame.Light p (-1 - 2*(-reach)) (second (snap d)) :=
    fun x hx => (time_nodes (h.time x hx) (h.price x hx) hr).2.1
  have ha := h0.card hp h0' 4
  have hb := hf.card hp hf' 3
  have hc := hg.card hp hg' 2

  obtain ⟨_, hs'⟩ := hd.sub (((ha.affordable hp).add ((hb.affordable hp).power 1)).add
    ((hc.affordable hp).power 2))
  have hw : -reach < -p.width := by zprice [hp.width_hi]
  have hw' := neg_nonpos.mpr hp.width
  have htay : quota 4 ≤ (2*life-600*lumen) + 3*(-p.width - -reach) := by
    rw [quota_four]; zprice [hp.width_hi]
  refine ⟨_, _, _, ha, hb, hc, hs'.improve ?_ ?_ ?_⟩
  · intro x hx
    have ht := hx.2.price.apply 0
    have he := ((time_nodes (h.time x (nook_room hp hx)) (h.inner x hx) hr).2.2 hw hw' ht).mono htay
    rw [show (snap d (x 0)).1 x = d.1 x by simp [snap, stamp_self]] at he
    apply he.sub_trans
    simp only [Prod.fst_add, power, Pi.add_apply, pow_one]
    rw [add_sub_add_comm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine Price.add (.add ((h0.trim_approx hp h0' 4 hx).mono ?_)
      ((ht.smul (hf.trim_approx hp hf' 3 hx)).mono ?_))
      (((ht.pow 2).smul (hg.trim_approx hp hg' 2 hx)).mono ?_)
    all_goals rw [quota_four]; push_cast; zprice [hp.width_hi]
  · intro t ht n
    have he := ((time_nodes (h.knob n) (fun t h' => h.inner_knob t h' n) hr).2.2 hw hw' ht.price).mono htay
    simpa only [Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add, Pi.sub_apply, Pi.add_apply,
      power, pow_one] using! he
  · simpa [power, ha.scalar]

end History

end

/-!
## Reading from a polynomial

For an inner polynomial solution to the linearized problem with no
measured response (all up to some price error), take the highest
coefficient. Applying the stationary detection theorem to it,
peel off a polynomial gauge action and drop one degree. This costs
very little in accuracy, and the gauge actions are invisible in the
curvature constant term. We do this through degree two as needed
for both stages of reconstruction.
-/
section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd
open Tests Scroll Cal

variable [Request] [Design] [Block]
variable {p : Pilot} {k : ℤ} {d : Page} {q : ℝ}

/-! ### Polynomial gauges -/

def kick (i : ℕ) (X : Vec) : Vec :=
  fun x => (x 0)^i • X x

/-- Cross term in the Jacobian (up to a time power). -/
def side (i : ℕ) (X : Vec) (x : KV 4) : KMat 4 4 :=
  Matrix.of fun a b => ((i:K)*((Pi.single b 1 : KV 4) 0)) • X x a

def cross (p : Pilot) (i : ℕ) (X : Vec) (x : KV 4) :=
  (side i X x)ᵀ * p.g x + p.g x * side i X x

def carry (p : Pilot) (i : ℕ) (X : Vec) : Page :=
  (- (fun x => cross p i X (stamp 0 x)), 0, 0)

variable {X : Vec} {x : KV 4} {e : ℝ}
variable [AFTheory] [AxK.Theory]

namespace Rod
variable (h : Rod p.width k e X)
include h

theorem staff (hp : p.Worthy) : ∃ r, Staff p.width r X := by
  refine ⟨e - |(k:ℝ)| * p.width, regularAF hp.width h.ear.reg, ?_, h.screen⟩
  intro x hx
  obtain ⟨s, hs, hs', hr⟩ := cost hp.width hx
  exact (h.bound.val hx.1 hr).mono
    (by linarith [mul_le_mul (le_abs_self (k:ℝ)) hs'.le hs (abs_nonneg _)])

theorem kick_staff (hp : p.Worthy) (i) : ∃ r, Staff p.width r (kick i X) := by
  obtain ⟨r, h⟩ := h.staff hp
  have ht : RegAF p.width (fun x => x 0 ^ i) :=
    ⟨(LiftsOn.id.apply _).pow _, fun _ _ _ a _ => (a.apply _).pow _⟩
  exact ⟨_, (regularAF hp.width ht).smul h.reg,
    fun x hx => ((hx.2.price.apply _).pow _).smul (h.price x hx),
    fun t n => by rw [kick, h.fixed, smul_zero]⟩

omit [AFTheory]

theorem side_parity (hx : x ∈ extAF p.width) (i) :
    side i X (parity x) = parityM * side i X x * parityM := by
  ext a b
  simp only [side, Matrix.of_apply, h.even x hx]
  rw [← parityM_mulVec]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [parityM, keta, Pi.single_apply, Matrix.mulVec_diagonal, ha, hb, eq_comm (a := 0) (b := b)]

omit [AxK.Theory] in
theorem carry_eq (hp : p.Worthy) (hx : x ∈ extAF p.width) (i) :
    (carry p i X).1 x = -cross p i X x := by
  simp only [carry, cross, side, stamp_eq, h.ear.sta _ hx (0 - x 0), (hp.toric x hx).time (0 - x 0), Pi.neg_apply]

theorem carry_even (hp : p.Worthy) (hx : x ∈ extAF p.width) (i) :
    EvenAt (carry p i X).1 x := by
  have hy : parity x ∈ extAF p.width := by rw [extAF, Set.mem_ofPred, srad_parity]; exact hx
  have he (A : KMat 4 4) : parityM * (parityM * A) = A := by
    rw [← mul_assoc, parityM_mul_self, one_mul]
  rw [EvenAt, h.carry_eq hp hx, h.carry_eq hp hy, cross, cross, h.side_parity hx, hp.even x hx]
  simp only [Matrix.transpose_mul, transpose_parityM, mul_neg, neg_mul, mul_add, add_mul, mul_assoc, he]

variable [Tip.EarTheory]

omit [AxK.Theory] in
theorem ear_side (i) : Ear p.width p.width 1 k (side i X) :=
  .matrix fun a _ => (h.ear.apply a).const_smul _

theorem card_carry [EarOpsTheory] (hp : p.Worthy) (i) : Card p k (carry p i X) := by
  refine ⟨⟨fun _ _ => by simp only [carry, Pi.neg_apply, stamp_shift], fun _ => rfl, .const _,
    fun _ => rfl, ⟨0, fun _ => .zero⟩, rfl⟩, ?_, ?_, fun _ hx => h.carry_even hp hx _⟩
  · suffices he : Ear p.width p.width 1 k (cross p i X) from
      he.neg.congr (tune hp.width) (fun _ hx => (h.carry_eq hp hx _).symm)

    have hs := h.ear_side i
    have hg := pilot_ear hp.toGood
    refine .matrix fun a b => ?_
    simp only [cross, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Ear.add (.sum fun l _ => ?_) (.sum fun l _ => ?_)
    · simpa only [add_zero] using (hs.entry l a).mul (hg.entry l b)
    · simpa only [zero_add] using (hg.entry a l).mul (hs.entry l b)
  · intro x hx
    rw [h.carry_eq hp hx, Matrix.IsSymm, cross, Matrix.transpose_neg, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hp.symm x hx,
      add_comm]

end Rod

variable [Tip.EarTheory] [ArcTheory]

omit [AxK.Theory] [AFTheory] in
theorem Rod.kick_jac (h : Rod p.width k e X) (hp : p.Worthy)
    (hx : x ∈ extAF p.width) (i : ℕ) :
    Jac (kick (i+1) X) x = (x 0)^(i+1) • Jac X x + (x 0)^i • side (i+1) X x := by
  let t (x : KV 4) := x 0
  have ht : HolAt t x := ⟨0, fun _ ha _ => ha.apply _⟩
  have hd (v) : difZ t x v = v 0 :=
    (HolAt.id.difZ_linear ((LinearMap.proj 0 : KV 4 →ₗ[K] K)) v).trans (by rw [difZ_id];rfl)
  ext a b
  simp only [side, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
  change difZ (fun x => t x ^ (i+1) * X x a) x (Pi.single b 1) =
    (x 0)^(i+1) • difZ (fun x => X x a) x (Pi.single b 1) + _
  rw [(ht.pow _).difZ_mul ((h.ear.apply _).holAt hp.width x hx), ht.difZ_pow, hd,
      Nat.add_sub_cancel]
  simp only [t, smul_eq_mul]
  ring

variable [ToolsTheory] [ZoomTheory]

omit [AxK.Theory] [ToolsTheory] in
theorem Rod.kick_lie (h : Rod p.width k e X) (hp : p.Worthy)
    (hx : x ∈ nook p.width) (i : ℕ) :
    (lie p (kick (i+1) X)).1 x =
      (x 0)^(i+1) • (lie p X).1 x + (x 0)^i • cross p (i+1) X x := by
  have hn := (Sound.pilot (width_pos hp) ⟨hp.toGood, le_rfl⟩).nice hx
  change EE.Spot.lieCov _ _ _ = _ • EE.Spot.lieCov _ _ _ + _
  rw [lie_eval hn, lie_eval hn, h.kick_jac hp hx.1, kick,
    (niceM_zoom.mp hn).difZ_dir_smul]
  simp only [cross, Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_add]
  abel

variable [KCartDiff] [EarOpsTheory]

theorem Rod.peel (h : Rod p.width k e X) (hp : p.Worthy) (hd : Affordable p d)
    (he : Paid p.width q (d - lie p X)) (i : ℕ) :
    Paid p.width (q-(i+1)*p.width)
      (power (i+1) d - power i (carry p (i+1) X) - lie p (kick (i+1) X)) := by
  have hc := (h.card_carry hp (i+1)).affordable hp
  obtain ⟨_, hs⟩ := h.kick_staff hp (i+1)
  obtain ⟨_, ha⟩ := ((hd.power (i+1)).sub (hc.power i)).sub
    ⟨_, hs.lie_paid (width_pos hp) ⟨hp.toGood, le_rfl⟩⟩
  have he' := he.power (i+1)
  push_cast at he'
  refine ha.improve ?_ ?_ ?_
  · intro x hx
    simp only [Prod.fst_sub, power, Pi.sub_apply]
    rw [h.kick_lie hp hx, h.carry_eq hp hx.1]
    have hp' := he'.price _ hx
    simp only [power, Prod.fst_sub, Pi.sub_apply, smul_sub] at hp'
    convert hp' using 1
    rw [smul_neg]
    abel
  · intro t ht n
    simpa [power, lie, carry] using he'.price_knob t ht n
  · simp only [power, lie, Prod.snd_sub, sub_zero]
    exact .zero

end

open ZoomCalc hiding wide
open AxK Ext SS Kiosk Cal
open Tests Scroll
open scoped Matrix FastAdd

variable [Request] [Design] [Block]
variable {p : Pilot} {k : ℤ} {d : Page} {q e : ℝ} {J : Tests}

/-! ### Isolation of top coefficient -/

theorem later_add (a b : Page) : later 1 (a+b) = later 1 a + later 1 b := rfl

namespace Still

theorem shifted (h : Still p d) : later 1 d = d :=
  Prod.ext (funext (h.static 1)) (Prod.ext (funext fun t =>
    (h.constant _).trans (h.constant t).symm) rfl)

theorem power_zero (h : Still p d) : power 0 d = d := by
  simp only [power, pow_zero, one_smul, ← h.scalar]

theorem one (h : Still p d) : later 1 (power 1 d) = power 1 d + d := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun t => ?_) ?_)
  · change ((shiftT 1 x) 0)^1 • d.1 (shiftT 1 x) = (x 0)^1 • d.1 x + d.1 x
    rw [h.static, shiftT, ktx_zero, pow_one, pow_one, add_smul, one_smul]
  · change (t+1)^1 • d.2.1 (t+1) = t^1 • d.2.1 t + d.2.1 t
    rw [pow_one, pow_one, h.constant (t+1), h.constant t, add_smul, one_smul]
  · simp [power, later, h.scalar]

theorem two (h : Still p d) :
    later 1 (power 2 d) = power 2 d + power 1 d + power 1 d + d := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun t => ?_) ?_)
  · simp only [power, later, h.static 1 x, Prod.fst_add, Pi.add_apply]
    rw [shiftT, ktx_zero]
    module
  · simp only [power, later, h.constant (t+1), Prod.fst_add, Prod.snd_add, Pi.add_apply, h.constant t]
    module
  · simp [power, later, h.scalar]

end Still

/-- Conditions for descent. -/
structure Lock (p : Pilot) (J : Tests) : Prop where
  hp : p.Worthy
  listen : Audible J p
  detect : Detects J p

namespace Lock

variable [AxK.Theory] [AFTheory] [ToolsTheory] [ArcTheory] [ZoomTheory]
variable (g : Lock p J)
include g

section

variable [EE.Theory] [Kin.CovTheory] [GaussTheory] {a b c : Page}

theorem difference (h : Soft J p q d) : Soft J p q (later 1 d - d) :=
  let hw := width_pos g.hp
  (h.shifted g.hp.toGood hw (Price.one.high (by linarith))).sub h g.listen

theorem top_one (ha : Still p a) (hb : Still p b) (h : Soft J p q (a + power 1 b)) :
    Soft J p q b := by
  have h1 := g.difference h
  rw [later_add, ha.shifted, hb.one, ← add_assoc, add_sub_cancel_left] at h1
  exact h1

theorem top_two (ha : Still p a) (hb : Still p b) (hc : Still p c)
    (h : Soft J p q (a + power 1 b + power 2 c)) :
    Soft J p q c := by
  have h1 := g.difference h
  rw [later_add, later_add, ha.shifted, hb.one, hc.two] at h1
  have h1' : Soft J p q (b+c + (power 1 c + power 1 c)) := by
    convert h1 using 1; abel
  have h2 := g.difference h1'
  rw [later_add, later_add, hb.shifted, hc.shifted, later_add, hc.one] at h2
  have h2' : Soft J p q (c+c) := by
    convert h2 using 1; abel
  convert h2'.smul g.listen (show Price 0 (2:K)⁻¹ by zprice []) using 1
  module

end

/-! ### Application of stationary detection -/

variable [KCartDiff]

theorem solve (hk : 0 ≤ k) (hk' : k ≤ 4)
    (hc : Card p k d) (hd : Paid p.width e d) (h : Soft J p q d) (he : e ≤ q) :
    ∃ X : Vec, Rod p.width (k+1) (e - toll p.width) X ∧
      Paid p.width (q - toll p.width) (d - lie p X) := by
  let n : KS2 := KSph.toSph 0
  have hn := face_mem (width_pos g.hp) High.zero n
  have hq := h.quietAt g.listen hc.scalar hn n
  obtain ⟨hb, X, hX, hx⟩ := g.detect hk hk' he
    ⟨hc.ear, hc.symm, hc.even, hc.knob, hc.parity, rfl⟩ hd.price hq

  obtain ⟨_, hs⟩ := hX.staff g.hp
  obtain ⟨_, ha⟩ := (hc.affordable g.hp).sub
    ⟨_, hs.lie_paid (width_pos g.hp) ⟨g.hp.toGood, le_rfl⟩⟩
  refine ⟨X, hX, ha.improve hx ?_ ?_⟩
  · intro t _ m
    change Price _ (d.2.1 t m - 0)
    rw [hc.constant, sub_zero]
    exact (hb m).1
  · rw [Prod.snd_sub, Prod.snd_sub, hc.scalar, lie]
    exact .sub .zero .zero

abbrev costStep (w : ℝ) := toll w + 200*w

variable [Tip.EarTheory] [EarOpsTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
  [EE.Theory] {r : ℝ}

theorem constant (hk : 0 ≤ k) (hk' : k ≤ 4) (hc : Card p k d) (h : Soft J p q d)
    (hr : r ≤ q - costStep p.width) :
    Blind p k r d := by
  obtain ⟨_, hd⟩ := hc.paid g.hp
  obtain ⟨X, hX, he⟩ := g.solve hk hk' hc (hd.mono (min_le_left ..)) h (min_le_right ..)
  obtain ⟨_, hs⟩ := hX.staff g.hp
  refine Blind.of_sub (.small g.hp he ?_)
    (hs.blind g.hp hX.ear ?_ (J := Jac X) (fun _ _ _ => ⟨rfl, rfl⟩)) g.hp
  · unfold costStep at hr
    linarith [g.hp.width]
  · simpa using ear_jac g.hp.width hX.ear

variable [GaussTheory] [Kin.CovTheory]

/-- Remove a time degree. The target order here is four. -/
theorem peel {a : Page} (i : ℕ) (hi : i ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 3)
    (hc : Card p k d) (hd : Soft J p q d)
    (h : Soft J p q (a + power (i+1) d))
    (hr : r ≤ q - costStep p.width)
    (lower : ∀ b, Card p (k+1) b →
      Soft J p (q - costStep p.width) (a + power i b) → Blind p 4 r (a + power i b)) :
    Blind p 4 r (a + power (i+1) d) := by
  obtain ⟨_, hp⟩ := hc.paid g.hp
  obtain ⟨X, hX, he⟩ := g.solve hk (by omega) hc (hp.mono (min_le_left ..)) hd (min_le_right ..)
  obtain ⟨_, hs⟩ := hX.kick_staff g.hp (i+1)
  let b := carry p (i+1) X
  let e := power (i+1) d - power i b
  let s := q - costStep p.width
  have hiw : (↑i+1)*p.width ≤ 2*p.width :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ 2 by omega)) g.hp.width
  have hz := hX.peel g.hp (hc.affordable g.hp) he i
  have hy : Soft J p s e := by
    have h1 := Staff.soft g.hp.toGood (width_pos g.hp) hs g.listen s
    have h2 := Soft.small (q := s) g.listen hz (by
      unfold s costStep; linarith [g.hp.width])
    simpa [e, b] using h2.add h1 g.listen

  have hb : Blind p 4 r e := by
    refine Blind.of_sub (.small g.hp hz (by unfold costStep at hr; linarith [g.hp.width]))
      (hs.blind g.hp .zero
        (((hX.ear_side (i+1)).up (tune g.hp.width) (by omega)).const_smul (0^i)) ?_) g.hp
    intro x hx h0
    rw [hX.kick_jac g.hp hx.1, kick, h0, zero_pow (by omega), zero_smul, zero_smul, zero_add]
    exact ⟨rfl, rfl⟩
  have hs' : s ≤ q := by
    unfold s costStep toll; linarith [g.hp.width]
  refine Blind.of_sub ?_ hb g.hp
  have e' : a + power (i+1) d - e = a + power i b := by unfold e; abel
  rw [e']
  apply lower b (hX.card_carry g.hp _)
  rw [← e']
  exact (h.mono hs').sub hy g.listen

variable {a b c : Page}

theorem linear (ha : Card p 4 a) (hb : Card p 3 b)
    (h : Soft J p q (a + power 1 b)) (hr : r ≤ q - 2*costStep p.width) :
    Blind p 4 r (a + power 1 b) := by
  have hw : 0 ≤ costStep p.width := by unfold costStep toll; linarith [g.hp.width]
  refine g.peel 0 (by decide) (by decide) (by decide) hb
    (g.top_one ha.toStill hb.toStill h) h (by linarith) ?_
  intro d hd
  rw [hd.toStill.power_zero]
  exact fun hs => g.constant (by decide) (by decide) (ha.add hd) hs (by linarith)

theorem quadratic (ha : Card p 4 a) (hb : Card p 3 b) (hc : Card p 2 c)
    (h : Soft J p q (a + power 1 b + power 2 c)) (hr : r ≤ q - 3*costStep p.width) :
    Blind p 4 r (a + power 1 b + power 2 c) := by
  have hw : 0 ≤ costStep p.width := by unfold costStep toll; linarith [g.hp.width]
  refine g.peel 1 (by decide) (by decide) (by decide) hc
    (g.top_two ha.toStill hb.toStill hc.toStill h) h (by linarith) ?_
  intro d hd
  rw [add_assoc, ← power_add]
  exact fun hs => g.linear ha (hb.add hd) hs (by linarith)

/-! ### Closing reconstruction -/

variable [ElemTheory] [GenericTheory] [IntegrationTheory] [KAreaRender] [Neck.FamilyTheory]

theorem recovery : Recovery J p := by
  constructor
  · intro σ _ s z h
    obtain ⟨a, ha, he⟩ := (h.history g.hp).freeze g.hp ⟨_, h.record_paid⟩ h.record_scalar
    have hs := (h.balanced g.hp).approx g.listen he le_rfl (by linarith)
    constructor
    · refine h.first_read g.hp (Blind.of_sub (.small g.hp he ?_)
        (g.constant (by decide) (by decide) ha hs ?_) g.hp)
      · zprice [g.hp.width_hi]
      · unfold costStep toll; zprice [g.hp.width_hi]
    -- Quantitative leading price to make a bend
    let r := -1 + small
    have hr : r ≤ quota 2 + -100*p.width := by rw [quota_two]; unfold r; zprice [g.hp.width_hi]
    have hz : Paid p.width r (record s 0 z) :=
      Paid.sum fun i _ => (paid_zero g.hp _).smul (h.pay.apply i)
    have hz' : Paid p.width r a := by
      simpa using hz.sub (he.mono (by linarith [g.hp.width]))
    obtain ⟨X, hX, hx⟩ := g.solve (by decide) (by decide) ha hz' hs hr
    have hb : Bend p X := { hX with
      bound := hX.bound.mono (by unfold r toll; zprice [g.hp.width_hi]) }

    refine ⟨X, hb, fun t => ?_⟩
    have q : quota 2 - lumen ≤ quota 2 := by zprice []
    change Paid _ _ (record s 0 z + _ - _)
    convert ((he.mono q).add (hx.mono (by unfold toll; zprice [g.hp.width_hi]))).add
      ((hb.effect g.hp t).mono q) using 1
    abel
  · intro σ _ s X z h
    obtain ⟨a, b, c, ha, hb, hc, he⟩ := (h.history g.hp).quadratic g.hp ⟨_, h.record_paid⟩ h.record_scalar
    have hs := (h.balanced g.hp).approx g.listen he le_rfl (by linarith)
    refine h.second_read g.hp (Blind.of_sub (.small g.hp he ?_)
      (g.quadratic ha hb hc hs ?_) g.hp)
    · zprice [g.hp.width_hi]
    · unfold costStep toll; zprice [g.hp.width_hi]

omit g [KCartDiff] [KAreaRender]
variable [KmanTheory] [KBridgeTheory]

/-- Both stages recovered; conclude via interpolation. -/
theorem accuracy [SpyTheory] : AccuracyTheory where
  accurate p hp := by
    obtain ⟨J, hj⟩ := SpyTheory.detection hp.toGood (width_pos hp)
    have h : Lock p J := ⟨hp, audible J hp.toGood (width_pos hp), hj⟩
    have hz : Bend p 0 :=
      ⟨.zero, fun _ _ => by simp [← parityM_mulVec], fun _ _ => rfl, .zero⟩
    exact h.recovery.decoder hz ⟨_, fun s => (scroll_long J hp s).column⟩
      (fun s => (paid_zero hp s).mono (by zprice []))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Spy.Lock.accuracy

end Lock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy
