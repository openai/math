module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.GaugeAPI

/-!
# The echo gauge operators

Treat the additional gauge condition on a collar. Finish by
assembling the Cartan gauge operators from scalar ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Gauge near the wall

For relative forms we first take the radial primitive in a collar,
fixing the gauge there. We cut this primitive off and subtract
its differential from the data, to get input suitable for the
averaged homotopy.
-/

section

open ZoomCalc Wave Wave.Lab Box
open scoped ZoomCalc.Fast

variable [Request] [Design] [Block] {n : ℕ} {k r : ℝ}

/-- The wall-to-interior homotopy. -/
def lap : Track := fun t x => x + (1 - t) • flap x

theorem lap_end : lap 1 = id := by funext; rw [lap, sub_self, zero_smul, add_zero, id_eq]

theorem lap_vel (t x) : vel lap t x = -flap x := by
  have h := (HasDifZ.const (1 : K)).sub (HasDifZ.id (x := t) (v := 1))
  have e := ((HasDifZ.const x).add (h.smul (.const (flap x)))).difZ
  rw [smul_zero, add_zero, zero_sub, neg_one_smul, zero_add] at e
  exact e

def rimPoint (x : W) := kCylMap (brim x)

theorem space_rimPoint (x : W) :
    space (rimPoint x) = (KSph.toSph (space x)).1 :=
  space_vecT _ _

theorem rimPoint_time (x : W) : rimPoint x 0 = x 0 := rfl

theorem spot_ext {x y : W} (h : x 0 = y 0) (e : space x = space y) : x = y := by
  funext i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact congrFun e i

theorem norm_rimPoint (x : W) :
    space (rimPoint x) ⬝ᵥ space (rimPoint x) = 1 := by
  rw [space_rimPoint]
  exact (KSph.toSph _).2

theorem wall_rimPoint (x : W) : kZ (rimPoint x) = 0 := by
  rw [kZ, KSph.factor, norm_rimPoint]
  norm_num

theorem wall_tube {x : W} (hx : kZ x = 0) : x ∈ kTube :=
  (kTube_iff _).mpr (le_of_eq hx.symm)

theorem flap_wall {x} (hx : kZ x = 0) : flap x = 0 := by
  have hr : krad (space x) = 1 :=
    le_antisymm (radius_bound (wall_tube hx)) (by linarith only [gap_bound x, hx])
  have e : rimPoint x = x := by
    refine spot_ext (rimPoint_time x) ?_
    rw [space_rimPoint]
    simpa only [hr, one_smul] using KSph.krad_smul_toSph (space x)
  change apron x • (rimPoint x - x) = 0
  rw [e, sub_self, smul_zero]

theorem price_flap {x : W} (hx : x ∈ room) : Price 0 (flap x) := by
  have p : Price 0 (rimPoint x - x) := by
    rw [← ktx_ksp (rimPoint x - x), price_ktx, ksp_sub, Pi.sub_apply, rimPoint_time, sub_self]
    exact ⟨.zero, Price.sub (tube_room (wall_tube (wall_rimPoint x))) hx⟩
  have a : Price 0 (apron x) := Price.smoothTransition _
  simpa only [zero_add] using! a.smul p

theorem flap_bound {x : W} (hx : x ∈ kTube) :
    ∀ y ∈ disc 0 x, Price 0 (flap y) := by
  intro y hy
  apply price_flap
  rw [← sub_add_cancel y x]
  exact (space_price (mem_disc.mp hy).price).add (tube_room hx)

section
variable [Loom] [PaletteTheory] [ArcTheory]

theorem price_flap_dif {x} (hx : x ∈ kTube) (i : Ix) :
    Price 0 (kDderiv i flap x) := by
  have h : Hol flap (disc 0 x) := regularZ_flap.hol _ (Set.mem_univ _)
  simpa only [zero_add, sub_zero] using! h.price_difZ_disc (flap_bound hx) mem_disc_self (price_unit i)

theorem track_lap (hr : 0 ≤ r) : TrackOK r lap kTube kTube where
  reg := .add (.snd .id') (.smul (.sub (.const 1) (.fst .id'))
    ((regularZ_flap.weaken hr).pre_snd (fun _ _ => Set.mem_univ _)))
  maps := fun _ hp => mapsTo_flap hp.1 hp.2
  ball := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨u, y⟩ h
    have hy : High r (y - x) := (mem_kBall_prod.mp h).2
    have hu : High r (u - t) := (mem_kBall_prod.mp h).1
    have hf : Hol flap (disc 0 x) := regularZ_flap.hol _ (Set.mem_univ _)
    have hy' : y ∈ disc 0 x := hy.mono hr
    have hh := hf.high_sub_disc (flap_bound hx) hy' mem_disc_self hy
    change High r (lap u y - lap t x)
    rw [lap, lap, add_sub_add_comm]
    apply hy.add
    rw [← sub_add_sub_cancel _ ((1 - t) • flap y), ← sub_smul, ← smul_sub,
      sub_sub_sub_cancel_left]
    apply High.add
    · simpa only [add_zero] using hu.sub_symm.smul_price (flap_bound hx y hy')
    · simpa only [zero_add, sub_zero] using (Price.one.sub (price_interval ht)).smul_high hh

theorem lap_jac (t x) (i j) :
    jac (lap t) x i j = unit j i + (1 - t) * kDderiv j flap x i := by
  have h := germ regularZ_flap (Set.mem_univ x)
  exact congrFun (HasDifZ.id.add ((h.hasDifZ (unit j)).const_smul (1 - t))).difZ i

end

/-! ### Wall geometry of the homotopy -/

section

open Filter
variable {s : Strip} (hs : s.OK k)
include hs

theorem collar_near [KmanTheory] {x} (hx : x ∈ kTube) (he : s.Collar x) :
    ∀ᶠ y in nhdsZ x, s.Collar y := by
  obtain ⟨q, hq⟩ := hs.width.exactAt (x 0 - K.pi / 2)
  have q0 : 0 ≤ q := by linarith only [(hs.price _).le hq.low, jj]
  filter_upwards [eventually_high_nhdsZ (x := x) (1.2 + q)] with y hy
  have hyq : ExactPrice q (s.L (y 0 - K.pi / 2)) := by
    apply hs.width.exact_of_sub hq
    rw [sub_sub_sub_cancel_right]
    exact (hy.apply 0).mono (by linarith only)
  apply hyq.div_high_iff.mpr
  have hz : High (1.2 + q) (kZ y - kZ x) :=
    tightZ_kZ.mapsTo (by linarith only [q0]) x hx hy
  simpa only [sub_add_cancel] using hz.add (hq.div_high_iff.mp he)

theorem flap_edge {x} (he : s.Collar x) : flap x = rimPoint x - x := by
  rw [flap, hs.apron_one (by rw [he.fringe_eq_one]; exact one_ne_zero), one_smul]
  rfl

theorem rim_collapse {x} (he : s.Collar x) : lap 0 x = rimPoint x := by
  rw [lap, flap_edge hs he, sub_zero, one_smul, add_sub_cancel]

end

theorem spatial_space (x : W) : space (spatial x) = space x := by
  funext i
  exact (spatial_val x i.succ).trans (ite_eq_right i.succ_ne_zero)

theorem spatial_time (x : W) : spatial x 0 = 0 := by rw [spatial_val, ite_eq_left rfl]

theorem radius_ray (x : W) :
    krad (space x) • spatial (rimPoint x) = spatial x := by
  apply spot_ext
  · rw [Pi.smul_apply, spatial_time, smul_zero, spatial_time]
  · change krad (space x) • space (spatial (rimPoint x)) = space (spatial x)
    rw [spatial_space, spatial_space, space_rimPoint, KSph.krad_smul_toSph]

theorem rim_offset (x : W) :
    (1 - krad (space x)) • spatial (rimPoint x) = rimPoint x - x := by
  rw [sub_smul, one_smul, radius_ray]
  apply spot_ext
  · simp only [Pi.sub_apply, spatial_time, rimPoint_time, sub_self]
  · change space (spatial (rimPoint x)) - space (spatial x) = space (rimPoint x) - space x
    rw [spatial_space, spatial_space]

theorem rim_line (x : W) {u : K} (hu : 0 < 1 + u) :
    rimPoint (x + u • spatial x) = rimPoint x := by
  apply spot_ext
  · rw [rimPoint_time, rimPoint_time, Pi.add_apply, Pi.smul_apply, spatial_time, smul_zero, add_zero]
  rw [space_rimPoint, space_rimPoint]
  change (KSph.toSph (space x + u • space (spatial x))).1 = _
  rw [spatial_space, show space x + u • space x = (1 + u) • space x by rw [add_smul, one_smul]]
  by_cases hx : space x = 0
  · rw [hx, smul_zero]
  rw [KSph.val_toSph (smul_ne_zero hu.ne' hx), KSph.val_toSph hx, krad_smul,
    abs_of_pos hu, mul_inv_rev, mul_smul, inv_smul_smul₀ hu.ne']

theorem rim_dif (x : W) : HasDifZ rimPoint x (spatial x) 0 := by
  apply (show HasDifZ (fun _ => rimPoint x) x (spatial x) 0 from .const _).congr_line
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) 0] with u hu
  have e := hu.abs_lt ExactPrice.one.low
  rw [abs_one, sub_zero, abs_lt] at e
  exact (rim_line x (by linarith only [e.1])).symm

section

variable [KmanTheory] {s : Strip} (hs : s.OK k) {x} (hx : x ∈ kTube) (he : s.Collar x)
include hs hx he

theorem lap_radius (t) : difZ (lap t) x (spatial x) = t • spatial x := by
  have h := HasDifZ.id (x := x) (v := spatial x)
  have e : HasDifZ flap x (spatial x) (0 - spatial x) := by
    apply ((rim_dif x).sub h).congr
    filter_upwards [collar_near hs hx he] with y hy
    exact (flap_edge hs hy).symm
  have et := (h.add (e.const_smul (1 - t))).difZ
  rw [zero_sub, smul_neg, sub_smul, one_smul, neg_sub, add_sub_cancel] at et
  exact et

variable [Loom] [PaletteTheory] [ArcTheory]

theorem lap_tangent (v) :
    space (lap 0 x) ⬝ᵥ space (difZ (lap 0) x v) = 0 := by
  have h := (germ ((track_lap (r := 0) le_rfl).right zero_in).reg hx).hasDifZ v
  change HasDifZ (lap 0) _ _ (difZ (lap 0) x v) at h
  have e : HasDifZ (fun _ : W => (1 : K)) x v
      (space (difZ (lap 0) x v) ⬝ᵥ space (lap 0 x) + space (lap 0 x) ⬝ᵥ space (difZ (lap 0) x v)) := by
    rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
    have q := HasDifZ.sum (s := Finset.univ) fun (i : Fin 3) _ =>
      (h.apply i.succ).mul (h.apply i.succ)
    refine q.congr ?_
    filter_upwards [collar_near hs hx he] with y hy
    change space (lap 0 y) ⬝ᵥ space (lap 0 y) = 1
    rw [rim_collapse hs hy, norm_rimPoint]
  have eq := e.difZ
  rw [difZ_const, dotProduct_comm] at eq
  linarith only [eq]

end

/-! ### Radial gauge of the tip -/

/-- Insertion in first argument. -/
def ins (v : W) : T (n + 1) →ₗ[K] T n :=
  ∑ i, v i • cut i

theorem ins_def (v : W) (a : T (n + 1)) :
    ins v a = ∑ i, v i • cut i a := by
  rw [ins, LinearMap.sum_apply]; rfl

theorem ins_smul (c : K) (v : W) (a : T (n + 1)) :
    ins (c • v) a = c • ins v a := by
  simp only [ins_def, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem ins_ins (v : W) {a : T (n + 2)} (ha : Alt a) :
    ins v (ins v a) = 0 := by
  have h : ins v (ins v a) = -ins v (ins v a) := by
    simp only [ins_def, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [ha.swap, smul_neg, smul_neg, smul_comm]
  funext I
  exact eq_zero_of_neg_eq (congrFun h.symm I)

theorem ins_pull [ArcTheory] {g : W → W} {x} (hg : HolAt g x) (a : T (n + 1)) (v : W) :
    ins v (pull (jac g x) a) = pull (jac g x) (ins (difZ g x v) a) := by
  rw [dif_sum hg]
  simp only [ins_def, cut_pull, Finset.smul_sum, map_sum, map_smul, Finset.sum_apply,
             Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]; rfl

theorem tip_ins (m : J) (v : W) (a : T (n + 1)) :
    tip m v a = pull m (ins v a) := by
  simp only [ins_def, map_sum, map_smul, tip]

theorem lap_radial [KmanTheory] [Loom] [PaletteTheory] [ArcTheory]
    {s : Strip} (hs : s.OK k) {a : Form (n + 2)} (hc : Cocycle a kTube)
    {x} (hx : x ∈ kTube) (he : s.Collar x) {t} (ht : t ∈ interval) :
    ins (spatial x) (tipForm lap a t x) = 0 := by
  have g : Stable 0 (lap t) kTube kTube := (track_lap le_rfl).right ht
  rw [tipForm, tip_ins, ins_pull (germ g.reg hx), lap_vel, lap_radius hs hx he,
      flap_edge hs he, ← rim_offset, ← radius_ray x, ← neg_smul]
  rw [ins_smul, ins_smul, ins_smul, map_smul (ins _), ins_ins _ (hc.alt _ (g.maps hx))]
  simp only [smul_zero, map_zero]

/-! ### Collar term -/

/-- The wall condition on relative forms, in terms of pullback against
arbitrary tangent columns. -/
def Trace (a : Form n) : Prop :=
  ∀ x, kZ x = 0 → ∀ m : J,
    (∀ i, space x ⬝ᵥ space (fun j => m j i) = 0) →
    pull m (a x) = 0

/-- Collar homotopy times cutoff. -/
def hem (s : Strip) (a : Form (n + 1)) : Form n :=
  fun x => s.fringe x • ray (tipForm lap a) x

theorem hem_wall (s : Strip) (a : Form (n + 1)) {x} (hx : kZ x = 0) : hem s a x = 0 := by
  simp only [hem, ray, tipForm, lap_vel, flap_wall hx, neg_zero, tip, Pi.zero_apply, zero_smul,
             Finset.sum_const_zero, integralZ_zero, smul_zero]

section
variable [Loom] [PaletteTheory] [ArcTheory] [KmanTheory]
variable {s : Strip} (hs : s.OK k)
include hs

theorem hem_radial {a : Form (n + 2)} (hc : Cocycle a kTube) {x}
    (hx : x ∈ kTube) (he : s.Collar x) :
    ins (spatial x) (hem s a x) = 0 := by
  rw [hem, he.fringe_eq_one, one_smul, ray, map_integralZ]
  exact (integralZ_congr fun _ ht =>
    lap_radial hs hc hx he (unit_set ▸ ht)).trans (integralZ_zero _)

theorem d_hem [IntegrationTheory] {a : Form (n + 1)}
    (hr : 0 ≤ r) (ha : RegularZ r a kTube) (hc : Cocycle a kTube)
    (ht : Trace a) {x} (hx : x ∈ kTube) (he : s.Collar x) :
    d (hem s a) x = a x := by
  have e : Filter.EventuallyEq (nhdsZ x) (hem s a) (ray (tipForm lap a)) := by
    filter_upwards [collar_near hs hx he] with y hy
    rw [hem, hy.fringe_eq_one, one_smul]
  have hw : kZ (lap 0 x) = 0 := by rw [rim_collapse hs he, wall_rimPoint]
  have hz : pb (lap 0) a x = 0 :=
    ht _ hw (jac (lap 0) x) (fun i => lap_tangent hs hx he (unit i))
  rw [d_congr e, ((track_lap hr).ribbon ha hc).d_ray hx, hz, lap_end, pb_id, sub_zero]

end

/-! ### Palette estimates -/

variable [Loom] [PhasePaletteTheory]
variable {X R : Type} [Reps X R] {F : Family X} {w : ℝ}

section
variable (hv : F.Valid)
include hv

theorem bulk_mul {u v : X → TField K} (hu : F.Bulk 0 u) (hv' : F.Bulk w v) :
    F.Bulk w (fun z θ x => u z θ x * v z θ x) := by
  rw [← zero_add w]
  exact hu.mul hv' hv

theorem bulk_pull {a : X → TField (T n)} {m : X → TField J}
    (hm : F.Bulk 0 m) (ha : F.Bulk w a) :
    F.Bulk w (fun z θ x => pull (m z θ x) (a z θ x)) := by
  refine .pi fun I => ?_
  simp only [pull_apply]
  refine .sum fun J _ => bulk_mul hv ?_ (ha.apply J)
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const hv .one
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact bulk_mul hv ((hm.apply _).apply _) ih

theorem bulk_tip {a : X → TField (T (n + 1))} {m : X → TField J} {v : X → TField W}
    (hm : F.Bulk 0 m) (hv' : F.Bulk 0 v) (ha : F.Bulk w a) :
    F.Bulk w (fun z θ x => tip (m z θ x) (v z θ x) (a z θ x)) := by
  rw [← zero_add w]
  exact .sum fun i _ =>
    (hv'.apply i).smul (bulk_pull hv hm (.pi fun _ => ha.apply _)) hv

variable [PaletteTheory] [ArcTheory]

theorem bulk_lap_jac :
    (F.over interval).Bulk 0 (fun z _ x => jac (lap z.2) x) := by
  have g := hv.over interval
  have ht : (F.over interval).Bulk 0 (fun z _ _ => z.2) :=
    .of_item (.parameter fun _ => price_interval) g
  refine .pi fun i => .pi fun j => ?_
  simp only [lap_jac]
  have hd : (F.over interval).Bulk 0 (fun _ _ => kDderiv j flap) :=
    (g.flap.kDderiv g j).reprice fun _ _ _ _ hx => price_flap_dif hx j
  exact .add (.const g ((price_unit j).apply i))
    (bulk_mul g (.sub (.const g .one) ht) (hd.apply i))

theorem bulk_lap_tip {a : X → TField (T (n + 1))} (ha : F.Bulk w a) :
    (F.over interval).Bulk w (fun z θ x =>
      (bandOf F z.1).fringe x • tipForm lap (a z.1 θ) z.2 x) := by
  have g := hv.over interval
  have hv' : (F.over interval).Bulk 0 (fun z _ x => vel lap z.2 x) := by
    simp only [lap_vel]
    exact g.flap.neg
  refine (bulk_tip g (bulk_lap_jac hv) hv' (ha.compress_over hv)).congr g ?_
  rintro ⟨z, t⟩ ⟨hz, _⟩ θ x _
  change tip _ _ ((bandOf F z).fringe x • a z θ (compress t x)) = _
  rw [tipForm, tip_ins, tip_ins, map_smul, map_smul]
  by_cases e : (bandOf F z).fringe x = 0
  · rw [e, zero_smul, zero_smul]
  · rw [lap, compress_flap _ ((ok hv hz).apron_one e)]

omit [ArcTheory] in
theorem bulk_d {a : X → TField (T n)} (ha : F.Bulk w a) :
    F.Bulk (w - 2 * F.k) (fun z θ => d (a z θ)) := by
  refine .pi fun I => ?_
  simp only [d, curl_apply]
  refine .sum fun j _ => bulk_mul hv (.const hv ?_) ((ha.kDderiv hv (I j)).apply _)
  simpa only [mul_zero] using (Price.one (A := K)).neg.pow j.val

theorem bulk_hem [IntegrationTheory] {a : X → TField (T (n + 1))} (ha : F.Bulk w a) :
    F.Bulk w (fun z θ => hem (bandOf F z) (a z θ)) := by
  have h := bulk_lap_tip hv ha
  unfold hem ray
  simp only [← integralZ_smul]
  rw [← zero_add w]
  refine Family.Bulk.Completion.integralZ
    (u := fun z t θ x => (bandOf F z).fringe x • tipForm lap (a z θ) t x) (μ := unitZ)
      hv ?_ ?_ (by rw [unitZ_mass]; exact .one)
  · rw [unit_set]; exact fun _ ht => h.fiber ht
  · rw [unit_set]; exact h.joint

end

/-! ### Relative primitive -/

def residue (s : Strip) (a : Form (n + 1)) :=
  a - d (hem s a)

def relative (D : Displacement) (s : Strip) (a : Form (n + 1)) :=
  hem s a + sandwich D .outward s (residue s a)

variable [PaletteTheory] [ArcTheory] [KmanTheory] [IntegrationTheory]
variable (hv : F.Valid) (hn : n < 2)
variable {a : X → TField (T (n + 1))} (ha : Cycles F w a) (ht : ∀ z ∈ F.dom, ∀ θ, Trace (a z θ))
include hv hn ha ht

theorem residue_task : Task .outward F (w - 2 * F.k)
    (fun z θ => residue (bandOf F z) (a z θ)) := by
  have hb := bulk_hem hv ha.bulk
  have hd := bulk_d hv hb
  have r := pos_r hv.lower
  refine {
    bulk := (ha.bulk.mono (sub_le_self w r)).sub hd
    ready := ?_
    cycle := ?_
  }
  · intro z hz θ
    have hg := ha.cycle z hz θ
    refine ⟨fun x hx => (hg.alt x hx).sub (alt_d hn _ _), fun x hx => ?_⟩
    rw [residue, d_sub (germ (reg_bulk ha.bulk hz θ) hx) (germ (reg_bulk hd hz θ) hx),
        d_d (germ (reg_bulk hb hz θ) hx), hg.shut x hx, sub_self]
  · intro z hz θ _ x hx he
    change residue _ _ x = _
    rw [residue, Pi.sub_apply, d_hem (ok hv hz) r (reg_bulk ha.bulk hz θ)
      (ha.cycle z hz θ) (ht z hz θ) hx he, sub_self]

variable [StepTheory] [GenericTheory] [ElemTheory]

/-- Relative primitive with prescribed collar term. -/
theorem relative_solution {D : Displacement} (h : D.Works) :
    F.Bulk (w - 2 * F.k) (fun z θ => relative D (bandOf F z) (a z θ)) ∧
    ∀ z ∈ F.dom, ∀ θ,
      Finds (a z θ) (relative D (bandOf F z) (a z θ)) kTube ∧
      ∀ x ∈ kTube, (bandOf F z).Collar x →
        relative D (bandOf F z) (a z θ) x = hem (bandOf F z) (a z θ) x := by
  have hb := (bulk_hem hv ha.bulk).mono (sub_le_self w (pos_r hv.lower))
  have hf := sandwich_answer h hv (residue_task hv hn ha ht) hn
  refine ⟨hb.add hf.bulk, fun z hz θ => ⟨⟨fun _ _ => alt_small hn _, fun x hx => ?_⟩,
    fun x hx he => ?_⟩⟩
  · rw [relative, d_add (germ (reg_bulk hb hz θ) hx) (germ (reg_bulk hf.bulk hz θ) hx),
      (hf.finds z hz θ).eqn x hx, residue, Pi.sub_apply, add_sub_cancel]
  · rw [relative, Pi.add_apply, add_eq_left]
    exact hf.ready z hz θ rfl x hx he

end

/-!
## Gauge theory

Solve both relative primitive problems of ADS qecho, and an auxiliary
absolute primitive problem. We use the scalar-form gauge homotopy.
To handle internal skew symmetry it suffices to project this homotopy
to its odd part.

This file specializes to components in the degree and matrix
conventions used by the solver.
-/

open ZoomCalc Wave Wave.Lab Box
open scoped ZoomCalc.Fast

variable [Request] [Design] [Block] {n : ℕ}

/-- Horizontal to a direction. -/
def Level (v : W) : {n : ℕ} → T n → Prop
  | 0, _ => True
  | _ + 1, a => ins v a = 0

theorem Level.sub {v : W} {a b : T n} (ha : Level v a) (hb : Level v b) :
    Level v (a - b) := by
  cases n
  · trivial
  rw [Level, map_sub, ha, hb, sub_self]

theorem Level.smul {v : W} {a : T n} (ha : Level v a) (c : K) :
    Level v (c • a) := by
  cases n
  · trivial
  rw [Level, map_smul, ha, smul_zero]

variable [Loom]

structure Data (b : Bias) {X R : Type} [Reps X R] (F : Family X) (w : ℝ)
    (a : X → TField (T (n + 1))) : Prop extends Cycles F w a where
  trace : b = .outward → ∀ z ∈ F.dom, ∀ θ, Trace (a z θ)

structure Solution (b : Bias) {X R : Type} [Reps X R] (F : Family X) (w : ℝ)
    (a : X → TField (T (n + 1))) (c : X → TField (T n)) : Prop where
  bulk : F.Bulk (w - 1000 * F.k) c
  eqn : ∀ z ∈ F.dom, ∀ θ, ∀ x ∈ kTube, d (c z θ) x = a z θ x
  wall : b = .outward → ∀ z ∈ F.dom, ∀ θ x, kZ x = 0 → c z θ x = 0
  level : b = .outward → ∀ z ∈ F.dom, ∀ θ, ∀ x ∈ kTube,
    (bandOf F z).Collar x → Level (spatial x) (c z θ x)

/-- Scalar solution operators. -/
structure Operator where
  op : {n : ℕ} → Bias → Strip → Form (n + 1) → Form n
  zero {n : ℕ} (b s) : op b s (0 : Form (n + 1)) = 0
  congr {n : ℕ} (b s) {a c : Form (n + 1)} : Set.EqOn a c kTube → op b s a = op b s c
  neg {n : ℕ} (b s) (a : Form (n + 1)) : op b s (-a) = -op b s a
  solves {X R : Type} [Reps X R] {F : Family X} {n : ℕ} {b w} {a : X → TField (T (n + 1))} :
    F.Valid → Range b n → Data b F w a →
    Solution b F w a (fun z θ => op b (bandOf F z) (a z θ))

variable {X R : Type} [Reps X R] {F : Family X} {b : Bias} {w : ℝ}

omit [Loom] in
theorem d_smul [ArcTheory] (r : K) {c : Form n} {x} (h : HolAt c x) :
    d (r • c) x = r • d c x := by
  rw [d, d, ← map_smul]
  exact congrArg curl (funext fun _ => ((h.hasDifZ _).const_smul r).difZ)

section
variable [PhasePaletteTheory] [ArcTheory]
variable {a : X → TField (T (n + 1))}

theorem Data.neg (ha : Data b F w a) : Data b F w (fun z θ => -a z θ) where
  bulk := ha.bulk.neg
  cycle z hz θ := {
    alt := fun x hx => ((ha.cycle z hz θ).alt x hx).neg
    shut := by
      intro x hx
      rw [← neg_one_smul K, d_smul _ (germ (reg_bulk ha.bulk hz θ) hx),
          (ha.cycle z hz θ).shut x hx, smul_zero]
  }
  trace := by
    intro hb z hz θ x hx m hm
    change pull m (-a z θ x) = 0
    rw [map_neg, ha.trace hb z hz θ x hx m hm, neg_zero]

theorem Solution.half {c e}
    (hc : Solution b F w a c) (he : Solution b F w (fun z θ => -a z θ) e) :
    Solution b F w a (fun z θ => (2 : K)⁻¹ • (c z θ - e z θ)) := by
  have p : Price 0 (2 : K)⁻¹ := Price.one.of_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← zero_add (w - _)]
    exact (hc.bulk.sub he.bulk).const_smul p
  · intro z hz θ x hx
    have h := germ (reg_bulk hc.bulk hz θ) hx
    have g := germ (reg_bulk he.bulk hz θ) hx
    have h' : HolAt (c z θ - e z θ) x := h.sub g
    rw [d_smul _ h', d_sub h g, hc.eqn z hz θ x hx, he.eqn z hz θ x hx,
        Pi.neg_apply, sub_neg_eq_add, ← two_smul K, inv_smul_smul₀ two_ne_zero]
  · intro hb z hz θ x hx
    rw [Pi.smul_apply, Pi.sub_apply, hc.wall hb z hz θ x hx, he.wall hb z hz θ x hx,
        sub_self, smul_zero]
  · exact fun hb z hz θ x hx he' => ((hc.level hb z hz θ x hx he').sub
      (he.level hb z hz θ x hx he')).smul _

end

def core (D : Displacement) (b : Bias) (s : Strip) (a : Form (n + 1)) :=
  match b with
  | .outward => relative D s a
  | .inward => sandwich D .inward s a

section
variable [PaletteTheory] [PhasePaletteTheory] [StepTheory] [KmanTheory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable {D : Displacement} (h : D.Works)

include h

theorem core_solution (hv : F.Valid) (hn : Range b n)
    {a : X → TField (T (n + 1))} (ha : Data b F w a) :
    Solution b F w a (fun z θ => core D b (bandOf F z) (a z θ)) := by
  have hk := pos_k hv.lower
  cases b
  · have q := sandwich_answer h hv ⟨ha.toCycles, fun _ _ _ e => by cases e⟩ hn
    exact ⟨q.bulk.mono (by linarith only [hk]), fun z hz θ => (q.finds z hz θ).eqn,
      fun e => (by cases e), fun e => by cases e⟩
  · obtain ⟨g, f⟩ := relative_solution hv hn ha.toCycles (ha.trace rfl) h
    refine ⟨g.mono (by linarith only [hk]), fun z hz θ => (f z hz θ).1.eqn, ?_, ?_⟩
    · intro _ z hz θ x hx
      exact ((f z hz θ).2 x (wall_tube hx) (Strip.collar_of_kZ_zero _ hx)).trans
        (hem_wall _ _ hx)
    · intro _ z hz θ x hx he
      rw [core, (f z hz θ).2 x hx he]
      cases n
      · trivial
      exact hem_radial (ok hv hz) (ha.cycle z hz θ) hx he

theorem core_cover (hv : F.Valid) (hn : Range b n)
    {a : X → TField (T (n + 1))} (ha : Data b F w a) :
    Solution b F w a (fun z θ => core D b (bandOf F z) (cover (a z θ))) := by
  have p : Data b F w (fun z θ => cover (a z θ)) := by
    refine ⟨ha.toCycles.covered hv, ?_⟩
    intro hb z hz θ x hx m hm
    rw [cover_eq _ (wall_tube hx)]
    exact ha.trace hb z hz θ x hx m hm
  have f := core_solution h hv hn p
  exact ⟨f.bulk, fun z hz θ x hx => (f.eqn z hz θ x hx).trans (cover_eq _ hx), f.wall, f.level⟩

def operator : Operator where
  op b s a := (2 : K)⁻¹ • (core D b s (cover a) - core D b s (cover (-a)))
  zero _ _ := by rw [neg_zero, sub_self, smul_zero]
  congr b s := by
    intro a c e
    rw [cover_congr e, cover_congr (a := -a) (c := -c) (fun _ hx => congrArg Neg.neg (e hx))]
  neg _ _ _ := by rw [neg_neg, ← smul_neg, neg_sub]
  solves hv hn ha := (core_cover h hv hn ha).half (core_cover h hv hn ha.neg)

end

open WCart

/-! ### Array conversions -/

def empty : Rid 0 := Fin.elim0
def single (i : Ix) : Rid 1 := Fin.cons i empty
def double (i j : Ix) : Rid 2 := Fin.cons i (single j)
def triple (i j k : Ix) : Rid 3 := Fin.cons i (double j k)

section
omit [Loom]

theorem ext0 {a b : T 0} (h : a empty = b empty) : a = b := by
  funext I
  rwa [Subsingleton.elim I empty]

theorem ext2 {a b : T 2} (h : ∀ i j, a (double i j) = b (double i j)) : a = b :=
  cut_ext fun i => cut_ext fun j => ext0 (h i j)

theorem ext3 {a b : T 3} (h : ∀ i j k, a (triple i j k) = b (triple i j k)) : a = b :=
  cut_ext fun i => ext2 (h i)

theorem pull_double (m : J) (a : T 2) (i j) :
    pull m a (double i j) = ∑ k, ∑ l, (m k i * m l j) * a (double k l) := by
  change cut j (cut i (pull m a)) empty = _
  simp only [cut_pull, map_sum, map_smul, pull₀, Finset.smul_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_assoc]
  rfl

variable [ArcTheory] {x : W}

theorem partial_slot {a : Form n} (ha : HolAt a x) (i I) :
    Cal.D i (fun y => a y I) x = difZ a x (unit i) I :=
  ha.difZ_apply _ _

theorem d_single {a : Form 0} (ha : HolAt a x) (i) :
    d a x (single i) = Cal.D i (fun y => a y empty) x := by
  change cut i (d a x) empty = _
  rw [d, cut_curl₀, partial_slot ha]

theorem d_double {a : Form 1} (ha : HolAt a x) (i j) :
    d a x (double i j) =
      Cal.D i (fun y => a y (single j)) x - Cal.D j (fun y => a y (single i)) x := by
  change cut j (cut i (d a x)) empty = _
  rw [d, cut_curl, map_sub, cut_curl₀, partial_slot ha, partial_slot ha]; rfl

theorem d_triple {a : Form 2} (ha : HolAt a x) (i j k) :
    d a x (triple i j k) =
      Cal.D i (fun y => a y (double j k)) x - Cal.D j (fun y => a y (double i k)) x
      + Cal.D k (fun y => a y (double i j)) x := by
  change cut k (cut j (cut i (d a x))) empty = _
  rw [d, cut_curl, map_sub, cut_curl, map_sub, map_sub, cut_curl₀,
      Pi.sub_apply, Pi.sub_apply, sub_sub_eq_add_sub]
  simp only [partial_slot ha]
  rw [add_sub_right_comm]; rfl

theorem d_cyclic [KmanTheory] {a : Form 2} {r : ℝ} (hr : 0 ≤ r)
    (ha : RegularZ r a kTube) (hx : x ∈ kTube)
    (hs : ∀ y ∈ kTube, ∀ i k, a y (double i k) = -a y (double k i))
    (i j k) :
    d a x (triple i j k) =
      Cal.D i (fun y => a y (double j k)) x + Cal.D j (fun y => a y (double k i)) x
      + Cal.D k (fun y => a y (double i j)) x := by
  have f := ha.apply (double i k)
  have g := ha.apply (double k i)
  have e : Filter.EventuallyEq (nhdsZ x) (fun y => a y (double i k))
      (fun y => -a y (double k i)) := by
    filter_upwards [eventually_high_nhdsZ (x := x) r] with y hy
    exact ((throughSet_tube hr).through _ hx).unique (f.hol _ hx) (g.neg.hol _ hx)
      (fun _ h => hs _ h.2 _ _) hy
  rw [d_triple (germ ha hx)]
  simp only [Cal.D_zoom, difZ_congr e, (germ g hx).difZ_neg, sub_neg_eq_add]

end

namespace Operator

variable (G : Operator)

theorem op_opposite (s : Strip) {a c : Form (n + 1)}
    (e : ∀ x ∈ kTube, a x = -c x) :
    G.op b s a = -G.op b s c :=
  (G.congr b s (c := -c) (fun _ hx => e _ hx)).trans (G.neg ..)

abbrev Ambient := Fin 5

/-! ### Degree one -/

def first (u : W → Form1 K) (p q : Ambient) : Form 1 :=
  fun x I => u x (I 0) p q

def op₁ (s : Strip) (u : W → Form1 K) (x : W) : Hyp.M5 K :=
  Matrix.of fun p q => G.op .outward s (first u p q) x empty

theorem zero₁ (s : Strip) : G.op₁ s 0 = 0 := by
  funext x
  ext p q
  change G.op .outward s (0 : Form 1) x empty = 0
  rw [G.zero]; rfl

theorem congr₁ (s : Strip) {u v} (e : Set.EqOn u v kTube) : G.op₁ s u = G.op₁ s v := by
  funext x
  ext p q
  have he : Set.EqOn (first u p q) (first v p q) kTube := by
    intro y hy; funext I; rw [first, first, e hy]
  simp only [op₁, Matrix.of_apply, G.congr _ _ he]

section
variable {u : X → TField (Form1 K)} (hb : F.Bulk w u)
variable (hc : ∀ z ∈ F.dom, ∀ θ, Closed₁ (u z θ))
include hb hc
variable [ArcTheory]

theorem data₁ (p q) : Data .outward F w (fun z θ => first (u z θ) p q) := by
  have h : F.Bulk w (fun z θ => first (u z θ) p q) :=
    .pi fun I => (hb.apply (I 0)).entry p q
  refine ⟨⟨h, ?_⟩, ?_⟩
  · intro z hz θ
    refine ⟨fun _ _ => trivial, fun x hx => ext2 fun i j => ?_⟩
    rw [d_double (germ (reg_bulk h hz θ) hx)]
    exact congrArg (fun a => a i j p q) ((hc z hz θ).closed x hx)
  · intro _ z hz θ x hx m _
    have e : first (u z θ) p q x = 0 := by
      funext I; rw [first, (hc z hz θ).wall x hx]; rfl
    rw [e, map_zero]

theorem works₁ (hv : F.Valid) :
    F.Bulk (w - 1000 * F.k) (fun z θ => G.op₁ (bandOf F z) (u z θ)) ∧
    ∀ z ∈ F.dom, ∀ θ, Primitive₁ (u z θ) (G.op₁ (bandOf F z) (u z θ)) := by
  have h p q := G.solves hv (by show 0 < 2; decide) (data₁ hb hc p q)
  refine ⟨.matrix fun p q => (h p q).bulk.apply empty, ?_⟩
  intro z hz θ
  constructor
  · intro x _
    unfold Skew
    ext p q
    refine congrArg (fun a => a x empty)
      (G.op_opposite (b := .outward) (bandOf F z) (a := first (u z θ) q p)
        (c := first (u z θ) p q) ?_)
    intro y hy
    funext I
    exact congrArg (fun a => a p q) ((hc z hz θ).skew y hy (I 0))
  · intro x hx
    funext i
    ext p q
    have e := congrFun ((h p q).eqn z hz θ x hx) (single i)
    rw [d_single (germ (reg_bulk (h p q).bulk hz θ) hx)] at e
    exact e
  · intro x hx
    ext p q
    exact congrFun ((h p q).wall rfl z hz θ x hx) empty

end

/-! ### Degree two -/

def second (u : W → Form2 K) (p q : Ambient) : Form 2 :=
  fun x I => u x (I 0) (I 1) p q

def op₂ (s : Strip) (u : W → Form2 K) (x : W) : Form1 K :=
  fun i => Matrix.of fun p q => G.op .outward s (second u p q) x (single i)

theorem zero₂ (s : Strip) : G.op₂ s 0 = 0 := by
  funext x i
  ext p q
  change G.op .outward s (0 : Form 2) x (single i) = 0
  rw [G.zero]; rfl

theorem congr₂ (s : Strip) {u v} (e : Set.EqOn u v kTube) : G.op₂ s u = G.op₂ s v := by
  funext x i
  ext p q
  have he : Set.EqOn (second u p q) (second v p q) kTube := by
    intro y hy; funext I; rw [second, second, e hy]
  simp only [op₂, Matrix.of_apply, G.congr _ _ he]

section
variable {u : X → TField (Form2 K)} (hb : F.Bulk w u)
variable (hc : ∀ z ∈ F.dom, ∀ θ, Closed₂ (u z θ))
include hb hc
variable [ArcTheory] [KmanTheory]

theorem data₂ (hv : F.Valid) (p q) : Data .outward F w (fun z θ => second (u z θ) p q) := by
  have h : F.Bulk w (fun z θ => second (u z θ) p q) :=
    .pi fun I => (hb.entry (I 0) (I 1)).entry p q
  refine ⟨⟨h, ?_⟩, ?_⟩
  · intro z hz θ
    have hs y (hy : y ∈ kTube) i j :
        second (u z θ) p q y (double i j) = -second (u z θ) p q y (double j i) :=
      congrArg (fun a => a p q) (((hc z hz θ).skew y hy).2 i j)
    refine ⟨?_, fun x hx => ext3 fun i j k => ?_⟩
    · intro y hy
      rw [Alt]
      exact ⟨fun _ => trivial, fun i j => ext0 (hs y hy j i)⟩
    · rw [d_cyclic (pos_r hv.lower) (reg_bulk h hz θ) hx hs]
      exact congrArg (fun a => a p q) ((hc z hz θ).closed x hx i j k)
  · intro _ z hz θ x hx m hm
    apply ext2
    intro i j
    rw [pull_double]
    have e := congrArg (fun a => a p q)
      ((hc z hz θ).wall x hx (fun k => m k i) (fun k => m k j) (hm i) (hm j))
    simp only [eval2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
    exact e

theorem works₂ (hv : F.Valid) :
    F.Bulk (w - 1000 * F.k) (fun z θ => G.op₂ (bandOf F z) (u z θ)) ∧
    ∀ z ∈ F.dom, ∀ θ, Primitive₂ (bandOf F z) (u z θ) (G.op₂ (bandOf F z) (u z θ)) := by
  have h p q := G.solves hv (by show 1 < 2; decide) (data₂ hb hc hv p q)
  refine ⟨.pi fun i => .matrix fun p q => (h p q).bulk.apply (single i), ?_⟩
  intro z hz θ
  constructor
  · intro x _ i
    unfold Skew
    ext p q
    refine congrArg (fun a => a x (single i))
      (G.op_opposite (b := .outward) (bandOf F z) (a := second (u z θ) q p)
        (c := second (u z θ) p q) ?_)
    intro y hy
    funext I
    exact congrArg (fun a => a p q) ((hc z hz θ).skew y hy |>.1 (I 0) (I 1))
  · intro x hx
    ext i j p q
    have e := congrFun ((h p q).eqn z hz θ x hx) (double i j)
    rw [d_double (germ (reg_bulk (h p q).bulk hz θ) hx)] at e
    exact e
  · intro x hx
    funext i; ext p q
    exact congrFun ((h p q).wall rfl z hz θ x hx) (single i)
  · intro x hx he
    have v : Collar.put 0 (Collar.tail x) = spatial x := by
      funext i
      cases i using Fin.cases <;> simp [spatial_val]
      rw [Collar.put_succ]; rfl
    rw [Radial, v, eval1]
    ext p q
    have l := (h p q).level rfl z hz θ x hx he
    rw [Level, ins_def] at l
    have e := congrFun l empty
    rw [Finset.sum_apply] at e
    rw [Matrix.sum_apply]
    exact e

end

/-! ### Volume forms -/

omit [Loom] in
theorem price_vol : Price 0 vol :=
  price_wedge (price_wedge (price_wedge (price_wedge (fun _ => Price.one) _) _) _) _

def fourth (u : W → K) : Form 4 := fun x => u x • vol

theorem data₄ [ArcTheory] [PhasePaletteTheory] {u : X → TField K} (hb : F.Bulk w u) :
    Data .inward F w (fun z θ => fourth (u z θ)) where
  bulk := by
    rw [← add_zero w]
    exact hb.smul_const price_vol
  trace e := by cases e
  cycle z hz θ := by
    have hr : RegularZ (2 * F.k) (u z θ) kTube :=
      (hb.bulk z hz).regularZ.right fun _ hx => ⟨Set.mem_univ _, hx⟩
    refine ⟨fun _ _ => alt_vol.smul _, fun x hx => ?_⟩
    unfold fourth
    rw [d_scale (germ hr hx) (.const vol), wed_vol, d_const, smul_zero, add_zero]

def project (c : Form 3) (x : W) (i : Ix) :=
  (-1 : K) ^ i.val * c x i.succAbove

def op₄ (s : Strip) (u : W → K) :=
  project (G.op .inward s (fourth u))

theorem zero₄ (s : Strip) : G.op₄ s 0 = 0 := by
  have h : fourth 0 = 0 := funext fun _ => zero_smul K vol
  rw [op₄, h, G.zero]
  funext x i; exact mul_zero _

theorem congr₄ (s : Strip) {u v} (e : Set.EqOn u v kTube) : G.op₄ s u = G.op₄ s v :=
  congrArg project (G.congr _ _ (a := fourth u) (c := fourth v)
    (fun _ hx => congrArg (· • vol) (e hx)))

variable [ArcTheory]

omit [Loom] in
theorem divergence {c : Form 3} {x} (h : HolAt c x) :
    ∑ i, Cal.D i (fun y => project c y i) x = d c x id := by
  rw [d, curl_apply]
  exact Finset.sum_congr rfl fun i _ =>
    (((h.hasDifZ (unit i)).apply i.succAbove).const_smul ((-1 : K) ^ i.val)).difZ

theorem works₄ [PhasePaletteTheory] {u : X → TField K} (hv : F.Valid) (hb : F.Bulk w u) :
    F.Bulk (w - 1000 * F.k) (fun z θ => G.op₄ (bandOf F z) (u z θ)) ∧
    ∀ z ∈ F.dom, ∀ θ, Primitive₄ (u z θ) (G.op₄ (bandOf F z) (u z θ)) := by
  have h := G.solves hv (by show 3 ≠ 0; decide) (data₄ hb)
  constructor
  · refine .pi fun i => ?_
    rw [← zero_add (w - _)]
    have p : Price 0 ((-1 : K) ^ i.val) := by simpa using (Price.one (A := K)).neg.pow i.val
    exact (h.bulk.apply i.succAbove).const_smul p
  · intro z hz θ x hx
    unfold op₄
    rw [divergence (germ (reg_bulk h.bulk hz θ) hx), h.eqn z hz θ x hx, fourth,
        Pi.smul_apply, vol_id, smul_eq_mul, mul_one]

@[instance_reducible]
def theory [PhasePaletteTheory] [KmanTheory] : GaugeTheory where
  gauge₁ := G.op₁
  gauge₂ := G.op₂
  gauge₄ := G.op₄
  gauge₁_zero := G.zero₁
  gauge₂_zero := G.zero₂
  gauge₄_zero := G.zero₄
  gauge₁_congr := G.congr₁
  gauge₂_congr := G.congr₂
  gauge₄_congr := G.congr₄
  gauge₁_works hv hb hc := G.works₁ hb hc hv
  gauge₂_works hv hb hc := G.works₂ hb hc hv
  gauge₄_works := G.works₄

end Operator

@[instance_reducible]
def makeTheory [DisplaceTheory] [StepTheory] [PaletteTheory] [PhasePaletteTheory]
    [ArcTheory] [KmanTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] : GaugeTheory :=
  (operator exists_displacement.choose_spec).theory

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Gauge.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge
