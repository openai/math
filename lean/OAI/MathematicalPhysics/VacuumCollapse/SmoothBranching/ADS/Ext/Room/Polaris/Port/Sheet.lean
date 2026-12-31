module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Horizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Working on the coincidence sheet

Coordinates `y` usually denote spherical coordinates with physical
radius last, `x` normalized coordinates with the last radius
stretched, so `thin x` is physical. `z` and `cos` are defined
in the stretched coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

section

variable (e : Port) (b i : Bool)

def exposed := e.thin ⁻¹' e.outside

def z (x : KV 4) := e.P.lines.z i (e.point b x)

def cos (x : KV 4) := e.P.lines.dot i (e.point b x)

def gap (x : KV 4) := 1 - e.cos b i x

def Hot (x : KV 4) := 0 ≤ e.cos b i x ∧ High 0 (e.z b i x)

def weight (x : KV 4) := e.P.s + |e.z b i x|

/-- On one sheet cell (normalized coordinates). -/
structure Near (x w : KV 4) : Prop where
  small : w ∈ disc e.P.T x
  close : x ∈ e.exposed → ∀ {i}, e.Hot b i x →
    ∀ {p}, ExactPrice p (e.weight b i x) → High p (e.z b i w - e.z b i x)

namespace Ready

variable {e} (h : e.Ready)
include h

theorem weight_pos (x) : 0 < e.weight b i x :=
  add_pos_of_pos_of_nonneg h.s_pos (abs_nonneg _)

theorem low_weight (x) : Low e.spin (e.weight b i x) := by
  apply h.s_price.low.of_abs_le
  rw [abs_of_pos (h.weight_pos b i x), abs_of_pos h.s_pos]
  exact le_add_of_nonneg_right (abs_nonneg _)

variable {b i} {x w : KV 4} {p : ℝ}

theorem abs_le_weight : |e.z b i x| ≤ |e.weight b i x| := by
  rw [abs_of_pos (h.weight_pos b i x)]
  exact le_add_of_nonneg_left h.s_pos.le

variable [AxK.Theory]

theorem exposed_near (hx : x ∈ e.exposed) :
    disc e.A x ⊆ e.exposed :=
  fun _ k => outside_near hx (h.thin_box (disc_anti h.A_pos.le k))

theorem point_outer (b) : Set.MapsTo (e.point b) e.exposed e.P.outer :=
  fun _ k => ⟨h.slab_embed b k.1, (h.outer_embed b k.1).mpr k⟩

theorem point_maps (b) (hx : e.thin x ∈ e.pad) (hp : 0 ≤ p) :
    Set.MapsTo (e.point b) (disc p x) (e.P.box p (e.point b x)) :=
  fun _ k => h.embed_maps_box hp b hx (h.thin_box k)

theorem pair (b i) (hx : x ∈ e.exposed) :
    e.z b i x ^ 2 + e.cos b i x ^ 2 = 1 :=
  h.line.pair _ (h.point_outer b hx)

theorem separate {j} (hx : x ∈ e.exposed) (k : e.Hot b i x) (k' : e.Hot b j x) :
    i = j :=
  h.line.disjoint (h.point_outer b hx) k k'

theorem abs_cos (b i) (hx : x ∈ e.exposed) : |e.cos b i x| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp
    (by linarith only [h.pair b i hx, sq_nonneg (e.z b i x)])

theorem gap_nonneg (b i) (hx : x ∈ e.exposed) : 0 ≤ e.gap b i x :=
  sub_nonneg.mpr ((le_abs_self _).trans (h.abs_cos b i hx))

theorem price_z (b i) (hx : x ∈ e.exposed) : Price 0 (e.z b i x) := by
  apply price_of_abs_le_one
  exact (sq_le_one_iff_abs_le_one _).mp
    (by linarith only [h.pair b i hx, sq_nonneg (e.cos b i x)])

theorem price_cos (b i) (hx : x ∈ e.exposed) : Price 0 (e.cos b i x) :=
  price_of_abs_le_one (h.abs_cos b i hx)

theorem price_gap (b i) (hx : x ∈ e.exposed) : Price 0 (e.gap b i x) :=
  Price.one.sub (h.price_cos b i hx)

theorem hot_bound (hx : x ∈ e.exposed) (k : e.Hot b i x) :
    |e.gap b i x| ≤ |e.z b i x| := by
  apply sq_le_sq.mp
  have ha := mul_nonneg (h.gap_nonneg b i hx) k.1
  unfold gap at *
  linarith only [ha, h.pair b i hx]

theorem hot_iff (b i) (hx : x ∈ e.exposed) :
    e.Hot b i x ↔ High 0 (e.gap b i x) := by
  refine ⟨fun k => k.2.of_abs_le (h.hot_bound hx k), fun hg => ⟨?_, ?_⟩⟩
  · have := hg.abs_lt_mon
    rw [mon_zero, abs_lt] at this
    exact le_of_lt (sub_lt_self_iff _ |>.mp this.2)
  · by_contra k
    change Low 0 _ at k
    apply k.mul k
    rw [show e.z b i x * e.z b i x = e.gap b i x * (1 + e.cos b i x) by
      unfold gap
      linarith only [h.pair b i hx]]
    exact hg.mul_price (Price.one.add (h.price_cos b i hx))

theorem lifts_z (b i) : LiftsOn (e.z b i) e.exposed :=
  (h.line.z i).lifts.comp ((e.lifts_point b).mono (Set.subset_univ _)) (h.point_outer b)

theorem lifts_gap (b i) : LiftsOn (e.gap b i) e.exposed :=
  (LiftsOn.const _).sub ((h.line.dot i).lifts.comp
    ((e.lifts_point b).mono (Set.subset_univ _)) (h.point_outer b))

variable [ArcTheory]

theorem hol_z (b i) (hx : x ∈ e.exposed) : Hol (e.z b i) (disc e.A x) :=
  ((h.line.z i).hol (h.point_outer b hx)).comp
    ((e.hol_point h b x).mono (disc_anti h.A_pos.le)) (h.point_maps b hx.1 h.A_pos.le)

theorem hol_gap (b i) (hx : x ∈ e.exposed) : Hol (e.gap b i) (disc e.A x) :=
  (Hol.const _).sub (((h.line.dot i).hol (h.point_outer b hx)).comp
    ((e.hol_point h b x).mono (disc_anti h.A_pos.le)) (h.point_maps b hx.1 h.A_pos.le))

theorem dif_z (b i) (hx : x ∈ e.exposed) (v) :
    difZ (e.z b i) x v =
      difZ (e.P.lines.z i) (e.point b x) (difZ (e.point b) x v) :=
  HolAt.difZ_comp
    ⟨_, ((h.line.z i).hol (h.point_outer b hx)).mono (h.disc_cart ..)⟩
    ⟨_, e.hol_point h b x⟩ _

theorem slope (b i) (hx : x ∈ e.exposed) {v} (hv : Price 0 v) :
    Price 0 (difZ (e.z b i) x v) := by
  rw [h.dif_z b i hx]
  apply h.line.slope _ (h.point_outer b hx) (h.price_dif_point b hx.1 hv)
  rw [h.dr_point b hx.1]
  exact hv.apply 3

theorem low_dif_z (hx : x ∈ e.exposed) (k : e.Hot b i x) :
    Low 0 (difZ (e.z b i) x ray) := by
  rw [h.dif_z b i hx, h.dif_point_ray b hx.1]
  exact h.line.radial (h.point_outer b hx) k

theorem high_z (b i) (hx : x ∈ e.exposed) (hw : w ∈ disc e.A x)
    (k : High p (w - x)) : High p (e.z b i w - e.z b i x) := by
  simpa only [zero_add] using
    (h.hol_z b i hx).high_sub_of_difZ
      (fun _ hu _ => h.slope b i (h.exposed_near hx hu))
      hw mem_disc_self k

theorem hot_near (hx : x ∈ e.exposed) (k : e.Hot b i x) (hw : w ∈ disc e.A x) :
    e.Hot b i w := by
  have hm : High 0 (e.gap b i w - e.gap b i x) := by
    simpa only [zero_add, sub_self] using
      (h.hol_gap b i hx).high_sub_disc
        (fun _ hu => h.price_gap b i (h.exposed_near hx hu)) hw mem_disc_self (mem_disc.mp hw)
  apply (h.hot_iff _ _ (h.exposed_near hx hw)).mpr
  simpa only [sub_add_cancel] using hm.add ((h.hot_iff _ _ hx).mp k)

end Ready

variable {e b i} {x w : KV 4}

theorem near_self : e.Near b x x :=
  ⟨mem_disc_self, fun _ _ _ => by simp⟩

theorem Near.same {p} (hw : e.Near b x w) (hx : x ∈ e.exposed) (k : e.Hot b i x)
    (g : ExactPrice p (e.weight b i x)) : ExactPrice p (e.weight b i w) := by
  have hh : High p (|e.z b i w| - |e.z b i x|) :=
    (hw.close hx k g).of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)
  have := g.add hh
  unfold weight at *
  rwa [add_assoc, add_sub_cancel] at this

namespace Ready

variable (h : e.Ready)
include h

theorem near_disc (hw : e.Near b x w) : w ∈ disc e.A x :=
  disc_anti h.A_le_T hw.small

variable [AxK.Theory] [ArcTheory]

theorem near_symm (hw : e.Near b x w) : e.Near b w x := by
  refine ⟨(mem_disc.mp hw.small).sub_symm, ?_⟩
  intro he i k p g
  have xd : x ∈ disc e.A w := (mem_disc.mp (h.near_disc hw)).sub_symm
  have hx := h.exposed_near he xd
  have kx := h.hot_near he k xd
  obtain ⟨q, fx⟩ := exists_exact (h.weight_pos b i x).ne'
  obtain rfl := g.uniq (hw.same hx kx fx)
  exact (hw.close hx kx fx).sub_symm

theorem near_trans {v} (hw : e.Near b x w) (hv : e.Near b w v) : e.Near b x v := by
  refine ⟨disc_subset hw.small hv.small, ?_⟩
  intro hx i k p g
  exact (hv.close (h.exposed_near hx (h.near_disc hw))
    (h.hot_near hx k (h.near_disc hw)) (hw.same hx k g)).sub_trans (hw.close hx k g)

theorem near_spin (b) (hw : w ∈ disc e.spin x) : e.Near b x w := by
  have k := disc_anti h.T_le_spin hw
  refine ⟨k, ?_⟩
  intro hx i _ p g
  exact (h.high_z b i hx (disc_anti h.A_le_T k) (mem_disc.mp hw)).mono
    (g.price.le (h.low_weight b i x))

theorem near_z (hw : e.Near b x w) (hx : x ∈ e.exposed) (hc : 0 ≤ e.cos b i x) :
    High 0 ((e.z b i w - e.z b i x) / e.weight b i x) := by
  by_cases k : High 0 (e.z b i x)
  · obtain ⟨p, g⟩ := exists_exact (h.weight_pos b i x).ne'
    simpa only [sub_self] using (hw.close hx ⟨hc, k⟩ g).div g.low
  · have hp : Low 0 (e.weight b i x) := Low.of_abs_le k h.abs_le_weight
    have d := h.near_disc hw
    simpa only [sub_self] using
      (h.high_z b i hx d ((mem_disc.mp d).mono h.A_pos.le)).div hp

end Ready

/-! ### Physical-coordinate cells -/

def cell (e : Port) (b) (y) := {v | e.Near b (e.expand y) (e.expand v)}

variable {y v : KV 4}

theorem cell_self : y ∈ e.cell b y := near_self

theorem stride (P : Pier) (m n : Pin) : Zones.stride P.s m n = P.R n.2 - P.R m.2 := by
  unfold Pier.R
  rw [← sub_div, sub_sub_sub_cancel_right]
  rfl

theorem pace_iff (P : Pier) (m n : Pin) :
    P.lines.frame.pace m n ↔ High P.T (n.1 - m.1) ∧ n.2 ∈ P.box P.T m.2 := by
  change (_ ∧ High _ (Zones.stride P.s _ _)) ↔ _
  rw [high_prod_iff, stride, and_assoc]
  rfl

namespace Ready

variable (h : e.Ready)
include h

theorem cell_thin (k : e.Near b x w) : e.thin w ∈ e.cell b (e.thin x) := by
  show e.Near ..; rwa [h.expand_thin, h.expand_thin]

theorem cell_box (b y) : e.cell b y ⊆ e.box e.P.T y := by
  intro v k
  have := h.thin_box (Near.small k)
  rwa [h.thin_expand, h.thin_expand] at this

theorem cell_disc (b y) : e.cell b y ⊆ disc 0 y :=
  fun _ k => (h.cell_box _ _ k).1.mono h.T_pos.le

variable [AxK.Theory]

theorem cell_pad (b) (hy : y ∈ e.pad) : e.cell b y ⊆ e.pad :=
  fun _ k => pad_near hy (e.box_mono h.T_pos.le (h.cell_box _ _ k))

variable [ArcTheory]

theorem cell_symm (k : v ∈ e.cell b y) : y ∈ e.cell b v := h.near_symm k

theorem cell_trans (k : v ∈ e.cell b y) : e.cell b v ⊆ e.cell b y :=
  fun _ => h.near_trans k

theorem cell_spin (b y) : e.box e.spin y ⊆ e.cell b y :=
  fun _ k => h.near_spin _ (e.expand_disc k)

theorem disc_cell (b y) : disc (e.spin + e.spin) y ⊆ e.cell b y :=
  (h.disc_box ..).trans (h.cell_spin ..)

theorem wide_cell (b y) : WideZ (e.cell b y) :=
  ⟨_, fun _ k => (h.disc_cell ..).trans (h.cell_trans k)⟩

theorem lines_near (hy : y ∈ e.pad) (k : v ∈ e.cell b y) :
    e.P.lines.near (0, embed b y) (0, embed b v) := by
  refine ⟨(pace_iff ..).mpr ⟨by simp,
    h.embed_maps_box h.T_pos.le b hy (h.cell_box _ _ k)⟩, ?_⟩
  intro ha i hc
  have he : e.expand y ∈ e.exposed := by
    show _ ∈ e.outside
    rw [h.thin_expand]
    exact (h.outer_embed _ hy).mp ha
  have hc' : 0 ≤ e.cos b i (e.expand y) := by
    rw [cos, point, h.thin_expand]
    exact hc
  have := h.near_z k he hc'
  simp only [weight, z, point, h.thin_expand] at this
  exact this

omit [ArcTheory] in
theorem cell_coords {m n : Pin} (hm : m.2 ∈ e.P.slab) (hb : 0 < isom b m.2 3)
    (k : e.P.lines.near m n) : coords b n.2 ∈ e.cell b (coords b m.2) := by
  have db := ((pace_iff ..).mp k.1).2
  refine ⟨e.expand_disc (h.coords_maps_box h.T_pos.le b hm db), ?_⟩
  intro he i ht p g
  have E : e.point b (e.expand (coords b m.2)) = m.2 := by
    rw [point, h.thin_expand]
    exact Gnomon.embed_coords hb
  have E' : e.point b (e.expand (coords b n.2)) = n.2 := by
    rw [point, h.thin_expand]
    exact Gnomon.embed_coords (h.side_near hm hb (db.1.mono h.T_pos.le))
  have hg : High 0 ((e.z b i (e.expand (coords b n.2)) - e.z b i (e.expand (coords b m.2))) /
      e.weight b i (e.expand (coords b m.2))) := by
    have ha := (h.point_outer b he).2
    have hc := ht.1
    rw [E] at ha
    rw [cos, E] at hc
    simp only [weight, z, E, E']
    exact k.2 ha i hc
  simpa only [div_mul_cancel₀ _ g.ne_zero, zero_add] using hg.mul_price g.price

end Ready

/-! ### Sheet regularity -/

section
variable [TransferTheory] [FilterTheory]

theorem lifts_dir_local {F R A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A B]
    [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    [AddCommGroup F] [Module K F] [Prices F] [Arcs F]
    [Cart F] [Reps F R] [AddCommGroup R] [Module ℝ R] [RepsCart F R] {f : A → F}
    {U} (k : LiftsOn f U) {r} (hu : ∀ x ∈ U, disc r x ⊆ U ∧ Hol f (disc r x)) (v) :
    LiftsOn (fun x => difZ f x v) U :=
  (k.difZ_local hu).comp (LiftsOn.id.pair (.const v)) (fun _ hx => ⟨hx, trivial⟩)

end

structure Reg (e : Port) (b : Bool) {F R : Type} [Arcs F] [Reps F R]
    (f : KV 4 → F) : Prop where
  lifts : LiftsOn f e.pad
  hol : ∀ y ∈ e.pad, Hol f (e.cell b y)
  time {y : KV 4} : y ∈ e.pad → ∀ t, f (AxK.shiftT t y) = f y

namespace Reg

variable {F R : Type} [Arcs F] [Reps F R] {f g : KV 4 → F}

theorem const (c : F) : e.Reg b (fun _ => c) :=
  ⟨.const _, fun _ _ => .const _, fun _ _ => rfl⟩

theorem congr [AxK.Theory] (k : e.Reg b f) (h : e.Ready) (eq : Set.EqOn f g e.pad) :
    e.Reg b g :=
  ⟨k.lifts.congr eq, fun y hy => (k.hol y hy).congr (eq.mono (h.cell_pad _ hy)),
    fun hy t => (eq (pad_shift _ hy t)).symm.trans ((k.time hy t).trans (eq hy))⟩

section

variable [AddCommGroup F] [Module K F] [Prices F] [Cart F]
  [AddCommGroup R] [Module ℝ R] [RepsCart F R]

theorem add (k : e.Reg b f) (l : e.Reg b g) : e.Reg b (fun x => f x + g x) :=
  ⟨k.lifts.add l.lifts, fun y hy => (k.hol y hy).add (l.hol y hy),
    fun hy t => congrArg₂ _ (k.time hy t) (l.time hy t)⟩

theorem sub (k : e.Reg b f) (l : e.Reg b g) : e.Reg b (fun x => f x - g x) :=
  ⟨k.lifts.sub l.lifts, fun y hy => (k.hol y hy).sub (l.hol y hy),
    fun hy t => congrArg₂ _ (k.time hy t) (l.time hy t)⟩

theorem neg (k : e.Reg b f) : e.Reg b (fun x => -f x) :=
  ⟨k.lifts.neg, fun y hy => (k.hol y hy).neg,
    fun hy t => congrArg _ (k.time hy t)⟩

theorem smul {u : KV 4 → K} (k : e.Reg b u) (l : e.Reg b f) :
    e.Reg b (fun x => u x • f x) :=
  ⟨k.lifts.smul l.lifts, fun y hy => (k.hol y hy).smul (l.hol y hy),
    fun hy t => congrArg₂ _ (k.time hy t) (l.time hy t)⟩

end

variable [AxK.Theory] [ArcTheory] (k : e.Reg b f) (h : e.Ready)

include k h

theorem hol_spin (hy : y ∈ e.pad) : Hol f (e.box e.spin y) :=
  (k.hol y hy).mono (h.cell_spin b y)

theorem hol_disc (hy : y ∈ e.pad) : Hol f (disc (e.spin + e.spin) y) :=
  (k.hol y hy).mono (h.disc_cell b y)

theorem holAt (hy : y ∈ e.pad) : HolAt f y := ⟨_, k.hol_disc h hy⟩

theorem dif [TransferTheory] [FilterTheory]
    [AddCommGroup F] [Module K F] [Prices F] [Cart F]
    [AddCommGroup R] [Module ℝ R] [RepsCart F R] (v) :
    e.Reg b (fun y => difZ f y v) := by
  exact
    { lifts := lifts_dir_local k.lifts (fun y hy =>
        ⟨(h.disc_cell ..).trans (h.cell_pad b hy), k.hol_disc h hy⟩) v
      hol := fun y hy => (k.hol y hy).hol_difZ_const (h.wide_cell ..) v
      time := by
        intro y hy t
        let g z := f (AxK.shiftT t z)
        apply Eq.trans (b := difZ g y v)
        · apply difZ_congr_line
          refine Filter.Eventually.of_forall (fun s => congrArg f ?_)
          have eq (v) : AxK.shiftT t y + v = AxK.shiftT t (y + v) := by
            ext i; fin_cases i
            · exact add_right_comm _ _ _
            all_goals rfl
          exact eq _
        · exact difZ_congr ((h.wide_pad.near hy).mono (fun _ hz => k.time hz t)) _ }

end Reg

namespace Ready

variable [AxK.Theory] [ArcTheory] (h : e.Ready)
include h

variable {F R : Type} [Arcs F] [Reps F R] {f : KV 4 → F}

theorem reg_embed (b) (k : Lifts f) (ha : On e.P.lines.probes fun u => f u.2)
    (ht : ∀ x t, f (AxK.shiftT t x) = f x) :
    e.Reg b (fun y => f (embed b y)) := by
  refine ⟨?_, ?_, by intros; rw [Gnomon.embed_shift, ht]⟩
  · exact k.comp ((Gnomon.lifts_embed _).mono (Set.subset_univ _)) (fun _ _ => trivial)
  intro y hy a ka ma
  have arc := Gnomon.hol_embed b y ka (fun _ ht => h.cell_disc b y (ma ht))
  have h₀ := ma zero_mem_delta
  have hp := h.cell_pad _ hy h₀
  apply ha (fun t => (0, embed b (a t)))
  exact ⟨(Arc.const _).pair arc, h.line.region (h.slab_embed b hp),
    fun _ ht => h.lines_near hp (h.cell_trans (h.cell_symm h₀) (ma ht))⟩

/-- A field supported in the slab, regular in both spherical charts,
transfers back through the line probes (even outside the slab). -/
theorem on_probes [Zero F] (sup : Function.support f ⊆ e.P.slab)
    (k : ∀ b, e.Reg b (fun y => f (embed b y))) :
    On e.P.lines.probes (fun u => f u.2) := by
  rintro a ⟨ka, _, ma⟩
  have mob : Set.MapsTo (fun t => (a t).2) delta (e.P.box 0 (a 0).2) :=
    fun t ht => Pier.box_mono h.T_pos.le (((pace_iff ..).mp (ma _ ht).1).2)
  by_cases hm : (a 0).2 ∈ e.P.slab
  · obtain ⟨b, hb⟩ := h.exists_side hm
    have arc := Gnomon.hol_coords b (h.vertical_low hm) ka.snd (fun _ ht => (mob ht).1)
    apply ((k b).hol _ (h.pad_coords hm hb) arc
      (fun _ ht => h.cell_coords hm hb (ma _ ht))).congr
    intro t ht
    exact congrArg f (Gnomon.embed_coords (h.side_near hm hb (mob ht).1))
  · apply (Arc.const 0).congr
    intro t ht
    symm
    by_contra hs
    exact hm (h.slab_near (sup hs) (Pier.box_symm (mob ht)))

theorem broad [Zero F] (sup : Function.support f ⊆ e.P.slab)
    (k : ∀ b, e.Reg b (fun y => f (embed b y))) (x) :
    Hol f (e.P.box e.spin x) := by
  by_cases hx : x ∈ e.P.slab
  · obtain ⟨b, hb⟩ := h.exists_side hx
    have sub : e.P.box e.spin x ⊆ disc 0 x := fun _ hz => hz.1.mono h.spin_pos.le
    apply (((k b).hol_spin h (h.pad_coords hx hb)).comp
      ((Gnomon.hol_coords b (h.vertical_low hx)).mono sub)
      (h.coords_maps_box h.spin_pos.le b hx)).congr
    intro z hz
    exact congrArg f (Gnomon.embed_coords (h.side_near hx hb (sub hz)))
  · apply (Hol.const 0).congr
    intro z hz
    symm
    by_contra hs
    exact hx (h.slab_near (sup hs) (Pier.box_mono h.spin_pos.le (Pier.box_symm hz)))

end Ready

end

/-! ## Radial alignment

The two possible sheets are disjoint and have simple radial roots.
Construct one approximate inverse that works for either sheet: in
the denominator combine the two radial derivatives, damped with
the cosine gaps so each possible root wins at home (without any
piecewise selectors). -/

section
variable (e : Port) (b i : Bool)

def speed (x : KV 4) := difZ (e.z b i) x ray

def den (x) :=
  e.speed b false x ^ 2 * e.gap b true x +
  e.speed b true x ^ 2 * e.gap b false x +
  e.gap b false x * e.gap b true x

def tooth (x) := e.speed b i x * e.gap b (!i) x / e.den b x

theorem den_eq (x) :
    e.den b x =
      e.speed b i x ^ 2 * e.gap b (!i) x +
        (e.speed b (!i) x ^ 2 + e.gap b (!i) x) * e.gap b i x := by
  cases i <;> simp only [den, Bool.not_true, Bool.not_false] <;> ring

end

namespace Ready

variable [AxK.Theory] [ArcTheory] {e : Port} (h : e.Ready)
  {b i : Bool} {x : KV 4}
include h

theorem price_speed (b i) (hx : x ∈ e.exposed) : Price 0 (e.speed b i x) :=
  h.slope b i hx price_ray

theorem price_den (b) (hx : x ∈ e.exposed) : Price 0 (e.den b x) := by
  have aux (i j) : Price 0 (e.speed b i x ^ 2 * e.gap b j x) := by
    simpa only [mul_zero, add_zero] using ((h.price_speed b i hx).pow 2).mul (h.price_gap b j hx)
  apply ((aux false true).add (aux true false)).add
  simpa only [add_zero] using (h.price_gap b false hx).mul (h.price_gap b true hx)

private theorem low_den_hot (hx : x ∈ e.exposed) (k : e.Hot b i x) : Low 0 (e.den b x) := by
  have gl : Low 0 (e.gap b (!i) x) := by
    intro hm
    have := h.separate hx k ((h.hot_iff _ _ hx).mpr hm)
    simp at this
  have sl : Low 0 (e.speed b i x) := h.low_dif_z hx k
  have lo : Low 0 (e.speed b i x ^ 2 * e.gap b (!i) x) := by
    simpa only [mul_zero, add_zero] using (sl.pow 2).mul gl
  apply lo.of_abs_le
  have g₁ := h.gap_nonneg b i hx
  have g₂ := h.gap_nonneg b (!i) hx
  rw [e.den_eq b i, abs_of_nonneg (by positivity)]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_abs_self _)

theorem low_den (b) (hx : x ∈ e.exposed) : Low 0 (e.den b x) := by
  by_cases kh : ∃ i, e.Hot b i x
  · exact h.low_den_hot hx kh.choose_spec
  have gl (i) : Low 0 (e.gap b i x) :=
    fun k => kh ⟨i, (h.hot_iff b i hx).mpr k⟩
  have lo : Low 0 (e.gap b false x * e.gap b true x) := by
    simpa only [add_zero] using (gl false).mul (gl true)
  apply lo.of_abs_le
  have g₁ := h.gap_nonneg b false hx
  have g₂ := h.gap_nonneg b true hx
  rw [den, abs_of_nonneg (by positivity)]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_abs_self _)

theorem price_tooth (b i) (hx : x ∈ e.exposed) : Price 0 (e.tooth b i x) := by
  simpa only [tooth, add_zero, sub_zero] using
    ((h.price_speed b i hx).mul (h.price_gap b (!i) hx)).div (h.low_den b hx)

theorem tooth_inverse (hx : x ∈ e.exposed) (k : e.Hot b i x)
    {p} (g : Price p (e.weight b i x)) :
    Price p (1 - e.speed b i x * e.tooth b i x) ∧ Price p (e.tooth b (!i) x) := by
  have hg := (g.of_abs_le h.abs_le_weight).of_abs_le (h.hot_bound hx k)
  have hd := h.low_den b hx
  have hs := h.price_speed b (!i) hx
  have hs2 : Price 0 (e.speed b (!i) x ^ 2) := by
    simpa only [mul_zero] using hs.pow 2
  have eq : 1 - e.speed b i x * e.tooth b i x =
      (e.speed b (!i) x ^ 2 + e.gap b (!i) x) * e.gap b i x / e.den b x := by
    rw [tooth, ← mul_div_assoc, one_sub_div hd.ne_zero]
    congr 1
    rw [e.den_eq b i]
    ring
  constructor
  · rw [eq]
    simpa only [zero_add, sub_zero] using ((hs2.add (h.price_gap b (!i) hx)).mul hg).div hd
  · simpa only [tooth, Bool.not_not, zero_add, sub_zero] using (hs.mul hg).div hd

theorem hol_speed (b i) (hx : x ∈ e.exposed) : Hol (e.speed b i) (disc e.A x) :=
  (h.hol_z b i hx).hol_difZ_const (.disc ..) _

theorem hol_tooth (b i) (hx : x ∈ e.exposed) : Hol (e.tooth b i) (disc e.A x) := by
  have s j := h.hol_speed b j hx
  have g j := h.hol_gap b j hx
  have d : Hol (e.den b) (disc e.A x) :=
    ((((s false).pow 2).mul (g true)).add (((s true).pow 2).mul (g false))).add
      ((g false).mul (g true))
  exact ((s i).mul (g (!i))).div d (fun y ky =>
    ⟨h.price_den b (h.exposed_near hx ky), h.low_den b (h.exposed_near hx ky)⟩)

variable [TransferTheory] [FilterTheory]

theorem lifts_speed (b i) : LiftsOn (e.speed b i) e.exposed :=
  lifts_dir_local (h.lifts_z b i) (fun _ hx => ⟨h.exposed_near hx, h.hol_z b i hx⟩) _

theorem lifts_tooth (b i) : LiftsOn (e.tooth b i) e.exposed := by
  have s := h.lifts_speed b
  have g := h.lifts_gap b
  have d : LiftsOn (e.den b) e.exposed :=
    ((((s false).pow 2).mul (g true)).add (((s true).pow 2).mul (g false))).add
      ((g false).mul (g true))
  exact ((s i).mul (g (!i))).div d (fun _ hx => (h.low_den b hx).ne_zero)

end Ready

/-! ### Finite Newton shift -/

section

variable (e : Port) (b i : Bool)

def error (x y : KV 4) (t : K) := e.z b i (y + t • ray) - e.z b i x - e.speed b i x * t

def nudge (x y : KV 4) (t : K) :=
  -(e.tooth b false x * e.error b false x y t + e.tooth b true x * e.error b true x y t)

def move (x y : KV 4) : ℕ → K
  | 0 => 0
  | n+1 => e.nudge b x y (move x y n)

@[simp] theorem move_self (x) (n) : e.move b x x n = 0 := by
  induction n with
  | zero => rw [move]
  | succ n ih => rw [move, ih]; simp [nudge, error]

def count := ⌈e.spin / e.A⌉₊ + 1

def adjust (x y : KV 4) := e.move b x y e.count

end

theorem disc_ray {x y : KV 4} {p : ℝ} {t : K} (hy : y ∈ disc p x) (ht : High p t) :
    y + t • ray ∈ disc p x := by
  apply disc_subset hy
  apply add_mem_disc
  simpa only [add_zero] using ht.smul_price price_ray

namespace Ready

variable {e : Port} (h : e.Ready)
include h

theorem count_enough : e.spin < e.P.T + e.count * e.A := by
  have gl := (div_le_iff₀ h.A_pos).mp (Nat.le_ceil (e.spin / e.A))
  unfold count
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith only [gl, h.T_pos, h.A_pos]

theorem shrink {x : KV 4} : disc e.P.T x ⊆ disc e.A x := disc_anti h.A_le_T

variable [AxK.Theory] [ArcTheory] (b i : Bool) {x y : KV 4} {s t : K} {p : ℝ}

theorem high_error (hx : x ∈ e.exposed) (hy : y ∈ disc e.P.T x) (ht : High e.P.T t) :
    High e.P.T (e.error b i x y t) := by
  have hz := disc_ray hy ht
  apply (h.high_z b i hx (h.shrink hz) (mem_disc.mp hz)).sub
  simpa only [zero_add] using (h.price_speed b i hx).mul_high ht

theorem high_move (hx : x ∈ e.exposed) (hy : y ∈ disc e.P.T x) (n) :
    High e.P.T (e.move b x y n) := by
  induction n with
  | zero => rw [move]; exact High.zero
  | succ n ih =>
    have g i := (h.price_tooth b i hx).mul_high (h.high_error b i hx hy ih)
    rw [move, nudge]
    simpa only [zero_add] using ((g false).add (g true)).neg

theorem error_secant (hx : x ∈ e.exposed) (hy : y ∈ disc e.P.T x)
    (hs : High e.P.T s) (ht : High e.P.T t)
    (hp : e.P.T ≤ p) (hg : Price p (s - t)) :
    Price (p + e.A) (e.error b i x y s - e.error b i x y t) := by
  have xs := disc_ray hy hs
  have xt := disc_ray hy ht
  have eq : y + s • ray - (y + t • ray) = (s - t) • ray := by
    rw [sub_smul]; abel
  have dp : Price p (y + s • ray - (y + t • ray)) := by
    rw [eq]
    simpa only [add_zero] using hg.smul price_ray
  have sec := (h.hol_z b i hx).price_secant_disc
    (fun _ hw => h.price_z b i (h.exposed_near hx hw))
    (h.shrink xt) (h.shrink xs) hp (mem_disc.mp xt).price dp
  have hz : HolAt (e.z b i) x := ⟨_, h.hol_z b i hx⟩
  rw [eq, hz.difZ_dir_smul, smul_eq_mul] at sec
  unfold error speed
  convert sec.mono (show p + e.A ≤ _ by linarith only [h.T_room, h.A_pos]) using 1
  ring

theorem move_secant (hx : x ∈ e.exposed) (hy : y ∈ disc e.P.T x) (n : ℕ) :
    Price (e.P.T + n * e.A) (e.move b x y n - e.move b x y (n+1)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact ((h.high_move b hx hy _).sub (h.high_move b hx hy _)).price
  | succ n ih =>
    have hp : e.P.T ≤ e.P.T + n * e.A :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.A_pos.le)
    have g i := (h.price_tooth b i hx).mul
      (h.error_secant b i hx hy (h.high_move b hx hy _) (h.high_move b hx hy _) hp ih)
    have sec := ((g false).add (g true)).neg
    rw [zero_add] at sec
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    -- Don't expand the recursion below n.
    change Price _ (e.nudge b x y (e.move b x y n) - e.nudge b x y (e.move b x y (n+1)))
    unfold nudge
    convert sec using 1
    ring

omit h [AxK.Theory] [ArcTheory] in
private theorem z_gap_eq :
    e.z b i (y + t • ray) - e.z b i x =
      (1 - e.speed b i x * e.tooth b i x) * e.error b i x y t -
      e.speed b i x * e.tooth b (!i) x * e.error b (!i) x y t +
      e.speed b i x * (t - e.nudge b x y t) := by
  have k : e.nudge b x y t =
      -(e.tooth b i x * e.error b i x y t + e.tooth b (!i) x * e.error b (!i) x y t) := by
    cases i <;> simp [nudge, add_comm]
  rw [k]
  have hv : e.error b i x y t =
      e.z b i (y + t • ray) - e.z b i x - e.speed b i x * t := rfl
  linear_combination -hv

theorem near_adjust (hx : x ∈ e.exposed) (hy : y ∈ disc e.P.T x) :
    e.Near b x (y + e.adjust b x y • ray) := by
  have ht : High e.P.T (e.adjust b x y) := h.high_move b hx hy e.count
  refine ⟨disc_ray hy ht, ?_⟩
  intro _ j k p g
  have hu := h.price_speed b j hx
  have he i := (h.high_error b i hx hy ht).mono h.T_pos.le
  obtain ⟨g₁, g₂⟩ := h.tooth_inverse hx k g.price
  have hd := (h.move_secant b hx hy e.count).high h.count_enough
  rw [z_gap_eq]
  apply High.add
  · apply High.sub
    · simpa only [add_zero] using g₁.mul_high (he j)
    · simpa only [add_zero, zero_add] using (hu.mul g₂).mul_high (he (!j))
  · have hs : p ≤ e.spin := g.price.le (h.low_weight b j x)
    exact (hu.mul_high hd).mono (by simpa only [zero_add] using hs)

theorem near_radial (ht : High e.P.T t) (k : e.Near b x (x + t • ray)) {s : K}
    (hs : |s| ≤ |t|) : e.Near b x (x + s • ray) := by
  have ks := disc_ray (mem_disc_self (x := x)) (ht.of_abs_le hs)
  refine ⟨ks, ?_⟩
  intro hx i kh p g
  apply h.high_z b i hx (h.shrink ks)
  rw [add_sub_cancel_left, ← add_zero p]
  apply High.smul_price _ price_ray
  suffices High p t from this.of_abs_le hs
  by_contra ht'
  change Low p t at ht'
  obtain ⟨q, qt⟩ := exists_exact ht'.ne_zero
  have rem := h.error_secant b i hx mem_disc_self ht High.zero
    (ht.lt qt.low).le (by simpa using qt.price)
  have hm := rem.high (show q < _ from lt_add_of_pos_right _ h.A_pos)
  simp only [error, zero_smul, add_zero, sub_self, mul_zero, sub_zero] at hm
  have zz := (k.close hx kh g).mono (qt.price.le ht')
  have hq : High q (e.speed b i x * t) := by
    simpa only [sub_sub_cancel] using zz.sub hm
  apply (h.low_dif_z hx kh).mul qt.low
  rw [zero_add]
  exact hq

theorem hol_move (hx : x ∈ e.exposed) (n) :
    Hol (fun v => e.move b v.1 v.2 n) (disc e.P.T x ×ˢ disc e.P.T x) := by
  induction n with
  | zero => exact Hol.const _
  | succ n ih =>
    let U := disc e.P.T x ×ˢ disc e.P.T x
    have mx : Set.MapsTo Prod.fst U (disc e.A x) :=
      fun _ kv => h.shrink kv.1
    have ms : Set.MapsTo (fun v => v.2 + e.move b v.1 v.2 n • ray) U (disc e.A x) := by
      rintro ⟨u, w⟩ ⟨ku, kw⟩
      have d : w ∈ disc e.P.T u := (disc_eq ku).symm ▸ kw
      exact h.shrink (disc_ray kw
        (h.high_move b (h.exposed_near hx (h.shrink ku)) d n))
    have he i : Hol
        (fun v => e.tooth b i v.1 * e.error b i v.1 v.2 (e.move b v.1 v.2 n)) U := by
      apply ((h.hol_tooth b i hx).comp Hol.id.fst mx).mul
      exact (((h.hol_z b i hx).comp (Hol.id.snd.add (ih.smul (.const ray))) ms).sub
        ((h.hol_z b i hx).comp Hol.id.fst mx)).sub
        (((h.hol_speed b i hx).comp Hol.id.fst mx).mul ih)
    exact ((he false).add (he true)).neg

theorem lifts_move [TransferTheory] [FilterTheory] (n) :
    LiftsOn (fun v : KV 4 × KV 4 => e.move b v.1 v.2 n)
      {v | v.1 ∈ e.exposed ∧ v.2 ∈ disc e.P.T v.1} := by
  induction n with
  | zero => exact LiftsOn.const _
  | succ n ih =>
    let U : Set (KV 4 × KV 4) := {v | v.1 ∈ e.exposed ∧ v.2 ∈ disc e.P.T v.1}
    have mx : Set.MapsTo Prod.fst U e.exposed :=
      fun _ kv => kv.1
    have ms : Set.MapsTo (fun v => v.2 + e.move b v.1 v.2 n • ray) U e.exposed :=
      fun _ kv => h.exposed_near kv.1 (h.shrink (disc_ray kv.2 (h.high_move b kv.1 kv.2 n)))
    have he i : LiftsOn
        (fun v => e.tooth b i v.1 * e.error b i v.1 v.2 (e.move b v.1 v.2 n)) U := by
      apply ((h.lifts_tooth b i).comp LiftsOn.id.fst mx).mul
      exact (((h.lifts_z b i).comp (LiftsOn.id.snd.add (ih.smul (.const ray))) ms).sub
        ((h.lifts_z b i).comp LiftsOn.id.fst mx)).sub
        (((h.lifts_speed b i).comp LiftsOn.id.fst mx).mul ih)
    exact ((he false).add (he true)).neg

end Ready

/-- Arc-analytic aligning motion on a disc bundle. `U` is the base
in normalized coordinates, `D (x,y)` the amount of radial shift
aimed at the `x`-cell from `y`. -/
structure Alignment (e : Port) (b : Bool) where
  U : Set (KV 4)
  D : KV 4 × KV 4 → K
  wide {x} : x ∈ U → disc e.P.T x ⊆ U
  lifts : LiftsOn D {v | v.1 ∈ U ∧ v.2 ∈ disc e.P.T v.1}
  hol {x} : x ∈ U → Hol D (disc e.P.T x ×ˢ disc e.P.T x)
  self (x) : D (x, x) = 0
  high {x y} : x ∈ U → y ∈ disc e.P.T x → High e.P.T (D (x, y))
  align {x y} : x ∈ U → y ∈ disc e.P.T x → e.Near b x (y + D (x, y) • ray)

namespace Ready
variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory] {e : Port} (h : e.Ready)
include h

/-- An aligning motion is available across each entire radial segment. -/
theorem alignment (b y) (hy : y ∈ e.pad) :
    ∃ a : e.Alignment b, ∀ t ∈ e.P.band, e.expand (e.setR y t) ∈ a.U := by
  by_cases he : y ∈ e.outside
  · refine ⟨
      { U := e.exposed
        D := fun v => e.adjust b v.1 v.2
        wide := fun k => h.shrink.trans (h.exposed_near k)
        lifts := h.lifts_move b _
        hol := fun k => h.hol_move b k _
        self := fun _ => move_self ..
        high := fun k d => h.high_move b k d _
        align := fun k d => h.near_adjust b k d },
      ?_⟩
    intro t ht
    show e.thin _ ∈ e.outside
    rw [h.thin_expand]
    exact h.outside_setR he ht
  · refine ⟨
      { U := e.exposedᶜ
        D := fun _ => 0
        wide := fun k _ d g =>
          k (h.exposed_near g (h.shrink (mem_disc.mp d).sub_symm))
        lifts := .const _
        hol := fun _ => .const _
        self := fun _ => rfl
        high := fun _ _ => .zero
        align := fun k d => by rw [zero_smul, add_zero]; exact ⟨d, fun g => (k g).elim⟩ },
      ?_⟩
    intro t _ ht
    change e.thin _ ∈ e.outside at ht
    rw [h.thin_expand] at ht
    exact he ⟨hy, by simpa only [q_setR] using ht.2⟩

end Ready

namespace Alignment

variable {e : Port} {b : Bool} (a : e.Alignment b) {x y : KV 4}

def bundle := {v : KV 4 × KV 4 | v.1 ∈ a.U ∧ v.2 ∈ disc e.P.T v.1}

theorem bundle_square (hx : x ∈ a.U) : disc e.P.T (x, x) ⊆ a.bundle := by
  rw [disc_prod]
  rintro v ⟨g, k⟩
  refine ⟨a.wide hx g, ?_⟩
  rwa [disc_eq g]

theorem bundle_disc {z} (hz : z ∈ a.bundle) : disc e.P.T z ⊆ a.bundle := by
  refine Set.Subset.trans ?_ (a.bundle_square hz.1)
  apply disc_subset
  rw [disc_prod]
  exact ⟨mem_disc_self, hz.2⟩

theorem hol_bundle {z} (hz : z ∈ a.bundle) : Hol a.D (disc e.P.T z) := by
  rw [disc_prod, disc_eq hz.2]
  exact a.hol hz.1

theorem lifts_dir [TransferTheory] [FilterTheory] (v) :
    LiftsOn (fun z => difZ a.D z v) a.bundle :=
  lifts_dir_local a.lifts (fun _ hz => ⟨a.bundle_disc hz, a.hol_bundle hz⟩) _

theorem diag (hx : x ∈ a.U) : (x,x) ∈ a.bundle := ⟨hx, mem_disc_self⟩

/-! ### Tangential tests

Infinitesimal moves from the alignment specify a tilt that we'll
use for testing tangential derivatives on short radial strips.
This tilt varies with position; the primitive argument will only
need the slope estimates through each given rod at a time. -/

def tilt (x : KV 4) : KV 4 :=
  fun i => if i = 3 then 0 else difZ a.D (x, x) (0, Pi.single i 1)

def c (y) := ray - e.P.s • a.tilt (e.expand y)

theorem lifts_tilt [TransferTheory] [FilterTheory] : LiftsOn a.tilt a.U := by
  apply LiftsOn.pi
  intro i
  by_cases gi : i = 3
  · simp only [tilt, ite_eq_left gi]; exact LiftsOn.const _
  · simp only [tilt, ite_eq_right gi]
    exact (a.lifts_dir _).comp (LiftsOn.id.pair .id) (fun _ hx => a.diag hx)

theorem lifts_c [TransferTheory] [FilterTheory] : LiftsOn a.c (e.expand ⁻¹' a.U) :=
  (LiftsOn.const _).sub ((LiftsOn.const _).smul
    (a.lifts_tilt.comp (e.lifts_expand.mono (Set.subset_univ _)) fun _ k => k))

theorem normed (y) : a.c y ⬝ᵥ ray = 1 := by
  simp [ray, c, tilt]

variable [ArcTheory]

theorem hol_tilt (hx : x ∈ a.U) : Hol a.tilt (disc e.P.T x) := by
  apply hol_pi_iff.mpr
  intro i
  by_cases gi : i = 3
  · simp only [tilt, ite_eq_left gi]; exact Hol.const _
  · simp only [tilt, ite_eq_right gi]
    exact ((a.hol hx).hol_difZ_const (.prod (.disc ..) (.disc ..)) _).comp
      (Hol.id.pair .id) (fun _ k => ⟨k,k⟩)

theorem hol_c (hy : e.expand y ∈ a.U) : Hol a.c (e.box e.P.T y) :=
  (Hol.const _).sub ((Hol.const _).smul ((a.hol_tilt hy).comp e.hol_expand (fun _ =>
    e.expand_disc)))

theorem price_dir {z v} (hz : z ∈ a.bundle) (hv : Price 0 v) : Price 0 (difZ a.D z v) := by
  have k : ∀ w ∈ disc e.P.T z, Price e.P.T (a.D w) := by
    intro w kw
    have hw := a.bundle_disc hz kw
    exact (a.high hw.1 hw.2).price
  simpa only [add_zero, sub_self] using
    (a.hol_bundle hz).price_difZ_disc k mem_disc_self hv

theorem price_tilt (hx : x ∈ a.U) : Price 0 (a.tilt x) := by
  apply price_pi_iff.mpr
  intro i
  unfold tilt
  split
  · exact .zero
  · exact a.price_dir (a.diag hx) (Price.zero.pair (Gnomon.price_single _))

variable (h : e.Ready)
include h

theorem price_gap (hy : e.expand y ∈ a.U) : Price e.spin (a.c y - ray) := by
  rw [c, sub_sub_cancel_left]
  simpa only [add_zero] using (h.s_price.price.smul (a.price_tilt hy)).neg

theorem price_N (hy : e.expand y ∈ a.U) : Price (-e.P.T) (difZ a.c y ray) := by
  have hc := (a.hol_c hy).mono (h.disc_box ..)
  have d := (hc.sub (.const ray)).price_difZ_disc
    (fun w kw => a.price_gap h (a.wide hy (e.expand_disc (h.disc_box _ _ kw))))
    mem_disc_self price_ray
  have hca : HolAt a.c y := ⟨_, hc⟩
  rw [hca.difZ_sub (.const ray), difZ_const, sub_zero] at d
  exact d.mono (by linarith)

theorem tangent (hy : e.expand y ∈ a.U) (i : Fin 4) :
    ∃ γ : K → KV 4,
      γ 0 = y ∧ Arc γ ∧ Set.MapsTo γ delta (e.cell b y) ∧
      HasDifZ γ 0 1 (mon e.P.T •
        (Pi.single i 1 - (a.c y ⬝ᵥ Pi.single i 1) • ray)) := by
  by_cases gi : i = 3
  · subst i
    refine ⟨fun _ => y, rfl, .const _, fun _ _ => cell_self, ?_⟩
    change HasDifZ _ _ _ (_ • (ray - (a.c y ⬝ᵥ ray) • ray))
    rw [a.normed, one_smul, sub_self, smul_zero]
    exact .const _
  let v : KV 4 := Pi.single i 1
  let x := e.expand y
  let m := mon e.P.T
  let p (t : K) := x + t • m • v
  let j (t : K) := p t + a.D (x, p t) • ray
  have p₀ : p 0 = x := by simp only [p, zero_smul, add_zero]
  have j₀ : j 0 = x := by simp only [j, p₀, a.self, zero_smul, add_zero]
  have md : Price e.P.T (m • v) := by
    simpa only [add_zero] using (Price.mon e.P.T).smul (Gnomon.price_single i)
  have pd : Set.MapsTo p delta (disc e.P.T x) := by
    intro t ht
    exact add_mem_disc (by simpa only [zero_add] using (mem_delta.mp ht).smul_price md)
  refine ⟨fun t => e.thin (j t), (congrArg e.thin j₀).trans (h.thin_expand _), ?_, ?_, ?_⟩
  · have ap : Arc p := (Arc.const _).add (Arc.id.smul (.const _))
    have aj := ap.add (((a.hol hy) ((Arc.const x).pair ap)
      (fun _ ht => ⟨mem_disc_self, pd ht⟩)).smul (.const ray))
    exact e.hol_thin aj (Set.mapsTo_univ ..)
  · intro t ht
    have := h.cell_thin (a.align hy (pd ht))
    rwa [h.thin_expand] at this
  · have dp : HasDifZ p 0 1 (m • v) := by
      have := (HasDifZ.const x).add ((HasDifZ.id (x := 0) (v := 1)).smul (.const (m • v)))
      rw [zero_add, one_smul, smul_zero, add_zero] at this
      exact this
    have dh : HolAt a.D (x, x) := ⟨_, a.hol_bundle (a.diag hy)⟩
    have dq := ((HasDifZ.const x).pair dp).comp
      (show HolAt a.D (x, p 0) by rw [p₀]; exact dh)
    rw [p₀, show (0, m • v) = m • ((0 : KV 4), v) by simp, dh.difZ_dir_smul] at dq
    let d := difZ a.D (x,x) (0,v)
    have dj : HasDifZ j 0 1 (m • (v + d • ray)) := by
      have := dp.add (dq.smul (.const ray))
      rw [smul_zero, add_zero, smul_assoc, ← smul_add] at this
      exact this
    have hv : v 3 = 0 := Pi.single_eq_of_ne (Ne.symm gi) _
    have ht : difZ e.thin (j 0) v = v := by rw [dif_thin, hv, mul_zero, ← hv, withRad_self]
    have hg : HolAt e.thin (j 0) := ⟨0, e.hol_thin⟩
    have dc : a.c y ⬝ᵥ Pi.single i 1 = -(d * e.P.s) := by
      simp [c, ray, tilt, gi, d, v, x, mul_comm]
    have := dj.comp hg
    rw [hg.difZ_dir_smul, hg.difZ_dir_add, ht, hg.difZ_dir_smul,
      dif_thin_ray, smul_smul] at this
    rw [dc, neg_smul, sub_neg_eq_add]
    exact this

end Alignment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port
