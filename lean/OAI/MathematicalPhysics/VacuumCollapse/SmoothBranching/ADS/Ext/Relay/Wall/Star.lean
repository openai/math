module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Packing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Mount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Splitters
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Cistern

/-!
# The trajectory chart in physical coordinates

Chart packing and peak comparison (`Pack`, `Podium`).

Turn the two-tier chart estimates into position and speed information
for use on the exact pencils.
Normalized coordinates are particularly important for speeds: a crude
absolute error would no longer be small after division by the photon
width. Consequently we identify the frame exactly as well as its first
derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Star

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section
open Ultra ZoomCalc Zinc Roads Silo Set Filter
open Room (Pin)
open Room.Zones (ray)

open ZoomCalc.Cart ZoomCalc.BigZ
variable [Zoom]

section
variable [Grain]

omit [Zoom] in
private theorem tiny : Splitters.Small Grain.p :=
  ⟨Grain.pos, Grain.tiny.trans (by norm_num)⟩

lemma pos_grain : 0 < p := Splitters.cast_pos tiny
lemma small_grain : p ≤ 1e-20 := Splitters.cast_tiny tiny
lemma cube_grain : p^3 ≤ p := Splitters.small_cube tiny

variable {z : Param K}

lemma aperture (hz : z ∈ band p) :
    z.1 1 ∈ Ioo (-p) (2*p) :=
  ⟨by karith [hz.1.1, pos_grain], by karith [hz.1.2, pos_grain]⟩

end

section
variable [Request] [Design] [Forecast] [Block] [Grain] [Factory]

/-- Context of a brochure with the working arms. -/
structure Open (b : Brochure) : Prop where
  width : b.hall.s ∈ Ioc 0 0.01
  scale : b.hall.d ∈ Ioc 0 p
  arm (w e) : Arm Factory.studio b w e

namespace Open
variable {b : Brochure} (o : Open b) {z : Param K}
include o

lemma clearance : b.hall.d ^ s 390 ≤ p^3 := by
  have n : 3 ≤ s 390 :=
    calc
      3 ≤ s 0 + 1 := Nat.succ_le_succ
        ((Nat.succ_le_succ Request.pos).trans ((Slot.lt_step _).trans_le
          (s_start (q := 0) (by decide))))
      _ ≤ s 390 := (Slot.lt_step _).trans_le
        (s_step (p := 0) (q := 390) (by decide) (by decide) (by decide))
  exact (pow_le_pow_of_le_one o.scale.1.le (o.scale.2.trans (by karith [small_grain])) n).trans
    (pow_le_pow_left₀ o.scale.1.le o.scale.2 _)

lemma chart_hol (hz : z ∈ band p) (w e v) :
    HolAt (Factory.studio.chart b w e v) z :=
  let ⟨r, h⟩ := ((o.arm w e).ready v).temper
  ⟨r, h z hz⟩

variable [GenericTheory]

lemma window (hz : z ∈ band p) (w e v) :
    let q := Factory.studio.chart b w e v z
    Aster.Window p w (z.1 1) z.2 q.2.2 (q.2.1 2) := by
  intro q
  let r := q - orbit p w z
  have h : size r.2 ≤ p^3 :=
    (size_snd_le _).trans ((((o.arm w e).ready v).pos z hz).trans o.clearance)
  refine ⟨⟨by karith [hz.1.1, pos_grain], by karith [hz.1.2, pos_grain]⟩, hz.2, ?_, ?_⟩
  · rw [show (z.1 1).cos * z.2.cos = (orbit p w z).2.1 2 from (unit_last ..).symm]
    exact (abs_apply_le_size r.2.1 2).trans ((size_fst_le _).trans h)
  · exact (size_k r.2.2).ge.trans ((size_snd_le _).trans h)

end Open
end

/-! ## Position -/

structure Position (h : Hall K) (e : Bool) (x : K4) (q : State K) : Prop where
  placed : flip e (cart h.s q) = x
  unit : q.2.1 ⬝ᵥ q.2.1 = 1
  radius : Hall.radius x = 3 + h.s * q.2.2
  radial : h.R x = q.2.2
  axis : unflip e (ray x 3) = q.2.1 2
  vertical : zed x = q.2.1 2
  bounded : Hall.radius x ∈ Icc 2.99 3.01
  hemisphere : 1 ≤ unflip e (x 3)
  frame : Address.frame h.s e x = q

lemma abs_unflip (e : Bool) (z : K) : |unflip e z| = |z| := by
  cases e
  · rfl
  · exact abs_neg _

private lemma height (h : Hall K) (e : Bool) (x : K4) (q : State K)
    (hx : flip e (cart h.s q) = x) :
    unflip e (x 3) = (3 + h.s*q.2.2)*q.2.1 2 := by
  rw [← hx]
  cases e
  · rfl
  · exact neg_neg _

private lemma locate [AxK.Theory] {h : Hall K} {e : Bool} {x : K4} {q : State K}
    (l : h.s ∈ Ioc 0 0.01) (placed : flip e (cart h.s q) = x)
    (u : Address.Spherical q) (hr : q.2.2 ∈ Icc 0.109 0.221)
    (hz : 0.39 ≤ q.2.1 2) : Position h e x q := by
  have b : 2.99 ≤ 3 + h.s*q.2.2 := by karith [l.1 * hr.1, l.1]
  have n : 0 < 3 + h.s*q.2.2 := by karith [b]
  have r : Hall.radius x = 3 + h.s*q.2.2 := by
    rw [← placed]
    exact u.srad_cart n.le _
  have axis' : unflip e (ray x 3) = (Hall.radius x)⁻¹ * unflip e (x 3) := by
    cases e
    · rfl
    · exact (mul_neg _ _).symm
  rw [height _ _ _ _ placed, r, inv_mul_cancel_left₀ n.ne'] at axis'
  refine ⟨placed, u, r, ?_, axis', ?_, ?_, ?_, ?_⟩
  · rw [Hall.R, r, add_sub_cancel_left, mul_div_cancel_left₀ _ l.1.ne']
  · rw [zed, ← abs_unflip e, axis', abs_of_nonneg (by karith [hz])]
  · rw [r]
    exact ⟨b, by karith [l.1 * hr.2, l.2]⟩
  · rw [height _ _ _ _ placed]
    karith [n * hz, b]
  · rw [← placed]
    exact u.frame_cart l.1.ne' n e

section
variable [GenericTheory] [AxK.Theory] [Request] [Design] [Forecast] [Block]
variable [Grain] [Factory] [Starlight]
variable {b : Brochure} {w : Copy} {z : Param K} {e : Bool} {x : Pin}

theorem Open.position (o : Open b) (hz : z ∈ band p) (hx : Place b w e z x) :
    Position b.hall e x.2 (Factory.studio.chart b w e x.1 z) :=
  let a := Starlight.scene.aisle (o.window hz w e x.1)
  locate o.width hx (((o.arm w e).ready _).unit _ hz) a.2.2 a.1

theorem Open.viewport (o : Open b) (hz : z ∈ band p) (hx : Place b w e z x) :
    Aster.Window p w (z.1 1) z.2 (b.hall.R x.2) (zed x.2) := by
  rw [(o.position hz hx).radial, (o.position hz hx).vertical]
  exact o.window hz w e x.1

end

/-! ## Routes -/

section
variable [Grain] {w : Copy} {z y : Param K}

/-- Back to launch we either get closer to the turn, or very close. -/
lemma turning (hy : y ∈ route w z) (n : y ≠ z) :
    |y.2| < |z.2| ∨ |y.2| < 1e-5*p := by
  have l : |hoist p w (z.1 1)| < 1e-5*p :=
    (Splitters.hoist_bound tiny w _).trans_lt (by change 1e-6*p < _; karith [pos_grain])
  have e : y.2 ≠ z.2 := fun g => n (Prod.ext hy.1 g)
  rcases mem_uIcc.mp hy.2 with ⟨a,b⟩|⟨a,b⟩
  · rcases le_or_gt 0 y.2 with s|s
    · exact .inl (by rw [abs_of_nonneg s]; exact (b.lt_of_ne e).trans_le (le_abs_self _))
    · exact .inr (by rw [abs_of_neg s]; exact (neg_le_neg a).trans_lt ((neg_le_abs _).trans_lt l))
  · rcases le_or_gt 0 y.2 with s|s
    · exact .inr (by rw [abs_of_nonneg s]; exact b.trans_lt ((le_abs_self _).trans_lt l))
    · exact .inl (by
        rw [abs_of_neg s]
        exact (neg_lt_neg (a.lt_of_ne e.symm)).trans_le (neg_le_abs _))

lemma back (hz : z ∈ band p) (hy : y ∈ route w z) : y ∈ band p := by
  by_cases n : y = z
  · exact n ▸ hz
  refine ⟨by rw [hy.1]; exact hz.1, ?_⟩
  rcases turning hy n with g|g
  · exact g.le.trans hz.2
  · karith [g, small_grain]

private lemma cube_lt : p^3 < (1e-6*p)^2 := by
  karith [(show p < 1e-12 by karith [small_grain]) * pow_pos pos_grain 2]

lemma u_zed (x : K4) : u x = (1 - zed x ^ 2).sqrt/p := by rw [zed, sq_abs]; rfl

lemma cap_step (hz : z ∈ band p) (hy : y ∈ route w z) (n : y ≠ z)
    {x v : K4} {R R' : K}
    (b : Aster.Window p w (z.1 1) z.2 R (zed x))
    (a : Aster.Window p w (y.1 1) y.2 R' (zed v)) :
    u v ≤ u x + 0.001 := by
  rw [hy.1] at a
  have d : u v ≤ u x + 0.0005 := by
    rw [u_zed, u_zed]
    exact Splitters.cap tiny _ _ _ _ _ (aperture hz)
      (b.2.2.1.trans_lt cube_lt) (a.2.2.1.trans_lt cube_lt)
      (by karith [b.2.1]) (by karith [a.2.1]) (turning hy n)
  karith [d]

lemma Position.cap {h : Hall K} {e : Bool} {x : K4} {q : State K}
    (j : Position h e x q) (hu : u x ≤ 0.8) :
    2 ≤ |x 3| := by
  have n : 0 ≤ zed x := abs_nonneg _
  have c : 0.8 ≤ zed x := by
    rw [u_zed, div_le_iff₀ pos_grain] at hu
    by_contra! g
    have a : (zed x)^2 < 0.8^2 := pow_lt_pow_left₀ g n (by decide)
    have r := K.sq_sqrt (show 0 ≤ 1 - zed x ^ 2 by karith [a])
    have b : (1-zed x^2).sqrt ≤ 0.1 := by karith [hu, small_grain]
    karith [a, r, pow_le_pow_left₀ (K.sqrt_nonneg _) b 2]
  rw [← abs_unflip e, height _ _ _ _ j.placed, ← j.vertical, ← j.radius]
  apply le_trans _ (le_abs_self _)
  karith [j.bounded.1 * c, c, j.bounded.1]

end

/-! ## Speed -/

structure Mild (r : State K) : Prop where
  time : |r.1| ≤ 7
  angular : size r.2.1 ≤ 2
  radial : |r.2.2| ≤ 1

section
variable [GenericTheory] {h : Hall K} {e : Bool} {x : K4} {q r : State K}

lemma Position.speed (j : Position h e x q) (l : h.s ∈ Ioc 0 0.01) (m : Mild r) :
    size (flip e (packVar h.s q r)) ≤ 10 := by
  have a : size ((h.s*r.2.2) • q.2.1) ≤ 1 := by
    rw [size_smul, abs_mul, abs_of_pos l.1]
    exact (mul_le_of_le_one_left
      (size_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (by karith [l.2])).trans m.radial)).trans (Address.Spherical.le (q := q) j.unit)
  have b : size ((3+h.s*q.2.2) • r.2.1) ≤ 8 := by
    rw [size_smul, ← j.radius, abs_of_nonneg (by karith [j.bounded.1])]
    exact (mul_le_mul j.bounded.2 m.angular (size_nonneg _) (by karith)).trans (by karith)
  apply (Address.flip_le _ _).trans
  refine size_vector_le (by karith) (fun i => ?_)
  cases i using Fin.cases
  · exact m.time.trans (by karith)
  · rw [packVar, Matrix.cons_val_succ]
    refine (abs_apply_le_size _ _).trans ((size_add_le _ _).trans ?_)
    exact (add_le_add a b).trans (by karith)

variable [Grain] {w : Copy} {z : Param K}

lemma mild (hz : z ∈ band p) (a : size (r - orbitDot p w z) ≤ p^3) : Mild r := by
  let v := orbitDot p w z
  have l : size (r-v) ≤ 0.1 :=
    a.trans (cube_grain.trans (by karith [small_grain]))
  have m := (size_snd_le _).trans l
  constructor
  · rw [← size_k]
    have c : size v.1 ≤ 6 := by
      change size (K.sqrt 27) ≤ 6
      rw [size_k, abs_of_nonneg (K.sqrt_nonneg _)]
      karith [K.sq_sqrt (show (0:K) ≤ 27 by karith), sq_nonneg (K.sqrt 27 - 6)]
    exact (size_le_size_sub_add _ v.1).trans
      ((add_le_add ((size_fst_le _).trans l) c).trans (by karith))
  · have c : Address.Spherical v := unitDot_unitDot ..
    exact (size_le_size_sub_add _ v.2.1).trans
      ((add_le_add ((size_fst_le _).trans m) c.le).trans (by karith))
  · rw [← size_k]
    have c : size v.2.2 ≤ 0.2 := by
      rw [size_k]
      exact (Splitters.rates tiny w _ _ (by karith [hz.2]) (aperture hz)
        (by karith [hz.2])).1
    exact (size_le_size_sub_add _ v.2.2).trans
      ((add_le_add ((size_snd_le _).trans m) c).trans (by karith))

end

/-! ## Normalized derivatives -/

section
variable [Grain] {z : Param K}

private lemma fine : Address.Fine p where
  pos := pos_grain
  small := by
    have t : p ≤ 1 / 10 ^ 120 := by
      simpa only [map_div₀, map_pow, map_one, map_ofNat] using
        K.real_strictMono.monotone Grain.tiny
    exact t.trans (by norm_num)
  exact := ExactPrice.real Grain.pos.ne'

theorem sheet_band (hz : z ∈ Course.sheet p) : z ∈ band p := by
  exact fine.sheet_band hz

end

section
variable [GenericTheory] [ArcTheory] [AxK.Theory]
variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [Starlight]
variable {b : Brochure} {w : Copy} {z : Param K} {e : Bool} {x : Pin}

namespace Open
variable (o : Open b)
include o

omit [GenericTheory] [AxK.Theory] [Starlight] in
theorem pack (hz : z ∈ band p) (w e v) (k : Param K) :
    vec b w e v z k = flip e (packVar b.hall.s
      (Factory.studio.chart b w e v z) (difZ (Factory.studio.chart b w e v) z k)) := by
  have h := (o.chart_hol hz w e v).hasDifZ k
  have s := (HasDifZ.const 3).add (h.snd.snd.const_smul b.hall.s)
  rw [zero_add] at s
  have d := difCons h.fst (s.smul h.snd.fst)
  cases e
  · exact d.difZ
  · exact (difCons (d.apply 0).neg (difCons (d.apply 1)
      (difCons (d.apply 2).neg (difCons (d.apply 3).neg difEmpty)))).difZ

theorem mapped (hz : z ∈ Course.sheet p) (hx : Place b w e z x) (k : Param K) :
    difZ (Address.frame b.hall.s e) x.2 (vec b w e x.1 z k)
      = difZ (Factory.studio.chart b w e x.1) z k := by
  have j := o.position (sheet_band hz) hx
  rw [← hx]
  refine Address.dif_frame_place (o.chart_hol (sheet_band hz) _ _ _) o.width.1.ne' ?_ ?_ e k
  · rw [← j.radius]
    exact Icc_subset_Icc (by karith) (by karith) j.bounded
  · filter_upwards [disc_mem_nhdsZ 0] with y hy
    exact ((o.arm w e).ready _).unit y (fine.sheet_disc hz hy)

theorem diff (hz : z ∈ Course.sheet p) (hx : Place b w e z x) (k : Param K) :
    dR b.hall x.2 (vec b w e x.1 z k)
      = (difZ (Factory.studio.chart b w e x.1) z k).2.2 := by
  rw [← o.mapped hz hx k]
  have j := o.position (sheet_band hz) hx
  have r : AxK.srad x.2 ∈ Icc 2 4 :=
    Icc_subset_Icc (by karith) (by karith) j.bounded
  exact (HolAt.hasDifZ ⟨_, Address.hol_frame r b.hall.s e⟩ _).snd.snd.difZ

theorem speed (hz : z ∈ Course.sheet p) (hx : Place b w e z x) :
    size (vec b w e x.1 z (0,1)) ≤ 10 ∧
    |dR b.hall x.2 (vec b w e x.1 z (0,1))| ≤ 1 := by
  have d : size ((0,1) : Param K) ≤ 1 := by
    rw [size_prod, size_zero, size_k, abs_one]
    exact max_le zero_le_one le_rfl
  have g := sheet_band hz
  have a := (((o.arm w e).ready x.1).var _ _ g d).trans o.clearance
  rw [orbitVar_time] at a
  have m := mild g a
  rw [o.diff hz hx, o.pack g]
  exact ⟨(o.position g hx).speed o.width m, m.radial⟩

end Open
end

/-! ## Packing -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory]

/-- Separate from trajectory geometry: clearance from low layers. -/
def Region (h : Hall K) : Prop :=
  ∀ x, white h x → h.d ^ s 603 ≤ h.level x ∧ far h x ∧ h.off x ≤ -1

variable [GenericTheory] [AxK.Theory] [Starlight]
variable {b : Brochure} {w : Copy} {z : Param K} {e : Bool} {x : Pin}

theorem Open.site (o : Open b) (r : Region b.hall)
    (hz : z ∈ band p) (hx : Place b w e z x) :
    Site b.hall w e z x.2 := by
  have y := o.position hz hx
  have k := o.viewport hz hx
  have m := Starlight.scene.aisle k
  have f : Bridge.crownYK (zed x.2) = lat x.2 := by
    rw [Bridge.crownYK, zed, abs_abs]; rfl
  have c : white b.hall x.2 := ⟨m.2.2, m.2.1.trans_eq f⟩
  obtain ⟨l,g,h⟩ := r _ c
  refine ⟨c, y.bounded, l, g, h, y.hemisphere, k, fun n => ?_, y.cap⟩
  rw [ridge, ← f]
  exact Starlight.scene.landing k n

theorem Open.packed [ArcTheory] (o : Open b) (r : Region b.hall) :
    Packed b where
  site := o.site r
  paths _ {_} hz := fun _ => back hz
  speed := o.speed
  prefix_cap {w e z x} hz hx _ y hy := by
    have g := back hz hy
    refine ⟨g, ?_⟩
    by_cases n : y = z
    · rw [n, hx]
      karith
    exact cap_step hz hy n (o.viewport hz hx)
      (o.viewport (x := (x.1, _)) g (by rfl))

end

/-! ## Opening after preparation -/

section
open Ultra ZoomCalc Zinc Silo Stage

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
variable [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Margin] [Rider] [Province.Trust]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {P : Province}

theorem region (hp : P.OK) : Region P.hall := by
  intro x c
  have h := hp.depot
  have g : ¬ |P.hall.R x - 0.005| ≤ 1e-14 := by
    intro i
    karith [c.1.1, (abs_le.mp i).2]
  refine ⟨le_of_not_gt fun i => g (h.main_tiny' ?_).1,
    le_of_not_gt fun i => g (h.main_tiny ?_).1, le_of_not_gt fun i => g (h.satellite_tiny i.le).1⟩
  · exact i.le.trans (le_mul_of_one_le_left (pow_nonneg h.d_pos.le _) (by karith))
  · exact i.le.trans (le_mul_of_one_le_left (pow_nonneg h.d_pos.le _) (by karith))

variable [Grain] [Factory] [Credit] [Broker]

theorem opening {S : Stagebill} (hp : P.OK) (hs : S.OK P) : Open S.b := by
  have h := hp.depot
  have a : P.hall.d ≤ p :=
    hp.margin.trans (K.real_strictMono.monotone Credit.small)
  have l : 1 ≤ T.sVal := by
    have i : s 300 + 1 ≤ s 400 :=
      (Slot.lt_step _).trans_le (s_step (p := 300) (by decide) (by decide) (by decide))
    have j : (s 300 : ℝ) + 1 ≤ s 400 := by exact_mod_cast i
    unfold T.sVal T.hVal T.εVal
    karith [j, Nat.cast_nonneg (α := ℝ) (s 300)]
  refine ⟨?_, ?_, fun w => ((launching hp).pair hs w).arm⟩
  · rw [hs.hall, h.s_eq]
    refine ⟨season.pos _, (season.anti l).trans ?_⟩
    rw [season.one, ← h.d_eq]
    exact a.trans (by karith [small_grain])
  · rw [hs.hall]
    exact ⟨h.d_pos, a⟩

end

theorem furnishPack [Grain] [Factory] [Credit] [Broker]
    [GenericTheory] [ArcTheory] [AxK.Theory] [Starlight] :
    Pack where
  packed hp hs := (opening hp hs).packed (by rw [hs.hall]; exact region hp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wall.Star.furnishPack

end

/-! ## Standing comparison with the bridge peak -/

open Ultra ZoomCalc Zinc

theorem furnishPodium [Grain] [Peaks] [Mounts] [Bridge.Mounts] [Starlight] :
    Podium where
  defeat {_} {z} hz := by
    rw [Mounts.eq]
    apply le_trans _ (Starlight.scene.defeat hz)
    unfold Aster.top
    change Peaks.mid.k |z| + K.real Grain.p ≤ _
    karith [(abs_le.mp (Bridge.toll z)).2]
  hush hz := by
    rw [Mounts.eq]
    exact Starlight.scene.hush hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wall.Star.furnishPodium

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Star
