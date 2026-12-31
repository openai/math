module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Pocket micro-localization

Construct averaging patches of small diameter in the two non-Killing
coordinates, preserving the weather tests; cf. the local regions of
the sheared width and recovery arguments of ADS `dann`.

Patch indexing uses **three** coordinates: pitch level, cylindrical radius,
and the other Cartesian coordinate in the meridian section. This gives

* a globally liftable formula without a branch cut;
* good resolution in depth, despite much wider patches in pocket angle;
* persistence of liftability even under restriction to small patches
  centered up to the illuminated boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Engine.Focus
open ZoomCalc T.Glide Place G.Wx

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom] [Request] [Design] [Forecast] {b : Book}

/-! ## Scales -/

abbrev padding (b : Book) : ℝ := b.f / b.page.v 242.15

structure Margins (b : Book) : Prop where
  regular : b.ann.Regular b.w
  sec : 0 < b.w
  depth : 2 * b.w < b.yr.nextDialPrices.W
  lower : b.yr.nextDialPrices.W ≤ 2 * b.d
  pad : 0 < padding b
  room : padding b + 4 * b.w ≤ extra b.yr

theorem margins (width : b.w = Book.fare b.yr)
    (regular : b.ann.Regular b.w) : Margins b where
  regular := regular
  sec := by
    rw [width, Book.fare]
    eprice [b.yr.pos]
  depth := by
    rw [width, Book.fare]
    change _ < Depth.W b.yr.x
    eprice [b.yr.pos]
  lower := by
    change Depth.W b.yr.x ≤ _
    eprice [b.yr.pos]
  pad := by eprice [b.yr.pos]
  room := by
    rw [width, Book.fare]
    eprice [b.yr.pos]

local notation "depth₀" => b.yr.nextDialPrices.W
variable {X Y p q : KV 4} (h : Margins b)

include h in
theorem Margins.d_pos : 0 < b.d := by
  linarith only [h.sec, h.depth, h.lower]

omit h in
theorem field_price {x : K} (hx : x ∈ field b.yr) : Price depth₀ x := by
  change Fuzzy _ _ at hx
  suffices hh : Price depth₀ |x| from hh.of_abs_le (by simp)
  apply hx.price (abs_nonneg _)
  have h1 : Price 0 (2.5 : K) := by
    convert Price.real (5 / 2) using 1
    norm_num [map_ofNat]
  have h2 : Price 0 ((c 42 : K) / 2) := by
    simpa [map_ofNat] using Price.real ((c 42 : ℝ) / 2)
  simpa only [zero_add] using! h1.mul (h2.mul (Price.mon depth₀))

namespace Margins
include h

theorem inside {x : K} (hx : Price depth₀ x) :
    |x| ≤ b.ann.a * b.ann.quiet / 2 := by
  have low {t : K} (ht : Pos b.w t) : Low b.w t := by
    simpa using ht.inv.inv (inv_ne_zero ht.pos.ne')
  have lo : Low (2 * b.w) (b.ann.a * b.ann.quiet / 2) := by
    simpa only [sub_zero, two_mul] using
      ((low h.regular.a).mul (low h.regular.quiet)).div (Price.ofNat 2) (by norm_num)
  simpa only [abs_of_pos (half_pos (mul_pos h.regular.a.pos h.regular.quiet.pos))]
    using ((hx.high h.depth).abs_lt lo).le

theorem band (hp : Price depth₀ (p 2)) : p ∈ b.ann.pocketBand :=
  Door.band h.regular (h.inside hp)

theorem band' (hp : b.Shutter p) : b.ann.pocket p ∈ b.ann.band :=
  h.band (hp.depth.mono h.lower)

theorem lit_level (hX : b.Lit X) : Price (2 * b.d) (b.ann.level X) := by
  obtain ⟨p, hp, rfl⟩ := hX
  rw [Door.level_chart h.regular (h.band' hp)]
  exact hp.depth

theorem tube (hX : Price (2 * b.d) (b.ann.level X)) : X ∈ b.ann.tube :=
  Door.tube h.regular (h.inside (hX.mono h.lower))

end Margins

/-! ## The indexing coordinates -/

abbrev deep (b : Book) := 2 * b.d + padding b
abbrev fine (b : Book) := b.d + padding b
abbrev precision (b : Book) := fine b + 2 * b.w

def index (b : Book) (X : KV 4) : KV 3 :=
  ![mon (-deep b) * b.ann.level X,
    mon (-precision b) * AxK.cylrad X,
    mon (-precision b) * X 3]

namespace Margins
include h

theorem lifts_index : Lifts (index b) := by
  have l : Lifts b.ann.level :=
    (LiftsOn.const _).mul (h.regular.pitch_lifts.sub (.const _))
  have c : Lifts AxK.cylrad :=
    (((LiftsOn.id.apply (1 : Fin 4)).pow _).add ((LiftsOn.id.apply 2).pow _)).sqrt
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact (LiftsOn.const _).mul l
  · exact (LiftsOn.const _).mul c
  · exact (LiftsOn.const _).mul (LiftsOn.id.apply _)

theorem bounded_index (hX : b.Lit X) :
    Price (min (-deep b) (-precision b)) (index b X) := by
  obtain ⟨a, c⟩ := h.regular.locus (h.tube (h.lit_level hX))
  apply price_pi_iff.mpr
  intro i; fin_cases i
  · exact ((Price.mon _).mul (h.lit_level hX)).mono
      ((min_le_left ..).trans (le_add_of_nonneg_right (by linarith only [h.d_pos])))
  · have u : Price 0 (AxK.cylrad X) := (Price.ofNat 4).of_abs_le (by
      rw [abs_of_pos (show (0 : K) < 4 by norm_num)]
      rcases abs_lt.mp a with ⟨a₁, a₂⟩
      exact abs_le.mpr ⟨by linarith only [a₁], by linarith only [a₂]⟩)
    exact ((Price.mon _).mul u).mono (by rw [add_zero]; apply min_le_right)
  · have u : Price 0 (X 3) := Price.one.of_abs_le (c.le.trans (by norm_num))
    exact ((Price.mon _).mul u).mono (by rw [add_zero]; apply min_le_right)

end Margins

structure Close (b : Book) (X Y : KV 4) : Prop where
  level : Price (deep b) (b.ann.level Y - b.ann.level X)
  cyl : Price (precision b) (AxK.cylrad Y - AxK.cylrad X)
  ax : Price (precision b) (Y 3 - X 3)

theorem close (k : Price 0 (index b Y - index b X)) : Close b X Y := by
  have go {x y : K} {r} (h : Price 0 (mon (-r) * x - mon (-r) * y)) : Price r (x - y) := by
    simpa only [add_zero, ← mul_sub, mon_neg,
      mul_inv_cancel_left₀ (mon_pos _).ne'] using (Price.mon r).mul h

  have H := price_pi_iff.mp k
  exact ⟨go (H 0), go (H 1), go (H 2)⟩

include h in
theorem Margins.level_close (k : Close b X Y) (hX : b.Lit X) :
    Price (2 * b.d) (b.ann.level Y) := by
  have u := k.level.mono (le_add_of_nonneg_right h.pad.le)
  simpa only [sub_add_cancel] using u.add (h.lit_level hX)

/-! ## Meridional section -/

omit [Request] [Design] [Forecast] in
def cross (q : KV 4) : KV 4 := ![0, 0, q 2, q 3]

omit [Request] [Design] [Forecast] in
lemma back (q : KV 4) : slide (q 0) (q 1) (cross q) = q := by
  ext i
  fin_cases i
  · exact zero_add _
  · exact zero_add _
  · exact add_zero _
  · exact add_zero _

namespace Margins

variable [AxK.Theory]
include h

theorem cross_chart (hp : p ∈ b.ann.band) :
    b.ann.chart (cross p) =
      ![0, AxK.cylrad (b.ann.chart p), 0, b.ann.chart p 3] := by
  have cp : cross p ∈ b.ann.band := hp
  have e := h.regular.chart_slide cp (p 0) (p 1)
  rw [back] at e
  have z := h.regular.longitude cp
  rw [show cross p 1 = 0 from rfl, K.cos_zero, K.sin_zero,
      mul_one, mul_zero] at z
  rw [e, AxK.cylrad_shiftT, AxK.cylrad_rot]
  ext i
  fin_cases i
  · exact h.regular.time cp
  · exact z.1
  · exact z.2
  · rfl

theorem near (hp : p ∈ b.ann.band) (hq : q ∈ b.ann.band)
    (k : Close b (b.ann.chart p) (b.ann.chart q)) :
    ∃ q' ∈ b.ann.band, b.ann.chart q' = b.ann.chart q ∧ Price (fine b) (q' 3 - p 3) := by
  have cp : cross p ∈ b.ann.band := hp
  have cq : cross q ∈ b.ann.band := hq
  have move : High (fine b + b.w) (b.ann.chart (cross q) - b.ann.chart (cross p)) := by
    rw [h.cross_chart hq, h.cross_chart hp]
    refine Price.high (p := precision b) (price_pi_iff.mpr ?_) (by
      unfold precision; linarith only [h.sec])
    intro i; fin_cases i
    · exact Price.zero.sub Price.zero
    · exact k.cyl
    · exact Price.zero.sub Price.zero
    · exact k.ax
  obtain ⟨u, hu, e, hi⟩ := Door.chart_near h.regular (add_nonneg h.d_pos.le h.pad.le)
    cp (h.regular.toCharted.into cq) move
  refine ⟨slide (q 0) (q 1) u, ?_, ?_, ?_⟩
  · change b.ann.Wide (u 2 + 0)
    rw [add_zero]
    exact hu
  · rw [h.regular.chart_slide hu, e, ← h.regular.chart_slide cq, back]
  · change Price _ (u 3 + 0 - p 3)
    rw [add_zero]
    exact price_pi_iff.mp hi.price 3

theorem diameter (hp : b.Shutter p) (k : Close b (b.ann.pocketChart p) Y) :
    ∃ q : KV 4, b.ann.pocketChart q = Y ∧
      Price (deep b) (q 2 - p 2) ∧ Price (fine b) (q 3 - p 3) := by
  obtain ⟨q, hq, rfl⟩ := h.regular.onto (h.tube (h.level_close k ⟨_, hp, rfl⟩))
  obtain ⟨u, hu, e, f⟩ := h.near (h.band' hp) hq k
  refine ⟨b.ann.unpocket u, ?_, ?_, ?_⟩
  · rw [Ann.pocketChart, Function.comp_apply, h.regular.pocket_unpocket, e]
  · have z := k.level
    rw [Door.level_chart h.regular (h.band' hp), ← e, Ann.level, h.regular.pitch_chart hu] at z
    exact z
  · change Price _ (u 3 * b.ann.a - _)
    have e₃ : (b.ann.pocket p) 3 * b.ann.a = p 3 :=
      div_mul_cancel₀ _ h.regular.a.pos.ne'
    rw [← e₃, ← sub_mul]
    exact f.of_abs_le (by
      rw [abs_mul, abs_of_pos h.regular.a.pos]
      exact mul_le_of_le_one_right (abs_nonneg _) h.regular.a_le)

end Margins

/-! ## Warm arcs hitting an active patch -/

structure Passage (b : Book) (p : K → KV 4) : Prop where
  arc : Arc p
  band {t} : t ∈ delta → b.ann.pocket (p t) ∈ b.ann.band
  x {t} : t ∈ delta → High (2 * b.d + extra b.yr) (p t 2 - p 0 2)
  y {t} : t ∈ delta → High (b.d + extra b.yr) (p t 3 - p 0 3)

namespace Margins

include h

theorem passage {p : K → KV 4} {a : K → KV 3}
    (hp : Probe b.ann (warmScope b.yr Set.univ (warmRate b.yr (p 0 2))) a p)
    {t : K} (ht : t ∈ delta)
    (hit : Price (2 * b.d) (b.ann.level (b.ann.pocketChart (p t)))) :
    Passage b p := by
  let κ := kappa b.yr (p 0 2)
  let r := warmRate b.yr (p 0 2)
  have move {s} (hs : s ∈ delta) : High (r + κ / 2) (p s 2 - p 0 2) := hp.move hs 2
  have ra : κ / 2 + extra b.yr ≤ r := le_max_right ..
  have ra' : κ ≤ r + κ / 2 := by linarith only [ra, h.pad, h.room, h.sec]
  have base : Price depth₀ (p 0 2) := field_price (b := b) hp.zone.1.1
  have lo : depth₀ ≤ κ := (le_kappa _).mpr ⟨h.lower, base⟩
  have band' {s} (hs : s ∈ delta) : p s ∈ b.ann.pocketBand := by
    apply h.band
    simpa only [sub_add_cancel] using ((move hs).mono (lo.trans ra')).price.add base

  rw [Door.level_chart h.regular (band' ht)] at hit
  have e : κ = 2 * b.d :=
    (kappa_congr _ ((move ht).mono ra')).symm.trans (kappa_of_price _ hit)
  have rad : b.d + extra b.yr ≤ r := by linarith only [ra, e]
  refine ⟨hp.arc, fun hs => band' hs, fun hs => (move hs).mono ?_, fun hs => ?_⟩
  · linarith only [e, rad]
  · exact (hp.move hs 3).mono rad

theorem chart_high {r : ℝ} (hp : p ∈ b.ann.band) (hq : q ∈ b.ann.band)
    (k : High r (p - q)) : High r (b.ann.chart p - b.ann.chart q) := by
  obtain ⟨j, _, m⟩ := Finset.univ.exists_max_image (fun i => |(p - q) i|) Finset.univ_nonempty
  have g : High r (100*|(p - q) j|) := by
    simpa only [zero_add] using (Price.ofNat 100).mul_high (high_pi_iff.mp k j).abs
  apply high_pi_iff.mpr
  intro i; exact g.of_abs_le ((h.regular.chart_lip _ hp hq
    (fun i => m i (Finset.mem_univ _)) i).trans (le_abs_self _))

end Margins

include h in
theorem Margins.index_arc [AxK.Theory] {p : K → KV 4} (P : Passage b p) :
    let f := fun t => index b (b.ann.pocketChart (p t))
    Arc f ∧ ∀ t ∈ delta, High 0 (f t - f 0) := by
  let q t := cross (b.ann.pocket (p t))
  have qb {t} (ht : t ∈ delta) : q t ∈ b.ann.band := P.band ht
  have qa : Arc q := by
    have ax : Arc (fun t => p t 2 / b.ann.a) := by
      simp only [div_eq_mul_inv]
      exact (P.arc.apply _).mul (.const _)
    apply arc_pi_iff.mpr
    intro i; fin_cases i
    · exact .const 0
    · exact .const 0
    · exact (Arc.const b.ann.pdag).add ax
    · change Arc (fun t => p t 3 / _)
      simp only [div_eq_mul_inv]
      exact (P.arc.apply _).mul (.const _)
  have qm {t} (ht : t ∈ delta) : High (precision b) (q t - q 0) := by
    apply high_pi_iff.mpr
    intro i; fin_cases i
    · exact High.zero.sub High.zero
    · exact High.zero.sub High.zero
    · change High _ ((_ + p t 2 / b.ann.a) - (b.ann.pdag + _))
      rw [add_sub_add_left_eq_sub, ← sub_div, div_eq_mul_inv]
      apply ((P.x ht).mul_price h.regular.a.inv).mono
      unfold precision fine; linarith only [h.room, h.d_pos, h.sec]
    · change High _ (p t 3 / b.ann.a - _ / _)
      rw [← sub_div, div_eq_mul_inv]
      apply ((P.y ht).mul_price h.regular.a.inv).mono
      unfold precision fine; linarith only [h.room, h.sec]

  let z t := b.ann.chart (q t)
  have za : Arc z := by
    refine h.regular.chart_reg.hol _ (qb zero_mem_delta) qa (fun _ ht => (qm ht).mono ?_)
    unfold precision fine; linarith only [h.pad, h.sec, h.d_pos]
  let i t := ![mon (-deep b) * p t 2,
    mon (-precision b) * z t 1, mon (-precision b) * z t 3]
  have ia : Arc i := by
    apply arc_pi_iff.mpr
    intro j; fin_cases j
    · exact (Arc.const _).mul (P.arc.apply _)
    · exact (Arc.const _).mul (za.apply _)
    · exact (Arc.const _).mul (za.apply _)
  intro f
  have e {t} (ht : t ∈ delta) : i t = f t := by
    dsimp only [i, f, index, z, q]
    rw [Door.level_chart h.regular (P.band ht), h.cross_chart (P.band ht)]
    rfl
  refine ⟨ia.congr (fun _ ht => e ht), fun t ht => ?_⟩
  rw [← e ht, ← e zero_mem_delta]
  have zm : High (precision b) (z t - z 0) :=
    h.chart_high (qb ht) (qb zero_mem_delta) (qm ht)
  have mul {x y : K} {r} (k : High r (x - y)) :
      High 0 (mon (-r) * x - mon (-r) * y) := by
    simpa only [← mul_sub, neg_add_cancel] using (Price.mon (-r)).mul_high k
  apply high_pi_iff.mpr
  intro j; fin_cases j
  · exact mul ((P.x ht).mono (by unfold deep; linarith only [h.sec, h.room]))
  · exact mul (high_pi_iff.mp zm 1)
  · exact mul (high_pi_iff.mp zm 3)

/-! ## The averaging family -/

def mass : K := ∫ᶻ t : KV 3, radialCutZ 0 t

def patch (b : Book) (t : KV 3) (X : KV 4) : KC :=
  (mass⁻¹ * radialCutZ 0 (t - index b X)) • 1

include h in
theorem Margins.lifts_patch : Lifts (Function.uncurry (patch b)) :=
  ((LiftsOn.const _).mul ((LiftsOn.id.fst.sub
    (LiftsOn.id.snd.post h.lifts_index)).post (lifts_radialCutZ _))).smul (.const _)

theorem patch_small {t : KV 3} (u : patch b t X ≠ 0) : Price 0 (t - index b X) := by
  apply radialCutZ_support
  intro e
  exact u (by rw [patch, e, mul_zero, zero_smul])

theorem patch_close {t : KV 3} (u : patch b t X ≠ 0) (v : patch b t Y ≠ 0) :
    Close b X Y := by
  apply close
  simpa only [sub_sub_sub_cancel_left] using (patch_small u).sub (patch_small v)

include h in
theorem Margins.total [IntegrationTheory] :
    ∃ μ : MeasureZ (KV 3), μ.Finite ∧ ∀ {X}, b.Lit X → (∫ᶻ t, patch b t X ∂μ) = 1 := by
  obtain ⟨r, hr⟩ := exists_lt (min 0 (min (-deep b) (-precision b)))
  refine ⟨boxZ (fun _ => -mon r) (fun _ => mon r), inferInstance, fun {X} hX => ?_⟩
  rw [← volumeZ_eq_boxZ]
  · have i : IntegrableZ (radialCutZ (A := KV 3) 0) volumeZ :=
      (lifts_radialCutZ 0).integrable_volumeZ ⟨0, fun _ => radialCutZ_support⟩
    have m : 0 < mass :=
      volumeZ_pos (x := 0) i (radialCutZ_nonneg _) (by rw [radialCutZ_zero]; exact zero_lt_one)
    simp only [patch, sub_eq_add_neg]
    rw [integralZ_smul_const, integralZ_const_mul, volumeZ_translate _ i]
    change (mass⁻¹ * mass) • (1 : KC) = 1
    rw [inv_mul_cancel₀ m.ne', one_smul]
  · exact (LiftsOn.id.pair (.const _)).post h.lifts_patch
  · exact fun _ => neg_le_self (mon_pos _).le
  · intro t ht
    have v := ((patch_small ht).high (lt_min_iff.mp hr).1).add
      ((h.bounded_index hX).high (lt_min_iff.mp hr).2)
    rw [sub_add_cancel] at v
    apply mem_boxZ_set_pi.mpr; intro j
    rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self (mon_pos r).le)]
    exact abs_le.mp (high_pi_iff.mp v j).abs_lt_mon.le

include h in
theorem Margins.test [AxK.Theory] [ArcTheory] [ElemTheory]
    {t : KV 3} (hX : b.Lit X) (u : patch b t X ≠ 0) :
    Test b.ann (warm b.yr) (fun _ => patch b t) := by
  apply warmOn_test.mpr
  intro a p hp
  by_cases hit : ∃ s ∈ delta, patch b t (b.ann.pocketChart (p s)) ≠ 0
  · obtain ⟨s, hs, v⟩ := hit
    obtain ⟨a, move⟩ := h.index_arc (h.passage hp hs (h.level_close (patch_close u v) hX))
    exact ((Arc.const _).mul
      (hol_radialCutZ 0 (t - index b (b.ann.pocketChart (p 0))) ((Arc.const t).sub a)
        (fun _ hz => mem_disc.mpr (by
          rw [sub_sub_sub_cancel_left]
          exact (move _ hz).sub_symm)))).smul (.const _)
  · exact (Arc.const 0).congr (fun s hs => (not_ne_iff.mp fun v => hit ⟨s, hs, v⟩).symm)

end Engine.Focus
end

namespace Place.Book
open ZoomCalc T.Glide Engine.Focus

variable [Zoom] [Request] [Design] [Forecast] {b : Book}

/-- A little extra room to glue lifts. Testing all local factors
against an illuminated patch still has a global lift. -/
def Folder.Buffered (D : b.Folder) : Prop :=
  ∀ ⦃X t⦄, b.Lit X → D.β t X ≠ 0 →
    ∀ ⦃z : KV 3 × KV 4 → KC⦄, LiftsOn z {p | b.Boxlet X p.2} →
      Lifts (fun p => D.β t p.2 * z p)

variable [AxK.Theory] [IntegrationTheory] [ArcTheory] [ElemTheory]

/-- Micro-localization preserving warm weather. -/
theorem buffered (width : b.w = Book.fare b.yr) (regular : b.ann.Regular b.w) :
    ∃ D : b.Folder, D.Buffered := by
  have h := margins width regular
  obtain ⟨μ, fin, total⟩ := h.total
  refine ⟨⟨μ, fin, _, h.lifts_patch, total, ?_, fun lit => h.test lit⟩, ?_⟩
  · rintro X Y t ⟨p, hp, rfl⟩ u v
    obtain ⟨q, eq, x, y⟩ := h.diameter hp (patch_close u v)
    exact ⟨p, q, hp, rfl, eq, x, y⟩
  rintro X t ⟨p, hp, rfl⟩ u z lift
  let f (x : KV 3 × KV 4) := t - index b x.2
  let d x := pairZ (f x) (f x)
  have lf : Lifts f := (LiftsOn.const _).sub (LiftsOn.id.snd.post h.lifts_index)
  have ld : Lifts d := lf.pairZ lf
  apply LiftsOn.glue₂ (.lt ld (.const 4)) (.lt (.const 2) ld)
  · intro x _
    exact (lt_or_ge (d x) 4).imp id (lt_of_lt_of_le (by norm_num))
  · refine LiftsOn.mul (((LiftsOn.const t).pair (.snd .id)).post h.lifts_patch) (lift.mono ?_)
    rintro x ⟨_, hx⟩
    have v : Price 0 (t - index b x.2) := by
      rw [← price_pairZ_self, add_zero]
      exact (Price.ofNat 4).of_abs_le
        ((abs_of_nonneg (pairZ_self_nonneg _)).le.trans (hx.le.trans (le_abs_self _)))
    have c := (patch_small u).sub v
    rw [sub_sub_sub_cancel_left] at c
    obtain ⟨q, eq, x, y⟩ := h.diameter hp (close c)
    exact ⟨p, q, hp, rfl, eq, x, y⟩
  · refine (LiftsOn.const 0).congr ?_
    rintro x ⟨_, hx⟩
    have e : radialCutZ 0 (t - index b x.2) = 0 := by
      rw [radialCutZ_eq, neg_zero, mon_zero, one_smul]
      exact K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le)
    change 0 = patch b t x.2 * _
    rw [patch, e, mul_zero, zero_smul, zero_mul]

theorem folder (width : b.w = Book.fare b.yr) (regular : b.ann.Regular b.w) :
    Nonempty b.Folder :=
  ⟨(buffered width regular).choose⟩

end Place.Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
