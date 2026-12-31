module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Charts and warps

First part of the proof of `ChartTheory` (see `K.DSL.Theory` and references
there). Tools of `Vision` for charts and warps separately and together.

For example:

* `Chart.Vision.ascend`, `descend`: track regularity in transferring fields
  with markers. The fee `η` is paid once per frame change; `descend` works
  thanks to visible shares and deck invariance.
* `Warp.Vision`, `Rich`: control on the change between slope and affine
  frames; also secants of warp functions even between different discs.
* `Mirror`: deck calculations. In particular the right formula
  for moving from a point of a chart holds irrespective of
  lift multiplicity.
* `Scope.vision` (`Palette.Vision`): e.g., edge operations respect
  closed linear hulls (`normal_edge`), and the geometry coefficients
  work automatically with plain uniform regularity.

We use `without_expected_type` in places for elaboration speed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Glass

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Filter
open scoped ZoomCalc.Fast

variable [Zoom]
variable {α β σ ρ : Type} {ι : α → Type}
variable {w η cost : ℝ}
local notation "Spec" => (ρ → K)

/-! A local instance cache for some of the frequent Cartesian shapes.
As in `Base.Fast`; only for use here with canonical instances. -/

namespace Cache

open Lean in
local macro "store_paths " "[" ts:term,+ "]" : command => do
  let cmds ← ts.getElems.mapM fun t =>
    `(@[expose, reducible] scoped instance (priority := 1300) : $t := by infer_instance)
  return ⟨mkNullNode (cmds.map (·.raw))⟩

local macro "store_shape " t:term:max r:term:max : command =>
  `(store_paths [AddCommGroup $t, Module K $t, Prices $t, Arcs $t,
      Cart $t, Reps $t $r, RepsCart $t $r])

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
local notation "V" => (ρ → K)
local notation "R" => (ρ → ℝ)
local notation "C" => (Clocks ι)

store_shape V R
store_shape (Coord K) (Coord ℝ)
store_shape C ((a : α) → ι a → ℝ)
store_shape (V × K4) (R × (Fin 4 → ℝ))
store_shape (V × Coord K) (R × Coord ℝ)
store_shape (Site ι ρ) (((a : α) → ι a → ℝ) × R × (Fin 4 → ℝ))
store_shape (C × V × Coord K) (((a : α) → ι a → ℝ) × R × Coord ℝ)

store_shape (Tent ι ρ) (((a : α) → ι a → ℝ) × R × ℝ × Launch ℝ)
store_shape (Tent ι ρ × K) ((((a : α) → ι a → ℝ) × R × ℝ × Launch ℝ) × ℝ)

end Cache

open scoped Cache

/-! ## Markers and visibility -/

section

variable {x y : K} {n : ℕ}

theorem marker_one (h : 1 ≤ 2^n * x) : flare n x = 1 := by
  have : 1 ≤ 2^(n+1) * x - 1 := by rw [pow_succ', mul_assoc]; linarith
  rw [flare, K.smoothTransition.one_of_one_le this, KC.ofK_one]

theorem marker_nonzero (h : flare n x ≠ 0) : 1 < 2^(n+1) * x := by
  by_contra! h'
  exact h (by rw [flare, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'), KC.ofK_zero])

theorem marker_price (n x) : Price 0 (flare n x) := (Price.smoothTransition _).ofK

theorem marker_uniform [ElemTheory] (n) : UniformZ 0 (flare n) := by
  refine UniformZ.ofK (UniformZ.smoothTransition.comp
    (.sub' (.mul' (.const _) .id) (.const _)) (fun x y hy => ?_))
  rw [mem_disc, sub_sub_sub_cancel_right, ← mul_sub]
  simpa only [map_pow, map_ofNat, zero_add] using
    (Price.real (2^(n+1))).mul_high (mem_disc.mp hy)

theorem marker_next (h : flare n x ≠ 0) : flare (n+1) x = 1 :=
  marker_one (marker_nonzero h).le

theorem visible_real : Visible x ↔ ∃ c : ℝ, 0 < c ∧ K.real c ≤ x := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨1 / 2^(n+1), by positivity, ?_⟩
    rw [map_div₀, map_one, map_pow, map_ofNat, div_le_iff₀' (by positivity)]
    exact (marker_nonzero h).le
  · rintro ⟨c, hc, h⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/c) (by norm_num : (1:ℝ) < 2)
    have := K.real_strictMono ((div_lt_iff₀ hc).mp hn)
    rw [map_one, map_mul, map_pow, map_ofNat] at this
    exact ⟨n, (marker_one (this.le.trans (mul_le_mul_of_nonneg_left h
      (by positivity)))).trans_ne one_ne_zero⟩

theorem visible_pos (h : Visible x) : 0 < x := by
  obtain ⟨c, hc, h⟩ := visible_real.mp h
  exact (by simpa only [map_zero] using K.real_strictMono hc : (0:K) < _).trans_le h

theorem visible_disc (h : Visible x) (d : y ∈ disc 0 x) : Visible y := by
  obtain ⟨c, hc, h⟩ := visible_real.mp h
  refine visible_real.mpr ⟨c/2, by positivity, ?_⟩
  have h' : 0 < K.real (c/2) := by
    simpa only [map_zero] using K.real_strictMono (half_pos hc)
  have k := (mem_disc.mp d).abs_lt (ExactPrice.real (half_pos hc).ne').low
  rw [abs_of_pos h', abs_lt, map_div₀, map_ofNat] at k
  rw [map_div₀, map_ofNat]; linarith only [h, k.1]

theorem visible_on (h : Visible x) : ∃ n, ∀ y ∈ disc 0 x, flare n y = 1 := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n+2, fun y hy => marker_one ?_⟩
  have hd : High 0 (2^(n+2) * (y-x)) := by
    simpa only [map_pow, map_ofNat, zero_add] using
      (Price.real (2^(n+2))).mul_high (mem_disc.mp hy)
  have := hd.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt, mul_sub, pow_succ'] at this
  rw [pow_succ']
  linarith only [this.1, marker_nonzero hn]

theorem cheap {x : K} (hx : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_le hx.1 hx.2

end

/-! ## Slice calculus -/

section

variable {A B C U V W : Type}
  [AddCommGroup A] [Module K A] [Prices A]
  [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [Prices C]

omit [Prices A] in
theorem dif_second [PriceGroup C] (f : A × B → C) (x y h) :
    difZ (fun z => f (x,z)) y h = difZ f (x,y) (0,h) :=
  difZ_congr_line (Eventually.of_forall fun _ => by simp)

variable [ArcTheory] [Arcs A] [Cart A]

theorem positive_near {f : A → K} {x} (hf : HolAt f x) (hp : 0 < f x) :
    ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p,h⟩ := exists_low hp.ne'
  obtain ⟨q,hq⟩ := hf.contAtZ p
  refine (eventually_high_nhdsZ q).mono fun y hy => ?_
  have := (mem_disc.mp (hq hy)).abs_lt h
  rw [abs_of_pos hp, abs_lt] at this; linarith only [this.1]

variable [Reps A U] [Arcs C] [Cart C] [Reps C W]

/-- Disc movement with fee, from a differential price on the large disc. -/
theorem maps_disc {r : ℝ} {f : A → C} (hf : UniformZ w f) (le : w ≤ r + η) (x)
    (hp : ∀ y ∈ disc w x, ∀ h, Price 0 h → Price (-η) (difZ f y h)) :
    Set.MapsTo f (disc (r+η) x) (disc r (f x)) := by
  intro y hy
  have := (hf.hol x).high_sub_of_difZ hp (disc_anti le hy) mem_disc_self hy
  rwa [add_comm, add_neg_cancel_right] at this

theorem uniform_second [TransferTheory] [FilterTheory]
    [Arcs B] [Prices B] [Cart B] [Reps B V]
    [AddCommGroup U] [Module ℝ U] [RepsCart A U]
    [AddCommGroup V] [Module ℝ V] [RepsCart B V]
    [AddCommGroup W] [Module ℝ W] [RepsCart C W]
    {f : A × B → C} (hf : UniformZ w f) (h : B) :
    UniformZ w (fun z : A × B => difZ (fun y => f (z.1,y)) z.2 h) := by
  simp only [dif_second f]
  exact hf.difZ_dir (0, h)

end

/-! ## Partitions and decks -/

section

variable {c : Chart K} {x : K4} {a b : Coord K} (L : c.Legal)
include L

theorem pad_pos (h : 0 < c.light a) : 0 < c.pad (c.pos a) :=
  (L.pad_at h).symm ▸ h

theorem same_light (h : c.Same a b) : c.light a = c.light b := by
  rw [← L.pad_at h.left, ← L.pad_at h.right, h.pos]

theorem light_pos (h : 0 < c.pad x) {j} (hs : 0 < c.share j x) :
    0 < c.light (c.back j x) :=
  (L.light_back h hs).symm ▸ h

theorem same_back (h : 0 < c.light a) {j} (hs : 0 < c.share j (c.pos a)) :
    c.Same a (c.back j (c.pos a)) :=
  ⟨h, light_pos L (pad_pos L h) hs, (L.pos_back (pad_pos L h) hs).symm⟩

theorem exists_share (h : 0 < c.pad x) : ∃ j, Visible (c.share j x) := by
  have le : ∑ _j : Branch, K.real (1/16) ≤ ∑ j, c.share j x := by
    rw [L.sum_share h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_div₀, map_one, map_ofNat]
    norm_num
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty le
  exact ⟨_, visible_real.mpr ⟨_, by norm_num, hj⟩⟩

/-- Computing a branch average: useful both for pushing out and
for the inverse differential formula. -/
theorem share_sum {A : Type} [AddCommGroup A] [Module K A] (h : 0 < c.pad x)
    (f : Branch → A) (y : A) (e : ∀ j, 0 < c.share j x → f j = y) :
    ∑ j, c.share j x • f j = y := by
  calc
    _ = ∑ j, c.share j x • y := Finset.sum_congr rfl fun j _ => by
      rcases (L.share j x).1.eq_or_lt with eq | hj
      · rw [← eq, zero_smul, zero_smul]
      rw [e _ hj]
    _ = _ := by rw [← Finset.sum_smul, L.sum_share h, one_smul]

theorem push_eq (Y : Coord K → KC) (n) (y : KC)
    (e : flare n (c.pad x) ≠ 0 → ∀ j, 0 < c.share j x → Y (c.back j x) = y) :
    c.push n Y x = flare n (c.pad x) * y := by
  rw [Chart.push]
  by_cases hh : flare n (c.pad x) = 0
  · rw [hh, zero_mul, zero_mul]
  congr 1
  simp only [← KC.smul_def]
  exact share_sum L (visible_pos ⟨_, hh⟩) _ _ (e hh)

theorem push_pos (h : 0 < c.light a) (Y : Coord K → KC) (n)
    (e : Visible (c.light a) → ∀ b, c.Same a b → Y a = Y b) :
    c.push n Y (c.pos a) = flare n (c.light a) * Y a := by
  rw [← L.pad_at h]
  refine push_eq L _ _ _ (fun hh j hs => ?_)
  rw [L.pad_at h] at hh
  exact (e ⟨_, hh⟩ _ (same_back L h hs)).symm

end

/-! ## Inverse frame and chart regularity -/

structure Lens (w η : ℝ) (c : Spec → Chart K) : Prop extends Chart.Quality w η c where
  fee : 0 ≤ η

namespace Lens

variable {c : (ρ → K) → Chart K} (S : Lens w η c)
  {v : ρ → K} {a : Coord K} {x : K4} {j : Branch} {r : ℝ}
include S

theorem embark : UniformZ w (Chart.embark c) := .pair (.fst .id) S.pos
theorem land (j) : UniformZ w (Chart.land c j) := .pair (.fst .id) (S.back j)

variable [ArcTheory]

private theorem dif_branch
    (h : 0 < (c v).pad x) (hs : 0 < (c v).share j x) (u) :
    difZ (c v).pos ((c v).back j x) (difZ ((c v).back j) x u) = u := by
  have e : (fun y => (c v).pos ((c v).back j y)) =ᶠ[nhdsZ x] fun y => y := by
    filter_upwards [positive_near ((S.pad.fix_fst v).holAt _) h,
      positive_near (((S.share j).fix_fst v).holAt _) hs] with y hp hs
    exact (S.legal v).pos_back hp hs
  exact (((S.pos.fix_fst v).holAt _).difZ_comp (((S.back j).fix_fst v).holAt _) u).symm.trans
    ((difZ_congr e u).trans (difZ_id ..))

private theorem pos_inverse (h : 0 < (c v).light a) (u) :
    difZ (c v).pos a ((c v).inverse ((c v).pos a) u) = u := by
  have hh : HolAt (c v).pos a := (S.pos.fix_fst v).holAt a
  rw [Chart.inverse, hh.difZ_dir_sum]
  simp only [hh.difZ_dir_smul]
  have L := S.legal v
  refine share_sum L (pad_pos L h) _ _ (fun j hj => ?_)
  rw [L.deck_dif (same_back L h hj)]
  exact S.dif_branch (pad_pos L h) hj u

theorem rich (v) : Chart.Rich w η (c v) where
  toLegal := S.legal v
  pos := S.pos.fix_fst v
  back j := (S.back j).fix_fst v
  share_reg j := (S.share j).fix_fst v
  light_reg := S.light.fix_fst v
  pad_reg := S.pad.fix_fst v
  dif_pos {a} h {u} hu :=
    dif_second (fun z => (c z.1).pos z.2) v a u ▸ S.dif_pos h (.pair .zero hu)
  dif_back {x j} h hs {u} hu :=
    dif_second (fun z => (c z.1).back j z.2) v x u ▸ S.dif_back h hs (.pair .zero hu)
  pos_inv := S.pos_inverse
  inv_pos {a} h u := by
    let d := ((S.pos.fix_fst v).holAt a).difZLinear
    have surj : Function.Surjective d := fun z => ⟨_, S.pos_inverse h z⟩
    have inj : Function.Injective d :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        simp [Coord, Launch, Module.finrank_prod])).mpr surj
    exact inj (S.pos_inverse h _)

variable [Finite ρ]

theorem light_disc {z z' : Spec × Coord K} (d : z' ∈ disc w z) :
    (c z'.1).light z'.2 ∈ disc 0 ((c z.1).light z.2) :=
  S.light.mapsTo_disc (fun _ => cheap ((S.legal _).light _)) _ d

theorem pad_disc {z z' : Spec × K4} (d : z' ∈ disc w z) :
    (c z'.1).pad z'.2 ∈ disc 0 ((c z.1).pad z.2) :=
  S.pad.mapsTo_disc (fun _ => cheap ((S.legal _).pad _)) _ d

theorem share_disc {z z' : Spec × K4} (d : z' ∈ disc w z) :
    (c z'.1).share j z'.2 ∈ disc 0 ((c z.1).share j z.2) :=
  (S.share j).mapsTo_disc (fun _ => cheap ((S.legal _).share _ _)) _ d

theorem maps_embark (hr : w ≤ r) (h : Visible ((c v).light a)) :
    Set.MapsTo (Chart.embark c) (disc (r+η) (v, a)) (disc r (Chart.embark c (v, a))) := by
  have le := le_add_of_nonneg_right (a := r) S.fee
  intro z hz
  have hp := maps_disc S.pos (hr.trans le) (v,a) (fun y hy _ =>
    S.dif_pos (visible_pos (visible_disc h (without_expected_type S.light_disc hy)))) hz
  exact ((mem_disc.mp hz).fst.mono le).pair hp

theorem maps_land (hr : w ≤ r) (h : Visible ((c v).pad x))
    (s : Visible ((c v).share j x)) :
    Set.MapsTo (Chart.land c j) (disc (r+η) (v, x)) (disc r (Chart.land c j (v, x))) := by
  have le := le_add_of_nonneg_right (a := r) S.fee
  intro z hz
  have hp := maps_disc (S.back j) (hr.trans le) (v,x) (fun y hy _ =>
    S.dif_back (visible_pos (visible_disc h (without_expected_type S.pad_disc hy)))
      (visible_pos (visible_disc s (without_expected_type S.share_disc (j := j) hy)))) hz
  exact ((mem_disc.mp hz).fst.mono le).pair hp

/-- Local descent for a spacetime field which agrees with a regular
field on visible lifts. Use a single branch on a whole disc. -/
theorem hol_descent {A : Type} [Arcs A] {Y : Spec × Coord K → A} {f : Spec × K4 → A}
    (hr : w ≤ r)
    (hy : ∀ z, Visible ((c z.1).light z.2) → Hol Y (disc r z))
    (e : ∀ z, Visible ((c z.1).light z.2) → f (Chart.embark c z) = Y z)
    (h : Visible ((c v).pad x)) :
    Hol f (disc (r+η) (v,x)) := by
  obtain ⟨j,hj⟩ := exists_share (S.legal v) (visible_pos h)
  have le := hr.trans (le_add_of_nonneg_right S.fee)
  have m := S.maps_land hr h hj
  have hv {v' x'} (hp : Visible ((c v').pad x')) (hs : Visible ((c v').share j x')) :
      Visible ((c v').light ((c v').back j x')) := by
    rwa [(S.legal v').light_back (visible_pos hp) (visible_pos hs)]
  refine ((hy (Chart.land c j (v,x)) (without_expected_type hv h hj)).comp
    (((S.land j).hol _).mono (disc_anti le)) m).congr ?_
  intro z hz
  have d := disc_anti le hz
  have hp := visible_disc h (without_expected_type S.pad_disc d)
  have hs := visible_disc hj (without_expected_type S.share_disc (j := j) d)
  beta_reduce
  rw [← e (Chart.land c j z) (without_expected_type hv hp hs), Chart.embark, Chart.land,
    (S.legal z.1).pos_back (visible_pos hp) (visible_pos hs)]

omit S [ArcTheory] [Finite ρ] in
private theorem hol_marker {A : Type} [AddCommGroup A] [Arcs A] [Prices A] [PriceGroup A]
    (p : A → K) (hp : ∀ z, Set.MapsTo p (disc r z) (disc 0 (p z)))
    {f : A → KC} (hf : ∀ z, ¬ Visible (p z) → f z = 0)
    (hv : ∀ z, Visible (p z) → Hol f (disc r z)) (z) :
    Hol f (disc r z) := by
  by_cases h : Visible (p z)
  · exact hv z h
  refine (Hol.const 0).congr (fun y hy => (hf y ?_).symm)
  exact fun v => h (visible_disc v (hp y ((mem_disc.mp hy).sub_symm)))

variable [ElemTheory]

theorem light_mask (n) :
    UniformZ w (fun z : Spec × Coord K => flare n ((c z.1).light z.2)) :=
  (marker_uniform n).comp S.light (fun _ _ d => S.light_disc d)

theorem pad_mask (n) :
    UniformZ w (fun z : Spec × K4 => flare n ((c z.1).pad z.2)) :=
  (marker_uniform n).comp S.pad (fun _ _ d => S.pad_disc d)

omit S [ArcTheory] [Finite ρ] [ElemTheory] in
private theorem uniform_marked {A R : Type} [AddCommGroup A] [Arcs A]
    [Prices A] [PriceGroup A] [Reps A R]
    (p : A → K) (hp : ∀ z, Set.MapsTo p (disc r z) (disc 0 (p z)))
    (hm : ∀ n, UniformZ r (fun y => flare n (p y)))
    {f : A → KC} (hf : Lifts f) :
    (∀ n, UniformZ r (fun y => flare n (p y) * f y)) ↔
    ∀ z, Visible (p z) → Hol f (disc r z) := by
  constructor
  · intro g z h
    obtain ⟨n,hn⟩ := visible_on h
    refine ((g n).hol z).congr (fun y hy => ?_)
    beta_reduce
    rw [hn _ (hp _ hy), one_mul]
  intro g n
  refine ⟨(hm n).lifts.mul hf, hol_marker p hp (fun z h => ?_)
    (fun z h => ((hm n).hol z).mul (g z h))⟩
  rw [not_ne_iff.mp (fun hn => h ⟨n,hn⟩), zero_mul]

omit [ElemTheory] in
theorem hol_embark {A : Type} [Arcs A] {f : Spec × K4 → A}
    (hr : w ≤ r) (z)
    (hf : Hol f (disc r (Chart.embark c z)))
    (h : Visible ((c z.1).light z.2)) :
    Hol (fun y => f (Chart.embark c y)) (disc (r+η) z) :=
  hf.comp ((S.embark.mono' (hr.trans (le_add_of_nonneg_right S.fee))).hol z)
    (S.maps_embark hr h)

theorem ascend_local {f : Spec × K4 → KC} (hr : w ≤ r) (hf : Lifts f) :
    (∀ n, UniformZ r (Chart.ascend c n f)) ↔
    ∀ z, Visible ((c z.1).light z.2) → Hol (fun y => f (Chart.embark c y)) (disc r z) :=
  without_expected_type uniform_marked (fun z : Spec × Coord K => (c z.1).light z.2) (r := r)
    (fun x y h => S.light_disc (z := x) (z' := y) (disc_anti hr h))
    (fun n => (S.light_mask n).mono' hr) (S.embark.lifts.post hf)

theorem descend {Y : Spec × Coord K → KC} (hr : w ≤ r) (hl : Lifts Y)
    (hy : ∀ ⦃v a⦄, Visible ((c v).light a) → Hol Y (disc r (v,a)))
    (hd : ∀ ⦃v a b⦄, Visible ((c v).light a) → (c v).Same a b → Y (v,a) = Y (v,b)) :
    ∀ n, UniformZ (r+η) (Chart.descend c n Y) := by
  have le := hr.trans (le_add_of_nonneg_right S.fee)
  let f := fun z => ∑ j, ((c z.1).share j z.2 : KC) * Y (Chart.land c j z)
  have lf : Lifts f :=
    LiftsOn.sum (f := fun j z => ((c z.1).share j z.2 : KC) * Y (Chart.land c j z))
      (fun j _ => (S.share j).lifts.ofK.mul ((S.land j).lifts.post hl))
  have e (z) (h : Visible ((c z.1).light z.2)) : f (Chart.embark c z) = Y z := by
    have L := S.legal z.1
    simp only [f, Chart.land, Chart.embark, ← KC.smul_def]
    exact share_sum L (pad_pos L (visible_pos h)) _ _ (fun j hj =>
      (hd h (same_back L (visible_pos h) hj)).symm)
  exact (uniform_marked (fun z : Spec × K4 => (c z.1).pad z.2) (r := r+η)
    (fun x y h => S.pad_disc (z := x) (z' := y) (disc_anti le h))
    (fun n => (S.pad_mask n).mono' le) lf).mpr
      (fun _ => S.hol_descent (Y := Y) hr (fun _ h => hy h) e)

theorem vision : Chart.Vision w η c where
  rich := S.rich
  embark := S.embark
  land := S.land
  maps_embark hr := fun h => S.maps_embark hr h
  maps_land hr := fun h => S.maps_land hr h
  ascend hr hf :=
    (S.ascend_local (hr.trans (le_add_of_nonneg_right S.fee)) hf.lifts).mpr
      (fun z => S.hol_embark hr z (hf.hol _))
  descend := S.descend

end Lens

/-! ## Warp regularity

Secants for arbitrary pairs from MVT. For a low bound on
a derivative, pass an inverse-secant bound to the limit.
-/

section

variable [ArcTheory]

private theorem derivative_bounds {f : K → K} {p q : ℝ} (u : UniformZ w f)
    (m : StrictMono f)
    (hp : ∀ x y, Price p ((f x - f y) / (x-y)))
    (hq : ∀ x y, Price (-q) ((x-y) / (f x - f y))) (x) :
    0 < difZ f x 1 ∧ Low q (difZ f x 1) ∧ Price p (difZ f x 1) := by
  obtain ⟨r,h⟩ := (u.holAt x).hasDifZ 1 (max p (q+1))
  let y := x + mon r
  let s := (f y - f x) / (y - x)
  have lt : x < y := lt_add_of_pos_right _ (mon_pos _)
  have pos : 0 < s := div_pos (sub_pos.mpr (m lt)) (sub_pos.mpr lt)
  have low : Low q s := by
    have k : Price (-q) s⁻¹ := by unfold s; rw [inv_div]; apply hq
    simpa only [neg_neg, inv_inv] using k.inv (inv_ne_zero pos.ne')
  have d : Price (max p (q+1)) (difZ f x 1 - s) := by
    unfold s y
    rw [add_sub_cancel_left, div_eq_inv_mul]
    simpa only [smul_eq_mul, mul_one] using (h _ (.mon r) (mon_pos _).ne').sub_symm
  have hd := d.high ((lt_add_one q).trans_le (le_max_right _ _))
  have lp : Price p s := hp y x
  refine ⟨?_, by simpa using low.add hd,
    by simpa using lp.add (d.mono (le_max_left _ _))⟩
  have := hd.abs_lt low
  rw [abs_of_pos pos, abs_lt] at this
  linarith only [this.1]

private theorem sec_mean [IntegrationTheory] {f : K → K} {p : ℝ}
    (u : UniformZ w f) (hp : ∀ x, Price p (difZ f x 1)) (x y) :
    Price p ((f x - f y) / (x-y)) := by
  have h {x y} (l : y < x) : Price p ((f x - f y) / (x-y)) := by
    obtain ⟨a,_,e⟩ := mean_valueZ l (u.lifts.mono (Set.subset_univ _))
      (fun z _ => (u.holAt z).hasDifZ 1)
    rw [e, mul_div_cancel_right₀ _ (sub_pos.mpr l).ne']
    exact hp a
  rcases lt_trichotomy y x with l | rfl | l
  · exact h l
  · rw [sub_self, zero_div]; exact .zero
  · rw [← neg_sub y, ← neg_sub (f y), neg_div_neg_eq]; exact h l

private theorem sec_slice [IntegrationTheory] {f : Spec × Coord K → K}
    (u : UniformZ w f)
    (hp : ∀ z, ∀ {h}, Price 0 h → Price (-w) (difZ f z h))
    (v l x y) : Price (-w) ((f (v,l,x) - f (v,l,y)) / (x-y)) :=
  sec_mean ((u.fix_fst v).fix_fst l)
    (fun z => by
      rw [dif_second (fun a => f (v,a)), dif_second f]
      exact hp _ (.pair .zero (.pair .zero .one)))
    x y

private theorem dif_inv {f g : K → K} (u : UniformZ w f) (v : UniformZ w g)
    (e : ∀ t, g (f t) = t) (x) :
    difZ f x 1 = (difZ g (f x) 1)⁻¹ := by
  have h := v.holAt (f x)
  have a := h.difZ_comp (u.holAt x) 1
  rw [funext e, difZ_id] at a
  apply eq_inv_of_mul_eq_one_left
  simpa only [smul_eq_mul, mul_one, ← a] using
    (h.difZ_dir_smul (difZ f x 1) 1).symm

structure Prism (w cost : ℝ) (c : Spec → Chart K) (p : Spec → Warp K) : Prop
    extends Warp.Quality w cost c p where
  nz : 0 ≤ w

namespace Prism

variable {c : (ρ → K) → Chart K} {p : (ρ → K) → Warp K}
    (S : Prism w cost c p)
include S

omit [ArcTheory] in
theorem limit (s) : UniformZ w (fun z : Spec × Coord K => (p z.1).limit s z.2) := by
  cases s
  · exact S.plus
  · exact S.minus

theorem rich [IntegrationTheory] (v) : Warp.Rich w cost (c v) (p v) := by
  have L := S.legal v
  have slope : UniformZ w (p v).slope := S.slope.fix_fst v
  have aff : UniformZ w (p v).aff := S.aff.fix_fst v
  have g : UniformZ w (p v).g := S.g.fix_fst v
  have m (l) : StrictMono (fun y => (p v).aff (l,y)) := by
    intro x y h
    apply (L.strictMono_slope l).lt_iff_lt.mp
    simpa only [L.slope_aff] using h
  have hs (l x y) : Price (-w) (((p v).slope (l,x) - (p v).slope (l,y))/(x-y)) :=
    sec_slice S.slope S.dif_slope v l x y
  have ha (l x y) : Price (-w) (((p v).aff (l,x) - (p v).aff (l,y))/(x-y)) :=
    sec_slice S.aff S.dif_aff v l x y
  have db (a) : 0 < (p v).stretch a ∧ Low w ((p v).stretch a) ∧
      Price (-w) ((p v).stretch a) := by
    rcases a with ⟨l,t⟩
    rw [Warp.stretch, ← dif_second]
    refine derivative_bounds (aff.fix_fst l) (m l) (ha l) (fun x y => ?_) t
    simpa only [L.slope_aff] using hs l ((p v).aff (l,x)) ((p v).aff (l,y))
  have gb (a) : 0 < (p v).gSlope a ∧ Low cost ((p v).gSlope a) ∧
      Price 0 ((p v).gSlope a) := by
    rcases a with ⟨l,t⟩
    rw [Warp.gSlope, ← dif_second]
    exact derivative_bounds (g.fix_fst l) (L.strictMono_g l) (S.sec_g v l) (S.sec_g_inv v l) t
  exact {
    toLegal := L
    slope := slope
    aff := aff
    g := g
    limit := fun s => (S.limit s).fix_fst v
    sec_slope := hs
    sec_aff := ha
    sec_g := S.sec_g v
    sec_g_inv := S.sec_g_inv v
    strictMono_aff := m
    stretch_pos := fun a => (db a).1
    low_stretch := fun a => (db a).2.1
    price_stretch := fun a => (db a).2.2
    slope_dif := by
      rintro ⟨l,t⟩
      rw [Warp.stretch, Warp.bend, ← dif_second, ← dif_second]
      exact dif_inv (slope.fix_fst l) (aff.fix_fst l) (L.aff_slope l) t
    gSlope_pos := fun a => (gb a).1
    low_gSlope := fun a => (gb a).2.1
    price_gSlope := fun a => (gb a).2.2 }

theorem vision [Finite ρ] [IntegrationTheory] [TransferTheory] [FilterTheory] :
    Warp.Vision w cost c p where
  rich := S.rich
  bend := .pair (.fst .id) (.pair (.fst (.snd .id)) S.slope)
  unbend := .pair (.fst .id) (.pair (.fst (.snd .id)) S.aff)
  maps_bend hr z _ h :=
    have d := (mem_disc.mp h).mono (le_add_of_nonneg_right S.nz)
    have k := maps_disc S.slope (le_add_of_nonneg_left hr) z
      (fun y _ _ h => S.dif_slope y h) h
    d.fst.pair (d.snd.fst.pair k)
  maps_unbend hr z _ h :=
    have d := (mem_disc.mp h).mono (le_add_of_nonneg_right S.nz)
    have k := maps_disc S.aff (le_add_of_nonneg_left hr) z
      (fun y _ _ h => S.dif_aff y h) h
    d.fst.pair (d.snd.fst.pair k)
  stretch := uniform_second S.aff _
  gSlope := uniform_second S.g _

end Prism
end

/-! ## Deck calculations on a ruling -/

open ChirpPair

theorem limit_bound {c : Chart K} {p : Warp K} (L : p.Legal c) (s a) :
    p.limit s a ∈ Set.Icc 0 1 := by
  cases s
  · exact L.plus a
  · exact L.minus a

structure Mirror (w η cost : ℝ) (r : Ruling) : Prop where
  c : Chart.Rich w η r.chart
  p : Warp.Rich w cost r.chart r.warp

namespace Mirror

variable {r : Ruling} (M : Mirror w η cost r) {a b : Coord K}
include M

theorem limit (e : r.chart.Same a b) (s) :
    r.warp.limit s (r.warp.bend a) = r.warp.limit s (r.warp.bend b) := by
  cases s
  · exact M.p.deck_plus e
  · exact M.p.deck_minus e

/-- Same slope on duplicated rulings gives same point if the light
is positive on the left (thus on the right too). -/
theorem unbend (e : r.chart.Same a b) {y}
    (h : 0 < r.chart.light (r.warp.unbend (a.1,y))) :
    r.chart.Same (r.warp.unbend (a.1,y)) (r.warp.unbend (b.1,y)) := by
  unfold Warp.unbend at *
  let s := r.warp.aff (a.1,y)
  have same : r.chart.Same (a.1,s) (b.1,s) :=
    ⟨h, by rwa [← M.c.deck_light e], M.c.deck_pos e h⟩
  have hs : r.warp.slope (b.1,s) = y := by
    rw [← M.p.deck_slope same]
    exact M.p.slope_aff ..
  have := M.p.aff_slope b.1 s
  rw [hs] at this
  rwa [this]

theorem move (e : r.chart.Same a b) (m : Move) (f) :
    m.onChart r f a = m.onChart r f b := by
  unfold Move.onChart Move.slope edge
  refine congrArg (integralZ _) (funext (fun y => ?_))
  dsimp only [Warp.bend, Ruling.weight]
  by_cases h : r.chart.Same (r.warp.unbend (a.1,y)) (r.warp.unbend (b.1,y))
  · have g := M.p.deck_g h
    have l := M.limit h m.side
    rw [M.p.toLegal.bend_unbend, M.p.toLegal.bend_unbend] at g l
    have g₀ := M.p.deck_g e
    dsimp only [Warp.bend] at g₀
    dsimp only [kernel, gap, sig]
    rw [same_light M.c.toLegal h, h.pos, l, g, g₀, M.p.deck_slope e]
  · have la : flare m.child (r.chart.light (r.warp.unbend (a.1,y))) = 0 := by
      by_contra k
      exact h (M.unbend e (visible_pos ⟨_, k⟩))
    have lb : flare m.child (r.chart.light (r.warp.unbend (b.1,y))) = 0 := by
      by_contra k
      exact h (M.unbend e.symm (visible_pos ⟨_, k⟩)).symm
    simp only [la, lb, zero_mul, mul_zero]

theorem move_pos (h : 0 < r.chart.light a) (m : Move) (f) :
    m.op r f (r.chart.pos a) = flare m.root (r.chart.light a) * m.onChart r f a :=
  push_pos M.c.toLegal h _ _ (fun _ _ e => M.move e m f)

private theorem hol_unbend (l y) : HolAt (fun t => r.warp.unbend (l,t)) y :=
  (HolAt.const l).pair ((M.p.aff.fix_fst l).holAt _)

theorem unbend_slope (a) : r.warp.unbend (a.1, r.warp.slope a) = a :=
  M.p.toLegal.unbend_bend a

variable [ArcTheory]

private theorem near_unbend (e : r.chart.Same a b) :
    ∀ᶠ y in nhdsZ (r.warp.slope a),
      r.chart.Same (r.warp.unbend (a.1,y)) (r.warp.unbend (b.1,y)) :=
  ((M.hol_unbend a.1 _).contAtZ.tendsto.eventually (positive_near
    (M.c.light_reg.holAt _) (by rw [M.unbend_slope]; exact e.left))).mono
      fun _ h => M.unbend e h

theorem stretch (e : r.chart.Same a b) :
    r.warp.stretch (r.warp.bend a) = r.warp.stretch (r.warp.bend b) := by
  unfold Warp.stretch Warp.bend
  rw [← dif_second, ← dif_second, ← M.p.deck_slope e]
  exact difZ_congr ((M.near_unbend e).mono fun _ h => M.c.deck_snd h) _

theorem gSlope (e : r.chart.Same a b) :
    r.warp.gSlope (r.warp.bend a) = r.warp.gSlope (r.warp.bend b) := by
  unfold Warp.gSlope Warp.bend
  rw [← dif_second, ← dif_second, ← M.p.deck_slope e]
  refine difZ_congr ((M.near_unbend e).mono fun _ h => ?_) _
  simpa only [M.p.toLegal.bend_unbend] using M.p.deck_g h

theorem speed (e : r.chart.Same a b) : r.speed a = r.speed b := by
  unfold Ruling.speed
  rw [M.stretch e, M.c.deck_dif e]

theorem velocity_pos (h : 0 < r.chart.light a) :
    r.velocity (r.chart.pos a) = r.speed a :=
  share_sum M.c.toLegal (pad_pos M.c.toLegal h) _ _
    fun _ hj => (M.speed (same_back M.c.toLegal h hj)).symm

theorem velocity_price {x} (h : 0 < r.chart.pad x) :
    Price (-(η+w)) (r.velocity x) := by
  obtain ⟨j,hj⟩ := exists_share M.c.toLegal h
  have hs := visible_pos hj
  have l := light_pos M.c.toLegal h hs
  rw [← M.c.pos_back h hs, M.velocity_pos l, Ruling.speed, neg_add_rev]
  exact (M.p.price_stretch _).smul (M.c.dif_pos l (.pair .zero .one))

theorem velocity_dif (h : 0 < r.chart.light a) :
    difZ (fun y => r.chart.pos (r.warp.unbend (a.1,y))) (r.warp.slope a) 1 =
      r.velocity (r.chart.pos a) := by
  let t := r.warp.stretch (r.warp.bend a)
  have e : difZ (fun y => r.warp.unbend (a.1,y)) (r.warp.slope a) 1 =
      t • ((0,1) : Coord K) := by
    dsimp only [Warp.unbend]
    rw [(HolAt.const _).difZ_pair ((M.p.aff.fix_fst _).holAt _), difZ_const, dif_second]
    simp [t, Warp.stretch, Warp.bend]
  rw [(M.c.pos.holAt _).difZ_comp (M.hol_unbend _ _), e, M.unbend_slope, M.velocity_pos h,
      (M.c.pos.holAt _).difZ_dir_smul]
  rfl

end Mirror

/-! ## Working with a palette -/

abbrev Scope (w η cost : ℝ) (p : Palette β ρ) := p.Quality w η cost

namespace Scope

-- Throughout palette calculations we fix the common analytic assumptions.
-- Some individual steps may need fewer.

set_option linter.unusedSectionVars false
variable [Finite ρ] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
variable {p : Palette β ρ} (Q : Scope w η cost p)

include Q

theorem L (b) : Lens w η (p.chart b) :=
  ⟨Q.chart b, Q.fee⟩

theorem P (b) : Prism w cost (p.chart b) (p.warp b) :=
  ⟨Q.warp b, Q.nonneg⟩

theorem cv (b) : Chart.Vision w η (p.chart b) :=
  (Q.L b).vision

theorem wv (b) : Warp.Vision w cost (p.chart b) (p.warp b) :=
  (Q.P b).vision

theorem M (b v) : Mirror w η cost (p.rule b v) :=
  ⟨(Q.cv b).rich v, (Q.wv b).rich v⟩

theorem double : w ≤ w+w := le_add_of_nonneg_right Q.nonneg

theorem jac (b h) :
    UniformZ w (fun z : Spec × Coord K => difZ (p.chart b z.1).pos z.2 h) :=
  uniform_second (Q.chart b).pos h

theorem inverse (b h) :
    UniformZ w (fun z : Spec × K4 => (p.chart b z.1).inverse z.2 h) :=
  .sum' fun j _ => ((Q.chart b).share j).ksmul (uniform_second ((Q.chart b).back j) h)

theorem limit_mask (b s n) :
    UniformZ w (fun z : Spec × Coord K => flare n ((p.warp b z.1).limit s z.2)) :=
  (marker_uniform n).comp_price ((Q.P b).limit s)
    (fun _ => cheap (limit_bound ((Q.warp b).legal _) s _))

theorem bend (b) {A R : Type} [Arcs A] [Reps A R] {f : Spec × Coord K → A}
    (hf : UniformZ w f) :
    UniformZ (w+w) (fun z : Spec × Coord K => f (z.1, (p.warp b z.1).bend z.2)) :=
  hf.comp ((Q.wv b).bend.mono' Q.double) ((Q.wv b).maps_bend Q.nonneg)

theorem unbend (b) {A R : Type} [Arcs A] [Reps A R] {f : Spec × Coord K → A}
    (hf : UniformZ w f) :
    UniformZ (w+w) (fun z : Spec × Coord K => f (z.1, (p.warp b z.1).unbend z.2)) :=
  hf.comp ((Q.wv b).unbend.mono' Q.double) ((Q.wv b).maps_unbend Q.nonneg)

theorem speed (b) :
    UniformZ (w+w) (fun z : Spec × Coord K => (p.rule b z.1).speed z.2) :=
  (Q.bend b (Q.wv b).stretch).ksmul ((Q.jac b _).mono' Q.double)

theorem velocity_lifts (b) : Lifts (Function.uncurry (p.velocity b)) :=
  without_expected_type LiftsOn.sum (s := Finset.univ)
    (f := fun j (z : Spec × K4) => (p.chart b z.1).share j z.2 •
    (p.rule b z.1).speed ((p.chart b z.1).back j z.2))
    (fun j _ => ((Q.chart b).share j).lifts.smul
      (((Q.cv b).land j).lifts.post (Q.speed b).lifts))

theorem velocity_hol {b v x} (h : Visible ((p.chart b v).pad x)) :
    Hol (Function.uncurry (p.velocity b)) (disc (η+4*w) (v, x)) :=
  ((Q.L b).hol_descent Q.double (fun z _ => (Q.speed b).hol z)
    (fun _ hv => (Q.M _ _).velocity_pos (visible_pos hv)) h).mono
      (disc_anti (by linarith only [Q.nonneg]))

/-! ## Installation in plain uniform grammars -/

variable {W r s : ℝ}

/-- Admit in the plain uniform grammar using a push with a larger marker. -/
theorem allows (hs : w ≤ s) (hr : s + η ≤ r) {Y : Coat β ρ}
    (hy : ∀ b, UniformZ s (Y b))
    (hd : ∀ b v a a', (p.chart b v).Same a a' → Y b (v,a) = Y b (v,a')) :
    p.Allows (fun f => ∀ b, UniformZ r (f b)) Y := by
  intro n
  refine ⟨p.push (n+1) Y, fun b => ?_, fun b v a h => ?_⟩
  · exact (((Q.cv b).descend hs (hy b).lifts (fun _ _ _ => (hy b).hol _)
      (fun _ _ _ _ => hd b _ _ _) (n+1)).mono' hr)
  · have L := (Q.chart b).legal v
    have ha := visible_pos ⟨_, h⟩
    rw [Palette.push, push_pos L ha (fun a => Y b (v,a)) _
      (fun _ _ => hd b v _ _), marker_next h, one_mul]

private theorem band (hs : w ≤ s) (hr : s + η ≤ r) {f : β → Spec × Coord K → K}
    (u : ∀ b, UniformZ s (f b))
    (m : ∀ b z, Set.MapsTo (f b) (disc s z) (disc W (f b z)))
    (d : ∀ b v a a', (p.chart b v).Same a a' → f b (v,a) = f b (v,a')) :
    Band W (p.Allows (fun g => ∀ b, UniformZ r (g b))) f where
  val := Q.allows hs hr (fun b => (u b).ofK) (fun b v a a' h => by rw [d b v a a' h])
  phase {ξ} hξ := by
    refine Q.allows hs hr (fun b => ?_) (fun b v a a' h => by rw [d b v a a' h])
    refine UniformZ.phase.comp (.mul' (.const ξ) (u b)) (fun z y hy => ?_)
    rw [mem_disc, ← mul_sub]
    simpa only [neg_add_cancel] using hξ.mul_high (mem_disc.mp (m b z hy))

private theorem band_slope (hW : 0 ≤ W) (hr : W+w+η ≤ r) :
    Band W (p.Allows (fun g => ∀ b, UniformZ r (g b)))
      (fun b z => (p.warp b z.1).slope z.2) := by
  have h : w ≤ W+w := le_add_of_nonneg_left hW
  exact Q.band h hr (fun b => (Q.warp b).slope.mono' h)
    (fun b z _ hy => (mem_disc.mp ((Q.wv b).maps_bend hW z hy)).snd.snd)
    (fun b v _ _ => ((Q.warp b).legal v).deck_slope)

theorem uniform_gSlope (b) : UniformZ (w+w)
    (fun z : Spec × Coord K => (p.warp b z.1).gSlope ((p.warp b z.1).bend z.2)) :=
  Q.bend b (Q.wv b).gSlope

private theorem band_gSlope (hW : 0 ≤ W) (hr : W+(w+w)+η ≤ r) :
    Band W (p.Allows (fun g => ∀ b, UniformZ r (g b)))
      (fun b z => (p.warp b z.1).gSlope ((p.warp b z.1).bend z.2)) := by
  have h : w+w ≤ W+(w+w) := le_add_of_nonneg_left hW
  refine Q.band (Q.double.trans h) hr (fun b => (Q.uniform_gSlope b).mono' h)
    (fun b z y hy => ?_) (fun b v _ _ => (Q.M b v).gSlope)
  have k := (Q.uniform_gSlope b).high_sub
    (fun z => ((Q.wv b).rich z.1).price_gSlope _) (mem_disc.mp hy)
  rw [zero_add, add_sub_cancel_right] at k
  exact k

theorem installed_uniform (hW : 0 ≤ W) (hr : W+η+8*w ≤ r) :
    p.Installed W (fun f => ∀ b, UniformZ r (f b)) := by
  have h₂ : w+w+η ≤ r := by linarith only [hr, hW, Q.nonneg]
  have h₁ : w+η ≤ r := (add_le_add_left Q.double _).trans h₂
  have h : w ≤ r := (le_add_of_nonneg_right Q.fee).trans h₁
  exact {
    pad := fun n b => ((Q.L b).pad_mask n).mono' h
    jac := fun u i => Q.allows le_rfl h₁
      (fun b => ((Q.jac b u).apply i).ofK)
      (fun b v _ _ e => by rw [((Q.chart b).legal v).deck_dif e])
    inv_fst := fun u i _ =>
      ⟨_, fun b => (((Q.inverse b u).mono' h).fst.apply i).ofK, fun _ _ _ _ => rfl⟩
    inv_snd := fun u _ =>
      ⟨_, fun b => ((Q.inverse b u).mono' h).snd.ofK, fun _ _ _ _ => rfl⟩
    stretch := Q.allows Q.double h₂
      (fun b => (Q.bend b (Q.wv b).stretch).ofK)
      (fun b v _ _ e => congrArg KC.ofK ((Q.M b v).stretch e))
    limit := fun s n => Q.allows Q.double h₂ (fun b => Q.bend b (Q.limit_mask b s n))
      (fun b v _ _ e => congrArg (flare n) ((Q.M b v).limit e s))
    slope := Q.band_slope hW (by linarith only [hr, Q.nonneg])
    g := Q.allows Q.double h₂ (fun b => (Q.bend b (Q.warp b).g).ofK)
      (fun b v _ _ e => congrArg KC.ofK (((Q.warp b).legal v).deck_g e))
    gSlope := Q.band_gSlope hW (by linarith only [hr, Q.nonneg]) }

end Scope

/-! ## Normality: operations respect hulls -/

open Hull
variable [HullTheory]

private theorem normal_sum {X Y R S J : Type} [Prices X] [Reps X R] [Prices Y] [Reps Y S]
    {T : J → (β → X → KC) → β → Y → KC} {s : Finset J}
    (hs : s.Nonempty) (h : ∀ j, IsNormal (T j)) :
    IsNormal (fun f b y => ∑ j ∈ s, T j f b y) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simp only [Finset.sum_singleton]
    exact h j
  | cons j _ _ _ ih =>
    simp only [Finset.sum_cons]
    exact (h j).add ih

section

variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable {Y S : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y S] [AddCommGroup S] [Module ℝ S] [RepsCart Y S]

private theorem sprinkle {w : β → Y → KC} {u : β → Y → X}
    (hw : Good w) (hu : ∀ b, Lifts (u b)) :
    IsNormal (fun f b y => w b y * f b (u b y)) :=
  (normal_mul hw).seq (normal_pull id hu)

private theorem spill [IntegrationTheory] {w : β → Y × K → KC} {u : β → Y × K → X}
    (hw : Good w) (hu : ∀ b, Lifts (u b))
    (bound : ∀ r, ∃ B, ∀ b y t, Price r y → w b (y,t) ≠ 0 → |t| ≤ B) :
    IsNormal (fun f b y => ∫ᶻ t, w b (y,t) * f b (u b (y,t))) := by
  have n := sprinkle hw hu
  let P (g) := Good g ∧ ∀ b y t, w b (y,t) = 0 → g b (y,t) = 0
  refine (normalOn_localIntegral (P := P) volumeZ (fun _ => And.left) ?_).comp n
    (fun _ hf => ⟨n.good hf, fun _ _ _ h => by beta_reduce; rw [h, zero_mul]⟩)
  intro b r
  obtain ⟨B,h⟩ := bound r
  refine ⟨_, (boxZ (-B) B).compact_set, by rw [volumeZ_set]; exact Set.subset_univ _,
    fun g hg y hy t _ nz => ?_⟩
  rw [boxZ_set_k]
  exact Set.Icc_subset_uIcc (abs_le.mp (h b y t hy (fun he => nz (hg.2 b y t he))))

end

/-! Operations to add or drop clocks for specializing to ground fields. -/

abbrev Blank : Empty → Type := fun _ => Empty
abbrev Dust := Clocks Blank

section

variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem normal_loft :
    IsNormal (fun (f : β → X → KC) b (z : Dust × X) => f b z.2) :=
  normal_pull id (fun _ => LiftsOn.id.snd)

theorem normal_settle :
    IsNormal (fun (f : β → Dust × X → KC) b x => f b (0,x)) :=
  normal_pull id (fun _ => .pair (.const 0) .id)

end

/-- Ink coordinates (clock, spectator, chart). -/
abbrev Cabin (ι : α → Type) (ρ : Type) := Clocks ι × (ρ → K) × Coord K

namespace Scope

-- Throughout palette calculations we fix the common analytic assumptions.
-- Some individual steps may need fewer.

set_option linter.unusedSectionVars false
variable [Finite ρ] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
variable {p : Palette β ρ} (Q : Scope w η cost p)

variable [Finite α] [∀ i, Finite (ι i)]
include Q

theorem normal_bend : IsNormal (p.bend (ι := ι)) :=
  normal_pull id (u := fun b (z : Cabin ι ρ) => (z.1, Warp.bendAt (p.warp b) z.2))
    (fun b => .pair (.fst .id) (LiftsOn.id.snd.post (Q.wv b).bend.lifts))

theorem normal_unbend : IsNormal (p.unbend (ι := ι)) :=
  normal_pull id (u := fun b (z : Cabin ι ρ) => (z.1, Warp.unbendAt (p.warp b) z.2))
    (fun b => .pair (.fst .id) (LiftsOn.id.snd.post (Q.wv b).unbend.lifts))

theorem normal_board :
    IsNormal (fun (f : Sheet β ι ρ) b (z : Cabin ι ρ) =>
      f b (z.1, Chart.embark (p.chart b) z.2)) :=
  normal_pull id (fun b => .pair (.fst .id) (LiftsOn.id.snd.post (Q.cv b).embark.lifts))

theorem normal_paint (n) : IsNormal (p.paint (ι := ι) n) := by
  have g : Good (fun b (z : Cabin ι ρ) => flare n ((p.chart b z.2.1).light z.2.2)) :=
    fun b => LiftsOn.id.snd.post ((Q.L b).light_mask n).lifts
  exact (normal_mul g).seq Q.normal_board

theorem normal_stamp (n) : IsNormal (p.stamp (ι := ι) n) := by
  have g : Good (fun b (z : Site ι ρ) => flare n ((p.chart b z.2.1).pad z.2.2)) :=
    fun b => LiftsOn.id.snd.post ((Q.L b).pad_mask n).lifts
  let w (j) b (z : Site ι ρ) := ((p.chart b z.2.1).share j z.2.2 : KC)
  let u (j) b (z : Site ι ρ) := (z.1, Chart.land (p.chart b) j z.2)
  have hs (j) : IsNormal (fun f b z => w j b z * f b (u j b z)) :=
    sprinkle
      (fun b => LiftsOn.id.snd.post ((Q.chart b).share j).lifts.ofK)
      (fun b => .pair (.fst .id) (LiftsOn.id.snd.post ((Q.cv b).land j).lifts))
  have s := normal_sum Finset.univ_nonempty hs
  exact (normal_mul g).seq s

/-- The slope-coordinate integration without the child markers. -/
private def swing (p : Palette β ρ) (m : Move) (Y : InkOn β ι ρ) : InkOn β ι ρ :=
  fun b z => edge (fun t => (p.warp b z.2.1).g (z.2.2.1,t)) m.kernel m.scale z.2.2.2
    (fun t => Y b (z.1,z.2.1,z.2.2.1,t))

private theorem normal_swing {m : Move} (l : m.Legal p.band) :
    IsNormal (swing (ι := ι) p m) := by
  let k b (z : Cabin ι ρ × K) :=
    kernel (fun t => (p.warp b z.1.2.1).g (z.1.2.2.1,t)) m.kernel m.scale z.1.2.2.2 z.2
  let u (_ : β) (z : Cabin ι ρ × K) := (z.1.1,z.1.2.1,z.1.2.2.1,z.2)
  have idl : Lifts (@id (Cabin ι ρ × K)) := .id
  have lu (b) : Lifts (u b) :=
    .pair idl.fst.fst (.pair idl.fst.snd.fst (.pair idl.fst.snd.snd.fst idl.snd))
  have lk : Good k := by
    intro b
    have g := (Q.warp b).g.lifts
    have b₀ := idl.fst.snd.snd.snd.pair (idl.fst.snd.post g)
    have b₁ := idl.snd.pair ((lu b).snd.post g)
    exact ((LiftsOn.const m.scale⁻¹).smul (b₁.sub b₀)).post l.disk.uniform.lifts
  refine without_expected_type spill lk lu
    (fun r => ⟨2*m.scale + |mon (r-1)|, fun b z t hr hk => ?_⟩)
  have hi : High (r-1) z.2.2.2 := hr.snd.snd.snd.high (sub_lt_self r zero_lt_one)
  have h₁ : |t-z.2.2.2| ≤ 2*m.scale :=
    l.disk.bound (g := fun y => (p.warp b z.2.1).g (z.2.2.1,y)) l.scale hk
  exact (show |t| ≤ |t-z.2.2.2|+|z.2.2.2| by
    simpa only [sub_add_cancel] using abs_add_le (t-z.2.2.2) z.2.2.2).trans
    (add_le_add h₁ (hi.abs_lt (ExactPrice.mon _).low).le)

theorem weight (b s n k) :
    UniformZ (w+w) (fun z : Spec × Coord K => (p.rule b z.1).weight s n k z.2) :=
  (Q.unbend b ((Q.L b).light_mask n)).mul' ((Q.limit_mask b s k).mono' Q.double)

theorem normal_apply {m : Move} (l : m.Legal p.band) :
    IsNormal (p.apply (ι := ι) m) := by
  have weightGood : Good (fun b (z : Cabin ι ρ) =>
      (p.rule b z.2.1).weight m.side m.child m.guard z.2.2) :=
    fun b => LiftsOn.id.snd.post (Q.weight b m.side m.child m.guard).lifts
  have child := (normal_mul weightGood).seq (Q.normal_unbend.seq Q.normal_board)
  have op := (Q.normal_stamp m.root).seq (Q.normal_bend.seq ((Q.normal_swing l).seq child))
  exact op

theorem normal_act {m : Move} (l : m.Legal p.band) : IsNormal (p.act m) :=
  without_expected_type normal_settle.seq ((Q.normal_apply (ι := Blank) l).seq normal_loft)

theorem pull_normal (n) : IsNormal (p.pull n) :=
  without_expected_type normal_settle.seq ((Q.normal_paint (ι := Blank) n).seq normal_loft)

theorem push_normal (n) : IsNormal (p.push n) :=
  without_expected_type normal_settle.seq ((Q.normal_stamp (ι := Blank) n).seq normal_loft)

theorem vision : Palette.Vision w η cost p where
  chart := Q.cv
  warp := Q.wv
  deck_stretch {b v} := (Q.M b v).stretch
  deck_gSlope {b v} := (Q.M b v).gSlope
  velocity_pos {b v} := (Q.M b v).velocity_pos
  velocity_dif {b v} := (Q.M b v).velocity_dif
  velocity_price {b v} := (Q.M b v).velocity_price
  velocity_hol := Q.velocity_hol
  velocity_lifts := Q.velocity_lifts
  move_pos {b v} := (Q.M b v).move_pos
  normal_act := Q.normal_act
  normal_edge := by
    rintro _ _ _ _ _ ⟨m,l,rfl⟩
    exact Q.normal_apply l
  normal_pull := Q.pull_normal
  normal_push := Q.push_normal
  normal_paint := Q.normal_paint
  normal_stamp := Q.normal_stamp
  normal_bend := Q.normal_bend
  normal_unbend := Q.normal_unbend
  installed_uniform := Q.installed_uniform

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Glass
