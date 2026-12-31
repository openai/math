module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.CoverPlus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Melt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCodec

/-!
# Splitting a density on a through cover

Proofs of the cover theory contracts. This is for the compact WKB
construction in the reflecting argument (`breact` in ADS,
"Divergence on an overlap").

We aim to split a symmetric contravariant tensor density compatibly
with taking its divergence. Outline:

* `Grid`: a full grid and weights, summation over it, selection for
  closed constraints. The summation uses symbolic integration theory.
* The overlap problem: solve for a symmetric density with prescribed
  divergence off waste, supported over the overlap of two through
  regions. We will be in a situation where we have paths through the
  overlap to waste, from any point supporting the prescribed data.
* `Gate`: get a global solution from local solutions based at grid
  cells. These exist by `Transport`, following one trajectory per
  cell (translating it slightly).
* `Period`, `Gate.exact_symmetry`: average solutions over large grid
  boxes of periods, take a limit by compactness to get symmetry by
  each generator, then extend to all jumps. Thus:
* `Problem.overlap`: get a periodic solution.
* `Stage.split`: the splitting, by a partition of unity corrected
  using the overlap problem.
* The remaining partition itself: eroding badge fields at an
  intermediate scale, then smoothing for the required width, all
  done equivariantly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Cover

open ZoomCalc Set

variable [Zoom]

namespace Grid

open Ultra

abbrev RZ := ℝ × (Fin 4 → ℝ)

def snap (x : ℝ) : ℝ := ⌊x + 1/2⌋

def snapZ (x : RZ) : RZ := (snap x.1, fun i => snap (x.2 i))

theorem snap_reads {a : K} (h : IntK a) :
    ∃ y : Hy ℝ, Reads a y ∧ ∀ ⦃x : Hy ℝ⦄, Reads a x → Ev (snap x = y) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨_, hn, fun x hx => ?_⟩
  have hs : Reads ((1 : K)/2) ((1:ℝ)/2) :=
    Reads.one.div (.ofNat _) (by norm_num)
  have hx' := hx.add hs
  filter_upwards [hn.ev_lt hx' (lt_add_of_pos_right _ (by norm_num)),
    hx'.ev_lt (hn.add .one) (add_lt_add_right (by norm_num) _)] with i h₁ h₂
  exact congrArg _ (Int.floor_eq_iff.mpr ⟨h₁.le, h₂⟩)

theorem snapZ_reads {k : Z} (h : CartInt k) :
    ∃ y : Hy RZ, Reads k y ∧ ∀ ⦃x : Hy RZ⦄, Reads k x → Ev (snapZ x = y) := by
  simp only [cartInt_prod, cartInt_pi, cartInt_k] at h
  obtain ⟨y, r, hh⟩ := snap_reads h.1
  choose y' r' hh' using fun i => snap_reads (h.2 i)
  refine ⟨(y, fun i => y' i), ⟨r, r'⟩, fun x hx => ?_⟩
  have e : Ev (∀ i, snap (x.2 i) = y' i) :=
    Filter.eventually_all.mpr fun i => hh' i (hx.snd.apply i)
  filter_upwards [hh hx.fst, e] with j h₁ h₂
  exact Prod.ext h₁ (funext h₂)

/-- Closed selection over the discrete parameter set. -/
theorem select {C R : Type} [Reps C R] (h : CompactZ (univ : Set C))
    {P : Z → C → Prop}
    (hd : DetectOn (gridZ.set ×ˢ univ) (fun i => ¬P i.1 i.2))
    (he : ∀ k, CartInt k → ∃ c, P k c) :
    ∃ f, LiftsOn f gridZ.set ∧ ∀ k, CartInt k → P k (f k) := by
  obtain ⟨c₀, _⟩ := he _ CartInt.zero
  obtain ⟨x, _⟩ := exists_reads c₀
  have : Nonempty R := ⟨@x ⟨0⟩⟩
  obtain ⟨g, hg⟩ := h.pick_closed hd
  have ex (k) (hk : CartInt k) :
      ∃ c, P k c ∧ ∀ ⦃x : Hy RZ⦄, Reads k x → Reads c (g (snapZ x)) := by
    obtain ⟨y, hy, ey⟩ := snapZ_reads hk
    obtain ⟨c, _, p, r⟩ := hg hk ((he k hk).imp fun _ => And.intro trivial) hy
    exact ⟨c, p, fun _ hx => r.congr ((ey hx).mono fun e => congrArg _ e.symm)⟩
  have : Nonempty C := ⟨c₀⟩
  choose! f p r using ex
  exact ⟨f, ⟨fun u => g (snapZ u), fun k => r k⟩, p⟩

theorem card : Nat.card (Cart.Index Z) = 5 := by
  change Nat.card (Unit ⊕ ((i : Fin 4) × Unit)) = _
  rw [Nat.card_eq_fintype_card]
  decide

def Small (x : Z) (b : K) : Prop := ∀ i, |Cart.coord x i| ≤ b

theorem Small.price {x : Z} {b : K} {p : ℝ} (h : Small x b) (hp : Price p b) :
    Price p x :=
  Cart.price_iff.mpr fun i => hp.of_abs_le ((h i).trans (le_abs_self _))

theorem Small.box {x : Z} {b : K} (h : Small x b) :
    Cart.LE (Cart.const (-b)) x ∧ Cart.LE x (Cart.const b) :=
  ⟨fun i => by rw [Cart.coord_const]; exact (abs_le.mp (h i)).1,
   fun i => by rw [Cart.coord_const]; exact (abs_le.mp (h i)).2⟩

theorem nearby (y : Z) : ∃ k, CartInt k ∧ Small (y - k) 1 := by
  refine ⟨Cart.coord.symm (fun i => (Cart.coord y i).floor), fun i => ?_, fun i => ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    exact .floor _
  · rw [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      abs_of_nonneg (sub_nonneg.mpr (K.floor_le _))]
    exact sub_le_iff_le_add'.mpr (K.lt_floor_add_one _).le

section

variable {A R : Type} [AddCommGroup A] [Prices A] [Arcs A]
  [Reps A R]

/-- Regular summands with a uniform bound on the size of the
summation region (radius of price `t`, centered at `y z`). -/
structure Family (f : Z → Z → A) (y : Z → Z) (t r p : ℝ) : Prop where
  lifts : LiftsOn (Function.uncurry f) (univ ×ˢ gridZ.set)
  center : Lifts y
  support (z k : Z) : CartInt k → f z k ≠ 0 → Price t (y z - k)
  uniform (k : Z) : CartInt k → UniformZ r (fun z => f z k)
  price (z k : Z) : CartInt k → Price p (f z k)

namespace Family

variable {f : Z → Z → A} {y : Z → Z} {t r p : ℝ} (h : Family f y t r p)

include h

theorem lifts_slice (z : Z) : LiftsOn (f z) gridZ.set :=
  h.lifts.comp (.pair (.const z) .id) (fun _ hk => ⟨trivial, hk⟩)

theorem bound {z : Z} {q : ℝ} (hy : Price q (y z)) (k : Z) (hk : CartInt k)
    (hn : f z k ≠ 0) :
    Price (min q t) k := by
  simpa only [sub_sub_cancel] using
    (hy.mono (min_le_left q t)).sub ((h.support z k hk hn).mono (min_le_right ..))

variable [IntegrationTheory]

theorem integrable (z : Z) : IntegrableZ (f z) gridZ :=
  let ⟨_, hy⟩ := exists_price (y z)
  (h.lifts_slice z).integrable_gridZ ⟨_, h.bound hy⟩

variable [Module K A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem uniform_sum [GenericTheory] :
    UniformZ r (fun z => integralZ gridZ (f z)) := by
  refine ⟨LiftsOn.of_price_comp h.center (fun q => ?_), fun z =>
    hol_integralZ (fun _ hk => (h.uniform _ hk).hol z) (fun _ _ => h.integrable _)⟩
  obtain ⟨s, hs⟩ := exists_lt (min q t)
  refine (LiftsOn.integralZ_finite
    (μ := gridBoxZ (Cart.const (-mon s)) (Cart.const (mon s)))
    (h.lifts.mono fun _ ha => ⟨trivial, ha.2.1⟩)).congr (fun z hz => Eq.symm
      (gridZ_eq_gridBoxZ (h.lifts_slice z) (fun k hk hn => ⟨hk, Small.box (fun i => ?_)⟩)))
  exact ((Cart.price_iff.mp (h.bound hz.2 _ hk hn) i).high hs).abs_lt_mon.le

theorem price_sum (ht : t ≤ 0) :
    Price (p + 5*t) (fun z => integralZ gridZ (f z)) := by
  intro z
  obtain ⟨i, hi, hi'⟩ := nearby (y z)
  beta_reduce
  rw [← gridZ_translate (h.integrable z) hi]
  have hp : Price t (y z - i) := hi'.price (Price.one.mono ht)
  have hs (k : Z) (hk : CartInt k) (hne : f z (k+i) ≠ 0) : Price t k := by
    have hq := h.support z _ (hk.add hi) hne
    rw [add_comm k, ← sub_sub] at hq
    simpa only [sub_sub_cancel] using hp.sub hq
  simpa only [min_eq_left ht, card, Nat.cast_ofNat] using price_gridZ
    ((h.lifts_slice z).comp (.add .id (.const i)) (fun _ hk => CartInt.add hk hi))
    (fun _ hk => h.price z _ (hk.add hi)) hs

end Family

end

/-! ## Grid bumps and weights -/

local instance : Fintype (Cart.Index Z) := Fintype.ofFinite _

open ZoomCalc.K (smoothTransition)

def bump (b : K) (x : Z) : K :=
  ∏ i, (smoothTransition (Cart.coord x i + b) *
        smoothTransition (-Cart.coord x i + b))

theorem bump_range (b : K) (x : Z) : bump b x ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => mul_nonneg (K.smoothTransition.nonneg _)
      (K.smoothTransition.nonneg _)),
    Finset.prod_le_one₀ (fun _ _ => mul_nonneg (K.smoothTransition.nonneg _)
      (K.smoothTransition.nonneg _))
      (fun _ _ => (mul_le_of_le_one_left
        (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans (K.smoothTransition.le_one _))⟩

theorem bump_one {b : K} {x : Z} (h : Small x (b - 1)) : bump b x = 1 := by
  refine Finset.prod_eq_one (fun i _ => ?_)
  have ha := abs_le.mp (h i)
  rw [K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem bump_support {b : K} {x : Z} (h : bump b x ≠ 0) : Small x b := by
  unfold bump at h
  have e {a : K} (hn : smoothTransition a ≠ 0) : 0 < a :=
    lt_of_not_ge (fun ha => hn (K.smoothTransition.zero_of_nonpos ha))
  intro i
  have hi := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
  exact abs_le.mpr ⟨(neg_le_iff_add_nonneg.mpr (e hi.1).le),
    by linarith only [e hi.2]⟩

theorem bump_uniform [ElemTheory] (b : K) : UniformZ 0 (bump b) := by
  unfold bump
  refine UniformZ.prod' (fun i _ => ?_)
  let L := (LinearMap.proj i).comp (Cart.coord (A := Z)).toLinearMap
  have u := UniformZ.smoothTransition.translate b
  exact UniformZ.mul'
    (u.pre_linear L (fun _ h => Cart.high_iff.mp h i))
    (u.pre_linear (-L) (fun _ h => (Cart.high_iff.mp h i).neg))

/-- Coordinates in grid units, for cell width exponent `a`. -/
def point (a : ℝ) (z : Z) : Z := mon (-a) • z

def hat (a : ℝ) (b : K) (z k : Z) : K :=
  bump b (point a z - k)

def mass (a : ℝ) (z : Z) : K :=
  integralZ gridZ (hat a 2 z)

def wt (a : ℝ) (z k : Z) : K :=
  (mass a z)⁻¹ * hat a 2 z k

theorem lifts_point (a : ℝ) : Lifts (point a) :=
  .smul (.const _) .id

theorem wt_cut {a : ℝ} {z k : Z} (hn : wt a z k ≠ 0) :
    hat a 3 z k = 1 := by
  refine bump_one ?_
  rw [show (3:K)-1 = 2 by norm_num]
  exact bump_support (mul_ne_zero_iff.mp hn).2

def dest (a : ℝ) (k : Z) : Z := mon a • k

theorem point_price_iff (a : ℝ) (z k : Z) (t : ℝ) :
    Price t (point a z - k) ↔ Price (a + t) (z - dest a k) := by
  constructor
  · intro h
    simpa only [dest, point, smul_sub, mon_neg a, smul_inv_smul₀ (mon_pos a).ne'] using
      (Price.mon a).smul h
  · intro h
    simpa only [point, dest, neg_add_cancel_left, smul_sub, mon_neg a,
      inv_smul_smul₀ (mon_pos a).ne'] using
      (Price.mon (-a)).smul h

theorem cut_loc {a : ℝ} {z k : Z} (hn : hat a 3 z k ≠ 0) :
    Price a (z - dest a k) := by
  simpa only [add_zero] using (point_price_iff a z k 0).mp
    ((bump_support hn).price (.ofNat _))

variable [ElemTheory]

theorem hat_uniform (a : ℝ) (b : K) (k : Z) :
    UniformZ a (fun z => hat a b z k) :=
  (bump_uniform b).comp (.sub' (.ksmul (.const _) .id) (.const _)) (fun _ _ h => by
    rw [mem_disc, sub_sub_sub_cancel_right, point, point, ← smul_sub]
    simpa only [neg_add_cancel] using (Price.mon (-a)).smul_high (mem_disc.mp h))

theorem hat_family (a : ℝ) : Family (hat a 2) (point a) 0 a 0 where
  lifts := ((LiftsOn.id.fst.post (lifts_point a)).sub LiftsOn.id.snd).post
    (bump_uniform 2).lifts
  center := lifts_point a
  support _ _ _ hn := (bump_support hn).price (.ofNat _)
  uniform _ _ := hat_uniform ..
  price _ _ _ := Price.one.of_le (bump_range ..).1 (bump_range ..).2

variable [IntegrationTheory]

theorem mass_price (a : ℝ) (z : Z) : ExactPrice 0 (mass a z) := by
  constructor
  · simpa only [mass, mul_zero, add_zero] using (hat_family a).price_sum le_rfl z
  · obtain ⟨k, hk, hi⟩ := nearby (point a z)
    have l := le_gridZ ((hat_family a).integrable z) (fun _ _ => (bump_range ..).1) hk
    have e : hat a 2 z k = 1 :=
      bump_one (by simpa only [show (2:K)-1 = 1 by norm_num] using hi)
    rw [e] at l
    exact ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact l.trans (le_abs_self _))

theorem wt_sum (a : ℝ) (z : Z) : integralZ gridZ (wt a z) = 1 :=
  (integralZ_const_mul ..).trans (inv_mul_cancel₀ (mass_price a z).ne_zero)

variable [GenericTheory] [ArcTheory]

theorem wt_family (a : ℝ) : Family (wt a) (point a) 0 a 0 := by
  have hf := hat_family a
  have hi := hf.uniform_sum.inv (mass_price a)
  exact
    { lifts := (LiftsOn.id.fst.post hi.lifts).mul hf.lifts
      center := hf.center
      support := fun _ _ hk hn => hf.support _ _ hk (mul_ne_zero_iff.mp hn).2
      uniform := fun _ hk => hi.mul' (hf.uniform _ hk)
      price := fun z _ hk => by
        simpa only [wt, neg_zero, add_zero] using
          (mass_price a z).inv.price.mul (hf.price _ _ hk) }

end Grid

/-! ## Closed constraints and integration -/

section

variable {A R : Type} [Reps A R] {U : Set A}

abbrev Closed (U : Set A) (P : A → Prop) := DetectOn U (fun a => ¬ P a)

namespace Closed

variable {P Q : A → Prop}

omit [Zoom] in
theorem both (hp : Closed U P) (hq : Closed U Q) :
    Closed U (fun a => P a ∧ Q a) :=
  (hp.or hq).congr (fun _ _ => not_and_or.symm)

omit [Zoom] in
theorem entails (hp : DetectOn U P) (hq : Closed U Q) :
    Closed U (fun a => P a → Q a) :=
  (hp.and hq).congr (fun _ _ => Classical.not_imp.symm)

theorem allZ {p : A → Z → Prop} (h : Closed (U ×ˢ univ) (Function.uncurry p)) :
    Closed U (fun a => ∀ z, p a z) :=
  h.exists_cart.congr (fun _ _ => not_forall.symm)

theorem le {f g : A → K} (hf : LiftsOn f U) (hg : LiftsOn g U) :
    Closed U (fun a => f a ≤ g a) :=
  (DetectOn.lt hg hf).congr (fun _ _ => not_le.symm)

end Closed

end

/-- Region for one overlap. -/
structure Gate where
  conn : Z → Conn
  apron : Z → K
  lamp : Z → K
  liftsConn : Lifts conn
  liftsApron : Lifts apron
  liftsLamp : Lifts lamp

namespace Gate

def Solves (G : Gate) (f : Z → K4) (x : Z → Mat) : Prop :=
  (∀ z, (x z).IsSymm) ∧ (∀ z, x z ≠ 0 → 0.5 ≤ G.apron z) ∧
    ∀ z, G.lamp z < 0.7 → divergence G.conn x z = f z

def tp : Mat →ₗ[K] Mat where
  toFun := Matrix.transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G : Gate} {r : ℝ}

section

variable {A R : Type} [Reps A R] {U : Set A} {x : A → Z → Mat} {f : A → Z → K4}

theorem closed [ArcTheory] [FilterTheory] [TransferTheory]
    (hx : LiftsOn (Function.uncurry x) (U ×ˢ univ))
    (hw : ∀ i ∈ U, ∀ z, Hol (x i) (disc r z))
    (hf : LiftsOn (Function.uncurry f) (U ×ˢ univ)) :
    Closed U (fun i => G.Solves (f i) (x i)) := by
  unfold Solves
  refine Closed.both (Closed.allZ (DetectOn.ne (hx.linear tp) hx)) (Closed.both
    (Closed.allZ (Closed.entails (DetectOn.ne hx (.const _))
      (Closed.le (.const _) (LiftsOn.id.snd.post G.liftsApron))))
    (Closed.allZ (Closed.entails
      (DetectOn.lt (LiftsOn.id.snd.post G.liftsLamp) (.const _))
      (DetectOn.ne ?_ hf))))
  refine LiftsOn.add (.sum (fun a _ => .linear ?_ _))
    (((LiftsOn.id.snd.post G.liftsConn).pair hx).post
      (((UniformZ.id (w := r)).fst.bilinear UniformZ.id.snd act).lifts))
  exact LiftsOn.difZ_family
    (hx.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd)
      (fun _ h => ⟨h.1.1, trivial⟩))
    (fun _ h => hw _ h.1 _) LiftsOn.id.snd (.const _)

end

theorem solves_zero : G.Solves 0 0 := by
  refine ⟨fun _ => Matrix.isSymm_zero, fun _ h => False.elim (h rfl), fun z _ => ?_⟩
  change divergence G.conn (fun _ => 0) z = 0
  simp only [divergence, d, difZ_const, map_zero, Finset.sum_const_zero, add_zero]

theorem solves_integral [IntegrationTheory]
    {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Local] [μ.Exhaust]
    {f : I → Z → K4} {x : I → Z → Mat}
    (hs : ∀ i ∈ μ.set, G.Solves (f i) (x i))
    (hw : ∀ i ∈ μ.set, UniformZ r (x i))
    (hi : ∀ z, IntegrableZ (fun i => x i z) μ) :
    G.Solves (fun z => ∫ᶻ i, f i z ∂μ) (fun z => ∫ᶻ i, x i z ∂μ) := by
  refine ⟨fun z => ?_, fun z hn => ?_, fun z hz => ?_⟩
  · exact (map_integralZ _ _ tp).trans (integralZ_congr' (fun i h => (hs i h).1 z))
  · by_contra h
    exact hn ((integralZ_congr' (fun i hi => of_not_not <|
      fun ne => h ((hs i hi).2.1 z ne))).trans (integralZ_zero μ))
  · have e (a : Coord) : d a (fun y => ∫ᶻ i, x i y ∂μ) z = ∫ᶻ i, d a (x i) z ∂μ :=
      (hasDifZ_integralZ_hol (fun i h => (hw i h).hol z)
        (fun y _ => hi y) (.disc ..) _).difZ
    simp only [divergence, e, map_integralZ]
    rw [← integralZ_sum, ← integralZ_add]
    exact integralZ_congr' (fun i h => (hs i h).2.2 z hz)

end Gate

/-! ## Solving for a load on an overlap -/

namespace Gate

open ZoomCalc.Cart (size)
open Transport (Path time)

structure Clear (G : Gate) (r : ℝ) (z : Z) (γ : Path) : Prop where
  support (t : K) : t ∈ time → ∀ y, Price r (y - (z + γ.s t)) →
    0.5 ≤ G.apron y
  term (y : Z) : Price r (y - (z + γ.s 1)) → 0.7 ≤ G.lamp y
  tame : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ time, ∀ y, Price r (y - (z + γ.s t)) →
    ∃ M, 1 ≤ M ∧ Bound (G.conn y) M ∧ (∀ a, Bound (d a G.conn y) M) ∧
      M * size (γ.u t) ≤ K.real C

structure Load (G : Gate) (r p : ℝ) (f : Z → K4) : Prop where
  pos : 0 < r
  uniform : UniformZ r f
  price : Price p f
  conn : UniformZ r G.conn
  paths (z : Z) : f z ≠ 0 → ∃ γ, G.Clear r z γ

def piece (r : ℝ) (f : Z → K4) (k : Z) (z : Z) : K4 :=
  Grid.wt r z k • f z

variable {G : Gate} {r p : ℝ} {f : Z → K4} {k z : Z}

theorem piece_one (h : piece r f k z ≠ 0) : Grid.hat r 3 z k = 1 :=
  Grid.wt_cut (left_ne_zero_of_smul h)

theorem piece_loc (h : piece r f k z ≠ 0) : Price r (z - Grid.dest r k) :=
  Grid.cut_loc ((piece_one h).trans_ne one_ne_zero)

variable [IntegrationTheory] [GenericTheory]

theorem shift_price (γ : Path) {t : K} (ht : t ∈ time) : Price 0 (γ.s t) := by
  have hs : uIcc 0 t ⊆ time := Transport.time_ord.uIcc_subset Transport.time_zero ht
  have hu := (LiftsOn.const (0 : K)).pair (γ.velocity.mono hs)
  have hd := integralZ_eq_sub (γ.lifts.mono hs) hu (fun v hv => γ.dif v (by
    rw [uIoo_of_le ht.1] at hv
    exact ⟨hv.1, hv.2.trans_le ht.2⟩))
  have pm : Price 0 (boxZ 0 t).mass := by
    rw [boxZ_mass, Cart.content_k, sub_zero]
    exact Price.one.of_le ht.1 ht.2
  rw [γ.init, sub_zero] at hd
  rw [← boxZ_set_k] at hs hu
  rw [← hd]
  exact (price_integralZ_finite (q := 0) pm hu (fun v hv =>
    (show Price 0 ((0 : K), γ.u v) from ⟨.zero, γ.price v (hs hv)⟩))).mono (by rw [zero_add])

variable [ElemTheory] [ArcTheory]

def NearCell (r : ℝ) (k : Z) (x : Z → Mat) : Prop :=
  ∀ z, x z ≠ 0 → Price 0 (z - Grid.dest r k)

namespace Load

theorem task (h : G.Load r p f) (hk : CartInt k) (hz : piece r f k z ≠ 0)
    {γ : Path} (hc : G.Clear r z γ) :
    Prolong.Task r p γ G.conn (piece r f k) (fun y => Grid.hat r 3 y k) := by
  have hw := Grid.wt_family r
  refine ⟨h.conn, (hw.uniform _ hk).ksmul h.uniform, fun y =>
    ((hw.price y k hk).smul (h.price y)).mono (by rw [zero_add]), Grid.hat_uniform ..,
    fun _ => Grid.bump_range .., fun _ => piece_one, ?_⟩
  obtain ⟨C, hC, h'⟩ := hc.tame
  refine ⟨C, hC, fun t ht y hn => h' t ht _ ?_⟩
  rw [add_sub_add_right_eq_sub]
  simpa only [sub_sub_sub_cancel_right] using (Grid.cut_loc hn).sub (piece_loc hz)

variable [FilterTheory] [TransferTheory] [SolveTheory]

open scoped FastAdd

theorem solve_piece (h : G.Load r p f) (hk : CartInt k) :
    ∃ x, UniformZ r x ∧ Price (p-r) x ∧ G.Solves (piece r f k) x ∧ NearCell r k x := by
  by_cases hv : ∀ z, piece r f k z = 0
  · rw [show piece r f k = 0 from funext hv]
    exact ⟨0, .const 0, fun _ => .zero, solves_zero, fun _ hn => False.elim (hn rfl)⟩
  obtain ⟨z, hz⟩ := not_forall.mp hv
  obtain ⟨γ, hc⟩ := h.paths z (right_ne_zero_of_smul hz)
  obtain ⟨x, u, s, px, sp, eq⟩ := (h.task hk hz hc).transport
  have reach (y : Z) (t : K) {v} (hv : v ∈ disc r y) (hn : piece r f k (v - γ.s t) ≠ 0) :
      Price r (y - (z + γ.s t)) :=
    (show y - (z + γ.s t) =
      (v - γ.s t - Grid.dest r k) - (z - Grid.dest r k) - (v - y) by abel) ▸
        (((piece_loc hn).sub (piece_loc hz)).sub (mem_disc.mp hv).price)
  have near (y : Z) (hy : x y ≠ 0) : ∃ t ∈ time, Price r (y - (z + γ.s t)) := by
    by_contra! he
    apply hy
    refine sp y ?_
    filter_upwards [disc_mem_nhdsZ r] with v hv t ht
    exact of_not_not fun hn => he t ht (reach y t hv hn)
  refine ⟨x, u, px, ⟨s, fun y hy => ?_, fun y hy => eq y ?_⟩, fun y hy => ?_⟩
  · obtain ⟨t, ht, l⟩ := near y hy
    exact hc.support t ht y l
  · filter_upwards [disc_mem_nhdsZ r] with v hv
    exact of_not_not fun hn => hy.not_ge (hc.term y (reach y 1 hv hn))
  · obtain ⟨t, ht, l⟩ := near y hy
    rw [show y - Grid.dest r k = (y - (z + γ.s t) + (z - Grid.dest r k)) + γ.s t by abel]
    exact ((l.add (piece_loc hz)).mono h.pos.le).add (shift_price γ ht)

theorem family (h : G.Load r p f) {r' : ℝ} (hr : r < r') :
    ∃ x : Z → Z → Mat,
      Grid.Family x (Grid.point r) (-r) r' (p-2*r) ∧
      ∀ k, CartInt k → G.Solves (piece r f k) (fun z => x z k) := by
  obtain ⟨C, R, _, ⟨codec⟩⟩ := exists_fieldCodec Z Mat hr
    (show p-2*r < p-r by linarith only [h.pos])
  let P (k : Z) (c : C) :=
    G.Solves (piece r f k) (codec.eval c) ∧ NearCell r k (codec.eval c)
  have hx : LiftsOn (fun i : (Z × C) × Z => codec.eval i.1.2 i.2)
      ((gridZ.set ×ˢ univ) ×ˢ univ) :=
    (LiftsOn.id.fst.snd.pair LiftsOn.id.snd).post codec.lifts
  have hp : Closed (gridZ.set ×ˢ univ) (fun i => P i.1 i.2) :=
    Closed.both
      (closed hx (fun _ _ => codec.hol _) <|
        ((Grid.wt_family r).lifts.comp (LiftsOn.id.snd.pair LiftsOn.id.fst.fst)
          (fun _ h => ⟨trivial, h.1.1⟩)).smul (LiftsOn.id.snd.post h.uniform.lifts))
      (Closed.allZ <| Closed.entails (DetectOn.ne hx (.const _))
        (DetectOn.not_price (LiftsOn.id.snd.sub
          (.smul (.const _) LiftsOn.id.fst.fst)) _))
  have he (k) (hk : CartInt k) : ∃ c, P k c := by
    obtain ⟨x, u, px, h'⟩ := h.solve_piece hk
    obtain ⟨c, rfl⟩ := codec.encode u.lifts u.hol px
    exact ⟨c, h'⟩
  obtain ⟨c, l, g⟩ := Grid.select codec.compact hp he
  exact ⟨fun z k => codec.eval (c k) z, {
    lifts := ((l.comp LiftsOn.id.snd (fun _ h => h.2)).pair LiftsOn.id.fst).post codec.lifts
    center := Grid.lifts_point r
    support := fun z k hk hn => (Grid.point_price_iff ..).mpr
      (by rw [add_neg_cancel]; exact (g k hk).2 z hn)
    uniform := fun k _ =>
      ⟨((LiftsOn.const (c k)).pair .id).post codec.lifts, codec.hol _⟩
    price := fun _ _ _ => codec.price _ _
  }, fun k hk => (g k hk).1⟩

theorem solve (h : G.Load r p f) {r' : ℝ} (hr : r < r') :
    ∃ x, UniformZ r' x ∧ Price (p-7*r) x ∧ G.Solves f x := by
  obtain ⟨x, hx, hs⟩ := h.family hr
  refine ⟨_, hx.uniform_sum, (hx.price_sum (neg_nonpos.mpr h.pos.le)).mono
    (le_of_eq (by ring)), ?_⟩
  have e : (fun z => ∫ᶻ k, piece r f k z ∂gridZ) = f := by
    funext z
    rw [show (fun k => piece r f k z) = (fun k => Grid.wt r z k • f z) from rfl,
      integralZ_smul_const, Grid.wt_sum, one_smul]
  exact e ▸ solves_integral hs hx.uniform hx.integrable

end Load
end Gate

/-! ## Transit supplies clear paths -/

variable [ArcTheory]

section

variable {g x : Z → Mat} {r s : ℝ}

theorem dm (hg : UniformZ r g) (v : K) (y : K4) :
    EE.Spot.dm (freeze g v) y = dg g (v,y) := by
  funext a
  have hd : HasDifZ (freeze g v) y (Pi.single a 1) (dg g (v,y) a) :=
    ((hg.holAt (v,y)).hasDifZ (axis a)).congr_line
      (Filter.Eventually.of_forall fun t => by
        change _ = g (_, _)
        simp [Prod.smul_mk, axis])
  exact Matrix.ext fun i j => (hd.entryZ i j).difZ

theorem div_eq (hg : UniformZ r g) (hx : UniformZ s x) :
    div g x = divergence (gamma g) x := by
  funext z i
  rw [div, EE.Spot.divDen, EE.Spot.christ, dm hg, dm hx, divergence, Pi.add_apply,
    Finset.sum_apply]
  rfl

variable [FilterTheory] [TransferTheory]

theorem burden_eq (hg : UniformZ r g) (z : Z) : burden g z = strain g z := by
  have hd : EE.Spot.ddm (freeze g z.1) z.2 = ddg g z := by
    funext i j
    simp only [EE.Spot.ddm, dm hg]
    exact congrFun (dm (uniform_d hg j) z.1 z.2) i
  rw [burden, dm hg, hd]
  rfl

end

namespace Problem

variable [FilterTheory] [TransferTheory]

variable {I : Type} {P : Problem I} {badge apron : I → Z → K} {lamp : Z → K}

theorem Healthy.conn (h : P.Healthy) : UniformZ (12 * (1e3 * P.b)) (gamma P.nom) :=
  Metric.uniform_gamma h.uniform (by have := h.pos; positivity) h.price h.det h.inv

def gate (h : P.Healthy) (t : P.Transit badge apron lamp) (i j : I) : Gate where
  conn := gamma P.nom
  apron z := min (apron i z) (apron j z)
  lamp := lamp
  liftsConn := h.conn.lifts
  liftsApron := (t.liftsApron i).min (t.liftsApron j)
  liftsLamp := t.liftsLamp

def Hot (P : Problem I) (badge : I → Z → K) (i j : I) (z : Z) : Prop :=
  z ∈ P.demand ∧ ∀ y ∈ disc (1e4 * P.b) z, 0.5 ≤ badge i y ∧ 0.5 ≤ badge j y

open ZoomCalc.Cart (size)

variable [GenericTheory]

theorem clear (h : P.Healthy) (t : P.Transit badge apron lamp)
    {i j : I} (ne : i ≠ j) {z : Z} (hz : P.Hot badge i j z)
    {r : ℝ} (hr : 1e5 * P.b < r) :
    ∃ γ, (gate h t i j).Clear r z γ := by
  obtain ⟨C, hc⟩ := t.paths
  obtain ⟨g, u, h0, lg, lu, d, mid, term⟩ := hc z hz.1 i j ne hz.2
  simp only [burden_eq h.uniform] at mid
  have price (v) (hv : v ∈ Icc (0 : K) 1) : Price 0 (u v) := by
    have hi := (mid v hv _ mem_disc_self).2.2
    exact Cart.price_size.mp ((Price.real C).of_le (Cart.size_nonneg _)
      ((le_mul_of_one_le_right (Cart.size_nonneg _)
        (one_le_pow₀ (Metric.strain_one ..))).trans hi))
  let γ : Transport.Path := {
    s := fun v => (z.1, g v) - z
    u := u
    init := by rw [h0, Prod.mk.eta, sub_self]
    lifts := ((LiftsOn.const _).pair lg).sub (.const _)
    velocity := lu
    dif := fun v hv =>
      (((HasDifZ.const _).pair (d v hv)).sub (.const z)).congr_value (sub_zero _)
    price := price
  }
  have move {y v} (hy : Price r (y - (z + γ.s v))) :
      y ∈ disc (1e5*P.b) (z.1, g v) := by
    change Price _ (_ - (_ + (_ - _))) at hy
    rw [add_sub_cancel] at hy
    exact hy.high hr
  refine ⟨γ, fun v hv y hy => ?_, fun y hy => (term y (move hy)).trans' (by norm_num),
    102 * max 0 C, by positivity, fun v hv y hy => ?_⟩
  · obtain ⟨hi, hj, _⟩ := mid v hv y (move hy)
    exact (le_min hi hj).trans' (by norm_num)
  · have hi := (mid v hv y (move hy)).2.2
    obtain ⟨h1, h2, h3⟩ := Metric.bound_gamma (h.uniform.holAt y) (h.det y)
    refine ⟨_, h1, h2, h3, ?_⟩
    rw [map_mul, map_ofNat, mul_assoc, mul_comm (_^_)]
    exact mul_le_mul_of_nonneg_left
      (hi.trans (K.real_strictMono.monotone (le_max_right ..))) (by norm_num)

end Problem

end Cover
end

section
namespace Cover

open ZoomCalc Set
open Rotate (Iso)
open scoped Matrix

variable [Zoom]

abbrev Deck := K × K × K

namespace Deck

def iso (e : Deck) := Iso.az e.2.1 e.2.2

def pos (e : Deck) (z : Z) : Z := (z.1 + e.1, e.iso.pos z.2)

def mat (e : Deck) : Mat →ₗ[K] Mat where
  toFun x := e.iso.mᵀ * x * e.iso.m
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [mul_smul_comm, smul_mul_assoc]; rfl

def pullM (e : Deck) (x : Z → Mat) (z : Z) : Mat :=
  mat e (x (pos e z))

theorem pull_zero (x : Z → Mat) : pullM 0 x = x := by
  funext z
  simp [pullM, pos, mat, iso]

theorem pull_add (e d : Deck) (x : Z → Mat) :
    pullM (e+d) x = pullM e (pullM d x) := by
  funext z
  have h : iso (e+d) = e.iso.trans d.iso := Iso.az_add ..
  have hz : pos (e+d) z = pos d (pos e z) :=
    Prod.ext (add_assoc ..).symm (by simp only [pos, h, Iso.pos_trans])
  rw [pullM, hz, pullM, pullM]
  simp only [mat, LinearMap.coe_mk, AddHom.coe_mk, h, Iso.m_trans,
    Matrix.transpose_mul, mul_assoc]

theorem pull_comm (e d : Deck) (x : Z → Mat) :
    pullM e (pullM d x) = pullM d (pullM e x) := by
  rw [← pull_add, ← pull_add, add_comm]

variable {p : ℝ}

theorem price_m (e : Deck) : Price 0 e.iso.m := by
  intro i j
  rw [iso, Iso.m_az, Iso.azMat, Matrix.of_apply]
  split
  · exact .one
  · exact .one
  · exact .cos _
  · exact .cos _
  · exact .sin _
  · exact (Price.sin _).neg
  · exact .zero

theorem price_pull {x : Z → Mat} (hx : Price p x) (e : Deck) :
    Price p (pullM e x) := by
  intro z
  have h := ((price_m e).transposeZ.matMul (hx (pos e z))).matMul (price_m e)
  rw [zero_add, add_zero] at h
  exact h

theorem price_pos {z y : Z} (h : Price p (z - y)) (e : Deck) :
    Price p (pos e z - pos e y) := by
  constructor
  · simpa only [Prod.fst_sub, pos, add_sub_add_right_eq_sub] using h.1
  · simpa only [Prod.snd_sub, pos, Iso.pos, add_sub_add_right_eq_sub, zero_add,
      Matrix.mulVec_sub] using (price_m e).mulVec h.2

theorem maps (p : ℝ) (z : Z) (e : Deck) : MapsTo (pos e) (disc p z) (disc p (pos e z)) := by
  intro y hy
  obtain ⟨q, hq, h⟩ := mem_disc.mp hy
  exact (price_pos h e).high hq

theorem uniform_pos (p : ℝ) (e : Deck) : UniformZ p (pos e) :=
  .pair (UniformZ.id.fst.add' (.const _))
    (.add' (.mulVec (.const _) UniformZ.id.snd) (.const _))

theorem uniform_pull {x : Z → Mat} (hx : UniformZ p x) (e : Deck) :
    UniformZ p (pullM e x) :=
  (hx.comp (uniform_pos ..) (fun _ => maps ..)).linear' e.mat

section

theorem lifts_m : Lifts (fun e : Deck => e.iso.m) := by
  refine LiftsOn.matrix (fun i j => ?_)
  simp only [iso, Iso.m_az, Iso.azMat, Matrix.of_apply]
  split
  · exact .const _
  · exact .const _
  · exact LiftsOn.id.snd.snd.cos
  · exact LiftsOn.id.snd.snd.cos
  · exact LiftsOn.id.snd.snd.sin
  · exact LiftsOn.id.snd.snd.sin.neg
  · exact .const _

theorem lifts_a : Lifts (fun e : Deck => e.iso.a) := by
  refine LiftsOn.pi (fun i => ?_)
  fin_cases i
  · exact LiftsOn.id.snd.fst
  all_goals exact .const 0

variable {I R : Type} [Reps I R] {U : Set I} {e : I → Deck} {z : I → Z}

theorem lifts_pos (he : LiftsOn e U) (hz : LiftsOn z U) :
    LiftsOn (fun i => pos (e i) (z i)) U :=
  .pair (hz.fst.add he.fst) (((he.post lifts_m).mulVec hz.snd).add (he.post lifts_a))

theorem lifts_pull {x : Z → Mat} (hx : Lifts x)
    (he : LiftsOn e U) (hz : LiftsOn z U) :
    LiftsOn (fun i => pullM (e i) x (z i)) U :=
  have m := he.post lifts_m
  ((m.linear Gate.tp).matMul ((lifts_pos he hz).post hx)).matMul m

end

variable [IntegrationTheory]

theorem mul_period {x : Z → Mat} (hx : Lifts x) {e : Deck}
    (hp : pullM e x = x) {n : K} (hn : IntK n) :
    pullM (n • e) x = x := by
  funext z
  let F (t : K) := pullM (t • e) x z
  have tel {a b : K} (ha : IntK a) (hb : IntK b) (h : a ≤ b) : F b = F a := by
    apply sub_eq_zero.mp
    rw [← gridBoxZ_telescope ha hb h (lifts_pull hx (.smul .id (.const e)) (.const z))]
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    intro t _
    rw [add_smul, one_smul, pull_add, hp, sub_self]
  have h : F n = F 0 := (le_total 0 n).elim (tel .zero hn) (fun h => (tel hn .zero h).symm)
  simpa only [F, zero_smul, pull_zero] using h

end Deck

/-! ## Approximate symmetry by averaging -/

namespace Period

open Deck

def box (n : K) := gridBoxZ 0 (n-1)

variable [IntegrationTheory]

local instance (n : K) : (box n).Finite := by unfold box; infer_instance

theorem mass {n : K} (hi : IntK n) (hn : 0 < n) : (box n).mass = n := by
  simpa only [add_sub_cancel_left, box, MeasureZ.mass, sub_zero] using
    gridBoxZ_telescope .zero hi hn.le (f := fun i => i) .id

def av (n : K) (e : Deck) (x : Z → Mat) (z : Z) : Mat :=
  n⁻¹ • ∫ᶻ i, pullM (i • e) x z ∂(box n)

variable {x : Z → Mat} {n : K} {r a p : ℝ}

section
omit [IntegrationTheory]

theorem av_sub (n : K) (e : Deck) (x y : Z → Mat) :
    av n e (x - y) = av n e x - av n e y := by
  funext z
  simp only [av, pullM, Pi.sub_apply, map_sub, integralZ_sub, smul_sub]

theorem pull_av (n : K) (d e : Deck) (x : Z → Mat) :
    pullM d (av n e x) = av n e (pullM d x) := by
  funext z
  rw [pullM, av, av, map_smul, map_integralZ]
  exact congrArg _ (integralZ_congr' fun i _ => congrFun (pull_comm ..) z)

theorem lifts_line (h : Lifts x) (e : Deck) (z : Z) : Lifts (fun i : K => pullM (i • e) x z) :=
  lifts_pull h (.smul .id (.const e)) (.const z)

end

theorem diff (hi : IntK n) (hn : 0 < n)
    (h : Lifts x) (e : Deck) (z : Z) :
    (pullM e (av n e x) - av n e x) z =
      n⁻¹ • (pullM (n • e) x z - x z) := by
  rw [pull_av, ← av_sub, av]
  congr 1
  have ht := gridBoxZ_telescope .zero hi hn.le ((lifts_line h e z).restrict _)
  rw [zero_smul, pull_zero] at ht
  refine (integralZ_congr' ?_).trans ht
  intro i _
  rw [add_smul, one_smul, pull_add]
  exact map_sub ..

theorem int_line (h : Lifts x) (n : K) (e : Deck) (z : Z) :
    IntegrableZ (fun i => pullM (i • e) x z) (box n) :=
  ((lifts_line h e z).restrict _).integrableZ

variable [GenericTheory]

theorem uniform_total (h : UniformZ r x) (n : K) (e : Deck) :
    UniformZ r (fun z => ∫ᶻ i, pullM (i • e) x z ∂(box n)) where
  lifts := LiftsOn.integralZ_finite
    (lifts_pull h.lifts (.smul LiftsOn.id.snd (.const e)) LiftsOn.id.fst)
  hol z := hol_integralZ (fun _ _ => (uniform_pull h _).hol z)
    (fun _ _ => int_line h.lifts ..)

theorem price (h : Lifts x) (hx : Price p x)
    (hi : IntK n) (hn : 0 < n) (ha : ExactPrice a n) (e : Deck) :
    Price p (av n e x) := by
  intro z
  have hm : Price a (box n).mass := by rw [mass hi hn]; exact ha.price
  exact (ha.inv.price.smul (price_integralZ_finite hm (int_line h n e z).lifts
    (fun _ _ => price_pull hx _ z))).mono (by rw [neg_add_cancel_left])

end Period

namespace Gate

open Period Deck

variable [ArcTheory] {G : Gate} {f : Z → K4} {x : Z → Mat} {r : ℝ}

theorem Solves.smul (h : G.Solves f x) (hx : UniformZ r x) (c : K) :
    G.Solves (fun z => c • f z) (fun z => c • x z) := by
  refine ⟨fun z => (h.1 z).smul _, fun z hz => h.2.1 z (right_ne_zero_of_smul hz),
    fun z hz => ?_⟩
  have hd (a) : d a (fun z => c • x z) z = c • d a x z :=
    (((hx.holAt z).hasDifZ _).const_smul c).difZ
  beta_reduce
  rw [← h.2.2 z hz]
  simp only [divergence, hd, map_smul, ← Finset.smul_sum, smul_add]

variable [IntegrationTheory] [GenericTheory]

theorem solves_av {n : K} {e : Deck} (hi : IntK n) (hn : 0 < n)
    (hx : UniformZ r x)
    (h : ∀ t : K, IntK t → G.Solves f (pullM (t • e) x)) :
    G.Solves f (av n e x) := by
  have : (Period.box n).Finite := by unfold Period.box; infer_instance
  have hs := solves_integral (μ := box n)
    (fun i hi => h i (cartInt_k.mp hi.1)) (fun _ _ => uniform_pull hx _)
    (int_line hx.lifts n e)
  unfold av
  simpa only [integralZ_const, mass hi hn, inv_smul_smul₀ hn.ne'] using
    hs.smul (uniform_total hx n e) n⁻¹

def stable (G : Gate) (f : Z → K4) (r : ℝ) (L : List Deck) : Prop :=
  ∀ e ∈ L, ∀ t : K, IntK t → ∀ x, UniformZ r x → G.Solves f x → G.Solves f (pullM (t • e) x)

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem huge {a : ℝ} (ha : a < 0) :
    ∃ n : K, IntK n ∧ 0 < n ∧ ExactPrice a n := by
  obtain ⟨n, hi, hn⟩ := IntK.exists_nearest (mon a)
  have he := (Price.one.of_abs_le ((hn.trans (one_half_lt_one ..).le).trans
    (le_abs_self _))).high ha
  refine ⟨n, hi, (sub_lt_self_iff _).mp ((le_abs_self _).trans_lt he.abs_lt_mon), ?_⟩
  simpa only [sub_sub_cancel] using (ExactPrice.mon a).sub he

theorem approx {p : ℝ} (hx : UniformZ r x) (hp : Price p x) (hs : G.Solves f x)
    (q : ℝ) (L : List Deck) (hL : G.stable f r L) :
    ∃ y, UniformZ r y ∧ Price p y ∧ G.Solves f y ∧
      ∀ e ∈ L, Price q (pullM e y - y) := by
  induction L with
  | nil => exact ⟨x, hx, hp, hs, by simp⟩
  | cons e L ih =>
    obtain ⟨y, hy, py, sy, good⟩ := ih (fun d hd => hL d (List.mem_cons_of_mem _ hd))
    obtain ⟨a, ha⟩ := exists_lt (min 0 (p-q))
    obtain ⟨ha, haq⟩ := lt_min_iff.mp ha
    obtain ⟨n, hi, hn, pn⟩ := huge ha
    refine ⟨av n e y, .ksmul (.const _) (uniform_total hy n e),
      Period.price hy.lifts py hi hn pn e, solves_av hi hn hy
        (fun t ht => hL e List.mem_cons_self t ht y hy sy), ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · intro z
      rw [Period.diff hi hn hy.lifts]
      exact (pn.inv.price.smul ((price_pull py _ z).sub (py z))).mono
        (by linarith only [haq])
    · rw [pull_av, ← av_sub]
      exact Period.price ((uniform_pull hy d).sub' hy).lifts (good d hd) hi hn pn e

omit [Zoom] [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem closed_list {A R E : Type} [Reps A R] {U : Set A} {P : E → A → Prop}
    (h : ∀ e, Closed U (P e)) (L : List E) :
    Closed U (fun x => ∀ e ∈ L, P e x) := by
  induction L with
  | nil =>
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
    exact DetectOn.const _
  | cons e L ih =>
    simp only [List.mem_cons, forall_eq_or_imp]
    exact Closed.both (h e) ih

theorem exact_symmetry [FilterTheory] [TransferTheory]
    {p r' p' : ℝ} (hx : UniformZ r x) (hp : Price p x) (hs : G.Solves f x) (hf : Lifts f)
    (L : List Deck) (hL : G.stable f r L)
    (hr : r < r') (hcost : p' < p) :
    ∃ y, UniformZ r' y ∧ Price p' y ∧ G.Solves f y ∧
      ∀ e ∈ L, ∀ n : K, IntK n → pullM (n • e) y = y := by
  obtain ⟨C, R, _, ⟨codec⟩⟩ := exists_fieldCodec Z Mat hr hcost
  let P (n : ℕ) (c : C) :=
    G.Solves f (codec.eval c) ∧ ∀ e ∈ L, Price n (pullM e (codec.eval c) - codec.eval c)
  have hc (n : ℕ) : Closed univ (P n) := by
    unfold P
    refine Closed.both (closed (codec.lifts.restrict _) (fun _ _ => codec.hol _)
      (LiftsOn.id.snd.post hf)) (closed_list ?_ L)
    intro e
    change Closed _ (fun c => ∀ z, Price (n : ℝ) (pullM e (codec.eval c) z - codec.eval c z))
    exact Closed.allZ (DetectOn.not_price
      ((((LiftsOn.id.fst.pair (lifts_pos (.const e) LiftsOn.id.snd)).post codec.lifts).linear
        e.mat).sub (codec.lifts.restrict _)) _)
  have hfin (F : Finset ℕ) : ∃ c ∈ univ, ∀ n ∈ F, P n c := by
    obtain ⟨y, hy, py, sy, dy⟩ := approx hx hp hs (F.sup id : ℕ) L hL
    obtain ⟨c, rfl⟩ := codec.encode hy.lifts hy.hol py
    exact ⟨c, trivial, fun _ hn => ⟨sy, fun e he =>
      (dy e he).mono (Nat.cast_le.mpr (Finset.le_sup (f := id) hn))⟩⟩
  obtain ⟨c, _, h⟩ := codec.compact.countable_inter hc hfin
  have hl : Lifts (codec.eval c) := ((LiftsOn.const c).pair .id).post codec.lifts
  refine ⟨_, ⟨hl, codec.hol _⟩, codec.price _, (h 0).1, fun e he _ hn =>
    mul_period hl (eq_of_price fun q => ?_) hn⟩
  obtain ⟨n, hn⟩ := exists_nat_gt q
  exact ((h n).2 e he).mono hn.le

end Gate

/-! ## Generators -/

namespace Problem

open Deck

variable {I : Type}

def Legal (P : Problem I) (e : Deck) : Prop :=
  ∀ v, P.lattice.Jump v (v + e.1) e.2.1 e.2.2

variable {P : Problem I} {x : Z → Mat} {e : Deck}

theorem legal_of_jump {v w t a : K} (h : P.lattice.Jump v w t a) :
    P.Legal (w-v,t,a) :=
  fun _ => ⟨by rw [add_sub_cancel_left]; exact h.round, h.axial⟩

theorem Per.same {f : Z → K} (h : P.Per f) (he : P.Legal e) (z : Z) :
    f (pos e z) = f z :=
  h (he _) _

theorem PerM.fixed (h : P.PerM x) (he : P.Legal e) : pullM e x = x := by
  funext z
  have h0 : x (pos e z) = e.iso.m * x z * e.iso.mᵀ := h (he _) _
  change e.iso.mᵀ * _ * _ = _
  rw [h0, ← mul_assoc, ← mul_assoc, e.iso.orth, one_mul, mul_assoc, e.iso.orth, mul_one]

theorem per_of_fixed (h : ∀ e, P.Legal e → pullM e x = x) : P.PerM x := by
  intro v w t a hw y
  let e : Deck := (w-v,t,a)
  have hz : pos e (v,y) = (w, e.iso.pos y) := Prod.ext (add_sub_cancel ..) rfl
  change x (w, e.iso.pos y) = e.iso.m * _ * e.iso.mᵀ
  rw [← congrFun (h e (legal_of_jump hw)) (v,y), ← hz]
  change _ = e.iso.m * (e.iso.mᵀ * x _ * e.iso.m) * e.iso.mᵀ
  rw [← mul_assoc, ← mul_assoc, e.iso.orth', one_mul, mul_assoc, e.iso.orth', mul_one]

namespace Healthy

local notation "τ" => (2 * K.pi)

/-- Spectator generator. -/
def V : Deck := (τ, 0, 0)

/-- Screw time generator. -/
def T (l : Credit.Lattice) : Deck := (-(l.slow * (τ/l.f)), τ/l.f, 0)

/-- Axial generator. -/
def A (l : Credit.Lattice) : Deck := (0, 0, τ/l.mz)

def gens (P : Problem I) : List Deck := [V, T P.lattice, A P.lattice]

variable (h : P.Healthy)

include h

theorem basis {a b c : K} (ha : IntK a) (hb : IntK b) (hc : IntK c) :
    P.Legal (a • V + b • T P.lattice + c • A P.lattice) := by
  let d := a • V + b • T P.lattice + c • A P.lattice
  have pi : τ ≠ 0 := mul_ne_zero two_ne_zero K.pi_ne_zero
  have e1 (v : K) : (v + d.1 - v + P.lattice.slow * d.2.1) / τ = a := by
    rw [div_eq_iff pi]
    simp only [d, V, T, A, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have e2 : P.lattice.f * d.2.1 / τ = b := by
    rw [div_eq_iff pi]
    simp [d, V, T, A]
    field_simp [h.f]
  have e3 : P.lattice.mz * d.2.2 / τ = c := by
    rw [div_eq_iff pi]
    simp [d, V, T, A]
    field_simp [h.mz]
  change P.Legal d
  intro v
  exact ⟨⟨by rw [e2]; exact hb, by rw [e1]; exact ha⟩, by rw [e3]; exact hc⟩

theorem legal (he : e ∈ gens P) {n : K} (hn : IntK n) :
    P.Legal (n • e) := by
  simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl
  · simpa using h.basis hn .zero .zero
  · simpa using h.basis .zero hn .zero
  · simpa using h.basis .zero .zero hn

theorem periodic (hg : ∀ e ∈ gens P, ∀ n : K, IntK n → pullM (n • e) x = x) :
    P.PerM x := by
  refine per_of_fixed (fun e he => ?_)
  obtain ⟨⟨hb, ha⟩, hc⟩ := he 0
  rw [zero_add, sub_zero] at ha
  have move : e = ((e.1 + P.lattice.slow * e.2.1)/τ) • V +
      ((P.lattice.f * e.2.1)/τ) • T P.lattice + ((P.lattice.mz * e.2.2)/τ) • A P.lattice := by
    ext <;> simp [V, T, A] <;> field_simp [K.pi_ne_zero, h.f, h.mz]
    ring
  rw [move, pull_add, pull_add, hg _ (by simp [gens]) _ hc, hg _ (by simp [gens]) _ hb,
    hg _ (by simp [gens]) _ ha]

end Healthy

end Problem

/-! ## Naturality -/

namespace Deck

theorem det (e : Deck) : e.iso.m.det = 1 := by
  let j := Iso.az 0 (e.2.2 / 2)
  have h : e.iso.m = j.m * j.m := by
    simpa only [add_halves, iso, j, Iso.m_az] using
      Iso.azMat_add (e.2.2/2) (e.2.2/2)
  rw [h, Matrix.det_mul]
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
    congrArg Matrix.det j.orth

theorem jac (e : Deck) (y : K4) : Cal.Jac e.iso.pos y = e.iso.m := by
  ext i j
  have h : HasDifZ e.iso.pos y (Pi.single j 1) (e.iso.m.col j) :=
    (((HasDifZ.id.linear e.iso.m.mulVecLin).add (.const e.iso.a))).congr_value (by
      change e.iso.m *ᵥ _ + 0 = _
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, add_zero])
  exact (h.apply i).difZ

theorem chart (e : Deck) (y : K4) : EE.Spot.IsChartAt e.iso.pos y where
  nice := Cal.niceV_zoom.mpr (((uniform_pos 0 e).fix_fst 0).snd.holAt y)
  det_ne := by rw [jac, det]; exact one_ne_zero

end Deck

namespace Problem

open Deck

variable {I : Type} {P : Problem I} {e : Deck}

theorem Healthy.div_pull [Cal.ZoomTheory] [EE.Theory] {x : Z → Mat} {r : ℝ} (h : P.Healthy)
    (hx : UniformZ r x) (he : P.Legal e) (z : Z) :
    div P.nom (pullM e x) z = e.iso.mᵀ *ᵥ div P.nom x (Deck.pos e z) := by
  let v := z.1 + e.1
  have hg : EE.Spot.IsMetricAt (freeze P.nom v) (e.iso.pos z.2) :=
    ⟨Cal.niceM_zoom.mpr ((h.uniform.fix_fst v).holAt _),
      Filter.Eventually.of_forall (fun _ => h.symm _), h.det _⟩
  have h0 := (chart e z.2).divDen_pull hg
    (t := freeze x v) (Cal.niceM_zoom.mpr ((hx.fix_fst v).holAt _))
  have h1 : EE.Spot.pull e.iso.pos (freeze P.nom v) = freeze P.nom z.1 := by
    funext y
    rw [EE.Spot.pull, EE.Spot.jac_self, Deck.jac]
    exact congrFun (h.per.fixed he) (z.1, y)
  have h2 : EE.Spot.pullDen e.iso.pos (freeze x v) = freeze (pullM e x) z.1 := by
    funext y
    rw [EE.Spot.pullDen, EE.Spot.jac_self, Deck.jac, Deck.det,
      Matrix.inv_eq_left_inv e.iso.orth, Matrix.transpose_transpose, one_smul]
    rfl
  rw [h1, h2, EE.Spot.jac_self, Deck.jac, Deck.det, Matrix.inv_eq_left_inv e.iso.orth, one_smul] at h0
  exact h0

def PerV (P : Problem I) (f : Z → K4) : Prop :=
  ∀ e, P.Legal e → ∀ z, e.iso.mᵀ *ᵥ f (pos e z) = f z

theorem PerV.sub {f g} (hf : P.PerV f) (hg : P.PerV g) : P.PerV (fun z => f z - g z) := by
  intro e he z
  rw [Matrix.mulVec_sub, hf e he, hg e he]

theorem PerV.smul {f g} (hf : P.PerV f) (hg : P.Per g) : P.PerV (fun z => g z • f z) := by
  intro e he z
  rw [Matrix.mulVec_smul, hf e he, hg.same he]

variable [Cal.ZoomTheory] [EE.Theory]

theorem PerM.div_per {x : Z → Mat} {r : ℝ} (hx : P.PerM x) (h : P.Healthy)
    (hu : UniformZ r x) : P.PerV (div P.nom x) := by
  intro e he z
  rw [← h.div_pull hu he, hx.fixed he]

variable [ArcTheory] [FilterTheory] [TransferTheory]

variable {badge apron : I → Z → K} {lamp : Z → K}
variable (h : P.Healthy) (t : P.Transit badge apron lamp)
variable {i j : I} {f : Z → K4}

theorem solves_pull (hf : P.PerV f) (he : P.Legal e)
    {r : ℝ} {x : Z → Mat} (hx : UniformZ r x) (hs : (gate h t i j).Solves f x) :
    (gate h t i j).Solves f (pullM e x) := by
  refine ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · change (e.iso.mᵀ * x _ * e.iso.m).transpose = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs.1 _, ← mul_assoc]
    rfl
  · have hn : x (pos e z) ≠ 0 := fun h0 => hz (by rw [pullM, h0, map_zero])
    change 0.5 ≤ min (apron i z) (apron j z)
    rw [← (t.perApron i).same he z, ← (t.perApron j).same he z]
    exact hs.2.1 _ hn
  · have hy : lamp (pos e z) < 0.7 := by rw [t.perLamp.same he]; exact hz
    change divergence (gamma P.nom) (pullM e x) z = _
    have h0 : divergence (gamma P.nom) x (pos e z) = f (pos e z) := hs.2.2 _ hy
    rw [← div_eq h.uniform (uniform_pull hx e), h.div_pull hx he,
      div_eq h.uniform hx, h0, hf e he]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [SolveTheory]

include h t in
/-- Solve on an overlap. -/
theorem overlap {r p r' : ℝ} (ne : i ≠ j)
    (hf : P.PerV f) (hu : UniformZ r f) (hp : Price p f)
    (hot : ∀ z, f z ≠ 0 → P.Hot badge i j z)
    (hr : 1e5 * P.b < r) (hr' : r < r') :
    ∃ x, P.Fit x r' (p - 8*r) (P.thru i ∩ P.thru j) ∧
      ∀ z, z ∉ P.waste → div P.nom x z = f z := by
  have hr0 : 0 < r := by linarith only [h.pos, hr]
  have hl : (gate h t i j).Load r p f :=
    ⟨hr0, hu, hp, h.conn.mono' (by linarith only [h.pos, hr]),
      fun _ hn => clear h t ne (hot _ hn) hr⟩
  obtain ⟨w, hw, hw'⟩ := exists_between hr'
  obtain ⟨x, hx, px, sx⟩ := hl.solve hw
  obtain ⟨y, hy, py, sy, gy⟩ := Gate.exact_symmetry hx px sx hu.lifts
    (Healthy.gens P) (fun _ he _ hn _ => solves_pull h t hf (h.legal he hn))
    hw' (p' := p - 8*r) (by linarith only [hr0])
  refine ⟨y, ⟨sy.1, hy, py, h.periodic gy, fun z hn => ?_⟩, fun z hz => ?_⟩
  · have lo : 0.5 ≤ min (apron i z) (apron j z) := sy.2.1 _ hn
    obtain ⟨hi, hj⟩ := le_min_iff.mp lo
    exact ⟨t.thru _ _ hi, t.thru _ _ hj⟩
  · rw [div_eq h.uniform hy]
    have l : lamp z = 0 := of_not_not fun ne => hz (t.waste z ne)
    exact sy.2.2 _ (show lamp z < 0.7 by rw [l]; norm_num)

end Problem

/-! ## Splitting with a partition -/

namespace Problem

variable {I : Type} {P : Problem I} {r r' p p' : ℝ} {S T : Z → Mat} {U V : Set Z}

theorem Fit.zero : P.Fit (fun _ => 0) r p U where
  symm _ := Matrix.isSymm_zero
  uniform := .const _
  price _ := .zero
  per := fun _ _ _ _ _ _ => by beta_reduce; rw [mul_zero, zero_mul]
  support _ hn := False.elim (hn rfl)

theorem Fit.weaken (h : P.Fit S r p U) (hr : r ≤ r') (hp : p' ≤ p)
    (hs : U ⊆ V) : P.Fit S r' p' V :=
  ⟨h.symm, h.uniform.mono' hr, h.price.mono hp, h.per, fun _ hn => hs (h.support _ hn)⟩

theorem Fit.off (h : P.Fit S r p U) {z} (hz : z ∉ U) : S z = 0 :=
  of_not_not fun hn => hz (h.support _ hn)

theorem Fit.add (h : P.Fit S r p U) (k : P.Fit T r p U) :
    P.Fit (fun z => S z + T z) r p U where
  symm z := (h.symm z).add (k.symm z)
  uniform := h.uniform.add' k.uniform
  price z := (h.price z).add (k.price z)
  per := fun _ _ _ _ g y => by beta_reduce; rw [h.per g y, k.per g y, mul_add, add_mul]
  support z hn := of_not_not fun hz => hn (by rw [h.off hz, k.off hz, add_zero])

theorem Fit.neg (h : P.Fit S r p U) : P.Fit (fun z => -S z) r p U where
  symm z := (h.symm z).neg
  uniform := h.uniform.neg'
  price z := (h.price z).neg
  per := fun _ _ _ _ g y => by beta_reduce; rw [h.per g y, mul_neg, neg_mul]
  support z hn := h.support _ (neg_ne_zero.mp hn)

theorem Fit.sub (h : P.Fit S r p U) (k : P.Fit T r p U) :
    P.Fit (fun z => S z - T z) r p U := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem Fit.sum {L : I → Z → Mat} (h : ∀ i, P.Fit (L i) r p U) (s : Finset I) :
    P.Fit (fun z => ∑ i ∈ s, L i z) r p U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact (h _).add ih

section

variable (g : Z → Mat)

theorem nice_freeze (h : UniformZ r S) (z : Z) :
    Cal.niceM (freeze S z.1) z.2 :=
  Cal.niceM_zoom.mpr ((h.fix_fst _).holAt _)

variable [Cal.ZoomTheory]

theorem div_add (h : UniformZ r S) (k : UniformZ r' T) (z : Z) :
    div g (fun y => S y + T y) z = div g S z + div g T z :=
  (EE.Spot.divDen_linear _).add (nice_freeze h z) (nice_freeze k z)

theorem div_sub (h : UniformZ r S) (k : UniformZ r' T) (z : Z) :
    div g (fun y => S y - T y) z = div g S z - div g T z :=
  (EE.Spot.divDen_linear _).sub (nice_freeze h z) (nice_freeze k z)

theorem div_sum [Fintype I] {L : I → Z → Mat}
    (h : ∀ i, UniformZ r (L i)) (z : Z) :
    div g (fun y => ∑ i, L i y) z = ∑ i, div g (L i) z :=
  (EE.Spot.divDen_linear _).sum (fun i _ => nice_freeze (h i) z)

end

/-- Error in cutting `S` with a weight. -/
def edge (w : Z → K) (S : Z → Mat) (z : Z) : K4 :=
  ∑ a, d a w z • row a (S z)

theorem edge_zero (w : Z → K) {z : Z} (hz : S z = 0) : edge w S z = 0 :=
  Finset.sum_eq_zero fun _ _ => by rw [hz, map_zero, smul_zero]

theorem edge_formula [ArcTheory] {g : Z → Mat} {r₀ : ℝ} {w : Z → K}
    (hg : UniformZ r₀ g) (hw : UniformZ r w) (hs : UniformZ r S) (z : Z) :
    div g (fun y => w y • S y) z = edge w S z + w z • div g S z := by
  have hd (a) : d a (fun y => w y • S y) z = d a w z • S z + w z • d a S z :=
    (((hw.holAt z).hasDifZ _).smul ((hs.holAt z).hasDifZ _)).difZ
  rw [div_eq hg (hw.ksmul hs), div_eq hg hs]
  simp only [divergence, hd, map_add, map_smul, Finset.sum_add_distrib,
    add_assoc, edge, smul_add, Finset.smul_sum]

/-- A partition with some room around the weights. -/
structure Deep [Fintype I] (P : Problem I) (badge σ : I → Z → K) : Prop
    extends P.Partition σ where
  heat (i : I) (z : Z) : σ i z ≠ 0 → ∀ y ∈ disc (1e4 * P.b) z, 0.5 ≤ badge i y

variable [Fintype I]

structure Stage (P : Problem I) (badge σ : I → Z → K) (S : Z → Mat) (r p : ℝ) : Prop where
  healthy : P.Healthy
  deep : P.Deep badge σ
  fit : P.Fit S r p P.demand
  wide : 1e10 * P.b ≤ r

namespace Stage

variable {badge σ apron : I → Z → K} {lamp : Z → K} (s : P.Stage badge σ S r p)

include s

theorem pos : 0 < r := by linarith only [s.wide, s.healthy.pos]

theorem uniform (i) : UniformZ r (σ i) :=
  (s.deep.uniform i).mono' (by linarith only [s.wide, s.healthy.pos])

theorem price (i) : Price 0 (σ i) :=
  fun z => Price.one.of_le (s.deep.range i z).1 (s.deep.range i z).2

theorem base (i) : P.Fit (fun z => σ i z • S z) r p (P.thru i) where
  symm z := (s.fit.symm z).smul _
  uniform := (s.uniform i).ksmul s.fit.uniform
  price z := ((s.price i z).smul (s.fit.price z)).mono (by rw [zero_add])
  per := fun _ _ _ _ h z => by
    beta_reduce
    rw [s.deep.per i h z, s.fit.per h z, mul_smul_comm, smul_mul_assoc]
  support z hn := s.deep.support i z (left_ne_zero_of_smul hn)

theorem cut_sum (z : Z) : ∑ i, σ i z • S z = S z := by
  rw [← Finset.sum_smul]
  by_cases hz : S z = 0
  · rw [hz, smul_zero]
  rw [s.deep.sum z (s.fit.support _ hz), one_smul]

theorem hot (i j : I) (z : Z) (hn : σ i z • edge (σ j) S z ≠ 0) :
    P.Hot badge i j z := by
  have ne := right_ne_zero_of_smul hn
  refine ⟨s.fit.support _ (fun hz => ne (edge_zero _ hz)), fun y hy =>
    ⟨s.deep.heat _ _ (left_ne_zero_of_smul hn) y hy, ?_⟩⟩
  by_contra h
  have e : Filter.EventuallyEq (nhdsZ z) (σ j) (fun _ => 0) := by
    filter_upwards [disc_mem_nhdsZ (1e4 * P.b)] with w hw
    exact of_not_not fun he => h (s.deep.heat j w he y (by rw [disc_eq hw]; exact hy))
  exact ne (Finset.sum_eq_zero (fun a _ => by rw [d, difZ_congr e, difZ_const, zero_smul]))

variable [ArcTheory]

theorem div_cut (i) (z : Z) :
    div P.nom (fun y => σ i y • S y) z = edge (σ i) S z + σ i z • div P.nom S z :=
  edge_formula s.healthy.uniform (s.uniform i) s.fit.uniform z

theorem price_edge (i : I) (z : Z) : Price (p-r) (edge (σ i) S z) :=
  .sum fun a _ => ((price_d (s.uniform i) (s.price i) a z).smul
    (show Price p (row a (S z)) from fun b => s.fit.price z a b)).mono
      (by linarith)

variable [Cal.ZoomTheory]

theorem edge_sum (z : Z) : ∑ i, edge (σ i) S z = 0 := by
  by_cases hz : S z = 0
  · exact Finset.sum_eq_zero fun _ _ => edge_zero _ hz
  have e := div_sum P.nom (fun i => (s.base i).uniform) z
  simp only [s.cut_sum, s.div_cut, Finset.sum_add_distrib, ← Finset.sum_smul,
    s.deep.sum _ (s.fit.support _ hz), one_smul] at e
  exact add_right_cancel (e.symm.trans (zero_add _).symm)

theorem row_sum (i) (z : Z) :
    ∑ j, (σ i z • edge (σ j) S z - σ j z • edge (σ i) S z) = - edge (σ i) S z := by
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, s.edge_sum, smul_zero,
    ← Finset.sum_smul, zero_sub]
  by_cases hz : S z = 0
  · rw [edge_zero _ hz, smul_zero]
  rw [s.deep.sum z (s.fit.support _ hz), one_smul]

theorem per_edge [EE.Theory] (i : I) : P.PerV (edge (σ i) S) := by
  have e : edge (σ i) S = fun z =>
      div P.nom (fun y => σ i y • S y) z - σ i z • div P.nom S z :=
    funext fun z => (sub_eq_iff_eq_add.mpr (s.div_cut i z)).symm
  rw [e]
  exact ((s.base i).per.div_per s.healthy (s.base i).uniform).sub
    ((s.fit.per.div_per s.healthy s.fit.uniform).smul (s.deep.per i))

theorem assemble {r' q : ℝ} (hr : r ≤ r') (hq : q ≤ p)
    {x : I → I → Z → Mat}
    (hx : ∀ i j, P.Fit (x i j) r' q (P.thru i ∩ P.thru j))
    (he : ∀ i j, i ≠ j → ∀ z, z ∉ P.waste →
      div P.nom (x i j) z = σ i z • edge (σ j) S z) :
    ∃ T : I → Z → Mat, (∀ i, P.Fit (T i) r' q (P.thru i)) ∧ ∑ i, T i = S ∧
      ∀ i z, z ∉ P.waste → div P.nom (T i) z = σ i z • div P.nom S z := by
  have hf (i j) : P.Fit (fun z => x i j z - x j i z) r' q (P.thru i) :=
    ((hx i j).weaken le_rfl le_rfl inter_subset_left).sub
      ((hx j i).weaken le_rfl le_rfl inter_subset_right)
  refine ⟨_, fun i => ((s.base i).weaken hr hq .rfl).add (Fit.sum (hf i) Finset.univ),
    ?_, fun i z hz => ?_⟩
  · funext z
    simp only [Finset.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, s.cut_sum]
    rw [Finset.sum_comm, sub_self, add_zero]
  · rw [div_add _ (s.base i).uniform (Fit.sum (hf i) Finset.univ).uniform, s.div_cut,
      div_sum _ (fun j => (hf i j).uniform)]
    have dx (j) : div P.nom (fun y => x i j y - x j i y) z =
        σ i z • edge (σ j) S z - σ j z • edge (σ i) S z := by
      rw [div_sub _ (hx i j).uniform (hx j i).uniform]
      by_cases hn : i = j
      · rw [hn, sub_self, sub_self]
      rw [he i j hn _ hz, he j i (Ne.symm hn) _ hz]
    simp only [dx, s.row_sum]
    exact add_neg_cancel_comm ..

variable [FilterTheory] [TransferTheory] [GenericTheory] [IntegrationTheory]
  [ElemTheory] [SolveTheory] [EE.Theory]

theorem split {r' : ℝ} (hr : r < r') (t : P.Transit badge apron lamp) :
    ∃ T : I → Z → Mat, (∀ i, P.Fit (T i) r' (p-r-8*r) (P.thru i)) ∧ ∑ i, T i = S ∧
      ∀ i z, z ∉ P.waste → div P.nom (T i) z = σ i z • div P.nom S z := by
  have ex (i j) :
      ∃ x, P.Fit x r' (p-r-8*r) (P.thru i ∩ P.thru j) ∧
        (i ≠ j → ∀ z, z ∉ P.waste → div P.nom x z = σ i z • edge (σ j) S z) := by
    by_cases hn : i = j
    · exact ⟨_, Fit.zero, fun ne => False.elim (ne hn)⟩
    have ue : UniformZ r (edge (σ j) S) :=
      UniformZ.sum' (fun a _ => (uniform_d (s.uniform j) a).ksmul (s.fit.uniform.linear' _))
    obtain ⟨x, hx, he⟩ := overlap (p := p-r) s.healthy t hn
      ((s.per_edge j).smul (s.deep.per i)) ((s.uniform i).ksmul ue)
      (fun z => ((s.price i z).smul (s.price_edge j z)).mono (by rw [zero_add]))
      (s.hot i j) (by linarith only [s.healthy.pos, s.wide]) hr
    exact ⟨x, hx, fun _ => he⟩
  choose x hx he using ex
  exact s.assemble hr.le (by linarith only [s.pos]) hx he

end Stage
end Problem

end Cover
end

open ZoomCalc Set
open scoped Matrix

namespace Cover

variable [Zoom]

/-! ## Preparing fields for a partition -/

namespace Deck

def lin (e : Deck) : Z →ₗ[K] Z :=
  LinearMap.prodMap LinearMap.id e.iso.m.mulVecLin

theorem lin_surj (e : Deck) : Function.Surjective e.lin := by
  intro z
  refine ⟨(z.1, e.iso.mᵀ *ᵥ z.2), Prod.ext rfl ?_⟩
  change e.iso.m *ᵥ (e.iso.mᵀ *ᵥ z.2) = _
  rw [Matrix.mulVec_mulVec, e.iso.orth', Matrix.one_mulVec]

theorem pos_add (e : Deck) (u z : Z) :
    pos e (u+z) = e.lin u + pos e z :=
  Prod.ext (add_assoc ..) (by
    change e.iso.m *ᵥ (u.2 + z.2) + _ = _
    rw [Matrix.mulVec_add, add_assoc]
    rfl)

theorem pair_lin (e : Deck) (u : Z) : pairZ (e.lin u) (e.lin u) = pairZ u u := by
  simp only [pairZ_prod, pairZ_pi, pairZ_k]
  congr 1
  change (e.iso.m *ᵥ u.2) ⬝ᵥ e.iso.m *ᵥ u.2 = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, e.iso.orth, Matrix.one_mulVec]
  rfl

end Deck

namespace Erode

variable (w : ℝ) (b : Z → K)

/-- Response probing the badge `b` with a displacement `u`. -/
def probe (z u : Z) : K :=
  min 1 (max 0 (max (10 * b (u+z) - 6) (pairZ u u * (mon (w+w))⁻¹ - 1)))

theorem probe_lifts (hb : Lifts b) : Lifts (Function.uncurry (probe w b)) :=
  (LiftsOn.const 1).min ((LiftsOn.const 0).max ((((LiftsOn.const 10).mul
    ((LiftsOn.id.snd.add LiftsOn.id.fst).post hb)).sub (.const 6)).max
      (((LiftsOn.id.snd.pairZ LiftsOn.id.snd).mul (.const _)).sub (.const 1))))

theorem probe_mem (z u : Z) : probe w b z u ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem probe_low {z u} (hu : High w u) (h : b (u+z) ≤ 0.5) :
    probe w b z u ≤ 0 := by
  refine (min_le_right ..).trans (max_le le_rfl (max_le (by linarith only [h]) ?_))
  rw [sub_nonpos, ← div_eq_mul_inv, div_le_one (mon_pos _)]
  exact (le_abs_self _).trans (high_pairZ_self.mpr hu).abs_lt_mon.le

theorem probe_high {z u} (h : Price w u → 0.8 ≤ b (u+z)) :
    1 ≤ probe w b z u := by
  refine le_min le_rfl (le_trans ?_ (le_max_right ..))
  by_cases hu : Price w u
  · exact le_trans (by linarith only [h hu]) (le_max_left ..)
  · refine le_trans (le_sub_iff_add_le.mpr ?_) (le_max_right ..)
    rw [← div_eq_mul_inv, le_div_iff₀ (mon_pos _), add_mul, one_mul]
    exact le_of_not_ge fun hg => hu (price_pairZ_self.mp
      (((Price.mon _).add (Price.mon _)).of_le (pairZ_self_nonneg _) hg))

theorem probe_period {e : Deck} (he : ∀ z, b (e.pos z) = b z) (z u : Z) :
    probe w b (e.pos z) (e.lin u) = probe w b z u := by
  rw [probe, ← e.pos_add, he, e.pair_lin]
  rfl

structure Holds (f : Z → K) : Prop where
  lifts : Lifts f
  mem (z) : f z ∈ Icc 0 1
  deep {z} : f z ≠ 0 → ∀ y ∈ disc w z, 0.5 ≤ b y
  one {z} : (∀ y, Price w (y-z) → 0.8 ≤ b y) → f z = 1
  period {e : Deck} : (∀ z, b (e.pos z) = b z) → ∀ z, f (e.pos z) = f z

variable [GenericTheory] [IntegrationTheory]

theorem build (hb : Lifts b) : ∃ f, Holds w b f := by
  -- Take the minimum of the response.
  classical
  let s := {u : Z | Price w u}
  have hc : BoundSupportZ (s.indicator (fun _ => (1 : K))) :=
    ⟨w, fun u hn => of_not_not fun hu : u ∉ s => hn (indicator_of_notMem hu _)⟩
  obtain ⟨t, ht, _, ht0⟩ := hc.hasCompactSupport
  have ht' (u : Z) (hu : Price w u) : u ∈ t := by
    apply ht0 u trivial
    rw [indicator_of_mem (show u ∈ s from hu)]
    exact one_ne_zero
  have hm (z : Z) := ht.exists_isMinOn ⟨0, ht' _ .zero⟩
    (show LiftsOn (probe w b z) t from
      ((LiftsOn.const z).pair LiftsOn.id).post (probe_lifts w b hb))
  choose u hu hm using hm
  let f (z : Z) := probe w b z (u z)
  have hf (z) : f z ∈ Icc 0 1 := probe_mem ..
  have bound (z y) : f z ≤ probe w b z y := by
    by_cases h : Price w y
    · exact hm z (ht' _ h)
    exact (hf z).2.trans (probe_high _ _ (fun hy => (h hy).elim))
  refine ⟨f, ⟨?_, hf, ?_, ?_, ?_⟩⟩
  · refine LiftsOn.minOn ((probe_lifts w b hb).restrict _) ht
      (fun z _ => ⟨⟨_, hu z, rfl⟩, ?_⟩)
    rintro _ ⟨_, _, rfl⟩
    exact bound ..
  · intro z hn y hy
    refine le_of_not_ge fun h => hn (le_antisymm ((bound z (y-z)).trans
      (probe_low _ _ hy ?_)) (hf z).1)
    rw [sub_add_cancel]; exact h
  · intro z h
    exact (hf z).2.antisymm (probe_high _ _ (fun hu => h _ (by
      rw [add_sub_cancel_right]; exact hu)))
  · intro e he z
    apply le_antisymm
    · exact (bound _ (e.lin (u z))).trans (probe_period _ _ he z _).le
    · obtain ⟨y, hy⟩ := e.lin_surj (u (e.pos z))
      simpa only [← probe_period w b he z y, hy] using bound z y

end Erode

namespace Problem

variable {I : Type}

structure Weight (P : Problem I) (b f : Z → K) : Prop where
  uniform : UniformZ (1e9 * P.b) f
  per : P.Per f
  mem (z) : f z ∈ Icc 0 1
  deep (z) : f z ≠ 0 → ∀ y ∈ disc (1e4 * P.b) z, 0.5 ≤ b y

def Warm (P : Problem I) (b : Z → K) (z : Z) : Prop :=
  ∀ y ∈ disc (1e3 * P.b) z, 0.8 ≤ b y

variable {P : Problem I}

theorem per_of_deck {f} (h : ∀ e, P.Legal e → ∀ z, f (Deck.pos e z) = f z) :
    P.Per f := by
  intro v w t a hw y
  simpa only [Deck.pos, Deck.iso, add_sub_cancel] using h _ (legal_of_jump hw) (v, y)

open Act

theorem weight [GenericTheory] [IntegrationTheory] [ElemTheory] (hp : 0 < P.b)
    {b : Z → K} (hb : Lifts b) (hper : P.Per b) :
    ∃ f, P.Weight b f ∧ ∀ z, P.Warm b z → f z = 1 := by
  obtain ⟨e, er⟩ := Erode.build (1e4 * P.b) b hb
  have hl := er.lifts
  have hi : 1e4 * P.b < 1e9 * P.b := by linarith only [hp]
  have lo : 1e3 * P.b < 1e4 * P.b := by linarith only [hp]
  refine ⟨melt (1e9 * P.b) e,
    ⟨Melt.uniform hl _, ?_, fun z => Melt.mem hl (fun _ _ => er.mem _), ?_⟩, ?_⟩
  · refine per_of_deck (fun d hd z =>
      (Melt.turn hl d.lin (LiftsOn.id.linear _) (map_add _) d.lin_surj d.pair_lin ?_).symm)
    intro y _
    rw [← d.pos_add, er.period (hper.same hd)]
  · intro z hn y hy
    by_contra h
    exact hn (Melt.eq hl (fun x hx => of_not_not fun he =>
      h (er.deep he y (by rw [disc_eq (hx.high hi)]; exact hy))))
  · intro z hw
    refine Melt.eq hl (fun x hx => er.one (fun y hy => hw y ?_))
    rw [← disc_eq (mem_disc.mpr (hx.high (lo.trans hi)))]
    exact hy.high lo

theorem Weight.fade {b f a g} (hf : P.Weight b f) (hg : P.Weight a g) :
    P.Weight b (fun z => f z * (1 - g z)) where
  uniform := hf.uniform.mul' ((UniformZ.const 1).sub' hg.uniform)
  per := fun _ _ _ _ h x => by beta_reduce; rw [hf.per h x, hg.per h x]
  mem z := by
    have h := sub_nonneg.mpr (hg.mem z).2
    exact ⟨mul_nonneg (hf.mem z).1 h, (mul_le_of_le_one_left h (hf.mem z).2).trans
      (sub_le_self 1 (hg.mem z).1)⟩
  deep z hn := hf.deep _ (left_ne_zero_of_mul hn)

variable [GenericTheory] [IntegrationTheory] [ElemTheory]
variable {badge apron : I → Z → K} {lamp : Z → K} (h : P.Healthy) (t : P.Transit badge apron lamp)
include h t

theorem partial_weights (s : Finset I) :
    ∃ σ : I → Z → K, (∀ i ∈ s, P.Weight (badge i) (σ i)) ∧
      ∀ z, (∃ i ∈ s, P.Warm (badge i) z) → ∑ i ∈ s, σ i z = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ, w, full⟩ := ih
    obtain ⟨g, wg, peak⟩ := weight h.pos (t.liftsBadge i) (t.perBadge i)
    let a := Function.update (fun j z => σ j z * (1 - g z)) i g
    have ai : a i = g := Function.update_self ..
    have aj {j} (hj : j ∈ s) : a j = fun z => σ j z * (1 - g z) :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    refine ⟨a, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [ai]; exact wg
      · rw [aj hj]; exact (w j hj).fade wg
    · rintro z ⟨j, hj, warm⟩
      rw [Finset.sum_insert hi, ai,
        Finset.sum_congr rfl (fun k hk => congrFun (aj hk) z), ← Finset.sum_mul]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [peak _ warm, sub_self, mul_zero, add_zero]
      · rw [full z ⟨_, hj, warm⟩, one_mul, add_sub_cancel]

variable [Fintype I]

theorem partition : ∃ σ, P.Deep badge σ := by
  obtain ⟨σ, w, full⟩ := partial_weights h t Finset.univ
  have weight i := w i (Finset.mem_univ _)
  refine ⟨σ, {
    uniform := fun i => (weight i).uniform
    per := fun i => (weight i).per
    range := fun i => (weight i).mem
    heat := fun i => (weight i).deep
    support := fun i z hn => t.thru i z (le_trans (by norm_num)
      (t.pair i z ((weight i).deep z hn z (mem_disc_self ..))))
    sum := ?_
  }⟩
  intro z hz
  obtain ⟨i, hi⟩ := t.cover z hz
  exact full z ⟨i, Finset.mem_univ _, hi⟩

variable [Cal.ZoomTheory] [EE.Theory] [FilterTheory] [TransferTheory] [ArcTheory] [SolveTheory]

theorem split_fee (c : ℝ) (hc : 9 ≤ c) {S : Z → Mat} {r r' p : ℝ}
    (hr : 1e10 * P.b ≤ r) (hr' : r < r') (hs : P.Fit S r p P.demand) :
    ∃ T : I → Z → Mat, (∀ i, P.Fit (T i) r' (p - c*r) (P.thru i)) ∧
      ∑ i, T i = S ∧
      ∀ i z, z ∉ P.waste → ∀ q : ℝ, Price q (div P.nom S z) →
        Price (q - c*r) (div P.nom (T i) z) := by
  obtain ⟨σ, hσ⟩ := partition h t
  have s : P.Stage badge σ S r p := ⟨h, hσ, hs, hr⟩
  obtain ⟨T, w, sum, good⟩ := s.split hr' t
  have le := mul_le_mul_of_nonneg_right hc s.pos.le
  refine ⟨T, fun i => (w i).weaken le_rfl (by linarith only [le]) .rfl, sum, ?_⟩
  intro i z hz q hp
  rw [good i z hz]
  exact ((s.price i z).smul hp).mono (by linarith only [le, s.pos])

theorem coverage : P.Coverage where
  cover := (partition h t).imp (fun _ => Deep.toPartition)
  split := split_fee h t _ (by norm_num)

end Problem

end Cover

/-! ## Assembly -/

open Cover

variable [GenericTheory] [IntegrationTheory] [ElemTheory]
  [Cal.ZoomTheory] [EE.Theory] [FilterTheory] [TransferTheory] [ArcTheory] [SolveTheory]

public theorem makeCoverTheory : CoverTheory where
  coverage h t := Problem.coverage h t
  div_complex hg hS z i :=
    (EE.Spot.scalarMap_algebraMap K KC).divDen_map (Problem.nice_freeze hg z)
      (Problem.nice_freeze hS z) i

public theorem makeCoverPlusTheory : CoverPlusTheory where
  split h t := Problem.split_fee h t _ (by norm_num)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pass.makeCoverTheory
  SmoothBranching.ADS.Ext.Pass.makeCoverPlusTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass
