module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew.Keeper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Projection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Ticks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Bare terms, certificates and calls in the station solve

This supplies the basic wave-load API (`Crew.Theory`, `Crew.KeeperTheory`):
the bare operator satisfies the analytic and symmetry requirements;
layer certificates, given complexified in the WKB construction, can
yield the real-field bounds; and a pair of operators, with a mask
and suitable price and regularity bounds, suffices to supply
the calls in the station solve.

Sweep calls through this API are arranged in `Room.Sweep`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew

set_option autoImplicit false

noncomputable section

section

open Ultra ZoomCalc Cal EE.Spot Radial

/-! ## Width and probes for bare terms

Treat Einstein density as a polynomial of differentiated fields,
volume and inverse metric. Regularity is tested on a scalar entry
at a time.
-/

namespace Bare

section

variable [Zoom] {P : Roger} {w : ℝ}

structure Good (w : ℝ) (P : Roger) (f : Spot → K) : Prop where
  width : UniformZ w f
  on : On P f

variable {f : Spot → K}

theorem Good.const (c : K) : Good w P (fun _ => c) :=
  ⟨.const c, fun _ _ => .const c⟩

abbrev rel (w : ℝ) (P : Roger) : EE.Rel K (Spot → K) where
  r _ _ := Good w P
  mono h _ := h
  zero := .const 0
  one := .const 1
  half := .const _
  add h k := ⟨h.width.add' k.width, fun _ ha => (h.on _ ha).add (k.on _ ha)⟩
  mul h k := ⟨h.width.mul' k.width, fun _ ha => (h.on _ ha).mul (k.on _ ha)⟩
  neg h := ⟨h.width.neg', fun _ ha => (h.on _ ha).neg⟩

theorem Good.dx [RawTheory] [ArcTheory] (h : Good w P f) (hp : Test P) (i) :
    Good w P (Ext.dx i f) := by
  refine ⟨h.width.dx i, ?_⟩
  intro a ha
  let v : Point := Pi.single i 1
  refine arc_of_hasDifZ (f := fun t => slice f (a t).1) (x := fun t => (a t).2) (v := fun _ => v)
    (fun t _ => ((h.width.fix_fst (a t).1).holAt (a t).2).hasDifZ v) ?_
  obtain ⟨p, hf⟩ := hp.fat a ha
  obtain ⟨q, hq⟩ := exists_price v
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) (p - q)] with s hs
  rw [sub_zero] at hs
  have hx := hs.smul_price hq
  rw [sub_add_cancel] at hx
  have h' := h.on _ (hf (0, s • v) (high_prod_iff.mpr ⟨High.zero, hx⟩))
  change Arc (fun t => f ((a t).1 + 0, (a t).2 + s • v)) at h'
  simpa only [slice, add_zero] using h'

theorem vol_eq_sqrt {g : MetricSlice K} {x : Point} (hd : (g x).det < 0) :
    vol g x = K.sqrt (-(g x).det) :=
  congrArg K.sqrt (abs_of_neg hd)

variable [ArcTheory] [ElemTheory] {g : Sheet}

theorem good_vol (hg : Fit w g) (hp : On P g) :
    Good w P (fun x => vol (slice g x.1) x.2) := by
  rw [show (fun x : Spot => vol (slice g x.1) x.2) = (fun x => K.sqrt (-(g x).det)) from
    funext fun x => vol_eq_sqrt (hg.det_neg x)]
  have he (x) := (hg.det_price x).neg
  refine ⟨hg.width.det.neg'.sqrt he, fun a ha => ?_⟩
  exact (hp a ha).detZ.neg.sqrt (he (a 0)).low (fun t _ =>
    (he (a t)).price.sub (he (a 0)).price)

theorem vacuum_good [RawTheory] (lam : K) (hg : Fit w g) (hP : Test P) (hp : On P g) :
    UniformZ w (vacuum lam g) ∧ On P (vacuum lam g) := by
  have hf (j k) : Good w P (fun x => g x j k) :=
    ⟨hg.width.entry _ _, fun _ ha => (hp _ ha).entry _ _⟩
  have hi (j k) : Good w P (fun x => (g x)⁻¹ j k) :=
    ⟨(hg.width.inv_matrix hg.det_price).entry _ _, fun _ ha =>
      ((hp _ ha).matrix_invZ (fun _ _ => (hg.det_price _).price)
        (hg.det_price _).low).entry _ _⟩
  have good (j k) : Good w P (fun x => vacuum lam g x j k) :=
    (rel w P).density_pi
      (p := 0) (Λ := 0) (μ := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
      (g' := g) (u' := fun x => (g x)⁻¹)
      (dg' := fun x => dm (slice g x.1) x.2)
      (ddg' := fun x => ddm (slice g x.1) x.2)
      (Good.const lam) (good_vol hg hp) hf hi
      (fun i j k => (hf j k).dx hP i)
      (fun i l j k => ((hf j k).dx hP l).dx hP i) j k
  exact ⟨.matrix (fun j k => (good j k).width),
    fun _ ha => arc_matrix_iff.mpr fun j k => (good j k).on _ ha⟩

end

/-! ## Local formulas -/

section
open Filter
variable [Zoom] {x : Point}
variable {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A] [Arcs A]
  {f g : Point → Matrix (Fin 4) (Fin 4) A}

theorem dm_eq (he : f =ᶠ[nhdsZ x] g) : dm f x = dm g x := by
  funext i
  ext j k
  exact difZ_congr (he.mono fun _ h => congrArg (fun m => m j k) h) _

theorem ddm_eq (he : f =ᶠ[nhdsZ x] g) : ddm f x = ddm g x := by
  funext i j
  unfold ddm
  exact congrFun (dm_eq ((eventually_eventually_nhdsZ he).mono fun _ h => congrFun (dm_eq h) j)) i

theorem ein_eq (lam : K) {f g : MetricSlice K} (he : f =ᶠ[nhdsZ x] g) :
    ein lam f x = ein lam g x := by
  unfold ein density vol
  rw [dm_eq he, ddm_eq he, of_eventually_nhdsZ he]

theorem E_eq (lam : KC) {f g : MF} (he : f =ᶠ[nhdsZ x] g) :
    Raw.E lam f x = Raw.E lam g x := by
  unfold Raw.E density Raw.vol
  rw [dm_eq he, ddm_eq he, of_eventually_nhdsZ he]

theorem div_eq {g g' f f' : MF}
    (hg : g =ᶠ[nhdsZ x] g') (hf : f =ᶠ[nhdsZ x] f') :
    Raw.div g f x = Raw.div g' f' x := by
  unfold Raw.div divDen christ
  rw [dm_eq hf, of_eventually_nhdsZ hf, dm_eq hg, of_eventually_nhdsZ hg]

end

/-! ## Rigid turns -/

section
open scoped Matrix
variable [Zoom] {w : ℝ} {g : Sheet}

theorem nice {f : MetricSlice K} (h : UniformZ w f) (x : Point) : niceM f x :=
  fun i j => (h.entry i j).holAt _

theorem metric (hg : Fit w g) (v : K) (x : Point) : IsMetricAt (slice g v) x where
  nice := nice (hg.width.fix_fst v) x
  eventually_isSymm := .of_forall fun y => hg.symm (v, y)
  det_ne := (hg.det_neg (v, x)).ne

variable [ZoomTheory]

theorem symm (lam : K) (hg : Fit w g) : symmetric (vacuum lam g) :=
  fun x => (metric hg x.1 x.2).isSymmAt.density_isSymm lam _

theorem affine (A : Radial.Mat) (b x : Point) :
    niceV (fun y => A *ᵥ y + b) x ∧ Jac (fun y => A *ᵥ y + b) x = A := by
  have hs (i j) : Cal.nice (fun y => A i j * y j) x :=
    (nice_const _).mul (nice_proj _)
  have hv (i) : Cal.nice (fun y => ∑ j, A i j * y j) x := nice_sum (hs i)
  refine ⟨fun i => (hv i).add (nice_const (b i)), ?_⟩
  ext i j
  change D j (fun y => (∑ k, A i k * y k) + b i) x = _
  rw [D_add (hv i) (nice_const _), D_const, add_zero, D_sum (hs i)]
  simp [D_mul (nice_const _) (nice_proj _), D_const, D_proj]

theorem inv [EE.Theory] (lam : K) (hg : Fit w g)
    {group : Set Turn} (hi : invariant group g) : invariant group (vacuum lam g) := by
  rintro h hh ⟨v, x⟩
  let f (y : Point) := h.O *ᵥ y + Pi.single 0 (h.time v)
  let g' := slice g (h.spectator v)
  have he (y) : g' (f y) = h.O * slice g v y * h.Oᵀ := hi h hh (v, y)
  have hJ (y) : Jac f y = h.O := (affine ..).2
  have hj (y) : EE.Spot.jac K f y = h.O := hJ y
  have hd : h.O.det * h.O.det = 1 := by
    simpa [Matrix.det_mul] using congrArg Matrix.det h.orth
  have hc : IsChartAt f x :=
    ⟨(affine ..).1, by rw [hJ]; exact left_ne_zero_of_mul_eq_one hd⟩
  have hp : EE.Spot.pull f g' = slice g v := by
    funext y
    rw [EE.Spot.pull, EE.pull, he, hj, ← mul_assoc, ← mul_assoc, h.orth, one_mul,
      mul_assoc, h.orth, mul_one]
  have hv : vol (slice g v) x = 1 * vol g' (f x) := by
    rw [one_mul, vol, vol, he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_comm h.O.det, mul_assoc, hd, mul_one]
  have hm : IsMetricAt g' (f x) := metric hg _ _
  have ht := hc.density_push hm lam _ 1 hv
  rw [hp, hj, one_smul] at ht
  exact ht.symm

end

/-! ## Layer certificates -/

section
variable [Zoom]

theorem price {f : MetricSlice K} {p : ℝ} {x : Point} :
    Price p (complexify f x) ↔ Price p (f x) :=
  ⟨fun h i j => price_ofK_iff.mp (h i j), fun h i j => (h i j).ofK⟩

theorem onPrice {f : MetricSlice K} {p : ℝ} {U : Set Point} :
    Raw.PriceOn U p (complexify f) ↔ Raw.PriceOn U p f :=
  ⟨fun h x hx => price.mp (h x hx), fun h x hx => price.mpr (h x hx)⟩

theorem invoice {lam : K} {r r' : Raw.Layer} {g g' L L' : MetricSlice K}
    (hg : Backed lam r g L) (hg' : Backed lam r' g' L')
    {U : Set Point} {top gain p : ℝ} (h : r.Lip r' lam U top gain)
    (hp : Raw.PriceOn U p (g - g')) :
    Raw.PriceOn U (min top (p + gain)) (L - L') := by
  obtain ⟨_, h₁⟩ := hg
  obtain ⟨_, h₂⟩ := hg'
  rw [← onPrice, complexify_sub] at hp ⊢
  simpa only [add_sub_cancel_left] using h h₁ h₂ hp

variable [ZoomTheory]

theorem toKC (lam : K) {g : MetricSlice K}
    {w : ℝ} (hw : UniformZ w g) (hd : ∀ x, (g x).det < 0) :
    complexify (ein lam g) = Raw.E lam (complexify g) := by
  have hv : Raw.vol (complexify g) = fun y => KC.ofK (vol g y) := by
    funext y
    have he : (complexify g y).det = KC.ofK (g y).det :=
      ((algebraMap K KC).map_det _).symm
    rw [Raw.vol, he, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr (hd y)), vol_eq_sqrt (hd y)]
  rw [Raw.E, hv]
  exact funext fun x =>
    ((scalarMap_algebraMap K KC).density_map lam (vol g) (nice hw x)).symm

open Filter

theorem recovery [Request] [Design] [Forecast] {a : Agency} (ha : a.OK)
    {v : K} {x : Point} {top : ℝ}
    (h : ∀ g, a.Standing g → ∃ f r,
      Set.EqOn (slice g v) f (disc a.y.B0 x) ∧
      Backed a.lam r f (slice (a.load g) v) ∧
      r.Rec (disc a.y.B0 x) top a.y.crewWin) :
    a.FreeAt v x top := by
  intro g p hg hp
  obtain ⟨f, r, he, ⟨_, hb⟩, hr⟩ := h g hg
  let F := slice (a.eff g) v
  let U := disc a.y.B0 x
  let G := Raw.E a.lam (complexify f) + complexify (slice (a.load g) v)
  have hn {y} (hy : y ∈ U) : complexify (slice g v) =ᶠ[nhdsZ y] complexify f :=
    ((WideZ.disc ..).near hy).mono fun z hz =>
      show complexify (slice g v) z = complexify f z from
        congrArg (fun m => m.map KC.ofK) (he hz)
  have hw : UniformZ _ (slice g v) := hg.width.fix_fst v
  have hd (y) : (slice g v y).det < 0 := hg.det_neg _
  have hm : Set.EqOn (complexify F) G U := by
    intro y hy
    change _ = Raw.E a.lam (complexify f) y + complexify (F - ein a.lam (slice g v)) y
    rw [complexify_sub, toKC a.lam hw hd, Pi.sub_apply, E_eq _ (hn hy), add_sub_cancel]
  have hG : Raw.PriceOn U p G := by
    intro y hy
    rw [← hm hy]
    exact price.mpr (hp y hy)
  have hu : NearZ x U := NearZ.disc ..
  have ht : complexify F =ᶠ[nhdsZ x] G := hu.mono fun _ hy => hm hy
  have hq : Price (min top (p + a.y.crewWin))
      (Raw.div (complexify (slice g v)) (complexify F) x) := by
    rw [div_eq (hn hu.mem) ht]
    exact hr hb hG x hu.mem
  intro i
  have hf : niceM F x := nice ((ha.width hg).fix_fst v) x
  have hi : Raw.div (complexify (slice g v)) (complexify F) x i =
      KC.ofK (divDen (slice g v) F x i) :=
    (scalarMap_algebraMap K KC).divDen_map (nice hw x) hf i
  exact price_ofK_iff.mp (hi ▸ hq i)

end

end Bare

public theorem theory [ZoomTheory] [EE.Theory] [ArcTheory] [ElemTheory] [RawTheory] :
    Theory where
  vacuum_width lam _ _ h := (Bare.vacuum_good lam h (P := ∅)
    ⟨fun _ ha => ha.elim, fun _ ha => ha.elim⟩ (fun _ ha => ha.elim)).1
  vacuum_on lam _ _ h _ hp hon := (Bare.vacuum_good lam h hp hon).2
  vacuum_symmetric lam _ _ h := Bare.symm lam h
  vacuum_invariant lam _ _ h := Bare.inv lam h
  ein_congr lam _ _ _ h := Bare.ein_eq lam h
  complexify_ein := Bare.toKC
  priceOn_complexify := Bare.onPrice
  backed_lip := Bare.invoice
  free_of_rec := Bare.recovery

/-! ## Stationary calls and the spectator -/

namespace Keeper
open scoped KArith
open Station Ell
open scoped Matrix

section
variable [Zoom]

theorem fit {g : MetricSlice K} {w : ℝ} {P : Roger} (hg : Warm w P g) :
    Fit w (static g) where
  width := hg.toUniformZ.pre_snd
  symm x := hg.symm x.2
  bound x := hg.bound x.2
  det_neg x := hg.det_neg x.2
  det_price x := hg.det_price x.2

open AxK
variable [AxK.Theory]

theorem shift (x : Point) (t : K) : x + Pi.single 0 t = shiftT t x := by
  rw [shiftT_eq_add_smul, dt_eq]
  funext i
  by_cases hi : i = 0 <;> simp [hi]

theorem fixed {g : MetricSlice K} (hg : KSymM g) : invariant still (static g) := by
  rintro h hh ⟨v, x⟩
  change g (h.O *ᵥ x + Pi.single 0 (h.time v)) = h.O * g x * h.Oᵀ
  rw [shift, (hg.toric _).time]
  rcases hh with he | he | ⟨z, he⟩
  · simp [he]
  · rw [he, revM_mulVec, transpose_revM]
    exact hg.rev _
  · rw [he, rotM_mulVec, (hg.toric _).axial]

variable {g : Sheet}

theorem frozen (hg : invariant still g) (O : Radial.Mat)
    (hO : O = 1 ∨ O = revM ∨ ∃ z, O = rotM z)
    (v v' t : K) (x : Point) :
    slice g v' (shiftT t (O *ᵥ x)) = O * slice g v x * Oᵀ := by
  have ho : Oᵀ * O = 1 := by
    rcases hO with rfl | rfl | ⟨z, rfl⟩
    · simp
    · rw [transpose_revM, revM_mul_self]
    · rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
  have hp (i : Fin 3) : O i.succ 0 = 0 := by
    rcases hO with rfl | rfl | ⟨z, rfl⟩
    · simp
    · simp [revM]
    · fin_cases i <;> rfl
  rw [← shift]
  exact hg ⟨O, ho, hp, fun _ => t, fun _ => v'⟩ hO (v, x)

theorem stationary (hg : invariant still g) (hs : symmetric g) (v : K) :
    KSymM (slice g v) where
  symm x := hs (v, x)
  toric x := {
    time t := by simpa using frozen hg 1 (.inl rfl) v v t x
    axial z := by
      simpa only [shiftT_zero, rotM_mulVec] using
        frozen hg (rotM z) (.inr (.inr ⟨_, rfl⟩)) v v 0 x
  }
  rev x := by
    simpa only [ReversibleAt, shiftT_zero, revM_mulVec, transpose_revM] using
      frozen hg revM (.inr (.inl rfl)) v v 0 x

theorem slice_eq (hg : invariant still g) (v v' : K) : slice g v = slice g v' := by
  funext x
  simpa [shiftT_zero] using frozen hg 1 (.inl rfl) v' v 0 x

theorem watch {P : Roger} (hg : invariant still g) (hp : On P g) (v : K) :
    ∀ a ∈ P, Arc (fun t => slice g v (a t).2) := by
  intro a ha
  exact (hp a ha).congr (fun t _ => congrFun (slice_eq hg (a t).1 v) (a t).2)

end

/-! ## Shutter -/

section
open AxK
variable [Zoom]

theorem shutter_shell {x : Point} (hx : shutter x ≠ 0) : x ∈ shell 0.30 := by
  change |srad x - 3| ≤ _
  rw [abs_le]
  constructor
  · by_contra! h
    apply hx
    rw [shutter, K.smoothTransition.zero_of_nonpos (by karith [h]), zero_mul]
  · by_contra! h
    apply hx
    have hs : (3.3 - srad x) * 1000 ≤ 0 := by karith [h]
    rw [shutter, K.smoothTransition.zero_of_nonpos hs, mul_zero]

theorem shutter_one {x : Point} (hx : x ∈ shell 0.299) : shutter x = 1 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  rw [shutter, K.smoothTransition.one_of_one_le (by karith [hl]),
    K.smoothTransition.one_of_one_le (by karith [hr]), one_mul]

theorem shutter_price (x : Point) : Price 0 (shutter x) := by
  rw [shutter]
  rw [← zero_add (0 : ℝ)]
  exact (Price.smoothTransition _).mul (Price.smoothTransition _)

variable [AxK.Theory] [ElemTheory]

theorem shutter_arc {a : K → Point} (ha : Arc a)
    (h : ∀ t ∈ delta, High 0 (srad (a t) - srad (a 0))) :
    Arc (fun t => shutter (a t)) := by
  by_cases hz : ∀ t ∈ delta, shutter (a t) = 0
  · exact (Arc.const 0).congr (fun t ht => (hz t ht).symm)
  push Not at hz
  obtain ⟨u, hu, hne⟩ := hz
  obtain ⟨hl, hr⟩ := abs_le.mp (shutter_shell hne)
  have hp (t) (ht : t ∈ delta) : ExactPrice 0 (srad (a t)) := by
    have hx := (h t ht).sub_trans (h u hu).sub_symm
    have h1 : Low 0 (1 : K) := by zprice []
    obtain ⟨hm, hn⟩ := abs_lt.mp (hx.abs_lt h1)
    rw [abs_one] at hm hn
    have h5 : Price 0 (5 : K) := by zprice []
    refine ⟨h5.of_le (srad_nonneg _) (by karith [hr, hn]), ?_⟩
    intro e
    have := e.abs_lt h1
    rw [abs_one, abs_of_nonneg (srad_nonneg _)] at this
    karith [hl, hm, this]
  have hs (t) (ht : t ∈ delta) : ExactPrice 0 (srad (a t) ^ 2) := by
    simpa only [mul_zero] using (hp t ht).pow 2
  have hb : Arc (fun t => srad (a t) ^ 2) := by
    simp only [srad_sq]
    exact (((ha.apply 1).pow 2).add ((ha.apply 2).pow 2)).add ((ha.apply 3).pow 2)
  have hc : Arc (fun t => srad (a t)) :=
    (hb.sqrt (hs 0 zero_mem_delta).low (fun t ht =>
      (hs t ht).price.sub (hs 0 zero_mem_delta).price)).congr
      (fun _ _ => K.sqrt_sq (srad_nonneg _))
  refine (((hc.sub (.const 2.7)).mul (.const 1000)).smoothTransition ?_).mul
    ((((Arc.const 3.3).sub hc).mul (.const 1000)).smoothTransition ?_)
  all_goals
    intro t ht
    zprice [hp t ht, hp 0 zero_mem_delta]

theorem shutter_width : UniformZ 0 shutter where
  lifts := by
    have h : Lifts srad := ⟨_, model_srad⟩
    exact (((h.sub (.const 2.7)).mul (.const 1000)).smoothTransition).mul
      (((LiftsOn.const 3.3).sub h).mul (.const 1000)).smoothTransition
  hol x := by
    intro a ha hx
    refine shutter_arc ha (fun t ht => ?_)
    obtain ⟨p, hp, hd⟩ :=
      (mem_disc.mp (hx ht)).sub_trans (mem_disc.mp (hx zero_mem_delta)).sub_symm
    exact ⟨p, hp, price_srad_sub hd⟩

theorem shutter_mask {w : ℝ} {P : Roger} (hw : 0 ≤ w)
    (hp : ∀ a ∈ P, Arc (fun t => shutter (a t).2)) :
    Mask w P shutter where
  toRegular := ⟨shutter_width.mono' hw, hp⟩
  bound := shutter_price
  time t x := by rw [shutter, srad_shiftT]; rfl
  axial z x := by rw [shutter, srad_rot]; rfl
  rev x := by rw [shutter, srad_rev]; rfl

end

/-! ## Bearing the regularity cost -/

section
variable [Zoom] {w w' : ℝ} {P Q : Roger} {g : MetricSlice K}

theorem mask_compl {c : Point → K} (hc : Mask w P c) : Mask w P (1 - c) where
  toRegular := (Regular.const 1).sub hc.toRegular
  bound x := Price.one.sub (hc.bound x)
  time t x := congrArg (1 - ·) (hc.time t x)
  axial z x := congrArg (1 - ·) (hc.axial z x)
  rev x := congrArg (1 - ·) (hc.rev x)

theorem mask_needed {c : Point → K} (hc : Mask w P c)
    (hg : Stress w (needed c P) g) :
    Stress w P (c • g) := by
  have hm : Mask w (needed c P) c :=
    { hc with toRegular := hc.toRegular.mono le_rfl (fun _ ha => ha.1) }
  have h := hg.mask hm
  refine ⟨⟨h.toUniformZ, ?_⟩, h.toKSymM⟩
  intro a ha
  by_cases hn : ∃ t ∈ delta, c (a t).2 ≠ 0
  · exact h.watches a ⟨ha, hn⟩
  push Not at hn
  refine (Arc.const 0).congr fun t ht => ?_
  change 0 = c (a t).2 • g (a t).2
  rw [hn t ht, zero_smul]

variable [Request] [Design] [Forecast] [AxK.Theory] [Theory]

theorem strain (hg : Warm w P g) (hw : w ≤ w') (hP : Test P) (hQ : Q ⊆ P)
    {a : Agency} (ha : a.OK) (hs : a.Spin still) (hf : a.Feels w P w' Q)
    (h : a.Standing (static g)) :
    Stress w' Q (slice (a.load (static g)) 0) := by
  obtain ⟨he, hp⟩ := hf h (fit hg).width hg.watches
  have hb := (vacuum_width a.lam (fit hg)).mono' hw
  have hv := vacuum_on a.lam (fit hg) hP hg.watches
  have hi := hs.load_invariant h (fixed hg.toKSymM)
  exact {
    toUniformZ := (he.sub' hb).fix_fst 0
    watches := watch hi (fun b hh => (hp b hh).sub (hv b (hQ hh))) 0
    toKSymM := stationary hi (ha.load_symmetric h) 0
  }

end

/-! ## Divergence recovery

We actually solve with the blended and shuttered operator for
regularity; this is fine for divergence since we compare at a high
price to an unshuttered call. When moving the divergence we keep the
bare term of the principal operator, using the Bianchi identity there.
The possible change in cosmological constant comes into play for
the price of the residual, not (at the critical budget) its
divergence.
-/

section
variable [Zoom] {w : ℝ} {P : Roger} {g : MetricSlice K}

theorem lam_gap (hg : Warm w P g) {p : ℝ} {lam lam' : K} (hp : Price p (lam - lam')) :
    Price p (Station.ein lam g - Station.ein lam' g) := by
  intro x
  have hb := hg.bound x
  have hd := hg.det_price x
  have hi : Price 0 (g x)⁻¹ := by simpa using hb.matrix_invZ hd.low
  have hv : Price 0 (vol g x) := by
    rw [Bare.vol_eq_sqrt (hg.det_neg x)]
    simpa using hd.neg.price.sqrt
  rw [Pi.sub_apply]
  unfold Station.ein density EE.density
  rw [← smul_sub, ← EE.raise_sub, EE.einstein, EE.einstein, add_sub_add_left_eq_sub,
    ← sub_smul, sub_sub_sub_cancel_right, EE.raise]
  zprice [hb, hi, hv, hp]

theorem div_slice_load [Request] [Design] [Forecast] [ZoomTheory] [EE.Theory] [Theory]
    {a : Agency} (ha : a.OK) (h : a.Standing (static g)) (v : K) (x : Point) :
    divDen g (slice (a.load (static g)) v) x =
      divDen g (slice (a.eff (static g)) v) x := by
  have hm : IsMetricAt g x := Bare.metric h.toFit v x
  have hz : divDen g (Station.ein a.lam g) x = 0 :=
    hm.divDen_density a.lam hm.isVolumeAt
  have he : niceM (slice (a.eff (static g)) v) x :=
    Bare.nice ((ha.width h).fix_fst v) x
  have hb : niceM (Station.ein a.lam g) x :=
    Bare.nice ((vacuum_width a.lam h.toFit).fix_fst v) x
  exact ((divDen_linear g).sub he hb).trans (by rw [hz, sub_zero])

theorem div_move [ZoomTheory] [ArcTheory] (hg : Warm w P g)
    (hw : 0 ≤ w) {f f' : MetricSlice K} (hf : UniformZ w f) (hf' : UniformZ w f')
    {x : Point} {p q : ℝ}
    (hp : Price p (f - f')) (hq : Price q (divDen g f' x)) (hle : q ≤ p - w) :
    Price q (divDen g f x) := by
  have h : Regular w ∅ (f - f') := ⟨hf.sub' hf', fun _ ha => ha.elim⟩
  have hg' := hg.mono le_rfl (Set.empty_subset _)
  have he := (hg'.div_price h hw (x := x) (fun y _ => hp y)).mono hle
  change Price q (divDen g (fun y => f y - f' y) x) at he
  rw [(divDen_linear g).sub (Bare.nice hf x) (Bare.nice hf' x)] at he
  simpa only [sub_add_cancel] using he.add hq

end

/-! ## The service -/

variable [Request] [Design] [Forecast]

structure Funds (d : Dial) : Prop where
  close : d.y.crewRadius ≤ d.start - d.gain
  cover : 20 * d.gain ≤ d.y.crewFund
  cut : 20 * d.gain ≤ d.y.crewCut
  room : d.y.crewWidth ≤ d.y.B0
  win : 20 * d.gain ≤ d.y.crewWin
  paid : d.goal + 10 * d.gain ≤ d.y.crewCut
  div : d.goal + 4 * d.gain + 20 * d.gain ≤ d.y.crewCut - d.y.crewWidth

theorem Range.funds {d : Dial} (h : Range d) : Funds d where
  close := le_trans (by eprice [d.y.pos]) (sub_le_sub_right h.start _)
  cover := by eprice [d.y.pos]
  cut := by eprice [d.y.pos]
  room := by eprice [d.y.pos]
  win := by eprice [d.y.pos]
  paid := (add_le_add_left h.goal _).trans (by eprice [d.y.pos])
  div := (add_le_add_left (add_le_add_left h.goal _) _).trans (by eprice [d.y.pos])

variable [Zoom]

/-- The situation at a step of the solve. -/
structure Step (k : Keeper) (d : Dial) (A : Arena) (seed : MetricSlice K)
    (lam : K) (i : ℕ) (g : MetricSlice K) : Prop where
  hire : k.Hired d A seed lam
  index : i ≤ d.N
  ready : Eligible d A seed i g

namespace Step

variable {k : Keeper} {d : Dial} {A : Arena} {seed : MetricSlice K}
    {lam : K} {i : ℕ} {g : MetricSlice K}
    (s : k.Step d A seed lam i g)
include s

theorem funds : Funds d := s.hire.range.funds

theorem tests : k.Tests d A i := s.hire.tests i s.index

theorem width : d.width (i + 1) ∈ Set.Icc 0 d.y.crewWidth :=
  s.hire.range.width _ (Nat.succ_le_succ s.index)

omit s [Zoom] in
theorem advance : d.width i ≤ d.width (i + 1) := (d.width_mono (Nat.lt_succ_self _)).le

theorem stands {a : Agency} (hy : a.y = d.y) (hp : a.pivot = static seed) :
    a.Standing (static g) where
  toFit := {
    fit s.ready.toWarm with
    width := (fit s.ready.toWarm).width.mono' (by rw [hy]; exact advance.trans s.width.2)
  }
  close := by
    rw [hy, hp]
    exact fun x => (s.ready.close.mono s.funds.close) x.2

theorem base : k.base.Standing (static g) := s.stands s.hire.base_year s.hire.base_pivot

theorem sharp : k.sharp.Standing (static g) := s.stands s.hire.sharp_year s.hire.sharp_pivot

omit s [Request] [Design] [Forecast] in
theorem gap (m t : K) (X Y : Radial.Mat) :
    X - t • ((1 - m) • X + m • Y) =
      (1 - t) • X + t • m • (X - Y) := by
  rw [sub_smul, one_smul, sub_smul, one_smul, smul_add, smul_sub, smul_sub, smul_sub]
  abel

theorem agrees0 :
    Price d.y.crewCut (slice (k.base.load (static g)) 0 - k.load g) := by
  intro x
  rw [Pi.sub_apply, load]
  unfold slice
  rw [gap]
  apply Price.add
  · by_cases h : x ∈ shell 0.299
    · rw [shutter_one h, sub_self, zero_smul]
      exact Price.zero
    · have hx := s.hire.erases s.base (0, x) h
      exact ((Price.one.sub (shutter_price x)).smul hx).mono (zero_add _).ge
  · by_cases h : k.mask x = 0
    · rw [h, zero_smul, smul_zero]
      exact Price.zero
    · have hx := s.hire.compare _ s.base s.sharp x h
      simpa only [zero_add] using (shutter_price x).smul ((s.tests.mask.bound x).smul hx)

theorem bound : Price (20 * d.gain) (k.load g) := by
  have hb := s.hire.base.bound s.base
  rw [s.hire.base_year] at hb
  have hx : Price (20 * d.gain) (slice (k.base.load (static g)) 0) :=
    fun x => (hb.mono s.funds.cover) (0, x)
  simpa only [sub_sub_cancel] using hx.sub (s.agrees0.mono s.funds.cut)

theorem lip {g' : MetricSlice K} (hg' : Eligible d A seed i g')
    {q : ℝ} (hq : q ≤ d.ask i) (hp : Price q (g - g')) :
    Price (q + 3 * d.gain) (k.load g - k.load g') := by
  let z : k.Step d A seed lam i g' := ⟨s.hire, s.index, hg'⟩
  have h := s.hire.base.compare s.base z.base (p := q) (fun x => hp x.2)
  rw [s.hire.base_year] at h
  have ht : q + 3 * d.gain ≤ d.y.crewCut :=
    le_trans (by karith [hq, d.ask_le i, d.gain_pos]) s.funds.paid
  have hw : q + 3 * d.gain ≤ q + d.y.crewWin := by karith [s.funds.win, d.gain_pos]
  have hb : Price (q + 3 * d.gain)
      (slice (k.base.load (static g)) 0 - slice (k.base.load (static g')) 0) :=
    fun x => (h.mono (le_min ht hw)) (0, x)
  exact (s.agrees0.mono ht).sub_symm.sub_trans (hb.sub_trans (z.agrees0.mono ht))

variable [AxK.Theory] [Theory]

theorem agrees (v : K) : Price d.y.crewCut (slice (k.base.load (static g)) v - k.load g) := by
  have hi := s.hire.base_spin.load_invariant s.base (fixed s.ready.toKSymM)
  rw [slice_eq hi v 0]
  exact s.agrees0

theorem earned : k.Earned d g lam where
  standing := s.base
  agrees := s.agrees
  effective v := by
    have hb := (s.agrees v).mono s.funds.paid
    have he := lam_gap s.ready.toWarm s.hire.lambda
    change Price _ (slice (k.base.eff (static g)) v - Station.ein k.base.lam g - _) at hb
    rw [← sub_sub, sub_right_comm, ← sub_sub_sub_cancel_right _ _ (Station.ein k.base.lam g),
      sub_right_comm _ (k.load g)]
    exact hb.sub he

theorem strain_base :
    Stress (d.width (i + 1)) (needed (1 - k.mask) (A.probe (i + 1)))
      (slice (k.base.load (static g)) 0) :=
  strain s.ready.toWarm advance s.tests.test (fun _ ha => s.tests.shrinks ha.1)
    s.hire.base.toOK s.hire.base_spin s.tests.base s.base

variable [ElemTheory]

theorem stress :
    Stress (d.width (i + 1)) (A.probe (i + 1)) (k.load g) :=
  ((mask_needed (mask_compl s.tests.mask) s.strain_base).add
     (mask_needed s.tests.mask
       (strain s.ready.toWarm advance s.tests.test (fun _ ha => s.tests.shrinks ha.1)
         s.hire.sharp s.hire.sharp_spin s.tests.sharp s.sharp))).mask
    (shutter_mask s.width.1 s.tests.through)

variable [ZoomTheory] [EE.Theory] [ArcTheory]

theorem recovers {x : Point} (hx : x ∈ A.deep i) (hs : x ∈ shell 0.30)
    {q : ℝ} (hq : q ≤ d.ask i)
    (hp : ∀ y ∈ disc (d.width (i + 1)) x, Price q (Station.ein lam g y + k.load g y)) :
    Price (q + 20 * d.gain) (divDen g (k.load g) x) := by
  have ha := hq.trans (d.ask_le _)
  have ht : q ≤ d.goal + 10 * d.gain := by karith [ha, d.gain_pos]
  have hw : d.width (i + 1) ≤ k.base.y.B0 := by
    rw [s.hire.base_year]
    exact s.width.2.trans s.funds.room
  have he (y) (hy : y ∈ disc k.base.y.B0 x) : Price q (k.base.eff (static g) (0, y)) := by
    have h : Price q (k.base.eff (static g) (0, y) - (Station.ein lam g y + k.load g y)) :=
      ((s.earned.effective 0).mono ht) y
    simpa only [sub_add_cancel] using h.add (hp y (disc_anti hw hy))
  have hr := s.hire.recovers i s.index x ⟨hx, hs⟩ s.base he
  refine div_move (s.ready.toWarm.mono advance (Set.empty_subset _)) s.width.1
    s.stress.toUniformZ s.strain_base.toUniformZ s.agrees0.sub_symm ?_ ?_
  · rw [div_slice_load s.hire.base.toOK s.base]
    exact hr.mono (le_min (add_le_add_left hq _) (add_le_add_right
      (by rw [s.hire.base_year]; exact s.funds.win) _))
  · exact (add_le_add_left ha _).trans (s.funds.div.trans (sub_le_sub_left s.width.2 _))

theorem ruleAt : RuleAt d A seed lam k.load i g where
  toRegular := s.stress.toRegular
  toKSymM := s.stress.toKSymM
  bound := s.bound
  support := by
    intro x hx
    refine shutter_shell (fun h => hx ?_)
    rw [load, h, zero_smul]
  lip _ hg _ hq hp := s.lip hg hq.2 hp
  recovers _ hx hs _ hq := s.recovers hx hs hq.2

end Step
end Keeper

public theorem keeperTheory [Theory] [AxK.Theory] [ElemTheory] [ZoomTheory] [EE.Theory]
    [ArcTheory] : KeeperTheory where
  fit_static := Keeper.fit
  invariant_static := Keeper.fixed
  stationary_slice := Keeper.stationary
  slice_eq_of_still := Keeper.slice_eq
  shutter_arc := Keeper.shutter_arc
  service hk := {
    rules _ hi _ hg := Keeper.Step.ruleAt ⟨hk, hi, hg⟩
    earns hi hg := Keeper.Step.earned ⟨hk, hi, hg⟩
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Crew.theory
  SmoothBranching.ADS.Ext.Room.Crew.keeperTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew
