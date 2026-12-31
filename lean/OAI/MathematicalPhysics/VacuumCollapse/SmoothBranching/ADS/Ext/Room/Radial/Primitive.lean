module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Correction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Radial primitives

Analysis for `Pavilion`. The correction step there takes a
matrix-valued source (the impulse with a cutoff) and integrates
twice in ordinary radius. The integral changes zonal arc bounds
into possibly different ones. To test on an arc of observation
points, it suffices to find regular paths running up to them in the
radial direction, even if at other radii no such regularity holds.

We then apply this analysis in a sweep step, together with
symmetry arguments and pointwise symbol bounds, to get a
ready state update under a source regularity hypothesis (`Day`).
The other parts of the sweep proof will establish source regularity
and check accuracy of the updated state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped Matrix

variable [Zoom]

/-! ## Radial basics -/

def space (x : Point) := fun i : Fin 3 => x i.succ

def spatial (x : Point) : Point := Fin.cons 0 (space x)

theorem spatial_zero (x) : spatial x 0 = 0 := rfl

theorem spatial_succ (x) (i : Fin 3) : spatial x i.succ = x i.succ := rfl

theorem radius_sq (x) : radius x ^ 2 = space x ⬝ᵥ space x :=
  K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem radius_nonneg (x) : 0 ≤ radius x :=
  K.sqrt_nonneg _

theorem spatial_dot (x) : spatial x ⬝ᵥ spatial x = radius x ^ 2 := by
  rw [radius_sq, dotProduct, Fin.sum_univ_succ, spatial_zero, zero_mul, zero_add]
  rfl

theorem ray_eq (x) : ray x = (radius x)⁻¹ • spatial x := rfl

theorem radius_le (x) (i : Fin 3) : |space x i| ≤ radius x := by
  refine le_of_sq_le_sq ?_ (radius_nonneg _)
  rw [radius_sq, sq_abs, pow_two]
  exact Finset.single_le_sum (f := fun i => space x i * space x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

variable {x : Spot}

theorem shifted_zero (x) : shifted x 0 = x := by simp [shifted]

theorem Belt.pos (h : Belt x) : 0 < radius x.2 :=
  lt_of_lt_of_le (by norm_num) h.1

theorem Belt.shift (h : Belt x) {t : K} (ht : -1 ≤ t) :
    radius (shifted x t).2 = radius x.2 + t ∧ ray (shifted x t).2 = ray x.2 := by
  have hs : spatial (shifted x t).2 =
      (1 + t * (radius x.2)⁻¹) • spatial x.2 := by
    rw [add_smul, one_smul, mul_smul, ← ray_eq]
    funext i
    cases i using Fin.cases
    · simp only [spatial_zero, Pi.add_apply, Pi.smul_apply, ray_eq, smul_zero, add_zero]
    · rfl
  have hp := h.pos
  have hr : 0 < radius x.2 + t :=
    lt_of_lt_of_le (by norm_num) (add_le_add h.1 ht)
  have he : radius (shifted x t).2 = radius x.2 + t := by
    apply (sq_eq_sq₀ (radius_nonneg _) hr.le).mp
    rw [← spatial_dot, hs, smul_dotProduct, dotProduct_smul, spatial_dot,
      smul_eq_mul, smul_eq_mul]
    field_simp
  refine ⟨he, ?_⟩
  rw [ray_eq, hs, he, smul_smul, ray_eq]
  congr 1
  field_simp

theorem Belt.exact (h : Belt x) : ExactPrice 0 (radius x.2) := by
  zprice +sign [h.1, h.2]

theorem Belt.price_space (h : Belt x) : Price 0 (space x.2) :=
  price_pi_iff.mpr fun i => h.exact.price.of_abs_le ((radius_le _ i).trans (le_abs_self _))

theorem lifts_radius : Lifts radius := by
  unfold radius
  exact (LiftsOn.sum fun i _ => (LiftsOn.id.apply i.succ).mul
    (LiftsOn.id.apply i.succ)).sqrt

theorem lifts_ray : LiftsOn ray {y | 0 < radius y} := by
  have l : Lifts spatial := by
    refine LiftsOn.pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact .const 0
    | succ i => exact LiftsOn.id.apply i.succ
  exact ((lifts_radius.mono (Set.subset_univ _)).inv fun _ h => ne_of_gt h).smul
    (l.mono (Set.subset_univ _))

section

theorem Belt.fair_space (h : Belt x) : FairZ 0 x.2 space := by
  refine FairZ.pi' fun i => ⟨le_rfl, Hol.id.apply i.succ, fun y hy => ?_⟩
  have e := h.price_space.apply i
  change Price 0 (x.2 i.succ) at e
  change Price _ (y i.succ)
  rw [← sub_add_cancel (y i.succ) (x.2 i.succ), ← Pi.sub_apply]
  zprice [e, hy]

variable [ArcTheory] [ElemTheory]

theorem Belt.fair_radius (h : Belt x) : FairZ 0 x.2 radius := by
  have e : Low 0 (space x.2 ⬝ᵥ space x.2) := by
    rw [← radius_sq]
    zprice [h.exact]
  exact (((h.fair_space.dot h.fair_space).sqrt e).mono (by price []))

theorem Belt.fair_ray (h : Belt x) : FairZ 0 x.2 ray := by
  have s : FairZ 0 x.2 spatial := by
    refine FairZ.pi' fun i => ?_
    cases i using Fin.cases with
    | zero => exact .zero
    | succ i => exact h.fair_space.apply i
  exact ((h.fair_radius.inv h.exact.low).smul s).mono (by price [])

theorem Belt.hol_shift (h : Belt x) {w : ℝ} (hw : 0 ≤ w) (t : K) :
    Hol (fun y => shifted y t) (disc w x) := by
  have r : Hol (fun y : Spot => ray y.2) (disc w x) :=
    (h.fair_ray.mono hw).hol.comp Hol.id.snd fun _ hy => High.snd hy
  exact Hol.id.fst.pair (Hol.id.snd.add ((Hol.const t).smul r))

theorem Belt.maps_shift (h : Belt x) {w : ℝ} (hw : 0 ≤ w) {t : K} (ht : Price 0 t) :
    Set.MapsTo (fun y => shifted y t) (disc w x) (disc w (shifted x t)) := by
  intro y hy
  rw [disc_prod] at hy
  have hr : ray y.2 ∈ disc w (ray x.2) := h.fair_ray.mapsTo (by price [hw]) (by zprice [hy.2])
  change High w (shifted y t - shifted x t)
  simp only [shifted, Prod.mk_sub_mk, add_sub_add_comm, ← smul_sub]
  zprice [hy.1, hy.2, ht, hr]

end

/-! ## Sliding box integrals -/

private abbrev unit : MeasureZ K := boxZ 0 1

section

variable [IntegrationTheory] {F : K → Mat}

private theorem sliding (h : Lifts F) (e : F 1 = 0) :
    HasDifZ (fun s => integralZ unit (fun t => F (t+s))) 0 1 (-F 0) := by
  let P (s : K) := integralZ (boxZ 0 s) F
  have hd s : HasDifZ P s 1 (F s) :=
    hasDifZ_primitive h (Set.subset_univ _) ⟨0, Set.subset_univ _⟩
  have h1 : HasDifZ (fun s => P (1+s)) 0 1 (F 1) :=
    (hd 1).congr_line (Filter.Eventually.of_forall fun _ => by rw [zero_add])
  rw [e] at h1
  rw [← zero_sub]
  refine (h1.sub (hd 0)).congr (Filter.Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [boxZ_translate (h.mono (Set.subset_univ _)), zero_add, sub_eq_iff_eq_add', eq_comm]
  exact boxZ_add_k (h.mono (Set.subset_univ _))

private theorem sliding_weight (h : Lifts F) (e : F 1 = 0) :
    HasDifZ (fun s => integralZ unit (fun t => t • F (t+s))) 0 1
      (-integralZ unit F) := by
  have d := (sliding (LiftsOn.id.smul h) (by rw [e, smul_zero])).sub
    (HasDifZ.id.smul (sliding h e))
  simp only [zero_smul, neg_zero, add_zero, one_smul, zero_sub] at d
  refine d.congr (Filter.Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [← integralZ_smul, ← integralZ_sub]
  simp only [add_smul, add_sub_cancel_right]

end

/-! ## Single and double primitives -/

def single (u : Bool) (f : Sheet) (x : Spot) : Mat :=
  side u • (-integralZ (boxZ (0:K) 1) (fun t => f (shifted x (side u * t))))

def double (u : Bool) (f : Sheet) (x : Spot) : Mat :=
  SceneData.double u (slice f x.1) x.2

variable {u : Bool} {f : Sheet}

private theorem double_eq (u : Bool) (f : Sheet) (x : Spot) :
    double u f x = integralZ unit (fun t => t • f (shifted x (side u * t))) :=
  rfl

private theorem twice_side (u : Bool) : side u * side u = 1 := by cases u <;> simp [side]

private theorem end_leaves (h : Belt x) (u : Bool) : ¬ Belt (shifted x (side u)) := by
  intro hb
  obtain ⟨he, _⟩ := h.shift (t := side u) (by cases u <;> simp [side])
  rw [Belt, he] at hb
  obtain ⟨a, b⟩ := h
  cases u
  · exact (by norm_num : ¬ (2.6:K) ≤ 3.4 + -1)
      (hb.1.trans (add_le_add_left b _))
  · exact (by norm_num : ¬ (2.6:K) + 1 ≤ 3.4)
      ((add_le_add_left a _).trans hb.2)

def radial (x : Spot) : Spot := (0, ray x.2)

theorem shifted_eq (x : Spot) (t : K) : shifted x t = x + t • radial x := by
  rcases x with ⟨v, x⟩
  simp [shifted, radial, Prod.smul_mk]

private theorem shift_twice (h : Belt x) (u : Bool) :
    ∀ᶠ s in nhdsZ 0, ∀ t : K,
      shifted (x + s • side u • radial x) (side u * t) =
        shifted x (side u * (t+s)) := by
  refine ⟨0, fun s hs t => ?_⟩
  have hl : -1 ≤ s * side u := by cases u <;> simp [side] <;> zprice +sign [hs]
  have er : radial (shifted x (s * side u)) = radial x :=
    Prod.ext rfl (h.shift hl).2
  rw [smul_smul, ← shifted_eq, shifted_eq _ (side u * t), er, shifted_eq, shifted_eq,
    add_assoc, ← add_smul, mul_add, mul_comm s, add_comm (side u * s)]

theorem lifts_along (h : Lifts f) (x : Spot) (u : Bool) :
    Lifts (fun t => f (shifted x (side u * t))) := by
  simp only [shifted_eq]
  exact h.comp ((LiftsOn.const _).add
    (((LiftsOn.const _).mul LiftsOn.id).smul (LiftsOn.const _))) (fun _ _ => trivial)

theorem radial_steps [IntegrationTheory] (u : Bool)
    (h : Lifts f) (sup : ∀ y, ¬ Belt y → f y = 0) (hx : Belt x) :
    HasDifZ (single u f) x (radial x) (f x) ∧
    HasDifZ (double u f) x (radial x) (single u f x) := by
  let F := fun t => f (shifted x (side u * t))
  have hl : Lifts F := lifts_along h x u
  have he : F 1 = 0 := by simpa [F] using sup _ (end_leaves hx u)
  constructor
  · have d : HasDifZ (single u f) x (side u • radial x) (side u • - -F 0) := by
      refine ((sliding hl he).neg.const_smul (side u)).congr_line ?_
      filter_upwards [shift_twice hx u] with s hs
      simp only [smul_eq_mul, mul_one, zero_add, single, hs, F]
    simpa only [smul_smul, twice_side, one_smul, F, mul_zero, shifted_zero, neg_neg] using
      d.dir_smul (side u)
  · have d : HasDifZ (double u f) x (side u • radial x) (-integralZ unit F) := by
      refine (sliding_weight hl he).congr_line ?_
      filter_upwards [shift_twice hx u] with s hs
      simp only [smul_eq_mul, mul_one, zero_add, double_eq, hs, F]
    simpa only [smul_smul, twice_side, one_smul, single, F, unit] using d.dir_smul (side u)

private theorem unit_set : unit.set = Set.Icc 0 1 := by
  rw [unit, boxZ_set_k, Set.uIcc_of_le zero_le_one]

private theorem price_unit {t} (ht : t ∈ unit.set) : Price 0 t := by
  rw [unit_set] at ht
  zprice +sign [ht.1, ht.2]

theorem double_price [IntegrationTheory] [GenericAPI.BoundTheory] (u : Bool) {q : ℝ}
    (h : Lifts f) (l : small q f) : small q (double u f) := by
  intro x
  rw [double_eq]
  have hm : Price 0 unit.mass := by
    rw [unit, boxZ_mass, Cart.content_k, sub_zero]
    exact .one
  rw [← zero_add q]
  exact price_integralZ_finite hm (.smul .id ((lifts_along h x u).mono (Set.subset_univ _)))
    (fun t ht => ((price_unit ht).smul (l _)).mono (by price []))

private def region := {x : Spot | 0 < radius x.2}

variable [IntegrationTheory]

private theorem primitive_lifts (u : Bool) (h : Lifts f) :
    LiftsOn (single u f) region ∧ LiftsOn (double u f) region := by
  have hf : LiftsOn (fun z : Spot × K => f (shifted z.1 (side u * z.2)))
      {z | z.1 ∈ region ∧ z.2 ∈ unit.set} :=
    h.comp (.pair (.fst (.fst .id)) (.add (.snd (.fst .id))
      (.smul (.mul (.const _) (.snd .id)) (lifts_ray.comp (.snd (.fst .id))
        (fun _ hz => hz.1))))) fun _ _ => trivial
  exact ⟨.smul (.const _) (liftsOn_boxZ (.const _) (.const _) hf).neg,
    liftsOn_boxZ (.const _) (.const _) ((LiftsOn.id.snd).smul hf)⟩

theorem primitive_hol [ArcTheory] [ElemTheory] (u : Bool) {w : ℝ} (hw : 0 ≤ w)
    (hf : UniformZ w f) (hx : Belt x) :
    Hol (single u f) (disc w x) ∧ Hol (double u f) (disc w x) := by
  have ht (t : K) (ht : t ∈ unit.set) :
      Hol (fun y => f (shifted y (side u * t))) (disc w x) :=
    (hf.hol _).comp (hx.hol_shift hw _) (hx.maps_shift hw
      (by cases u <;> unfold side <;> simp <;> zprice [price_unit ht]))
  have hl y := (lifts_along hf.lifts y u).mono (Set.subset_univ unit.set)
  constructor
  · intro a ha ham
    exact (Arc.const _).smul (arc_integralZ_finite
      (fun t h => ht t h ha ham) (fun _ _ => hl _)).neg
  · intro a ha ham
    exact arc_integralZ_finite (fun t h => (Arc.const _).smul (ht t h ha ham))
      (fun _ _ => .smul .id (hl _))

omit [IntegrationTheory] in
theorem primitive_vanish
    (h : ∀ t ∈ Set.Icc (0:K) 1, f (shifted x (side u * t)) = 0) :
    single u f x = 0 ∧ double u f x = 0 := by
  constructor
  · rw [single, integralZ_congr (g := fun _ => 0)
      (fun t ht => h t (unit_set ▸ ht)), integralZ_zero, neg_zero, smul_zero]
  · rw [double_eq, integralZ_congr (g := fun _ => 0), integralZ_zero]
    intro t ht
    beta_reduce
    rw [h t (unit_set ▸ ht), smul_zero]

/-! ## Motion of paths -/

variable [ArcTheory] [ElemTheory] {w : ℝ}

/-- Along a path in the belt, with signed displacement `d` and
velocity `v`, differentiate the combination
`double - d • single`. This transports the double primitive from
clearance at the start to its value at the end. -/
theorem transport
    (hw : 0 ≤ w) (hf : UniformZ w f) (sup : ∀ y, ¬ Belt y → f y = 0)
    (hx : Belt x) {d v : K → K}
    (ld : LiftsOn d (Set.Icc 0 1)) (lv : LiftsOn v (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo 0 1, HasDifZ d t 1 (v t))
    (hb : ∀ t ∈ Set.Icc (0:K) 1, Belt (shifted x (d t)))
    (hr : ∀ t ∈ Set.Icc (0:K) 1, -1 ≤ d t)
    (start : ∀ t ∈ Set.Icc (0:K) 1, f (shifted (shifted x (d 0)) (side u * t)) = 0)
    (stop : d 1 = 0) :
    integralZ (boxZ (0:K) 1) (fun t => -(d t • v t • f (shifted x (d t)))) =
      double u f x := by
  let y t := shifted x (d t)
  let z t := double u f (y t) - d t • single u f (y t)
  have e : double u f x = z 1 - z 0 := by
    obtain ⟨a, b⟩ := primitive_vanish start
    simp [z, y, stop, a, b, shifted_zero]
  rw [e]
  have ly : LiftsOn y (Set.Icc 0 1) :=
    .pair (.const _) (.add (.const _) (ld.smul (.const _)))
  apply integralZ_eq_sub
  · rw [Set.uIcc_of_le zero_le_one]
    obtain ⟨a, b⟩ := primitive_lifts u hf.lifts
    have ym : Set.MapsTo y (Set.Icc 0 1) region := fun t ht => (hb t ht).pos
    exact (b.comp ly ym).sub (ld.smul (a.comp ly ym))
  · rw [Set.uIcc_of_le zero_le_one]
    exact (ld.smul (lv.smul (hf.lifts.comp ly fun _ _ => trivial))).neg
  rw [Set.uIoo_of_le zero_le_one]
  intro t ht
  have ti := Set.Ioo_subset_Icc_self ht
  have hy : Belt (y t) := hb t ti
  have dy : HasDifZ y t 1 (v t • radial (y t)) := by
    have r : radial (y t) = radial x := Prod.ext rfl (hx.shift (hr t ti)).2
    rw [r]
    simp only [y, shifted_eq]
    simpa using (HasDifZ.const x).add ((hd t ht).smul (HasDifZ.const (radial x)))
  obtain ⟨a, b⟩ := radial_steps u hf.lifts sup hy
  obtain ⟨sa, sb⟩ := primitive_hol u hw hf hy
  have l := (dy.comp (g := double u f) ⟨_, sb⟩).sub
    ((hd t ht).smul (dy.comp (g := single u f) ⟨_, sa⟩))
  rw [(a.dir_smul (v t)).difZ, (b.dir_smul (v t)).difZ, ← sub_sub, sub_self, zero_sub] at l
  exact l

end

section
open ZoomCalc

/-! ## Reachable arcs -/

variable [Zoom]

def patch (u : Bool) (p : Pattern K Spot) (f : Sheet) : Sheet :=
  fun x => p.put x • double u f x

structure Source (w : ℝ) (p : Pattern K Spot) (P : Paths) (f : Sheet) : Prop where
  width : 0 ≤ w
  broad : UniformZ w f
  belt (x) : ¬ Belt x → f x = 0
  vanish (x) : p.take x = 0 → f x = 0
  path (a) (ha : a ∈ P) : Arc (p.take ∘ a) → Arc (f ∘ a)

variable {u : Bool} {p : Pattern K Spot} {f : Sheet} {w : ℝ} {P : Paths}

theorem Source.zero (h : Source w p P f) {x} (hx : x ∈ dormant u p) :
    patch u p f x = 0 := by
  rcases hx with e|e
  · rw [patch, e, zero_smul]
  · rw [patch, (primitive_vanish (fun _ ht => h.vanish _ (e _ ht))).2, smul_zero]

section
variable [IntegrationTheory] [ArcTheory] [ElemTheory]

/-- Arc estimates by travel. -/
theorem Source.arc (h : Source w p P f) {a} (ha : reach u p P a) :
    Arc (patch u p f ∘ a) := by
  rcases ha with hz|⟨hb, hp, d, v, r⟩
  · exact (Arc.const 0).congr fun _ hs => (h.zero (hz hs)).symm
  refine hp.smul (show Arc (double u f ∘ a) from ?_)
  let F s t := -(d s t • v s t • f (shifted (a s) (d s t)))
  have g : Arc (fun s => integralZ unit (F s)) := by
    apply arc_integralZ_finite
    · rw [unit_set]
      intro t ht
      refine ((r.arc t ht).smul ((r.arcVel t ht).smul ?_)).neg
      rcases r.test t ht with hm|hm
      · exact h.path _ hm (r.arcTake t ht)
      · exact (Arc.const 0).congr fun _ hs => (h.vanish _ (hm _ hs)).symm
    · rw [unit_set]
      intro s hs
      exact ((r.lifts s hs).smul ((r.liftsVel s hs).smul (h.broad.lifts.comp
        (.pair (.const _) (.add (.const _) ((r.lifts s hs).smul (.const _))))
        (fun _ _ => trivial)))).neg
  exact g.congr fun s hs => transport h.width h.broad h.belt (hb hs)
    (r.lifts s hs) (r.liftsVel s hs) (r.velocity s hs)
    (fun _ ht => r.belt _ ht s hs) (fun _ ht => r.forward s hs _ ht)
    (fun _ ht => h.vanish _ (r.start s hs _ ht)) (r.stop s hs)

theorem Source.uniform (h : Source w p P f) (hp : UniformZ w p.put)
    (hb : ∀ x, p.put x ≠ 0 → Belt x) (u : Bool) : UniformZ w (patch u p f) where
  lifts := by
    have r : Lifts (fun x : Spot => radius x.2) :=
      lifts_radius.comp (.snd .id) fun _ _ => trivial
    refine LiftsOn.glue₂ (DetectOn.lt (.const 0) r) (DetectOn.lt r (.const 1))
      (fun _ _ => (lt_or_ge 0 _).imp_right fun e => e.trans_lt zero_lt_one) ?_ ?_
    · exact (hp.lifts.mono (Set.subset_univ _)).smul
        ((primitive_lifts u h.broad.lifts).2.mono fun _ e => e.2)
    · refine (LiftsOn.const 0).congr fun x hx => ?_
      have e : p.put x = 0 := by
        by_contra hn
        exact not_lt_of_ge ((by norm_num : (1:K) ≤ 2.6).trans (hb x hn).1) hx.2
      exact (h.zero (.inl e)).symm
  hol x := by
    by_cases q : ∃ y ∈ disc w x, p.put y ≠ 0
    · obtain ⟨y, hy, hne⟩ := q
      rw [← disc_eq hy]
      exact (hp.hol y).smul (primitive_hol u h.width h.broad (hb y hne)).2
    · push Not at q
      exact (Hol.const 0).congr fun _ hy => (h.zero (.inl (q _ hy))).symm

end

theorem Source.nn [IntegrationTheory] (h : Source w p P f)
    (u : Bool) (s : Strip) (v : K)
    (hz : ∀ x ∈ s.zone, NearZ x s.zone)
    (hb : ∀ x ∈ s.zone, Belt (v, x))
    (hn : ∀ x ∈ s.zone, s.n x = ray x)
    (hp : ∀ x ∈ s.zone, p.put (v, x) = 1)
    (x) (hx : x ∈ s.zone) :
    s.N (s.N (slice (patch u p f) v)) x = f (v, x) := by
  have a {g : Sheet} {x : Point} {z} (hx : x ∈ s.zone)
      (d : HasDifZ g (v, x) (radial (v, x)) z) :
      s.N (slice g v) x = z := by
    rw [Strip.N, hn x hx]
    exact (d.congr_line (Filter.Eventually.of_forall fun t => by
      simp [slice, radial, Prod.smul_mk])).difZ
  have e y hy := radial_steps u h.broad.lifts h.belt (hb y hy)
  refine Eq.trans ?_ (a hx (e x hx).1)
  apply difZ_congr
  filter_upwards [show s.zone ∈ nhdsZ x from hz x hx] with y hy
  refine Eq.trans ?_ (a hy (e y hy).2)
  apply difZ_congr
  filter_upwards [show s.zone ∈ nhdsZ y from hz y hy] with z hz'
  rw [slice, slice, patch, hp z hz', one_smul]

end

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-! ## Turns

Compatibility with the symmetries in `Pavilion`. Covariance
of the double primitives is just linearity; on the input side we
check also gauge covariance. Everything is slice-wise: even when
the spectator is changed arbitrarily by the symmetry, it is fixed
while differentiating or integrating.
-/

namespace Turn
open scoped TensorRing.Gen

variable (h : Turn)

/-- Push matrix components. -/
def push : Mat →ₗ[K] Mat where
  toFun A := h.O * A * h.Oᵀ
  map_add' := by intros; rw [mul_add, add_mul]
  map_smul' := by intros; simp

theorem push_eq (A) : h.push A = h.O * A * h.Oᵀ := rfl

theorem orth' : h.O * h.Oᵀ = 1 := mul_eq_one_comm.mp h.orth

theorem column (i j) :
    (∑ a, h.O a i * h.O a j) = if i = j then 1 else 0 := by
  change (h.Oᵀ * h.O) i j = _
  rw [h.orth, Matrix.one_apply]

theorem inv : h.O⁻¹ = h.Oᵀ := Matrix.inv_eq_left_inv h.orth

theorem back (x : Point) : h.Oᵀ *ᵥ (h.O *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, h.orth, Matrix.one_mulVec]

theorem forth (x : Point) : h.O *ᵥ (h.Oᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, h.orth', Matrix.one_mulVec]

theorem dot (x y : Point) : (h.O *ᵥ x) ⬝ᵥ (h.O *ᵥ y) = x ⬝ᵥ y := by
  unfold Matrix.mulVec dotProduct
  tensor_ring! [h.column]

theorem vec (A x) : h.push A *ᵥ (h.O *ᵥ x) = h.O *ᵥ (A *ᵥ x) := by
  rw [push_eq, ← Matrix.mulVec_mulVec, h.back, Matrix.mulVec_mulVec]

theorem mul (A B) : h.push A * h.push B = h.push (A * B) := by
  simp only [push_eq, ← mul_assoc]
  rw [mul_assoc (h.O * A), h.orth, mul_one]

theorem det (A) : (h.push A).det = A.det := by
  rw [push_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    h.orth', Matrix.det_one, one_mul]

theorem push_inv (A) : (h.push A)⁻¹ = h.push A⁻¹ := by
  rw [push_eq, push_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, h.inv,
    Matrix.inv_eq_left_inv h.orth', ← mul_assoc]

private theorem off (j : Fin 3) : h.O 0 j.succ = 0 := by
  have e a := h.column 0 a
  simp only [Fin.sum_univ_succ, h.preserve, zero_mul, Finset.sum_const_zero, add_zero] at e
  have hp : h.O 0 0 ≠ 0 := by
    intro hz
    have e0 := (e 0).trans (ite_eq_left rfl)
    rw [hz, zero_mul] at e0
    exact zero_ne_one e0
  exact (mul_eq_zero.mp ((e j.succ).trans (ite_eq_right j.succ_ne_zero.symm))).resolve_left hp

theorem spatial_act (x) : spatial (h.act x).2 = h.O *ᵥ spatial x.2 := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp [spatial_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h.off]
  | succ i =>
    simp [spatial_succ, act, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h.preserve]

theorem radius_act (x) : radius (h.act x).2 = radius x.2 := by
  rw [← sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _), ← spatial_dot, ← spatial_dot,
    spatial_act, dot]

theorem ray_act (x) : ray (h.act x).2 = h.O *ᵥ ray x.2 := by
  rw [ray_eq, radius_act, spatial_act, ray_eq, Matrix.mulVec_smul]

theorem shifted_act (x) (t) : shifted (h.act x) t = h.act (shifted x t) := by
  rw [shifted, ray_act]
  simp only [act, shifted, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [add_right_comm]

theorem act_add (x) (d : Point) :
    h.act (x.1, x.2 + d) = ((h.act x).1, (h.act x).2 + h.O *ᵥ d) := by
  simp only [act, Matrix.mulVec_add]
  rw [add_right_comm]

theorem price : Price 0 h.O := by
  refine price_matrix_iff.mpr fun i j => ?_
  refine (Price.one (A := K)).of_abs_le ?_
  rw [abs_one]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [sq_abs, pow_two, one_pow, ← show (∑ a, h.O a j * h.O a j) = 1 from
    (h.column _ _).trans (ite_eq_left rfl)]
  exact Finset.single_le_sum (f := fun i => h.O i j * h.O i j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Points hot on both sides. -/
def both (U : Set Spot) := {x | x ∈ U ∧ h.act x ∈ U}

theorem both_wide {U : Set Spot} {w : ℝ} (s : ∀ x ∈ U, disc w x ⊆ U)
    (x) (hx : x ∈ h.both U) :
    NearZ x.2 {y | (x.1, y) ∈ h.both U} := by
  refine ⟨w, fun y hy => ⟨s _ hx.1 ?_, s _ hx.2 ?_⟩⟩
  · rw [disc_prod]
    exact ⟨by simp, hy⟩
  · rw [← add_sub_cancel x.2 y, h.act_add, disc_prod]
    refine ⟨by simp, ?_⟩
    change High w (_ + _ - _)
    rw [add_sub_cancel_left]
    zprice [hy, h.price]

/-- Covariance of a field on the both-hot set. -/
def law (U : Set Spot) (g : Sheet) := ∀ x ∈ U, g (h.act x) = h.push (g x)

def vectorLaw (U : Set Spot) (f : Spot → Point) := ∀ x ∈ U, f (h.act x) = h.O *ᵥ f x

/-- Push a third order tensor. -/
def cube (v : Fin 4 → Mat) (i : Fin 4) := ∑ j, h.O i j • h.push (v j)

private theorem cube_apply (v : Fin 4 → Mat) (i k l : Fin 4) :
    h.cube v i k l =
      ∑ a, h.O i a * ∑ b, h.O k b * ∑ c, h.O l c * v a b c := by
  simp only [cube, push_eq, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  tensor_ring!

variable {U : Set Spot} {x : Spot}

open EE.Spot

theorem difZ_law [ArcTheory] {A : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : Spot → A}
    (hx : NearZ x.2 {y | (x.1, y) ∈ U})
    (L : A →ₗ[K] A) (hg : ∀ y ∈ U, g (h.act y) = L (g y))
    (s : HolAt (slice g x.1) x.2) (d : Point) :
    difZ (slice g (h.act x).1) (h.act x).2 (h.O *ᵥ d) = L (difZ (slice g x.1) x.2 d) := by
  refine HasDifZ.difZ (((s.hasDifZ d).linear L).congr_line ?_)
  filter_upwards [(limZ_line x.2 d).tendsto.eventually
    (show ∀ᶠ y in nhdsZ x.2, (x.1, y) ∈ U from hx)] with t ht
  simp only [slice, ← hg _ ht, h.act_add, Matrix.mulVec_smul]

theorem dm_law [ArcTheory] {g : Sheet}
    (hx : NearZ x.2 {y | (x.1, y) ∈ U})
    (hg : h.law U g) (s : HolAt (slice g x.1) x.2)
    (s' : HolAt (slice g (h.act x).1) (h.act x).2) :
    dm (slice g (h.act x).1) (h.act x).2 = h.cube (dm (slice g x.1) x.2) := by
  rw [Strip.dm_eq s', Strip.dm_eq s]
  funext i
  rw [Cal.D_zoom, ← h.forth (Pi.single i 1), h.difZ_law hx h.push hg s, Strip.difZ_sum_D s]
  simp only [map_sum, map_smul, Matrix.mulVec_single_one, cube]
  rfl

private def arr (a : Fin 4 → Mat) := fun i j k => a i j k

private theorem christ (u : Mat) (v : Fin 4 → Mat) :
    EE.christ (h.push u) (h.cube v) =
      arr (h.cube (fun i => Matrix.of (EE.christ u v i))) := by
  funext i j k
  simp only [arr, cube_apply, Matrix.of_apply, EE.christ, push_eq, Matrix.mul_apply,
    Matrix.transpose_apply]
  tensor_ring! [h.column]

private theorem trace (u : Mat) (v v' : Fin 4 → Mat) :
    DeT.trace (h.push u) (arr (h.cube v) - arr (h.cube v')) =
      h.O *ᵥ DeT.trace u (arr v - arr v') := by
  funext i
  simp only [DeT.trace, Matrix.mulVec, dotProduct, Pi.sub_apply, arr, cube_apply, push_eq,
    Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring! [h.column]

theorem gauge_law [ArcTheory] {g bg : Sheet}
    (hx : x ∈ U) (hn : NearZ x.2 {y | (x.1, y) ∈ U})
    (hg : h.law U g) (hb : h.law U bg)
    (sg : HolAt (slice g x.1) x.2)
    (sg' : HolAt (slice g (h.act x).1) (h.act x).2)
    (sb : HolAt (slice bg x.1) x.2)
    (sb' : HolAt (slice bg (h.act x).1) (h.act x).2) :
    DeT.w (slice g (h.act x).1) (slice bg (h.act x).1) (h.act x).2 =
      h.O *ᵥ DeT.w (slice g x.1) (slice bg x.1) x.2 := by
  unfold DeT.w EE.Spot.christ
  rw [h.dm_law hn hg sg sg', h.dm_law hn hb sb sb',
    show slice g (h.act x).1 (h.act x).2 = _ from hg _ hx,
    show slice bg (h.act x).1 (h.act x).2 = _ from hb _ hx,
    push_inv, push_inv, h.christ, h.christ, h.trace, h.vec]
  rfl

theorem sq (A) (c : Point) :
    Strip.sq (h.push A) (h.O *ᵥ c) = Strip.sq A c := by
  rw [Strip.sq, push_inv, vec, dot, Strip.sq]

theorem pair (A B) : EE.pair (h.push A) (h.push B) = EE.pair A B := by
  simp only [EE.pair, push_eq, Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring! [h.column]

theorem sym (v w) : EE.sym (h.O *ᵥ v) (h.O *ᵥ w) = h.push (EE.sym v w) := by
  ext
  simp only [EE.sym, push_eq, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  tensor_ring!

theorem rev (g u A) : EE.rev (h.push g) (h.push u) (h.push A) = h.push (EE.rev g u A) := by
  unfold EE.rev
  rw [map_sub, map_smul, pair]

end Turn

/-- Pointwise impulse. -/
def kick (A : Mat) (c : Point) (F : Mat) (v : Point) :=
  (Jet.mk A 0 0).strike c F v

theorem kick_eq (A c F v) :
    kick A c F v =
      (Strip.sq A c)⁻¹ •
        ((-(K.sqrt |A.det|)⁻¹) • EE.rev A A⁻¹ (EE.raise A F) + EE.sym c v) :=
  rfl

theorem Turn.kick_act (h : Turn) (A c F v) :
    kick (h.push A) (h.O *ᵥ c) (h.push F) (h.O *ᵥ v) = h.push (kick A c F v) := by
  rw [kick_eq, kick_eq, h.sq, h.det, h.push_inv, EE.raise, EE.raise, h.mul, h.mul, h.rev, h.sym,
    map_smul, map_add, map_smul]

theorem kick_symm {A F : Mat} (h : A.IsSymm) (hf : F.IsSymm) (c v) :
    (kick A c F v).IsSymm := by
  rw [kick_eq, EE.rev]
  refine Matrix.IsSymm.smul (.add (.smul (.sub ?_ (.smul h _)) _) ?_) _
  · unfold Matrix.IsSymm EE.raise
    rw [Matrix.transpose_mul, Matrix.transpose_mul, h.eq, hf.eq, mul_assoc]
  · exact Matrix.IsSymm.ext fun i j => by
      simp only [EE.sym, Matrix.of_apply]
      ring

namespace Scheme

variable (S : Scheme)

def gapSheet (g : Sheet) (x : Spot) := S.gap g x.1 x.2

/-- Radial derivative of the gauge gap. -/
def gapN (g : Sheet) (x : Spot) := difZ (S.gap g x.1) x.2 (ray x.2)

def impulse (i : ℕ) (g : Sheet) (x : Spot) :=
  kick (g x) ((S.pattern i).conormal x) (- S.error g x) (- S.gapN g x)

def force (i : ℕ) (g : Sheet) (x : Spot) :=
  (S.pattern i).take x • S.impulse i g x

def patchAt (i : ℕ) (g : Sheet) :=
  patch S.upper (S.pattern i) (S.force i g)

theorem run_next (i) :
    S.run (i+1) = S.run i + S.patchAt i (S.run i) :=
  rfl

end Scheme

theorem patch_symm {f : Sheet} (h : symmetric f) (u p) :
    symmetric (patch u p f) := by
  intro x
  rw [patch, double_eq]
  apply Matrix.IsSymm.smul
  let L : Mat →ₗ[K] Mat :=
    { toFun := Matrix.transpose, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply Eq.trans (map_integralZ _ _ L)
  exact integralZ_congr fun t _ => Matrix.IsSymm.smul (h _) _

theorem patch_invariant {G : Set Turn} {p : Pattern K Spot}
    (hp : ∀ h ∈ G, ∀ x, p.put (h.act x) = p.put x)
    {f : Sheet} (hf : invariant G f) (u) :
    invariant G (patch u p f) := by
  intro h hh x
  rw [← Turn.push_eq, patch, patch, hp h hh, map_smul, double_eq, double_eq, map_integralZ]
  congr 1
  refine integralZ_congr fun t _ => ?_
  rw [map_smul, Turn.push_eq, Turn.shifted_act, hf h hh]

/-! ## Application during a sweep

Throughout, `Trial` packages the induction hypotheses and laws.
In this file we address pointwise bounds, gauge covariance, and the
ready state update assuming regularity of the source. Other files
handle regularity of the impulse and its real renderer, and the
improvement on short strips.
-/

open EE.Spot

structure Trial (S : Scheme) (a : Agenda) (i : ℕ) (g : Sheet) : Prop where
  laws : SweepLaw S a
  turn : i < S.turns
  now : Ready S a i g
  acc : Accurate S (a.stage i).zone (a.scale.price i) g

variable {S : Scheme} {a : Agenda} {i : ℕ} {g : Sheet} {x : Spot}

theorem holAt_slice {X : Type} [Arcs X] {f : Spot → X} {w : ℝ}
    (hf : Hol f (disc w x)) :
    HolAt (slice f x.1) x.2 :=
  ⟨w, hf.comp ((Hol.const _).pair Hol.id) (by rw [disc_prod]; exact fun _ hy => ⟨by simp, hy⟩)⟩

namespace Trial
variable (t : Trial S a i g)
include t

theorem law : CorrectionLaw S a i :=
  t.laws.correction i t.turn

theorem layout : Layout a.scale (a.stage i) (a.stage (i+1)) (a.sleeves i)
    S.upper (S.pattern i) :=
  t.law.layout

theorem start : 0 < a.scale.start := by
  price [t.laws.scale.start, t.laws.scale.fee, t.laws.scale.width]

theorem payments : a.scale.start ≤ a.scale.price i := by
  have h : 0 ≤ i * a.scale.fee := mul_nonneg (Nat.cast_nonneg _) t.laws.scale.fee.le
  exact le_min t.laws.scale.goal (le_add_of_nonneg_right h)

theorem seed_path : tracked (a.sleeves i).paths S.seed := by
  intro b hb
  have chain (n : ℕ) (hn : n ≤ S.turns) : (a.stage n).probes ⊆ (a.stage 0).probes := by
    induction n with
    | zero => exact subset_rfl
    | succ n ih =>
      exact (t.laws.correction n hn).layout.shrinks.trans (ih (by omega))
  exact t.laws.ready.probe b (chain i t.turn.le (t.layout.old hb))

theorem now_path : tracked (a.sleeves i).paths g :=
  fun b hb => t.now.probe b (t.layout.old hb)

theorem hol {X : Type} [Arcs X] {f : Spot → X} (hf : tracked (a.sleeves i).paths f)
    (hx : x ∈ (a.sleeves i).hot) : Hol f (disc a.scale.width x) :=
  fun b hb hm => hf b (t.layout.broad hx hb hm)

def jet (g : Sheet) (x : Spot) := Jet.ofField (slice g x.1) x.2

theorem seed_safe (hx : x ∈ (a.sleeves i).hot) :
    Jet.Safe 0 (jet S.seed x) ((S.pattern i).conormal x) :=
  ⟨le_rfl, (t.law.seedTame.pay x hx).mono (by price []), t.laws.ready.symm x,
    t.law.seedTame.det x hx, (t.layout.conormalPrice x hx).mono (by price []),
    t.law.normal x hx⟩

theorem safe_of_ready {j} {g' : Sheet} (hg : Ready S a j g') (hx : x ∈ (a.sleeves i).hot) :
    Jet.Safe 0 (jet g' x) ((S.pattern i).conormal x) :=
  Jet.safe_of_close (t.seed_safe hx) (hg.symm x) (by price [t.start]) (hg.close x)

theorem safe (hx : x ∈ (a.sleeves i).hot) :
    Jet.Safe 0 (jet g x) ((S.pattern i).conormal x) :=
  t.safe_of_ready t.now hx

theorem residual_price (hx : x ∈ (a.sleeves i).hot) :
    Price (a.scale.price i) (S.error g x) :=
  t.acc.residual x (t.layout.hotZone hx)

variable [Cal.ZoomTheory] [ArcTheory]

omit [ArcTheory] in
theorem gap_hol (hx : x ∈ (a.sleeves i).hot) :
    HolAt (S.gap g x.1) x.2 := by
  have b := Cal.niceM_zoom.mpr (holAt_slice (t.hol t.law.bgArc hx))
  have d := (t.law.bgTame.det x hx).ne_zero
  exact (Cal.niceV_zoom.mp (Jet.nice_w
    (Cal.niceM_zoom.mpr (holAt_slice (t.hol t.now_path hx))) (t.safe hx).det.ne_zero b d)).sub
    (Cal.niceV_zoom.mp (Jet.nice_w
      (Cal.niceM_zoom.mpr (holAt_slice (t.hol t.seed_path hx)))
      (t.seed_safe hx).det.ne_zero b d))

variable [ElemTheory]
theorem gapN_price (hx : x ∈ (a.sleeves i).hot) :
    Price (a.scale.price i) (S.gapN g x) := by
  have d := t.acc.gauge_d x.1 x.2 (t.layout.hotZone hx)
  rw [Strip.dv_eq (t.gap_hol hx)] at d
  exact (Strip.price_difZ (t.gap_hol hx)
    (t.layout.belt _ hx).fair_ray.price d.apply).mono (by price [])

theorem impulse_price (hx : x ∈ (a.sleeves i).hot) :
    Price (a.scale.price i) (S.impulse i g x) :=
  ((t.safe hx).strike (t.residual_price hx).neg (t.gapN_price hx).neg).mono (by price [])

theorem force_price : small (a.scale.price i) (S.force i g) := by
  intro x
  by_cases h : (S.pattern i).take x = 0
  · rw [Scheme.force, h, zero_smul]
    exact .zero
  exact ((t.layout.takePrice x).smul
    (t.impulse_price (t.layout.takeSupp x h))).mono (by price [])

omit [ElemTheory]

variable {h : Turn}

omit [Cal.ZoomTheory] in
theorem gap_law (hh : h ∈ a.group) :
    h.vectorLaw (h.both (a.sleeves i).hot) (S.gapSheet g) := by
  intro x hx
  have hn := h.both_wide t.layout.stable x hx
  have hb : h.law (h.both (a.sleeves i).hot) S.background :=
    fun y hy => (t.law.turns h hh).background y hy.1 hy.2
  have l (g : Sheet) (iv : invariant a.group g) (p : tracked (a.sleeves i).paths g) :=
    h.gauge_law hx hn (fun y _ => iv h hh y) hb
      (holAt_slice (t.hol p hx.1)) (holAt_slice (t.hol p hx.2))
      (holAt_slice (t.hol t.law.bgArc hx.1)) (holAt_slice (t.hol t.law.bgArc hx.2))
  simp only [Scheme.gapSheet, Scheme.gap, gaugeGap, Pi.sub_apply]
  rw [Matrix.mulVec_sub, l _ t.now.invariant t.now_path, l _ t.laws.ready.invariant t.seed_path]

theorem gapN_law (hh : h ∈ a.group) :
    h.vectorLaw (h.both (a.sleeves i).hot) (S.gapN g) := by
  intro x hx
  rw [Scheme.gapN, h.ray_act]
  exact h.difZ_law (h.both_wide t.layout.stable x hx) h.O.mulVecLin
    (t.gap_law hh) (t.gap_hol hx.1) _

theorem impulse_law (hh : h ∈ a.group) :
    h.law (h.both (a.sleeves i).hot) (S.impulse i g) := by
  intro x hx
  rw [Scheme.impulse, t.now.invariant h hh x, (t.law.turns h hh).conormal x hx.1 hx.2,
    t.law.equivariance g t.now h hh x hx.1 hx.2, ← h.push_eq, ← h.push_eq, ← map_neg,
    t.gapN_law hh x hx, ← Matrix.mulVec_neg, Turn.kick_act, Scheme.impulse]

theorem force_invariant : invariant a.group (S.force i g) := by
  intro h hh x
  have e := (t.law.turns h hh).take x
  rw [Scheme.force, Scheme.force, e, ← h.push_eq, map_smul]
  by_cases hp : (S.pattern i).take x = 0
  · rw [hp, zero_smul, zero_smul]
  rw [t.impulse_law hh x
    ⟨t.layout.takeSupp x hp, t.layout.takeSupp _ (e ▸ hp)⟩]

theorem patch_invariant : invariant a.group (S.patchAt i g) :=
  Radial.patch_invariant (fun h hh => (t.law.turns h hh).put) t.force_invariant _

omit [Cal.ZoomTheory] [ArcTheory]

theorem force_symm : symmetric (S.force i g) := by
  intro x
  by_cases h : (S.pattern i).take x = 0
  · rw [Scheme.force, h, zero_smul]
    exact Matrix.isSymm_zero
  exact (kick_symm (t.now.symm x)
    (t.law.symm g t.now x (t.layout.takeSupp x h)).neg _ _).smul _

theorem patch_symm : symmetric (S.patchAt i g) :=
  Radial.patch_symm t.force_symm _ _

end Trial

/-! ## The ready state update -/

structure Day (S : Scheme) (a : Agenda) (i : ℕ) (g : Sheet) : Prop extends Trial S a i g where
  source : Source a.scale.width (S.pattern i) (a.sleeves i).paths (S.force i g)

namespace Day

variable [ArcTheory] [ElemTheory] [IntegrationTheory] (d : Day S a i g)
include d

theorem uniform : UniformZ a.scale.width (S.patchAt i g) :=
  d.source.uniform d.toTrial.layout.put d.toTrial.layout.putSupp _

theorem probes : tracked (a.stage (i+1)).probes (S.patchAt i g) := by
  intro b hb
  rcases d.toTrial.layout.moves b hb with h | ⟨ha, x, hm⟩
  · exact d.source.arc h
  · exact d.uniform.hol x ha hm

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem cold (v x) (hx : (v, x) ∈ (a.stage (i+1)).cold) :
    NearZ x {y | S.patchAt i g (v, y) = 0} :=
  (d.toTrial.layout.dormantNext v x hx).mono fun _ hy => d.source.zero hy

variable [Cal.ZoomTheory] [GenericAPI.BoundTheory]

theorem small_patch : small (a.scale.price i) (S.patchAt i g) :=
  fun x => ((d.toTrial.layout.putPrice x).smul
    (double_price _ d.source.broad.lifts d.toTrial.force_price x)).mono (by price [])

theorem ready : Ready S a (i+1) (g + S.patchAt i g) where
  symm x := (d.now.symm x).add (d.toTrial.patch_symm x)
  invariant h hh x := by
    rw [Pi.add_apply, Pi.add_apply, d.now.invariant h hh x,
      d.toTrial.patch_invariant h hh x, mul_add, add_mul]
  broad := ⟨d.now.broad.lifts.add d.uniform.lifts,
    fun x => (d.now.broad.hol x).add (d.uniform.hol x)⟩
  probe b hb := (d.now.probe b (d.toTrial.layout.shrinks hb)).add (d.probes b hb)
  close x := by
    rw [add_sub_right_comm]
    exact (d.now.close x).add ((d.small_patch x).mono d.toTrial.payments)
  cold v x hx := by
    have a := d.now.cold v x (d.toTrial.layout.retreat hx)
    refine (a.inter (d.cold v x hx)).mono ?_
    rintro y ⟨e, f⟩
    simp only [Set.mem_ofPred] at *
    rw [Pi.add_apply, e, f, add_zero]

end Day

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial
