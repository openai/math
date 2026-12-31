module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cabinet.Cabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro.Metro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionIndicial

/-!
# Cleaning at the wall by radial coefficients

Reflecting proof (ADS G end). Implementation of the error estimate for
cleaning lower jets before feeding the regular gauge at the wall.
Subtract the undesired lower-order terms. We can read their size from
the compact vacuum defect, using the indicial operator. See
`Base.parcel` for the recursive estimate and `Base.paid` for the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cabinet

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Extracting a leading coefficient

When two analytic fields differ by a
term divisible by a power of the boundary defining function, their
difference coefficient at that order propagates linearly.
-/

section

open ZoomCalc Filter

variable [Zoom] [ArcTheory] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

private theorem coeff_arc {f : K → A} (hf : Arc f) (n : ℕ) :
    coeffZ (fun t => t • f t) (n+1) = coeffZ f n := by
  have h : Arc (fun t => t • f t) := Arc.id.smul hf
  have e : shiftZ (fun t => t • f t) = f := by
    funext t
    by_cases ht : t = 0
    · subst t
      rw [shiftZ, slopeZ_zero, HolAt.id.difZ_smul (hf.atZ zero_mem_delta)]
      simp
    · apply smul_right_injective _ ht
      dsimp only
      rw [smul_shiftZ, zero_smul, sub_zero]
  rw [← h.coeffZ_shift, e]

theorem coeff_step {f : K → A} (hf : HolAt f 0) (n : ℕ) :
    coeffZ (fun t => t • f t) (n+1) = coeffZ f n := by
  obtain ⟨r, hr⟩ := hf
  have h : HolAt (fun t => t • f t) 0 := .smul .id ⟨_, hr⟩
  have hf := hr.arc_scaled
  apply smul_right_injective _ (pow_ne_zero (n+1) (ExactPrice.mon r).ne_zero)
  dsimp only
  rw [← h.coeffZ_scale]
  simp only [mul_smul]
  rw [(Arc.id.smul hf).coeffZ_const_smul, coeff_arc hf, hr.coeffZ_scale,
    pow_succ', mul_smul]

theorem coeff_pow {f : K → A} (hf : HolAt f 0) (m n : ℕ) :
    coeffZ (fun t => t^m • f t) n = if m ≤ n then coeffZ f (n-m) else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [pow_succ', mul_smul]
      rw [coeff_step ((HolAt.id.pow _).smul hf), ih]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem leading {f g : K → A} (hg : HolAt g 0) (m : ℕ)
    (e : f =ᶠ[nhdsZ 0] fun t => t^m • g t) : coeffZ f m = g 0 := by
  rw [coeffZ_congr e, coeff_pow hg, ite_eq_left le_rfl, Nat.sub_self, coeffZ_zero]

theorem leading_comp {a b v : K → A} {F : A → B} (n : ℕ) (hn : n ≠ 0)
    (hf : HolAt F (b 0)) (hb : HolAt b 0) (hv : HolAt v 0)
    (e : ∀ᶠ t in nhdsZ (0:K), a t = b t + t^n • v t) :
    coeffZ (fun t => F (a t) - F (b t)) n = difZ F (b 0) (v 0) := by
  have h : HolAt (fun t => slopeZ F (b t) (v t) (t^n)) 0 := by
    apply HolAt.comp (f := fun t => (b t, v t, t^n))
      (g := fun w => slopeZ F w.1 w.2.1 w.2.2) _ (hb.pair (hv.pair (HolAt.id.pow n)))
    rw [zero_pow hn]
    exact hf.holAt_slopeZ _
  rw [leading h n, zero_pow hn, slopeZ_zero]
  filter_upwards [e] with t et
  rw [et, smul_slopeZ]

end

open ZoomCalc AxK Drums Filter
open scoped Matrix

variable [Zoom] {d : Drum K} {r p : ℝ} {x y : KV 4} {g g' : Cloth}

/-!
## Discs meeting the wall

We retract each point to the
wall along its inward normal.
-/

section

/-- A disc meeting the wall, with framed marker. -/
structure Breach (d : Drum K) (r : ℝ) (x : KV 4) : Prop where
  framed : d.Framed
  width : 0 ≤ r
  depth : High r (z x)

theorem Base.breach (h : Base d g r x) : Breach d r x :=
  ⟨h.framed, h.width, h.depth⟩

theorem Breach.around (h : Breach d r x) : x ∈ Around :=
  h.depth.mono h.width

/-- The inward radial line through x. -/
def ray (x : KV 4) (t : K) : KV 4 :=
  x + t • -dr x

@[simp] theorem ray_zero (x) : ray x 0 = x := by simp [ray]

theorem tends_ray (x) : Tendsto (ray x) (nhdsZ 0) (nhdsZ x) :=
  (limZ_line _ _).tendsto

theorem ray_disc (x) (r : ℝ) : ∀ᶠ t in nhdsZ (0:K), ray x t ∈ disc r x :=
  tends_ray x (mem_nhdsZ.mpr ⟨_, by exact fun _ h => h⟩)

theorem along_ray [ArcTheory] {A : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A} (h : HolAt f x) : HolAt (fun t => f (ray x t)) 0 :=
  HolAt.comp ((ray_zero x).symm ▸ h) ((HolAt.const _).add (HolAt.id.smul (.const _)))

theorem edge_self (hx : z x = 0) : edgePoint x = x := by simp [edgePoint, hx]

variable [FrameTheory]

theorem dr_retract (hx : x ∈ Around) {s : K} (hs : 0 < s) :
    dr (Silk.retract s x) = dr x := by
  rw [dr, Silk.sp_retract hx, Silk.radius_retract hx hs.le, inv_smul_smul₀ hs.ne']
  rfl

theorem edge_wall (hx : x ∈ Around) : z (edgePoint x) = 0 :=
  sub_eq_zero.mpr (Silk.radius_retract hx (half_pos K.pi_pos).le).symm

theorem edge_dr (hx : x ∈ Around) : dr (edgePoint x) = dr x :=
  dr_retract hx (half_pos K.pi_pos)

theorem ray_laws (hx : x ∈ Around) : ∀ᶠ t in nhdsZ (0:K),
    z (ray x t) = z x + t ∧ dr (ray x t) = dr x ∧ edgePoint (ray x t) = edgePoint x := by
  obtain ⟨p, hp⟩ := exists_mon_lt (Silk.srad_pos hx)
  filter_upwards [eventually_high_nhdsZ (x := (0:K)) p] with t ht
  rw [sub_zero] at ht
  have hs := sub_pos.mpr (((le_abs_self t).trans_lt ht.abs_lt_mon).trans hp)
  have e : ray x t = Silk.retract (srad x - t) x := by simp [ray, Silk.retract]

  have hz : z (ray x t) = z x + t := by
    rw [z, z, e, Silk.radius_retract hx hs.le, ← sub_add]
  refine ⟨hz, ?_⟩
  rw [edgePoint, edgePoint, hz, e, dr_retract hx hs, ← e]
  exact ⟨rfl, by rw [ray, smul_neg, add_smul]; abel⟩

namespace Breach
variable (h : Breach d r x)
include h

theorem regular : d.RegularAt x := h.framed.velvet.regularAt h.around

theorem blank : Hol d.blank (disc r x) :=
  (h.framed.velvet.blank.hol h.around).mono (disc_anti h.width)

theorem depth_hol : Hol z (disc r x) :=
  (h.framed.velvet.depth.hol h.around).mono (disc_anti h.width)

theorem dr_hol : Hol dr (disc r x) :=
  (h.framed.velvet.dr.hol h.around).mono (disc_anti h.width)

theorem dr_price : Price 0 (dr x) :=
  h.framed.velvet.dr.price h.around

theorem edge_hol : Hol edgePoint (disc r x) :=
  Silk.hol_retract h.around h.width _

theorem edge_disc : edgePoint x ∈ disc r x :=
  add_mem_disc (by simpa using h.depth.smul_price h.dr_price)

variable [ArcTheory]

theorem center (hy : y ∈ disc r x) : Breach d r y :=
  ⟨h.framed, h.width, high_depth h.width h.depth hy⟩

theorem maps : Set.MapsTo edgePoint (disc r x) (disc r x) :=
  fun _ hy => disc_subset hy (h.center hy).edge_disc

theorem edge : Breach d r (edgePoint x) := h.center h.edge_disc

end Breach

end

/-!
## Radial coefficients

Subtracting lower-order terms
keeps the higher coefficients unchanged.
-/

section

/-- Radial measurement before retraction to the edge. -/
def sample (d : Drum K) (g : Cloth) (x : KV 4) : K → Sq 4 K :=
  fun t => (g - d.blank) (ray x t)

theorem sample_coeff (d : Drum K) (g : Cloth) (x : KV 4) (j) :
    coeffZ (sample d g x) j = (j.factorial : K)⁻¹ • inward d g j x :=
  coeffZ_line ..

theorem inward_coeff (d : Drum K) (g : Cloth) (x : KV 4) (j) :
    inward d g j x = (j.factorial : K) • coeffZ (sample d g x) j := by
  rw [sample_coeff, smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero j)]

theorem trace_edge (d : Drum K) (g : Cloth) (x : KV 4) (j) :
    trace d g j x = coeffZ (sample d g (edgePoint x)) j :=
  (sample_coeff ..).symm

theorem trace_wall (hx : z x = 0) (d : Drum K) (g : Cloth) (j) :
    trace d g j x = coeffZ (sample d g x) j := by
  rw [trace_edge, edge_self hx]

theorem trace_zero (d : Drum K) (g : Cloth) (x) :
    trace d g 0 x = (g - d.blank) (edgePoint x) := by
  rw [trace_edge, coeffZ_zero, sample, ray_zero]

@[simp] theorem peel_zero : peel d g 0 = g := by funext x; simp [peel]

theorem peel_succ (d : Drum K) (g : Cloth) (n : ℕ) (x) :
    peel d g (n+1) x = peel d g n x - z x ^ n • trace d g n x := by
  rw [peel, Finset.sum_range_succ, peel, sub_add_eq_sub_sub]

variable [ArcTheory]

theorem coeff_sub {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f g : K → A} (hf : HolAt f 0) (hg : HolAt g 0) (n) :
    coeffZ (fun t => f t - g t) n = coeffZ f n - coeffZ g n := by
  unfold coeffZ
  rw [hf.iterZ_sub hg, smul_sub]

theorem coeff_mono {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (v : A) (m n : ℕ) :
    coeffZ (fun t => t^m • v) n = if n = m then v else 0 := by
  rw [coeff_pow (.const v)]
  by_cases e : n = m
  · subst m
    simp
  rw [ite_eq_right e]
  split
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n-m ≠ 0 by omega)
    rw [hk, coeffZ_const_succ]
  · rfl

namespace Breach

variable [FrameTheory] (h : Breach d r x) (hg : Hol g (disc r x))
include h hg

theorem sample_hol : HolAt (sample d g x) 0 :=
  along_ray (f := g - d.blank) ((hg.sub h.blank).at_disc mem_disc_self)

theorem inward_hol (j) : Hol (inward d g j) (disc r x) :=
  ((hg.sub h.blank).hol_iterZ (.disc ..) j).comp
    (.pair .id (hol_pi_iff.mpr (fun _ => h.dr_hol.neg)))
    (fun _ hy => ⟨hy, trivial⟩)

theorem trace_hol (j) : Hol (trace d g j) (disc r x) :=
  (Hol.const _).smul ((h.inward_hol hg j).comp h.edge_hol h.maps)

theorem peel_hol (n) : Hol (peel d g n) (disc r x) :=
  hg.sub (.sum fun j _ => (h.depth_hol.pow j).smul (h.trace_hol hg j))

theorem peel_coeff (hx : z x = 0) (n j) :
    coeffZ (sample d (peel d g n) x) j =
      if j < n then 0 else coeffZ (sample d g x) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : sample d (peel d g (n+1)) x =ᶠ[nhdsZ 0] fun t =>
        sample d (peel d g n) x t - t^n • trace d g n x := by
      filter_upwards [ray_laws h.around] with t ht
      simp only [sample, Pi.sub_apply, peel_succ, ht.1, hx, zero_add, trace, ht.2.2]
      abel
    rw [coeffZ_congr e, coeff_sub (h.sample_hol (h.peel_hol hg n))
      ((HolAt.id.pow n).smul (.const _)), ih, coeff_mono, trace_wall hx]
    by_cases hj : j = n
    · subst n
      simp
    rw [ite_eq_right hj, sub_zero]
    simp only [show (j < n+1) ↔ (j < n) by omega]

theorem peel_same (hx : z x = 0) {j n} (hj : n ≤ j) :
    inward d (peel d g n) j x = inward d g j x := by
  rw [inward_coeff, h.peel_coeff hg hx, ite_eq_right (not_lt.mpr hj), ← inward_coeff]

end Breach

end

/-!
## Radial measurements and linear algebra

The measurements respect
rigid motions and symmetry.
-/

section

theorem φ_ray (R : Rigid) (x) (t) : R.φ (ray x t) = ray (R.φ x) t := by
  rw [ray, ray, R.dr_φ]
  apply sub_eq_iff_eq_add'.mp
  rw [R.φ_sub_φ, add_sub_cancel_left, Matrix.mulVec_smul, Matrix.mulVec_neg]

theorem φ_edge (R : Rigid) (x) : R.φ (edgePoint x) = edgePoint (R.φ x) := by
  rw [edgePoint, edgePoint, R.dr_φ, R.z_φ]
  apply sub_eq_iff_eq_add'.mp
  rw [R.φ_sub_φ, add_sub_cancel_left, Matrix.mulVec_smul]

private def push (v : KV 4) : Sq 4 K →ₗ[K] KV 4 where
  toFun m := m *ᵥ v
  map_add' _ _ := Matrix.add_mulVec ..
  map_smul' _ _ := Matrix.smul_mulVec ..

namespace Breach
variable (h : Breach d r x)
include h

theorem rigid (R : Rigid) : Breach d r (R.φ x) :=
  ⟨h.framed, h.width, R.z_φ x ▸ h.depth⟩

variable [FrameTheory] [ArcTheory]

theorem radial (hg : Hol g (disc r x))
    (e : ∀ y ∈ disc r x, (g y - d.blank y) *ᵥ dr y = 0) (j) :
    inward d g j x *ᵥ dr x = 0 := by
  change push (dr x) _ = 0
  rw [inward_coeff, map_smul, ← (h.sample_hol hg).coeffZ_linear]

  have w : (fun t => push (dr x) (sample d g x t)) =ᶠ[nhdsZ 0] fun _ => 0 := by
    filter_upwards [ray_disc x r, ray_laws h.around] with t ht ht'
    rw [← ht'.2.1]
    exact e _ ht
  rw [coeffZ_congr w, coeffZ_const_zero, smul_zero]

section
variable (R : Rigid) (hg : Hol g' (disc r (R.φ x)))
  (e : ∀ y ∈ disc r x, g y = R.cloth (g' (R.φ y)))
include hg e

theorem inward_rigid (j) : inward d g j x = R.cloth (inward d g' j (R.φ x)) := by
  rw [inward_coeff, inward_coeff, map_smul,
    ← ((h.rigid R).sample_hol hg).coeffZ_linear]
  apply congrArg
  apply coeffZ_congr
  filter_upwards [ray_disc x r] with t ht
  simp only [sample, ← φ_ray, Pi.sub_apply, map_sub, (FrameTheory.rigid d R _).blank, e _ ht]

theorem cubic_rigid : cubic d g x = R.cloth (cubic d g' (R.φ x)) := by
  rw [cubic, cubic, h.inward_rigid R hg e, map_smul]

theorem trace_rigid (j) : trace d g j x = R.cloth (trace d g' j (R.φ x)) := by
  rw [trace, trace, ← φ_edge, h.edge.inward_rigid R _ _, map_smul]
  · exact hg.center (R.mapsTo_φ r x h.edge_disc)
  · exact fun _ hy => e _ (disc_subset h.edge_disc hy)

theorem peel_rigid (n) : peel d g n x = R.cloth (peel d g' n (R.φ x)) := by
  simp only [peel, map_sub, map_sum, map_smul, R.z_φ, h.trace_rigid R hg e,
    e _ mem_disc_self]

end
end Breach

namespace Base
variable [FrameTheory] [ArcTheory] (h : Base d g r x)
include h

theorem center (hy : y ∈ disc r x) : Base d g r y :=
  ⟨h.framed, h.width, (h.breach.center hy).depth, h.hol.center hy,
    fun hz => h.symm (disc_subset hy hz),
    fun hz => h.price (disc_subset hy hz),
    fun hz => h.radial (disc_subset hy hz)⟩

theorem edge : Base d g r (edgePoint x) := h.center h.breach.edge_disc

theorem coeff_symm (j) : (coeffZ (sample d g x) j).IsSymm := by
  change (Matrix.transposeLinearEquiv _ _ K K).toLinearMap (coeffZ _ j) = _
  rw [← (h.breach.sample_hol h.hol).coeffZ_linear]
  apply coeffZ_congr
  filter_upwards [ray_disc x r] with t ht
  exact (h.symm ht).sub (h.breach.center ht).regular.frame.symm

theorem trace_symm (j) : (trace d g j x).IsSymm :=
  trace_edge _ _ _ _ ▸ h.edge.coeff_symm j

theorem peel_symm (n) : (peel d g n x).IsSymm := by
  induction n with
  | zero => simpa only [peel_zero] using h.symm mem_disc_self
  | succ n ih =>
    rw [peel_succ]
    exact ih.sub ((h.trace_symm n).smul _)

theorem cubic_shave (hx : z x = 0) : cubic d (shave d g) x = cubic d g x := by
  rw [shave, cubic, cubic, h.breach.peel_same h.hol hx le_rfl]

omit [FrameTheory] [ArcTheory] in
theorem cubic_tangent (hx : z x = 0) : cubic d g x *ᵥ dr x = 0 := by
  rw [cubic, Matrix.smul_mulVec, h.radial mem_disc_self hx 3 (by decide), smul_zero]

omit [FrameTheory] [ArcTheory] in
theorem trace_tangent (hx : z x = 0) {j} (hj : j < 6) :
    trace d g j x *ᵥ dr x = 0 := by
  rw [trace, edge_self hx, Matrix.smul_mulVec, h.radial mem_disc_self hx j hj, smul_zero]

omit [FrameTheory] [ArcTheory] in
theorem fg : FG5 d g r x :=
  ⟨fun hy hz => h.radial hy hz _ (by decide),
    fun hy hz => h.radial hy hz _ (by decide)⟩

theorem fg_shave : FG5 d (shave d g) r x := by
  constructor
  · intro y hy hz
    rw [shave, (h.breach.center hy).peel_same (h.hol.center hy) hz (by decide)]
    exact h.fg.four hy hz
  · intro y hy hz
    rw [shave, (h.breach.center hy).peel_same (h.hol.center hy) hz (by decide)]
    exact h.fg.five hy hz

end Base

end

/-!
## Wall division

A peeled metric difference is
divisible by a power of the defining function.
-/

section

/-- Taylor remainder after peeling n terms. -/
def rest (d : Drum K) (g : Cloth) : ℕ → Cloth
  | 0 => g - d.blank
  | n+1 => fun x => slopeZ (rest d g n) (edgePoint x) (-dr x) (z x)

theorem rest_succ (d : Drum K) (g : Cloth) (n) (x) :
    z x • rest d g (n+1) x = rest d g n x - rest d g n (edgePoint x) := by
  rw [rest, smul_slopeZ, edgePoint, smul_neg, add_neg_cancel_right]

namespace Breach

variable [ArcTheory] [FrameTheory] (h : Breach d r x) (hg : Hol g (disc r x))
include h hg

theorem rest_hol (hx : z x = 0) (n) : HolAt (rest d g n) x := by
  induction n with
  | zero => exact (hg.sub h.blank).at_disc mem_disc_self
  | succ n ih =>
    let f := rest d g n
    have a := (h.edge_hol.pair (h.dr_hol.neg.pair h.depth_hol)).at_disc mem_disc_self
    exact HolAt.comp (g := fun w => slopeZ f w.1 w.2.1 w.2.2)
      (by rw [edge_self hx, hx]; exact ih.holAt_slopeZ _) a

private def Good (d : Drum K) (g : Cloth) (n : ℕ) (x : KV 4) : Prop :=
  peel d g n x - d.blank x = z x ^ n • rest d g n x

private theorem rest_wall_of (hx : z x = 0) (n)
    (a : ∀ y ∈ disc r x, Good d g n y) :
    trace d g n x = rest d g n x := by

  have e : coeffZ (sample d (peel d g n) x) n = rest d g n (ray x 0) := by
    apply leading (along_ray (h.rest_hol hg hx n))
    filter_upwards [ray_disc x r, ray_laws h.around] with t ht e
    have := a _ ht
    rw [Good, e.1, hx, zero_add] at this
    exact this
  simpa only [trace_wall hx, h.peel_coeff hg hx, ite_eq_right (lt_irrefl n), ray_zero] using e

private theorem good (n) : Good d g n x := by
  induction n generalizing x with
  | zero => simp [Good, rest]
  | succ n ih =>
    have e : trace d g n x = rest d g n (edgePoint x) := by
      have hx := edge_wall h.around
      rw [trace_edge, ← trace_wall hx]
      apply h.edge.rest_wall_of (hg.center h.edge_disc) hx n
      exact fun _ hy => ih (h.edge.center hy) ((hg.center h.edge_disc).center hy)
    rw [Good, peel_succ, pow_succ, mul_smul, rest_succ, smul_sub, sub_right_comm,
      (ih h hg : _ = _), e]

theorem peel_rest (n) :
    peel d g n x = d.blank x + z x ^ n • rest d g n x :=
  sub_eq_iff_eq_add'.mp (h.good hg n)

theorem rest_wall (hx : z x = 0) (n) :
    rest d g n x = trace d g n x :=
  (h.rest_wall_of hg hx n (fun _ hy => (h.center hy).good (hg.center hy) n)).symm

end Breach

def coin (x : KV 4) : K := slopeZ K.sin 0 1 (z x)

theorem omega_eq (x) : omega x = z x * coin x := by
  rw [coin, ← smul_eq_mul, smul_slopeZ, z, omega]
  simp [sub_eq_add_neg, K.sin_add]

variable [ElemTheory]

theorem coin_one (hx : z x = 0) : coin x = 1 := by
  rw [coin, hx, slopeZ_zero, (hasDifZ_sin _ _).difZ]
  simp

namespace Breach

variable [ArcTheory] [FrameTheory] (h : Breach d r x)
include h

theorem coin_hol (hx : z x = 0) : HolAt coin x :=
  HolAt.comp (g := fun w : K × K × K => slopeZ K.sin w.1 w.2.1 w.2.2)
    (by rw [hx]; exact ((hol_sin _).at_disc mem_disc_self).holAt_slopeZ _)
    ((HolAt.const 0).pair ((HolAt.const 1).pair (h.depth_hol.at_disc mem_disc_self)))

theorem divide (hg : Hol g (disc r x)) (hx : z x = 0) (n) :
    ∃ f : Cloth, HolAt f x ∧ f x = trace d g n x ∧
      peel d g n =ᶠ[nhdsZ x] fun y => d.blank y + omega y ^ n • f y := by
  have he := h.coin_hol hx
  have hn : coin x ≠ 0 := coin_one hx ▸ one_ne_zero
  refine ⟨_, ((he.inv hn).pow n).smul (h.rest_hol hg hx n),
    by rw [coin_one hx, inv_one, one_pow, one_smul, h.rest_wall hg hx], ?_⟩
  obtain ⟨p, hp⟩ := exists_low hn
  filter_upwards [eventually_high_nhdsZ r,
    (contAtZ_iff_limZ.mp he.contAtZ).eventually_low hp] with y hy hne
  rw [(h.center hy).peel_rest (hg.center hy), omega_eq, smul_smul, ← mul_pow,
    mul_inv_cancel_right₀ hne.ne_zero]

end Breach

end

/-!
## Leading compact curvature

The radial leading term from a
positive-order difference is computed by linearization.
-/

section

open WAction Metro Cal

theorem wt_hol [Cal.ZoomTheory] {f : Cloth} (hf : HolAt f x)
    (hz : HolAt omega x) (a : K) :
    HolAt (jetWt omega a f) x := by
  have h := nice_jetWt omega a (nice_zoom.mpr hz) (niceM_zoom.mpr hf)
  exact (niceM_zoom.mp h.val).pair
    ((holAt_pi_iff.mpr (fun i => niceM_zoom.mp (h.first i))).pair
      (holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun j => niceM_zoom.mp (h.second i j)))

theorem wt_sub [Cal.ZoomTheory] (hg : HolAt g x) (hg' : HolAt g' x)
    (hz : HolAt omega x) (n : ℕ) {f : Cloth} (hf : HolAt f x)
    (e : g =ᶠ[nhdsZ x] fun y => g' y + omega y ^ n • f y) :
    wjet omega g x = wjet omega g' x + omega x ^ n • jetWt omega (-2+(n:K)) f x := by
  apply sub_eq_iff_eq_add'.mp
  rw [← (wjet_slot omega x).sub (niceM_zoom.mpr hg) (niceM_zoom.mpr hg')]
  exact wjet_shift omega n (nice_zoom.mpr hz) (niceM_zoom.mpr hf)
    (e.mono fun _ hy => sub_eq_iff_eq_add'.mpr hy)

theorem data_state (g : Cloth) (x) : data omega 0 g x = state (wjet omega g x) := rfl

theorem reads_signal (g : Cloth) (x) : B omega g x = signal (wjet omega g x) := by
  unfold B T signal Raw.B
  rw [data_state]

namespace Breach
variable [FrameTheory] (h : Breach d r x)
include h

theorem scale_hol : Hol omega (disc r x) :=
  (h.framed.velvet.scale.hol h.around).mono (disc_anti h.width)

variable [ArcTheory] [ElemTheory]

theorem leading_ray {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (hx : z x = 0) (n : ℕ) (hn : n ≠ 0)
    {a b v : KV 4 → A} {f : A → B}
    (hf : HolAt f (b x)) (hb : HolAt b x) (hv : HolAt v x)
    (e : ∀ᶠ y in nhdsZ x, a y = b y + omega y ^ n • v y) :
    coeffZ (fun t => f (a (ray x t)) - f (b (ray x t))) n = difZ f (b x) (v x) := by
  let w (y) := coin y ^ n • v y
  have hw : HolAt w x := ((h.coin_hol hx).pow n).smul hv
  have e₂ : ∀ᶠ t in nhdsZ (0:K), a (ray x t) = b (ray x t) + t^n • w (ray x t) := by
    filter_upwards [(tends_ray x).eventually e, ray_laws h.around] with t e ht
    rw [e, omega_eq, ht.1, hx, zero_add, mul_pow, mul_smul]
  rw [leading_comp n hn _ (along_ray hb) (along_ray hw) e₂, ray_zero]
  · simp [w, coin_one hx]
  · simpa only [ray_zero]

variable [Cal.ZoomTheory]

theorem leading_signal (hx : z x = 0) (hg : HolAt g x) (n : ℕ) (hn : n ≠ 0)
    {f : Cloth} (hf : HolAt f x)
    (e : g =ᶠ[nhdsZ x] fun y => d.blank y + omega y ^ n • f y) :
    coeffZ (fun t => B omega g (ray x t) - B omega d.blank (ray x t)) n =
      Raw.dB (data omega 0 d.blank x) (jetWt omega (-2+(n:K)) f x) := by
  let a := wjet omega g
  let b := wjet omega d.blank
  have hz := h.scale_hol.at_disc mem_disc_self
  have hb : HolAt b x :=
    (hol_wjet (.disc ..) h.scale_hol h.blank).at_disc mem_disc_self
  have hdet : (b x).1.det ≠ 0 := h.regular.frame.det
  have e₁ : ∀ᶠ y in nhdsZ x,
      a y = b y + omega y ^ n • jetWt omega (-2+(n:K)) f y := by
    filter_upwards [hg.eventually, hz.eventually, hf.eventually,
      h.regular.frame.blankHol.eventually, eventually_eventually_nhdsZ e] with y hg hz hf hb e
    exact wt_sub hg hb hz n hf e
  rw [data_state]
  refine Eq.trans (coeffZ_congr ?_ _) ((h.leading_ray hx n hn (hol_signal hdet) hb
    (wt_hol hf hz _) e₁).trans (dif_signal hdet _))
  exact Eventually.of_forall fun _ => congrArg₂ _ (reads_signal ..) (reads_signal ..)

theorem leading_peel [Drums.Theory] (hx : z x = 0) (hg : Hol g (disc r x))
    (n : ℕ) (hn : n ≠ 0) :
    ∃ f : Cloth, f x = trace d g n x ∧
      coeffZ (fun t => B omega (peel d g n) (ray x t)) n =
        Raw.dB (data omega 0 d.blank x) (jetWt omega (-2+(n:K)) f x) := by
  obtain ⟨f, hf, hfx, e⟩ := h.divide hg hx n
  refine ⟨f, hfx, ?_⟩
  rw [← h.leading_signal hx ((h.peel_hol hg n).at_disc mem_disc_self) n hn hf e]
  apply coeffZ_congr
  filter_upwards [ray_disc x r] with t ht
  rw [Drums.Theory.blank_ein (h.center ht).regular, sub_zero]

end Breach

end

/-!
## Finished wall jets

Matching second jets is automatic
after subtracting the lower-order radial differences.
-/

section

open WAction Cal

omit [Zoom] in
theorem jet_cube {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    [Streets F] [Spots F F] [Laws F F] {x : ι → F} {c : (ι → F) → F} {g : Tensor ι F F}
    (hc : nice c x) (hcx : c x = 0) (hg : niceM g x) :
    jet (fun y => c y ^ 3 • g y) x = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change c x ^ 3 • g x = 0
    simp [hcx]
  · ext i a b
    change D i (fun y => c y ^ 3 * g y a b) x = 0
    rw [D_mul (hc.pow 3) (hg a b), D_pow hc, hcx]
    norm_num
  · ext i j a b
    change D i (D j (fun y => c y ^ 3 * g y a b)) x = 0
    simp only [show (3:ℕ) = 2+1 from rfl, pow_succ' _ 2, mul_assoc]
    rw [DD_mul hc ((hc.pow 2).mul (hg a b)), D_mul (hc.pow 2) (hg a b),
      D_mul (hc.pow 2) (hg a b), D_pow hc, D_pow hc, hcx]
    norm_num

variable [Cal.ZoomTheory]
variable [ArcTheory] [FrameTheory]

theorem Breach.jet (h : Breach d r x) (hg : Hol g (disc r x)) (hx : z x = 0) :
    WAction.jet (shave d g) x = WAction.jet d.blank x := by
  have hp := niceM_zoom.mpr ((h.peel_hol hg 3).at_disc mem_disc_self)
  have hb := niceM_zoom.mpr (h.blank.at_disc mem_disc_self)
  apply sub_eq_zero.mp
  rw [shave, ← (jet_slot x).sub hp hb]
  refine ((jet_slot x).congr (hp.sub hb) ?_).trans
    (jet_cube (nice_zoom.mpr (h.depth_hol.at_disc mem_disc_self)) hx
      (niceM_zoom.mpr (h.rest_hol hg hx 3)))
  rw [hood_zoom]
  filter_upwards [eventually_high_nhdsZ r] with y hy
  exact sub_eq_iff_eq_add'.mpr ((h.center hy).peel_rest (hg.center hy) 3)

theorem Base.canvas_shave (h : Base d g r x)
    (hp : ∀ y ∈ disc r x, Price 0 (shave d g y)) :
    Canvas d (shave d g) r x :=
  ⟨h.framed, h.width, h.depth, h.breach.peel_hol h.hol 3, fun hy => hp _ hy,
    fun hy => (h.center hy).peel_symm _,
    fun hy => (h.breach.center hy).jet (h.hol.center hy),
    fun hy hz => (h.center hy).cubic_shave hz ▸ (h.center hy).cubic_tangent hz⟩

end

/-!
## Indicial recovery

The first two positive
indicial weights are nonresonant on tangential inputs.
-/

section

open WAction

/-- The compact indicial output on tangential input, orders 1 and 2.
At the second weight there is an extra term. -/
def lock (n : ℕ) (a g : Sq 4 K) (v : KV 4) : Sq 4 K :=
  let t := EE.pair g⁻¹ a
  a - t • g - if n = 2 then t • Matrix.vecMulVec v v else 0

theorem law [EE.Theory] :
    ∀ {z : KV 4 → K} {x} {g f : Cloth} {n : ℕ},
      z x = 0 → EE.IsMetric (g x) →
      dz K z x ⬝ᵥ ((g x)⁻¹ *ᵥ dz K z x) = 1 →
      (f x).IsSymm → f x *ᵥ ((g x)⁻¹ *ᵥ dz K z x) = 0 →
      n = 1 ∨ n = 2 →
      Raw.dB (data z 0 g x) (jetWt z (-2+(n:K)) f x) =
        lock n (f x) (g x) (dz K z x) := by
  intro z x g h n hz hg hv hh ht hn
  refine (dB_jetWt hz hg hv hh ht (Fintype.card_fin _) (n:K) 0).trans ?_
  rcases hn with rfl | rfl <;> norm_num [lock, smul_smul, sub_eq_add_neg, ← mul_assoc]

theorem unlock {n} {a g : Sq 4 K} {v : KV 4}
    (hp : Price p (lock n a g v))
    (hg : Price 0 g) (hv : Price 0 v) (hd : v ⬝ᵥ v = 1)
    (hgv : g *ᵥ v = v) (hav : a *ᵥ v = 0) :
    Price p a := by
  let t := EE.pair g⁻¹ a
  have h := hv.dotZ (hp.mulVec hv)
  rw [add_zero, zero_add] at h

  have ht : Price p t := by
    by_cases hn : n = 2
    · have hi : Price 0 (-((2:K)⁻¹)) := by
        simpa only [map_neg, map_inv₀, map_ofNat] using Price.real (-((2:ℝ)⁻¹))
      have h2 : Price p (-t - t) := by
        simpa [lock, hn, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
          hav, hgv, hd, dotProduct_sub, dotProduct_smul] using h
      simpa only [zero_add, show -((2:K)⁻¹) * (-t - t) = t by ring] using hi.mul h2
    · simpa [lock, hn, Matrix.sub_mulVec, Matrix.smul_mulVec, hav, hgv,
        hd, dotProduct_smul] using h.neg
  have hvv : Price p (if n = 2 then t • Matrix.vecMulVec v v else 0) := by
    have hvv : Price 0 (Matrix.vecMulVec v v) :=
      fun i j => (hv i).mul (hv j) |>.mono (by simp)
    split
    · simpa using ht.smul hvv
    · exact .zero
  simpa only [lock, t, sub_add_cancel] using (hp.add hvv).add ((ht.smul hg).mono (by simp))

theorem omega_wall (hx : z x = 0) : omega x = 0 := by rw [omega_eq, hx, zero_mul]

variable [FrameTheory] [ArcTheory] [ElemTheory]

theorem dz_wall (hx : z x = 0) : dz K omega x = -dr x := by
  funext i
  change difZ omega x (Pi.single i 1) = -dr x i
  unfold omega
  rw [(Silk.hasDifZ_srad (Silk.around_of_wall hx) (Pi.single i 1)).cos.difZ]
  simp [(sub_eq_zero.mp hx).symm]

variable [Drums.Theory] [Cal.ZoomTheory] [EE.Theory]

theorem Base.unlock_coeff (h : Base d g r x) (hx : z x = 0)
    {n} (hn : n = 1 ∨ n = 2)
    (hp : Price p (coeffZ (fun t => B omega (peel d g n) (ray x t)) n)) :
    Price p (trace d g n x) := by
  let v := dz K omega x
  have F := h.breach.regular.frame
  have ev : v = -dr x := dz_wall hx
  have hg : EE.IsMetric (d.blank x) := ⟨F.symm, isUnit_iff_ne_zero.mpr F.det⟩
  have hv : d.blank x *ᵥ v = v := by rw [ev, Matrix.mulVec_neg, F.blank_dr]
  have hd : v ⬝ᵥ v = 1 := by rw [ev, neg_dotProduct, dotProduct_neg, neg_neg, F.dr_dr]
  have hi : (d.blank x)⁻¹ *ᵥ dz K omega x = v :=
    (congrArg _ hv.symm).trans (by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg.isUnit_det, Matrix.one_mulVec])
  have ht : trace d g n x *ᵥ v = 0 := by
    rw [ev, Matrix.mulVec_neg, h.trace_tangent hx (by omega), neg_zero]
  obtain ⟨f, hf, e⟩ := h.breach.leading_peel hx h.hol n (by omega)
  rw [e, law (omega_wall hx) hg (by rw [hi]; exact hd)
    (hf ▸ h.trace_symm n) (by rw [hi, hf, ht]) hn, hf] at hp
  exact unlock hp (h.framed.velvet.blank.price h.breach.around)
    (dz_wall hx ▸ h.breach.dr_price.neg) hd hv ht

end

/-!
## Paying for wall cleaning

The error in each radial coefficient is
seen by the compact equation after subtracting the preceding terms.
We spend at most four width losses per step.
-/

section

open Metro WAction

theorem Clean.center (h : Clean d g p r x) (hy : y ∈ disc r x) : Clean d g p r y :=
  ⟨fun hz => h.wall (disc_subset hy hz), fun hz => h.ein (disc_subset hy hz)⟩

variable [FrameTheory]

theorem Breach.blank_low (h : Breach d r x) : Low 0 (d.blank x).det := by
  have hi := (h.framed.velvet.blank_inv.price h.around).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_zero] at hi
  simpa using hi.inv (inv_ne_zero h.regular.frame.det)

variable [ArcTheory]

theorem Breach.coeff_price (h : Breach d r x) {f : Cloth} (t : Token r p f x) (n : ℕ) :
    Price (p - n*r) (coeffZ (fun s => f (ray x s)) (n : ℕ)) := by
  have e : Set.MapsTo (ray x) (disc r 0) (disc r x) := by
    intro s hs
    rw [mem_disc, sub_zero] at hs
    exact add_mem_disc (by simpa using hs.smul_price h.dr_price.neg)
  exact (t.hol.comp ((Hol.const _).add (Hol.id.smul (.const _))) e).price_coeffZ_disc
    (fun _ hs => t.paid _ (e hs)) _

theorem Breach.scale (h : Breach d r x) : Token r 0 omega x :=
  ⟨h.scale_hol, fun _ hy => h.framed.velvet.scale.price (h.center hy).around⟩

namespace Base
variable (h : Base d g r x) (c : Clean d g p r x) (hp : 100*r < p)
include h c hp

theorem pass : Pass r g x := by
  let y := edgePoint x
  have hy : y ∈ disc r x := h.breach.edge_disc
  have hx : x ∈ disc r y := disc_eq hy ▸ mem_disc_self
  have t : Token r 0 g x := ⟨h.hol, fun _ hy => h.price hy⟩
  have hw := c.wall hy (edge_wall h.breach.around)
  have b := h.breach.center hy
  exact ⟨t, (t.det.center hy).low
    (low_of_near (h.framed.velvet.blank.price b.around) b.blank_low
      (hw.high (by linarith [h.width]))) hx⟩

variable [Cal.ZoomTheory]

theorem change_ein {q} (hq : 0 < q) (hle : q ≤ p) (t : Token r q (g'-g) x) :
    Token r (q - 2*r) (B omega g') x := by
  have a := h.pass c hp
  have b := a.perturb t hq
  refine ⟨b.op h.breach.scale_hol, fun y hy => ?_⟩
  have l : Rail r q omega g g' y :=
    ⟨h.width, hq.le, h.breach.scale.center hy, a.center hy, b.center hy, t.center hy⟩
  simpa only [sub_add_cancel, ← sub_eq_add_neg] using
    (l.slip.delta hq.le).add ((c.ein hy).mono (by linarith [h.width]))

variable [Drums.Theory] [ElemTheory] [EE.Theory]

theorem charge {n : ℕ} (hn : n ≤ 2) (t : Token r (p-4*n*r) (peel d g n - g) x) :
    Price (p-4*(n+1)*r) (trace d g n x) := by

  have hr := h.width
  have hw := edge_wall h.breach.around
  by_cases hz : n = 0
  · subst n
    rw [trace_zero]
    exact (c.wall h.breach.edge_disc hw).mono (by push_cast; linarith)
  rw [trace_edge, ← trace_wall hw]
  have bound := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2 by exact_mod_cast hn) hr
  have tq := h.change_ein c hp (by linarith)
    (sub_le_self _ (by positivity)) t
  exact h.edge.unlock_coeff hw (by omega)
    ((h.edge.breach.coeff_price (tq.center h.breach.edge_disc) n).mono (by linarith))

theorem parcel {n : ℕ} (hn : n ≤ 3) :
    Token r (p-4*n*r) (peel d g n - g) x := by
  induction n with
  | zero =>
    rw [peel_zero, sub_self]
    exact ⟨.const 0, fun _ _ => .zero⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    have t := ih (by omega)
    refine ⟨(h.breach.peel_hol h.hol _).sub h.hol, fun y hy => ?_⟩
    have b := h.center hy
    have hz := b.breach.around
    have hw : Price 0 (z y ^ n) := by simpa using ((show High 0 (z y) from hz).price.pow n)
    rw [Pi.sub_apply, peel_succ, sub_right_comm]
    exact ((t.paid y hy).mono (by linarith [h.width])).sub
      ((hw.smul (b.charge (c.center hy) hp (by omega) (t.center hy))).mono (by simp))

theorem paid :
    Canvas d (shave d g) r x ∧ FG5 d (shave d g) r x ∧
      (z x = 0 → cubic d (shave d g) x = cubic d g x) ∧
      Price (p - 100*r) (shave d g x - g x) ∧
      Price (p - 100*r) (B omega (shave d g) x) := by
  have t := h.parcel c hp (n := 3) le_rfl
  norm_num at t
  have hr := h.width
  have p' := (h.pass c hp).perturb t (by linarith)
  have e := h.change_ein c hp (by linarith) (by linarith) t
  exact ⟨h.canvas_shave p'.token.paid, h.fg_shave, h.cubic_shave,
    t.price.mono (by linarith), e.price.mono (by linarith)⟩

end Base

variable [Cal.ZoomTheory] [Drums.Theory] [ElemTheory] [EE.Theory]

theorem Base.vacuum (h : Base d g r x)
    (wall : ∀ y ∈ disc r x, z y = 0 → g y = d.blank y)
    (ein : ∀ y ∈ disc r x, B omega g y = 0) :
    Canvas d g r x ∧ FG5 d g r x := by
  have c (p) : Clean d g p r x :=
    ⟨fun hy e => by rw [wall _ hy e, sub_self]; exact .zero,
      fun hy => by rw [ein _ hy]; exact .zero⟩
  have eq (y) (hy : y ∈ disc r x) : g y = shave d g y := by
    symm
    apply sub_eq_zero.mp
    apply zero_of_price
    intro p
    obtain ⟨q, hq⟩ := exists_gt (max (100*r) (p+12*r))
    obtain ⟨a, b⟩ := max_lt_iff.mp hq
    exact ((h.parcel (c q) a (n := 3) le_rfl).paid y hy).mono (by push_cast; linarith)
  refine ⟨⟨h.framed, h.width, h.depth, h.hol, h.price, h.symm, ?_,
    fun hy => (h.center hy).cubic_tangent⟩, h.fg⟩
  intro y hy e
  rw [← (h.center hy).breach.jet (h.hol.center hy) e]
  apply (jet_slot y).congr (Cal.niceM_zoom.mpr (h.hol.at_disc hy))
  rw [Cal.hood_zoom]
  filter_upwards [eventually_high_nhdsZ r] with z hz
  exact eq _ (disc_subset hy hz)

end

/-!
## Wall operations on lifts

Wall traces and peeling
respect lifting on disc-stable sets.
-/

section

variable [FrameTheory] [TransferTheory] [FilterTheory]
variable {U : Set (KV 4)} (h : ∀ x ∈ U, Base d g r x)
  (hu : ∀ x ∈ U, disc r x ⊆ U) (hg : LiftsOn g U)
include h hu hg

theorem inward_lift (j) : LiftsOn (inward d g j) U := by
  by_cases he : U.Nonempty
  case neg =>
    exact (LiftsOn.const 0).congr (fun x hx => (he ⟨x, hx⟩).elim)
  obtain ⟨x, hx⟩ := he
  have hd := (h x hx).framed.velvet
  have ha : U ⊆ Around := fun _ hy => (h _ hy).breach.around
  have hd' : LiftsOn (g - d.blank) U := hg.sub (hd.blank.lift.mono ha)
  have hl : LiftsOn (fun y _ => -dr y : KV 4 → Fin j → KV 4) U :=
    .pi (fun _ => (hd.dr.lift.mono ha).neg)
  exact (hd'.iterZ_local (fun y hy =>
    ⟨hu y hy, (h y hy).hol.sub (h y hy).breach.blank⟩) j).comp
    (LiftsOn.id.pair hl) (fun _ hy => ⟨hy, trivial⟩)

theorem trace_lift (j) : LiftsOn (trace d g j) U :=
  have ha : U ⊆ Around := fun _ hy => (h _ hy).breach.around
  let v := FrameTheory.velvet
  have hf : LiftsOn edgePoint U := (LiftsOn.id.add (v.depth.lift.smul v.dr.lift)).mono ha
  (LiftsOn.const _).smul ((inward_lift h hu hg j).comp hf
    (fun y hy => hu y hy (h y hy).breach.edge_disc))

theorem peel_lift (n) : LiftsOn (peel d g n) U := by
  induction n with
  | zero => simpa only [peel_zero]
  | succ n ih =>
    have hz := FrameTheory.velvet.depth.lift.mono (show U ⊆ Around from
      fun _ hy => (h _ hy).breach.around)
    exact (ih.sub ((hz.pow n).smul (trace_lift h hu hg n))).congr
      (fun _ _ => (peel_succ ..).symm)

omit [Zoom] h hu hg in
theorem theory [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [Drums.Theory]
    [EE.Theory] : Theory where
  paid h c hp := h.paid c hp
  vacuum h e w := h.vacuum e w
  radial hd hr hx hg e := Breach.radial ⟨hd, hr, hx⟩ hg e
  lifts h hu hg := peel_lift h hu hg 3
  rigid R _ _ _ _ _ hd hr hx _ hg e :=
    ⟨Breach.cubic_rigid ⟨hd, hr, hx⟩ R hg e, Breach.peel_rigid ⟨hd, hr, hx⟩ R hg e 3⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Cabinet.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cabinet
