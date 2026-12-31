module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Floor

/-!
# Parallel frames and locality

At the designated coordinates, motion of a triangular screen root
plus the connection has prescribed spin (in the moving basis). Indeed
differentiate orthonormality; to identify the resulting skew matrix
only its lower left entry is needed, and that one uses only triangular
structure, not even diagonal entry derivatives of the root.

This proves parallel propagation for the dyad (including the counteracting
rotation).

Here also we compare two shots at ink points. `Tube` gives a test
across a price-thickening of a point (even allowing different displacement
parameters); `Bridge` at a pair of endpoints, through the germs there;
`Tunnel` along the through-segment, even when short of the full `Local`
ink. The comparisons are exact. Neighborhood agreement grows to price
tubes by the identity principle. Affine invariance ensures also agreement
of the transported dyads and primitives.

We supply `ChargesTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith RealArith
open DSL Stave Wing ZoomCalc Ultra Set
open scoped Matrix

variable [Zoom]

theorem rot_orth (t : K) : (rot t)ᵀ * rot t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rot] <;>
    karith [K.sin_sq_add_cos_sq t]

namespace Shot
namespace Condition

variable {w : ℝ} {G : M2}

private theorem dual (c : Condition w G) :
    (root G)ᵀ * G =
      let p := K.sqrt (G 0 0)
      let q := K.sqrt G.det
      !![p, G 0 1 / p; 0, q/p] := by
  have hp := c.p.ne_zero
  have hq := c.q.ne_zero
  have sp := K.sq_sqrt c.diag_pos.le
  have sq := (K.sq_sqrt c.det_pos.le).trans (Matrix.det_fin_two G)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, root, c.symm.apply 0 1] <;>
    field_simp
  · exact sp.symm
  · rw [sp]; karith
  · rw [sp, sq, c.symm.apply 0 1]; karith

theorem orth (c : Condition w G) : (root G)ᵀ * G * root G = 1 := by
  have hp := c.p.ne_zero
  have hq := c.q.ne_zero
  rw [c.dual]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, root] <;>
    field_simp
  karith

private theorem lower (c : Condition w G) {dG : M2} (hd : dG.IsSymm)
    {dE : M2} (he : dE 1 0 = 0) :
    ((root G)ᵀ * G * dE + (1/2 : K) • ((root G)ᵀ * dG * root G)) 1 0 =
      omega G dG := by
  have hp := c.p.ne_zero
  have hq := c.q.ne_zero
  have hG := c.diag_pos.ne'
  rw [c.dual]
  simp [omega, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, he, root, hd.apply 0 1]
  field_simp
  rw [K.sq_sqrt c.diag_pos.le]
  karith

def J (ω : K) : M2 := !![0, -ω; ω, 0]

private theorem skew_of (B : M2) (ω : K) (h : Bᵀ + B = 0) (h' : B 1 0 = ω) :
    B = J ω := by
  ext i j
  have he : B j i + B i j = 0 := congrArg (fun M => M i j) h
  fin_cases i <;> fin_cases j <;> simp [J] at he ⊢ <;> karith [he, h']

private theorem motion (c : Condition w G) {dG : M2} (hd : dG.IsSymm)
    {dE : M2} (he : dE 1 0 = 0)
    (ho : (dEᵀ * G + (root G)ᵀ * dG) * root G + (root G)ᵀ * G * dE = 0) :
    dE = (-1/2 : K) • (G⁻¹ * dG * root G) + root G * J (omega G dG) := by
  have skew : (root G)ᵀ * G * dE + (1/2 : K) • ((root G)ᵀ * dG * root G) = J (omega G dG) := by
    refine skew_of _ _ ?_ (c.lower hd he)
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hd.eq, c.symm.eq, ← mul_assoc]
    rw [add_mul] at ho
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have hoo := congrArg (fun M => M i j) ho
    simp only [Matrix.add_apply, Matrix.zero_apply] at hoo
    karith [hoo]
  have e := mul_eq_one_comm.mp c.orth
  have inv : root G * (root G)ᵀ = G⁻¹ := by
    refine (mul_one _).symm.trans ?_
    rw [← Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr c.det_pos.ne'), ← mul_assoc,
      mul_assoc (root G) (root G)ᵀ G, e, one_mul]
  rw [← skew, mul_add, ← mul_assoc, e, one_mul, mul_smul_comm]
  simp only [← mul_assoc, inv, neg_div, neg_smul]
  abel

end Condition

private theorem counter {a : Coord K} [ElemTheory] {θ : Coord K → K} {ω}
    (d : HasDifZ θ a (0,1) ω) :
    HasDifZ (fun b => rot (-θ b)) a (0,1) (-(Condition.J ω * rot (-θ a))) := by
  apply hasDifZ_matrix_iffZ.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rot, Condition.J]
  · rw [mul_comm, ← neg_mul]; exact d.cos
  · rw [mul_comm]; exact d.sin
  · rw [mul_comm]; exact d.sin.neg
  · rw [mul_comm, ← neg_mul]; exact d.cos

variable {h : ℝ} {r : Gear} {g : Shot K} {a : Coord K} {μ : K}

variable [ArcTheory]
namespace Halo

theorem persists (c : Halo h r g μ a) : ∀ᶠ b in nhdsZ a, Halo h r g μ b :=
  mem_nhdsZ.mpr ⟨h, fun _ hd => ⟨c.spot.shift hd, c.high⟩⟩

theorem orth (c : Halo h r g μ a) :
    (g.dyad μ a)ᵀ * g.screen μ a * g.dyad μ a = 1 := by
  rw [dyad, Matrix.transpose_mul, mul_assoc _ _ (g.screen μ a), mul_assoc,
    ← mul_assoc (_ * g.screen μ a), c.condition.orth, one_mul, rot_orth]

theorem hol_screen (c : Halo h r g μ a) : HolAt (g.screen μ) a :=
  (slice ((dropV c.spot.screen).center (c.near (by rarith [c.nonneg])))).holAt

theorem transport [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    (c : Halo h r g μ a) :
    difZ (g.dyad μ) a (0,1) =
      (-1/2 : K) • ((g.screen μ a)⁻¹ * difZ (g.screen μ) a (0,1) * g.dyad μ a) := by
  let G := g.screen μ
  let E b := root (G b)
  let dE := difZ E a (0,1)
  let dG := difZ G a (0,1)
  have hGE : HolAt E a :=
    (slice ((dropV c.spot.root).center (c.near (by rarith [c.nonneg])))).holAt
  have de : HasDifZ E a (0,1) dE := hGE.hasDifZ _
  have dg : HasDifZ G a (0,1) dG := c.hol_screen.hasDifZ _
  have sg : dG.IsSymm :=
    (dg.transposeZ.congr (show _ =ᶠ[nhdsZ a] G from
      c.persists.mono fun _ t => t.screen_symm.eq)).difZ.symm
  have he : dE 1 0 = 0 := by
    rw [← (de.entryZ 1 0).difZ]
    exact (HasDifZ.const (0:K)).difZ
  have law := (((de.transposeZ.mul dg).mul de).congr (show _ =ᶠ[nhdsZ a] fun _ => (1:M2)
      from c.persists.mono fun _ t => t.condition.orth)).difZ.symm.trans (HasDifZ.const 1).difZ
  refine (de.mul (counter c.d_angle)).difZ.trans ?_
  have em : dE = (-1/2 : K) • ((G a)⁻¹ * dG * E a) + E a * Condition.J (g.spin μ a) :=
    c.condition.motion sg he law
  rw [em, add_mul, mul_neg, ← mul_assoc, add_neg_cancel_right,
    smul_mul_assoc, mul_assoc]
  rfl

omit [ArcTheory] in
theorem plane_symm (c : Halo h r g μ a) : (g.plane μ a).IsSymm := by
  unfold Matrix.IsSymm plane
  let L : M2 →ₗ[K] M2 := (Matrix.transposeLinearEquiv ..).toLinearMap
  change L (∫ᶻ t in 0..a.2, g.planeD μ (a.1,t)) = _
  rw [map_integralZ]
  apply integralZ_congr
  rw [boxZ_set_k]
  exact fun _ ht => (c.before ht).screen_symm.inv.smul (1/2:K)

end Halo

end Shot

/-! ## Locality of screen quantities -/

/-- A price-direction always lands inside any prescribed germ upon
scaling sufficiently small. -/
theorem small_ray {X : Type} [Prices X] [AddCommGroup X] [Module K X]
    [Arcs X] [Cart X] (p : ℝ) (v : X) :
    ∀ᶠ t : K in nhdsZ 0, High p (t • v) :=
  ((limZ_line 0 v).tendsto.eventually (disc_mem_nhdsZ p)).mono fun t ht => by
    simpa using Near.high ht

namespace Shot
attribute [local irreducible] High Low Hol

/-- Agreement throughout a displacement-coordinate tube.
Only made around actual spots. -/
structure Tube (p : ℝ) (M : M4) (x : K4) (f g : Shot K) (μ ν : K) (a b : Coord K) :
    Prop where
  hol : Hol (Function.uncurry f.hit) (disc p (μ,a))
  hol_tile : Hol f.tile (disc p a.1)
  hol_u : Hol (fun z : K × Coord K => f.u z.1 z.2.1) (disc p (μ,a))
  hit_at {z d} : High p z → High p d →
    g.hit (ν+z) (b+d) = M *ᵥ f.hit (μ+z) (a+d) + x
  metric_at {z d} : High p z → High p d →
    Mᵀ * g.g (g.hit (ν+z) (b+d)) * M = f.g (f.hit (μ+z) (a+d))
  tile {d} : High p d →
    g.tile (b.1+d) - g.tile b.1 = f.tile (a.1+d) - f.tile a.1
  u {z d} : High p z → High p d →
    g.u (ν+z) (b.1+d) - g.u ν b.1 = f.u (μ+z) (a.1+d) - f.u μ a.1

variable {p : ℝ} {M : M4} {x : K4} {f g : Shot K} {μ ν : K} {a b : Coord K}
namespace Tube
variable (c : Tube p M x f g μ ν a b)
include c

theorem shift {z d} (hz : High p z) (hd : High p d) :
    Tube p M x f g (μ+z) (ν+z) (a+d) (b+d) where
  hol := c.hol.center (Near.pair (.add hz) (.add hd))
  hol_tile := c.hol_tile.center (Near.add hd.fst)
  hol_u := c.hol_u.center (Near.pair (.add hz) (.add hd))
  hit_at hz' hd' := by simp only [add_assoc]; exact c.hit_at (hz.add hz') (hd.add hd')
  metric_at hz' hd' := by simp only [add_assoc]; exact c.metric_at (hz.add hz') (hd.add hd')
  tile hd' := by
    simp only [Prod.fst_add, add_assoc]
    karith [c.tile hd.fst, c.tile (hd.fst.add hd')]
  u hz' hd' := by
    simp only [Prod.fst_add, add_assoc]
    karith [c.u hz hd.fst, c.u (hz.add hz') (hd.fst.add hd')]

theorem hit : g.hit ν b = M *ᵥ f.hit μ a + x := by simpa using c.hit_at .zero .zero
theorem metric : Mᵀ * g.g (g.hit ν b) * M = f.g (f.hit μ a) := by
  simpa using c.metric_at .zero .zero

variable [ArcTheory]

omit c in
private theorem line {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {u v : X → K} {α β : X}
    (hu : Hol u (disc p α)) (he : ∀ d, High p d → v (β+d) - v β = u (α+d) - u α) (y : X) :
    difZ v β y = difZ u α y := by
  have h := (HolAt.hasDifZ ⟨_, hu⟩ y).add (HasDifZ.const (v β - u α))
  rw [add_zero] at h
  apply HasDifZ.difZ
  exact h.congr_line ((small_ray p y).mono fun t ht => by karith [he _ ht])

theorem leaf (j) : g.leaf b j = f.leaf a j :=
  Prod.ext (line c.hol_tile (fun _ => c.tile) _) rfl

theorem opt : g.opt ν b = f.opt μ a := by
  funext j
  rw [Shot.opt, Shot.opt, c.leaf]
  exact line c.hol_u (fun _ hd => c.u hd.fst hd.snd.fst) _

theorem differential (v) :
    difZ (Function.uncurry g.hit) (ν,b) v = M *ᵥ difZ (Function.uncurry f.hit) (μ,a) v := by
  apply HasDifZ.difZ
  have h := ((HolAt.hasDifZ ⟨_, c.hol⟩ v).linear M.mulVecLin).add (HasDifZ.const x)
  rw [add_zero] at h
  exact h.congr_line ((small_ray p v).mono fun _ ht => (c.hit_at ht.fst ht.snd).symm)

theorem jac : g.jac ν b = M * f.jac μ a := by
  ext i j
  rw [Shot.jac, Matrix.of_apply, c.leaf, c.differential, Matrix.mul_apply]
  rfl

theorem screen : g.screen ν b = f.screen μ a := by
  have e : g.adapt ν b = f.adapt μ a := by rw [adapt, adapt, c.opt]
  have fr : g.frame ν b = M * f.frame μ a := by rw [frame, frame, c.jac, e, mul_assoc]
  rw [Shot.screen, Shot.screen, fr, Matrix.transpose_mul,
    mul_assoc _ _ (g.g _), mul_assoc, ← mul_assoc (_ * g.g _), c.metric, mul_assoc]

omit [ArcTheory] in
theorem offset {d} (hd : High p d) : Tube p M x f g μ ν (a+d) (b+d) := by
  simpa using c.shift .zero hd

theorem spin : g.spin ν b = f.spin μ a := by
  rw [Shot.spin, Shot.spin, c.screen]
  apply congrArg
  apply difZ_congr_line
  exact (small_ray p ((0,1):Coord K)).mono fun _ ht => (c.offset ht).screen

end Tube

/-- Filled-tube locality input at zero displacement. -/
structure Bridge (h : ℝ) (r : Gear) (h' : ℝ) (r' : Gear) (M : M4) (x : K4)
    (f g : Shot K) (a b : Coord K) : Prop where
  left : Spot h r f a
  right : Spot h' r' g b
  q : f.q a.1 = g.q b.1
  p : f.p a.1 = g.p b.1
  mirrors : Mirrors M x f g a b
  tile : ∀ᶠ d in nhdsZ 0, f.tile (a.1+d) - f.tile a.1 = g.tile (b.1+d) - g.tile b.1
  u : ∀ᶠ d : K × Launch K in nhdsZ 0,
    f.u d.1 (a.1+d.2) - f.u 0 a.1 = g.u d.1 (b.1+d.2) - g.u 0 b.1

variable {h k : ℝ} {r r' : Gear}

private theorem moveHol {X A : Type} [AddCommGroup X] [Module K X] [Arcs X] [Prices X] [Cart X]
    [Arcs A] {a : X} {u : X → A}
    (hu : Hol u (disc h a)) (hp : h ≤ p) : Hol (fun d => u (a+d)) (disc p 0) :=
  hu.comp ((Hol.const a).add Hol.id)
    (fun _ hd => Near.add ((Near.high hd).mono hp))

private theorem moveHol₂ {X A : Type} [AddCommGroup X] [Module K X] [Arcs X] [Prices X] [Cart X]
    [Arcs A] {a : X} {u : K × X → A}
    (hu : Hol u (disc h (0,a))) (hp : h ≤ p) :
    Hol (fun d : K × X => u (d.1, a+d.2)) (disc p 0) :=
  hu.comp (Hol.id.fst.pair ((Hol.const a).add Hol.id.snd))
    (fun _ hd => Near.weaken (Near.pair (Near.fst hd) (.add (Near.high hd).snd)) hp)

variable [ArcTheory]

theorem Spot.hol_u (s : Spot h r f a) :
    Hol (fun z : K × Coord K => f.u z.1 z.2.1) (disc h (0,a)) :=
  s.u_inc.hol.comp (Hol.id.fst.pair Hol.id.snd.fst)
    (fun _ hd => Near.pair (Near.fst hd) ((Near.snd hd).fst))

namespace Bridge
variable (c : Bridge h r k r' M x f g a b)
include c

theorem tube : Tube (max h k) M x f g 0 0 a b where
  hol := c.left.hit_inc.hol.mono (disc_anti (le_max_left ..))
  hol_tile := c.left.tile_inc.hol.mono (disc_anti (le_max_left ..))
  hol_u := c.left.hol_u.mono (disc_anti (le_max_left ..))
  hit_at hz hd := by
    rw [zero_add]
    have u := moveHol₂ c.left.hit_inc.hol (le_max_left h k)
    have v := moveHol₂ c.right.hit_inc.hol (le_max_right h k)
    have hz' := v.eqOn_disc_of_eventuallyEq ((u.linear M.mulVecLin).add (.const x))
      (c.mirrors.mono fun _ h => h.1) (Near.zero (hz.pair hd))
    exact hz'
  metric_at hz hd := by
    rw [zero_add]
    have u := moveHol₂ (dropV c.left.metric).hol (le_max_left h k)
    have v := moveHol₂ (dropV c.right.metric).hol (le_max_right h k)
    have hz' := (((Hol.const Mᵀ).matMulZ v).matMulZ (.const M)).eqOn_disc_of_eventuallyEq u
      (c.mirrors.mono fun _ h => h.2) (Near.zero (hz.pair hd))
    exact hz'
  tile hd :=
    ((moveHol c.right.tile_inc.hol (le_max_right h k)).sub (.const (g.tile b.1))).eqOn_disc_of_eventuallyEq
      ((moveHol c.left.tile_inc.hol (le_max_left ..)).sub (.const (f.tile a.1)))
      (c.tile.mono fun _ => Eq.symm) (Near.zero hd)
  u hz hd := by
    rw [zero_add]
    exact
      ((moveHol₂ c.right.u_inc.hol (le_max_right h k)).sub (.const (g.u 0 b.1))).eqOn_disc_of_eventuallyEq
        ((moveHol₂ c.left.u_inc.hol (le_max_left ..)).sub (.const (f.u 0 a.1)))
        (c.u.mono fun _ => Eq.symm) (Near.zero (hz.pair hd))

theorem offset {μ} (hm : High (max h k) μ) :
    Tube (max h k) M x f g μ μ a b := by
  simpa using c.tube.shift hm .zero

theorem charge : f.charge a = g.charge b := by
  rw [Shot.charge, Shot.charge, c.q, c.tube.screen]

theorem tilt : f.tilt a = g.tilt b := by
  rw [Shot.tilt, Shot.tilt, c.q, c.p, c.tube.screen]

theorem rate : f.rate a = g.rate b := by
  apply difZ_congr_line
  refine (small_ray (max h k) ((0,1):Coord K)).mono ?_
  intro t ht
  rw [Shot.tilt, Shot.tilt, (c.tube.offset ht).screen]
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, c.q, c.p]

theorem pos_at {d} (hd : High (max h k) d) :
    g.chart.pos (b+d) = M *ᵥ f.chart.pos (a+d) + x := by
  rw [← (c.left.shift (.add (hd.mono (le_max_left ..)))).center.zero,
    ← (c.right.shift (.add (hd.mono (le_max_right ..)))).center.zero]
  exact (c.tube.offset hd).hit

theorem pos : g.chart.pos b = M *ᵥ f.chart.pos a + x := by simpa using c.pos_at .zero

end Bridge

namespace Tube

variable (c : Tube p 1 0 f g μ ν a b)
include c
omit [ArcTheory]

theorem hit_id : f.hit μ a = g.hit ν b := by simpa using c.hit.symm

theorem metric_id : f.g (f.hit μ a) = g.g (g.hit ν b) := by simpa using c.metric.symm

theorem head_id : f.head μ a = g.head ν b := by
  apply difZ_congr_line
  exact (small_ray p ((0,1):Coord K)).mono (fun _ ht => (c.offset ht).hit_id)

end Tube

namespace Bridge

variable (c : Bridge h r k r' 1 0 f g a b)
include c

theorem core_id : f.core a = g.core b := by
  ext i j
  refine congrFun (difZ_congr_line ?_) i
  refine (small_ray (max h k) (unit j)).mono fun _ ht => ?_
  simpa using (c.pos_at ht).symm

theorem correction_id : f.correction a = g.correction b := by
  have e : difZ (fun m => f.hit m a) 0 1 = difZ (fun m => g.hit m b) 0 1 := by
    apply difZ_congr_line
    refine (small_ray (max h k) (1:K)).mono fun _ ht => ?_
    rw [zero_add]
    exact (c.offset ht).hit_id
  rw [correction, correction, c.core_id, e]

theorem mismatch_id : f.mismatch a = g.mismatch b := by
  rw [mismatch, mismatch, c.correction_id]
  refine congrArg₂ (· - ·) (difZ_congr_line ?_) (difZ_congr_line ?_)
  · refine (small_ray (max h k) (1:K)).mono fun _ ht => ?_
    rw [zero_add]
    exact (c.offset ht).head_id
  · exact (small_ray (max h k) (g.correction b)).mono fun _ ht => (c.tube.offset ht).head_id

theorem sep_id : f.separation a = g.separation b := by
  have hg := c.tube.metric_id
  rw [c.left.center.zero, c.right.center.zero] at hg
  rw [separation, separation, c.mismatch_id, hg]

end Bridge

/-- Tube locality along the prefix. -/
structure Track (p : ℝ) (M : M4) (x : K4) (f g : Shot K) (μ ν : K) (a b : Coord K) :
    Prop where
  snd : a.2 = b.2
  at_s {s} : s ∈ uIcc 0 a.2 → Tube p M x f g μ ν (a.1,s) (b.1,s)

namespace Track
variable (c : Track p M x f g μ ν a b)
include c

omit [ArcTheory] in
theorem tube : Tube p M x f g μ ν a b := by
  have h := c.at_s right_mem_uIcc
  rwa [show (b.1,a.2) = b from Prod.ext rfl c.snd] at h

theorem plane : f.plane μ a = g.plane ν b := by
  rw [Shot.plane, Shot.plane, ← c.snd]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro t ht
  simp only [planeD, (c.at_s ht).screen]

theorem angle : f.angle μ a = g.angle ν b := by
  rw [Shot.angle, Shot.angle, ← c.snd]
  apply integralZ_congr
  rw [boxZ_set_k]
  exact fun _ ht => (c.at_s ht).spin.symm

theorem dyad : f.dyad μ a = g.dyad ν b := by
  rw [Shot.dyad, Shot.dyad, c.angle, c.tube.screen]
end Track

/-- Like `Local`, at just bright ink. -/
structure Tunnel (h : ℝ) (r : Gear) (k : ℝ) (r' : Gear) (M : M4) (x : K4)
    (f g : Shot K) (a b : Coord K) : Prop where
  left : Spot h r f a
  right : Spot k r' g b
  q : f.q a.1 = g.q b.1
  p : f.p a.1 = g.p b.1
  tau : f.tau = g.tau
  port : f.port = g.port
  snd : a.2 = b.2
  tile : ∀ᶠ d in nhdsZ 0, f.tile (a.1+d) - f.tile a.1 = g.tile (b.1+d) - g.tile b.1
  u : ∀ᶠ d : K × Launch K in nhdsZ 0,
    f.u d.1 (a.1+d.2) - f.u 0 a.1 = g.u d.1 (b.1+d.2) - g.u 0 b.1
  mirrors {s} : s ∈ uIcc 0 a.2 → Mirrors M x f g (a.1,s) (b.1,s)

omit [ArcTheory] in
theorem Local.tunnel (c : Local M x f g a b) (hf : Solo h r f) (hg : Solo k r' g) :
    Tunnel h r k r' M x f g a b :=
  { c with
    left := hf.spot (filled_nine c.first)
    right := hg.spot (filled_nine c.second) }

namespace Tunnel

variable (c : Tunnel h r k r' M x f g a b)
include c

omit [ArcTheory] in
theorem at_s {s} (hs : s ∈ uIcc 0 a.2) :
    Bridge h r k r' M x f g (a.1,s) (b.1,s) :=
  ⟨c.left.before hs, c.right.before (c.snd ▸ hs), c.q, c.p, c.mirrors hs, c.tile, c.u⟩

omit [ArcTheory] in
theorem bridge : Bridge h r k r' M x f g a b := by
  have hb := c.at_s right_mem_uIcc
  rwa [show (b.1,a.2) = b from Prod.ext rfl c.snd] at hb

theorem track {μ} (hm : High (max h k) μ) :
    Track (max h k) M x f g μ μ a b :=
  ⟨c.snd, fun hs => (c.at_s hs).offset hm⟩

end Tunnel

theorem Tunnel.clear (c : Tunnel h r h r 1 0 f g a b) : Clear r f g a b := by
  let d := c.bridge
  have jac : f.jac 0 a = g.jac 0 b := by rw [d.tube.jac, Matrix.one_mul]
  have le : max h h ≤ r.pitch/3 := by
    rw [max_self]; rarith [c.left.good.pitch_high, c.left.nonneg]
  refine {
    tile hd := (d.tube.tile (hd.mono le)).symm
    u := ?_
    hit := fun hs _ _ hd hm => (((c.at_s hs).offset (hm.mono le)).offset (hd.mono le)).hit_id
    metric := fun hs _ _ hd hm => (((c.at_s hs).offset (hm.mono le)).offset (hd.mono le)).metric_id
    screen_segment hs := (c.at_s hs).tube.screen.symm
    core_segment hs := (c.at_s hs).core_id
    core := d.core_id
    ratio := by rw [ratio, ratio, d.core_id, jac]
    correction := d.correction_id
    mismatch := d.mismatch_id
    charge := d.charge
    tilt := d.tilt
    gain := by rw [gain, gain, d.rate, d.charge]
    rate := d.rate
    separation := d.sep_id
    jac := jac
    head := d.tube.head_id
    opt := d.tube.opt.symm
    angle := (c.track .zero).angle
    screen := d.tube.screen.symm }
  intro _ _ hd hm
  simpa using (d.tube.u (hm.mono le) (hd.mono le)).symm

end Shot

end

open ZoomCalc

theorem provideCharges [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] [ElemTheory] : ChargesTheory where
  charges hf v a hv := Shot.Site.charges (x := (v,a)) ⟨hf, hv⟩
  clear hl hf hg := (hl.tunnel hf hg).clear

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Lens.provideCharges

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
