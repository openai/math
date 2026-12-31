module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tram.CollarCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveScreenKinScrew

/-!
# Geometry in the Gaussian chart

Part of the collar calculation, ADS qscreen.
`Spoke` is an individual radial geodesic in a `Line.Congruence`.
Vary the launch site in screen tangents; write `j`, `k` for
the position and velocity variations.

* `Line.gauss`: the Gauss lemma, by differentiating along and
  across the spokes, through the cabin faces.
* `booth_boundary`: comparison with the wall when the underlying
  field is two-tame. Thus while `os` works on the price scales, it
  still sees the wall in this regime. We use angular and radial
  differentiation of the spokes to prove that the lining has tame
  second radial derivative, then apply the moment lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tram

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Set Tile StageFloor AxK Kin Kiosk Ext Filter Matrix Cal Kin.Rock

variable [Zoom]

section
variable [ArcTheory] {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Differentiate in parameters an evolution equation. -/
theorem mixed {f : K × A → B} {r : K} {x : A} (hf : HolAt f (r, x)) {d : A → B}
    (h : ∀ᶠ y in nhdsZ x, HasDifZ (fun t => f (t, y)) r 1 (d y))
    (v : A) :
    HasDifZ (fun t => difZ (fun y => f (t, y)) x v) r 1 (difZ d x v) := by
  have hr : HolAt (fun p => difZ f p (1, 0)) (r, x) :=
    hf.holAt_difZ_const _
  have hx : HolAt (fun p => difZ f p (0, v)) (r, x) :=
    hf.holAt_difZ_const _
  have dr := ((HasDifZ.const r).pair (HasDifZ.id (x := x) (v := v))).comp hr
  have e : (fun y => difZ f (r, y) (1, 0)) =ᶠ[nhdsZ x] d := by
    have m := ((HolAt.const r).pair (HolAt.id (x := x))).contAtZ.tendsto
    filter_upwards [m.eventually hf.eventually, h] with y hy hd
    exact ((HasDifZ.id.pair (.const y)).comp (f := fun t => (t, y)) (x := r) hy).uniq hd
  rw [(dr.congr e).difZ, hf.difZ_comm]
  refine ((HasDifZ.id.pair (.const x)).comp (f := fun t => (t, x)) (x := r) hx).congr ?_
  have m := ((HolAt.id (x := r)).pair (.const x)).contAtZ.tendsto
  filter_upwards [m.eventually hf.eventually] with t ht
  exact (((HasDifZ.const t).pair (HasDifZ.id (v := v))).comp ht).difZ.symm

end

/-! ## Sphere tangents -/

theorem span_tx (r t : K) (x : KV 3) :
    spanM r *ᵥ ktx t x = ktx t ((r/3) • x) := by
  ext i
  rw [spanM, mulVec_diagonal]
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero, one_mul]; rfl
  | succ j => rw [Fin.cons_succ]; rfl

theorem ride_span (x : KV 4) (r) :
    ride x r = spanM r *ᵥ onto x := by
  rw [onto, face, span_tx, smul_smul, div_mul_cancel₀ _ (by norm_num)]; rfl

theorem span_three : spanM 3 = 1 := by
  ext i j
  simp only [spanM, diagonal_apply, one_apply, div_self (show (3:K) ≠ 0 by norm_num)]
  cases i using Fin.cases <;> simp

theorem holAt_span (r) : HolAt spanM r := by
  refine holAt_matrix_iffZ.mpr fun i j => ?_
  simp only [spanM, diagonal_apply]
  split
  · cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact .const 1
    | succ _ => simp only [Fin.cons_succ, div_eq_mul_inv]; exact HolAt.id.mul (.const _)
  · exact .const _

section
variable [AxK.Theory] [ArcTheory]

theorem holAt_ride (T n r) : HolAt (fun p : K × KV 4 => ride p.2 p.1) (r, face T n) := by
  simp only [ride_span]
  apply HolAt.mulVecZ
  · exact (holAt_span r).comp (f := Prod.fst) HolAt.id.fst
  · exact (holAt_onto T n).comp (f := Prod.snd) HolAt.id.snd

theorem dif_ride_face (T n r v) :
    HasDifZ (fun x => ride x r) (face T n) v
      ((spanM r * tang n) *ᵥ v) := by
  simp only [ride_span, ← mulVec_mulVec]
  simpa only [zero_mulVec, zero_add] using
    (HasDifZ.const (spanM r)).mulVecZ (hasDifZ_onto T n v)

end

/-- A radial lane within which the chute computation applies. -/
def lane (w : ℝ) := floors w ∩ {r | r-3 ≤ 8*mon w}

theorem lane_three {w} : (3:K) ∈ lane w :=
  ⟨floor_three, show _ - 3 ≤ _ by linarith only [mon_pos w]⟩

theorem lane_connected {w} : (lane w).OrdConnected where
  out' := fun _ hx _ hy _ hz =>
    ⟨floors_connected.out hx.1 hy.1 hz, (sub_le_sub_right hz.2 3).trans hy.2⟩

theorem lane_bound {w r} (h : r ∈ lane w) : r-3 ≤ 12*mon w :=
  (show _ ≤ 8*mon w from h.2).trans (by linarith only [mon_pos w])

theorem germ_jac {f g : Patch} {x} (e : f =ᶠ[nhdsZ x] g) :
    Jac f x = Jac g x := by
  ext i j
  exact difZ_congr (f := fun x => f x i) (g := fun x => g x i)
    (e.mono fun y h => congrFun h i) _

variable [AxK.Theory]

/-- Setup for looking along one spoke. -/
structure Spoke (X : Type) {X' : Type} [Reps X X'] where
  H : Hall X
  p : ℝ
  G : X → Inn
  Y : X → Patch
  V : X → Patch
  C : Line.Congruence H p G Y V
  i : X
  T : K
  n : KS2
  base : (i, face T n) ∈ H.room.dom

namespace Spoke

variable {X X' : Type} [Reps X X'] (s : Spoke X)

/-- Rotate out of angular coordinates by varying the input Cartesian site,
then shooting radially from its projection. -/
def turn (u : Patch) (a : KV 4) (r) :=
  difZ (fun x => u (ride x r)) (face s.T s.n) a

def x (r) := ride (face s.T s.n) r
def y (r) := s.Y s.i (s.x r)
def v (r) := s.V s.i (s.x r)
def g := s.G s.i
def acc (x) := gravity s.g (s.Y s.i x) (s.V s.i x)

def j := s.turn (s.Y s.i)
def k := s.turn (s.V s.i)

def push (u : Patch) (r) := Jac u (s.x r) * spanM r * tang s.n

-- Common background.

set_option linter.unusedSectionVars false

variable [KGeom] [ArcTheory] [SS.ToolsTheory] [IntegrationTheory]
  [GenericTheory] [ElemTheory]
  {r : K}

theorem mem (hr : r ∈ lane s.H.w) : (s.i, s.x r) ∈ s.H.room.dom :=
  s.H.ride_mem s.base hr.1

theorem start_x : s.x 3 = face s.T s.n := onto_face ..

theorem srad_x (hr : r ∈ lane s.H.w) : srad (s.x r) = r :=
  radius_ride _ (floor_pos s.H.hw hr.1).le

theorem target (hr : r ∈ lane s.H.w) : (s.i, s.y r) ∈ s.H.room.dom :=
  s.C.mem_Y (s.mem hr)

theorem start : s.y 3 = face s.T s.n ∧ s.v 3 = bore s.g (face s.T s.n) := by
  rw [y, v, s.start_x]
  exact s.C.launch s.base (srad_face ..)

theorem slip : Slip s.H s.p s.Y := ⟨s.C.line.pos, s.C.space⟩

theorem chute (hr : r ∈ lane s.H.w) : chute s.H.w s.g =ᶠ[nhdsZ (s.x r)] s.Y s.i := by
  filter_upwards [disc_mem_nhdsZ s.H.w] with x hx
  have e := srad_high (mem_disc.mp hx)
  rw [s.srad_x hr] at e
  have g : srad x-r ≤ mon s.H.w := by zprice +sign [e]
  exact s.C.chute_eq (s.H.mem_near (s.mem hr) hx)
    (by linarith only [g, mon_pos s.H.w, show r-3 ≤ 8*mon _ from hr.2])

/-! ### Linearized shooting equations -/

theorem move_y : Runs (lane s.H.w) s.y s.v where
  lifts := (s.C.reg_Y s.i).liftsOn.comp (lifts_ride _) (fun _ => s.mem)
  step _ hr := (s.C.motion s.base hr.1 (lane_bound hr)).1

theorem move_v : Runs (lane s.H.w) s.v (fun r => s.acc (s.x r)) where
  lifts := (s.H.lifts_ride s.C.cell_V.toVal s.base).mono inter_subset_left
  step _ hr := (s.C.motion s.base hr.1 (lane_bound hr)).2

theorem Ebase : ∀ᶠ y in nhdsZ (face s.T s.n), (s.i, y) ∈ s.H.room.dom :=
  (disc_mem_nhdsZ s.H.w).mono fun _ => s.H.mem_near s.base

theorem dif_turn {u} (a) (h : HolAt u (s.x r)) :
    HasDifZ (fun x => u (ride x r)) (face s.T s.n) a (s.turn u a r) :=
  ((h.comp (f := fun p : K × KV 4 => ride p.2 p.1) (x := (r, face s.T s.n))
    (holAt_ride ..)).comp ((HolAt.const r).pair HolAt.id)).hasDifZ a

theorem push_mul {u} (a) (h : HolAt u (s.x r)) :
    s.push u r *ᵥ a = s.turn u a r := by
  rw [push, Matrix.mul_assoc, ← mulVec_mulVec, ← h.difZ_eq_JacR]
  exact ((dif_ride_face s.T s.n r a).comp (f := fun x => ride x r)
    (x := face s.T s.n) h).difZ.symm

theorem push_j (hr : r ∈ lane s.H.w) (a) : s.push (s.Y s.i) r *ᵥ a = s.j a r :=
  s.push_mul a (s.C.hol_Y (s.mem hr))

theorem push_k (hr : r ∈ lane s.H.w) (a) : s.push (s.V s.i) r *ᵥ a = s.k a r :=
  s.push_mul a (s.C.hol_V (s.mem hr))

abbrev pathTile := frozen (lane s.H.w)

theorem push_cell {u : X → Patch} {q}
    (h : s.H.room.Cell q (fun a => Jac (u a.1) a.2)) :
    s.pathTile.Cell q (s.push (u s.i)) :=
  let J : s.pathTile.Cell q (fun r => Jac (u s.i) (s.x r)) :=
    (Val.frozen ((s.H.lifts_ride h.toVal s.base).mono inter_subset_left)).cell
      fun _ hr => h.price (s.mem hr)
  let M : s.pathTile.Cell 0 spanM :=
    cell_span ((Val.frozen .id).cell fun _ hr => (floor_exact s.H.hw hr.1).price)
  ((J.matMul M).matMul (cell_tang (n := fun _ => s.n)
    (.const (exactPrice_ksph_val _).price))).mono (by simp)

theorem cell_j : s.pathTile.Cell 0 (s.push (s.Y s.i)) :=
  s.push_cell s.slip.jac

theorem cell_k : s.pathTile.Cell (-s.H.w) (s.push (s.V s.i)) :=
  s.push_cell (Cell.matrix fun i j => (s.H.deriv (s.C.cell_V.apply i) j).mono (by simp))

theorem move_j (a) : Runs (lane s.H.w) (s.j a) (s.k a) where
  lifts := (s.cell_j.lifts.mulVec (.const a)).congr fun _ hr => s.push_j hr a
  step r hr := mixed
    ((s.C.hol_Y (s.mem hr)).comp (f := fun p : K × KV 4 => ride p.2 p.1)
      (x := (r, face s.T s.n)) (holAt_ride ..))
    (s.Ebase.mono fun _ hy => (s.C.motion hy hr.1 (lane_bound hr)).1)
    a

theorem move_k (a) : Runs (lane s.H.w) (s.k a) (s.turn s.acc a) where
  lifts := (s.cell_k.lifts.mulVec (.const a)).congr fun _ hr => s.push_k hr a
  step r hr := mixed
    ((s.C.hol_V (s.mem hr)).comp (f := fun p : K × KV 4 => ride p.2 p.1)
      (x := (r, face s.T s.n)) (holAt_ride ..))
    (s.Ebase.mono fun _ hy => (s.C.motion hy hr.1 (lane_bound hr)).2)
    a

theorem start_j (a) : s.j a 3 = tang s.n *ᵥ a :=
  (((hasDifZ_onto s.T s.n a).congr (g := fun y => s.Y s.i (ride y 3))
    (s.Ebase.mono fun _ hy =>
      (s.C.launch (s.H.ride_mem hy floor_three) (radius_ride _ (by norm_num))).1.symm)).difZ)

theorem hol_bore : HolAt (bore s.g) (face s.T s.n) :=
  ⟨_, s.H.hol s.C.line.bore_cell.toVal s.base⟩

theorem start_k (a) :
    s.k a 3 = difZ (bore s.g) (face s.T s.n) (tang s.n *ᵥ a) :=
  ((through_onto s.hol_bore a).congr (g := fun y => s.V s.i (ride y 3))
    (s.Ebase.mono fun _ hy =>
      (s.C.launch (s.H.ride_mem hy floor_three) (radius_ride _ (by norm_num))).2.symm)).difZ

end Spoke

section
omit [AxK.Theory]

def gm (g : KMat 4 4) (v w : KV 4) := v ⬝ᵥ g *ᵥ w

theorem gm_sym {g : KMat 4 4} (hg : g.IsSymm) (v w) : gm g v w = gm g w v := by
  rw [gm, dotProduct_mulVec, ← mulVec_transpose, hg.eq, dotProduct_comm]
  rfl

theorem gm_pull (a g : KMat 4 4) (v w) :
    gm (aᵀ * g * a) v w = gm g (a *ᵥ v) (a *ᵥ w) := by
  rw [gm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl

theorem axis_sum (v : KV 4) : ∑ i, v i • (Pi.single i 1 : KV 4) = v := by
  ext j; simp [Pi.single_apply]

theorem dif_metric_sum [ArcTheory] {g : Inn} {x} (h : HolAt g x) (v) :
    difZ g x v = ∑ i, v i • EE.Spot.dm g x i := by
  conv_lhs => rw [← axis_sum v, h.difZ_dir_sum]
  simp only [h.difZ_dir_smul, dm_D h, kDderiv]

theorem gm_diff [ArcTheory] {g : Inn} {x} (h : HolAt g x) (u v w) :
    gm (difZ g x u) v w =
      ∑ i, ∑ j, ∑ k, u i * v j * w k * EE.Spot.dm g x i j k := by
  rw [dif_metric_sum h]
  simp only [gm, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem grav_gm [ArcTheory] {g : Inn} {x} (h : HolAt g x) (hd : (g x).det ≠ 0) (v w) :
    2 * gm (g x) w (gravity g x v) =
      gm (difZ g x w) v v - 2 * gm (difZ g x v) v w := by
  let d := EE.Spot.dm g x
  let b i j k := v i * v j * (d k i j - d i j k - d j i k)
  have e : (2:K) • gravity g x v = (g x)⁻¹ *ᵥ (fun k => ∑ i, ∑ j, b i j k) := by
    ext a
    simp only [gravity, EE.Spot.christ, EE.christ, mulVec, dotProduct, Pi.smul_apply,
      Pi.neg_apply, half, smul_eq_mul, ← neg_mul_eq_mul_neg, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      dsimp only [b, d]
      ring
  rw [gm, ← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, e, mulVec_mulVec,
    mul_nonsing_inv _ hd.isUnit, one_mulVec, gm_diff h, gm_diff h, two_mul]
  conv_rhs =>
    rhs
    lhs
    enter [2, i]
    rw [Finset.sum_comm]
  conv_rhs =>
    rhs
    lhs
    rw [Finset.sum_comm]
  conv_rhs =>
    rhs
    rhs
    rw [Finset.sum_comm]
    enter [2, j]
    rw [Finset.sum_comm]
  conv_rhs =>
    rhs
    rhs
    rw [Finset.sum_comm]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by dsimp only [b, d]; ring

theorem Strong.lower {G : KMat 4 4} {e : KV 4} (h : Strong G e) :
    G *ᵥ unit G e = (K.sqrt 3 / K.sqrt (power G e)) • e := by
  rw [unit, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ h.det.ne_zero.isUnit, one_mulVec]

theorem Strong.size {G : KMat 4 4} {e : KV 4} (h : Strong G e) :
    gm G (unit G e) (unit G e) = 3 := by
  rw [gm, h.lower, unit, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, div_pow, K.sq_sqrt (by norm_num), K.sq_sqrt h.pos.le, dotProduct_comm,
    ← power, div_mul_cancel₀ _ h.pos.ne']

section
variable {A : Type} {g : A → KMat 4 4} {v w : A → KV 4}

theorem lifts_gm {A'} [Reps A A'] {I} (hg : LiftsOn g I) (hv : LiftsOn v I)
    (hw : LiftsOn w I) :
    LiftsOn (fun x => gm (g x) (v x) (w x)) I :=
  .sum (s := Finset.univ) fun i _ => (hv.apply i).mul ((hg.mulVec hw).apply i)

variable [Add A] [SMul K A] {x a : A}

theorem dif_dot {v' w'} (hv : HasDifZ v x a v') (hw : HasDifZ w x a w') :
    HasDifZ (fun t => v t ⬝ᵥ w t) x a (v' ⬝ᵥ w x + v x ⬝ᵥ w') := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDifZ.sum fun i _ => (hv.apply i).mul (hw.apply i)

theorem dif_gm {g' v' w'} (hg : HasDifZ g x a g') (hv : HasDifZ v x a v')
    (hw : HasDifZ w x a w') :
    HasDifZ (fun t => gm (g t) (v t) (w t)) x a
      (gm (g x) v' (w x) + gm g' (v x) (w x) + gm (g x) (v x) w') := by
  have h := dif_dot hv (hg.mulVecZ hw)
  rw [dotProduct_add, ← add_assoc] at h
  exact h

end

theorem Runs.eq_start [IntegrationTheory] {w} {f : K → K}
    (h : Runs (lane w) f (fun _ => 0)) {r} (hr : r ∈ lane w) :
    f r = f 3 := by
  rcases lt_trichotomy 3 r with lt|rfl|lt
  · have u := lane_connected.out lane_three hr
    obtain ⟨_, _, e⟩ := mean_valueZ lt (h.lifts.mono u)
      (fun _ hr => h.step _ (u (Ioo_subset_Icc_self hr)))
    rwa [zero_mul, sub_eq_zero] at e
  · rfl
  · have u := lane_connected.out hr lane_three
    obtain ⟨_, _, e⟩ := mean_valueZ lt (h.lifts.mono u)
      (fun _ hr => h.step _ (u (Ioo_subset_Icc_self hr)))
    rwa [zero_mul, sub_eq_zero, eq_comm] at e

end

namespace Spoke

set_option linter.unusedSectionVars false

variable {X X' : Type} [Reps X X'] (s : Spoke X)
variable [KGeom] [ArcTheory] [SS.ToolsTheory] [IntegrationTheory]
  [GenericTheory] [ElemTheory]
  {r : K}

theorem hol (hr : r ∈ lane s.H.w) : HolAt s.g (s.y r) :=
  s.C.line.hol (s.target hr)

theorem sym (hr : r ∈ lane s.H.w) : (s.g (s.y r)).IsSymm :=
  s.C.line.sym (s.target hr)

theorem geo (hr : r ∈ lane s.H.w) :
    HasDifZ s.v r 1 (gravity s.g (s.y r) (s.v r)) :=
  s.move_v.step r hr

theorem gg (hr : r ∈ lane s.H.w) (a) :
    2 * gm (s.g (s.y r)) a (gravity s.g (s.y r) (s.v r)) =
      gm (difZ s.g (s.y r) a) (s.v r) (s.v r) - 2 * gm (difZ s.g (s.y r) (s.v r)) (s.v r) a :=
  grav_gm (s.hol hr) (s.C.line.strong_at (s.target hr)).det.ne_zero _ _

theorem move_g : Runs (lane s.H.w) (fun r => s.g (s.y r))
    (fun r => difZ s.g (s.y r) (s.v r)) where
  lifts := s.C.line.cell.lifts.comp ((LiftsOn.const s.i).pair s.move_y.lifts)
    (fun _ => s.target)
  step r hr := (s.move_y.step r hr).comp (s.hol hr)

theorem energy (hr : r ∈ lane s.H.w) :
    gm (s.g (s.y r)) (s.v r) (s.v r) = 3 := by
  have h : Runs (lane s.H.w) (fun r => gm (s.g (s.y r)) (s.v r) (s.v r)) (fun _ => 0) := by
    refine ⟨lifts_gm s.move_g.lifts s.move_v.lifts s.move_v.lifts, fun t ht => ?_⟩
    refine (dif_gm (s.move_g.step t ht) (s.geo ht) (s.geo ht)).congr_value ?_
    rw [gm_sym (s.sym ht)]
    linear_combination s.gg ht (s.v t)
  rw [h.eq_start hr, s.start.1, s.start.2]
  exact (s.C.line.strong_at s.base).size

theorem variation_energy (hr : r ∈ lane s.H.w) (a) :
    gm (difZ s.g (s.y r) (s.j a r)) (s.v r) (s.v r) +
      2 * gm (s.g (s.y r)) (s.v r) (s.k a r) = 0 := by
  let Y x := s.Y s.i (ride x r)
  let V x := s.V s.i (ride x r)
  have h : (fun x => gm (s.g (Y x)) (V x) (V x)) =ᶠ[nhdsZ (face s.T s.n)] fun _ => 3 := by
    filter_upwards [s.Ebase] with x hx
    let z : Spoke X := { s with T := x 0, n := pointer x, base := s.H.ride_mem hx floor_three }
    have e : z.x r = ride x r := ride_ride x (by norm_num : (0:K) < 3) _
    have g := z.energy hr
    rw [y, v, e] at g
    exact g
  have dy : HasDifZ Y (face s.T s.n) a (s.j a r) :=
    s.dif_turn a (s.C.hol_Y (s.mem hr))
  have dv : HasDifZ V (face s.T s.n) a (s.k a r) :=
    s.dif_turn a (s.C.hol_V (s.mem hr))
  rw [two_mul, ← add_assoc, add_comm (gm (difZ ..) ..)]
  nth_rw 1 [gm_sym (s.sym hr) (s.v r) (s.k a r)]
  exact ((dif_gm (dy.comp (f := Y) (x := face s.T s.n) (s.hol hr)) dv dv).congr h).uniq
    (HasDifZ.const 3)

theorem orthogonal (hr : r ∈ lane s.H.w) (a) :
    gm (s.g (s.y r)) (s.j a r) (s.v r) = 0 := by
  have h : Runs (lane s.H.w) (fun r => gm (s.g (s.y r)) (s.v r) (s.j a r)) (fun _ => 0) := by
    refine ⟨lifts_gm s.move_g.lifts s.move_v.lifts (s.move_j a).lifts, fun t ht => ?_⟩
    refine (dif_gm (s.move_g.step t ht) (s.geo ht) ((s.move_j a).step t ht)).congr_value ?_
    rw [gm_sym (s.sym ht)]
    linear_combination (s.gg ht (s.j a t) + s.variation_energy ht a) / 2
  have e : Strong (s.g (face s.T s.n)) (dr (face s.T s.n)) := s.C.line.strong_at s.base
  rw [gm_sym (s.sym hr), h.eq_start hr, gm_sym (s.sym lane_three), s.start.1, s.start.2,
    s.start_j, gm, show bore s.g (face s.T s.n) = unit _ _ from rfl, e.lower, dotProduct_smul,
    tang_mulVec, sub_dotProduct, smul_dotProduct, dr_face, normal_sq, smul_eq_mul,
    smul_eq_mul, mul_one, dotProduct_comm a, sub_self, mul_zero]

theorem normal (hr : r ∈ lane s.H.w) :
    Jac (s.Y s.i) (s.x r) *ᵥ Rock.normal s.n = s.v r := by
  have hr' := dif_ride (s.H.floor_pos s.base) r 1
  rw [one_smul, dr_face] at hr'
  have h := s.C.hol_Y (s.mem hr)
  rw [← h.difZ_eq_JacR]
  exact (hr'.comp (f := ride _) (x := r) h).uniq (s.move_y.step _ hr)

theorem chart (hr : r ∈ lane s.H.w) :
    gauze s.H.w s.g (s.x r) =
      (Jac (s.Y s.i) (s.x r))ᵀ * s.g (s.y r) * Jac (s.Y s.i) (s.x r) := by
  have e := s.chute hr
  have e₀ := mem_of_mem_nhdsZ (S := {x | Kiosk.chute s.H.w s.g x = s.Y s.i x}) e
  rw [mem_ofPred] at e₀
  rw [gauze, gpull, germ_jac e, e₀]
  rfl

end Spoke

omit [AxK.Theory] in
theorem transpose_span (r) : (spanM r)ᵀ = spanM r := diagonal_transpose _

omit [AxK.Theory] in
theorem span_normal (r n) : spanM r *ᵥ normal n = (r/3) • normal n := by
  rw [normal, span_tx, ← ktx_smul, mul_zero]

omit [AxK.Theory] in
theorem onto_span {r} (hr : r ≠ 0) : Function.Surjective (spanM r).mulVec := by
  rw [mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, spanM,
    det_diagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact one_ne_zero
  | succ _ => rw [Fin.cons_succ]; exact div_ne_zero hr (by norm_num)

-- Common background assumptions for the cabin estimates.

set_option linter.unusedSectionVars false

variable {X X' : Type} [Reps X X'] [KGeom] [ArcTheory] [SS.ToolsTheory]
  [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem Spoke.gauss (s : Spoke X) {r} (hr : r ∈ lane s.H.w) :
    gauze s.H.w s.g (s.x r) *ᵥ Rock.normal s.n = (3:K) • Rock.normal s.n := by
  let e := Rock.normal s.n
  let J := Jac (s.Y s.i) (s.x r)
  suffices h : ∀ q, q ⬝ᵥ gauze s.H.w s.g (s.x r) *ᵥ e = q ⬝ᵥ (3:K) • e by
    ext i; simpa using h (Pi.single i 1)
  intro q
  obtain ⟨a, rfl⟩ := onto_span (floor_pos s.H.hw hr.1).ne' q
  have norm : J *ᵥ e = s.v r := s.normal hr
  have se : spanM r *ᵥ e = (r/3) • e := span_normal ..
  have push : J *ᵥ (spanM r *ᵥ a) =
      s.j a r + (e ⬝ᵥ a) • (r/3) • s.v r := by
    rw [← s.push_j hr a, Spoke.push, ← mulVec_mulVec, ← mulVec_mulVec, tang_mulVec]
    change _ = J *ᵥ spanM r *ᵥ (a - (e ⬝ᵥ a) • e) + _
    simp only [mulVec_sub, mulVec_smul, se, norm, sub_add_cancel]
  rw [s.chart hr, ← gm, gm_pull]
  change gm _ (J *ᵥ (spanM r *ᵥ a)) (J *ᵥ e) = _
  rw [norm, push, gm, add_dotProduct, smul_dotProduct, smul_dotProduct, ← gm, s.orthogonal hr,
    zero_add, ← gm, s.energy hr]
  rw [dotProduct_smul, dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, ← mulVec_transpose,
    transpose_span, se, smul_dotProduct]
  simp only [smul_eq_mul]; ring

theorem Line.gauss {H : Hall X} {p} {G} (L : Line H p G) {i x}
    (hx : (i, x) ∈ H.room.dom) (hr : srad x ∈ lane H.w) :
    gauze H.w (G i) x *ᵥ dr x = (3:K) • dr x := by
  obtain ⟨Y, V, C⟩ := L.field
  let s : Spoke X := ⟨H, p, G, Y, V, C, i, x 0, pointer x, H.ride_mem hx floor_three⟩
  have h := s.gauss hr
  have e : s.x (srad x) = x := (ride_ride x (by norm_num : (0:K)<3) _).trans (ride_self x)
  rw [e] at h
  rw [dr_pointer (floor_pos H.hw hr.1)]
  exact h

end

section

open ZoomCalc Set Tile StageFloor AxK Kin Kiosk Ext Filter Matrix Cal Kin.Rock

variable [Zoom]

/-! ## Second order control

For comparison with the wall, we need a price for the second radial
derivative of the lining. In particular we will differentiate Christoffels
but not curvature. We include a little first-order price calculus.
-/

section
variable {X A : Type} [AddCommGroup X] [Module K X]
  [AddCommGroup A] [Module K A] [Prices A]

/-- Jets with bulk price zero and derivative-price q. -/
structure Duo (x v : X) (q : ℝ) (f : X → A) : Prop where
  price : Price 0 (f x)
  root : ∃ b, HasDifZ f x v b ∧ Price q b

namespace Duo

variable {x v : X} {q : ℝ} {f g : X → A} [PriceGroup A]

theorem step (h : Duo x v q f) :
    HasDifZ f x v (difZ f x v) :=
  let ⟨_, k, _⟩ := h.root
  k.difZ.symm ▸ k

theorem fee (h : Duo x v q f) : Price q (difZ f x v) :=
  let ⟨_, k, p⟩ := h.root
  k.difZ.symm ▸ p

theorem const {a : A} (h : Price 0 a) : Duo x v q (fun _ => a) :=
  ⟨h, _, .const _, .zero⟩

theorem neg (h : Duo x v q f) : Duo x v q (fun t => -f t) :=
  ⟨h.price.neg, _, h.step.neg, h.fee.neg⟩

theorem add (h : Duo x v q f) (k : Duo x v q g) : Duo x v q (fun t => f t + g t) :=
  ⟨h.price.add k.price, _, h.step.add k.step, h.fee.add k.fee⟩

theorem sub (h : Duo x v q f) (k : Duo x v q g) : Duo x v q (fun t => f t - g t) :=
  ⟨h.price.sub k.price, _, h.step.sub k.step, h.fee.sub k.fee⟩

theorem sum {ι : Type} [Fintype ι] {f : X → ι → A}
    (h : ∀ i, Duo x v q (fun t => f t i)) :
    Duo x v q (fun t => ∑ i, f t i) :=
  ⟨Price.sum (fun _ _ => (h _).price), _, HasDifZ.sum (fun _ _ => (h _).step),
    Price.sum (fun _ _ => (h _).fee)⟩

theorem smul [PriceFinite A] [PriceSMul K A] {a : X → K}
    (h : Duo x v q a) (k : Duo x v q f) :
    Duo x v q (fun t => a t • f t) :=
  ⟨(h.price.smul k.price).mono (by simp), _, h.step.smul k.step,
    ((h.fee.smul k.price).mono (by simp)).add ((h.price.smul k.fee).mono (by simp))⟩

theorem mul {a b : X → K} (h : Duo x v q a) (k : Duo x v q b) :
    Duo x v q (fun t => a t * b t) :=
  h.smul k

theorem inv {a : X → K} (h : Duo x v q a) (hk : ExactPrice 0 (a x)) :
    Duo x v q (fun t => (a t)⁻¹) :=
  ⟨by zprice [hk], _, h.step.inv hk.ne_zero, by zprice [hk, h.fee]⟩

theorem sqrt [ElemTheory] {a : X → K} (h : Duo x v q a) (hp : 0 < a x)
    (hk : ExactPrice 0 (a x)) :
    Duo x v q (fun t => K.sqrt (a t)) :=
  ⟨by zprice [hk, hp], _, h.step.sqrt hp, by zprice [hk, hp, h.fee]⟩

omit [PriceGroup A] in
theorem apply {ι : Type} {f : X → ι → A} (h : Duo x v q f) (i) :
    Duo x v q (fun t => f t i) :=
  let ⟨_, k, p⟩ := h.root
  ⟨h.price i, _, k.apply i, p i⟩

theorem pi {ι : Type} [Finite ι] {f : X → ι → A}
    (h : ∀ i, Duo x v q (fun t => f t i)) :
    Duo x v q f :=
  ⟨fun _ => (h _).price, _, hasDifZ_pi_iff.mpr (fun _ => (h _).step), fun _ => (h _).fee⟩

variable {M : X → KMat 4 4} {a b : X → KV 4}

theorem entry (h : Duo x v q M) (i j) :
    Duo x v q (fun t => M t i j) :=
  let ⟨_, k, p⟩ := h.root
  ⟨h.price.entry i j, _, k.entryZ i j, p.entry i j⟩

theorem dot (h : Duo x v q a) (k : Duo x v q b) :
    Duo x v q (fun t => a t ⬝ᵥ b t) :=
  sum fun i => (h.apply i).mul (k.apply i)

theorem mv (h : Duo x v q M) (k : Duo x v q a) :
    Duo x v q (fun t => M t *ᵥ a t) :=
  pi fun i => sum fun j => (h.entry i j).mul (k.apply j)

theorem pair (h : Duo x v q M) (g : Duo x v q a) (k : Duo x v q b) :
    Duo x v q (fun t => gm (M t) (a t) (b t)) :=
  g.dot (h.mv k)

theorem inverse (h : Duo x v q M) (hd : (M x).det ≠ 0)
    (hp : Price 0 (M x)⁻¹) :
    Duo x v q (fun t => (M t)⁻¹) :=
  ⟨hp, _, h.step.matrix_invZ hd, ((hp.matMul h.fee).matMul hp).neg.mono (by simp)⟩

end Duo

/-- Position jet moving with tame velocity through a tame point. -/
structure Calm (g : Inn) (x v : X) (q : ℝ) (Y : X → KV 4) (j : KV 4) : Prop where
  tame : ∀ n ≤ 2, ∀ a, Price 0 a → Price 0 (iterZ n g (Y x) a)
  hol : HolAt g (Y x)
  det : (g (Y x)).det ≠ 0
  inv : Price 0 (g (Y x))⁻¹
  dif : HasDifZ Y x v j
  price : Price 0 j
  cheap : q ≤ 0

namespace Calm

variable [ArcTheory] {g : Inn} {x v : X} {q : ℝ} {Y : X → KV 4} {j : KV 4}
  (h : Calm g x v q Y j)
include h

omit [ArcTheory] in
theorem raw {a} (ha : Price 0 a) : Price 0 (difZ g (Y x) a) :=
  h.tame 1 (by decide) (fun _ => a) (fun _ => ha)

theorem metric : Duo x v q (fun t => g (Y t)) :=
  ⟨h.tame 0 (by decide) _ Price.zero, _, h.dif.comp h.hol, (h.raw h.price).mono h.cheap⟩

theorem upper : Duo x v q (fun t => (g (Y t))⁻¹) :=
  h.metric.inverse h.det h.inv

theorem dm (i) : Duo x v q (fun t => EE.Spot.dm g (Y t) i) := by
  have e : (fun z => EE.Spot.dm g z i) =ᶠ[nhdsZ (Y x)] kDderiv i g :=
    h.hol.eventually.mono fun _ hy => dm_D hy i
  have k := (h.hol.holAt_difZ_const (Pi.single i 1)).congr
    (e.symm : (fun y => kDderiv i g y) =ᶠ[nhdsZ (Y x)] _)
  refine ⟨?_, _, h.dif.comp k, Price.mono ?_ h.cheap⟩
  · rw [dm_D h.hol]; exact h.raw (price_dir i)
  rw [difZ_congr e]
  refine h.tame 2 le_rfl (Fin.cons j (fun _ => Pi.single i 1)) ?_
  intro k
  cases k using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact h.price
  | succ => rw [Fin.cons_succ]; exact price_dir _

variable {V : X → KV 4}

theorem christ (i b k) : Duo x v q (fun t => EE.Spot.christ g (Y t) i b k) :=
  (Duo.const (show Price 0 (EE.half : K) by rw [half]; zprice [])).mul
    (Duo.sum fun a => (h.upper.entry i a).mul
      ((((h.dm b).entry k a).add ((h.dm k).entry b a)).sub ((h.dm a).entry b k)))

theorem grav (hv : Duo x v q V) :
    Duo x v q (fun t => gravity g (Y t) (V t)) :=
  (Duo.pi fun i => Duo.sum fun b => Duo.sum fun k =>
    ((h.christ i b k).mul (hv.apply b)).mul (hv.apply k)).neg

end Calm

end

def band (w : ℝ) := uIcc (3:K) (3+mon w)

variable {w : ℝ}

theorem band_eq : band w = Icc 3 (3+mon w) :=
  uIcc_of_le (le_add_of_nonneg_right (mon_pos w).le)

theorem band_three : (3:K) ∈ band w := left_mem_uIcc

theorem band_four (hw : 0 < w) : band w ⊆ Icc 3 4 := by
  rw [band_eq]
  have g : mon w ≤ 1 := by zprice +sign [hw]
  exact Icc_subset_Icc le_rfl (by linarith only [g])

theorem band_lane (hw : 0 < w) : band w ⊆ lane w := by
  intro x hx
  refine ⟨subset_kThick (band_four hw hx), ?_⟩
  rw [band_eq] at hx
  exact show _ - 3 ≤ _ by linarith only [hx.2, mon_pos w]

theorem Runs.price_band [IntegrationTheory]
    {A A' : Type} [Reps A A'] [Arcs A] [Prices A] [AddCommGroup A] [Module K A]
    [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {I : Set K} {f d : K → A}
    (h : Runs I f d) (hm : band w ⊆ I)
    {v} (hd : ∀ t ∈ band w, Price v (d t)) {r} (hr : r ∈ band w) :
    Price (v+w) (f r - f 3) := by
  have k : Runs (band w) f d := ⟨h.lifts.mono hm, fun _ ht => h.step _ (hm ht)⟩
  refine k.price (ordConnected_uIcc.uIcc_subset band_three hr) ?_ hd
  rw [band_eq] at hr
  exact (Price.mon w).of_le (sub_nonneg.mpr hr.1) (by linarith only [hr.2])

-- Common background assumptions.

set_option linter.unusedSectionVars false

variable [AxK.Theory] [KGeom] [ArcTheory] [SS.ToolsTheory] [IntegrationTheory]
  [GenericTheory] [ElemTheory]
  {X X' : Type} [Reps X X']

namespace Spoke

variable (s : Spoke X) {r : K}

theorem width : 0 < s.H.w := s.C.line.pos.trans_le s.C.line.le

theorem band_in : band s.H.w ⊆ lane s.H.w := band_lane s.width

def Clear : Prop :=
  ∀ r ∈ band s.H.w, ∀ n ≤ 2, ∀ a, Price 0 a → Price 0 (iterZ n s.g (s.y r) a)

theorem v_price (hr : r ∈ lane s.H.w) : Price 0 (s.v r) :=
  s.C.cell_V.price (s.mem hr)

variable {a b : KV 4}

theorem j_price (hr : r ∈ lane s.H.w) (ha : Price 0 a) :
    Price 0 (s.j a r) := by
  rw [← s.push_j hr]
  exact ((s.cell_j.price hr).mulVec ha).mono (by simp)

theorem calm (c : s.Clear) (hr : r ∈ band s.H.w) {q} (hq : q ≤ 0)
    {A : Type} [AddCommGroup A] [Module K A] {x v : A} {Y : A → KV 4} {u}
    (e : Y x = s.y r) (h : HasDifZ Y x v u) (hu : Price 0 u) :
    Calm s.g x v q Y u :=
  let m := s.target (s.band_in hr)
  ⟨e.symm ▸ c _ hr, e.symm ▸ s.hol (s.band_in hr),
    by rw [e]; exact (s.C.line.strong_at m).det.ne_zero,
    by rw [e]; have k := s.C.line.inv.price m; exact k, h, hu, hq⟩

theorem step_cost (c : s.Clear) (ha : Price 0 a) (hr : r ∈ band s.H.w)
    {q} (hq : q ≤ 0) (k : Price q (s.k a r)) :
    Price q (s.turn s.acc a r) :=
  let i := s.band_in hr
  let h := s.calm c hr hq (Y := fun x => s.Y s.i (ride x r)) rfl
    (s.dif_turn a (s.C.hol_Y (s.mem i))) (s.j_price i ha)
  (h.grav (V := fun x => s.V s.i (ride x r))
    ⟨s.v_price i, _, s.dif_turn a (s.C.hol_V (s.mem i)), k⟩).fee

theorem k_init (c : s.Clear) (ha : Price 0 a) : Price 0 (s.k a 3) := by
  let x := face s.T s.n
  let v := tang s.n *ᵥ a
  have hp : Price 0 v := by simpa only [s.start_j] using s.j_price lane_three ha
  have h : Calm s.g x v 0 id v :=
    s.calm c band_three le_rfl s.start.1.symm HasDifZ.id hp
  have d : Duo x v 0 dr :=
    let g := hol_dr (low_face s.T s.n)
    ⟨price_dr _, _, (holAt_dr_face _ _).hasDifZ v,
      (g.price_difZ_disc (fun _ _ => price_dr _) mem_disc_self hp).mono (by simp)⟩
  have strong : Strong (s.g x) (dr x) := s.C.line.strong_at s.base
  have u := h.upper.mv d
  have t := (d.dot u).sqrt strong.pos strong.exact
  have hn : ExactPrice 0 (K.sqrt (power (s.g x) (dr x))) := by zprice [strong.pos, strong.exact]
  have k : Duo x v 0 (bore s.g) := by
    unfold bore
    simp only [div_eq_mul_inv]
    exact ((Duo.const (show Price 0 (K.sqrt 3) by zprice [])).mul (t.inv hn)).smul u
  rw [s.start_k]
  exact k.fee

/-- First use the ODE and the already available rough bound on k to regain its price.
This then gives even a tame derivative. -/
theorem k_price (c : s.Clear) (ha : Price 0 a) (hr : r ∈ band s.H.w) :
    Price 0 (s.k a r) := by
  have k {t} (ht : t ∈ lane s.H.w) : Price (-s.H.w) (s.k a t) := by
    rw [← s.push_k ht]
    exact ((s.cell_k.price ht).mulVec ha).mono (by simp)
  have h := (s.move_k a).price_band s.band_in (fun _ ht =>
    s.step_cost c ha ht (neg_nonpos.mpr s.H.hw) (k (s.band_in ht))) hr
  rw [neg_add_cancel] at h
  simpa only [sub_add_cancel] using h.add (s.k_init c ha)

theorem k_duo (c : s.Clear) (ha : Price 0 a) (hr : r ∈ band s.H.w) :
    Duo r 1 0 (s.k a) :=
  ⟨s.k_price c ha hr, _, (s.move_k a).step _ (s.band_in hr),
    s.step_cost c ha hr le_rfl (s.k_price c ha hr)⟩

theorem calm_r (c : s.Clear) (hr : r ∈ band s.H.w) : Calm s.g r 1 0 s.y (s.v r) :=
  s.calm c hr le_rfl rfl (s.move_y.step r (s.band_in hr)) (s.v_price (s.band_in hr))

theorem j_duo (c : s.Clear) (ha : Price 0 a) (hr : r ∈ band s.H.w) :
    Duo r 1 0 (s.j a) :=
  ⟨s.j_price (s.band_in hr) ha, _, (s.move_j a).step _ (s.band_in hr), s.k_price c ha hr⟩

theorem v_duo (c : s.Clear) (hr : r ∈ band s.H.w) :
    Duo r 1 0 s.v :=
  let p := s.v_price (s.band_in hr)
  ⟨p, _, s.geo (s.band_in hr), ((s.calm_r c hr).grav (.const p)).price⟩

/-! ### Components of the boundary data -/

def jacket (a b : KV 4) (r : K) : K :=
  gm (s.g (s.y r)) (s.j a r) (s.j b r)

def stripD (r : K) : KMat 4 4 :=
  ∑ i, s.v r i • EE.Spot.dm s.g (s.y r) i

def stripe (a b : KV 4) (r : K) : K :=
  gm (s.g (s.y r)) (s.k a r) (s.j b r) +
    gm (s.stripD r) (s.j a r) (s.j b r) +
    gm (s.g (s.y r)) (s.j a r) (s.k b r)

theorem stripD_eq (hr : r ∈ lane s.H.w) :
    s.stripD r = difZ s.g (s.y r) (s.v r) :=
  (dif_metric_sum (s.hol hr) _).symm

theorem move_jacket (a b) : Runs (band s.H.w) (s.jacket a b) (s.stripe a b) where
  lifts := (lifts_gm s.move_g.lifts (s.move_j a).lifts (s.move_j b).lifts).mono s.band_in
  step r h := by
    have hr := s.band_in h
    rw [stripe, s.stripD_eq hr]
    exact dif_gm (s.move_g.step _ hr) ((s.move_j a).step _ hr) ((s.move_j b).step _ hr)

theorem lifts_strip : LiftsOn s.stripD (lane s.H.w) := by
  unfold stripD
  refine LiftsOn.sum fun i _ => (s.move_v.lifts.apply i).smul ?_
  have h := (s.C.line.dm i).lifts.comp ((LiftsOn.const s.i).pair s.move_y.lifts) (fun _ => s.target)
  exact h

theorem lifts_stripe (a b) : LiftsOn (s.stripe a b) (band s.H.w) :=
  (((lifts_gm s.move_g.lifts (s.move_k a).lifts (s.move_j b).lifts).add
    (lifts_gm s.lifts_strip (s.move_j a).lifts (s.move_j b).lifts)).add
      (lifts_gm s.move_g.lifts (s.move_j a).lifts (s.move_k b).lifts)).mono s.band_in

variable (c : s.Clear) (ha : Price 0 a) (hb : Price 0 b)
include c ha hb

theorem stripe_duo (hr : r ∈ band s.H.w) :
    Duo r 1 0 (s.stripe a b) := by
  have h := s.calm_r c hr
  have f := s.j_duo c ha hr
  have g := s.j_duo c hb hr
  have d : Duo r 1 0 s.stripD :=
    Duo.sum fun i => ((s.v_duo c hr).apply i).smul (h.dm i)
  exact ((h.metric.pair (s.k_duo c ha hr) g).add (d.pair f g)).add
    (h.metric.pair f (s.k_duo c hb hr))

variable [KCartDiff]

theorem read_zero :
    Price s.H.w ((∫ᶻ r in 3..(3+mon s.H.w), bead s.H.w 0 r • s.jacket a b r)
      - s.jacket a b 3) :=
  bead_estimate (s.move_jacket a b).lifts fun _ hr =>
    ((s.move_jacket a b).price_band Subset.rfl
      (fun _ ht => (s.stripe_duo c ha hb ht).price) hr).mono (by simp)

theorem read_one :
    Price s.H.w ((∫ᶻ r in 3..(3+mon s.H.w), bead s.H.w 1 r • s.jacket a b r)
      - s.stripe a b 3) := by
  have h := s.move_jacket a b
  have k : Runs (band s.H.w) (s.stripe a b) (fun t => difZ (s.stripe a b) t 1) :=
    ⟨s.lifts_stripe a b, fun _ ht => (s.stripe_duo c ha hb ht).step⟩
  rw [bead_ibp h.lifts k.lifts h.step]
  exact bead_estimate k.lifts fun _ hr =>
    (k.price_band Subset.rfl (fun _ ht => (s.stripe_duo c ha hb ht).fee) hr).mono (by simp)

end Spoke

end

open ZoomCalc Set Tile StageFloor AxK Kin Kiosk Ext Filter Matrix Cal Kin.Rock

variable [Zoom]

theorem gm_cut (n g u v) :
    gm (cut n g) u v = gm g (tang n *ᵥ u) (tang n *ᵥ v) := by
  rw [← gm_pull, transpose_tang, cut]

theorem gm_entry (g i j) : gm g (Pi.single i 1) (Pi.single j 1) = g i j := by
  simp [gm]

theorem lie_mat [ArcTheory] {g : Inn} {x} (h : HolAt g x) (b : Patch) :
    EE.Spot.lieCov b g x = (Jac b x)ᵀ * g x + difZ g x (b x) + g x * Jac b x := by
  rw [dif_metric_sum h]
  ext i j
  simp only [EE.Spot.lieCov, EE.lieCov, EE.Spot.dv, of_apply, Matrix.add_apply, mul_apply,
    transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_add_distrib, Jac]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem gm_lie [ArcTheory] {g : Inn} {x} (h : HolAt g x) {b : Patch}
    (hb : HolAt b x) (u v) :
    gm (EE.Spot.lieCov b g x) u v =
      gm (g x) (difZ b x u) v + gm (difZ g x (b x)) u v + gm (g x) u (difZ b x v) := by
  rw [lie_mat h, gm, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    hb.difZ_eq_JacR, hb.difZ_eq_JacR]
  rfl

theorem integralZ_entry {α : Type} (μ : MeasureZ α) (f : α → KMat 4 4) (i j) :
    integralZ μ f i j = ∫ᶻ t, f t i j ∂μ := by
  let g (t : α) (i j) := f t i j
  change integralZ μ g i j = _
  rw [integralZ_apply, integralZ_apply]

-- Common background.

set_option linter.unusedSectionVars false

variable [AxK.Theory] [KGeom] [ArcTheory] [SS.ToolsTheory] [IntegrationTheory]
  [GenericTheory] [ElemTheory] [KCartDiff]
  {X X' : Type} [Reps X X']

namespace Spoke

variable (s : Spoke X)

theorem x_eq (r) : s.x r = ktx s.T (r • s.n.val) := by
  rw [x, ride, ptr_face]
  rfl

theorem lining_eq {r} (hr : r ∈ lane s.H.w) (a b) :
    gm (lining (gauze s.H.w s.g) s.T r s.n) a b = s.jacket a b r := by
  rw [lining, ← s.x_eq, s.chart hr, gm_cut, gm_pull, gm_pull, mulVec_mulVec,
    mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [jacket, ← s.push_j hr, ← s.push_j hr, push]

theorem wall_zero (a b) :
    gm (wallObs s.g s.T 0 s.n) a b = s.jacket a b 3 := by
  rw [wallObs, ite_eq_left rfl, gm_cut, jacket, s.start_j, s.start_j, s.start.1]

theorem wall_one (a b) :
    gm (wallObs s.g s.T 1 s.n) a b = s.stripe a b 3 := by
  have h : HolAt s.g (face s.T s.n) := s.C.line.hol s.base
  rw [wallObs, ite_eq_right (by decide), gm_cut, stripe, s.stripD_eq lane_three]
  simp only [s.start.1, s.start.2, s.start_j, s.start_k]
  rw [gm_lie h s.hol_bore]

theorem os_entry (m i j) :
    os s.H.w s.g s.T m s.n i j =
    ∫ᶻ r in 3..(3+mon s.H.w), bead s.H.w m r • s.jacket (Pi.single i 1) (Pi.single j 1) r := by
  have h := lifts_lining (G := fun i => gauze s.H.w (s.G i)) s.C.line.gauze_cell s.base
  rw [ptr_face, face_zero] at h
  have l : LiftsOn (fun r => lining (gauze s.H.w s.g) s.T r s.n) (Icc 3 4) :=
    h.mono subset_kThick
  rw [os, bead_short s.width l m, integralZ_entry]
  refine integralZ_congr' ?_
  rw [boxZ_set_k]
  intro r hr
  rw [Matrix.smul_apply, ← s.lining_eq (s.band_in hr), gm_entry]

theorem boundary (c : s.Clear) (m) :
    Price s.H.w (os s.H.w s.g s.T m s.n - wallObs s.g s.T m s.n) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [Matrix.sub_apply, s.os_entry, ← gm_entry (wallObs s.g s.T m s.n)]
  rcases (show m = 0 ∨ m = 1 from by fin_cases m <;> decide) with rfl | rfl
  · rw [s.wall_zero]
    exact s.read_zero c (price_dir i) (price_dir j)
  · rw [s.wall_one]
    exact s.read_one c (price_dir i) (price_dir j)

theorem y_cabin {r} (h : r ∈ band s.H.w) : s.y r ∈ cabin := by
  have hr := s.band_in h
  have e : s.y r = Kiosk.chute s.H.w s.g (s.x r) :=
    (s.C.chute_eq (s.mem hr) (by
      rw [s.srad_x hr]
      exact (show _ ≤ 8*mon _ from hr.2).trans (by linarith only [mon_pos s.H.w]))).symm
  rw [e]
  apply (s.C.line.chute_cabin (s.mem hr)).mpr
  exact show srad _ ∈ Icc 3 4 from (s.srad_x hr).symm ▸ band_four s.width h

end Spoke

theorem booth_boundary [KShellTheory] [KSeeGeometry] {w : ℝ}
    (hw : 0 < w) {g T} (hg : Booth w g T) (tame : TwoTame g T) (m n) :
    Price w (os w g T m n - wallObs g T m n) := by
  obtain ⟨p, L⟩ := booth_line hw hg
  obtain ⟨Y, V, C⟩ := L.field
  let s : Spoke K :=
    ⟨_, p, _, Y, V, C, 0, T, n, kiosk_at hw (tray_subset (tray_face self_spanTime n))⟩
  have clear : s.Clear :=
    fun _ h => tame _ ⟨s.y_cabin h, (kiosk_mem.mp (s.target (s.band_in h))).2.1⟩
  have e := s.boundary clear m
  exact e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tram
