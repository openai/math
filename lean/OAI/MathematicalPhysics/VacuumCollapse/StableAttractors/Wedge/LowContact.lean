module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Convex -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Chord

-- internal

/-!
# Low contact field estimates in aligned coordinates

From alignment and bounded metric jets (no time comparison necessary),
pointwise bounds for null flow RHS. The angle gain for vertical speed
is just the support gap with observer's momentum axial; interchange
the momenta to bound Hamiltonian relative to dilator as well.
The position errors in these comparisons, and the ratio evolution
errors, are estimates of axial slip and of contact derivatives
respectively. For both we apply Heart's anisotropic contact Taylor
lemma at a single point (Once).

We also give the one-time contact Taylor lemma for general functions
(`read_zero_bound`, for ray integrals of Hamiltonian variations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open scoped Dominance Entries Est

open Ray Cyl

@[expose] public section

/-- Angle from axial momentum. -/
def axisAngle (q : X 3) : ℝ := dist ((len q)⁻¹ • q) (X.cons (-1) 0)

/-- Ratio momentum. -/
def ratioP (q : X 3) : X 2 := (q 0)⁻¹ • X.tail q

/-- Estimates of first-order flow at a phase `(focus+(v, θ), q)`. -/
structure ContactBounds (N : ℕ) (b : Rates) (C v : ℝ) (θ : X 2) (q : X 3)
    (f : Phase 3) : Prop where
  lower :
    (axisAngle q)^2 / C - C * (|v| * (|v| + ‖θ‖) + ‖θ‖ ^ (N + 1)) ≤
      f.1 0 - b.κ * v
  upper :
    f.1 0 - b.κ * v ≤ C * ((axisAngle q)^2 + |v| * (|v| + ‖θ‖) + ‖θ‖ ^ (N + 1))
  angular :
    ‖X.tail f.1 - b.b * θ‖ ≤ C * (|v| + ‖θ‖ ^ (N + 1) + axisAngle q)
  ratio : q 0 < 0 → ‖ratioP q‖ ≤ 1 →
    let p := ratioP q
    ‖fderiv ℝ Wedge.ratioP q f.2 - (b.κ • p - b.b * p)‖ ≤
      C * (|v| + ‖θ‖^2 + ‖p‖^2)

end

-- begin internal

open Meter Gauge Source Chord Set Filter Topology
open scoped EstAuto

namespace LowContact
open scoped PD

/-! ### Evolution of momentum ratios -/

theorem pd_fiber (b : Rates) (x : X 3) (p : X 2) (i : Fin 3) :
    pd i (fun y => fiber (dilator b) (y, p)) x = X.cons 1 p i * X.cons b.κ b.b i := by
  simp only [fiber, dilator, dotProduct, Pi.mul_apply, Pi.sub_apply]
  pdiff
  simp

theorem ratio_der (q v : X 3) (h : q 0 ≠ 0) (i : Fin 2) :
    fderiv ℝ ratioP q v i =
      (q 0)⁻¹ * (v i.succ - v 0 * ratioP q i) := by
  unfold ratioP
  rw [fderiv_eq_sum]
  pdiff
  simp only [axis_pi, Axes.coord_pi]
  revert i; entries

theorem ratio_chain (b : Rates) (m : Slice) {q x : X 3}
    (hg : CAt 1 m x) (ht : Temporal (m x)) (hq : q 0 < 0)
    (i : Fin 3) :
    pd i (fun y => ham (m y) 0 q) x =
      q 0 * (pd (Sum.inl i) (res b m) (x, ratioP q) +
        X.cons 1 (ratioP q) i * X.cons b.κ b.b i) := by
  let p := ratioP q
  have mr : CAt 1 (fun z => (m z.1, z.2)) (x, p) := by est
  have r : CAt 1 (res b m) (x, p) :=
    (((contact_reg ht p).lower le_top).chain
      (f := fun z => (m z.1, z.2)) mr).sub (Chord.fiber_reg _)
  let f := fun z => q 0 * (res b m z + fiber (dilator b) z)
  have eq : (fun y => ham (m y) 0 q) = fun y => f (y, p) := by
    have h := hq.ne
    have dir : -q 0 • (-X.cons 1 p) = q := by unfold p ratioP; entries [h]
    funext y
    have d := ham_dil (m y) 0 (neg_nonneg.mpr hq.le) (-X.cons 1 p)
    rw [dir, mul_zero] at d
    unfold f
    rw [d, res, sub_add_cancel, contact, mul_neg, neg_mul]
  have rf := Chord.fiber_reg (n := 1) b (u := (x, p))
  have fa : DifferentiableAt ℝ f (x, p) :=
    (differentiableAt_const _).mul ((r.diff le_rfl).add (rf.diff le_rfl))
  rw [eq, ← pd_inl _ fa]
  dsimp only [f]
  pdiff
  rw [pd_inl _ (rf.diff le_rfl), pd_fiber]

def ratioErr (b : Rates) (q v : X 3) : X 2 :=
  fderiv ℝ ratioP q v - (b.κ • ratioP q - b.b * ratioP q)

def slice (g : GField) (t : ℝ) : Slice := fun x => g (X.cons t x)

theorem ratio_eq {g : GField} {b : Rates} {t : ℝ} {x q : X 3}
    (hg : TemporalAt 1 g (X.cons t x)) (hq : q 0 < 0) (i : Fin 2) :
    let u := res b (slice g t)
    let z := (x, ratioP q)
    ratioErr b q (rhs g 0 t (x, q)).2 i =
      pd V u z * ratioP q i - pd (Y i) u z := by
  intro u z
  have h : q ≠ 0 := fun e => hq.ne (congrFun e 0)
  have gr : CAt 1 (slice g t) x := hg.smooth.chain (by est)
  have d := ratio_chain b _ gr hg.temporal hq
  rw [rhs_frozen hg.smooth hg.temporal h, ratioErr, Pi.sub_apply, ratio_der _ _ hq.ne]
  unfold slice at d
  simp only [Fin.isValue, d, X.cons_succ, X.cons_zero, one_mul, neg_mul, sub_neg_eq_add,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, V, Y, u, z]
  unfold slice
  have := hq.ne
  field_simp
  ring

/-! ### Null speed and Hamiltonian comparisons in the momentum slot -/

def south : X 3 := X.cons (-1) 0

theorem south_len : len south = 1 := by
  have : south = Pi.single 0 (-1) := by entries (defs := [south])
  simp [this]

theorem south_dot (q : X 3) : south ⬝ᵥ q = -q 0 := by entries (defs := [south])

theorem south_speed {m : Mat 4} (h : Temporal m) :
    speed m 0 south = axialV m := by
  rw [axialV_speed h, show south = -X.cons 1 0 by entries (defs := [south])]

def hat (q : X 3) := (len q)⁻¹ • q

theorem hat_len {q : X 3} (hq : q ≠ 0) : len (hat q) = 1 := by
  simp [hat, abs_of_pos (len_pos.mpr hq), hq]

theorem speed_hat (m : Mat 4) {q : X 3} (hq : q ≠ 0) :
    speed m 0 (hat q) = speed m 0 q := by
  have h := inv_pos.mpr (len_pos.mpr hq)
  have c := clock_dil m 0 h.le q
  have v := vel_dil m 0 h.le q
  rw [mul_zero] at c v
  rw [hat, speed, c, v, speed]
  rw [X.tail_smul, ← mul_smul, mul_right_comm, inv_mul_cancel₀ h.ne', one_mul]

theorem gap_est (M : ℝ) :
    ∃ K > 0, ∀ (m : Mat 4), Temporal m → temporalSize m ≤ M → ∀ (q : X 3), q ≠ 0 →
      let s := speed m 0 q 0 - axialV m 0
      let a := (axisAngle q)^2
      a / K ≤ s ∧ s ≤ K * a ∧
      ∀ V, a / K + hat q ⬝ᵥ (axialV m - V) ≤ (ham m 0 q - q ⬝ᵥ V) / len q := by
  obtain ⟨K, k, gap⟩ := ham_gap 3 M
  refine ⟨K, k, fun m h t q hq => ?_⟩
  have pos (p : X 3) (l : len p = 1) : 0 < radicand m 0 p :=
    (radicand_zero_pos h).mpr (ne_zero_of_mem_shell l)
  have s := pos _ south_len
  have sh := dot_speed h s
  rw [mul_zero, sub_zero, south_speed h, south_dot] at sh
  have g := gap m h t south (hat q) south_len (hat_len hq)
  dsimp only at g
  rw [← sh, speed_is_gradient h (pos _ (hat_len hq)), speed_hat _ hq,
    dotProduct_comm, south_dot, neg_sub_neg, dist_comm, ← div_eq_inv_mul] at g
  refine ⟨g.1, g.2, fun V => ?_⟩
  have f := (gap m h t (hat q) south (hat_len hq) south_len).1
  rw [speed_is_gradient h s, south_speed h, dotProduct_comm, ← div_eq_inv_mul] at f
  rw [dotProduct_sub, ← add_sub_assoc, sub_div]
  apply sub_le_sub
  · refine (le_sub_iff_add_le.mp f).trans_eq ?_
    simpa [hat, div_eq_inv_mul] using ham_dil m 0 (inv_nonneg.mpr (len_pos.mpr hq).le) q
  · exact le_of_eq (by rw [hat, smul_dotProduct, smul_eq_mul, div_eq_inv_mul])

theorem speed_est (M : ℝ) :
    ∃ K : ℝ, ∀ (m : Mat 4), Temporal m → temporalSize m ≤ M → ∀ (q : X 3), q ≠ 0 →
      ‖speed m 0 q - axialV m‖ ≤ K * axisAngle q := by
  let f := fun z : Mat 4 × ℝ × X 3 => speed z.1 z.2.1 z.2.2
  have c := (isCompact_temporal 3 M).prod
    ((isCompact_singleton (x := (0:ℝ))).prod (isCompact_shell 3))
  obtain ⟨K, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := f) c (by
    rintro ⟨m, a, q⟩ ⟨⟨h, _⟩, rfl, l⟩
    have r := speed_reg h ((radicand_zero_pos h).mpr (ne_zero_of_mem_shell l))
    obtain ⟨K, T, u, v⟩ := (r.lower (le_top (a := 1))).exists_lipschitzOnWith
    exact ⟨K, T, mem_nhdsWithin_of_mem_nhds u, v⟩)
  refine ⟨K, fun m h s q hq => ?_⟩
  have e := lip.dist_le_mul (x := (m, 0, hat q)) ⟨⟨h, s⟩, rfl, hat_len hq⟩
    (y := (m, 0, south)) ⟨⟨h, s⟩, rfl, south_len⟩
  rw [← dist_eq_norm]
  simpa [f, south_speed h, speed_hat m hq, Prod.dist_eq] using! e

/-! ### Position errors

Work with nonstandard metrics and points on which we have the hypotheses of
`contactSegment`. Prove Big-O estimates; the same infinite constant will serve
for *all* such data, which gives the theorem by transfer. -/

structure Data (c : Config) (b : Rates) (M : ℝ)
    (g : ℋ GField) (t : ℋ ℝ) (x : ℋ (X 3)) : Prop where
  many : 1 ≤ c.N
  small : Ev (‖x‖ ≤ 1)
  along : Ev (∀ y ∈ segment ℝ (X.cons t focus) (X.cons t (focus+x)),
    TemporalAt (c.N+2) g y ∧ temporalSize (g y) ≤ M ∧ ‖tape (c.N+2) g y‖ ≤ M)
  axis : Ev (skew c b (slice g t) = 0)

theorem cons_seg {t : ℝ} {a b y : X 3} (h : y ∈ segment ℝ a b) :
    X.cons t y ∈ segment ℝ (X.cons t a) (X.cons t b) := by
  rw [segment_eq_image'] at *
  obtain ⟨u, h, rfl⟩ := h
  exact ⟨u, h, by entries⟩

variable {c : Config} {b : Rates} {M : ℝ} {g : ℋ GField} {t : ℋ ℝ} {x q : ℋ (X 3)}

def endpoint (t : ℝ) (x : X 3) := X.cons t (focus+x)

def vRate (c : Config) (x : X 3) : ℝ :=
  |x 0| * (|x 0| + ‖X.tail x‖) + ‖X.tail x‖ ^ (c.N + 1)

def yRate (c : Config) (x : X 3) : ℝ := |x 0| + ‖X.tail x‖ ^ (c.N + 1)

def pRate (x q : X 3) : ℝ := |x 0| + ‖X.tail x‖^2 + ‖ratioP q‖^2

def drift (b : Rates) (x : X 3) := X.cons b.κ b.b * x

namespace Data
open scoped EO

variable (h : Data c b M g t x)
include h

theorem model : SliceModel ordinary c b (focus+x) (slice g t) := by
  refine ⟨fun y hy => ?_, h.axis⟩
  let k := c.N+2
  have e : Ev (TemporalAt k g (X.cons t y) ∧ temporalSize (g (X.cons t y)) ≤ M ∧
      ‖tape k g (X.cons t y)‖ ≤ M) := by
    evt [h.along, hy] with a s
    simpa [k] using a _ (cons_seg s)
  have gs : ordinary.Sym (c.N + 2) g (X.cons t y) 1 1 := by
    rw [show (c.N : ℕ∞) + 2 = k by simp [k], sym_iff_tape_dom]
    refine ⟨by evt [e] with r; exact r.1.smooth, M, ?_⟩
    evt [e] with r; simpa using r.2.2
  refine ⟨gs.xslice, AtTemp.of_size ?_ ?_⟩
  · evt [e] with r; exact r.1.temporal
  · exact .of_temporalSize_le (e.mono fun r => r.2.1)

theorem at_end :
    Ev (TemporalAt 1 g (endpoint t x) ∧ temporalSize (g (endpoint t x)) ≤ M) := by
  evt [h.along] with r
  obtain ⟨f, u, _⟩ := r _ (right_mem_segment ..)
  exact ⟨f.of_le (by enat_omega), u⟩

theorem base : ordinary.Dom (x 0) 1 ∧ ordinary.Dom (X.tail x) 1 := by
  have s : ordinary.Dom x 1 := Dom.of_le (by simpa using h.small)
  exact ⟨s.coord 0, s.tail⟩

theorem slips :
    ordinary.Dom ((axialV (g (endpoint t x)) - drift b x) 0) (vRate c x) ∧
    ordinary.Dom (axialV (g (endpoint t x)) - drift b x) (yRate c x) := by
  have w : PointRange ordinary c (focus+x) 0 (vRate c x) (|x 0| + ‖X.tail x‖)
      (yRate c x) (yRate c x) := by
    unfold vRate yRate
    refine ⟨h.many, ?_, ?_, Dom.refl, ?_, ?_, ?_, ?_, ?_, Sym.const ?_, Sym.const ?_, Sym.zero⟩
    all_goals change ordinary.Dom _ _
    all_goals try simp only [add_sub_cancel_left]
    all_goals dominance! only [h.base, h.many]
  simpa [slipV, slice, dilator, endpoint, drift] using h.model.slip w

theorem ratio_bound (hq : Ev (q 0 < 0)) (p : ordinary.Dom (ratioP q) 1) :
    ordinary.Dom (ratioErr b q (rhs g 0 t (focus+x, q)).2) (pRate x q) := by
  let A : ℋ ℝ := |x 0| + ‖X.tail x‖ + ‖ratioP q‖
  have w : PointRange ordinary c (focus+x) (ratioP q) (pRate x q) A A (pRate x q) := by
    unfold A pRate
    refine ⟨h.many, ?_, Dom.refl, ?_, ?_, ?_, ?_, ?_, Dom.refl, Sym.const ?_, Sym.const ?_,
      Sym.const ?_⟩
    all_goals change ordinary.Dom _ _
    all_goals try simp only [add_sub_cancel_left]
    all_goals dominance! only [h.base, h.many, p]
  refine Dom.pi fun i => ?_
  have v : ordinary.Dom (pd V (res b (slice g t)) (focus+x, ratioP q)) A := h.model.dq w V
  have u := h.model.dq w (Y i)
  simp only [cost_y] at u
  have pi : ordinary.Dom (ratioP q i) A := w.mom.val.coord i
  refine (((v.mul_real pi).trans w.ab).sub u).congr ?_
  evt [h.at_end, hq] with e n
  exact (ratio_eq e.1 n i).symm

theorem dot_bound (hq : Ev (q ≠ 0)) :
    ordinary.Dom (hat q ⬝ᵥ (axialV (g (endpoint t x)) - drift b x)) (yRate c x) := by
  have p : ordinary.Dom (hat q) 1 := Dom.of_le (by
    evt [hq] with n
    rw [abs_one]
    exact norm_le_one_of_mem_shell (hat_len n))
  simpa using p.dot h.slips.2

theorem angular_bound (hq : Ev (q ≠ 0)) :
    ordinary.Dom (X.tail (speed (g (endpoint t x)) 0 q) - b.b * X.tail x)
      (yRate c x + axisAngle q) := by
  have r : ordinary.Dom (speed (g (endpoint t x)) 0 q - axialV (g (endpoint t x))) (axisAngle q) := by
    obtain ⟨K, lip⟩ := speed_est M
    refine ⟨K, ?_⟩
    evt [h.at_end, hq] with e n
    rw [abs_of_nonneg (show 0 ≤ axisAngle q from dist_nonneg)]
    exact lip _ e.1.temporal e.2 q n
  have e : ordinary.Dom (speed (g (endpoint t x)) 0 q - drift b x)
      (yRate c x + axisAngle q) := by
    simpa using (r.add_max h.slips.2).trans (b := yRate c x + axisAngle q) (by
      unfold yRate
      dominance only [show Ev (0 ≤ axisAngle q) from Ev.all dist_nonneg])
  refine e.tail.congr (Ev.all ?_)
  intro
  simp only [drift, X.tail_sub]
  entries

end Data

/-! ### Assembly and uniformization -/

def big : ℋ ℝ := Cur.n

theorem high (c : ℝ) : Ev (c < big) := by
  obtain ⟨n, h⟩ := exists_nat_gt c
  evt [Ev.le_n n] with r
  exact lt_of_lt_of_le h (Nat.cast_le.mpr r)

theorem absorb {E : Type} [NormedAddCommGroup E] {x : ℋ E} {r : ℋ ℝ}
    (hx : ordinary.Dom x r) (hr : ∀ [Cur], 0 ≤ r) : Ev (‖x‖ ≤ big * r) := by
  obtain ⟨c, h⟩ := hx
  evt [h, high c] with a b
  rw [abs_of_nonneg hr] at a
  exact a.trans (mul_le_mul_of_nonneg_right b.le hr)

theorem at_big (h : Data c b M g t x) (hq : Ev (q ≠ 0)) :
    Ev (ContactBounds c.N b big (x 0) (X.tail x) q (rhs g 0 t (focus+x, q)) ∧
      axisAngle q ^ 2 / big - big * yRate c x ≤
        (ham (g (endpoint t x)) 0 q - q ⬝ᵥ drift b x) / len q) := by
  have ratio : Ev (q 0 < 0 → ‖ratioP q‖ ≤ 1 →
      ‖ratioErr b q (rhs g 0 t (focus+x, q)).2‖ ≤ big * pRate x q) :=
    Ev.imp_iff.mpr fun hn => Ev.imp_iff.mpr fun hp =>
      absorb (h.ratio_bound hn (Dom.of_le (by simpa using hp))) (by intro; unfold pRate; positivity)
  have yy : ∀ [Cur], 0 ≤ yRate c x := by intro; unfold yRate; positivity
  have aa := absorb (h.angular_bound hq) (add_nonneg yy dist_nonneg)
  have ss := absorb h.slips.1 (by intro; unfold vRate; positivity)
  have dd := absorb (h.dot_bound hq) yy
  obtain ⟨K, k, gap⟩ := gap_est M
  evt [h.at_end, hq, high K, ratio, aa, ss, dd] with e n l r a s d
  have fs : (rhs g 0 t (focus+x, q)).1 = speed (g (endpoint t x)) 0 q :=
    congrArg Prod.fst (rhs_frozen e.1.smooth e.1.temporal n)
  unfold drift at s
  rw [Pi.sub_apply, Pi.mul_apply, X.cons_zero, Real.norm_eq_abs, abs_le] at s
  rw [Real.norm_eq_abs, abs_le] at d
  obtain ⟨lo, hi, hv⟩ := gap _ e.1.temporal e.2 q n
  have lt := div_le_div_of_nonneg_left (sq_nonneg (axisAngle q)) k l.le
  have split := (sub_add_sub_cancel (speed (g (endpoint t x)) 0 q 0)
    (axialV (g (endpoint t x)) 0) (b.κ * x 0)).symm
  refine ⟨⟨?_, ?_, by rw [fs]; exact a, r⟩, le_trans ?_ (hv _)⟩
  · rw [fs, split, sub_eq_add_neg]
    exact add_le_add (lt.trans lo) s.1
  · rw [fs, split, add_assoc, mul_add]
    exact add_le_add (hi.trans (mul_le_mul_of_nonneg_right l.le (sq_nonneg _))) s.2
  · rw [sub_eq_add_neg]
    exact add_le_add lt d.1

end LowContact
open LowContact

-- end internal

/-- Segment version, including strict support estimate in momentum. -/
public theorem contactSegment {c : Source.Config} {b : Rates} (hb : Source.Good c b) (M : ℝ) :
    ∃ C > 0, ∀ (g : GField) (t : ℝ) (x : X 3), ‖x‖ ≤ 1 →
      (∀ y ∈ segment ℝ (X.cons t focus) (X.cons t (focus+x)),
        TemporalAt (c.N+2) g y ∧ temporalSize (g y) ≤ M ∧ ‖tape (c.N+2) g y‖ ≤ M) →
      skew c b (fun x => g (X.cons t x)) = 0 →
      ∀ q : X 3, q ≠ 0 →
        ContactBounds c.N b C (x 0) (X.tail x) q (rhs g 0 t (focus+x, q)) ∧
        (axisAngle q)^2 / C - C * (|x 0| + ‖X.tail x‖ ^ (c.N+1)) ≤
          (ham (g (X.cons t (focus+x))) 0 q -
            q ⬝ᵥ (X.cons b.κ b.b * x)) / len q := /-impl-/ by
  apply Ev.const_iff.mp
  refine Ev.exists_iff.mpr ⟨big, (high 0).and ?_⟩
  refine Ev.forall_iff.mpr fun g => Ev.forall_iff.mpr fun t => Ev.forall_iff.mpr fun x =>
    Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun h => Ev.imp_iff.mpr fun a =>
    Ev.forall_iff.mpr fun q => Ev.imp_iff.mpr fun n =>
      at_big (M := M) ⟨le_trans (by decide) hb.many, hx, h, a⟩ n

/-- Specialize to a small ball with uniform metric bounds. -/
public theorem contactBounds {c : Source.Config} {b : Rates} (hb : Source.Good c b) (M : ℝ) :
    ∃ C > 0, ∀ (g : GField) (t : ℝ),
      (∀ x, ‖x‖ ≤ 0.01 →
        let y := X.cons t (focus+x)
        TemporalAt (c.N+2) g y ∧
        temporalSize (g y) ≤ M ∧ ‖tape (c.N+2) g y‖ ≤ M) →
      skew c b (fun x => g (X.cons t x)) = 0 →
      ∀ (x : X 3), ‖x‖ ≤ 0.01 → ∀ q : X 3, q ≠ 0 →
        ContactBounds c.N b C (x 0) (X.tail x) q (rhs g 0 t (focus+x, q)) := /-impl-/ by
  obtain ⟨C, p, s⟩ := contactSegment hb M
  refine ⟨C, p, fun g t h a x hx q n => (s g t x (hx.trans (by norm_num)) ?_ a q n).1⟩
  intro y hy
  rw [segment_eq_image'] at hy
  obtain ⟨u, ⟨lo, hi⟩, rfl⟩ := hy
  dsimp only
  erw [show X.cons t focus + u • (X.cons t (focus+x) - X.cons t focus) =
    X.cons t (focus + u • x) by entries]
  apply h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg lo]
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans hx

section
open Source

/-- Position and momentum ratio given their rescaled versions. -/
@[expose] public def stageDil (b : Rates) (d : ℝ) (z : Stage) : Stage :=
  (focus + Wedge.dil b d z.1, fun i => d ^ (1 - αs b i) * z.2 i)

/-- Contact Taylor estimate, version at fixed time. -/
public theorem read_zero_bound {c : Config} {b : Rates} (hb : Source.Good c b)
    {G : Gauge} {k : ℕ∞}
    {f : ℋ (Stage → ℝ)} {z : ℋ Stage} {d s : ℋ ℝ}
    (hd : Ev (0 < d)) (hd' : G.Dom d 1) (hz : G.Dom z 1)
    (hr : Ev (Source.read c f = 0))
    (hf : ∀ y : ℋ Stage, Ev (y ∈ segment ℝ pole (stageDil b d z)) →
      G.Sym (k + c.N + 2) f y 1 s) :
    G.Sym k (fun x => f (stageDil b d x) / d) z 1 (s * d ^ (0.4 * αs b 0)) := /-impl-/ by
  let M : Meter Stage Ix := ⟨G, k, z, 1, ⊤⟩
  let U : ℋ (Stage → Stage) := stageDil b d
  have band : Band c b M.G d := ⟨hb, (by evt [hd] with h; exact h.le), hd'⟩
  have hz' : M.S (fun z => z) 1 := Drift.id.sym hz
  have w : phaseRange M c b d U := by
    apply band.phase
    · intro i
      simp only [U, stageDil, Pi.add_apply, add_sub_cancel_left, Wedge.dil, S]
      est
    · intro i
      simp only [U, stageDil, S]
      est
  have a : Aligned M c U (fun _ => f) s := by
    constructor
    · exact Sym.const (Dom.of_le (by evt [hr] with h; simp [h]))
    · intro t ht
      refine Pack.once (w.stop ht) ?_
      change G.Sym (k+_) f _ 1 s
      rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc]
      refine hf _ ?_
      evt [ht] with h
      rw [segment_eq_image']
      exact ⟨t, h, rfl⟩
  have e := a.value w
  simp only [div_eq_mul_inv]
  refine (e.mul (Sym.const (s := d⁻¹) Dom.refl)).mono ?_
  unfold shellGain
  change G.Dom _ _
  dominance! only [hd]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
