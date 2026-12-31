module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Differential of the optical residual

Identity used to solve the linearized equation. If KL is viewed as
a function of the mixed variables, only momentum derivatives of KL
occur in this identity. This feature is particularly useful if KL
is only known to be small where the seat of the phase point lies
in a given spacetime region.

We also give the contact identity for the mixed-to-target projection
and a formula for normal derivatives of the transport operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc
open scoped FastInstances

variable [Zoom]

namespace TS

/-- Position coordinate vector. -/
def ex (i : Fin 3) : TS K := (0, Pi.single i 1, 0)

/-- Momentum coordinate vector. -/
def ep (i : Fin 3) : TS K := (0, 0, Pi.single i 1)

/-- Spatial position variation. -/
def dx (u : KV 3) : TS K := (0,u,0)

/-- Momentum variation. -/
def dp (u : KV 3) : TS K := (0,0,u)

theorem sum_coord (z : TS K) :
    z.1 • tick + (∑ i, z.2.1 i • ex i) + (∑ i, z.2.2 i • ep i) = z := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  all_goals simp [tick, ex, ep, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
    Pi.single_apply, mul_ite]

/-- Pairing of two vectors. -/
def pair (z w : TS K) : K :=
  z.1 * w.1 + z.2.1 ⬝ᵥ w.2.1 + z.2.2 ⬝ᵥ w.2.2

theorem pair_comm (z w : TS K) : z.pair w = w.pair z := by
  rw [pair, pair, mul_comm, dotProduct_comm z.2.1, dotProduct_comm z.2.2]

end TS

variable [ArcTheory]
variable {f g : TS K → K} {x y : TS K}

theorem pair_grad (hf : HolAt f x) (v : TS K) :
    v.pair (gradTS f x) = difZ f x v := by
  conv_rhs => rw [← v.sum_coord]
  simp only [hf.difZ_dir_add, hf.difZ_dir_smul, hf.difZ_dir_sum]
  rfl

theorem exchange_grad (hf : HolAt f x) (hg : HolAt g y) :
    difZ f x (gradTS g y) = difZ g y (gradTS f x) :=
  (pair_grad hf _).symm.trans ((TS.pair_comm _ _).trans (pair_grad hg _))

theorem holAt_grad (hf : HolAt f x) : HolAt (gradTS f) x :=
  (hf.holAt_difZ_const _).pair
    ((holAt_pi_iff.mpr fun _ => hf.holAt_difZ_const _).pair
      (holAt_pi_iff.mpr fun _ => hf.holAt_difZ_const _))

theorem difZ_grad (hf : HolAt f x) (v : TS K) :
    difZ (gradTS f) x v = gradTS (fun z => difZ f z v) x := by
  have h := (holAt_grad hf).hasDifZ v
  exact Prod.ext (h.fst.difZ.symm.trans (hf.difZ_comm v TS.tick)) (Prod.ext
    (funext fun i => (h.snd.fst.apply i).difZ.symm.trans (hf.difZ_comm v (TS.ex i)))
    (funext fun i => (h.snd.snd.apply i).difZ.symm.trans (hf.difZ_comm v (TS.ep i))))

theorem pair_difZ_grad (hf : HolAt f x) (v w : TS K) :
    w.pair (difZ (gradTS f) x v) = v.pair (difZ (gradTS f) x w) := by
  rw [difZ_grad hf, difZ_grad hf, pair_grad (hf.holAt_difZ_const _),
    pair_grad (hf.holAt_difZ_const _)]
  exact hf.difZ_comm _ _

/-- Composition, with inner function first. -/
theorem alongZ {A B C : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Arcs C]
    {f : A → B} {x : A} {g : B → C}
    (hf : HolAt f x) (hg : HolAt g (f x)) : HolAt (fun y => g (f y)) x :=
  hg.comp hf

namespace TS

variable {A : TS K → K} {z : TS K}

theorem holAt_cast (h : HolAt A z) : HolAt (castTo A) z :=
  (HolAt.id (x := z)).fst.pair
    ((HolAt.id.snd.fst.add (holAt_grad h).snd.snd).pair HolAt.id.snd.snd)

theorem hasDifZ_cast (h : HolAt A z) (v : TS K) :
    HasDifZ (castTo A) z v
      (v.1, v.2.1 + (difZ (gradTS A) z v).2.2, v.2.2) := by
  have i := HasDifZ.id (x := z) (v := v)
  exact i.fst.pair ((i.snd.fst.add ((holAt_grad h).hasDifZ v).snd.snd).pair i.snd.snd)

end TS

namespace Booth

open TS
variable {b : Booth K} {G : KV 4 → KMat 4 4} {A Q : TS K → K} {z : TS K}

/-- Local regularity hypotheses for linearization at a point
(no regularity in spacetime assumed on the metric). -/
structure Edge (b : Booth K) (G : KV 4 → KMat 4 4) (A Q : TS K → K) (z : TS K) : Prop where
  generator : HolAt A z
  root : HolAt (OpticK.root (G z.loc)) (z.2.2 + (gradTS A z).2.1)
  goal : HolAt (b.target Q) (z.castTo A)

namespace Edge

variable (h : b.Edge G A Q z)
include h

set_option quotPrecheck false in
local notation "P" => z.2.2 + (gradTS A z).2.1
local notation "K₀" => OpticK.root (G z.loc)
local notation "H" => b.target Q
local notation "M" => b.pkAlg (G z.loc) Q z
local notation "L" => b.pkl G A Q
local notation "a" => gradTS A z
local notation "Z₀" => z.castTo A
local notation "V" => b.pArrow G A Q z

theorem alg : HolAt M a :=
  let j := HolAt.id (x := a)
  ((alongZ ((HolAt.const z.2.2).add j.snd.fst) h.root).add j.fst).sub
    (alongZ ((HolAt.const z.1).pair
      (((HolAt.const z.2.1).add j.snd.snd).pair (HolAt.const z.2.2))) h.goal)

theorem slope (v : TS K) :
    difZ M a v =
      difZ K₀ P v.2.1 + v.1 - difZ H Z₀ (dx v.2.2) := by
  have k := HasDifZ.id (x := a) (v := v)
  have r := (((HasDifZ.const z.2.2).add k.snd.fst).comp h.root).add k.fst
  have s := ((HasDifZ.const z.1).pair
    (((HasDifZ.const z.2.1).add k.snd.snd).pair (HasDifZ.const z.2.2))).comp h.goal
  rw [zero_add] at r s
  exact (r.sub s).difZ

theorem arrow_t : V.1 = 1 := by
  have e := h.slope tick
  change V.1 = difZ K₀ P 0 + 1 - difZ H Z₀ 0 at e
  simpa only [difZ_dir_zero, zero_add, sub_zero] using e

theorem arrow_x (i : Fin 3) :
    V.2.1 i = difZ K₀ P (Pi.single i 1) := by
  have e := h.slope (ex i)
  change V.2.1 i = difZ K₀ P (Pi.single i 1) + 0 - difZ H Z₀ 0 at e
  simpa only [difZ_dir_zero, add_zero, sub_zero] using e

theorem arrow_p : V.2.2 = -(gradTS H Z₀).2.1 := by
  funext i
  have e := h.slope (ep i)
  change V.2.2 i = difZ K₀ P 0 + 0 - (gradTS H Z₀).2.1 i at e
  rw [difZ_dir_zero, zero_add, zero_sub] at e
  exact e

theorem p_slope (p : KV 3) :
    difZ L z (dp p) =
      difZ M a (difZ (gradTS A) z (dp p)) + difZ K₀ P p - difZ H Z₀ (dp p) := by
  let w := difZ (gradTS A) z (dp p)
  have i := HasDifZ.id (x := z) (v := dp p)
  have j := (holAt_grad h.generator).hasDifZ (dp p)
  have r := ((i.snd.snd.add j.snd.fst).comp h.root).add j.fst
  have e := r.sub ((hasDifZ_cast h.generator (dp p)).comp h.goal)
  have k : (dp p).1 = (0 : K) := rfl
  have k' : (dp p).2.1 = (0 : KV 3) := rfl
  rw [k, k', zero_add] at e
  have slope' : HasDifZ L z (dp p)
      (difZ K₀ P (p + w.2.1) + w.1 - difZ H Z₀ (0, w.2.2, p)) := by
    apply e.congr_line
    filter_upwards with t
    have hl : loc (z+t • dp p) = z.loc := by
      change ktx (z.1 + t • (0 : K)) (z.2.1 + t • (0 : KV 3)) = _
      rw [smul_zero, smul_zero, add_zero, add_zero]
      rfl
    rw [pkl_eq, hl]
  rw [slope'.difZ, h.slope, h.root.difZ_dir_add]
  have m : (0, w.2.2, p) = dx w.2.2 + dp p :=
    Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [m, h.goal.difZ_dir_add]
  dsimp only [w]
  karith

theorem corrected (i : Fin 3) :
    (gradTS L z).2.2 i =
      (difZ (gradTS A) z V).2.2 i + V.2.1 i - (gradTS H Z₀).2.2 i := by
  have eq : difZ M a (difZ (gradTS A) z (ep i)) = (difZ (gradTS A) z V).2.2 i := by
    have w := ((holAt_grad h.generator).hasDifZ V).snd.snd.apply i
    rw [difZ_grad h.generator (ep i),
      exchange_grad h.alg (h.generator.holAt_difZ_const _)]
    exact w.difZ
  rw [← eq, h.arrow_x]
  exact h.p_slope _

/-- Casting to target coordinates pushes the linearization vector
to the target vector plus an error given just by derivatives
of the residual. -/
theorem push :
    difZ (castTo A) z V = tick + ham H Z₀ + dx (gradTS L z).2.2 := by
  rw [(hasDifZ_cast h.generator V).difZ]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · change V.1 = 1 + 0 + 0
    rw [h.arrow_t, add_zero, add_zero]
  · change V.2.1 i + (difZ (gradTS A) z V).2.2 i =
      0 + (gradTS H Z₀).2.2 i + (gradTS L z).2.2 i
    karith [h.corrected i]
  · change V.2.2 = 0 + -(gradTS H Z₀).2.1 + 0
    rw [h.arrow_p, zero_add, add_zero]

theorem push_grad {B : TS K → K} (hB : HolAt B Z₀) :
    difZ (fun y => B (TS.castTo A y)) z V =
      difZ B Z₀ (tick + ham H Z₀ + dx (gradTS L z).2.2) := by
  rw [← h.push]
  exact (((holAt_cast h.generator).hasDifZ V).comp hB).difZ

end Edge
end Booth

open Filter

/-! ### Variations in the generator -/

variable {A B : TS K → K} {z : TS K}

theorem gradTS_add (h : HolAt A z) (k : HolAt B z) :
    gradTS (A+B) z = gradTS A z + gradTS B z :=
  Prod.ext (h.difZ_add k _) (Prod.ext
    (funext fun _ => h.difZ_add k _)
    (funext fun _ => h.difZ_add k _))

omit [ArcTheory] in
theorem gradTS_smul (A : TS K → K) (z : TS K) (s : K) :
    gradTS (s • A) z = s • gradTS A z :=
  Prod.ext (difZ_times A _ _ _) (Prod.ext
    (funext fun _ => difZ_times A _ _ _)
    (funext fun _ => difZ_times A _ _ _))

theorem gradTS_linear (h : HolAt A z) (k : HolAt B z) (s : K) :
    gradTS (A + s • B) z = gradTS A z + s • gradTS B z := by
  have j : HolAt (s • B) z := (HolAt.const s).smul k
  rw [gradTS_add h j, gradTS_smul]

namespace Booth

variable {b : Booth K} {G : KV 4 → KMat 4 4} {Q : TS K → K}

/-- First variation of KL with respect to A. -/
theorem Edge.hasDifZ_pkl (h : b.Edge G A Q z) (k : HolAt B z) :
    HasDifZ (fun a => b.pkl G a Q z) A B (difZ B z (b.pArrow G A Q z)) := by
  rw [pArrow, ← exchange_grad h.alg k]
  apply (h.alg.hasDifZ _).congr_line
  filter_upwards with s
  rw [pkl, gradTS_linear h.generator k]

end Booth

open TS

/-! ### Contact identity -/

omit [ArcTheory] in
theorem difZ_of_linear {X V : Type} [Add X] [SMul K X]
    [AddCommGroup V] [Module K V] [Prices V] [PriceGroup V]
    {f : X → V} {x v : X} {y : V}
    (h : ∀ᶠ t : K in nhdsZ 0, f (x+t • v) = f x + t • y) :
    difZ f x v = y := by
  apply HasDifZ.difZ
  apply hasDifZ_iff_limZ.mpr
  apply (LimZ.const y).congr
  filter_upwards [h.filter_mono puncturedZ_le, eventually_ne_puncturedZ] with t ht hn
  rw [ht, add_sub_cancel_left, inv_smul_smul₀ hn]

omit [ArcTheory] in
private theorem one_add_pos : ∀ᶠ t : K in nhdsZ 0, 0 < 1 + t := by
  refine eventually_nhdsZ_iff.mpr ⟨1, fun t ht => ?_⟩
  rw [sub_zero] at ht
  have j := (ht.high zero_lt_one).abs_lt_mon
  rw [mon_zero] at j
  karith [(abs_lt.mp j).1]

omit [ArcTheory] in
theorem TS.line_rise (z : TS K) (t : K) :
    z + t • dp z.2.2 = z.rise (1+t) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change z.1 + t • 0 = z.1; rw [smul_zero, add_zero]
  · change z.2.1 + t • 0 = z.2.1; rw [smul_zero, add_zero]
  · change z.2.2 + t • z.2.2 = (1+t) • z.2.2
    rw [add_smul, one_smul]

omit [ArcTheory] in
theorem Lofted.euler (l : Lofted Set.univ A) (z : TS K) :
    difZ A z (dp z.2.2) = A z := by
  apply difZ_of_linear
  filter_upwards [one_add_pos] with t ht
  rw [line_rise, l (Set.mem_univ z) ht (Set.mem_univ _), add_smul, one_smul]

theorem Lofted.euler_grad (l : Lofted Set.univ A) (h : HolAt A z) :
    difZ (gradTS A) z (dp z.2.2) = ((gradTS A z).1, (gradTS A z).2.1, 0) := by
  apply difZ_of_linear
  filter_upwards [one_add_pos, (limZ_line z (dp z.2.2)).tendsto.eventually h.eventually]
    with t ht hy
  rw [line_rise] at hy ⊢
  have e : ∀ᶠ y : TS K in nhdsZ z, A (y.rise (1+t)) = (1+t) * A y :=
    Eventually.of_forall fun y => l (Set.mem_univ y) ht (Set.mem_univ _)
  rw [gradTS_rise ht.ne' hy.hasDifZ e, add_mul, one_mul, add_smul, one_smul]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (gradTS A z).2.2 = (gradTS A z).2.2 + t • 0
  rw [smul_zero, add_zero]

omit [ArcTheory] in
theorem TS.pair_dp (p : KV 3) (v : TS K) : (dp p).pair v = p ⬝ᵥ v.2.2 := by
  change 0 * _ + 0 ⬝ᵥ v.2.1 + _ = _
  rw [zero_mul, zero_dotProduct, zero_add, zero_add]
  rfl

/-- Spatial tautological form identity. -/
theorem Lofted.contact (l : Lofted Set.univ A) (h : HolAt A z) {v : TS K} (ht : v.1 = 0) :
    z.2.2 ⬝ᵥ (difZ (castTo A) z v).2.1 = (z.2.2 + (gradTS A z).2.1) ⬝ᵥ v.2.1 := by
  rw [(hasDifZ_cast h v).difZ, add_dotProduct]
  change z.2.2 ⬝ᵥ (v.2.1 + (difZ (gradTS A) z v).2.2) = _
  rw [dotProduct_add, ← TS.pair_dp z.2.2 (difZ (gradTS A) z v),
    pair_difZ_grad h, l.euler_grad h]
  change _ + (v.1 * _ + v.2.1 ⬝ᵥ (gradTS A z).2.1 + v.2.2 ⬝ᵥ 0) = _
  rw [ht, zero_mul, dotProduct_zero, zero_add, add_zero, dotProduct_comm v.2.1]

/-! ### First jets at the foot -/

/-- Differentiate the derivative of g at variable basepoint x in
variable direction w. -/
theorem throughZ {X V W : Type} [Add X] [SMul K X]
    [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
    {x w : X → V} {p v : X} {a b : V} {g : V → W}
    (hx : HasDifZ x p v a) (hw : HasDifZ w p v b) (hg : HolAt g (x p)) :
    HasDifZ (fun y => difZ g (x y) (w y)) p v
      (difZ (fun z => difZ g z a) (x p) (w p) + difZ g (x p) b) := by
  let f := fun j : V × V => difZ g j.1 j.2
  have hf : HolAt f (x p, w p) := hg.holAt_difZ _
  refine ((hx.pair hw).comp hf).congr_value ?_
  change difZ f (x p, w p) (a,b) = _
  have t : (a,b) = (a,0) + (0,b) := Prod.ext (add_zero _).symm (zero_add _).symm
  rw [t, hf.difZ_dir_add]
  apply congrArg₂ (· + ·)
  · rw [hg.difZ_comm]
    exact (((HasDifZ.id (x := x p) (v := a)).pair (HasDifZ.const (w p))).comp hf).difZ.symm
  · apply difZ_of_linear
    filter_upwards with r
    change difZ g (x p + r • 0) (w p + r • b) = difZ g (x p) (w p) + _
    rw [smul_zero, add_zero, hg.difZ_dir_add, hg.difZ_dir_smul]

omit [ArcTheory] in
theorem holAt_foot (z : TS K) : HolAt foot z := by
  have j := HolAt.id (x := z)
  refine j.fst.pair (HolAt.pair ?_ ?_)
  · rw [holAt_pi_iff]
    exact three (j.snd.fst.apply 0) (HolAt.const 3) (j.snd.fst.apply 2)
  · rw [holAt_pi_iff]
    exact three (j.snd.snd.apply 0) (HolAt.const 0) (j.snd.snd.apply 2)

theorem holAt_west (hne : z.2.2 0 ≠ 0) : HolAt west z := by
  have j := HolAt.id (x := z)
  exact j.fst.pair (j.snd.fst.pair (((j.snd.snd.apply 0).neg.inv
    (neg_ne_zero.mpr hne)).smul j.snd.snd))

theorem holAt_rehom (hne : z.2.2 0 ≠ 0) (h : HolAt A z.west) :
    HolAt (rehom A) z :=
  ((HolAt.id (x := z)).snd.snd.apply 0).neg.mul (alongZ (holAt_west hne) h)

theorem holAt_clean (h : HolAt (rehom A) z) (hf : HolAt (rehom A) z.foot) :
    HolAt (clean A) z :=
  let k := holAt_foot z
  (h.sub (alongZ k hf)).sub (alongZ (k.pair (HolAt.id.sub k)) (hf.holAt_difZ _))

theorem difZ_clean (h : HolAt (rehom A) z) (hz : z.foot = z) (v : TS K) :
    difZ (clean A) z v = 0 := by
  have hf : HolAt (rehom A) z.foot := hz.symm ▸ h
  have i := (holAt_foot z).hasDifZ v
  have a := throughZ i (HasDifZ.id.sub i) hf
  have d := (((h.hasDifZ v).sub (i.comp hf)).sub a).difZ
  rw [hz, sub_self, difZ_dir_zero, zero_add, h.difZ_dir_sub, sub_self] at d
  exact d

namespace TS

/-- Tangent vectors to the foot. -/
def Tangent (v : TS K) : Prop := v.2.1 1 = 0 ∧ v.2.2 1 = 0

omit [ArcTheory] in
theorem Tangent.foot_line {v : TS K} (h : Tangent v) (hz : z.foot = z) (t : K) :
    foot (z+t • v) = z+t • v := by
  obtain ⟨x,p⟩ := foot_eq.mp hz
  rw [foot_eq]
  change z.2.1 1 + t * v.2.1 1 = 3 ∧ z.2.2 1 + t * v.2.2 1 = 0
  rw [h.1, h.2, mul_zero, add_zero, add_zero]
  exact ⟨x,p⟩

omit [ArcTheory] in
theorem Tangent.congr {v : TS K} (h : Tangent v) (hz : z.foot = z)
    (e : ∀ᶠ y in nhdsZ z, y.foot = y → A y = B y) :
    difZ A z v = difZ B z v := by
  apply difZ_congr_line
  filter_upwards [(limZ_line z v).tendsto.eventually e] with t g
  exact g (h.foot_line hz t)

omit [ArcTheory] in
theorem Tangent.dif_eq_zero {v : TS K} (h : Tangent v) (hz : z.foot = z)
    (e : ∀ᶠ y in nhdsZ z, y.foot = y → A y = 0) : difZ A z v = 0 :=
  (h.congr (B := fun _ => 0) hz e).trans (difZ_const _ _ _)

/-- The radial coordinate vector. -/
abbrev radial : TS K := ex 1

/-- The radial momentum coordinate vector. -/
abbrev vertical : TS K := ep 1

def perp (v : TS K) : TS K :=
  v.2.1 1 • radial + v.2.2 1 • vertical

omit [ArcTheory] in
theorem tangent_sub (v : TS K) : Tangent (v - v.perp) := by
  constructor
  · change v.2.1 1 - (v.2.1 1 * 1 + v.2.2 1 * 0) = 0
    rw [mul_one, mul_zero, add_zero, sub_self]
  · change v.2.2 1 - (v.2.1 1 * 0 + v.2.2 1 * 1) = 0
    rw [mul_one, mul_zero, zero_add, sub_self]

theorem normal_formula (h : HolAt A z) (hz : z.foot = z)
    (e : ∀ᶠ y in nhdsZ z, y.foot = y → A y = 0) (v : TS K) :
    difZ A z v = v.2.1 1 * difZ A z radial + v.2.2 1 * difZ A z vertical := by
  have a := (tangent_sub v).dif_eq_zero hz e
  rw [h.difZ_dir_sub, perp, h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul] at a
  exact sub_eq_zero.mp a

theorem ham_skew (h : HolAt A z) (g : HolAt B z) :
    difZ A z (ham B z) = -difZ B z (ham A z) := by
  rw [← pair_grad h, ← pair_grad g]
  let a := gradTS A z
  let b := gradTS B z
  change 0 * a.1 + b.2.2 ⬝ᵥ a.2.1 + (-b.2.1) ⬝ᵥ a.2.2 =
    -(0 * b.1 + a.2.2 ⬝ᵥ b.2.1 + (-a.2.1) ⬝ᵥ b.2.2)
  rw [zero_mul, zero_mul, neg_dotProduct, neg_dotProduct,
    dotProduct_comm b.2.2, dotProduct_comm b.2.1]
  karith

/-- Evolution derivative `(∂t + X_H) B`. -/
def advect (H B : TS K → K) (z : TS K) : K :=
  difZ B z (tick + ham H z)

def part (v : TS K) (H : TS K → K) (z : TS K) : K :=
  difZ H z v

variable {H : TS K → K}

theorem holAt_ham (h : HolAt H z) : HolAt (ham H) z :=
  (HolAt.const 0).pair
    ((holAt_grad h).snd.snd.pair (holAt_grad h).snd.fst.neg)

theorem holAt_advect (h : HolAt H z) (k : HolAt B z) :
    HolAt (advect H B) z := by
  have q := alongZ (HolAt.id.pair ((HolAt.const tick).add (holAt_ham h))) (k.holAt_difZ _)
  exact q

theorem hasDifZ_ham (h : HolAt H z) (v : TS K) :
    HasDifZ (ham H) z v (ham (part v H) z) := by
  have a := (holAt_grad h).hasDifZ v
  rw [difZ_grad h] at a
  exact (HasDifZ.const 0).pair (a.snd.snd.pair a.snd.fst.neg)

theorem difZ_advect (h : HolAt H z) (k : HolAt B z) (v : TS K) :
    difZ (advect H B) z v =
      advect H (part v B) z + difZ B z (ham (part v H) z) := by
  have a := (HasDifZ.const tick).add (hasDifZ_ham h v)
  rw [zero_add] at a
  exact (throughZ HasDifZ.id a k).difZ

/-- Linear normal transport. Suppose H has no linear-normal term,
so that the advecting field at the foot is tangent.
If v is a normal direction, the derivative of the advection
only depends on the linear-normal terms of B along the foot.
Specifically it's the advection of the linear term plus zeroth-order
correction with matrix given by the quadratic-normal part of H. -/
theorem difZ_advect_foot (h : HolAt H z) (k : HolAt B z)
    (hz : z.foot = z) (v : TS K)
    (e : ∀ᶠ y in nhdsZ z, y.foot = y → difZ H y v = 0) :
    difZ (advect H B) z v =
      advect H (part v B) z +
        (difZ B z radial * difZ (part v H) z vertical -
         difZ B z vertical * difZ (part v H) z radial) := by
  have p : HolAt (part v H) z := h.holAt_difZ_const v
  rw [difZ_advect h k, ham_skew k p, normal_formula p hz e]
  have a : (ham B z).2.1 1 = difZ B z vertical := rfl
  have b : (ham B z).2.2 1 = -difZ B z radial := rfl
  rw [a, b]
  karith

end TS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
