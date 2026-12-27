module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BiextTopology
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.UnitInterval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextMorphisms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Integrality of the biextension pairing

We give a topological proof. It is enough here to have a pair of paths
in a biextension on complex points, divisible in their respective directions
by shrinking the path parameter (like one parameter subgroups);
they must end at the same frame at time 1.

Write a,b for their paths in the two base groups. Consider a continuous
choice S of frame over (a(t), b(s)), i.e. a lift on the square.
Assume S is normalized to give canonical frames along the axes.
Our two paths run along the top and right edges, respectively.
The given lifts, divided by S, are two paths in ℂˣ with matching endpoints
and starting at 1. The winding number z of their ratio is our integer.

Now divide the square parameters by n to get an analogous choice T.
By taking a branch of an n²-th root on the square, we can adjust T so that
multiplying by n in each direction gives S back exactly. Then along
the top path, the given lift at 1/n of the time, divided by the vertical
n-multiple of T, is a path starting at 1 in ℂˣ whose n-th power is the
old top path. Likewise on the right. By the definition of z, the ratio
of these root paths ends at exp(2πi z/n). On the other hand the same ratio
at time 1 is exactly the cross ratio at level n of the two frames at time 1/n
(using T at the top right corner).

We don't need separately that z is independent of choices, since that
follows from this identification at all positive levels.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext

open scoped Analytic unitInterval
open Topology

namespace EdgePaths

/-! ### Covering space lemmas -/

section

local instance : LocallyPathConnectedSpace I :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc 0 1)

local instance : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, (0 : I).property⟩

lemma cover_pow (n : ℕ) [NeZero n] : IsCoveringMap (fun z : ℂˣ => z ^ n) :=
  IsQuotientCoveringMap.isCoveringMap _ _ (Complex.isQuotientCoveringMap_npow n)

lemma log_lift {g : I → ℂˣ} (hg : Continuous g) (h : g 0 = 1) :
    ∃! F : C(I, ℂ), F 0 = 0 ∧ Complex.exp ∘ F = fun t => (g t).val := by
  let G : C(I, ℂ) := ⟨fun t => (g t).val, Units.continuous_val.comp hg⟩
  exact Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts G
    (show Complex.exp 0 = (g 0).val from by rw [h, Complex.exp_zero]; rfl) (fun t => (g t).ne_zero)

lemma winding {g : I → ℂˣ} (hg : Continuous g) (h : g 0 = 1) (h' : g 1 = 1) :
    ∃ z : ℤ, ∀ (n : ℕ) [NeZero n] (r : I → ℂˣ),
      Continuous r → r 0 = 1 → (∀ t, r t ^ n = g t) →
      Complex.exp (2 * Real.pi * Complex.I / n) ^ z = (r 1).val := by
  obtain ⟨F, ⟨-, hF⟩, hU⟩ := log_lift hg h
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp
    (show Complex.exp (F 1) = 1 from (congrFun hF 1).trans (by simp [h']))
  refine ⟨z, ?_⟩
  intro n _ r hr hr0 hrn
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ := log_lift hr hr0
  let F' : C(I, ℂ) := ⟨fun t => n * f t, continuous_const.mul f.continuous⟩
  have e : F' = F := hU _ ⟨by change _ * f 0 = 0; rw [hf0, mul_zero], by
    funext t
    change Complex.exp (_ * f t) = _
    rw [Complex.exp_nat_mul, show Complex.exp (f t) = _ from congrFun hf t, ← hrn]
    rfl⟩
  rw [← Complex.exp_int_mul, ← mul_div_assoc, ← hz, ← e]
  rw [show F' 1 = n * f 1 from rfl, mul_div_cancel_left₀ _ (NeZero.ne (n : ℂ))]
  exact congrFun hf 1

lemma square_root {g : I × I → ℂˣ} (hg : Continuous g)
    (h : ∀ s, g (0,s) = 1) (h' : ∀ t, g (t,0) = 1) (n : ℕ) [NeZero n] :
    ∃ F : I × I → ℂˣ, Continuous F ∧ (∀ p, F p ^ n = g p) ∧
      (∀ s, F (0,s) = 1) ∧ (∀ t, F (t,0) = 1) := by
  let H : C(I × I, ℂˣ) := ⟨g, hg⟩
  let u := ContinuousMap.const I (1 : ℂˣ)
  have h0 (s) : H (0,s) = u s ^ n := (h s).trans (one_pow n).symm
  let F := (cover_pow n).liftHomotopy H u h0
  have e (p) : F p ^ n = g p := congrFun ((cover_pow n).liftHomotopy_lifts H u h0) p
  have z (s) : F (0,s) = 1 := (cover_pow n).liftHomotopy_zero H u h0 s
  refine ⟨F, F.continuous, e, z, congrFun ?_⟩
  exact (cover_pow n).eq_of_comp_eq
    (F.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun t => (e (t,0)).trans ((h' t).trans (one_pow n).symm))
    0 (z 0)

end

/-- Divide the interval parameter by n. -/
@[expose] public def shrink (n : ℕ) [NeZero n] (t : I) : I :=
  ⟨(t : ℝ) / n, div_nonneg t.property.1 (Nat.cast_nonneg n),
    div_le_one_of_le₀ (t.property.2.trans (by exact_mod_cast (NeZero.one_le : 1 ≤ n)))
      (Nat.cast_nonneg n)⟩

lemma shrink_zero (n) [NeZero n] : shrink n 0 = 0 := Subtype.ext (zero_div _)

lemma continuous_shrink (n) [NeZero n] : Continuous (shrink n) :=
  (continuous_subtype_val.div_const _).subtype_mk _

lemma exists_shrink {U : Set (I × I)} (h : U ∈ 𝓝 (0,0)) :
    ∃ k : ℕ, ∀ t s : I, (shrink (k+1) t, shrink (k+1) s) ∈ U := by
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk' (t : I) : dist (shrink (k+1) t) 0 < ε := by
    change dist ((t : ℝ) / ((k+1 : ℕ) : ℝ)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg t.property.1 (Nat.cast_nonneg _)),
      Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right t.property.2 (by positivity)) hk
  exact ⟨k, fun t s => hU (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (hk' _) (hk' _))⟩

end EdgePaths

/-! ### Given data -/

open EdgePaths

variable {R : Type} [CommRing R] {G H : GS R} (P : Biext G H) (f : R →+* ℂ)

/-- Paths for the integrality lemma. The last two conditions capture
additivity under taking multiples along either edge. -/
public structure EdgePaths where
  x : I → (P.obj f).E
  y : I → (P.obj f).E
  continuous_x : Continuous x
  continuous_y : Continuous y
  snd (t) : (P.obj f).snd (x t) = (P.obj f).snd (y 1)
  fst (t) : (P.obj f).fst (y t) = (P.obj f).fst (x 1)
  corner : x 1 = y 1
  x_zero : x 0 = (P.obj f).h.zero ((P.obj f).snd (y 1))
  y_zero : y 0 = (P.obj f).v.zero ((P.obj f).fst (x 1))
  x_div (n : ℕ) [NeZero n] (t : I) : (P.obj f).h.mul n (x (shrink n t)) = x t
  y_div (n : ℕ) [NeZero n] (t : I) : (P.obj f).v.mul n (y (shrink n t)) = y t

namespace EdgePaths

variable {P f} (d : P.EdgePaths f)

def flip : P.flip.EdgePaths f :=
  ⟨d.y, d.x, d.continuous_y, d.continuous_x, d.fst, d.snd, d.corner.symm,
    d.y_zero, d.x_zero, d.y_div, d.x_div⟩

def a (t) := (P.obj f).fst (d.x t)
def b (t) := (P.obj f).snd (d.y t)

lemma continuous_a : Continuous d.a := (P.continuous_fst f).comp d.continuous_x
lemma continuous_b : Continuous d.b := (P.continuous_snd f).comp d.continuous_y

@[simp] lemma a_zero : d.a 0 = 0 := by simp [a, d.x_zero]
@[simp] lemma b_zero : d.b 0 = 0 := by simp [b, d.y_zero]

lemma a_div (n : ℕ) [NeZero n] (t) : (n : ℤ) • d.a (shrink n t) = d.a t := by
  rw [a, a, ← (P.obj f).h.proj_mul, x_div]

lemma b_div (n : ℕ) [NeZero n] (t) : (n : ℤ) • d.b (shrink n t) = d.b t :=
  d.flip.a_div n t

section

variable {X : Type} [TopologicalSpace X] {x y : X → (P.obj f).E}

lemma ratio (hx : Continuous x) (hy : Continuous y)
    (ha : ∀ t, (P.obj f).fst (x t) = (P.obj f).fst (y t))
    (hb : ∀ t, (P.obj f).snd (x t) = (P.obj f).snd (y t)) :
    ∃ r : X → ℂˣ, Continuous r ∧ ∀ t, r t • y t = x t := by
  let g (t : X) : (Sch.fiberProd P.proj P.proj).pt f :=
    ⟨(x t, y t), Prod.ext (ha t) (hb t)⟩
  have hg : Continuous g :=
    (Sch.fiberSquare P.proj P.proj).continuous_iff.mpr ⟨hx, hy⟩
  exact ⟨_, (GS.Gm.homeo f).continuous.comp ((P.ratio.continuous_app f).comp hg),
    fun t => (P.obj f).ratio_smul (ha t) (hb t)⟩

lemma scale {r : X → ℂˣ} (hr : Continuous r) (hx : Continuous x) :
    Continuous fun t => r t • x t :=
  (P.action.continuous_app f).comp
    (Sch.continuous_prodMk ((GS.Gm.homeo f).symm.continuous.comp hr) hx)

lemma vmul (n : ℕ) (hx : Continuous x) :
    Continuous fun t => (P.obj f).v.mul n (x t) :=
  ((P.vmul n).continuous_app f).comp hx

lemma hmul (n : ℕ) (hx : Continuous x) :
    Continuous fun t => (P.obj f).h.mul n (x t) :=
  ((P.hmul n).continuous_app f).comp hx

lemma unit_eq {r : ℂˣ} {e : (P.obj f).E} (h : r • e = e) : r = 1 :=
  (P.obj f).smul_injective e (h.trans (one_smul _ _).symm)

end

/-! ### Filling the square -/

/-- A normalized square, after time change k. -/
structure Fill (k : I → I) (S : I × I → (P.obj f).E) : Prop where
  cont : Continuous S
  fst (p) : (P.obj f).fst (S p) = d.a (k p.1)
  snd (p) : (P.obj f).snd (S p) = d.b (k p.2)
  left (s) : S (0,s) = (P.obj f).h.zero (d.b (k s))
  bot (t) : S (t,0) = (P.obj f).v.zero (d.a (k t))

lemma normalize {k : I → I} (hk : Continuous k) (k0 : k 0 = 0)
    (S : I × I → (P.obj f).E) (hS : Continuous S)
    (ha : ∀ p, (P.obj f).fst (S p) = d.a (k p.1))
    (hb : ∀ p, (P.obj f).snd (S p) = d.b (k p.2))
    (h0 : S (0,0) = (P.obj f).h.zero 0) :
    ∃ T, d.Fill k T := by
  obtain ⟨l, hcl, hl⟩ := ratio
    (x := fun s => (P.obj f).h.zero (d.b (k s))) (y := fun s => S (0,s))
    ((P.hzero.continuous_app f).comp (d.continuous_b.comp hk))
    (hS.comp (continuous_const.prodMk continuous_id))
    (by simp [ha, k0]) (by simp [hb])
  obtain ⟨r, hcr, hr⟩ := ratio
    (x := fun t => (P.obj f).v.zero (d.a (k t))) (y := fun t => S (t,0))
    ((P.vzero.continuous_app f).comp (d.continuous_a.comp hk))
    (hS.comp (continuous_id.prodMk continuous_const))
    (by simp [ha]) (by simp [hb, k0])
  have el : l 0 = 1 := unit_eq (e := S (0,0)) (by rw [hl, k0, b_zero, h0])
  have er : r 0 = 1 := unit_eq (e := S (0,0)) (by rw [hr, k0, a_zero, h0, (P.obj f).zero_eq])
  exact ⟨fun p => (l p.2 * r p.1) • S p,
    scale ((hcl.comp _root_.continuous_snd).mul (hcr.comp _root_.continuous_fst)) hS,
    by simp [ha], by simp [hb], by simp [er, hl], by simp [el, hr]⟩

variable {d} {S T : I × I → (P.obj f).E} {n : ℕ} [NeZero n]

lemma Fill.enlarge (h : d.Fill (shrink n) T) :
    d.Fill id (fun p => (P.obj f).h.mul n ((P.obj f).v.mul n (T p))) := by
  refine ⟨hmul n (vmul n h.cont), fun p => ?_, fun p => ?_, fun s => ?_, fun t => ?_⟩
  · rw [(P.obj f).h.proj_mul, (P.obj f).v.idx_mul, h.fst, a_div]
    rfl
  · rw [(P.obj f).h.idx_mul, (P.obj f).v.proj_mul, h.snd, b_div]
    rfl
  · rw [h.left, (P.obj f).vmul_hzero, b_div, (P.obj f).h.mul_zero]
    rfl
  · rw [h.bot, (P.obj f).v.mul_zero, (P.obj f).hmul_vzero, a_div]
    rfl

/-- Fill in a small square by smoothness of projection from
biextension to base. Then enlarge by the two multiplication
operations of the biextension. -/
lemma exists_fill (d : P.EdgePaths f) : ∃ S, d.Fill id S := by
  let j (p : I × I) : (G.space.prod H.space).pt f := (d.a p.1, d.b p.2)
  have hj : Continuous j :=
    Sch.continuous_prodMk (X := G.space) (Y := H.space) (f := f)
      (Z := I × I) (d.continuous_a.comp _root_.continuous_fst)
      (d.continuous_b.comp _root_.continuous_snd)
  obtain ⟨r, U, h0, ho, hU, hr, he, -⟩ :=
    P.proj.exists_local_section (f := f) ((P.obj f).h.zero 0)
  have j0 : P.proj.app f ((P.obj f).h.zero 0) = j (0,0) := by simp [j]
  rw [j0] at h0 hU
  obtain ⟨k, hk⟩ := exists_shrink (U := j ⁻¹' U) (hj.continuousAt.preimage_mem_nhds (ho.mem_nhds hU))
  let w := shrink (k+1)
  let g (p : I × I) := j (w p.1, w p.2)
  have hg : Continuous g :=
    hj.comp ((continuous_shrink _).prodMap (continuous_shrink _))
  have ep (p) := he (g p) (hk _ _)
  obtain ⟨_, hT⟩ := d.normalize (continuous_shrink (k+1)) (shrink_zero _) _
    (hr.comp_continuous hg (fun _ => hk _ _))
    (fun p => congrArg Prod.fst (ep p)) (fun p => congrArg Prod.snd (ep p))
    (by simpa [g, w, shrink_zero] using h0)
  exact ⟨_, hT.enlarge⟩

lemma Fill.restrict (h : d.Fill id S) (n : ℕ) [NeZero n] :
    d.Fill (shrink n) (fun p => S (shrink n p.1, shrink n p.2)) :=
  ⟨h.cont.comp ((continuous_shrink _).prodMap (continuous_shrink _)),
    fun _ => h.fst _, fun _ => h.snd _,
    fun _ => by rw [shrink_zero]; exact h.left _,
    fun _ => by rw [shrink_zero]; exact h.bot _⟩

/-- Compatible division of a normalized square. -/
lemma Fill.divide (h : d.Fill id S) (n : ℕ) [NeZero n] :
    ∃ T, d.Fill (shrink n) T ∧ ∀ p, (P.obj f).h.mul n ((P.obj f).v.mul n (T p)) = S p := by
  let T (p : I × I) := S (shrink n p.1, shrink n p.2)
  have hT : d.Fill (shrink n) T := h.restrict n
  let U p := (P.obj f).h.mul n ((P.obj f).v.mul n (T p))
  have hU : d.Fill id U := hT.enlarge
  obtain ⟨r, hr, he⟩ := ratio h.cont hU.cont
    (fun p => (h.fst p).trans (hU.fst p).symm) (fun p => (h.snd p).trans (hU.snd p).symm)
  obtain ⟨w, hw, hpow, hwl, hwb⟩ := square_root hr
    (fun s => unit_eq (e := U (0,s)) (by rw [he, h.left, hU.left]))
    (fun t => unit_eq (e := U (t,0)) (by rw [he, h.bot, hU.bot]))
    (n*n)
  refine ⟨fun p => w p • T p, ⟨scale hw hT.cont,
    by simp [hT.fst], by simp [hT.snd],
    fun s => by rw [hwl, one_smul, hT.left],
    fun t => by rw [hwb, one_smul, hT.bot]⟩, fun p => ?_⟩
  rw [(P.obj f).v_mul_smul, (P.obj f).h_mul_smul, zpow_natCast, zpow_natCast, ← pow_mul, hpow]
  exact he p

lemma Fill.flip {k} (h : d.Fill k S) : d.flip.Fill k (fun p => S p.swap) :=
  ⟨h.cont.comp continuous_swap, fun _ => h.snd _, fun _ => h.fst _, h.bot, h.left⟩

/-! ### Winding around the edge -/

lemma Fill.top (h : d.Fill id S) :
    ∃ r : I → ℂˣ, Continuous r ∧ r 0 = 1 ∧ ∀ t, r t • S (t,1) = d.x t := by
  obtain ⟨r, hr, he⟩ := ratio d.continuous_x
    (h.cont.comp (continuous_id.prodMk (continuous_const (y := (1 : I)))))
    (fun t => (h.fst (t,1)).symm)
    (fun t => (d.snd t).trans (h.snd (t,1)).symm)
  simp only [Function.comp_apply, id_eq] at he
  exact ⟨r, hr, unit_eq (e := S (0,1)) (by rw [he, d.x_zero, h.left]; rfl), he⟩

/-- Dividing the top path at the same time as dividing the square. -/
lemma Fill.root (h : d.Fill (shrink n) T)
    (hm : ∀ p, (P.obj f).h.mul n ((P.obj f).v.mul n (T p)) = S p)
    {r : I → ℂˣ} (hr : ∀ t, r t • S (t,1) = d.x t) :
    ∃ w : I → ℂˣ, Continuous w ∧ w 0 = 1 ∧ (∀ t, w t ^ n = r t) ∧
      d.x (shrink n 1) = w 1 • (P.obj f).v.mul n (T (1,1)) := by
  obtain ⟨w, hw, he⟩ := ratio (x := fun t => d.x (shrink n t))
    (y := fun t => (P.obj f).v.mul n (T (t,1)))
    (d.continuous_x.comp (continuous_shrink n))
    (vmul n (h.cont.comp (continuous_id.prodMk continuous_const)))
    (fun t => by rw [(P.obj f).v.idx_mul, h.fst]; rfl)
    (fun t => by rw [d.snd, (P.obj f).v.proj_mul, h.snd, b_div]; rfl)
  refine ⟨w, hw, unit_eq (e := (P.obj f).v.mul n (T (0,1))) ?_, fun t => ?_, (he 1).symm⟩
  · rw [he, shrink_zero, d.x_zero, h.left, (P.obj f).vmul_hzero, b_div]
    rfl
  · have e := congrArg ((P.obj f).h.mul n) (he t)
    rw [(P.obj f).h_mul_smul, zpow_natCast, hm, d.x_div, ← hr] at e
    exact (P.obj f).smul_injective _ e

/-- **Integrality via the square**: a single integer represents
all the finite-level cross ratios. -/
public theorem integral (d : P.EdgePaths f) :
    ∃ z : ℤ, ∀ (n : ℕ) [NeZero n],
      Complex.exp (2 * Real.pi * Complex.I / n) ^ z =
        ((P.obj f).cross n (d.x (shrink n 1)) (d.y (shrink n 1))).val := by
  obtain ⟨S, hS⟩ := d.exists_fill
  obtain ⟨r, hcr, r0, hr⟩ := hS.top
  obtain ⟨s, hcs, s0, hs⟩ := hS.flip.top
  have e : r 1 = s 1 :=
    (P.obj f).smul_injective _ (((hr 1).trans d.corner).trans (hs 1).symm)
  obtain ⟨z, hz⟩ := winding (g := fun t => r t / s t) (hcr.div' hcs)
    (by simp [r0, s0]) (by rw [e, div_self'])
  refine ⟨z, ?_⟩
  intro n _
  obtain ⟨T, hT, hm⟩ := hS.divide n
  obtain ⟨u, cu, u0, up, hu⟩ := hT.root hm hr
  obtain ⟨v, cv, v0, vp, hv⟩ := hT.flip.root
    (d := d.flip) (S := fun p => S p.swap)
    (fun p => ((P.obj f).hmul_vmul (n : ℤ) n (T p.swap)).symm.trans (hm p.swap)) hs
  have cross : (P.obj f).IsCross n (d.x (shrink n 1)) (d.y (shrink n 1)) (u 1 / v 1) :=
    ⟨T (1,1), _, _, hu, hv, rfl⟩
  rw [cross.cross]
  exact hz n (fun t => u t / v t) (cu.div' cv) (by simp [u0, v0])
    (fun t => by rw [div_pow, up, vp])

end EdgePaths

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
