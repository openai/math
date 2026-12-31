module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverOperator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverPair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds

/-!
# Coefficient bounds at a fixed tube point

System for lifting the geometric hypotheses to coefficient estimates.
A `Scene` specifies where we test: on base/cheap, fast phase,
an additional mask for pre-derivatives, an extra variable for Taylor, etc.
This lets us prove the algebraic estimates once.

Here we treat the direct inputs, put, depth, and background, and derive
local exact regularity. We then estimate the (frozen) perturbed coefficients
when the frame perturbation fits within depth. Differences gain the size
of the perturbation difference for G', U', ν'; for the principal
coefficients and p', the difference divided by depth. Finally Taylor
for the scaled potential around zero, and verification of the linear
wave bounds.

Notation for an estimate on scene L:
`z` runs over the scene domain; `τ z` the tube and `y z` the tube point there.
`F` the basic fee allowed on geometric inputs; “bounded” is usually up to
a power of F. `d` the depth at the test point x. `L.B.J` and `L.B.Duo`
are respectively single-field estimates and estimates for pairs with a
relative factor on the difference, set up in `Pair`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped Dominance Est

open ER Filter Topology

variable {P ι Z κ : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z κ]

variable {T : Test ι} {p : ℋ P} {x : ℋ (X 4)} {g : ℋ (P → Tube)}

/-- A tube point, in a geometry plot with pointwise controls (no test validity needed). -/
structure Bare (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (x : ℋ (X 4)) : Prop where
  geo : T.Geo p g
  mem : T.In x

/-- A tube point as above, in a valid test—the basic unit for our estimates. -/
structure Site (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (x : ℋ (X 4)) : Prop
    extends Bare T p g x where
  valid : T.Valid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (P → X 4 → E)} {a b : ℋ ℝ}

/-! ## Scenes -/

abbrev baseBox (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) : Box (P × X 4) (ι ⊕ Fin 4) where
  g := T.K.g
  pt := (p, x)
  cost := Sum.elim (T.cheap.w (x 3)) (T.s.slow T.R x)
  mask := Mask.simple.left

abbrev preBox (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (n : ℕ) :
    Box ((P × X 4) × X 4) ((ι ⊕ Fin 4) ⊕ Fin 4) :=
  {(baseBox T p x).extra (0 : ℋ (X 4)) with
    mask := (baseBox T p x).mask.pairMask (Mask.limit n)}

/-- Symbols for a base field with n free spacetime derivatives. By the prederiv
trick this itself is a symbol estimate on a single field; e.g. combine with `est`. -/
@[est_unfold] abbrev Free (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (n : ℕ)
    (f : ℋ (P → X 4 → E)) (a : ℋ ℝ) :=
  (preBox T p x n).J (fun z => f z.1.1 (z.1.2 + z.2)) a

variable {m n : ℕ}

lemma free_iff : Free T p x n f a ↔
    ∀ w : List (Fin 4), w.length ≤ n →
      (baseBox T p x).J (fun z => pds w (f z.1) z.2) a :=
  Gauge.sym_prederiv_one (n := Mask.limit n)

lemma Free.data (h : Free T p x n f a) :
    (baseBox T p x).J (fun z => f z.1 z.2) a :=
  free_iff.mp h [] (Nat.zero_le _)

lemma Free.fewer (h : Free T p x n f a) (hm : m ≤ n) :
    Free T p x m f a :=
  free_iff.mpr fun w hw => free_iff.mp h w (le_trans hw hm)

lemma Free.partials (h : Free T p x n f a) (v : List (Fin 4)) (hm : m + v.length ≤ n) :
    Free T p x m (fun q => pds v (f q)) a :=
  free_iff.mpr fun w hw => by
    simpa only [pds_append] using free_iff.mp h (w ++ v) (by rw [List.length_append]; omega)

/-- A parametrization over the site and box where we can pull back base
symbols with one free derivative, at the same size. -/
structure Scene (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (Z κ : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z κ] where
  pt : ℋ Z
  cost : ℋ (κ → ℝ)
  mask : Mask κ
  run : ℋ (Z → P × X 4)
  near : Ev (Tendsto run (𝓝 pt) (𝓝 (p, x)))
  bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℋ (P → X 4 → E)} {a : ℋ ℝ} :
    Free T p x 1 f a → T.K.g.Sym ⊤ (fun z => f (run z).1 (run z).2) pt cost a mask

variable (L : Scene T p x Z κ)

namespace Scene

abbrev B : Box Z κ := ⟨T.K.g, L.pt, L.cost, L.mask⟩
abbrev y : ℋ (Z → X 4) := fun z => (L.run z).2
abbrev u : ℋ (Z → P) := fun z => (L.run z).1
abbrev tube (g : ℋ (P → Tube)) : ℋ (Z → Tube) := fun z => g (L.u z)

lemma lift (h : Free T p x 1 f a) :
    L.B.J (fun z => f (L.u z) (L.y z)) a := L.bound h

lemma center : Ev (L.run L.pt = (p, x)) := by
  evt [L.near] with h
  exact tendsto_nhds_unique (tendsto_pure_nhds ..) (h.mono_left (pure_le_nhds _))

abbrev extra {ρ : Type} [Axes E ρ] (y : ℋ E) (d : ℋ ℝ := 1) :
    Scene T p x (Z × E) (κ ⊕ ρ) where
  pt := (L.pt, y)
  cost := Sum.elim L.cost (fun _ => d)
  mask := L.mask.left
  run := fun z => L.run z.1
  near := by
    evt [L.near] with h
    exact h.comp continuous_fst.continuousAt
  bound h := (L.lift h).extra y d

end Scene

abbrev baseScene (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) :
    Scene T p x (P × X 4) (ι ⊕ Fin 4) where
  pt := (p, x)
  cost := (baseBox T p x).cost
  mask := (baseBox T p x).mask
  run := fun z => z
  near := by evt []; exact tendsto_id
  bound h := h.data

abbrev preScene (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) :
    Scene T p x ((P × X 4) × X 4) ((ι ⊕ Fin 4) ⊕ Fin 4) where
  pt := ((p, x), 0)
  cost := (preBox T p x 1).cost
  mask := (preBox T p x 1).mask
  run := fun z => (z.1.1, z.1.2+z.2)
  near := by
    evt []
    have h : ContinuousAt (fun z => (z.1.1, z.1.2+z.2)) ((p, x), 0) := by fun_prop
    simpa only [ContinuousAt, add_zero] using h
  bound h := h

/-! ## Prices -/

/-- Tiny overhead paid by basic geometry. -/
def fee (T : Test ι) : ℋ ℝ :=
  1 + |T.s.R0 ^ (0.000001 : ℝ)|

local notation "τ" => L.tube g
local notation "y" => L.y
local notation "F" => fee T
local notation "d" => T.s.dep x
local notation "par" => T.s.par x

lemma fee_floor (T : Test ι) :
    Ev (0 < fee T) ∧ Ev (1 ≤ fee T) := by
  unfold fee
  exact ⟨Ev.all (by intro; positivity), Ev.all (by simp)⟩

namespace Site

variable (S : Site T p g x)
include S

lemma at_time : T.At (x 3) := S.mem.time

lemma rates :
    (Ev (0 < F) ∧ Ev (1 ≤ F)) ∧ Ev (0 < d) ∧ T.K.g.Dom d 1 :=
  ⟨fee_floor _, S.valid.d_size S.at_time⟩

lemma fee_le : T.K.g.Dom F (T.s.R0 ^ (0.000001 : ℝ)) := by
  unfold fee
  dominance only [S.valid.sep]

lemma par_cost (i) : Ev (0 < par i) ∧ T.K.g.Dom (par i) 1 ∧ T.K.g.Dom d (par i) :=
  S.valid.par (x := x) S.at_time i

end Site

/-! ## Direct inputs -/

namespace Bare

variable (S : Bare T p g x)
include S

lemma fine_free {r : ℋ (X 4 → ℝ)} (h : T.Fine p f r) :
    Free T p x 3 f (F * r x) := by
  have hle : T.K.g.Dom (T.s.R0 ^ (0.000001 : ℝ)) F := by
    unfold fee
    dominance only
  exact free_iff.mpr fun w hw => (h x S.mem w hw).mono (hle.mul_right _)

lemma one_free (h : T.Fine p f (fun _ => 1)) :
    Free T p x 3 f F := by
  simpa only [mul_one] using S.fine_free h

lemma fine {r : ℋ (X 4 → ℝ)} (h : T.Fine p f r) :
    L.B.J (fun z => f (L.u z) (y z)) (F * r x) :=
  L.lift ((S.fine_free h).fewer (by decide))

lemma one (h : T.Fine p f (fun _ => 1)) :
    L.B.J (fun z => f (L.u z) (y z)) F :=
  L.lift ((S.one_free h).fewer (by decide))

lemma bg {k : ℕ} (h : T.Background p g k f) (w : List (Fin 4)) (hw : w.length ≤ k) :
    L.B.J (fun z => pds w (f (L.u z)) ((τ z).emb (y z))) F :=
  S.one L (h.fine w hw)

lemma host : L.B.J (fun z => (τ z).host (y z)) F :=
  S.bg L S.geo.metric [] (by decide)

lemma inv : L.B.J (fun z => (τ z).inv (y z)) F :=
  S.one L S.geo.inv

lemma dh : L.B.J (fun z => (τ z).dh (y z)) F :=
  .arr fun i => S.bg L S.geo.metric [i] (by simp)

lemma hesG : L.B.J (fun z => hes4 (τ z).base.G ((τ z).emb (y z))) F :=
  .arr fun i => .arr fun j => S.bg L S.geo.metric [i, j] (by simp)

lemma aux : L.B.J (fun z => (τ z).aux (y z)) F :=
  S.bg L S.geo.coeff [] (by decide)

lemma daux : L.B.J (fun z => (τ z).daux (y z)) F :=
  .arr fun i => S.bg L S.geo.coeff [i] (by simp)

lemma clock : L.B.J (fun z => (τ z).base.clock ((τ z).emb (y z))) F :=
  S.bg L S.geo.clock [] (by decide)

lemma ν_inv : L.B.J (fun z => ((τ z).ν (y z))⁻¹) F :=
  S.one L S.geo.norm_inv

lemma hes :
    L.B.J (fun z => (T.s.dep (y z)) ^ 2 • hes4 (τ z).back ((τ z).emb (y z))) F :=
  S.one L S.geo.hes

lemma frm : L.B.J (fun z => (τ z).frm (y z)) F :=
  S.one L S.geo.frm

lemma frm_inv : L.B.J (fun z => ((τ z).frm (y z)).inv) F :=
  S.one L S.geo.frm_inv

lemma Aij (i j) :
    L.B.J (fun z => (τ z).A T.s (y z) i j) (F * (par i * par j)) :=
  S.fine L (S.geo.A i j)

lemma wb_i (i) :
    L.B.J (fun z => (τ z).wb T.s (y z) i) (F * par i) :=
  S.fine L (S.geo.wb i)

lemma dj_i (i) :
    L.B.J (fun z => (τ z).dj T.s (y z) i) (F * par i) :=
  S.fine L (S.geo.dj i)

lemma djFrame_inv :
    L.B.J (fun z => ((τ z).djFrame T.s (y z) 0 0)⁻¹) F :=
  S.one L S.geo.djFrame_inv

lemma put_free : Free T p x 3 (fun q => (g q).put) (F ^ 2) := by
  unfold Free
  apply Box.j_clm
  intro e
  simp only [Tube.put_eq, inBase, Box.J]
  est_core [S.one_free S.geo.frm_inv]
  dominance only

lemma put : L.B.J (fun z => (τ z).put (y z)) (F ^ 2) :=
  L.lift (S.put_free.fewer (by decide))

lemma pdput (i) : L.B.J (fun z => pd i (τ z).put (y z)) (F ^ 2) :=
  L.lift (S.put_free.partials [i] (by simp))

lemma pd2put (i j) : L.B.J (fun z => pd i (pd j (τ z).put) (y z)) (F ^ 2) :=
  L.lift (S.put_free.partials [i, j] (by simp))

lemma background : L.B.J (fun z => (τ z).background ((τ z).emb (y z))) (F ^ 5) := by
  have eq (g : Tube) (x : X 4) : g.background (g.emb x) =
      Raw.C (g.host x) (g.inv x) (g.dh x) (g.aux x) := rfl
  simp only [eq, Box.J]
  est_core [S.host L, S.inv L, S.dh L, S.aux L]
  dominance only [fee_floor T]

lemma Fhost : L.B.J (fun z => (τ z).Fhost (y z)) (F ^ 10) := by
  have eq (g : Tube) (x : X 4) : g.Fhost x =
      (g.ν x)⁻¹ • (Raw.wave (g.inv x) (hes4 g.base.G (g.emb x)) +
        Raw.low (g.host x) (g.inv x) (g.dh x) (g.aux x) (g.daux x) 0 0) := rfl
  simp only [eq, Box.J]
  est_core [S.host L, S.inv L, S.dh L, S.aux L, S.daux L, S.hesG L, S.ν_inv L]
  dominance only [fee_floor T]

end Bare

namespace Site
variable (S : Site T p g x)
include S

lemma Ai (i) : L.B.J (fun z => (τ z).A T.s (y z) i) (F * par i) :=
  .arr fun j => (S.Aij L i j).thin (by dominance only [S.par_cost j])

lemma A : L.B.J (fun z => (τ z).A T.s (y z)) F :=
  .arr fun i => (S.Ai L i).thin (by dominance only [S.par_cost i])

lemma wb : L.B.J (fun z => (τ z).wb T.s (y z)) F :=
  .arr fun i => (S.wb_i L i).thin (by dominance only [S.par_cost i])

lemma dj : L.B.J (fun z => (τ z).dj T.s (y z)) F :=
  .arr fun i => (S.dj_i L i).thin (by dominance only [S.par_cost i])

end Site

/-! ## Exact regularity -/

namespace Bare
variable (S : Bare T p g x)
include S

lemma frmInv_cat (n : ℕ) :
    Ev (∀ᶠ z in 𝓝 (p, x), CAt n (fun t => ((g z.1).frm t).inv) z.2) :=
  fiberCat (S.frm_inv (baseScene T p x)).uc n

lemma ambient_germ {Q : ℋ (P × X 4 → Prop)}
    (h : Ev (∀ᶠ z in 𝓝 (p, (g p).emb x), Q z)) :
    Ev (∀ᶠ z in 𝓝 (p, x), Q (z.1, (g z.1).emb z.2)) := by
  evt [h, (S.geo.emb x S.mem).continuous] with h hc
  exact (continuous_fst.continuousAt.tendsto.prodMk_nhds hc).eventually h

omit S [NormedSpace ℝ P] [Axes P ι] in
lemma again {Y : Type} [TopologicalSpace Y] {x : ℋ Y} {Q : ℋ (P × Y → Prop)}
    (h : Ev (∀ᶠ z in 𝓝 (p, x), Q z)) :
    Ev (∀ᶠ z in 𝓝 (p, x), ∀ᶠ t in 𝓝 z.2, Q (z.1, t)) := by
  evt [h] with h
  filter_upwards [h.eventually_nhds] with z hz
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

/-- Throughout a neighborhood of the test point we have the regularity and
exact identities needed for Operator. -/
lemma regular_base :
    Ev (∀ᶠ z in 𝓝 (p, x), Tube.Regular T.s (g z.1) z.2) := by
  evt [again (S.geo.point x S.mem),
       S.ambient_germ (again (S.geo.rightInv x S.mem)),
       fiberCat (S.geo.emb x S.mem) 1,
       S.ambient_germ (fiberCat (S.geo.back x S.mem) 3),
       fiberCat (S.put (baseScene T p x)).uc 3,
       S.ambient_germ (fiberCat (S.geo.metric.smooth x S.mem) 3),
       S.ambient_germ (fiberCat (S.geo.coeff.smooth x S.mem) 3)] with hp hr he hb hu hm ha
  filter_upwards [hp, hr, he, hb, hu, hm, ha] with z hp hr he hb hu hm ha
  exact ⟨hp, hr, he, hb, hu, hm, ha⟩

lemma regular :
    Ev (∀ᶠ z in 𝓝 L.pt, Tube.Regular T.s (τ z) (y z)) := by
  evt [L.near, S.regular_base] with hl h
  exact hl.eventually h

/-! Background tension derivatives, for the constraint wave.
The gradient estimate will work even with a free tube derivative. -/

lemma gradBackground :
    L.B.J (fun z => grad4 (τ z).background ((τ z).emb (y z))) (F ^ 10) := by
  refine Box.J.near ?_ ((S.regular L).mono fun h => h.mono fun z hz =>
    (τ z).base.frozen.grad4_C (hz.metric.lower (by decide)) hz.point.metric
      (hz.coeff.lower (by decide)))
  change L.B.J (fun z => Raw.dC ((τ z).host (y z)) ((τ z).inv (y z)) ((τ z).dh (y z))
    (hes4 (τ z).base.G ((τ z).emb (y z))) ((τ z).aux (y z)) ((τ z).daux (y z))) _
  unfold Box.J
  est_core [S.host L, S.inv L, S.dh L, S.hesG L, S.aux L, S.daux L]
  dominance only [fee_floor T]

lemma pdGrad (i j) :
    (baseBox T p x).J
      (fun z => pd i (fun t => grad4 (g z.1).background ((g z.1).emb t) j) z.2)
      (F ^ 10) := by
  have h : Free T p x 1 (fun q t => grad4 (g q).background ((g q).emb t) j) (F ^ 10) :=
    (S.gradBackground (preScene T p x)).proj j
  exact free_iff.mp h [i] (by simp)

end Bare

namespace Site
variable (S : Site T p g x)
include S

lemma dHess :
    (baseBox T p x).J (fun z => (g z.1).dHess T.s z.2) (F ^ 11) := by
  refine .arr fun i => .arr fun j => ?_
  refine Box.J.near ?_ (S.regular_base.mono fun h => h.mono fun _ hz => hz.dHess_eq i j)
  unfold Box.J
  est_core [S.dj (baseScene T p x), S.pdGrad]
  dominance only

/-! ## Time and depth weights -/

lemma time_base : (baseBox T p x).J (fun z => z.2 3) 1 := by
  have hd : T.K.g.Drift ⊤ (fun t => t) x (T.s.slow T.R x) 1 :=
    Gauge.Drift.id.cost fun i => by
      dominance only [S.valid.sep, S.valid.caps (x := x) S.at_time i]
  have hr : T.K.g.Sym ⊤ (fun t => t 3) x (T.s.slow T.R x) 1 :=
    (hd.clm (ContinuousLinearMap.proj 3)).sym (S.valid.time_bd S.at_time)
  exact hr.liftRight.mask fun _ _ => trivial

lemma time : L.B.J (fun z => y z 3) 1 := by
  apply L.lift (f := fun _ t => t 3)
  have h : ((baseBox T p x).extra (0 : ℋ (X 4))).J (fun z => (z.1.2 + z.2) 3) 1 :=
    (S.time_base.extra _).add (Box.snd_zero.proj 3)
  exact h.mask Mask.pairMask_le_left

lemma exp (c : ℋ ℝ) (hc : T.K.g.Dom c 1) :
    L.B.J (fun z => Real.exp (c * y z 3)) (Real.exp (c * x 3)) := by
  have h : L.B.J (fun z => c * y z 3) 1 := by
    simpa only [one_mul] using (Gauge.Sym.const hc).mul (S.time L)
  refine h.drift.exp (Gauge.Dom.refl.congr_right ?_)
  evt [L.center] with hz
  change Real.exp (c * (L.run L.pt).2 3) = _
  rw [hz]

lemma dep : L.B.J (fun z => T.s.dep (y z)) d :=
  S.exp L T.s.κ (by dominance only [S.valid.good.κ_bound])

lemma idep : L.B.J (fun z => (T.s.dep (y z))⁻¹) d⁻¹ := by
  simpa only [Span.dep, Span.d, neg_mul, Real.exp_neg] using
    S.exp L (-T.s.κ) (by dominance only [S.valid.good.κ_bound])

end Site

/-! ## Frame inverse -/

namespace Box

/-- Small value at the box point. -/
abbrev Tiny (B : Box Z κ) (q : ℋ (Z → E)) :=
  ¬ B.g.Dom (1 : ℋ ℝ) ‖q B.pt‖

variable {B : Box Z κ}

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z κ] in
private lemma Tiny.safe [FiniteDimensional ℝ E] {q : ℋ (Z → E)}
    (h : B.Tiny q) {S : Set E} (hS : IsOpen S) (h0 : 0 ∈ S) :
    B.g.Safe S (q B.pt) :=
  (Gauge.Safe.const h0).perturb hS (by simpa only [dist_zero_right])

variable {q : ℋ (Z → Ten ℝ)}

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z κ] in
private lemma Tiny.safe_mat (h : B.Tiny q) :
    B.g.Safe {m : Mat 4 | m.det ≠ 0} (unpack (nullTen + q B.pt)) := by
  have hc : Continuous (fun u => unpack (nullTen + u)) := by
    unfold unpack
    fun_prop
  have ho := Mat.isOpen_det.preimage hc
  exact (h.safe ho (by simpa [unpack_nullTen] using det_nullGram_ne)).map
    hc.continuousOn fun _ he => he

private lemma mat_j (h : B.J q 1) :
    B.J (fun z => unpack (nullTen + q z)) 1 := by
  unfold J
  est_core
  dominance only

lemma near_det (h : B.J q 1) (ht : B.Tiny q) :
    Ev (∀ᶠ z in 𝓝 B.pt, Mat.det (unpack (nullTen + q z)) ≠ 0) := by
  evt [ht.safe_mat.mem, (mat_j h).uc.continuous] with hv hc
  exact hc (Mat.isOpen_det.mem_nhds hv)

private lemma matInv_j (h : B.J q 1) (ht : B.Tiny q) :
    B.J (fun z => Mat.inv (unpack (nullTen + q z))) 1 :=
  (mat_j h).smooth (fun _ he => Mat.smoothAt_inv he) ht.safe_mat

/-- The inverse in frame. Uniformly nonsingular inversion by smallness
at the test point; use the resolvent identity for the difference. -/
lemma uframe_duo {q : ℋ (Bool → Z → Ten ℝ)} (h : B.Duo b q 1)
    (ht : ∀ i, B.Tiny (q i)) :
    B.Duo b (fun i z => Uframe (q i z)) 1 := by
  have hm : B.Duo b (fun i z => unpack (nullTen + q i z)) 1 := by
    unfold Duo
    est_core
    dominance only
  have hj i := matInv_j (h.single i) (ht i)
  have hd i := (ht i).safe_mat.mem
  refine r_pack (Duo.intro hj ?_)
  simpa only [one_mul, mul_one] using
    Gauge.Sym.mat_inv_sub (hj false) (hj true) (hd false) (hd true) hm.gap

end Box

/-! ## Perturbed coefficients -/

/-- Pair two fields in left-right order for `Duo`. -/
abbrev fork {E : Type} (u v : ℋ E) : ℋ (Bool → E) := fun i => cond i v u

namespace Site

/-- Metric perturbation of size depth, and small value. Site as index
to remember the geometry. -/
structure Profile (_S : Site T p g x) (L : Scene T p x Z κ)
    (v : ℋ (Z → Ten ℝ)) : Prop where
  jet : L.B.J v d
  tiny : L.B.Tiny v

/-- Two profiles at distance b. -/
structure Compare (S : Site T p g x) (L : Scene T p x Z κ)
    (q : ℋ (Bool → Z → Ten ℝ)) (b : ℋ ℝ) : Prop where
  has (i) : S.Profile L (q i)
  gap : L.B.J (fun z => q false z - q true z) b

variable {S : Site T p g x} {L}
  {q : ℋ (Bool → Z → Ten ℝ)} {v w : ℋ (Z → Ten ℝ)}

namespace Profile

lemma compare (hv : S.Profile L v) (hw : S.Profile L w)
    (hb : L.B.J (fun z => v z - w z) b) : S.Compare L (fork v w) b :=
  ⟨by rintro (_|_); exact hv; exact hw, hb⟩

lemma zero : S.Profile L (fun _ => 0) :=
  ⟨Box.R.null, by dominance only⟩

lemma vsZero (hv : S.Profile L v) (hb : L.B.J v b) :
    S.Compare L (fork v (fun _ => 0)) b :=
  hv.compare zero (by simpa only [sub_zero])

lemma diag (hv : S.Profile L v) : S.Compare L (fun _ => v) d :=
  ⟨fun _ => hv, hv.jet.sub hv.jet⟩

lemma one (hv : S.Profile L v) : L.B.J v 1 :=
  hv.jet.thin (by dominance only [S.rates])

lemma valid (hv : S.Profile L v) :
    Ev (∀ᶠ z in 𝓝 L.pt, (τ z).ValidMetric (y z) (v z)) := by
  evt [S.regular L, Box.near_det hv.one hv.tiny] with hr hd
  filter_upwards [hr, hd] with z hr hd
  rw [← hr.point.frameG, unpack_inFrame, Mat.det_pull] at hd
  exact left_ne_zero_of_mul hd

end Profile

namespace Compare
variable (h : S.Compare L q b)
include h

lemma loosen (hle : T.K.g.Dom b a) : S.Compare L q a := ⟨h.has, h.gap.thin hle⟩

lemma pay : S.Compare L q (b/d) := h.loosen (by dominance only [S.rates])

lemma one : L.B.Duo b q 1 :=
  .intro (fun i => (h.has i).one) (by simpa only [one_mul] using h.gap)

lemma relative : L.B.Duo (b/d) q d :=
  .intro (fun i => (h.has i).jet) (h.gap.thin (by dominance only [S.rates]))

lemma uframe : L.B.Duo b (fun i z => Uframe (q i z)) 1 :=
  Box.uframe_duo h.one (fun i => (h.has i).tiny)

lemma G' : L.B.Duo b (fun i z => (τ z).G' (y z) (q i z)) (F ^ 2) := by
  unfold Tube.G' Box.Duo
  est_core [h.one, S.host L, S.put L]
  dominance only [S.rates]

lemma U' : L.B.Duo b (fun i z => (τ z).U' (y z) (q i z)) (F ^ 2) := by
  refine Box.Duo.eqj ?_ (fun i => (S.regular L).mono fun h => h.mono fun z hz =>
    hz.point.U'_frame (q i z))
  unfold Box.Duo
  est_core [h.uframe, S.frm L]
  dominance only

lemma ν' : L.B.Duo b (fun i z => (τ z).ν' (y z) (q i z)) (F ^ 4) := by
  unfold Tube.ν' Box.Duo
  est_core [h.U', S.clock L]
  dominance only

lemma p' : L.B.Duo (b/d) (fun i z => (τ z).p' (y z) (q i z)) (F ^ 3) := by
  have eq [Cur] := Tube.p'_scaled (s := T.s)
  simp only [eq, Box.Duo]
  est_core [h.relative, S.dh L, S.idep L, S.dj L, S.pdput L]
  dominance only [S.rates]

/-- If a coefficient is bounded on background and Lipschitz like d⁻¹, it stays
bounded on profiles (of size d). Switch to `b/d` as relative price to keep
the boundedness and sharp difference estimate simultaneously. -/
private lemma recover (k : ℋ (Z → Ten ℝ → E)) (hk : L.B.J (fun z => k z 0) a)
    (lip : ∀ {q b}, S.Compare L q b → L.B.Duo b (fun i z => k z (q i z)) (a/d)) :
    L.B.Duo (b/d) (fun i z => k z (q i z)) a := by
  refine .intro (fun i => ?_) ((lip h).gap.thin (by dominance only))
  have hu := lip ((h.has i).vsZero (h.has i).jet)
  have hr : L.B.J (fun z => k z (q i z) - k z 0) a :=
    hu.gap.thin (by dominance only)
  simpa only [sub_add_cancel] using hr.add hk

lemma wb' : L.B.Duo (b/d) (fun i z => (τ z).wb' T.s (y z) (q i z)) (F ^ 3) := by
  apply h.recover (fun z => (τ z).wb' T.s (y z))
  · simp only [Tube.wb'_zero]
    exact (S.wb L).thin (by dominance only [S.rates])
  intro _ _ h
  simp only [Tube.wb'_scaled, Box.Duo]
  est_core [h.U', S.idep L, S.hes L]
  dominance only

lemma A' : L.B.Duo (b/d) (fun i z => (τ z).A' T.s (y z) (q i z)) (F ^ 4) := by
  apply h.recover (fun z => (τ z).A' T.s (y z))
  · simp only [Tube.A'_zero]
    exact (S.A L).thin (by dominance only [S.rates])
  intro _ _ h
  refine Box.R.arr fun i => Box.R.arr fun j => ?_
  simp only [Tube.A'_scaled]
  est_core [h.U', S.idep L, S.dj L]
  dominance only

/-- Algebraic tension uses also the frozen gradient. Given a Compare `h`, we
can use this lemma with `h.pay` and `h.p'.gap` at price b/d, or plug in a
sharper estimate on that gradient (important on the initial section). -/
lemma tensionPot
    (hp : L.B.J (fun z => (τ z).p' (y z) (q false z) - (τ z).p' (y z) (q true z)) (F ^ 3 * b)) :
    L.B.Duo b (fun i z => (τ z).tensionPot (y z) (q i z)) (F ^ 10) := by
  unfold Box.Duo Tube.tensionPot
  est_core [h.G', h.U', Box.Duo.intro h.p'.single hp, S.aux L]
  dominance only [S.rates]

lemma bm' (j) :
    L.B.Duo (b/d) (fun i z => asCLM ((τ z).bm' T.s (y z) (q i z) j)) (F ^ 50) := by
  apply Box.r_clm
  intro e
  simp only [coe_asCLM (Tube.bm'_linear ..)]
  unfold Tube.bm' Tube.mix Tube.first
  est_core [h.wb', h.A', h.pay.G', h.pay.U', h.p',
    S.frm L, S.pdput L, S.aux L, S.dj L, S.put L]
  dominance only [S.rates]

end Compare

/-! ## Normalization -/

/-- Perturbation smaller than reciprocal-inverse size preserves
nonvanishing and the inverse bound. -/
private lemma perturbInv {B : Box Z κ} {f g : ℋ (Z → ℝ)}
    (hf : Ev (∀ᶠ z in 𝓝 B.pt, f z ≠ 0)) (hi : B.J (fun z => (f z)⁻¹) a)
    (h : B.J (fun z => g z - f z) b)
    (hb : ¬ B.g.Dom (1 : ℋ ℝ) (a*b)) :
    Ev (∀ᶠ z in 𝓝 B.pt, g z ≠ 0) ∧ B.J (fun z => (g z)⁻¹) a := by
  let u : ℋ (Z → ℝ) := fun z => (f z)⁻¹ * (g z - f z)
  have hu : B.J u (a*b) := hi.mul h
  have ht : B.Tiny u := by dominance only [hu.val, hb]
  have ho : IsOpen {r : ℝ | r+1 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hs := ht.safe ho (by simp)
  have hi' : B.J (fun z => (u z + 1)⁻¹) 1 :=
    (hu.thin (by dominance only [hb])).smooth (g := fun r => (r+1)⁻¹)
      (fun _ he => (contDiffAt_id.add contDiffAt_const).inv he) hs
  have eq [Cur] {z : Z} (hz : f z ≠ 0) : f z * (u z + 1) = g z := by
    dsimp only [u]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hz, mul_one, one_mul, sub_add_cancel]
  constructor
  · evt [hf, hu.uc.continuous, hs.mem] with hf hc he
    filter_upwards [hf, hc (ho.mem_nhds he)] with z hz ht
    rw [← eq hz]
    exact mul_ne_zero hz ht
  · have hr : B.J (fun z => (f z)⁻¹ * (u z + 1)⁻¹) a := by
      simpa only [mul_one] using hi.mul hi'
    apply hr.near
    evt [hf] with hf
    filter_upwards [hf] with z hz
    rw [← eq hz, mul_inv]

namespace Profile
variable (h : S.Profile L v)
include h

lemma ν' : L.B.J (fun z => (τ z).ν' (y z) (v z)) (F ^ 4) :=
  h.diag.ν'.single false

lemma ν'_gap (hb : L.B.J v b) :
    L.B.J (fun z => (τ z).ν' (y z) (v z) - (τ z).ν (y z)) (F ^ 4 * b) := by
  simpa only [fork, Bool.cond_false, Bool.cond_true, Tube.ν'_zero] using (h.vsZero hb).ν'.gap

lemma norm (hb : L.B.J v b) (ht : ¬ T.K.g.Dom (1 : ℋ ℝ) (F ^ 5 * b)) :
    Ev (∀ᶠ z in 𝓝 L.pt, (τ z).ν' (y z) (v z) ≠ 0) ∧
    L.B.J (fun z => ((τ z).ν' (y z) (v z))⁻¹) F := by
  refine perturbInv ?_ (S.ν_inv L) (h.ν'_gap hb) (by dominance only [S.rates, ht])
  evt [S.regular L] with hr
  exact hr.mono fun _ hh => hh.point.accel

end Profile

/-! ## Zeroth order metric terms -/

/-- The rescaled potential is a bounded symbol, for small inputs. The frozen metric
perturbation it uses has profile size; thus all its coefficients are bounded. -/
lemma potential (S : Site T p g x) (hv : L.B.J v 1) (ht : L.B.Tiny v) :
    L.B.J (fun z => (τ z).potential T.s (y z) (v z)) (F ^ 50) := by
  have h : S.Profile L (fun z => T.s.dep (y z) • v z) := by
    constructor
    · simpa only [mul_one] using (S.dep L).smul hv
    · dominance only [S.rates, (S.dep L).val, ht]
  have hu := h.diag
  refine Box.J.near ?_ ((S.regular L).mono fun hr => hr.mono fun z hz => hz.potential_eq (v z))
  unfold Tube.high Tube.box' box Tube.low' Box.J
  est_core [S.hesG L, S.pdput L, S.pd2put L, S.frm L, S.aux L, S.daux L, S.Fhost L,
    hu.G'.single false, hu.U'.single false, hu.p'.single false, hu.A'.single false,
    hu.wb'.single false, h.ν']
  dominance only [S.rates]

variable (L)

/-! Taking Taylor coefficients at zero gives linearization estimates.
For Taylor error at input v of small size b we can charge only b for
derivatives in the radial variable (see Pair), so gain b². -/

lemma potential_extra (S : Site T p g x) :
    (L.B.extra (0 : ℋ (Ten ℝ))).J
      (fun z => (τ z.1).potential T.s (y z.1) z.2) (F ^ 50) := by
  refine S.potential (L := L.extra (0 : ℋ (Ten ℝ))) (v := fun z => z.2)
    (Box.snd_zero (B := L.B)) ?_
  change ¬ T.K.g.Dom (1 : ℋ ℝ) ‖(0 : Ten ℝ)‖
  dominance only

lemma potential_clm (S : Site T p g x) :
    L.B.J (fun z => asCLM ((τ z).potential T.s (y z))) (F ^ 50) :=
  Box.J.derivative (S.potential_extra L)

variable {L}

lemma potError [Fintype κ] (S : Site T p g x) (hv : L.B.J v b)
    (hb : ¬ T.K.g.Dom (1 : ℋ ℝ) b) (hn : Ev (b ≠ 0)) :
    L.B.J (fun z => (τ z).potError T.s (y z) (v z)) (F ^ 50 * b ^ 2) := by
  refine (Box.rad_taylor (v := v) (u := fun z => (τ z).potential T.s (y z))
    (s := F ^ 50) (Box.J.diff_near (S.potential_extra L)) ?_).near ?_
  swap
  · evt [S.regular L] with h
    filter_upwards [h] with z hz
    rw [Tube.potError, hz.potential_zero, sub_zero]
  intro t ht
  have hs := Box.snd_segment (B := L.B) ht (by dominance only [hb]) hn
  have hw : (L.B.extra t b).J (fun z => z.2 • v z.1) 1 :=
    (hs.smul (hv.extra _ _)).mono (by dominance only)
  refine S.potential (L := L.extra t b) (v := fun z => z.2 • v z.1) hw ?_
  have ht' : T.K.g.Dom t 1 := by
    apply Gauge.Dom.of_const (C := 1)
    evt [ht] with ht
    simpa [abs_of_nonneg ht.1] using ht.2
  change ¬ T.K.g.Dom (1 : ℋ ℝ) ‖t • v L.B.pt‖
  dominance only [ht', hv.val, hb]

/-! ## Coefficients of the linearization -/

variable (S L)
include S

/-- At host itself we have a sharper bound (cf. `Compare.bm'`):
additional parabolic weight in the differentiated direction. -/
lemma bm (i) :
    L.B.J (fun z => asCLM ((τ z).bm T.s (y z) i)) (F ^ 50 * par i) := by
  apply Box.j_clm
  intro e
  simp only [coe_asCLM (Tube.bm_linear ..)]
  simp only [Tube.bm, ← Tube.aux.eq_def, Box.J]
  est_core [S.wb_i L i, S.Ai L i, S.pdput L, S.frm L, S.host L, S.inv L,
    S.dh L, S.aux L, S.dj_i L i, S.put L]
  dominance only [S.rates, S.par_cost i]

lemma bc (i) :
    L.B.J (fun z => asCLM ((τ z).bc T.s (y z) i)) (F ^ 50 * par i) := by
  apply Box.j_clm
  intro e
  simp only [coe_asCLM (Tube.bc_linear ..)]
  simp only [Tube.bc, ← Tube.aux.eq_def, ← Tube.background.eq_def, Box.J]
  est_core [S.wb_i L i, S.host L, S.inv L, S.aux L, S.background L, S.dj_i L i]
  dominance only [S.rates, S.par_cost i]

lemma cc : L.B.J (fun z => asCLM ((τ z).cc T.s (y z))) (F ^ 50) := by
  apply Box.j_clm
  intro e
  simp only [coe_asCLM (Tube.cc_linear ..)]
  simp only [Tube.cc, ← Tube.aux.eq_def, ← Tube.daux.eq_def, ← Span.dep.eq_def, Box.J]
  est_core [S.dep L, S.host L, S.inv L, S.dh L, S.aux L, S.daux L]
  dominance only [S.rates]

lemma tame_slack : T.K.g.Dom (F ^ 50) (T.s.R0 ^ (0.01 : ℝ)) := by
  dominance only [S.valid.sep, S.fee_le]

end Site

/-! ## Both linear waves therefore meet the geometric hypotheses of Lin

`Wave` requires the first-order coefficients with a free derivative,
so test on preScene. Transport bounds are separate. -/

private lemma makeWave (hg : T.Geo p g) (ht : T.Valid) (W : ℋ (P → Lin E))
    (ha : ∀ [Cur] q, (W q).a = (g q).A T.s)
    (hb : ∀ (z : ℋ (X 4)), Site T p g z → ∀ i,
      Free T p z 1 (fun q v => (W q).b v i) (F ^ 50 * T.s.par z i))
    (hc : ∀ (z : ℋ (X 4)), Site T p g z → Free T p z 1 (fun q => (W q).c) (F ^ 50)) :
    T.Wave p W := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ha] using hg.principal
  · intro i z hz w hw
    have S : Site T p g z := ⟨⟨hg, hz⟩, ht⟩
    exact (free_iff.mp (hb z S i) w hw).mono (S.tame_slack.mul_right _)
  · intro z hz w hw
    have S : Site T p g z := ⟨⟨hg, hz⟩, ht⟩
    simp only [mul_one]
    exact (free_iff.mp (hc z S) w (hw.trans (by decide))).mono S.tame_slack

lemma waveC (hg : T.Geo p g) (ht : T.Valid) :
    T.Wave p (fun q => (g q).linC T.s) :=
  makeWave hg ht _ (fun _ => rfl)
    (fun z S => S.bc (preScene T p z)) (fun z S => S.cc (preScene T p z))

lemma waveM (hg : T.Geo p g) (ht : T.Valid) :
    T.Wave p (fun q => (g q).linM T.s) :=
  makeWave hg ht _ (fun _ => rfl)
    (fun z S => S.bm (preScene T p z)) (fun z S => S.potential_clm (preScene T p z))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
