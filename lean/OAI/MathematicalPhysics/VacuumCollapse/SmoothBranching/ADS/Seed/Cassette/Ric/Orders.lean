module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric.Web

/-!
# Ricci for the Bondi hierarchy

Differential-algebraic version of the hypotheses `Canonical`. Abstracting a little
more (over the algebra and a couple ODE uniqueness inputs) will keep
both the algebra calculations and the concrete realizations small.

The key here is **compatibility**. The edge data (shear, corrected mass and torsion
resonance) give known first coefficients in v, prescribed in the series construction.
That construction only enforces the PDEs above those orders. Here we check that the low
orders match automatically; notably
* the quadratic term in H (pure-trace) fits its evolution;
* in the torsion equation the would-be resonance cancels; likewise for the equation
  carrying the mass.

Thus we have full equations, and we show metric unimodularity, tracefree conditions etc.
Then we set up a moving frame (as in the Web module), with a normalization keeping
the frame connection regular. Once we know it is `Sound`, the argument is as follows:
* The Bondi hierarchy makes components LL, LE and EE of Ricci vanish; see
  `Scene.Sync.main` with the cross-focusing and Gauss terms.
* Bianchi now propagates the supplementary equations. Again there are resonances;
  the boundary laws for the mass aspect and torsion are exactly what assures vanishing
  of the coefficients in question (`lowNN`, `lowExtra`).
* Conclusion: `Scene.Sync.vacuum`.
* An extra scri consequence of low coefficients for the L-E-L-E curvature is
  `Scene.Sync.ray_scri`.

See also `Scene.Sync.vert`: we compute the vertical correction to the bracket of two
frame directions. We'll use this in realizing the moving frame concretely, in particular
getting `Sound` from `Projects`.

The component calculations use `tensor_linear`, often with the `lace` or `glide`
wrapper. Tactic `snip` just computes jet coefficients by Leibniz (and commutation of
derivatives); there's no series question at this stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped LoomFast

/-! ## Stage algebra -/

/-- Calculus needed on the box, including how we restrict to cuts u or v zero.
Ultimately the algebra of smooth functions on that whole box. -/
class Stage (A : Type) [CommRing A] [Algebra ℝ A] where
  v : A
  R : Diff A
  U : Diff A
  D : Row (Diff A)
  /-- Set v to zero -/
  c0 : A →ₐ[ℝ] A
  /-- Set retarded time to zero -/
  start : A →ₐ[ℝ] A
  c0_v : c0 v = 0
  R_v : R v = 1
  U_v : U v = 0
  D_v (i) : D i v = 0
  RU (x) : R (U x) = U (R x)
  RD (x i) : R (D i x) = D i (R x)
  UD (x i) : U (D i x) = D i (U x)
  c0_U (x) : c0 (U x) = U (c0 x)
  c0_D (i x) : c0 (D i x) = D i (c0 x)
  cancel {x y} : v*x = v*y → x = y
  radial {x} : R x = 0 → c0 x = 0 → x = 0
  time {x} : U x = 0 → start x = 0 → x = 0

variable {A : Type} [CommRing A] [Algebra ℝ A] [Stage A]

open Stage

scoped instance : Ang A where
  ang x i := D i x

lemma angD (x : A) (i) : ang x i = D i x := rfl

/-- −v∂v; the hierarchy's P operator. -/
def P : Diff A := (-v : A) • R

lemma P_apply (x : A) : P x = -(v * R x) := by rw [P, Diff.smul_apply, neg_mul]

def c1 : A →ₗ[ℝ] A := c0.toLinearMap ∘ₗ R.toLinearMap
def c2 : A →ₗ[ℝ] A := (half : A) • (c1 ∘ₗ R.toLinearMap)

lemma c1_def (x : A) : c1 x = c0 (R x) := rfl
lemma c2_def (x : A) : c2 x = half * c0 (R (R x)) := rfl

lemma c1_mul (x y : A) : c1 (x * y) = c1 x * c0 y + c0 x * c1 y := by
  rw [c1_def, Diff.mul, map_add, map_mul, map_mul]; rfl

lemma c2_mul (x y : A) : c2 (x * y) = c2 x * c0 y + c1 x * c1 y + c0 x * c2 y := by
  lace [c1_def, c2_def, map_mul]

lemma c1_U (x : A) : c1 (U x) = U (c1 x) := by rw [c1_def, RU, c0_U]; rfl
lemma c1_D (i) (x : A) : c1 (D i x) = D i (c1 x) := by rw [c1_def, RD, c0_D]; rfl

lemma c2_U (x : A) : c2 (U x) = U (c2 x) := by lace [c2_def, RU, c0_U]
lemma c2_D (i) (x : A) : c2 (D i x) = D i (c2 x) := by lace [c2_def, RD, c0_D]

abbrev Jet1 (x a b : A) := c0 x = a ∧ c1 x = b
abbrev Jet2 (x a b c : A) := Jet1 x a b ∧ c2 x = c
abbrev Flat (x : A) := Jet2 x x 0 0

lemma flat_real (r : ℝ) : Flat (algebraMap ℝ A r) :=
  ⟨⟨c0.commutes r, by rw [c1_def, Diff.real, map_zero]⟩,
    by rw [c2_def, Diff.real, map_zero, map_zero, mul_zero]⟩

lemma flat_half : Flat (half : A) := flat_real _
lemma flat_one : Flat (1 : A) := by rw [← map_one (algebraMap ℝ A)]; exact flat_real _
lemma flat_num (n : ℕ) [n.AtLeastTwo] : Flat (ofNat(n) : A) := by
  rw [← map_ofNat (algebraMap ℝ A)]
  exact flat_real _

lemma flat_rd (i j) : Flat (rd i j : A) := by
  unfold rd
  split
  · exact flat_one
  · exact ⟨⟨map_zero _, map_zero _⟩, map_zero _⟩

lemma jet_v : Jet2 (v : A) 0 1 0 :=
  ⟨⟨c0_v, by rw [c1_def, R_v, map_one]⟩, by rw [c2_def, R_v, Diff.one, map_zero, mul_zero]⟩

lemma jet_P (x : A) : Jet2 (P x) 0 (-c1 x) (-(2 * c2 x)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    lace [P_apply, c1_def, c2_def, R_v, c0_v, map_mul, map_one]

def Exact1 (x : A) := Jet1 x 0 0 → x = 0
def Exact2 (x : A) := Jet2 x 0 0 0 → x = 0

lemma Pker {x : A} (h : P x = 0) (h0 : c0 x = 0) : x = 0 := by
  refine radial (cancel ?_) h0
  rwa [mul_zero, ← neg_eq_zero, ← P_apply]

lemma Pker2 {x : A} (h : P x + 2 * x = 0) (h2 : c2 x = 0) : x = 0 := by
  have dh := congrArg (R ·) h
  have ddh := congrArg (R ·) dh
  have rr : R (R x) = 0 := by
    apply Pker
    · lace [P_apply, R_v] [ddh]
    · lace [c2_def] [h2]
  have rx : R x = 0 := by lace [P_apply, R_v, rr] [dh]
  lace [P_apply, rx] [h]

meta section
open Lean

/-- Reduce v-jet computations by known jets and commutation and product rules. -/
scoped macro "snip" " [" ls:term,* "]" : tactic =>
  `(tactic| (
    simp only [
      Jet1, Jet2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, sumD_as_sum, flp, rows, innerR, dotR, outer, contract,
      mv, mm, map_sum, map_add, map_sub, map_neg, map_zero, angD, angR, angB, angT,
      map_mul, c1_mul, c2_mul, c0_D, c1_D, c2_D, c0_U, c1_U, c2_U, jet_P,
      jet_v, flat_half, flat_one, flat_num, flat_rd,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero, mul_one, one_mul,
      neg_neg, Finset.sum_const_zero, true_and, and_true, $[$ls:term],*
    ]
    <;> (repeat' apply And.intro)))

end

/-! ## Data in this algebra -/

structure Scene (A : Type) extends Pack A where
  e : Edge A
  /-- A candidate inverse lapse (exp(-b)). -/
  a : A

namespace Scene

variable (s : Scene A)

/-- Shear. -/
def S := (half : A) • rows (rows P) s.H

structure Sync : Prop where
  sym : Sym s.e.C
  trace : sumD s.e.C = 0
  news (i j) : U (s.e.C i j) = 2 * s.e.t i j
  mass : U s.e.n = rhsMass s.e.t
  spin (i) : U (s.e.j i) = rhsJ s.e i
  lowH (i j) : Jet2 (s.H i j) (rd i j) (s.e.C i j) (s.e.H2 i j)
  lowB : Jet2 s.b 0 0 s.e.b2
  lowE : Jet2 s.E 1 0 s.e.b2
  lowZ (i) : Jet2 (s.z i) 0 (s.e.c i) (s.e.j i)
  lowQ (i) : Jet1 (s.Q i) 0 (-s.e.c i)
  lowY : Jet1 s.y (-half) s.e.n
  lowT (i j) : Jet1 (s.T i j) (s.e.t i j) (s.e.T1 i j)
  highH (i j) : Exact2 (U (s.H i j) - v * rhsH s.H s.S s.Q s.F s.T i j)
  highB : Exact2 (P s.b - rhsB s.H s.S)
  highE : Exact2 (P s.E - s.E * rhsB s.H s.S)
  highZ (i) : Exact2 (P (s.z i) + 2*s.z i - rhsZ s.H s.S s.b i)
  highQ (i) : Exact1 (P (s.Q i) - s.Q i - rhsQ s.H s.E s.z s.W i)
  highY : Exact1 (P s.y + s.y - rhsY s.H s.E s.W)
  highT (i j) : Exact1 (P (s.T i j) - rhsT s.H s.S s.E s.y s.W s.T i j)
  startH (i j) : start (s.H i j) = rd i j
  a0 : c0 s.a = 1
  aR : R s.a = -(R s.b * s.a)
  aU : U s.a = -(U s.b * s.a)
  aD (i) : D i s.a = -(D i s.b * s.a)

/-- Linear coefficient of F. -/
def F1 := -s.e.n - half * divR s.e.c

namespace Sync

variable {s} (p : s.Sync)
include p

lemma tsym : Sym s.e.t := by
  lace [] [p.news => [1], fun i j => congrArg (U ·) (p.sym i j)]

lemma ttrace : sumD s.e.t = 0 := by
  lace [] [p.news => [1], congrArg (U ·) p.trace]

lemma UH2 (i j) : U (s.e.H2 i j) = contract s.e.C s.e.t * rd i j := by
  lace [Edge.H2] [p.news]

lemma Ub2 : U s.e.b2 = -(half * half * contract s.e.C s.e.t) := by
  lace [Edge.b2] [p.news]

lemma lowS (i j) :
    Jet2 (s.S i j) 0 (-(half * s.e.C i j)) (-s.e.H2 i j) := by
  snip [S, p.lowH] <;> lace

lemma lowAdj (i j) : Jet1 (adjB s.H i j) (rd i j) (-s.e.C i j) := by
  snip [adjB, p.lowH] <;> lace [] [p.trace]

lemma lowF : Jet1 s.F half s.F1 := by
  snip [Pack.F, packF, divR, p.lowY, p.lowQ]; lace [F1, divR, angR, angD]

lemma lowW (i) : Jet1 (s.W i) 0 (s.e.c i) := by
  snip [Pack.W, tors, p.lowZ, p.lowB]

lemma lowDet : Jet1 (detB s.H) 1 0 := by
  snip [detB, p.lowH, p.lowAdj] <;> lace

lemma lowConn (a i j) :
    Jet1 (diffConn s.H a i j) 0
      (half * (D i (s.e.C a j) + D j (s.e.C a i) - D a (s.e.C i j))) := by
  snip [diffConn, p.lowAdj, p.lowH, Diff.rd]
  lace

lemma lowWind (i j) :
    Jet1 (wind s.H s.W i j) 0 (symB (angR s.e.c) i j) := by
  snip [wind, strain, p.lowW, p.lowConn, symB]

lemma lowStrain (i j) :
    Jet1 (strain s.H (mv s.H s.Q) i j) 0 (-symB (angR s.e.c) i j) := by
  snip [strain, p.lowQ, p.lowH, p.lowConn, symB]
  lace

/-- Linearization of the trace-free projection when the argument is already
trace-free at scri. -/
lemma lowTF {x x0 x1 : Two A} (hx : ∀ i j, Jet1 (x i j) (x0 i j) (x1 i j))
    (sx : Sym x0) (tx : sumD x0 = 0) (i j) :
    Jet1 (tf s.H x i j) (x0 i j)
      (symB x1 i j - half * (sumD x1 - contract s.e.C x0) * rd i j) := by
  snip [tf, p.lowDet, p.lowAdj, p.lowH, hx, symB] <;> lace [] [sx, tx]

omit p [Stage A] in
lemma round_tf (x : Two A) :
    tf rd x = symB x - (half * sumD x) • rd := by
  rw [surface_rd.tf_eq, adjB_rd]
  lace

/-! ### Compatibility of H -/

lemma low_rhsH (i j) : Jet1 (rhsH s.H s.S s.Q s.F s.T i j)
    (2 * s.e.t i j) (contract s.e.C s.e.t * rd i j) := by
  let x := s.T + s.F • s.S - strain s.H (mv s.H s.Q)
  let k := half * (contract s.e.C s.e.t + divR s.e.c)
  have hx (i j) : Jet1 (x i j) (s.e.t i j) ((k • rd : Two A) i j) := by
    snip [x, p.lowT, p.lowF, p.lowS, p.lowStrain]
    lace [Edge.T1, round_tf, k, divR, angR]
  change Jet1 (2 * tf s.H x i j) _ _
  snip [p.lowTF hx p.tsym p.ttrace]
  lace [symB]

lemma eqH (i j) : U (s.H i j) = v * rhsH s.H s.S s.Q s.F s.T i j := by
  apply sub_eq_zero.mp
  apply p.highH
  snip [p.lowH, p.low_rhsH, p.news, p.UH2, Diff.rd, sub_self]

lemma Hsym : Sym s.H := by
  intro i j
  apply sub_eq_zero.mp
  apply time
  · have h : Sym (rhsH s.H s.S s.Q s.F s.T) := by
      intro i j
      simp only [rhsH, Pi.smul_apply]
      rw [sym_tf _ _ i j]
    rw [map_sub, p.eqH, p.eqH, h i j, sub_self]
  · rw [map_sub, p.startH, p.startH, sym_rd i j, sub_self]

lemma surface : Surface s.H := by
  refine ⟨p.Hsym, ?_⟩
  apply sub_eq_zero.mp
  apply time
  · rw [map_sub, Diff.one, sub_zero, det_deriv_sym U p.Hsym]
    simp_rw [p.eqH]
    lace [rhsH] [trace_tf p.Hsym (s.T + s.F • s.S - strain s.H (mv s.H s.Q))]
  · rw [det_formula]
    simp only [map_sub, map_mul, p.startH, map_one]
    change (1:A)*1 - 0*0 - 1 = 0
    rw [mul_one, zero_mul, sub_zero, sub_self]

end Sync

lemma PH (i j) : P (s.H i j) = 2 * s.S i j := by lace [S]

namespace Sync

variable {s} (p : s.Sync)
include p

lemma Ssym : Sym s.S := by
  intro i j
  simp only [S, Pi.smul_apply, rows]
  rw [p.Hsym i j]

lemma Str : contract (adjB s.H) s.S = 0 := by
  lace [S] [p.surface.dtrace P]

/-! ### Compatibility of b, E and ζ -/

/-- Quadratic term vanishes in the mixed shear. -/
lemma lowMixed (i j) :
    Jet2 (mm (adjB s.H) s.S i j) 0 (-(half * s.e.C i j)) 0 := by
  snip [p.lowAdj, p.lowS] <;> lace [Edge.H2] [shear_square p.sym p.trace]

lemma lowRaise (i j) :
    Jet1 (raise s.H s.S i j) 0 (-(half * s.e.C i j)) := by
  snip [raise, p.lowAdj, p.lowS]
  lace

lemma low_rhsB : Jet2 (rhsB s.H s.S) 0 0 (-(2 * s.e.b2)) := by
  snip [rhsB, p.lowRaise, p.lowS]
  lace [Edge.b2]

lemma eqB : P s.b = rhsB s.H s.S := by
  apply sub_eq_zero.mp
  apply p.highB
  snip [p.lowB, p.low_rhsB, sub_self]

lemma eqE : P s.E = s.E * P s.b := by
  rw [p.eqB]
  apply sub_eq_zero.mp
  apply p.highE
  snip [p.lowE, p.low_rhsB, sub_self]

lemma aP : P s.a = -(P s.b * s.a) := by lace [P_apply] [p.aR]

/-- E = exp(b): radial integration. -/
lemma inverse : s.a * s.E = 1 := by
  apply sub_eq_zero.mp
  apply Pker
  · lace [] [p.aP, p.eqE]
  · rw [map_sub, map_mul, p.lowE.1.1, p.a0, map_one, mul_one, sub_self]

lemma lowDivS (i) :
    Jet2 (divSphere s.H s.S i) 0 (-s.e.c i) (-(2 * D i s.e.b2)) := by
  -- The quadratic term comes entirely from the second term of divSphere.
  rw [divSphere, Pi.sub_apply]
  let x := mm (adjB s.H) s.S
  change Jet2 (divB x i - _) _ _ _
  have hx (i j) : Jet2 (x i j) 0 (-(half * s.e.C i j)) 0 := p.lowMixed ..
  snip [divB, hx, testAng, p.lowRaise, p.lowH, Diff.rd] <;>
    lace [Edge.b2, Edge.c, littleC, divB, angB, angR, angD]

lemma eqZ (i) :
    P (s.z i) + 2 * s.z i = -(divSphere s.H s.S i) - 2 * D i s.b := by
  apply sub_eq_zero.mp
  apply p.highZ
  snip [rhsZ, p.lowZ, p.lowDivS, p.lowB] <;> lace

/-! ### Compatibility of Q, y and T -/

lemma eqQ (i) : P (s.Q i) - s.Q i = rhsQ s.H s.E s.z s.W i := by
  apply sub_eq_zero.mp
  apply p.highQ
  snip [p.lowQ, rhsQ, p.lowAdj, p.lowZ, p.lowW, p.lowE]
  lace

lemma lowGauss : Jet1 (gauss s.H) 1 (divR s.e.c) := by
  snip [gauss, p.lowAdj, p.lowConn]
  · lace
  · have dh (a b) := congrArg (fun x => D a (D b x)) p.trace
    have ds (a b i j) := congrArg (fun x => D a (D b x)) (p.sym i j)
    lace [Edge.c, littleC, divR, divB, angB, angR, angD] [p.trace, dh, ds]

lemma eqY : P s.y + s.y = rhsY s.H s.E s.W := by
  apply sub_eq_zero.mp
  apply p.highY
  snip [p.lowY, rhsY, p.lowE, p.lowGauss, p.lowAdj, p.lowWind] <;>
    lace [symB, divR, angR]

lemma eqT (i j) : P (s.T i j) = rhsT s.H s.S s.E s.y s.W s.T i j := by
  have hx := p.lowTF (x0 := 0) (x1 := symB (angR s.e.c)) p.lowWind (fun _ _ => rfl) (by lace)
  apply sub_eq_zero.mp
  apply p.highT
  snip [rhsT, p.lowS, p.lowRaise, p.lowH, p.lowT, p.lowY, p.lowE, hx]
  lace [Edge.T1, round_tf, symB, angR]

lemma Tsym : Sym s.T := by
  intro i j
  apply sub_eq_zero.mp
  apply Pker
  · lace [rhsT] [p.eqT, p.Ssym, p.Hsym, sym_tf s.H (wind s.H s.W)]
  · rw [map_sub, (p.lowT _ _).1, (p.lowT _ _).1, p.tsym i j, sub_self]

lemma Ttr : contract (adjB s.H) s.T = 0 := by
  apply Pker
  · lace [rhsT, raise] [p.eqT, p.surface.dinv P, s.PH, p.Str, p.surface.trace,
      trace_tf p.Hsym (wind s.H s.W), p.surface.invsym]
  · snip [p.lowAdj, p.lowT]
    lace [] [p.ttrace]

end Sync
end Scene

/-! ## Screen calculus

Relating divergence, strain and curvature from the hierarchy to frame calculations.
-/

section
variable {H : Two A}

/-- Transpose diffConn to the direction, input, output convention. -/
def delta (H : Two A) : Three A := fun i j k => diffConn H k i j

namespace Surface

variable (h : Surface H)
include h

lemma Dsym (a i j) : D a (H i j) = D a (H j i) := by rw [h.symm i j]
lemma Dtr (a) : ∑ i, ∑ j, adjB H i j * D a (H i j) = 0 := h.dtrace _

lemma low (i j k) :
    mm (delta H i) H j k =
      half * (D i (H k j) + D j (H k i) - D k (H i j)) := by
  lace [delta, diffConn, angB, angR, angD] [h.inv, h.symm]

lemma ds (i j k) : delta H i j k = delta H j i k := by
  lace [delta, diffConn, angB, angR, angD] [h.Dsym]

lemma dt (i) : ∑ j, delta H i j j = 0 := by
  lace [delta, diffConn, angB, angR, angD] [h.Dsym, h.Dtr, h.invsym]

lemma ddt (i j) : ∑ k, D i (delta H k j k) = 0 := by
  have z : ∑ k, delta H k j k = 0 := by lace [] [h.ds, h.dt]
  rw [← map_sum, z, map_zero]

lemma met (i j k) :
    D i (H j k) = mm (delta H i) H j k + mm (delta H i) H k j := by
  lace [] [h.low, h.Dsym]

lemma dinv_conn (a i j) :
    D a (adjB H i j) =
      -∑ k, (delta H a k i * adjB H k j + delta H a k j * adjB H i k) := by
  lace [] [fun i j => h.dinv (D a) i j, h.met, h.inv, h.symm, h.invsym]

lemma strain_mv (x : Row A) (i j) :
    strain H (mv H x) i j = half *
      (mm (angR x) H i j + mm (angR x) H j i + ∑ a, x a * D a (H i j)) := by
  lace [strain, symB, angR, angD, delta] [h.low, h.symm, h.Dsym]

lemma strain_sym (x : Row A) : Sym (strain H x) := by
  lace [strain, delta] [h.ds, sym_symB (angR x)]

lemma wind_sym (x : Row A) : Sym (wind H x) := by lace [wind] [h.strain_sym x]

lemma strain_trace (x : Row A) : tr H (strain H (mv H x)) = divR x := by
  lace [tr, divR] [h.strain_mv x, h.inv, h.invsym, h.Dtr]

lemma stress {x : Two A} (sx : Sym x) (i) :
    half * testAng H (raise H x) i =
      ∑ j, ∑ k, delta H i j k * mm (adjB H) x j k := by
  lace [testAng, raise, angB, angR, angD] [h.met, sx, h.symm, h.invsym, h.inv]

lemma divergence {x : Two A} (sx : Sym x) (i) :
    divSphere H x i =
      ∑ j, ∑ k, adjB H j k * covB (D j) (delta H j) x i k := by
  rw [divSphere, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.stress sx]
  have sd (a i j) := congrArg (D a ·) (sx i j)
  lace [divB, angB, angR, angD, covB] [sd, sx, h.dinv_conn, h.ds, h.dt]

end Surface
end

/-! ## The balanced physical web

Although the physical metric is singular at v=0, there is a useful normalization
in which even its connection in our frame is smooth. We use the following directions:
* L = θ P with θ = v/E; outgoing affine null;
* N = ∂ᵤ + v Qⁱ Dᵢ − v F P; the other null;
* screen Eᵢ = v Dᵢ.

On each sphere shell the gram matrix is H. Null pairing −1.
-/

namespace Scene
variable (s : Scene A)

def θ := v * s.a
def incoming : Diff A :=
  U + (v : A) • (s.Q 0 • D 0 + s.Q 1 • D 1 + (-s.F) • P)

lemma incoming_apply (x) :
    s.incoming x = U x + v * ((∑ i, s.Q i * D i x) - s.F * P x) := by
  rw [Fin.sum_univ_two, sub_eq_add_neg, ← neg_mul]
  rfl

/-- Screen shift gradient term in commutators. -/
def drift := s.F • (rd : Two A) - angR s.Q

def cl := s.θ • mm s.S (adjB s.H)
def cn := (v : A) • (s.y • (rd : Two A) + mm s.T (adjB s.H) + s.drift)

/-- Angular weights (without v factor). -/
def sway := cells 0 s.Q rd

def turn (a b : Fin 4) (i j) :=
  v ^ 2 * (s.sway a i * s.sway b j - s.sway b i * s.sway a j)

def kap := s.incoming s.b - v * P s.F

def wing : Wing A where
  H := s.H
  d := cells (s.θ • P) s.incoming (fun i => (v : A) • D i)
  C := cells s.cl s.cn (fun i => (v : A) • delta s.H i)
  X := s.θ • (s.H + s.S)
  Y := (v : A) • (s.y • s.H + s.T)
  Z := (v : A) • s.z
  W := (v : A) • s.W
  h := (v * s.E) • ang s.F
  κ := s.kap
  turn := s.turn

lemma plate :
    s.wing.H = s.H ∧
    s.wing.d = cells (s.θ • P) s.incoming (fun i => (v : A) • D i) ∧
    s.wing.C = cells s.cl s.cn (fun i => (v : A) • delta s.H i) ∧
    s.wing.X = s.θ • (s.H + s.S) ∧
    s.wing.Y = (v : A) • (s.y • s.H + s.T) ∧
    s.wing.Z = (v : A) • s.z ∧
    s.wing.W = (v : A) • s.W ∧
    s.wing.h = (v * s.E) • ang s.F ∧
    s.wing.κ = s.kap ∧
    s.wing.turn = s.turn :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

meta section
open TensorLinear

/-- `lace` with the plate of frame quantities. -/
scoped syntax "glide" (&" degree " num)?
  " [" term,* "]" (" [" triggerRule,* "]")? : tactic

macro_rules
| `(tactic| glide $[degree $dg]? [$ls,*] $[[$rs,*]]?) =>
  `(tactic| lace $[degree $dg]?
    [plate, cells_L, cells_N, cells_E, Diff.smul_apply,
     angD, tr, both, raise, dot, prod, $ls,*] $[[$rs,*]]?)

end

namespace Sync
variable {s} (p : s.Sync)
include p

lemma tf (x) : Cassette.tf s.H x = symB x - (half * contract (adjB s.H) x) • s.H :=
  p.surface.tf_eq x

lemma evolution (i j) :
    U (s.H i j) = v *
      (2 * (s.T i j + s.F * s.S i j - strain s.H (mv s.H s.Q) i j)
       + divR s.Q * s.H i j) := by
  rw [p.eqH, rhsH, p.tf]
  lace [tr, symB] [p.Tsym, p.Ssym, p.Str, p.Ttr,
    p.surface.strain_sym (mv s.H s.Q), p.surface.strain_trace s.Q]

lemma inv' : mm (adjB s.H) s.H = rd := by
  lace [] [p.surface.inv, p.Hsym, p.surface.invsym]

lemma fits : s.wing.Fits where
  toSurface := p.surface
  xs := by glide [] [p.Hsym, p.Ssym]
  ys := by glide [] [p.Hsym, p.Tsym]
  cs := by glide [] [p.surface.ds]
  metric a i j := by
    cases a using cases4
    · glide [cl] [p.inv', p.Hsym, p.Ssym, s.PH]
    · have f : s.F = -s.y + half * divR s.Q := rfl
      glide [cn, drift, incoming_apply]
        [p.evolution, s.PH, p.surface.strain_mv s.Q,
          p.Hsym, p.inv', p.Tsym, f]
    · glide [] [p.surface.met]

end Sync
end Scene

lemma P_v : P (v:A) = -v := by rw [P_apply, R_v, mul_one]

lemma PD (x : A) (i) : P (D i x) = D i (P x) := by
  rw [P_apply, RD, P_apply, map_neg, Diff.mul, D_v, zero_mul, zero_add]

lemma PU (x : A) : P (U x) = U (P x) := by
  rw [P_apply, RU, P_apply, map_neg, Diff.mul, U_v, zero_mul, zero_add]

def twist (i j) (x : A) := D i (D j x) - D j (D i x)

namespace Scene
open scoped TensorLinear
variable (s : Scene A)

lemma nv : s.incoming v = v * v * s.F := by
  simp only [incoming_apply, U_v, D_v, P_v, mul_zero, Finset.sum_const_zero]
  ring

lemma Pn (x) :
    P (s.incoming x) =
    s.incoming (P x) + v * (s.F - P s.F) * P x +
      v * ∑ i, (P (s.Q i) - s.Q i) * D i x := by
  lace [incoming_apply, P_v, PD, PU]

lemma Dn (i) (x) :
    D i (s.incoming x) =
    s.incoming (D i x) + v * (∑ j, D i (s.Q j) * D j x) - v * D i s.F * P x +
      v * ∑ j, s.Q j * twist i j x := by
  lace [incoming_apply, D_v, twist, PD, UD]

namespace Sync
variable {s} (p : s.Sync)
include p

lemma Pθ : P s.θ = -(s.θ + s.θ * P s.b) := by lace [θ, P_v] [p.aP]
lemma Dθ (i) : D i s.θ = -(s.θ * D i s.b) := by lace [θ, D_v] [p.aD]

lemma nθ :
    s.incoming s.θ = s.θ * (v * s.F - s.incoming s.b) := by
  have h : s.incoming s.a = -(s.incoming s.b * s.a) := by
    lace [incoming_apply] [p.aU, p.aD, p.aP]
  lace [θ] [s.nv, h]

lemma cancelθ {x} (hx : s.θ * x = 0) : x = 0 := by
  have ha : s.a * x = 0 := cancel (by rw [← mul_assoc, mul_zero]; exact hx)
  rw [← one_mul x, ← p.inverse, mul_comm s.a, mul_assoc, ha, mul_zero]

lemma cl_eq (i j) :
    s.cl i j - mv (adjB s.H) (s.wing.X i) j = -(s.θ * rd i j) := by
  glide [cl] [p.surface.inv, p.surface.invsym]

lemma cn_eq (i j) :
    s.cn i j - mv (adjB s.H) (s.wing.Y i) j = v * s.drift i j := by
  glide [cn] [p.surface.inv, p.surface.invsym]

lemma vertLN (x) : s.wing.web.vert L N x = 0 := by
  glide [Web.vert, Wing.br_LN, sum4, Wing.web_table, kap, θ, rhsQ]
    [s.Pn x, p.nθ, p.eqQ, p.inverse]

lemma vertLE (x i) : s.wing.web.vert L (E i) x = 0 := by
  glide [Web.vert, Wing.br_LE, sum4, Wing.web_table, Pack.W, tors, PD, P_v]
    [p.cl_eq, p.Dθ]

lemma vertNE (x i) :
    s.wing.web.vert N (E i) x = v ^ 2 * ∑ j, s.Q j * twist j i x := by
  glide [Web.vert, Wing.br_NE, sum4, Wing.web_table, drift, θ, angR, twist]
    [p.cn_eq, s.Dn i x, s.nv, p.inverse]

lemma vertEE (x i j) :
    s.wing.web.vert (E i) (E j) x = v ^ 2 * twist i j x := by
  glide [Web.vert, p.fits.br_EE, Wing.web_table, twist, D_v]

/-- Vertical bracket is purely the rotation from round curvature. -/
lemma vert (x a b) :
    s.wing.web.vert a b x =
      v ^ 2 * ∑ i, ∑ j, s.sway a i * s.sway b j * twist i j x := by
  let f a b := s.wing.web.vert a b x -
    v ^ 2 * ∑ i, ∑ j, s.sway a i * s.sway b j * twist i j x
  have sk (a b) : f a b = -f b a := by
    dsimp only [f]
    tensor_linear over ℝ unfolding [twist, Web.vert, Web.br]
  have diag (a) : f a a = 0 := by tensor_linear over ℝ [sk a a]
  have ln : f L N = 0 := by glide [f, p.vertLN, sway]
  have le_ (i) : f L (E i) = 0 := by glide [f, p.vertLE, sway]
  have ne (i) : f N (E i) = 0 := by glide [f, p.vertNE, sway]
  apply sub_eq_zero.mp
  change f a b = 0
  cases a using cases4 <;> cases b using cases4
  · exact diag _
  · exact ln
  · exact le_ _
  · rw [sk, ln, neg_zero]
  · exact diag _
  · exact ne _
  · rw [sk, le_, neg_zero]
  · rw [sk, ne, neg_zero]
  · glide [f, p.vertEE, sway]

/-! ## Contractions for Ricci -/

lemma trX : s.wing.trX = 2 * s.θ := by
  glide [Wing.trX] [p.surface.trace, p.Str]

lemma trY : s.wing.trY = 2 * v * s.y := by
  glide [Wing.trY] [p.surface.trace, p.Ttr]

lemma both_parts {x y : Two A}
    (tx : contract (adjB s.H) x = 0) (ty : contract (adjB s.H) y = 0)
    (a b k l : A) :
    both s.H (a • (k • s.H + x)) (b • (l • s.H + y)) =
      a*b * (2*k*l + both s.H x y) := by
  glide [] [p.inv', p.surface.inv, p.surface.invsym, p.Hsym, tx, ty, p.surface.trace]

lemma bothXX : both s.wing.H s.wing.X s.wing.X =
    s.θ * s.θ * (2 + both s.H s.S s.S) := by
  simpa only [plate, one_smul, mul_one] using p.both_parts p.Str p.Str s.θ s.θ 1 1

lemma bothXY : both s.wing.H s.wing.X s.wing.Y =
    s.θ * v * (2*s.y + both s.H s.S s.T) := by
  simpa only [plate, one_smul, mul_one] using p.both_parts p.Str p.Ttr s.θ v 1 s.y

lemma bothYY : both s.wing.H s.wing.Y s.wing.Y =
    v * v * (2*s.y*s.y + both s.H s.T s.T) :=
  p.both_parts p.Ttr p.Ttr ..

lemma K : s.wing.K = v ^ 2 * gauss s.H := by
  glide [gauss, Wing.K, Wing.intrinsic, Wing.halfScreen, delta,
    angT, angB, angR, D_v, turn, sway]
    [p.surface.ddt, p.surface.ds, p.surface.dt]

/-- Angular derivative of the two null forms we use under divergence. -/
lemma nab_parts (a b : A) (x : Two A) (i j k) :
    s.wing.nabB (E j) (a • (b • s.H + x)) i k =
      v * (D j a * (b * s.H i k + x i k) +
        a * (D j b * s.H i k + covB (D j) (delta s.H j) x i k)) := by
  glide [Wing.nabB, covB] [p.surface.met, p.Hsym]

lemma divY (i) :
    s.wing.divX s.wing.Y i =
      v ^ 2 * (D i s.y + divSphere s.H s.T i) := by
  rw [p.surface.divergence p.Tsym]
  glide [Wing.divX, D_v] [p.nab_parts v s.y s.T, p.surface.inv, p.surface.invsym]

lemma divX (i) :
    s.wing.divX s.wing.X i =
      s.θ * v * divSphere s.H s.S i -
      v * dot s.H (s.wing.X i) (ang s.b) := by
  have n := p.nab_parts s.θ 1 s.S
  simp only [one_smul, one_mul] at n
  rw [p.surface.divergence p.Ssym]
  glide [Wing.divX] [n, p.Dθ, p.surface.invsym]

lemma transport (x : Two A) (i j) :
    s.wing.nabB L x i j + prod s.wing.H s.wing.X x i j =
      s.θ * (P (x i j) + x i j - prod s.H x s.S i j) := by
  glide [Wing.nabB, covB, cl] [p.surface.inv, p.Ssym, p.surface.invsym]

lemma transportY (i j) :
    s.wing.nabB L s.wing.Y i j + prod s.wing.H s.wing.X s.wing.Y i j =
      s.θ * v *
      (P s.y * s.H i j + s.y * s.S i j + P (s.T i j) - prod s.H s.T s.S i j) := by
  rw [p.transport]
  glide [P_v] [p.surface.inv, s.PH]

lemma transportX (i j) :
    s.wing.nabB L s.wing.X i j + prod s.wing.H s.wing.X s.wing.X i j =
      s.θ ^ 2 *
      (P (s.S i j) + s.S i j - prod s.H s.S s.S i j - P s.b * (s.H i j + s.S i j)) := by
  rw [p.transport]
  glide [] [p.Pθ, p.surface.inv, s.PH]

lemma θE : s.θ * s.E = v := by rw [θ, mul_assoc, p.inverse, mul_one]

lemma cross_first (i j) :
    s.wing.nabB L s.wing.Y i j + prod s.wing.H s.wing.X s.wing.Y i j =
      s.θ * v *
        ((-s.y - half * s.E * gauss s.H + both s.H s.S s.T) * s.H i j -
          prod s.H s.T s.S i j) + v ^ 2 * wind s.H s.W i j := by
  rw [p.transportY, p.eqT, show P s.y = _ from eq_sub_of_add_eq p.eqY, rhsY, rhsT, p.tf,
      (p.surface.wind_sym _).symB]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  tensor_linear over ℝ unfolding [half, both] [p.θE]

lemma cross_second (i j) :
    s.wing.nab (E i) s.wing.W j + s.wing.W i * s.wing.W j +
    (s.wing.nab (E j) s.wing.W i + s.wing.W j * s.wing.W i) =
      2 * v ^ 2 * wind s.H s.W i j := by
  glide [Wing.nab, covR, D_v, wind, strain, symB, angR, delta] [p.surface.ds]

lemma shear (i j) :
    prod s.H s.T s.S i j + prod s.H s.T s.S j i =
      both s.H s.S s.T * s.H i j := by
  glide [] [p.surface.shear_product p.Ssym p.Tsym p.Str p.Ttr, p.Ssym, p.Tsym, p.surface.invsym]

/-- The main block of the Einstein equations. For EE:
* `cross_first`: incoming null form transport, using the T, y equations
* `cross_second`: torsion contributions in the mixed curvature
* `gauss_eq`: double screen trace via intrinsic curvature and extrinsic terms
* final cancellations use the formula `shear` for symmetrized products in 2D.
-/
lemma main (h : s.wing.Sound) : s.wing.Main where
  toSound := h
  ll := by
    rw [h.ric_LL, p.trX, p.bothXX]
    simp only [plate, cells_L, Diff.smul_apply, Diff.mul, Diff.nat]
    tensor_linear over ℝ unfolding [both, rhsB, half] [p.Pθ, p.eqB]
  le_ i := by
    rw [h.ric_LE, p.divX, p.trX]
    glide [Wing.nab, covR, Pack.W, tors, P_v] [p.eqZ, p.cl_eq, p.Dθ, p.surface.invsym]
  ee i j := by
    rw [h.ric_EE, h.cross, h.cross, p.cross_first, p.cross_first, h.gauss_eq, p.K, p.trX,
        p.trY, p.bothXY, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    change _ + _ * s.H i j = 0
    tensor_linear over ℝ unfolding [half] [p.cross_second i j, p.θE, p.Hsym,
      p.surface.wind_sym s.W, p.shear i j]

end Sync

/-- Expression for the supplementary component Ric_Ni with one explicit v factored. -/
def extra (i) :=
  -s.incoming (s.z i) - v * innerR (angR s.Q i) s.z - D i s.kap +
  v * (divSphere s.H s.T i - D i s.y - D i s.F - dot s.H (s.S i) (ang s.F) -
    2 * s.y * s.z i)

namespace Sync
variable {s} (p : s.Sync)
include p

/-! ### The supplementary terms -/

lemma gradZ (i) :
    s.wing.nab N s.wing.Z i + dot s.wing.H (s.wing.Y i) s.wing.Z =
    v * (s.incoming (s.z i) + v * innerR (angR s.Q i) s.z) := by
  glide [Wing.nab, covR, drift] [s.nv, p.cn_eq, p.surface.invsym]

lemma Xh (i) :
    dot s.wing.H (s.wing.X i) s.wing.h =
    v ^ 2 * (D i s.F + dot s.H (s.S i) (ang s.F)) := by
  glide [] [p.surface.inv, p.θE]

lemma ne_eq (h : s.wing.Sound) (i) :
    s.wing.ne i = v * s.extra i := by
  rw [Wing.ne, h.ric_NE, p.Xh, p.divY, p.trY, extra,
      eq_sub_of_add_eq (p.gradZ i)]
  simp only [plate, cells_E, Diff.smul_apply, Pi.smul_apply, smul_eq_mul, Diff.mul,
    D_v, Diff.nat]
  tensor_linear over ℝ

lemma lowKap :
    Jet2 s.kap 0 0 (U s.e.b2 + s.F1) := by
  snip [kap, incoming_apply, p.lowB, p.lowQ, p.lowF]
  lace

lemma lowDivT (i) : c1 (divSphere s.H s.T i) =
    divB s.e.T1 i - divB (mm s.e.C s.e.t) i -
      half * testAng s.e.C s.e.t i := by
  snip [divSphere, divB, testAng, raise, p.lowAdj, p.lowT, p.lowH, Diff.rd]
  lace

/-- Compatibility for Ric_Ni at the resonant power.

In `extra`, the coefficient is

    −U j − c/2 − D(U b₂ + F₁)
        + (div_H T)₁ − D n − D F₁ + c.

Use lowDivT and substitute the angular momentum law.
-/
lemma lowExtra (i) : c2 (s.extra i) = 0 := by
  snip [extra, dot, incoming_apply, p.lowZ, p.lowQ, p.lowF, p.lowY,
    p.lowS, p.lowAdj, p.lowDivT, p.lowKap, Diff.half]
  rw [p.spin, p.Ub2]

  have z : divB s.e.T1 i =
      half * s.e.c i + half * D i (contract s.e.C s.e.t) -
      divB (Cassette.tf rd (angR s.e.c)) i := by
    lace [Edge.T1, Edge.c, littleC, divB, angB, angR, angD]
  rw [z]
  lace [rhsJ, jLin, jQuad, angD, F1]

/-- Compatibility for Ric_NN at the resonant power. Here the only terms
contributing are

    −N(tr Y): −2 U n + 1/2,
    −|Y|²:    −1/2 − |t|²;

the sum vanishes by the mass law. E.g. h is O(v²) so the div(h) term is O(v³).
-/
lemma lowNN (h : s.wing.Sound) : c2 s.wing.nn = 0 := by
  rw [Wing.nn, h.ric_NN, p.bothYY, p.trY]
  snip [plate, cells_E, cells_N, Wing.nab, covR, Diff.smul_apply, incoming_apply,
    p.lowY, p.lowT, p.lowAdj, p.lowZ, p.lowW, p.lowE, p.lowQ, p.lowF,
    p.lowKap, Diff.half, Diff.rd, p.mass, tr, dot, both, raise]
  lace [rhsMass] [p.mass]

lemma radial_ne (q : s.wing.Main) (hl : s.wing.ln = 0) (i) :
    P (s.extra i) + 2 * s.extra i = 0 := by
  have e : s.θ * P (s.wing.ne i) + 3 * s.θ * s.wing.ne i = 0 := by
    glide [Wing.nab, covR]
      [q.transport_E hl i, p.cl_eq, p.surface.invsym, p.trX]
  rw [p.ne_eq q.toSound, Diff.mul, P_v] at e
  apply p.cancelθ
  apply cancel
  lace [] [e]

lemma vacuum (h : s.wing.Sound) : s.wing.web.ric = 0 := by
  have q := p.main h
  have hl : s.wing.ln = 0 := p.cancelθ (by lace [p.trX] [q.transport_L])
  have he : s.wing.ne = 0 := by
    funext i
    rw [p.ne_eq h, Pker2 (p.radial_ne q hl i) (p.lowExtra i), mul_zero]
    rfl
  apply q.vacuum hl he
  refine Pker2 (p.cancelθ ?_) (p.lowNN h)
  glide [] [q.transport_N hl he, p.trX]

/-- The compact Weyl will be tested at scri after removing v^4. -/
lemma ray_scri {i j} {x : A}
    (hx : v^4 * x = s.wing.web.lo L (E i) L (E j)) : c0 x = 0 := by
  let f := P (s.S i j) + s.S i j - prod s.H s.S s.S i j -
    P s.b * (s.H i j + s.S i j)
  rw [p.fits.ray_L, p.transportX] at hx
  change _ = s.θ ^ 2 * f at hx
  have key : v*v * (s.E*s.E*x) = f := by
    apply cancel
    apply cancel
    lace [] [hx, p.θE]
  have low : c2 f = 0 := by
    snip [f, p.lowS, p.lowH, p.lowB, prod, p.lowAdj]
    lace [Edge.H2, Edge.b2] [shear_square p.sym p.trace]
  rw [← key] at low
  simpa only [c2_mul, c1_mul, map_mul, jet_v, p.lowE, zero_mul, one_mul, zero_add, add_zero]
    using low

end Sync
end Scene

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric
