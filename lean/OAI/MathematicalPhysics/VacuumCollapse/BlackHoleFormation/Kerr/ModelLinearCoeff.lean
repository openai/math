module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.LinearBasic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VariesAt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Factorizing the source for the connection error curl

We are going to subtract a reference Kerr solution with moving parameter
from an exact solution, measuring errors in the connection and internal
rescaled Weyl curvature. To control the exterior derivative of the
connection error, we take this derivative with respect to the fixed
Schwarzschild Killing connection. Then all terms on the right **linear in
the connection error** (about Schwarzschild) have been canceled. This is as
in `CartanAPI.difference`, but with extra terms for the moving parameter and
the use of Killing connection fixed at Schwarzschild.

We'll phrase the result with a coefficient which entirely packages the
remaining error terms. It is smooth and can multiply, as a matrix,
the current errors along with the parameter rate.

This file defines this coefficient algebraically and proves its smoothness
in the inputs. Then we obtain the exact and linearized equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix SmoothBranching.PolyFamily
open Set Filter
open scoped ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

section
namespace Curl

open SmoothBranching.CEFE

@[expose] public section

abbrev Pair := Frm TAlg × Two LorAlg
abbrev Rate := V 4 →L[ℝ] Frm TAlg

/-- Arguments:
* `b` Schwarzschild background,
* `m` moving model,
* `a` current connection error,
* `i`, `j` curl component,
* `v` combines errors with an infinitesimal model displacement. -/
def source (b m : Raw) (a : Frm TAlg) (i j : Fin 4) (v : Pair × Frm TAlg) : TAlg :=
  let e := legs (m.A + a)
  let change (i : Fin 4) (v : TAlg) := kwA b i v - kwA m i v
  (insertJ m.I (on₂ v.1.2 (e i) (e j) +
    on₂ (weyl m) (v.1.1 i).e (a j).e) - (v.1.1 i).br (a j)) +
  (change i (v.1.1 j) - change j (v.1.1 i)) -
  (e4 i 0 • v.2 j - e4 j 0 • v.2 i)

def coeff (b m : Raw) (a : Frm TAlg) (d : Rate) (i j : Fin 4) :
    Pair × V 4 →L[ℝ] TAlg :=
  let l := (plin% (source b m a i j)).mk' _ |>.toContinuousLinearMap
  l.comp ((ContinuousLinearMap.id ℝ Pair).prodMap d)

section
attribute [local irreducible] source
lemma coeff_apply (b m : Raw) (a : Frm TAlg) (d : Rate) (i j : Fin 4) (v : Pair × V 4) :
    coeff b m a d i j v = source b m a i j (v.1, d v.2) :=
  rfl
end

lemma coeff_zero (b : Raw) (d : Rate) (i j : Fin 4) (v : Pair × V 4) :
    coeff b b 0 d i j v =
      insertJ b.I (on₂ v.1.2 (b.A i).e (b.A j).e) -
        (e4 i 0 • d v.2 j - e4 j 0 • d v.2 i) := by
  rw [coeff_apply]
  dsimp only [source, Pi.zero_apply]
  rw [(plin% (fun a : TAlg => on₂ (weyl b) (v.1.1 i).e a.e)).map_zero,
    (plin% (v.1.1 i).br).map_zero]
  simp only [add_zero, sub_self, sub_zero]
  rfl

private abbrev Args := Raw × Raw × Frm TAlg × Rate
lemma cd_coeff {k : ℕ∞ω} {b m : Raw} (hb : b.cof.det ≠ 0) (hm : m.cof.det ≠ 0)
    (a : Frm TAlg) (d : Rate) (i j : Fin 4) :
    ContDiffAt ℝ k (fun x : Raw × Raw × Frm TAlg × Rate =>
      coeff x.1 x.2.1 x.2.2.1 x.2.2.2 i j) (b, m, a, d) := by
  have h : Continuous (fun u : Raw => u.cof.det) := by poly_fam
  have ho : IsOpen {x : Args | x.1.cof.det ≠ 0 ∧ x.2.1.cof.det ≠ 0} :=
    (isOpen_ne_fun (h.comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun (h.comp continuous_snd.fst) continuous_const)
  refine ContDiffOn.contDiffAt ?_ (ho.mem_nhds ⟨hb, hm⟩)
  apply contDiffOn_clm_apply.mpr
  intro v x hx
  let input (y : Args) : Pair × Frm TAlg := (v.1, y.2.2.2 v.2)
  have hi : ContDiffAt ℝ k input x :=
    contDiffAt_const.prodMk (contDiffAt_snd.snd.snd.clm_apply contDiffAt_const)
  apply ContDiffAt.contDiffWithinAt
  simp only [coeff_apply]
  change ContDiffAt ℝ k (fun y : Args => source y.1 y.2.1 y.2.2.1 i j (input y)) x
  poly_fam <;> first | exact hi | exact hx.1 | exact hx.2

end

public section

/-! ## Exact equation around a moving model

`g` is the model with parameter frozen at the point.
`m` evaluates with moving parameter; its connection derivative
differs by the stated dt term. -/

theorem moving [CartanAPI] {z : V 4} {u g m : V 4 → Raw}
    (hu : RawVac u z) (hg : RawVac g z) (hI : (u z).I = (g z).I)
    (same : m z = g z) (dm : DifferentiableAt ℝ (fun y => (m y).A) z) (r : Frm TAlg)
    (shift : ∀ i, pd i (fun y => (m y).A) z = pd i (fun y => (g y).A) z + e4 i 0 • r)
    (i j : Fin 4) :
    let a := fun y => (u y).A - (m y).A
    let e := legs (u z).A
    connCurl (kconn ∘ m) i j a z =
      (insertJ (m z).I
          (on₂ (weyl (u z) - weyl (m z)) (e i) (e j) +
           on₂ (weyl (m z)) (a z i).e (a z j).e)
        - (a z i).br (a z j)) -
        (e4 i 0 • r j - e4 j 0 • r i) := by
  have du : DifferentiableAt ℝ (fun y => (u y).A) z := by
    poly_fam
    exact hu.diff
  have dg : DifferentiableAt ℝ (fun y => (g y).A) z := by
    poly_fam
    exact hg.diff
  have frozen := CartanAPI.difference hg hu hI i j
  dsimp only at frozen ⊢
  rw [same, ← frozen]
  have rel (i j : Fin 4) :
      connPd (kconn ∘ m) i (fun y => ((u y).A - (m y).A) j) z =
        connPd (kconn ∘ g) i (fun y => ((u y).A - (g y).A) j) z -
          e4 i 0 • r j := by
    simp only [connPd, Function.comp_apply, same]
    rw [pd_apply (du.fun_sub dm), pd_apply (du.fun_sub dg), pd_fun_sub du dm, pd_fun_sub du dg, shift]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [← sub_sub, sub_add_eq_add_sub]
  unfold connCurl
  rw [rel, rel]
  exact sub_sub_sub_comm ..

/-- The factorized equation in the fixed background connection. -/
theorem fixed [CartanAPI] {z : V 4} {u g m : V 4 → Raw}
    (hu : RawVac u z) (hg : RawVac g z) (hI : (u z).I = (g z).I)
    (same : m z = g z) (dm : DifferentiableAt ℝ (fun y => (m y).A) z)
    (d : Rate) (v : V 4)
    (shift : ∀ i, pd i (fun y => (m y).A) z = pd i (fun y => (g y).A) z + e4 i 0 • d v)
    (b : V 4 → Raw) (i j : Fin 4) :
    let a := fun y => (u y).A - (m y).A
    connCurl (kconn ∘ b) i j a z =
      coeff (b z) (m z) (a z) d i j ((a z, weyl (u z) - weyl (m z)), v) := by
  intro a
  have rel :
      connCurl (kconn ∘ b) i j a z = connCurl (kconn ∘ m) i j a z +
        ((kwA (b z) i (a z j) - kwA (m z) i (a z j)) -
         (kwA (b z) j (a z i) - kwA (m z) j (a z i))) := by
    simp only [connCurl, connPd, Function.comp_apply, show ∀ p i x, kconn p i x = kwA p i x from
      fun _ _ _ => rfl]
    rw [sub_add_sub_comm, add_assoc, add_sub_cancel, add_assoc, add_sub_cancel]
  have he : (m z).A + a z = (u z).A := add_sub_cancel ..
  rw [rel, moving hu hg hI same dm (d v) shift, coeff_apply]
  dsimp only [source]
  rw [he, sub_add_eq_add_sub]

end

public lemma stab_difference [CartanAPI] {z : V 4} {u v : V 4 → Raw}
    (hu : RawVac u z) (hv : RawVac v z) (i : Fin 4)
    (h : (u z).I = (v z).I)
    (h' : pd i (fun y => (u y).I) z = pd i (fun y => (v y).I) z) :
    (((u z).A - (v z).A) i).act (v z).I = 0 := by
  rw [Pi.sub_apply, (plin% (fun a : TAlg => a.act (v z).I)).map_sub, sub_eq_zero]
  have ha := CartanAPI.par hu i
  rw [h, h'] at ha
  exact add_left_cancel (ha.trans (CartanAPI.par hv i).symm)

public lemma weyl_difference [CartanAPI] {z : V 4} {u v : V 4 → Raw}
    (hu : RawVac u z) (hv : RawVac v z) :
    IsWeyl (weyl (u z) - weyl (v z)) := by
  rw [IsWeyl, (plin% (hWedge e4)).map_sub]
  exact sub_eq_zero.mpr ((CartanAPI.isWeyl hu).trans (CartanAPI.isWeyl hv).symm)

end Curl
end

/-!
# The curl equation around moving Kerr

Now we specialize the coefficient and prove
smooth dependence on its arguments. We also record the chain rule for
the history connection.
-/

section
namespace Model

open SmoothBranching.CEFE

variable {p z : V 4}

@[expose] public section

/-- In the equation for the connection error (against moving model):
the exterior derivative in the Schwarzschild Killing connection is
this coefficient applied to the errors and parameter rate. -/
def curlCoeff (z p : V 4) (a : Frm TAlg) (i j : Fin 4) :
    Curl.Pair × V 4 →L[ℝ] TAlg :=
  Curl.coeff (raw 0 z) (raw p z) a (rateA z p) i j

lemma curlCoeff_zero (z : V 4) (i j : Fin 4) (v : Curl.Pair × V 4) :
    curlCoeff z 0 0 i j v =
      insertJ (I z) (on₂ v.1.2 ((raw 0 z).A i).e ((raw 0 z).A j).e) -
        (e4 i 0 • derA z v.2 j - e4 j 0 • derA z v.2 i) := by
  rw [curlCoeff, Curl.coeff_zero, raw_I, rateA_zero]

lemma curlCoeff_eq_of_sp_eq {z' : V 4} (h : sp z = sp z') : curlCoeff z = curlCoeff z' := by
  funext p a i j
  simp only [curlCoeff, raw_eq_of_sp_eq _ h, rateA_eq_of_sp_eq h]

lemma contDiffAt_curlCoeff (hp : ‖p‖ < 1/100) (hz : x z ∈ band)
    (a : Frm TAlg) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun t : V 4 × V 4 × Frm TAlg => curlCoeff t.1 t.2.1 t.2.2 i j)
      (z, p, a) := by
  have h₀ := (contDiffAt_raw small_zero hz).comp (z, p, a) contDiffAt_fst
  have h₁ := (contDiffAt_raw_joint hp hz).comp (z, p, a)
    (f := fun t => (t.2.1, t.1)) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have h₂ := (contDiffAt_rateA_joint hp hz).comp (z, p, a)
    (f := fun t => (t.1, t.2.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hm := Curl.cd_coeff (k := ∞) (det_raw small_zero hz) (det_raw hp hz) a
    (rateA z p) i j
  have := hm.comp (z, p, a) (h₀.prodMk (h₁.prodMk (contDiffAt_snd.snd.prodMk h₂)))
  exact this

end

/-- Chain rule with a parameter depending only on time. -/
public lemma pd_with_parameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 × V 4 → E) {q : ℝ → V 4} {v : V 4}
    (hf : DifferentiableAt ℝ f (q (z 0), z)) (hq : HasDerivAt q v (z 0))
    (i : Fin 4) :
    pd i (fun y => f (q (y 0), y)) z =
      pd i (fun y => f (q (z 0), y)) z + e4 i 0 • fderiv ℝ (fun p => f (p, z)) (q (z 0)) v := by
  have hpair : (e4 i 0 • v, e4 i) =
      ((0 : V 4), e4 i) + e4 i 0 • (v, (0 : V 4)) := by simp
  have ht := hq.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) z)
  have h := (hf.hasFDerivAt.comp z (f := fun y : V 4 => (q (y 0), y))
    (ht.prodMk (hasFDerivAt_id z))).fderiv
  have h₀ := (hf.hasFDerivAt.comp z (f := fun y => (q (z 0), y))
    ((hasFDerivAt_const (q (z 0)) z).prodMk (hasFDerivAt_id z))).fderiv
  have h₁ := (hf.hasFDerivAt.comp (q (z 0)) (f := fun p => (p, z))
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const z _))).fderiv
  simp only [Function.comp_def] at h h₀ h₁
  rw [pd, pd, h, h₀, h₁]
  change fderiv ℝ f _ (e4 i 0 • v, e4 i) = _
  rw [hpair, map_add, map_smul]
  rfl

end Model
end

/-!
# Infinitesimal Kerr fields solve the linearized equations

This uses the exact factorization for the difference from Schwarzschild.
-/

namespace Model

open SmoothBranching.CEFE

section calculus

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {z : V 4}

/-- Difference from the stationary background, varying the parameter along a line. -/
private lemma varies_diff (f : V 4 × V 4 → G) (hf : ContDiffAt ℝ 2 f (0, z)) (p : V 4) :
    VariesAt 2 (fun t z => f (t • p, z) - f (0, z)) z 0
      (fun z => fderiv ℝ (fun q => f (q, z)) 0 p) := by
  constructor
  · have h₁ : ContDiffAt ℝ 2 f ((0 : ℝ) • p, z) := by rwa [zero_smul]
    have h₂ := h₁.comp ((0 : ℝ), z) (f := fun x => (x.1 • p, x.2))
      ((contDiffAt_fst.smul contDiffAt_const).prodMk contDiffAt_snd)
    have h₃ := hf.comp ((0 : ℝ), z) (f := fun x : ℝ × V 4 => ((0 : V 4), x.2))
      (contDiffAt_const.prodMk contDiffAt_snd)
    exact h₂.sub h₃
  · exact Eventually.of_forall fun _ => by simp
  · have ht : Tendsto (fun y => ((0 : V 4), y)) (𝓝 z) (𝓝 (0, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hf.eventually (by decide))] with y hy
    apply HasDerivAt.sub_const
    have hd : DifferentiableAt ℝ (fun q => f (q, y)) ((0 : ℝ) • p) := by
      rw [zero_smul]
      exact (hy.differentiableAt (by decide)).comp 0 (f := fun q => (q, y))
        (differentiableAt_id.prodMk (differentiableAt_const y))
    have := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t => t • p)
      ((hasDerivAt_id' (0 : ℝ)).smul_const p)
    rw [zero_smul, one_smul] at this
    exact this

private lemma varies_annihilated {f : ℝ → V 4 → G} {v : V 4 → G}
    (hf : VariesAt 2 f z 0 v) (L : G → H) (hL : IsLinearMap ℝ L)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), L (f t z) = 0) [FiniteDimensional ℝ G] :
    L (v z) = 0 :=
  (hf.map ((hL.mk' _).toContinuousLinearMap)).deriv.unique
    ((hasDerivAt_const (0 : ℝ) (0 : H)).congr_of_eventuallyEq h)

private lemma varies_curl {f : ℝ → V 4 → Frm G} {v : V 4 → Frm G}
    (h : VariesAt 2 f z 0 v)
    (L : V 4 → Fin 4 → G →L[ℝ] G) (i j : Fin 4) :
    HasDerivAt (fun t => connCurl L i j (f t) z) (connCurl L i j v z) 0 := by
  have hn (i j : Fin 4) :
      HasDerivAt (fun t => connPd L i (fun y => f t y j) z) (connPd L i (fun y => v y j) z) 0 :=
    let hj := h.map (ContinuousLinearMap.proj j)
    ((hj.pd (m := 1) i le_rfl le_rfl).deriv).add ((hj.map (L z i)).deriv)
  exact (hn i j).sub (hn j i)

private lemma deriv_clm_zero {f : ℝ → G} {v : G} (hf : HasDerivAt f v 0) (h0 : f 0 = 0)
    {L : ℝ → G →L[ℝ] H} (hL : DifferentiableAt ℝ L 0) :
    HasDerivAt (fun t => L t (f t)) (L 0 v) 0 :=
  (hL.hasDerivAt.clm_apply hf).congr_deriv (by simp [h0])

end calculus

private lemma varies_factored {z : V 4} (hz : x z ∈ band)
    {a : ℝ → V 4 → Frm TAlg} {w : ℝ → V 4 → Two LorAlg}
    {A : V 4 → Frm TAlg} {W : V 4 → Two LorAlg}
    (ha : VariesAt 2 a z 0 A) (hw : VariesAt 2 w z 0 W)
    (i j : Fin 4)
    (eqn : ∀ᶠ t in 𝓝 (0 : ℝ),
      connCurl K i j (a t) z = curlCoeff z 0 (a t z) i j ((a t z, w t z), 0)) :
    connCurl K i j A z =
      insertJ (I z) (on₂ (W z) ((raw 0 z).A i).e ((raw 0 z).A j).e) := by
  have hd : DifferentiableAt ℝ (fun t => curlCoeff z 0 (a t z) i j) 0 := by
    have := ((contDiffAt_curlCoeff small_zero hz (a 0 z) i j).differentiableAt
      (by simp)).comp 0 (f := fun t => (z, (0 : V 4), a t z))
        ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk ha.deriv.differentiableAt))
    exact this
  have d := (ha.deriv.prodMk hw.deriv).prodMk (hasDerivAt_const _ (0 : V 4))
  have hd' := deriv_clm_zero d (by rw [ha.eq, hw.eq]; rfl) hd
  have h := (varies_curl ha K i j).unique (hd'.congr_of_eventuallyEq eqn)
  rw [h, ha.eq, Pi.zero_apply, curlCoeff_zero]
  simp only [map_zero, Pi.zero_apply, smul_zero, sub_self, sub_zero]

public theorem variation [CartanAPI] [Solution] {z : V 4}
    (hz : x z ∈ band) (p : V 4) :
    (∀ i, (derA z p i).act (I z) = 0) ∧
    IsWeyl (derW z p) ∧
    ∀ i j, connCurl K i j (fun z => derA z p) z =
      insertJ (I z) (on₂ (derW z p) ((raw 0 z).A i).e ((raw 0 z).A j).e) := by
  have ha : VariesAt 2 (fun t z => (raw (t • p) z).A - (raw 0 z).A) z 0
      (fun z => derA z p) := by
    have := varies_diff _ ((contDiffAt_raw_A_joint small_zero hz).of_le (by decide)) p
    exact this
  have hw : VariesAt 2 (fun t z => weyl (raw (t • p) z) - weyl (raw 0 z)) z 0
      (fun z => derW z p) := by
    have := varies_diff _ ((contDiffAt_weyl_joint small_zero hz).of_le (by decide)) p
    exact this
  have e₀ := rawVac small_zero hz
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), RawVac (raw (t • p)) z := by
    have h : Continuous (fun t : ℝ => ‖t • p‖) :=
      (continuous_id.smul continuous_const).norm
    have h₀ : ‖(0 : ℝ) • p‖ < 1/100 := by rw [zero_smul]; exact small_zero
    exact (h.continuousAt.eventually (gt_mem_nhds h₀)).mono fun _ hp => rawVac hp hz
  refine ⟨fun i => ?_, ?_, fun i j => ?_⟩
  · exact varies_annihilated ha (fun a => (a i).act (I z)) (by poly_fam)
      (e.mono fun _ et => Curl.stab_difference et e₀ i
        ((raw_I _ _).trans (raw_I _ _).symm)
        (by simp only [raw_I]))
  · exact varies_annihilated hw (hWedge e4) (by poly_fam)
      (e.mono fun _ et => Curl.weyl_difference et e₀)
  · refine varies_factored hz ha hw i j ?_
    have dm : DifferentiableAt ℝ (fun y => (raw 0 y).A) z := by
      poly_fam [raw]
      exact e₀.diff
    exact e.mono fun _ et =>
      Curl.fixed et e₀ (m := raw 0) ((raw_I _ _).trans (raw_I _ _).symm) rfl dm (rateA z 0) 0
        (fun _ => by rw [map_zero, smul_zero, add_zero]) (raw 0) i j

end Model

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
