module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Jets of fields

Exact identification of the Taylor kernels with geometric expressions
on sufficiently regular symmetric fields.

Final identity (`Red.dE_ZC`): local gauged linearization is `Tay.L`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

section
namespace Tay
open scoped ER.Tensor

/-! ## Calculus on fields -/

section
open scoped Est
variable {R : Type} [RCLike R] {u v : X 4 → MX R} {x : X 4}

omit [RCLike R] in
public lemma jt_ext {u v : Jt R} (h : ∀ d, mat u d = mat v d) : u = v := /-impl-/
  funext fun i => congrFun (congrFun (h i.1) i.2.1) i.2.2

public lemma len_word (d : Dr) : (d.word.length : ℕ∞) ≤ 2 := /-impl-/ by
  cases d <;> simp [Dr.word]

public lemma mat_jet_linear {S : Type} [RCLike S] {f : MX R → MX S}
    (hf : Linear ℝ f) (hu : CAt 2 u x) (r : ℝ) (d : Dr) :
    mat (jet r (fun y => f (u y)) x) d = f (mat (jet r u x) d) := /-impl-/ by
  have h : pds d.word (fun y => f (u y)) x = f (pds d.word u x) :=
    pds_clm (hf.mk' _).toContinuousLinearMap _ (hu.lower (len_word d))
  rw [mat_jet, h, mat_jet, hf.map_smul]

public lemma jet_add (hu : CAt 2 u x) (hv : CAt 2 v x) (r : ℝ) :
    jet r (u + v) x = jet r u x + jet r v x := /-impl-/ by
  refine jt_ext fun d => ?_
  have h := pds_add d.word (hu.lower (len_word d)) (hv.lower (len_word d))
  rw [mat_jet, (mat_linear _).map_add, mat_jet, mat_jet, ← smul_add, ← h]
  rfl

public lemma jet_smul (hu : CAt 2 u x) (c : R) (r : ℝ) :
    jet r (c • u) x = c • jet r u x := /-impl-/ by
  refine jt_ext fun d => ?_
  rw [(mat_linear _).map_smul]
  exact mat_jet_linear (f := fun y => c • y) ⟨smul_add c, fun r => smul_comm c r⟩ hu r d

public lemma atx_origin (u : X 4 → MX R) : atx u 0 = base (u 0) := /-impl-/ by
  rw [atx, len_zero, jet, scale_zero]; rfl

public lemma atx_add (hu : x ≠ 0 → CAt 2 u x) (hv : x ≠ 0 → CAt 2 v x) :
    atx (u + v) x = atx u x + atx v x := /-impl-/ by
  by_cases e : x = 0
  · subst x
    rw [atx_origin, atx_origin, atx_origin, Pi.add_apply, base_linear.map_add]
  · exact jet_add (hu e) (hv e) _

public lemma atx_smul (hu : x ≠ 0 → CAt 2 u x) (c : R) :
    atx (c • u) x = c • atx u x := /-impl-/ by
  by_cases e : x = 0
  · subst x
    rw [atx_origin, atx_origin, Pi.smul_apply, base_linear.map_smul]
  · exact jet_smul (hu e) _ _

public lemma atx_cx {g : Met} (hg : x ≠ 0 → CAt 2 g x) :
    atx (fun y => cx (R := R) (g y)) x = cxj (atx g x) := /-impl-/ by
  by_cases e : x = 0
  · subst x; rw [atx_origin, atx_origin]
    funext ⟨d, i, j⟩; cases d <;> simp [base, cxj, cx]
  exact jt_ext (mat_jet_linear cx_linear (hg e) _)

public lemma atx_sym (hu : x ≠ 0 → CAt 2 u x) :
    atx (fun y => sym (u y)) x = symj (atx u x) := /-impl-/ by
  by_cases e : x = 0
  · subst x; rw [atx_origin, atx_origin, symj_base]
  have hs : Linear ℝ (sym (R := R)) := ⟨sym_linear.map_add, sym_linear.real⟩
  exact jt_ext (mat_jet_linear hs (hu e) _)

public lemma jet_dilate (r s : ℝ) :
    jet s (fun y => u (r • y)) x = jet (s*r) u (r • x) := /-impl-/ by
  refine jt_ext fun d => ?_
  rw [mat_jet, pds_comp_smul, smul_smul, mat_jet, mul_pow]

public lemma atx_dilate' {r : ℝ} (hr : 0 < r) :
    atx (fun y => u (r • y)) x = atx u (r • x) := /-impl-/ by
  rw [atx, jet_dilate, atx, len_smul, abs_of_pos hr, mul_comm]

public lemma atx_smooth {k : ℕ∞} (hx : x ≠ 0) (hu : CAt (k+2) u x) :
    CAt k (atx u) x := /-impl-/ by
  unfold atx jet scale
  est
  exact add_le_add_right (len_word _) k

end

/-! ## Identification with the geometric operator -/

variable {g : Met} {x : X 4}

open ER Filter Topology

public lemma unpack_pack_sym (a : Mat 4) : unpack (pack a) = sym a := /-impl-/
  unpack_ten (base a) .val

public lemma pack_linear : Linear ℝ (fun a : Mat 4 => pack a) := /-impl-/ by
  constructor <;> intros <;> ein_tensor

public lemma inv_unpack (g : Jt ℝ) : unpack (inv g) = (met g).inv := /-impl-/
  unpack_pack_eq (met_symm g).inv

public lemma unpack_raise (u h : Ten ℝ) :
    unpack (Raw.raiseBoth u h) = Mat.pull (unpack h) (unpack u) := /-impl-/ by
  ein_tensor [Raw.raiseBoth, Mat.pull, Mat.mm, Mat.tp]

public lemma unpack_rev (g : Jt ℝ) (h : Ten ℝ) :
    unpack (Raw.rev (ten g .val) (inv g) h) =
      unpack h - ((met g).trace (unpack h) / 2) • met g := /-impl-/ by
  have he : half * Raw.tr (inv g) h = (met g).trace (unpack h) / 2 := by
    simp [Raw.tr, half, inv_unpack, Mat.trace, div_eq_inv_mul]
  rw [Raw.rev, he]; rfl

-- begin internal

private def packed (g : Met) : TenF := fun y => pack (g y)

private lemma packed_congr {k : ℕ∞} (hg : MetricAt k g x) :
    tensor (packed g) =ᶠ[𝓝 x] g :=
  hg.symm.mono fun _ h => unpack_pack_eq h

private lemma ten_one (d : Dr) (hg : CAt d.word.length g x) :
    ten (jet 1 g x) d = pds d.word (packed g) x := by
  rw [ten, mat_jet, one_pow, one_smul]
  exact (pds_clm (pack_linear.mk' _).toContinuousLinearMap _ hg).symm

private lemma inv_one :
    inv (jet 1 g x) = invTen (packed g x) := by
  rw [inv, met, ten, mat_jet_val]; rfl

private lemma p1_one (hg : CAt 1 g x) :
    p1 (jet 1 g x) = grad4 (packed g) x :=
  funext fun _ => ten_one _ hg

private lemma p2_one (hg : CAt 2 g x) :
    p2 (jet 1 g x) = hes4 (packed g) x :=
  funext fun _ => funext fun _ => ten_one _ hg

private lemma ric_one (hg : MetricAt 2 g x) :
    unpack (Raw.ric (inv (jet 1 g x)) (p1 (jet 1 g x)) (p2 (jet 1 g x))) = ric g x := by
  rw [inv_one, p1_one (hg.reg.lower (by decide)), p2_one hg.reg]
  refine (unpack_ric ?_ ?_).trans (ric_congr (packed_congr hg))
  · exact hg.reg.clm (pack_linear.mk' _).toContinuousLinearMap
  · rw [(packed_congr hg).eq_of_nhds]; exact hg.det

-- end internal

public lemma gamma_jet (hg : MetricAt 1 g x) (r : ℝ) :
    gamma (jet r g x) = r • christ g x := /-impl-/ by
  have h : gamma (jet 1 g x) = christ g x := by
    funext i
    rw [gamma, inv_one, p1_one hg.reg, unpack_gamma, christ_congr (packed_congr hg)]
  rw [← h, ← gamma_scale, scale_jet, mul_one]

/-- In scaled coordinates `Tay.E` is the densitized contravariant Einstein tensor. -/
public lemma E_jet (hg : MetricAt 2 g x) (r : ℝ) :
    E (jet r g x) =
      (r^2 * Real.sqrt |(g x).det|) • (ein g x).pull (g x).inv := /-impl-/ by
  have hs : jet r g x = scale r (jet 1 g x) := by rw [scale_jet, mul_one]
  rw [hs, E_scale]
  simp only [E, unpack_raise, unpack_rev, inv_unpack, ric_one hg,
    met_jet (x := x) hg.symm.self_of_nhds, smul_smul]
  rfl

public lemma hasDerivAt_E_jet (hg : MetricAt 2 g x) {h : Met} (hh : CAt 2 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) (r : ℝ) :
    HasDerivAt (fun s : ℝ =>
        let g' := g + s • h
        (r^2 * Real.sqrt |(g' x).det|) • (ein g' x).pull (g' x).inv)
      (dE (jet r g x) (jet r h x)) 0 := /-impl-/ by
  have det : (met (jet r g x)).det ≠ 0 := by
    rw [met_jet hg.symm.self_of_nhds]
    exact hg.det
  rw [← fderiv_E]
  apply (der_line ((E_smooth det).diff le_top) _).congr_of_eventuallyEq
  filter_upwards [hg.perturb hh hs] with s k
  have cs : CAt 2 (s • h) x := (CAt.const s).smul hh
  rw [← jet_smul hh, ← jet_add hg.reg cs, E_jet k]

public lemma dE_jet (hg : MetricAt 2 g x) {h : Met} (hh : CAt 2 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) (r : ℝ) :
    dE (jet r g x) (jet r h x) =
      pd () (fun s : ℝ =>
        let g' := g + s • h
        (r^2 * Real.sqrt |(g' x).det|) • (ein g' x).pull (g' x).inv) 0 := /-impl-/ by
  rw [pd_real, (hasDerivAt_E_jet hg hh hs r).deriv]

public lemma E_base (a : Mat 4) : E (base a) = 0 := /-impl-/ by
  simpa [scale_base] using E_scale 0 (base a)

public lemma dE_base_pair (a b : Mat 4) : dE (base a) (base b) = 0 := /-impl-/ by
  rw [← fderiv_E]
  by_cases hd : DifferentiableAt ℝ E (base a)
  · rw [← (der_line hd _).deriv]
    simp only [← base_linear.map_smul, ← base_linear.map_add, E_base]
    exact deriv_const ..
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

end Tay
end

/-! ## Punctured-coordinate normalization and gauge -/

namespace Red

open Filter Topology
variable {g bg h : Met} {x : X 4}
open Tay

public lemma E_atx (hg : x ≠ 0 → MetricAt 2 g x) :
    E g x = Tay.E (Tay.atx g x) := /-impl-/ by
  by_cases hx : x = 0
  · subst x
    rw [atx_origin, E_base]
    simp [E, dens]
  exact (E_jet (hg hx) _).symm

public lemma dE_atx (hg : x ≠ 0 → MetricAt 2 g x)
    (hh : x ≠ 0 → CAt 2 h x) (hs : x ≠ 0 → ∀ᶠ y in 𝓝 x, (h y).Symm) :
    dE g h x = Tay.dE (Tay.atx g x) (Tay.atx h x) := /-impl-/ by
  by_cases hx : x = 0
  · subst x
    rw [atx_origin, atx_origin, dE_base_pair]
    simp [dE, E, dens]
  exact (dE_jet (hg hx) (hh hx) (hs hx) _).symm

-- begin internal

private def di (h : Met) (x : X 4) : X 4 := fun i => ∑ j, pd j h x j i

private lemma di_pd (i j : Fin 4) (hh : CAt 2 h x) :
    pd i (di h) x j = ∑ k, pd i (pd k h) x k j := by
  have d : PD i (di h) x (fun y j => ∑ k, pd i (pd k h) y k j) := by
    unfold di
    exact .pi fun _ => .sum fun _ _ => .apply (.apply (.leaf (hh.pd _ (by decide))))
  exact congrFun d.eq j

private lemma gc_di (hb : MetricAt 1 bg x) (hh : CAt 2 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) :
    gc (jet 1 bg x) (jet 1 h x) = sym (-nabla1 bg (di h) x) := by
  have sm (d) : sym (mat (jet 1 h x) d) = mat (jet 1 h x) d := by
    rw [← mat_jet_linear sym_linear hh, mat_jet, mat_jet,
      pds_congr d.word (hs.mono fun _ h => sym_eq h)]
  simp only [gc, p1, p2, unpack_ten, sm, skew, sub_self, Finset.sum_const_zero, sub_zero,
    gamma_jet hb, one_smul]
  congr 1
  funext i j
  simp only [mat_jet, one_pow, one_smul, Pi.neg_apply, nabla1, di_pd _ _ hh, neg_sub]
  rw [add_comm, ← sub_eq_add_neg]; rfl

-- end internal

public lemma ZC_atx (hb : x ≠ 0 → MetricAt 1 bg x)
    (hh : x ≠ 0 → CAt 2 h x) (hs : x ≠ 0 → ∀ᶠ y in 𝓝 x, (h y).Symm) :
    Z bg (C h) x = Tay.gc (Tay.atx bg x) (Tay.atx h x) := /-impl-/ by
  rw [atx, atx, ← mul_one (len x), ← scale_jet, ← scale_jet, gc_scale]
  by_cases hx : x = 0
  · subst x; simp [Z]
  rw [gc_di (hb hx) (hh hx) (hs hx)]
  dsimp only [Z]
  have e : (fun y => (len y)⁻¹ • C h y) =ᶠ[𝓝 x] di h := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact inv_smul_smul₀ (len_pos.mpr hy).ne' (di h y)
  rw [nabla1_congr .rfl e]
  funext i j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, sym, Pi.neg_apply, Mat.tp]
  ring

public lemma dE_ZC (hb : x ≠ 0 → MetricAt 1 bg x) (hg : x ≠ 0 → MetricAt 2 g x)
    (hh : x ≠ 0 → CAt 2 h x) (hs : x ≠ 0 → ∀ᶠ y in 𝓝 x, (h y).Symm) :
    dE g h x + Z bg (C h) x = Tay.L bg g h x := /-impl-/ by
  rw [dE_atx hg hh hs, ZC_atx hb hh hs, ← lin_eq]; rfl

end Red

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
