module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.PairPath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BarsottiWeil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Flow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Iso

/-!
# Cartier duality for realized coefficients

Suppose G,H are abelian varieties and P a biextension giving
a perfect Weil pairing. Consider the following pair of 1-motives:

* M with target the Bloch extension of G associated with a tuple q on H,
  and markings above p;
* N with target the Bloch extension of H associated with p,
  and markings above q.

Suppose the markings are compatible as frames: for each i,j,
they give the same frame above pᵢ,qⱼ.

Then we obtain a perfect pairing of Betti lattices, realizing
an isomorphism of N's coefficient with the Cartier dual of M's
coefficient. The construction is explicit. The reductions of the pairing
to finite level (interpreted as roots of unity) are given by
cross ratios formed from the endpoints. This gives Galois equivariance,
as well as the desired Weil pairing sign on absolute vectors
(variables in order G,H) and compatibility with the torus-lattice pairing
(positive on torus × marking, negative the other way). These compatibilities
also give nondegeneracy.

To see that all reductions come from an integral pairing,
we take paths in the Bloch extensions, from the period vectors
via exponential. Each path ends at the corresponding combination
of marked points. Evaluating each path by the lattice coordinate opposite
gives paths to a common frame, and we apply the topological integrality
lemma in PairPath.

Since one can always form such an N from M, this proves
the closure under Cartier dual in the split semiabelian case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open P4 CategoryTheory

namespace OneMotive

open FrameGrid

variable {G H : GS ℚ} {P : Biext G H}
variable {a b : Shape} {p : a → G.pts ℚ} {q : b → H.pts ℚ}
variable (M : OneMotive (P.bloch q) a) (N : OneMotive (P.flip.bloch p) b)

/-- Two motives in Cartier duality via P. When P is itself perfect
this leads to a perfect duality of coefficients. -/
structure Paired : Prop where
  left (i) : (M.point i).base = p i
  right (j) : (N.point j).base = q j
  compat (i j) : (M.point i).frame j = (N.point j).frame i

namespace Paired

variable {M N}

lemma flip (h : Paired M N) : Paired N M :=
  ⟨h.right, h.left, fun j i => (h.compat i j).symm⟩

lemma base_left (h : Paired M N) (u) :
    (M.points u).base = ∑ i, u i • p i := by
  rw [points, Fintype.linearCombination_apply, P.bloch_base_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [P.bloch_base_zsmul, h.left]

lemma base_right (h : Paired M N) (v) :
    (N.points v).base = ∑ j, v j • q j :=
  h.flip.base_left v

lemma frame_right (h : Paired M N) (i) (v) :
    (N.points v).frame i = (M.point i).eval v := by
  rw [points, Fintype.linearCombination_apply, P.flip.bloch_frame_sum,
    BlochPt.eval, h.left]
  congr 1
  · exact G.map_id _
  · funext j
    rw [P.flip.bloch_frame_zsmul, ← h.compat]
    rfl

lemma eval_points (h : Paired M N) (u v) :
    (M.points u).eval v = (N.points v).eval u := by
  rw [← Finset.univ_sum_single u]
  apply Finset.sum_induction _ (fun x => (M.points x).eval v = (N.points v).eval x)
  · intro x y hx hy
    rw [map_add, P.bloch_add_eval, BlochPt.eval_add, hx, hy]
    rfl
  · rw [map_zero, P.bloch_zero_eval, BlochPt.eval_zero, h.base_right]
    congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg _ (H.map_id _)
  · intro i _
    rw [points_single, P.bloch_zsmul_eval, BlochPt.eval_single, h.frame_right]
    rfl

end Paired

/-- The finite level pairing. -/
def dualValue (n : ℕ) (x : M.shape → ℤ) (y : N.shape → ℤ) : (AlgebraicClosure ℚ)ˣ :=
  (P.obj _).cross n ((M.endpoint n x).eval (N.proj y)) ((N.endpoint n y).eval (M.proj x))

namespace Paired

open scoped Analytic unitInterval
open Biext.EdgePaths

/-! ## Paths for integrality -/

section

variable (x : M.shape → ℤ) (v : b → ℤ)

private def edge (t : I) :=
  ((P.bloch q).expOver ℂ (((t : ℝ) : ℂ) • M.perZ x)).eval v

private lemma continuous_edge [G.IsAV] : Continuous (edge M x v) := by
  let u : (P.bloch q).space ⟶ P.space :=
    { app := fun _ z => z.eval v
      naturality := fun _ _ _ => P.bloch_map_eval .. }
  exact (u.continuous_app (algebraMap ℚ ℂ)).comp
    (((P.bloch q).bc (algebraMap ℚ ℂ)).isLocalHomeomorph_exp.continuous.comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
        (continuous_const (y := M.perZ x))))

private lemma edge_div (n : ℕ) [NeZero n] (t) :
    (P.obj _).h.mul n (edge M x v (shrink n t)) = edge M x v t := by
  rw [edge, edge, ← P.bloch_nsmul_eval, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [show ((shrink n t : ℝ) : ℂ) = (t : ℝ) / n by simp [shrink],
      mul_div_cancel₀ _ (NeZero.ne (n : ℂ))]

private lemma edge_one :
    edge M x v 1 =
      P.map (algebraMap ℚ ℂ) rfl ((M.points (M.proj x)).eval v) := by
  rw [edge, show ((1 : I) : ℝ) = 1 from rfl, Complex.ofReal_one, one_smul, exp_perZ]
  exact P.bloch_map_eval ..

private lemma edge_snd (t) :
    (P.obj _).snd (edge M x v t) = (P.obj _).snd (edge M x v 1) := by
  rw [edge, edge, BlochPt.snd_eval, BlochPt.snd_eval]

private lemma edge_zero :
    edge M x v 0 = (P.obj _).h.zero ((P.obj _).snd (edge M x v 1)) := by
  rw [edge, edge, BlochPt.snd_eval, show ((0 : I) : ℝ) = 0 from rfl,
      Complex.ofReal_zero, zero_smul, map_zero, P.bloch_zero_eval]

private lemma edge_endpoint [G.IsAV] (n) [NeZero n] :
    edge M x v (shrink n 1) =
      P.map qbarComplex.toRingHom qbarComplex.comp_algebraMap ((M.endpoint n x).eval v) := by
  have e : (((shrink n 1 : I) : ℝ) : ℂ) = (n : ℂ)⁻¹ := by simp [shrink]
  rw [edge, e, ← map_endpoint]
  exact P.bloch_map_eval ..

end

variable {M N} (h : Paired M N) (x : M.shape → ℤ) (y : N.shape → ℤ)

include h

private lemma corner :
    edge M x (N.proj y) 1 = edge N y (M.proj x) 1 := by
  rw [edge_one, edge_one, h.eval_points]
  rfl

variable [G.IsAV] [H.IsAV]

variable {n : ℕ} [NeZero n]

omit [H.IsAV] in
lemma divides_left : GS.DividesPoints p n (M.proj x) (M.endpoint n x).base := by
  rw [GS.dividesPoints_iff, ← h.base_left, ← P.bloch_base_nsmul,
      M.smul_endpoint (NeZero.ne n)]
  rfl

omit [G.IsAV] in
lemma divides_right : GS.DividesPoints q n (N.proj y) (N.endpoint n y).base :=
  h.flip.divides_left y

/-! ## Existence of the pairing -/

lemma isCross :
    (P.obj _).IsCross n ((M.endpoint n x).eval (N.proj y))
      ((N.endpoint n y).eval (M.proj x)) (M.dualValue N n x y) := by
  apply P.isCross
  · rw [BlochPt.snd_eval]
    change _ = n • (P.flip.obj _).fst _
    rw [BlochPt.fst_eval]
    exact Eq.symm (h.divides_right y)
  · rw [BlochPt.fst_eval]
    change (P.flip.obj _).snd _ = _
    rw [BlochPt.snd_eval]
    exact Eq.symm (h.divides_left x)

lemma dual_flip : N.dualValue M n y x = (M.dualValue N n x y)⁻¹ :=
  (h.isCross x y).flip.cross

lemma dual_add_right (y') :
    M.dualValue N n x (y + y') = M.dualValue N n x y * M.dualValue N n x y' := by
  rw [dualValue, endpoint_add, map_add, BlochPt.eval_add, P.flip.bloch_add_eval]
  exact ((h.isCross x y).vadd (h.isCross x y') (by rw [BlochPt.fst_eval, BlochPt.fst_eval])).cross

lemma dual_add_left (x') :
    M.dualValue N n (x + x') y = M.dualValue N n x y * M.dualValue N n x' y := by
  have e := h.flip.dual_add_right (n := n) y x x'
  rw [h.dual_flip, h.dual_flip, h.dual_flip, ← mul_inv, inv_inj] at e
  exact e

lemma dual_transform {g x y x' y'} (hx : M.Transform g n x x') (hy : N.Transform g n y y') :
    (M.dualValue N n x' y').val = g (M.dualValue N n x y).val := by
  suffices e : M.dualValue N n x' y' = Units.map g.toAlgHom.toMonoidHom (M.dualValue N n x y) from
    congrArg Units.val e
  rw [dualValue, hx.proj, hy.proj, hx.endpoint, hy.endpoint]
  let i := g.toAlgHom.toRingHom
  change (P.obj _).cross n
    (((P.bloch q).map i g.toAlgHom.comp_algebraMap _).eval _)
    (((P.flip.bloch p).map i g.toAlgHom.comp_algebraMap _).eval _) = _
  rw [P.bloch_map_eval, P.flip.bloch_map_eval]
  exact (P.isCross_map i g.toAlgHom.comp_algebraMap (h.isCross x y)).cross

lemma dual_integral :
    ∃ z : ℤ, ∀ (n : ℕ) [NeZero n], bettiRootUnit n ^ z = M.dualValue N n x y := by
  let d : P.EdgePaths (algebraMap ℚ ℂ) :=
    ⟨edge M x (N.proj y), edge (P := P.flip) N y (M.proj x),
      continuous_edge .., continuous_edge (P := P.flip) N y (M.proj x),
      fun t => by rw [← h.corner]; exact edge_snd ..,
      fun t => by rw [h.corner]; exact edge_snd (P := P.flip) N y (M.proj x) t,
      h.corner x y,
      by rw [← h.corner]; exact edge_zero ..,
      by rw [h.corner]; exact edge_zero (P := P.flip) N y (M.proj x),
      edge_div M x (N.proj y), edge_div (P := P.flip) N y (M.proj x)⟩
  obtain ⟨z, hz⟩ := d.integral
  refine ⟨z, ?_⟩
  intro n _
  apply Units.ext
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  rw [Units.val_zpow_eq_zpow_val, bettiRootUnit_val, map_zpow₀, bettiRoot_complex, hz]
  dsimp only [d]
  rw [edge_endpoint, edge_endpoint]
  exact congrArg Units.val
    (P.isCross_map _ qbarComplex.comp_algebraMap (h.isCross x y)).cross

/-- The pairing, including proof of its integrality. -/
def pairing : M.Pairing N where
  val := M.dualValue N
  add_left _ _ x x' y := h.dual_add_left x y x'
  add_right _ _ x y y' := h.dual_add_right x y y'
  transform := h.dual_transform
  integral x y := h.dual_integral x y

/-! ## Restricting to the absolute Betti parts -/

open GS

omit h [G.IsAV] [H.IsAV] [NeZero n] in
lemma dual_bloch (hx : M.proj x = 0) :
    M.dualValue N n x y = Gm.unit
      (P.blochPair q n (M.endpoint n x) (N.proj y) (N.endpoint n y).base) := by
  rw [dualValue, hx, BlochPt.eval_zero]
  rfl

lemma dual_weil (hx : M.proj x = 0) (hy : N.proj y = 0) :
    M.dualValue N n x y = P.weil _ n (M.endpoint n x).base (N.endpoint n y).base := by
  rw [dual_bloch x y hx, hy]
  apply P.blochPair_weil
  · rw [M.smul_endpoint (NeZero.ne n), hx, map_zero, map_zero]
  · exact (dividesPoints_zero q n _).mp (hy ▸ h.divides_right y)

omit [G.IsAV] in
lemma dual_torus (hx : M.proj x = 0) {t}
    (ht : M.endpoint n x = (P.blochIncl q).app _ t) :
    M.dualValue N n x y =
      Gm.unit (∑ j, N.proj y j • t j) := by
  rw [dual_bloch x y hx, ht, P.blochPair_torus q _ (h.divides_right y)]

/-! ## Perfectness -/

private lemma proj_dvd (hy : ∀ x, M.dualValue N n x y = 1) (j : b) :
    (n : ℤ) ∣ N.proj y j := by
  let t₀ : (Gm ℚ).pts (AlgebraicClosure ℚ) := Gm.unit.symm (bettiRootUnit n)
  let t : b → (Gm ℚ).pts (AlgebraicClosure ℚ) := Pi.single j t₀
  have hu : Gm.unit t₀ = bettiRootUnit n := Gm.unit.apply_symm_apply _
  have prim := bettiRootUnit_primitive (NeZero.ne n)
  have ht : n • t = 0 := by
    have e : n • t₀ = 0 := Gm.unit.injective (by
      rw [Gm.unit_nsmul, hu, prim.pow_eq_one, Gm.unit_zero])
    unfold t
    rw [← Pi.single_smul, e, Pi.single_zero]
  obtain ⟨x, hx, he⟩ := M.exists_endpoint (NeZero.ne n) 0 ((P.blochIncl q).app _ t)
    (by rw [← map_nsmul, ht, map_zero, map_zero, map_zero])
  have e := (h.dual_torus x y hx he).symm.trans (hy x)
  apply (prim.zpow_eq_one_iff_dvd _).mp
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi => by simp [t, hi]),
    Gm.unit_zsmul, show t j = t₀ from Pi.single_eq_same _ _, hu] at e
  exact e

/-- Nondegenerate Weil pairing on the right. -/
def Nondeg (P : Biext G H) : Prop :=
  ∀ (n : ℕ) [NeZero n] (v : H.pts (AlgebraicClosure ℚ)), n • v = 0 →
    (∀ u, n • u = 0 → P.weil _ n u v = 1) → v = 0

private lemma base_eq_zero (hy : ∀ x, M.dualValue N n x y = 1)
    (hp : N.proj y = 0) (hP : Nondeg P) :
    (N.endpoint n y).base = 0 := by
  refine hP n _ ((dividesPoints_zero q n _).mp (hp ▸ h.divides_right y)) ?_
  intro u hu
  obtain ⟨z, hz⟩ := P.surjective_bloch_ntors _ q n ⟨u, hu⟩
  obtain ⟨x, hx, he⟩ := M.exists_endpoint (NeZero.ne n) 0 z.val
    (by rw [ntors.smul_val, map_zero, map_zero])
  have hz' : z.val.base = u := congrArg Subtype.val hz
  rw [← hz', ← he, ← h.dual_weil x y hx hp, hy]

private lemma endpoint_eq_zero (hy : ∀ x, M.dualValue N n x y = 1)
    (hp : N.proj y = 0) (hP : Nondeg P) :
    N.endpoint n y = 0 := by
  obtain ⟨t, ht⟩ := P.flip.bloch_exists_incl p _ (h.base_eq_zero y hy hp hP)
  have e : t = 0 := by
    funext i
    apply Gm.unit.injective
    let x := M.lift (Pi.single i (1 : ℤ))
    have eqx : M.proj x = Pi.single i 1 := M.proj_lift _
    have hi := h.flip.dual_torus y x hp ht.symm
    erw [h.dual_flip, hy, inv_one, eqx] at hi
    simp [Pi.single_apply] at hi
    exact hi.symm
  rw [← ht, e, map_zero]

lemma nondeg (hP : Nondeg P) : h.pairing.Nondeg := by
  intro n _ y hy
  choose v hv using h.proj_dvd y hy
  let z := N.lift v
  let w := y - n • z
  have hp : N.proj w = 0 := by
    rw [map_sub, sub_eq_zero, map_nsmul, proj_lift]
    exact funext fun j => by rw [hv, Pi.smul_apply, nsmul_eq_mul]
  have e : y = w + n • z := (sub_add_cancel _ _).symm
  rw [e] at hy ⊢
  have he : N.endpoint n w = 0 :=
    h.endpoint_eq_zero w (fun x => by
      have hx := hy x
      rw [Pairing.add_right, Pairing.val_nsmul, mul_one] at hx
      exact hx) hp hP
  obtain ⟨u, hu⟩ := (endpoint_eq_zero_iff (NeZero.ne n) hp).mp he
  exact ⟨N.incl u + z, by rw [hu, smul_add]⟩

lemma nondeg_transpose (hP : Nondeg P.flip) : h.pairing.transpose.Nondeg := by
  intro n _ x hx
  apply h.flip.nondeg hP n x
  intro y
  change N.dualValue M n y x = 1
  rw [h.dual_flip, show M.dualValue N n x y = 1 from hx y, inv_one]

/-- **Integral Cartier duality** for the realized coefficients of
paired motives (when the Weil pairing is perfect). -/
def iso (hP : Nondeg P) (hP' : Nondeg P.flip) : N.cof ≅ M.cof.cartier :=
  h.pairing.iso (h.nondeg hP) (h.nondeg_transpose hP')

@[simp] lemma iso_matrix (hP : Nondeg P) (hP' : Nondeg P.flip) :
    (h.iso hP hP').hom.matrix = h.pairing.matrix := rfl

end Paired

/-! ## Existence of duals -/

/-- Transpose the marking to get a paired motive. -/
def transpose [H.IsAV] :
    OneMotive (P.flip.bloch (fun i => (M.point i).base)) b :=
  ofPoints (fun j =>
    ⟨q j, fun i => (M.point i).frame j,
      fun i => ((M.point i).snd j).trans (H.map_id _),
      fun i => ((M.point i).fst j).trans (G.map_id _).symm⟩)

lemma paired_transpose [H.IsAV] : M.Paired M.transpose :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end OneMotive

namespace AV

open OneMotive

variable (A : AV ℚ)

lemma nondeg_poincare : Paired.Nondeg A.poincare :=
  fun _ _ _ => A.weil_nondeg_right (NeZero.ne _)

lemma nondeg_poincare_flip : Paired.Nondeg A.poincare.flip := by
  intro n _ x hx h
  apply A.weil_nondeg_left (NeZero.ne _) hx
  intro y hy
  exact inv_eq_one.mp ((A.poincare.weil_flip hx hy).symm.trans (h y hy))

end AV

namespace OneMotive

/-- Poincaré case of Cartier duality. -/
def transposeIso {a b : Shape} (A : AV ℚ) (q : b → A.dual.pts ℚ)
    (M : OneMotive (A.bloch q) a) :
    M.transpose.cof ≅ M.cof.cartier :=
  M.paired_transpose.iso A.nondeg_poincare A.nondeg_poincare_flip

theorem ImageImpl.cof_cartier {a : Shape} {Y : GS ℚ} [Y.IsSplitSemiAV]
    (M : OneMotive Y a) :
    ∃ (Z : GS ℚ) (b : Shape) (N : OneMotive Z b),
      Z.IsSplitSemiAV ∧ Nonempty (M.cof.cartier ≅ N.cof) := by
  obtain ⟨A, k, q, ⟨e⟩⟩ := Y.exists_iso_bloch
  let N : OneMotive (A.bloch q) a := ofPoints (fun i => e.hom.onPts ℚ (M.point i))
  let f : M.cof ≅ N.cof :=
    mapIso e 1 1 (one_mul _) (one_mul _) ((M.isMap_one_iff ..).mpr (fun _ => rfl))
  let g := transposeIso (b := .fin k) A q N
  exact ⟨_, .fin k, _, inferInstance, ⟨Coeff.cartierCongr f ≪≫ g.symm⟩⟩

end OneMotive

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
