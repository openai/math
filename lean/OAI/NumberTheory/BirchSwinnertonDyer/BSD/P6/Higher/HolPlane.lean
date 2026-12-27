module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Simple
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Intertwiners of two-dimensional systems of weight one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Weight (wt Fr)

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]

/-- Common features of an elliptic H¹ system. -/
structure HolPlane (X : Rzn V) : Prop where
  eligible : X.Eligible
  dim : finrank ℚ V = 2
  weight : RangeWt X 1 1
  hol : finrank ℂ (X.F 1) = 1

namespace HolPlane

variable {X : Rzn V} {Y : Rzn W}

/-! ## Determinant and invariant tensors -/

local notation "sq" => Fin 2
local notation "VC" => ℂ ⊗[ℚ] V
local notation "WC" => ℂ ⊗[ℚ] W
local notation "PC" => ℂ ⊗[ℚ] (V ⊗[ℚ] W)

/-- Encode a map by a tensor via the chosen basis of the source. -/
private def stitch (b : Basis sq ℂ VC) (f : VC →ₗ[ℂ] WC) : PC :=
  pair ℂ (b 0) (f (b 1)) - pair ℂ (b 1) (f (b 0))

private theorem stitch_act (b : Basis sq ℂ VC) (g : GalAbs ℚ) (f : VC →ₗ[ℂ] WC)
    (h : ∀ x, f (X.rhoC g x) = Y.rhoC g (f x)) :
    (X.tensor Y).rhoC g (stitch b f) = (X.rhoC g).det • stitch b f := by
  rw [stitch,map_sub,rhoC_pair,rhoC_pair,←h,←h,
    ←b.sum_repr (X.rhoC g (b 0)), ←b.sum_repr (X.rhoC g (b 1)),
    ←LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp only [Fin.sum_univ_two,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.toMatrix_apply]
  module

private def snap (b : Basis sq ℚ V) (i : sq) : V ⊗[ℚ] W →ₗ[ℚ] W :=
  TensorProduct.lift ((b.coord i).smulRight LinearMap.id)

private theorem snap_pair (b : Basis sq ℚ V) (i : sq) (x : VC) (y : WC) :
    (snap b i).baseChange ℂ (pair ℂ x y) =
      (b.baseChange ℂ).repr x i • y := by
  induction x with
  | add _ _ h k => simp [h,k,add_smul]
  | tmul a x =>
    induction y with
    | add _ _ h k => simp [h,k]
    | tmul z y =>
      simp [snap,pair_tmul,Basis.baseChange_repr_tmul]
      simp only [smul_tmul',smul_eq_mul]

private def readout (b : Basis sq ℚ V) : PC →ₗ[ℂ] VC →ₗ[ℂ] WC :=
  let part (i j : sq) : VC →ₗ[ℂ] PC →ₗ[ℂ] WC :=
    ((b.baseChange ℂ).coord j).smulRight ((snap b i).baseChange ℂ)
  (part 0 1 - part 1 0).flip

private theorem readout_stitch (b : Basis sq ℚ V) (f : VC →ₗ[ℂ] WC) :
    readout b (stitch (b.baseChange ℂ) f) = f := by
  refine (b.baseChange ℂ).ext (fun i => ?_)
  fin_cases i <;> simp [stitch,readout,snap_pair]

private theorem readout_emb (b : Basis sq ℚ V) (v : V ⊗[ℚ] W) :
    ∃ f : V →ₗ[ℚ] W, readout b (emb ℂ v) = f.baseChange ℂ := by
  refine ⟨(b.coord 1).smulRight (snap b 0 v) - (b.coord 0).smulRight (snap b 1 v),
    (b.baseChange ℂ).ext fun i => ?_⟩
  fin_cases i <;> simp [readout] <;> rfl

theorem span_hol (h : HolPlane X) {x} (hx : x ∈ X.F 1) (ne : x ≠ 0) :
    ℂ ∙ x = X.F 1 := by
  have := X.finite
  exact Submodule.eq_of_le_of_finrank_le
    (by rw [Submodule.span_singleton_le_iff_mem]; exact hx)
    (by rw [h.hol,finrank_span_singleton ne])

private theorem readout_hol (b : Basis sq ℚ V) (h : HolPlane X) (x) (hx : x ∈ X.F 1)
    {t} (ht : t ∈ (X.tensor Y).F 1) :
    readout b t x ∈ Y.F 1 := by
  by_cases he : x = 0
  · simp [he]
  suffices (X.tensor Y).F 1 ≤ (Y.F 1).comap ((readout b).flip x) from this ht
  rw [tensor_F,Submodule.span_le]
  rintro _ ⟨i,j,e,y,hy,z,hz,rfl⟩
  change readout b (pair ℂ y z) x ∈ Y.F 1
  simp only [readout, LinearMap.flip_apply, LinearMap.sub_apply,
    LinearMap.smulRight_apply, LinearMap.smul_apply, snap_pair,Basis.coord_apply]
  by_cases hi : 1 ≤ i
  · have : y ∈ X.F 1 := X.good.f_anti hi hy
    rw [←h.span_hol hx he] at this
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp this
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]
    convert (Y.F 1).zero_mem using 1
    module
  · have : z ∈ Y.F 1 := Y.good.f_anti (show 1 ≤ j by omega) hz
    repeat' first | assumption | apply Submodule.sub_mem | apply Submodule.smul_mem

theorem det (h : HolPlane X) :
    ∀ᶠ g in 𝓝 1, (X.rhoC g).det = (cycC g)⁻¹ := by
  have := X.finite
  let b := finBasisOfFinrankEq ℚ V h.dim
  let b' := b.baseChange ℂ
  let p := b 0 ⊗ₜ[ℚ] b 1 - b 1 ⊗ₜ[ℚ] b 0
  have eq : stitch b' LinearMap.id = emb ℂ p := by
    simp [p,b',stitch,pair_tmul]
    rfl
  have nz : emb ℂ p ≠ 0 := by
    intro hz
    have e := readout_stitch b (LinearMap.id (M := VC))
    rw [eq,hz,map_zero] at e
    exact b'.ne_zero 0 (DFunLike.congr_fun e.symm (b' 0))
  have act (g) : (X.tensor X).rhoC g (emb ℂ p) =
      (X.rhoC g).det • emb ℂ p := by
    rw [←eq]
    exact stitch_act _ _ _ fun _ => rfl
  obtain ⟨i,-,hi⟩ := lineC (h.eligible.tensor h.eligible) p
    (Eventually.of_forall fun g => by
      rw [act]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  simp_rw [act] at hi
  have hi := hi.mono fun _ e => smul_left_injective ℂ nz e
  obtain ⟨fr,w,n,c,d⟩ := ((h.weight (1/4) (by norm_num)).and
    ((Fr.tendsto_g.eventually (eventually_eigen_ne_zero X)).and
      (eventually_cycC.and (Fr.tendsto_g.eventually hi)))).exists
  let f := X.rhoC fr.g
  have s := IsAlgClosed.splits f.charpoly
  obtain ⟨x,y,e⟩ := Multiset.card_eq_two.mp
    (s.natDegree_eq_card_roots.symm.trans (by rw [LinearMap.charpoly_natDegree,finrank_baseChange,h.dim]))
  have hx : f.HasEigenvalue x := (End.hasEigenvalue_iff_isRoot_charpoly ..).mpr
    (Polynomial.isRoot_of_mem_roots (by simp [e]))
  have hy : f.HasEigenvalue y := (End.hasEigenvalue_iff_isRoot_charpoly ..).mpr
    (Polynomial.isRoot_of_mem_roots (by simp [e]))
  change f.det = _ at d
  rw [c,End.det_eq_prod_roots_charpoly_of_splits s,e] at d
  simp only [Multiset.insert_eq_cons,Multiset.prod_cons,Multiset.prod_singleton] at d
  have l := Weight.wt_mul fr.q (n x hx) (n y hy)
  rw [d,Weight.wt_self_zpow fr.one_lt_q,Int.cast_neg] at l
  have u : 0 < i ∧ i < 2 := by
    exact_mod_cast (show (0 : ℝ) < i ∧ (i : ℝ) < 2 by
      constructor <;> linarith [w x hx,w y hy])
  simpa [show i = 1 by omega] using hi

/-- Local intertwiners are spanned by rational maps preserving
the first Hodge filtration step. -/
theorem span (h : HolPlane X) (k : HolPlane Y) (f : VC →ₗ[ℂ] WC)
    (hf : ∀ᶠ g in 𝓝 1, ∀ x, f (X.rhoC g x) = Y.rhoC g (f x)) :
    f ∈ Submodule.span ℂ {u | ∃ a : V →ₗ[ℚ] W, a.baseChange ℂ = u ∧
      ∀ x ∈ X.F 1, u x ∈ Y.F 1} := by
  have := X.finite
  let b := finBasisOfFinrankEq ℚ V h.dim
  obtain ⟨p,hp,le⟩ := fixed_rational ((h.eligible.tensor k.eligible).twist 1)
  rw [twist_F,zero_add] at le
  have hs : stitch (b.baseChange ℂ) f ∈ p.baseChange ℂ := by
    rw [hp]
    filter_upwards [hf,h.det] with g hg hd
    rw [rhoC_twist,LinearMap.smul_apply,stitch_act _ _ _ hg,hd,zpow_one,
      smul_inv_smul₀ (cycC_ne_zero _)]
  rw [←readout_stitch b f,←Submodule.mem_comap]
  refine BC.bc_le.mpr (fun v hv => ?_) hs
  rw [Submodule.mem_comap]
  obtain ⟨a,ha⟩ := readout_emb b v
  exact Submodule.subset_span ⟨a,ha.symm,fun x hx =>
    readout_hol b h x hx (le ((emb_mem _).mpr hv))⟩

end HolPlane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
