module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

/-!
# Classical algebra of the twin operator

For `single` (diagonal operator), `act` (full operator)
and `comm` (cutoff commutator): linearity on fields including naturality for
continuous real-linear maps; `CAt` methods; locality and support preservation.

`pack` combines rows at a point; see `act_apply`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Fourth.Twin

open Filter Topology Wave

variable {ι E F : Type} {x : X 4} {n : ℕ∞}

/-- Pack rows at a point. -/
def pack (a b : ι → E) : Idx ι → E :=
  fun i => cond i.1 b a i.2

theorem pack_ext {a b : Idx ι → E}
    (h₀ : (fun i => a (false, i)) = (fun i => b (false, i)))
    (h₁ : (fun i => a (true, i)) = (fun i => b (true, i))) : a = b := by
  funext ⟨c, i⟩
  cases c
  · exact congrFun h₀ i
  · exact congrFun h₁ i

theorem row_ext {u v : Field ι E} (h₀ : row false u x = row false v x)
    (h₁ : row true u x = row true v x) : u x = v x := pack_ext h₀ h₁

theorem join_apply (u v : X 4 → ι → E) (x : X 4) :
    join u v x = pack (u x) (v x) := rfl

@[simp] theorem pack_false (a b : ι → E) (i : ι) : pack a b (false, i) = a i := rfl

@[simp] theorem pack_true (a b : ι → E) (i : ι) : pack a b (true, i) = b i := rfl

@[simp] theorem pack_zero [Zero E] : pack (0 : ι → E) 0 = 0 := pack_ext rfl rfl

@[simp] theorem row_zero [Zero E] (b : Bool) : row b (0 : Field ι E) = 0 := rfl

theorem pack_add [Add E] (a a' b b' : ι → E) :
    pack (a + a') (b + b') = pack a b + pack a' b' := pack_ext rfl rfl

theorem row_add [Add E] (b : Bool) (u v : Field ι E) :
    row b (u + v) = row b u + row b v := rfl

theorem pack_sub [Sub E] (a a' b b' : ι → E) :
    pack (a - a') (b - b') = pack a b - pack a' b' := pack_ext rfl rfl

theorem row_sub [Sub E] (b : Bool) (u v : Field ι E) :
    row b (u - v) = row b u - row b v := rfl

theorem pack_neg [Neg E] (a b : ι → E) :
    pack (-a) (-b) = -pack a b := pack_ext rfl rfl

theorem row_neg [Neg E] (b : Bool) (u : Field ι E) :
    row b (-u) = -row b u := rfl

theorem pack_map (g : E → F) (a b : ι → E) :
    pack (fun i => g (a i)) (fun i => g (b i)) = fun i => g (pack a b i) :=
  pack_ext rfl rfl

theorem row_smul {R : Type*} [SMul R E] (b : Bool) (r : R) (u : Field ι E) :
    row b (r • u) = r • row b u := rfl

theorem row_map (b : Bool) (g : E → F) (u : Field ι E) :
    row b (fun y i => g (u y i)) = fun y i => g (row b u y i) := rfl

theorem row_congr {u v : Field ι E} (hu : u =ᶠ[𝓝 x] v) (b : Bool) :
    row b u =ᶠ[𝓝 x] row b v :=
  hu.mono fun _ hy => funext fun _ => congrFun hy _

@[simp] theorem diag_of (A C : LinearEq ι) : (of A C).diag = A := rfl

@[simp] theorem off_of (A C : LinearEq ι) : (of A C).off = C := rfl

/-- To preserve support, it suffices to check vanishing for zero germs. -/
theorem tsupport_by_germ [Zero E] [Zero F] {f : X 4 → E} {g : X 4 → F}
    (h : ∀ {x}, f =ᶠ[𝓝 x] 0 → g x = 0) : tsupport g ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra he
  exact hx (h (notMem_tsupport_iff_eventuallyEq.mp he))

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.row {u : Field ι E} (hu : CAt n u x) (b : Bool) : CAt n (row b u) x :=
  CAt.pi_iff.mpr fun i => CAt.pi_iff.mp hu (b, i)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.twinJoin {u v : X 4 → ι → E} (hu : CAt n u x) (hv : CAt n v x) :
    CAt n (join u v) x := by
  apply CAt.pi_iff.mpr
  rintro ⟨b, i⟩
  cases b
  · exact CAt.pi_iff.mp hu i
  · exact CAt.pi_iff.mp hv i

theorem act_apply (P : Twin ι) (u : Field ι E) (x : X 4) :
    P.act u x =
      pack (single P.diag (row false u) x)
        (single P.diag (row true u) x - (P.off x).acc (row false u) x) := rfl

section Single

variable {u v : X 4 → ι → E}

theorem single_congr (P : LinearEq ι) (hu : u =ᶠ[𝓝 x] v) :
    single P u x = single P v x :=
  (P x).lhs_congr hu

theorem single_congr_left {P Q : LinearEq ι} (h : P x = Q x) (u : X 4 → ι → E) :
    single P u x = single Q u x := by
  rw [single, single, h]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.single {P : LinearEq ι} (hP : CAt n P x) (hu : CAt (n + 2) u x) :
    CAt n (single P u) x :=
  (hu.pds [0, 0] le_rfl).sub (hP.acc hu)

@[simp] theorem single_zero (P : LinearEq ι) : single P (0 : X 4 → ι → E) = 0 :=
  funext fun x => (P x).lhs_zero x

theorem single_eq_zero (P : LinearEq ι) (hu : u =ᶠ[𝓝 x] 0) :
    single P u x = 0 :=
  (P x).lhs_eq_zero hu

theorem tsupport_single (P : LinearEq ι) (u : X 4 → ι → E) :
    tsupport (single P u) ⊆ tsupport u :=
  tsupport_by_germ (single_eq_zero P)

theorem single_neg (P : LinearEq ι) (u : X 4 → ι → E) (x : X 4) :
    single P (-u) x = -single P u x :=
  (P x).lhs_neg u x

theorem single_add (P : LinearEq ι) (hu : CAt 2 u x) (hv : CAt 2 v x) :
    single P (u + v) x = single P u x + single P v x :=
  (P x).lhs_add hu hv

theorem single_sub (P : LinearEq ι) (hu : CAt 2 u x) (hv : CAt 2 v x) :
    single P (u - v) x = single P u x - single P v x :=
  (P x).lhs_sub hu hv

theorem single_sum (P : LinearEq ι) {κ : Type*} {s : Finset κ} {f : κ → X 4 → ι → E}
    (hf : ∀ i ∈ s, CAt 2 (f i) x) :
    single P (∑ i ∈ s, f i) x = ∑ i ∈ s, single P (f i) x :=
  map_field_sum hf (single P) (single_add P)

theorem single_clm (P : LinearEq ι) (L : E →L[ℝ] F) (hu : CAt 2 u x) :
    single P (fun y i => L (u y i)) x = fun i => L (single P u x i) :=
  (P x).lhs_clm L hu

theorem single_smul (P : LinearEq ι) (r : R) (hu : CAt 2 u x) :
    single P (r • u) x = r • single P u x :=
  (P x).lhs_smul r hu

theorem single_re (P : LinearEq ι) {u : X 4 → ι → ℂ} (hu : CAt 2 u x) :
    single P (fun y i => Complex.re (u y i)) x = fun i => Complex.re (single P u x i) :=
  single_clm P Complex.reCLM hu

theorem single_im (P : LinearEq ι) {u : X 4 → ι → ℂ} (hu : CAt 2 u x) :
    single P (fun y i => Complex.im (u y i)) x = fun i => Complex.im (single P u x i) :=
  single_clm P Complex.imCLM hu

theorem single_ofReal (P : LinearEq ι) {u : X 4 → ι → ℝ} (hu : CAt 2 u x) :
    single P (fun y i => Complex.ofReal (u y i)) x = fun i => Complex.ofReal (single P u x i) :=
  single_clm P Complex.ofRealCLM hu

end Single

section Act

variable {u v : Field ι E}

theorem act_congr (P : Twin ι) (hu : u =ᶠ[𝓝 x] v) :
    act P u x = act P v x := by
  rw [act_apply, act_apply, single_congr _ (row_congr hu _),
    single_congr _ (row_congr hu _), Coeff.acc_congr _ (row_congr hu _)]

theorem act_congr_left {P Q : Twin ι} (h : P x = Q x) (u : Field ι E) :
    act P u x = act Q u x := by
  simp only [act_apply, single, diag, off, h]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.act {P : Twin ι} (hP : CAt n P x) (hu : CAt (n + 2) u x) :
    CAt n (act P u) x :=
  (CAt.single hP.fst (hu.row false)).twinJoin
    ((CAt.single hP.fst (hu.row true)).sub (CAt.acc hP.snd (hu.row false)))

@[simp] theorem act_zero (P : Twin ι) : act P (0 : Field ι E) = 0 := by
  funext x
  simp [act_apply]

theorem act_eq_zero (P : Twin ι) (hu : u =ᶠ[𝓝 x] 0) :
    act P u x = 0 := by
  rw [act_congr P hu, act_zero, Pi.zero_apply]

theorem tsupport_act (P : Twin ι) (u : Field ι E) :
    tsupport (act P u) ⊆ tsupport u :=
  tsupport_by_germ (act_eq_zero P)

theorem act_neg (P : Twin ι) (u : Field ι E) (x : X 4) :
    act P (-u) x = -act P u x := by
  simp only [act_apply, row_neg, single_neg, Coeff.acc_neg, ← neg_sub', pack_neg]

theorem act_add (P : Twin ι) (hu : CAt 2 u x) (hv : CAt 2 v x) :
    act P (u + v) x = act P u x + act P v x := by
  simp only [act_apply, row_add, single_add _ (hu.row _) (hv.row _),
    Coeff.acc_add _ (hu.row _) (hv.row _)]
  rw [← pack_add, sub_add_sub_comm]

theorem act_sub (P : Twin ι) (hu : CAt 2 u x) (hv : CAt 2 v x) :
    act P (u - v) x = act P u x - act P v x := by
  simp only [sub_eq_add_neg, ← act_neg]
  exact act_add P hu hv.neg

theorem act_sum (P : Twin ι) {κ : Type*} {s : Finset κ} {f : κ → Field ι E}
    (hf : ∀ i ∈ s, CAt 2 (f i) x) :
    act P (∑ i ∈ s, f i) x = ∑ i ∈ s, act P (f i) x :=
  map_field_sum hf (act P) (act_add P)

theorem act_clm (P : Twin ι) (L : E →L[ℝ] F) (hu : CAt 2 u x) :
    act P (fun y i => L (u y i)) x = fun i => L (act P u x i) := by
  rw [act_apply, act_apply, row_map, row_map, single_clm _ L (hu.row _),
     single_clm _ L (hu.row _), Coeff.acc_clm _ L (hu.row _), ← pack_map]
  apply congrArg
  funext i
  exact (map_sub L _ _).symm

theorem act_smul (P : Twin ι) (r : R) (hu : CAt 2 u x) :
    act P (r • u) x = r • act P u x :=
  act_clm P (ContinuousLinearMap.lsmul ℝ R r) hu

theorem act_re (P : Twin ι) {u : Field ι ℂ} (hu : CAt 2 u x) :
    act P (fun y i => Complex.re (u y i)) x = fun i => Complex.re (act P u x i) :=
  act_clm P Complex.reCLM hu

theorem act_im (P : Twin ι) {u : Field ι ℂ} (hu : CAt 2 u x) :
    act P (fun y i => Complex.im (u y i)) x = fun i => Complex.im (act P u x i) :=
  act_clm P Complex.imCLM hu

theorem act_ofReal (P : Twin ι) {u : Field ι ℝ} (hu : CAt 2 u x) :
    act P (fun y i => Complex.ofReal (u y i)) x = fun i => Complex.ofReal (act P u x i) :=
  act_clm P Complex.ofRealCLM hu

end Act

section Comm

variable {u v : Field ι E} {χ ψ : X 4 → ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.twinComm {P : Twin ι} (hP : CAt n P x) (hχ : CAt (n + 2) χ x)
    (hu : CAt (n + 2) u x) : CAt n (P.comm χ u) x :=
  (hP.act (hχ.smul hu)).sub ((hχ.lower le_self_add).smul (hP.act hu))

theorem comm_eq_zero (P : Twin ι) (χ : X 4 → ℝ) (hu : u =ᶠ[𝓝 x] 0) : P.comm χ u x = 0 := by
  rw [comm, P.act_eq_zero hu, smul_zero, sub_zero]
  refine P.act_eq_zero (hu.mono fun y hy => ?_)
  change χ y • u y = 0
  rw [hy, Pi.zero_apply, smul_zero]

theorem comm_eq_zero_of_const (P : Twin ι) {c : ℝ} (hχ : χ =ᶠ[𝓝 x] fun _ => c)
    (hu : CAt 2 u x) : P.comm χ u x = 0 := by
  rw [comm, hχ.eq_of_nhds, ← P.act_smul c hu, sub_eq_zero]
  exact P.act_congr (hχ.mono fun _ h => congrArg (· • _) h)

theorem tsupport_comm (P : Twin ι) (χ : X 4 → ℝ) (u : Field ι E) :
    tsupport (P.comm χ u) ⊆ tsupport u :=
  tsupport_by_germ (comm_eq_zero P χ)

theorem notMem_tsupport_comm (P : Twin ι) {c : ℝ} (hχ : χ =ᶠ[𝓝 x] fun _ => c)
    (hu : CAt 2 u x) : x ∉ tsupport (P.comm χ u) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [hχ.eventually_nhds, hu.ev (by decide)] with y hχ hu
  exact P.comm_eq_zero_of_const hχ hu

theorem comm_congr (P : Twin ι) (hχ : χ =ᶠ[𝓝 x] ψ) (hu : u =ᶠ[𝓝 x] v) :
    P.comm χ u x = P.comm ψ v x := by
  rw [comm, comm, hχ.eq_of_nhds, P.act_congr hu]
  exact congrArg (· - _) (P.act_congr (hχ.smul hu))

theorem comm_add (P : Twin ι) (hχ : CAt 2 χ x) (hu : CAt 2 u x) (hv : CAt 2 v x) :
    P.comm χ (u + v) x = P.comm χ u x + P.comm χ v x := by
  rw [comm, comm, comm, P.act_add hu hv, smul_add, sub_add_sub_comm,
    ← P.act_add (hχ.fun_smul hu) (hχ.fun_smul hv)]
  exact congrArg (fun z => P.act z x - _) (funext fun _ => smul_add ..)

theorem comm_clm (P : Twin ι) (L : E →L[ℝ] F) (hχ : CAt 2 χ x) (hu : CAt 2 u x) :
    P.comm χ (fun y i => L (u y i)) x = fun i => L (P.comm χ u x i) := by
  have e : (fun y => χ y • fun i => L (u y i)) = fun y i => L ((χ y • u y) i) :=
    funext fun _ => funext fun _ => (map_smul L _ _).symm
  rw [comm, comm, e, P.act_clm L (hχ.fun_smul hu), P.act_clm L hu]
  funext i
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, Pi.smul_apply, Pi.smul_apply, map_smul]

end Comm
end Fourth.Twin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
