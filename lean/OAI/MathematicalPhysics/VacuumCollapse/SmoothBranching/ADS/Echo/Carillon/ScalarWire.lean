module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon.ScalarKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.D2
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Wall

/-!
# Transport of constraints through the scalar propagator

Scalar weak sine relations with wall sources form a linear relation.
Extend such relations to vector fields by testing with linear forms.
Lightweight algebra API shared by real and zoom calculus. Also some
kinematic helpers for using the Dirac jet identities.

Then derive the transport of a first-order constant-coefficient
constraint on the doubled source to one on the solution.

Finally produce the chiral operator `Echo.ChimeTheory` on the real
cylinder in the mirror class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section

open MeasureTheory Set Filter
open scoped Topology ContDiff Real ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open Matrix WCart
sb_fix_matrix

/-! ## Wires -/

structure Wire (F X Y : Type) [Field F] where
  side : Set X
  rel : (Bool → X → F) → (Bool → X → F) → (Y → F) → Prop
  zero : rel 0 0 0
  add {a u z b v w} : rel a u z → rel b v w → rel (a+b) (u+v) (z+w)
  smul {b v w} : rel b v w → ∀ c : F, rel (c • b) (c • v) (c • w)
  detect {b v w} : rel b v w → (∀ i, EqOn (b i) 0 side) → w = 0 → ∀ i, EqOn (v i) 0 side

section
variable {F X Y M N : Type} [Field F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

lemma dual_ext {x y : M} (h : ∀ L : M →ₗ[F] F, L x = L y) : x = y := by
  let b := Module.Free.chooseBasis F M
  apply b.repr.injective
  ext i
  exact h (b.coord i)

namespace Wire

variable {R : Wire F X Y}
  {b v : Bool → X → M} {w : Y → M}

/-- Relation tensorized to a vector space by testing all linear forms. -/
def Signal (R : Wire F X Y) (b v : Bool → X → M) (w : Y → M) : Prop :=
  ∀ L : M →ₗ[F] F, R.rel (fun i => L ∘ b i) (fun i => L ∘ v i) (L ∘ w)

lemma Signal.zero : R.Signal (M := M) 0 0 0 := by
  intro L
  simp [Function.comp_def]; exact R.zero

lemma Signal.map (h : R.Signal b v w) (L : M →ₗ[F] N) :
    R.Signal (fun i => L ∘ b i) (fun i => L ∘ v i) (L ∘ w) :=
  fun J => h (J.comp L)

lemma Signal.rel_zero (h : R.Signal b v 0) (L : M →ₗ[F] F) :
    R.rel (fun i => L ∘ b i) (fun i => L ∘ v i) 0 := by
  have e : L ∘ (0 : Y → M) = 0 := funext fun _ => map_zero _
  rw [← e]; exact h L

/-- Transport a linear constraint. -/
lemma Signal.transport (h : R.Signal b v w) (L : M →ₗ[F] N)
    (hb : ∀ i x, x ∈ R.side → L (b i x) = 0)
    (hw : ∀ y, L (w y) = 0) (i x) (hx : x ∈ R.side) : L (v i x) = 0 := by
  refine dual_ext (F := F) (fun J => ?_)
  rw [map_zero]
  exact R.detect (h (J.comp L)) (fun i x hx => by simp [hb i x hx])
    (funext fun y => by simp [hw y]) i hx

lemma signal {a u z} (h : R.rel a u z) : R.Signal a u z := by
  intro L
  have e x : L x = L 1 * x := by rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  let c := L 1
  have g x : L x = c * x := e x
  simp only [Function.comp_def, g]
  exact R.smul h c

lemma Signal.add {a u z} (h : R.Signal b v w) (h' : R.Signal a u z) :
    R.Signal (fun i x => b i x + a i x) (fun i x => v i x + u i x) (fun y => w y + z y) := by
  intro L
  simp only [Function.comp_def, map_add]
  exact R.add (h L) (h' L)

lemma Signal.prod {a : Bool → X → N} {u z} (h : R.Signal b v w) (h' : R.Signal a u z) :
    R.Signal (fun i x => (b i x, a i x)) (fun i x => (v i x, u i x)) (fun y => (w y, z y)) := by
  have k := (h.map (LinearMap.inl F M N)).add (h'.map (LinearMap.inr F M N))
  simp only [Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add] at k
  exact k

lemma Signal.sum {ι : Type} {b v : ι → Bool → X → M} {w : ι → Y → M}
    (h : ∀ i, R.Signal (b i) (v i) (w i)) (s : Finset ι) :
    R.Signal (fun j x => ∑ i ∈ s, b i j x) (fun j x => ∑ i ∈ s, v i j x)
      (fun y => ∑ i ∈ s, w i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Signal.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Signal.pi {ι : Type} [Fintype ι] {b v : Bool → X → ι → M} {w : Y → ι → M}
    (h : ∀ i, R.Signal (fun j x => b j x i) (fun j x => v j x i) (fun y => w y i)) :
    R.Signal b v w := by
  classical
  have k := Signal.sum (fun i => (h i).map (LinearMap.single F (fun _ => M) i)) Finset.univ
  simp only [Function.comp_apply, LinearMap.single_apply, Finset.univ_sum_single] at k
  exact k

lemma signal_mat {b v : Bool → X → M3 F}
    (h : ∀ i j, R.rel (fun k x => b k x i j) (fun k x => v k x i j) 0) :
    R.Signal b v 0 :=
  Signal.pi (b := fun k x i j => b k x i j) (v := fun k x i j => v k x i j) (w := 0)
    (fun i => .pi (fun j => signal (h i j)))

lemma signal_rhs {b v : Bool → X → RHS F}
    (hm : ∀ i j, R.rel (fun k x => (b k x).1 i j) (fun k x => (v k x).1 i j) 0)
    (hn : ∀ i, R.rel (fun k x => (b k x).2 i) (fun k x => (v k x).2 i) 0) :
    R.Signal b v 0 :=
  (signal_mat (b := fun k x => (b k x).1) (v := fun k x => (v k x).1) hm).prod
    (Signal.pi (b := fun k x => (b k x).2) (v := fun k x => (v k x).2) (w := 0)
      (fun i => signal (hn i)))

end Wire

lemma map_wave (L : M →ₗ[F] N) (χ : F) (v d dd) :
    L (D2.wave χ v d dd) =
      D2.wave χ (L v) (L ∘ d) (fun i => L ∘ dd i) := by simp [D2.wave]

end

/-! ## Linear algebra helpers -/

abbrev Round (M : Type) := M × (Fin 4 → M)

section
open D2
variable {F : Type} [Field F]

def flaw : M3 F →ₗ[F] M3 F × F where
  toFun C := (Cᵀ - C, C.trace)
  map_add' _ _ := Prod.ext (by dsimp; rw [transpose_add]; abel) (by simp)
  map_smul' _ _ := Prod.ext (by simp [smul_sub]) (by simp)

lemma flaw_eq (C : M3 F) : flaw C = 0 ↔ Stf C := by
  simp [flaw, Prod.ext_iff, sub_eq_zero, Stf]

def compatL (χ : F) : Round (RHS F) →ₗ[F] V3 F where
  toFun p := compat χ p.1 p.2
  map_add' _ _ := by
    simp only [compat_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, div_add, B_add]
    module
  map_smul' _ _ := by
    simp only [compat_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      div_smul, B_smul, RingHom.id_apply]
    module

def backL (χ : F) : Round (RHS F) →ₗ[F] M3 F where
  toFun p := back χ p.1 p.2
  map_add' _ _ := by
    simp only [back, Prod.fst_add, Prod.snd_add, Pi.add_apply, A_add, G_add]
    module
  map_smul' _ _ := by
    simp only [back, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, A_smul, G_smul,
      RingHom.id_apply]
    module

def diracL (χ : F) : Round (M3 F) →ₗ[F] RHS F where
  toFun p := dirac χ p.1 p.2
  map_add' _ _ := by
    simp only [dirac_eq, Prod.fst_add, Prod.snd_add, Function.comp_def, Pi.add_apply,
      A_add, div_add]
    exact Prod.ext (by simp only [Prod.fst_add]; module) rfl
  map_smul' _ _ := by
    simp only [dirac_eq, Prod.smul_fst, Prod.smul_snd, Function.comp_def, Pi.smul_apply,
      A_smul, div_smul, RingHom.id_apply]
    exact Prod.ext (by simp only [Prod.smul_fst]; module) rfl

def pullCL (O : M3 F) : M3 F →ₗ[F] M3 F where
  toFun := pullC O
  map_add' _ _ := by simp [pullC, mul_add, add_mul]
  map_smul' _ _ := by simp [pullC]

def pullBL (O : M3 F) : RHS F →ₗ[F] RHS F where
  toFun := pullB O
  map_add' b c := Prod.ext ((pullCL O).map_add b.1 c.1) (mulVec_add _ b.2 c.2)
  map_smul' r b := Prod.ext ((pullCL O).map_smul r b.1) (by simp [pullB, mulVec_smul])

lemma pullC_cancel {O O' : M3 F} (h : O' * O = 1) (C) :
    pullC O (pullC O' C) = C := by
  unfold pullC
  rw [mul_assoc, mul_assoc, h, mul_one, ← mul_assoc, ← transpose_mul, h,
    transpose_one, one_mul]

lemma pullB_cancel {O O' : M3 F} (h : O' * O = 1) (b) :
    pullB O (pullB O' b) = b :=
  Prod.ext (pullC_cancel h b.1) (by simp [pullB, ← transpose_mul, h])

def injectFlux (n : V3 F) : RHS F →ₗ[F] Round (RHS F) where
  toFun b := (0, fun μ => vecT 0 n μ • b)
  map_add' _ _ := Prod.ext (zero_add _).symm (funext (fun _ => smul_add ..))
  map_smul' _ _ := Prod.ext (smul_zero _).symm (funext (fun _ => smul_comm ..))

lemma compat_flux (χ : F) (n b) : compatL χ (injectFlux n b) = compatSym χ n b := by
  refine congrArg (compat χ 0) (funext (fun μ => ?_))
  change vecT 0 n μ • b = Fin.cases 0 _ μ
  cases μ using Fin.cases <;> simp [vecT_succ]

lemma compat_flux_jump {χ : F} {n b b'} (h : FluxMatch χ n b b') :
    compatL χ (injectFlux n (b - pullB (refM n) b')) = 0 := by
  rw [map_sub, map_sub, compat_flux, compat_flux]
  exact sub_eq_zero.mpr h

lemma dirac_back_compat [CharZero F] {χ : F} (hχ : χ ^ 2 = -1)
    {b : RHS F} {db ddb}
    (h : Stf b.1) (h1 : ∀ i, Stf (db i : RHS F).1)
    (h2 : ∀ i j, Stf (ddb i j : RHS F).1) (hj : Jet db ddb)
    (hq : compat χ b db = 0) (hdq : ∀ i, compat χ (db i) (ddb i) = 0) :
    dirac χ (back χ b db) (fun i => back χ (db i) (ddb i)) = wave χ b db ddb := by
  rw [← dirac_back hχ h h1 h2 hj, hq, funext hdq, co]
  simp only [Function.comp_def, G_zero, B_zero, smul_zero, add_zero]
  exact (add_zero _).symm

private lemma eps_cycle (i k : Fin 3) : eps3 (fstC i) (sndC i) k = if k = i then 1 else 0 := by
  fin_cases i <;> fin_cases k
  all_goals
    first
    | change (1:ℝ)*1 - 0*0 = 1
    | change (0:ℝ)*0 - 1*0 = 0
    | change (0:ℝ)*0 - 0*1 = 0
    norm_num

lemma jet_of_bracket {M : Type} [AddCommGroup M] [Module F M] (c : ℝ →+* F)
    {d : Fin 4 → M} {dd : Fin 4 → Fin 4 → M}
    (h : ∀ i j, dd i j - dd j i = ∑ k, c (bracketE i j k) • d k) : Jet d dd where
  space := by
    intro i
    dsimp only
    rw [h, Finset.sum_eq_single (i.succ)]
    · have e : bracketE (fstC i).succ (sndC i).succ i.succ = -2 := by
        rw [bracketE_succ, eps_cycle, ite_eq_left rfl, mul_one]
      rw [e, map_neg, map_ofNat, neg_smul, two_smul]
    · intro k _ hik
      have e : bracketE (fstC i).succ (sndC i).succ k = 0 := by
        cases k using Fin.cases with
        | zero => rfl
        | succ k => rw [bracketE_succ, eps_cycle, ite_eq_right (ne_of_apply_ne _ hik), mul_zero]
      rw [e, map_zero, zero_smul]
    · simp
  time i := by rw [← sub_eq_zero, h]; simp [bracketE]

end

/-! ## Real vector fields -/

def wire (τ : Tap) : Wire ℂ ESU BCyl where
  side := ESU.half
  rel := Rel τ
  zero := Rel.zero _
  add := Rel.add
  smul := Rel.smul
  detect := Rel.detect

abbrev Choir (M : Type) := Bool → ESU → M

section
variable {M N : Type}
  [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N]

def readJet (f : ESU → M) (x : ESU) : Round M := (f x, TT.jet f x)
def second (f : ESU → M) (x : ESU) (μ ν) := Ederiv μ (Ederiv ν f) x
def square (f : ESU → M) (x : ESU) :=
  D2.wave Complex.I (f x) (TT.jet f x) (second f x)

structure Concert (τ : Tap) (b v : Choir M) : Prop where
  src : ∀ i, Cm ESU ∞ (b i)
  recv : ∀ i, Cm ESU ∞ (v i)
  signal : (wire τ).Signal b v 0

variable {τ : Tap} {b v : Choir M}

lemma cm_read {f : ESU → M} (hf : Cm ESU ∞ f) : Cm ESU ∞ (readJet f) :=
  hf.prodMk (cm_pi.mpr (fun μ => hf.Ederiv μ))

lemma second_jet {f : ESU → M} (hf : Cm ESU ∞ f) (x) : D2.Jet (TT.jet f x) (second f x) :=
  jet_of_bracket (RingHom.id ℝ) (Ederiv_bracket ((hf x).of_le (by decide)))

variable {ι : Type} {n : ℕ} {F : ι → ESU → M}

lemma nice_read (hf : Nice ESU (n+1) F univ) : Nice ESU n (fun i => readJet (F i)) univ :=
  (hf.of_le (Nat.le_succ _)).prodMk (.pi nat_le_infty (fun μ => hf.Ederiv μ))

variable {f : ESU → M}

lemma read_d (hf : Cm ESU ∞ f) (μ x) :
    Ederiv μ (readJet f) x = (TT.jet f x μ, second f x μ) := by
  have hs : Cm ESU ∞ (TT.jet f) := cm_pi.mpr hf.Ederiv
  have ho := (hs x).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  exact (frD_prodMk _ ((hf x).of_le (by simp)) ho μ).trans (Prod.ext rfl
    (funext fun ν => (frD_apply _ ho ν μ).symm))

variable [FiniteDimensional ℂ M]

def restrict (L : M →ₗ[ℂ] N) : M →L[ℝ] N :=
  L.toContinuousLinearMap.restrictScalars ℝ

lemma nice_linear (hf : Nice ESU n F univ) (L : M →ₗ[ℂ] N) :
    Nice ESU n (fun i x => L (F i x)) univ :=
  hf.clm (restrict L)

lemma cm_linear (hf : Cm ESU ∞ f) (L : M →ₗ[ℂ] N) : Cm ESU ∞ (L ∘ f) :=
  hf.postcomp (restrict L).contDiff

lemma linear_d (hf : Cm ESU ∞ f) (L : M →ₗ[ℂ] N) (μ) :
    Ederiv μ (L ∘ f) = L ∘ Ederiv μ f :=
  funext (fun x => frD_clm _ ((hf x).of_le (by simp)) (restrict L) μ)

lemma linear_d_vanish (hf : Cm ESU ∞ f) (L : M →ₗ[ℂ] N)
    (h : ∀ x ∈ ESU.half, L (f x) = 0) (μ x) (hx : x ∈ ESU.half) :
    L (Ederiv μ f x) = 0 := by
  rw [← Function.comp_apply (f := L), ← linear_d hf]
  rw [Ederiv_congr ((cm_linear hf L).of_le (by simp)) (cm_const (y := 0))
    (fun _ hx => h _ hx) μ hx]
  exact frD_const ..

lemma linear_square (hf : Cm ESU ∞ f) (L : M →ₗ[ℂ] N) (x) :
    L (square f x) = square (L ∘ f) x := by
  unfold square
  rw [map_wave]
  refine congrArg₂ (D2.wave Complex.I (L (f x))) (funext (fun μ => ?_)) (funext (fun μ => funext (fun ν => ?_)))
  · exact (congrFun (linear_d hf L μ) x).symm
  · simp only [Function.comp_apply, second]
    rw [ linear_d hf, linear_d (hf.Ederiv _)]
    rfl

lemma concert_scalar (h : Concert τ b v) (L : M →ₗ[ℂ] ℂ) :
    Tone (fun i => L ∘ b i) ∧ Tone (fun i => L ∘ v i) ∧
      Weak τ (fun i => L ∘ b i) (fun i => L ∘ v i) :=
  ⟨fun i => cm_linear (h.src i) _, fun i => cm_linear (h.recv i) _, h.signal.rel_zero L⟩

end

lemma square_box {b : Score} (hb : Tone b) (i x) : square (b i) x = box b i x := by
  have hs := hb.once i x
  have hc : CmAt ESU 1 (fun y => (2*Complex.I) • b i y) x :=
    cmAt_const.mul hs
  have h : D 0 (d b) i x = second (b i) x 0 0 + (2*Complex.I) • TT.jet (b i) x 0 :=
    (frD_add _ ((hb.D 0).once i x) hc 0).trans (congrArg (_ + ·) (frD_const_smul _ hs _ 0))
  rw [box, d, Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, h]
  simp only [square, D2.wave, Finset.sum_apply, d, Pi.add_apply, Pi.smul_apply, D, TT.jet,
    second, smul_eq_mul]
  linear_combination -4 * b i x * Complex.I_sq

def wallJet {M : Type} [AddCommGroup M] [Module ℝ M] (b : Choir M) (p : BCyl) : Round M :=
  (0, fun μ => vecT 0 p.2.val μ •
    (b false (BCyl.embed p) - b true (ESU.opposite (BCyl.embed p))))

variable [Gate] [HalfTheory]

lemma Weak.sewing {τ} {b v : Score} (h : Weak τ b v) (hb : Tone b) (hv : Tone v) :
    Sewing v :=
  ⟨(sewing_ring hb τ).val.congr (fun i => (h.agree i).symm),
    fun μ => ((sewing_ring hb τ).der μ).congr (fun i =>
      Ederiv_congr (hv.once i) ((tone_ring hb τ).once i) (h.agree i).symm μ)⟩

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {τ : Tap} {b v : Choir M}

lemma Concert.jet (h : Concert τ b v) :
    (wire τ).Signal (fun i => readJet (b i)) (fun i => readJet (v i)) (wallJet b) := by
  have hμ (μ) : (wire τ).Signal (fun i => Ederiv μ (b i)) (fun i => Ederiv μ (v i))
      (fun p => (wallJet b p).2 μ) := by
    intro L
    obtain ⟨hb,hv,hw⟩ := concert_scalar h L
    have he : (L ∘ (fun p => (wallJet b p).2 μ)) = jump (fun i => L ∘ b i) μ := by
      funext p
      simp only [Function.comp_apply, wallJet, jump]
      rw [LinearMap.map_smul_of_tower, map_sub]
    rw [he]
    simp only [← linear_d (h.src _), ← linear_d (h.recv _)]
    exact hw.jet hb hv (hw.sewing hb hv).val μ
  exact h.signal.prod (.pi hμ)

lemma Concert.seam (h : Concert τ b v) (x) (hx : ESU.z x = 0) :
    readJet (v false) x = readJet (v true) (ESU.opposite x) := by
  refine Prod.ext (dual_ext (F := ℂ) (fun L => ?_))
    (funext fun μ => dual_ext (F := ℂ) (fun L => ?_))
  · obtain ⟨hb,hv,hw⟩ := concert_scalar h L
    exact (hw.sewing hb hv).val x hx
  · obtain ⟨hb,hv,hw⟩ := concert_scalar h L
    have e := (hw.sewing hb hv).der μ x hx
    simp only [D, linear_d (h.recv _)] at e
    exact e

lemma Concert.equation (h : Concert .long b v) (i x) (hx : x ∈ ESU.half) :
    square (v i) x = (2*π)⁻¹ • (b i x - b i (ESU.shift (-(2*π)) x)) := by
  refine dual_ext (F := ℂ) (fun L => ?_)
  rw [linear_square (h.recv i), LinearMap.map_smul_of_tower, map_sub]
  obtain ⟨hb,hv,hw⟩ := concert_scalar h L
  have e := (square_box hv i x).trans ((hw.equation hb hv (hw.sewing hb hv) i) hx)
  refine e.trans ?_
  rw [← Complex.coe_smul]
  push_cast
  rfl

/-- Compatible data in common chirality. The flux condition
is stated directly on the wall jet representing the jump. -/
structure Compatible (b : Choir (RHS ℂ)) : Prop where
  stf : ∀ i x, x ∈ ESU.half → Stf (b i x).1
  eq : ∀ i x, x ∈ ESU.half → TT.q Complex.I (b i) x = 0
  flux : ∀ p, compatL Complex.I (wallJet b p) = 0

def answer (f : ESU → RHS ℂ) : ESU → M3 ℂ :=
  (backL Complex.I) ∘ readJet f

lemma Concert.solve {b v : Choir (RHS ℂ)} (h : Concert .long b v) (hg : Compatible b)
    (i x) (hx : x ∈ ESU.half) :
    Stf (answer (v i) x) ∧
    TT.d Complex.I (answer (v i)) x = Chime.difference (b i) x := by
  let J := flaw.comp (LinearMap.fst ℂ (M3 ℂ) (V3 ℂ))
  have hf := h.recv i
  have hz := h.signal.transport J (fun j y hy => (flaw_eq _).mpr (hg.stf j y hy))
    (fun _ => map_zero _) i
  have hd := linear_d_vanish hf J hz
  have h0 := (flaw_eq _).mp (hz _ hx)
  have h1 μ := (flaw_eq _).mp (hd μ _ hx)
  have h2 (μ ν) : Stf (second (v i) x μ ν).1 :=
    (flaw_eq _).mp (linear_d_vanish (hf.Ederiv ν) J (hd ν) μ _ hx)
  refine ⟨D2.back_stf _ h0 h1, ?_⟩
  have hq := h.jet.transport (compatL Complex.I) hg.eq hg.flux i
  have hdq μ := linear_d_vanish (cm_read hf) (compatL Complex.I) hq μ x hx
  simp only [read_d hf] at hdq
  have e := dirac_back_compat Complex.I_sq h0 h1 h2 (second_jet hf x) (hq x hx) hdq
  have he : TT.jet (answer (v i)) x = fun μ =>
      D2.back Complex.I (TT.jet (v i) x μ) (second (v i) x μ) := by
    funext μ
    rw [TT.jet, answer, linear_d (cm_read hf), Function.comp_apply, read_d hf]; rfl
  rw [TT.d, he]
  exact e.trans (h.equation i x hx)

end

/-! ## Real chiral solver -/

open scoped Real ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open Matrix WCart Chime Set
sb_fix_matrix

abbrev Pair := Choir (RHS ℂ)
abbrev Part := ESU → M3 ℂ

/-- Negative chirality input to the common chirality on
the antipodal hemisphere. -/
def echoIn (b : Input) : Input := TT.flipB b ∘ ESU.opposite

def voices (bp bm : Input) : Pair
  | false => bp
  | true => echoIn bm

def echoOut (f : Part) : Part := TT.flip (f ∘ ESU.opposite)

def resonate (b : Pair) : Pair :=
  fun i x => (.of (fun j k => ringOut .long (fun l y => (b l y).1 j k) i x),
    fun j => ringOut .long (fun l y => (b l y).2 j) i x)

def chord (b : Pair) (i : Bool) : Part := answer (resonate b i)

def duo (cp cn : Part) : Output :=
  fun x => both Complex.I (cp x) (echoOut cn x)

def play (bp bm : Input) : Output :=
  let c := chord (voices bp bm)
  duo (c false) (c true)

/-! ### Boundedness -/

variable {ι : Type} {n : ℕ}
local notation "N" n:arg f:arg => Nice ESU n f univ

lemma niceO : N n (fun (_ : ι) x => TT.flipO x.2) :=
  Cm.jetBound (fun x => (TT.hasJet_flipO x).smooth) nat_le_infty

lemma nice_flip {f : ι → Part} (hf : N n f) : N n (fun i => TT.flip (f i)) :=
  ((niceO.clm TT.transposeL).bilin
    (hf.comp_cd ESU.cd_mirror (mapsTo_univ ..)) TT.matB).bilin niceO TT.matB

lemma nice_echoIn {b : ι → Input} (hb : N n b) : N n (fun i => echoIn (b i)) := by
  have h : N n (fun i => TT.flipB (b i)) := (nice_flip hb.fst).prodMk
    ((niceO.clm TT.transposeL).bilin (hb.snd.comp_cd ESU.cd_mirror (mapsTo_univ ..))
      (TT.blin (mulVecBilin ..)))
  exact h.comp_cd ESU.cd_opposite (mapsTo_univ ..)

lemma nice_echoOut {f : ι → Part} (hf : N n f) : N n (fun i => echoOut (f i)) :=
  nice_flip (hf.comp_cd ESU.cd_opposite (mapsTo_univ ..))

lemma nice_voices {bp bm : ι → Input} (hp : N n bp) (hm : N n bm) (j) :
    N n (fun i => voices (bp i) (bm i) j) := by
  cases j
  · exact hp
  · exact nice_echoIn hm

lemma nice_duo {cp cn : ι → Part} (hp : N n cp) (hn : N n cn) :
    N n (fun i => duo (cp i) (cn i)) :=
  (hp.prodMk (nice_echoOut hn)).clm ((TT.bothL Complex.I).restrictScalars ℝ)

lemma cm_echoIn {b : Input} (hb : Cm ESU ∞ b) : Cm ESU ∞ (echoIn b) :=
  fun x => (nice_echoIn (n := 0) (hb.jetBound nat_le_infty)).cmAt () x trivial

lemma cm_voices {bp bm : Input} (hp : Cm ESU ∞ bp) (hm : Cm ESU ∞ bm) (i) :
    Cm ESU ∞ (voices bp bm i) := by
  cases i
  · exact hp
  · exact cm_echoIn hm

noncomputable def entry (j k : Fin 3) : RHS ℂ →ₗ[ℂ] ℂ where
  toFun x := x.1 j k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def cell (j : Fin 3) : RHS ℂ →ₗ[ℂ] ℂ where
  toFun x := x.2 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable [Gate] [HalfTheory]

lemma nice_resonate {b : ι → Pair} (hb : ∀ j, N (3*n+5) (fun i => b i j)) (j) :
    N n (fun i => resonate (b i) j) :=
  (JetBound.matrix nat_le_infty
    (fun k l => nice_ring (fun w => (hb w).fst.matrix_elem k l) .long j)).prodMk
      (.pi nat_le_infty (fun k => nice_ring (fun w => (hb w).snd.apply k) .long j))

lemma nice_chord {b : ι → Pair} (hb : ∀ j, N (3*(n+1)+5) (fun i => b i j)) (j) :
    N n (fun i => chord (b i) j) :=
  nice_linear (nice_read (nice_resonate hb j)) _

lemma nice_play {bp bm : ι → Input} (hp : N (4*n+100) bp) (hm : N (4*n+100) bm) :
    N n (fun i => play (bp i) (bm i)) := by
  have h := nice_chord (n := n)
    (nice_voices (hp.of_le (by omega)) (hm.of_le (by omega)))
  exact nice_duo (h _) (h _)

lemma concert_resonate {b : Pair} (hb : ∀ i, Cm ESU ∞ (b i)) :
    Concert .long b (resonate b) where
  src := hb
  recv i x :=
    (nice_resonate (n := 0) (fun j => (hb j).jetBound nat_le_infty) i).cmAt () x trivial
  signal :=
    Wire.signal_rhs (fun k l => weak_ring (fun i => cm_linear (hb i) (entry k l)) _)
      (fun k => weak_ring (fun i => (hb i).snd.apply k) _)

end

/-! ### Linearity and translation in time -/

def Silent {E : Type} [AddCommGroup E] [Module ℂ E]
    (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) (f : ι → ESU → E) :=
  ∀ x, ∑ i ∈ s, c i • f i (ESU.shift (t i) x) = 0

variable {s : Finset ι} {t : ι → ℝ} {c : ι → ℂ}

section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℂ E] [Module ℂ F]
    {f : ι → ESU → E} {g : ι → ESU → F}

lemma Silent.atPoint (hf : Silent s t c f) (x) (L : E →ₗ[ℂ] F) :
    ∑ i ∈ s, c i • L (f i (ESU.shift (t i) x)) = 0 := by
  simp only [← map_smul L, ← map_sum, hf x, map_zero]

lemma Silent.map (hf : Silent s t c f) (L : E →ₗ[ℂ] F) :
    Silent s t c (fun i => L ∘ f i) :=
  fun x => hf.atPoint x L

lemma Silent.prod (hf : Silent s t c f) (hg : Silent s t c g) :
    Silent s t c (fun i x => (f i x, g i x)) := by
  intro x
  exact Prod.ext (by simp [Prod.fst_sum, hf x]) (by simp [Prod.snd_sum, hg x])

end

lemma silent_echoIn {b : ι → Input} (hz : Silent s t c b) :
    Silent s t c (fun i => echoIn (b i)) :=
  fun x => hz.atPoint (ESU.mirror (ESU.opposite x)) (pullBL (TT.flipO (ESU.opposite x).2))

lemma silent_echoOut {f : ι → Part} (hz : Silent s t c f) :
    Silent s t c (fun i => echoOut (f i)) :=
  fun x => hz.atPoint (ESU.opposite (ESU.mirror x)) (pullCL (TT.flipO x.2))

lemma silent_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ι → ESU → E} (hz : Silent s t c f) (hf : ∀ i, Cm ESU ∞ (f i)) :
    Silent s t c (fun i => readJet (f i)) := by
  refine hz.prod (fun x => ?_)
  have h (i) : CmAt ESU 1 (fun y => f i (ESU.shift (t i) y)) x :=
    ((hf i).of_le (by simp)).comp (ESU.cd_shift _) x
  funext μ
  have e := frD_sum ESU.frame (fun i (_ : i ∈ s) => (cmAt_const (y := c i)).smul (h i)) μ
  rw [funext hz, frD_const] at e
  rw [Finset.sum_apply]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans e.symm
  rw [frD_const_smul _ (h i), ← Ederiv, Ederiv_shift]
  rfl

lemma ring_zero (τ) : ringOut τ 0 = 0 := by
  rw [Weak.accept (Rel.zero τ)]
  exact funext (fun _ => halfExt_zero)

section
variable [Gate] [HalfTheory]

lemma silent_ring {b : ι → Score} (hb : ∀ i, Tone (b i))
    (hz : ∀ j, Silent s t c (fun i => b i j)) (τ j) :
    Silent s t c (fun i => ringOut τ (b i) j) := by
  let f i := c i • shift (t i) (b i)
  let g i := c i • shift (t i) (ringOut τ (b i))
  have sum (r : Finset ι) : Tone (∑ i ∈ r, f i) ∧
      ringOut τ (∑ i ∈ r, f i) = ∑ i ∈ r, g i := by
    classical
    induction r using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact ⟨fun _ => cm_const, ring_zero τ⟩
    | @insert i r hi ih =>
      have hf := (hb i).time_shift (t i)
      have hh : Tone (f i) := fun _ => cm_const.mul (hf _)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ring_add hh ih.1, ih.2]
      refine ⟨fun _ => (hh _).add (ih.1 _), congrArg (· + _) ?_⟩
      exact (ring_smul hf ..).trans (congrArg _ (ring_shift (hb i) ..))
  have hz' : ∑ i ∈ s, f i = 0 := by
    funext k y; rw [Finset.sum_apply, Finset.sum_apply]; exact hz k y
  intro x
  have e := (sum s).2.symm
  rw [hz', ring_zero] at e
  have he := congrFun (congrFun e j) x
  rw [Finset.sum_apply, Finset.sum_apply] at he
  exact he

lemma silent_resonate {b : ι → Pair} (hb : ∀ i j, Cm ESU ∞ (b i j))
    (hz : ∀ j, Silent s t c (fun i => b i j)) (j) :
    Silent s t c (fun i => resonate (b i) j) := by
  have h (L : RHS ℂ →ₗ[ℂ] ℂ) :=
    silent_ring (fun i j => cm_linear (hb i j) L) (fun j => (hz j).map L) .long j
  intro x
  refine Prod.ext (Matrix.ext fun k l => ?_) (funext fun k => ?_)
  · rw [Prod.fst_sum, Matrix.sum_apply]
    exact h (entry k l) x
  · rw [Prod.snd_sum, Finset.sum_apply]
    exact h (cell k) x

lemma silent_play {bp bm : ι → Input} (hp : ∀ i, Cm ESU ∞ (bp i))
    (hm : ∀ i, Cm ESU ∞ (bm i)) (zp : Silent s t c bp) (zm : Silent s t c bm) :
    Silent s t c (fun i => play (bp i) (bm i)) := by
  have hv i := cm_voices (hp i) (hm i)
  have zv j : Silent s t c (fun i => voices (bp i) (bm i) j) := by
    cases j; exact zp; exact silent_echoIn zm
  have zc j : Silent s t c (fun i => chord (voices (bp i) (bm i)) j) :=
    (silent_read (silent_resonate hv zv j)
      (fun i => (concert_resonate (hv i)).recv j)).map (backL Complex.I)
  exact ((zc false).prod (silent_echoOut (zc true))).map (TT.bothL Complex.I).toLinearMap

end

/-! ### The two chiralities -/

lemma ref_wall {x} (hx : ESU.z x = 0) : TT.flipO x.2 = refM (normal x) := by
  obtain ⟨u,e⟩ := S3.exists_equator (q := x.2) hx
  rw [normal, e, S3.xyz_equator, TT.flipO_equator]

lemma reflect_cancel (x) :
    TT.flipO (ESU.mirror x).2 * TT.flipO x.2 = 1 := by
  rw [TT.flipO_mirrorO, ESU.mirrorO_mirror]
  refine Eq.trans ?_ (TT.flipO_orth x.2)
  rw [TT.flipO_mirrorO]; rfl

lemma jet_opposite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ESU → E) (x) : TT.jet (f ∘ ESU.opposite) x = TT.jet f (ESU.opposite x) :=
  funext fun i => Ederiv_opposite i f x

lemma diff_flip (b : Input) (x) :
    pullB (TT.flipO x.2) (difference (echoIn b) (ESU.opposite (ESU.mirror x))) =
      difference b x := by
  have e r : ESU.opposite (ESU.shift r (ESU.opposite (ESU.mirror x))) =
      ESU.shift r (ESU.mirror x) := Prod.ext rfl (anti₂ _)
  have e' r : ESU.mirror (ESU.shift r (ESU.mirror x)) = ESU.shift r x :=
    congrArg (ESU.shift r) (ESU.mirror_mirror x)
  simp only [difference, echoIn, Function.comp_apply, TT.flipB, e, ESU.opposite_opposite,
    e', ESU.mirror_mirror]
  let L := pullBL (TT.flipO x.2)
  have eL b : L (pullB (TT.flipO (ESU.mirror x).2) b) = b :=
    pullB_cancel (reflect_cancel x) b
  change L ((2*π)⁻¹ • (pullB _ _ - pullB (TT.flipO (ESU.mirror x).2) _)) = _
  rw [LinearMap.map_smul_of_tower, map_sub, eL, eL]

variable [DiracTheory] {bp bm : Input}

lemma common (h : Source bp bm) : Compatible (voices bp bm) := by
  have hx' (x) (hx : x ∈ ESU.half) : ESU.mirror (ESU.opposite x) ∈ ESU.half := by
    change 0 ≤ ESU.z _
    rw [ESU.z_mirror, ESU.z_opposite, neg_neg]
    exact hx
  refine ⟨fun i x hx => ?_, fun i x hx => ?_, fun p => ?_⟩
  · cases i
    · exact (h.plus x hx).1
    · exact pullC_stf (TT.flipO_orth _) (h.minus _ (hx' x hx)).1
  · cases i
    · exact (h.plus x hx).2
    · rw [TT.q, voices, echoIn, jet_opposite, Function.comp_apply, ← TT.q]
      obtain ⟨hs,hq⟩ := h.minus _ (hx' x hx)
      rw [TT.q_flip (h.smoothMinus _) hs, hq, mulVec_zero]
  · let x := BCyl.embed p
    have hx : ESU.z x = 0 := S3.z_equator _
    have en : normal x = Complex.ofReal ∘ p.2.val := by
      rw [normal, show S3.xyz x.2 = p.2.val from S3.xyz_equator _]
    refine Eq.trans (congrArg _ ?_) (compat_flux_jump (h.seam x hx))
    have ee : voices bp bm true (ESU.opposite x) =
        pullB (refM (normal x)) (bm x) := by
      rw [voices, echoIn, Function.comp_apply, ESU.opposite_opposite, TT.flipB, ref_wall hx,
        ESU.mirror_eq_self_iff.mpr hx]
    refine Prod.ext rfl (funext fun μ => ?_)
    change vecT 0 p.2.val μ • (bp x - voices bp bm true (ESU.opposite x)) =
      vecT 0 (normal x) μ • _
    rw [ee, en]
    cases μ using Fin.cases
    · simp
    · rw [vecT_succ, vecT_succ]
      exact (algebraMap_smul ℂ _ _).symm

lemma emit {cn : Part} {x : ESU} (hc : Cm ESU ∞ cn)
    (h : Stf (cn (ESU.opposite (ESU.mirror x))) ∧
      TT.d Complex.I cn (ESU.opposite (ESU.mirror x)) =
        difference (echoIn bm) (ESU.opposite (ESU.mirror x))) :
    Stf (echoOut cn x) ∧ TT.d (-Complex.I) (echoOut cn) x = difference bm x := by
  refine ⟨pullC_stf (TT.flipO_orth _) h.1, ?_⟩
  rw [echoOut, TT.d_flip ((hc.comp ESU.cd_opposite) _) h.1, neg_neg,
    TT.flipB, TT.d, jet_opposite, Function.comp_apply, ← TT.d, h.2, diff_flip]

lemma solves [Gate] [HalfTheory] (h : Source bp bm) :
    Solution bp bm (play bp bm) := by
  let cp := chord (voices bp bm) false
  let cn := chord (voices bp bm) true
  have hr := concert_resonate (cm_voices h.smoothPlus h.smoothMinus)
  have hp := hr.solve (common h) false
  have hc : Cm ESU ∞ cn :=
    cm_linear (cm_read (hr.recv true)) (backL Complex.I)
  have hm x (hx : x ∈ ESU.half) :
      Stf (echoOut cn x) ∧ TT.d (-Complex.I) (echoOut cn) x = difference bm x :=
    emit hc (hr.solve (common h) true _ (by
      change 0 ≤ ESU.z _
      rw [ESU.z_opposite, ESU.z_mirror, neg_neg]
      exact hx))
  have ep x : chiral Complex.I (play bp bm x) = cp x := chiral_both Complex.I_sq ..
  have em x : chiral (-Complex.I) (play bp bm x) = echoOut cn x := neg_chiral_both Complex.I_sq ..
  refine ⟨fun x hx => isW_both (hp x hx).1 (hm x hx).1 _, ?_, ?_, ?_⟩
  · simp only [Function.comp_def, ep]
    exact fun x hx => (hp x hx).2
  · simp only [Function.comp_def, em]
    exact fun x hx => (hm x hx).2
  · intro x hx
    have e := ESU.mirror_eq_self_iff.mpr hx
    have hO := reflect_cancel x
    rw [e] at hO
    rw [ep, em, WCart.Match, ← ref_wall hx, echoOut, TT.flip_pullC, e,
      Function.comp_apply, pullC_cancel hO]
    exact congrArg (backL Complex.I) (hr.seam x hx)

@[instance_reducible]
noncomputable def providesChime [Gate] [HalfTheory] : ChimeTheory where
  play := play
  solves := solves
  nice := nice_play
  linear _ _ _ := silent_play

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Carillon.providesChime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon
