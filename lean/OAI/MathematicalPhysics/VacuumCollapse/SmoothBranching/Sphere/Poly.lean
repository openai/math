module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Finite angular bands by coordinates

General lemmas for the finite-harmonic arguments in spherical control
(see *Visible singularities*, C6). Instead of irreducibles, we use
polynomials of bounded degree in the entries of a moving rotation
frame. These form finite rotation-invariant bands in which to solve
linear equations. We can collocate even subspaces (for instance,
tensor fields). This file is independent of the frame geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped FastInstances Topology

variable {X Y I J E F : Type*}

/-- Monomial coordinates recording degree up to `n`. `none` means a constant factor. -/
def monom (c : X → I → ℝ) (n : ℕ) (x : X) (k : Fin n → Option I) : ℝ :=
  ∏ j, Option.elim (k j) 1 (c x)

/-- Polynomial of degree ≤ `n` in coordinates `c` (finite-indexed in our uses). -/
def IsPoly (c : X → I → ℝ) (n : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : X → E) : Prop :=
  ∃ L : ((Fin n → Option I) → ℝ) →ₗ[ℝ] E, ∀ x, L (monom c n x) = f x

namespace IsPoly

variable {c : X → I → ℝ} {d : Y → J → ℝ} {n m : ℕ}

section Algebra

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {f g : X → E}

theorem congr (hf : IsPoly c n f) (h : ∀ x, f x = g x) : IsPoly c n g :=
  (funext h : f = g) ▸ hf

theorem coord (c : X → I → ℝ) (i : I) : IsPoly c 1 (fun x => c x i) :=
  ⟨LinearMap.proj (fun _ => some i), by simp [monom]⟩

theorem monom_self (k : Fin n → Option I) : IsPoly c n (fun x => monom c n x k) :=
  ⟨LinearMap.proj k, fun _ => rfl⟩

theorem const (a : E) : IsPoly c n (fun _ => a) :=
  ⟨(LinearMap.proj (fun _ => none)).smulRight a, by simp [monom]⟩

theorem map (hf : IsPoly c n f) (L : E →ₗ[ℝ] F) : IsPoly c n (fun x => L (f x)) :=
  let ⟨A, hA⟩ := hf
  ⟨L ∘ₗ A, fun x => congrArg L (hA x)⟩

theorem smul_const {a : X → ℝ} (ha : IsPoly c n a) (v : E) :
    IsPoly c n (fun x => a x • v) :=
  ha.map (LinearMap.id.smulRight v)

theorem const_smul (hf : IsPoly c n f) (a : ℝ) : IsPoly c n (fun x => a • f x) :=
  hf.map (a • LinearMap.id)

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem const_mul {a : X → R} (ha : IsPoly c n a) (b : R) :
    IsPoly c n (fun x => b * a x) := ha.map (LinearMap.mulLeft ℝ b)

theorem mul_const {a : X → R} (ha : IsPoly c n a) (b : R) :
    IsPoly c n (fun x => a x * b) := ha.map (LinearMap.mulRight ℝ b)

theorem ofReal {a : X → ℝ} (ha : IsPoly c n a) :
    IsPoly c n (fun x => (a x : ℂ)) := ha.map Complex.ofRealCLM.toLinearMap

theorem neg (hf : IsPoly c n f) : IsPoly c n (fun x => -f x) :=
  hf.map (-LinearMap.id)

theorem add (hf : IsPoly c n f) (hg : IsPoly c n g) : IsPoly c n (fun x => f x + g x) :=
  let ⟨A, hA⟩ := hf
  let ⟨B, hB⟩ := hg
  ⟨A + B, by simp [hA, hB]⟩

theorem sub (hf : IsPoly c n f) (hg : IsPoly c n g) : IsPoly c n (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pair (hf : IsPoly c n f) {k : X → F} (hk : IsPoly c n k) :
    IsPoly c n (fun x => (f x, k x)) :=
  let ⟨A, hA⟩ := hf
  let ⟨B, hB⟩ := hk
  ⟨A.prod B, by simp [hA, hB]⟩

theorem sum {ι : Type*} {s : Finset ι} {a : ι → X → E}
    (h : ∀ i ∈ s, IsPoly c n (a i)) : IsPoly c n (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pi {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    {a : X → ∀ j, W j} (h : ∀ j, IsPoly c n (fun x => a x j)) : IsPoly c n a := by
  choose A hA using h
  exact ⟨LinearMap.pi A, fun x => funext fun j => hA j x⟩

theorem apply {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    {a : X → ∀ j, W j} (ha : IsPoly c n a) (j : J) : IsPoly c n (fun x => a x j) :=
  ha.map (LinearMap.proj j)

theorem expansion [Fintype I] (hf : IsPoly c n f) :
    ∃ a : (Fin n → Option I) → E, ∀ x, f x = ∑ k, monom c n x k • a k := by
  classical
  obtain ⟨L, hL⟩ := hf
  refine ⟨fun k => L (Pi.single k 1), fun x => ?_⟩
  rw [← hL]
  simp_rw [← map_smul L, ← map_sum]
  congr 1
  ext k
  simp [Pi.single_apply]

variable [Finite I]

theorem smul {a : X → ℝ} (ha : IsPoly c m a) (hf : IsPoly c n f) :
    IsPoly c (m + n) (fun x => a x • f x) := by
  let := Fintype.ofFinite I
  obtain ⟨A, hA⟩ := ha.expansion
  obtain ⟨B, hB⟩ := hf.expansion
  simp_rw [hA, hB, Finset.sum_smul, Finset.smul_sum]
  apply sum
  intro k _
  apply sum
  intro l _
  refine ((monom_self (c := c) (Fin.addCases k l)).smul_const (A k • B l)).congr fun x => ?_
  simp only [monom, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right, smul_eq_mul,
    ← mul_smul, mul_right_comm]

theorem bilinear {G : Type*} [AddCommGroup G] [Module ℝ G]
    (hf : IsPoly c m f) {a : X → F} (ha : IsPoly c n a) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    IsPoly c (m + n) (fun x => B (f x) (a x)) := by
  let := Fintype.ofFinite I
  obtain ⟨v, hv⟩ := hf.expansion
  simp only [hv, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum fun k _ => (monom_self k).smul (ha.map (B (v k)))

theorem mul {a b : X → R} (ha : IsPoly c m a) (hb : IsPoly c n b) :
    IsPoly c (m + n) (fun x => a x * b x) := ha.bilinear hb (LinearMap.mul ℝ R)

theorem mono (hf : IsPoly c m f) (h : m ≤ n) : IsPoly c n f := by
  simpa only [one_smul, Nat.sub_add_cancel h] using (const (n := n - m) (1 : ℝ)).smul hf

theorem prod {s : Finset J} {a : J → X → R} (h : ∀ i ∈ s, IsPoly c n (a i)) :
    IsPoly c (s.card * n) (fun x => ∏ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow {a : X → R} (ha : IsPoly c n a) (k : ℕ) :
    IsPoly c (k * n) (fun x => a x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul ha

theorem comp' {a : Y → E} (ha : IsPoly d n a)
    {g : X → Y} (hg : ∀ j, IsPoly c m (fun x => d (g x) j)) :
    IsPoly c (n * m) (fun x => a (g x)) := by
  obtain ⟨A, hA⟩ := ha
  simp_rw [← hA]
  apply map _ A
  apply pi
  intro k
  have hk (j : Fin n) : IsPoly c m (fun x => Option.elim (k j) 1 (d (g x))) := by
    cases k j with
    | none => exact const 1
    | some i => exact hg i
  simpa only [Finset.card_univ, Fintype.card_fin, monom] using
    prod (s := Finset.univ) (fun j _ => hk j)

theorem comp {a : Y → E} (ha : IsPoly d n a)
    {g : X → Y} (hg : ∀ j, IsPoly c 1 (fun x => d (g x) j)) :
    IsPoly c n (fun x => a (g x)) := by
  simpa only [mul_one] using ha.comp' hg

end Algebra

end IsPoly

section Collocation

variable [AddCommGroup E] [Module ℝ E]

/-- Full polynomial space. -/
def polySpace (c : X → I → ℝ) (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Submodule ℝ (X → E) where
  carrier := {f | IsPoly c n f}
  zero_mem' := IsPoly.const 0
  add_mem' := IsPoly.add
  smul_mem' a _ hf := IsPoly.const_smul hf a

instance [Finite I] [FiniteDimensional ℝ E] (c : X → I → ℝ) (n : ℕ) :
    FiniteDimensional ℝ (polySpace c n E) := by
  let L : (((Fin n → Option I) → ℝ) →ₗ[ℝ] E) →ₗ[ℝ] (X → E) :=
    { toFun := fun A x => A (monom c n x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  rintro f ⟨A, hA⟩
  exact ⟨A, funext hA⟩

/-- A selection of scalar evaluations giving exact collocation of a space of fields. -/
structure Collocation (P : Submodule ℝ (X → E)) (test : J → E →ₗ[ℝ] ℝ) where
  size : ℕ
  point : Fin size → X
  label : Fin size → J
  atom : Fin size → X → E
  mem i : atom i ∈ P
  resp i k : test (label i) (atom k (point i)) = if i = k then 1 else 0
  expand {f} : f ∈ P → ∀ x, ∑ i, test (label i) (f (point i)) • atom i x = f x

private theorem exists_equiv [FiniteDimensional ℝ E] (test : J → E →ₗ[ℝ] ℝ)
    (h : ∀ u, (∀ j, test j u = 0) → u = 0) :
    ∃ (m : ℕ) (row : Fin m → J) (e : E ≃ₗ[ℝ] Fin m → ℝ), ∀ i u, test (row i) u = e u i := by
  have hspan : (⊤ : Submodule ℝ (E →ₗ[ℝ] ℝ)) ≤ Submodule.span ℝ (Set.range test) := by
    intro L _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro u hu
    rw [Submodule.mem_iInf] at hu
    have hu0 := h u (fun j => LinearMap.mem_ker.mp (hu j))
    rw [hu0]
    exact Submodule.zero_mem _
  obtain ⟨b, hb, hsp, hi⟩ := exists_linearIndependent ℝ (Set.range test)
  have := hi.finite
  let := Fintype.ofFinite b
  let m := Fintype.card b
  let B : Module.Basis (Fin m) ℝ (Module.Dual ℝ E) :=
    (Module.Basis.mk hi (by simpa only [Subtype.range_val, hsp] using hspan)).reindex
      (Fintype.equivFin b)
  have hB (i) : ∃ j, test j = B i := by
    apply hb
    rw [show B i = ((Fintype.equivFin b).symm i).1 by simp [B]]
    exact ((Fintype.equivFin b).symm i).2
  choose row hrow using hB
  refine ⟨m, row, (Module.evalEquiv ℝ E).trans B.dualBasis.equivFun, fun i u => ?_⟩
  rw [hrow, LinearEquiv.trans_apply, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]
  rfl

namespace Collocation

variable {P : Submodule ℝ (X → E)} {test : J → E →ₗ[ℝ] ℝ}

theorem nonempty [FiniteDimensional ℝ P]
    (h : ∀ u, (∀ j, test j u = 0) → u = 0) :
    Nonempty (Collocation P test) := by
  let ev (p : X × J) : P →ₗ[ℝ] ℝ := test p.2 ∘ₗ LinearMap.proj p.1 ∘ₗ P.subtype
  obtain ⟨m, row, e, he⟩ := exists_equiv ev fun f hf =>
    Subtype.ext (funext fun x => h _ fun j => hf (x, j))
  let a i := e.symm (Pi.single i 1)
  refine ⟨⟨m, fun i => (row i).1, fun i => (row i).2, fun i => (a i).val,
    fun i => (a i).2, fun i k => ?_, ?_⟩⟩
  · change ev (row i) (a k) = _
    simpa only [a, LinearEquiv.apply_symm_apply, Pi.single_apply] using he i (a k)
  · intro f hf x
    let g : P := ⟨f, hf⟩
    have hsum : ∑ i, ev (row i) g • a i = g := by
      apply e.injective
      simp only [map_sum, map_smul, he, a, LinearEquiv.apply_symm_apply]
      funext i
      simp [Pi.single_apply]
    exact (by
      simpa only [map_sum, map_smul] using
        congrArg (LinearMap.proj x ∘ₗ P.subtype) hsum :
      ∑ i, ev (row i) g • (LinearMap.proj x ∘ₗ P.subtype) (a i) =
        (LinearMap.proj x ∘ₗ P.subtype) g)

variable (C : Collocation P test)

/-- Evaluate at collocation points; makes sense even out-of-space. -/
def sample (f : X → E) (i : Fin C.size) : ℝ :=
  test (C.label i) (f (C.point i))

/-- Interpolate the prescribed samples. -/
def interp (v : Fin C.size → ℝ) (x : X) : E :=
  ∑ i, v i • C.atom i x

theorem interp_mem (v : Fin C.size → ℝ) : C.interp v ∈ P := by
  have : C.interp v = ∑ i, v i • C.atom i := by
    ext x
    simp [interp]
  rw [this]
  exact P.sum_mem fun i _ => P.smul_mem _ (C.mem i)

theorem sample_interp (v : Fin C.size → ℝ) : C.sample (C.interp v) = v := by
  ext i
  simp [sample, interp, C.resp]

theorem interp_sample {f : X → E} (hf : f ∈ P) : C.interp (C.sample f) = f :=
  funext (C.expand hf)

theorem ext_sample {f g : X → E} (hf : f ∈ P) (hg : g ∈ P)
    (h : ∀ i, C.sample f i = C.sample g i) : f = g := by
  rw [← C.interp_sample hf, funext h, C.interp_sample hg]

end Collocation

end Collocation

namespace IsPoly

variable {c : X → I → ℝ} {n : ℕ}

/-- Square collocation grid for unconstrained polynomials. -/
abbrev Grid (c : X → I → ℝ) (n : ℕ) :=
  Collocation (polySpace c n ℝ) (fun _ : Unit => LinearMap.id)

def grid (c : X → I → ℝ) (n : ℕ) [Finite I] : Grid c n :=
  Classical.choice (Collocation.nonempty fun _ h => h ())

section Interpolation

variable [AddCommGroup E] [Module ℝ E] {f : X → E}

/-- Interpolation with arbitrary target, on fixed grid. -/
theorem reconstruct (hf : IsPoly c n f) (G : Grid c n) (x : X) :
    ∑ i, G.atom i x • f (G.point i) = f x := by
  obtain ⟨A, hA⟩ := hf
  have h : ∑ i, G.atom i x • monom c n (G.point i) = monom c n x := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply]
    have := G.expand (f := fun y => monom c n y k) (monom_self k) x
    simpa only [LinearMap.id_coe, id_eq, smul_eq_mul, mul_comm] using this
  simp_rw [← hA, ← map_smul, ← map_sum, h]

theorem reconstruct_iff (G : Grid c n) :
    IsPoly c n f ↔ ∀ x, ∑ i, G.atom i x • f (G.point i) = f x := by
  refine ⟨fun hf => hf.reconstruct G, fun h => congr ?_ h⟩
  exact sum fun i _ => smul_const (G.mem i) _

variable [Finite I]

/-- Test after an injection, or separating family of linear maps. -/
theorem of_map [AddCommGroup F] [Module ℝ F] (L : J → E →ₗ[ℝ] F)
    (h : ∀ j, IsPoly c n (fun x => L j (f x)))
    (hi : ∀ a b, (∀ j, L j a = L j b) → a = b) : IsPoly c n f := by
  rw [reconstruct_iff (grid c n)]
  intro x
  apply hi
  intro j
  simp only [map_sum, map_smul]
  exact (h j).reconstruct _ x

end Interpolation

section Analysis

variable [Finite I] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

theorem tendsto (hf : IsPoly c n f) {l : Filter J} {g : J → X} {x : X}
    (hg : ∀ i, Tendsto (fun y => c (g y) i) l (𝓝 (c x i))) :
    Tendsto (fun y => f (g y)) l (𝓝 (f x)) := by
  let := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := hf.expansion
  simp_rw [ha]
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.smul _ tendsto_const_nhds
  unfold monom
  apply tendsto_finsetProd
  intro j _
  cases k j with
  | none => exact tendsto_const_nhds
  | some i => exact hg i

theorem continuous [TopologicalSpace X] (hf : IsPoly c n f)
    (hc : ∀ i, Continuous (fun x => c x i)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => hf.tendsto fun i => (hc i).continuousAt

theorem limit {l : Filter J} [l.NeBot] {a : J → X → E}
    (ha : ∀ᶠ j in l, IsPoly c n (a j))
    (hl : ∀ x, Tendsto (fun j => a j x) l (𝓝 (f x))) : IsPoly c n f := by
  let G := grid c n
  rw [reconstruct_iff G]
  intro x
  apply tendsto_nhds_unique _ (hl x)
  exact (tendsto_finsetSum _ fun i _ => (hl _).const_smul _).congr'
    (ha.mono fun _ h => h.reconstruct G x)

theorem integral [MeasurableSpace J] {μ : Measure J} {a : J → X → E}
    (ha : ∀ᵐ j ∂μ, IsPoly c n (a j))
    (hi : ∀ x, Integrable (fun j => a j x) μ) :
    IsPoly c n (fun x => ∫ j, a j x ∂μ) := by
  let G := grid c n
  rw [reconstruct_iff G]
  intro x
  simp_rw [← integral_smul]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (ha.mono fun _ h => h.reconstruct G x)
  · intro i _
    exact (hi _).smul _

/-- If a family of polynomials converges pointwise to another polynomial,
eval also converges along moving arguments. -/
theorem tendsto_eval {l : Filter J} {a : J → X → E}
    (ha : ∀ᶠ j in l, IsPoly c n (a j)) (hf : IsPoly c n f)
    (hl : ∀ x, Tendsto (fun j => a j x) l (𝓝 (f x)))
    {g : J → X} {x : X} (hg : ∀ i, Tendsto (fun j => c (g j) i) l (𝓝 (c x i))) :
    Tendsto (fun j => a j (g j)) l (𝓝 (f x)) := by
  let G := grid c n
  rw [← hf.reconstruct G x]
  exact (tendsto_finsetSum _ fun i _ =>
    (tendsto (G.mem i) hg).smul (hl (G.point i))).congr' (ha.mono fun _ h => h.reconstruct G _)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : F → X} {m : WithTop ℕ∞} {s : Set F} {y : F}

theorem contDiffWithinAt (hf : IsPoly c n f)
    (hg : ∀ i, ContDiffWithinAt ℝ m (fun z => c (g z) i) s y) :
    ContDiffWithinAt ℝ m (fun z => f (g z)) s y := by
  let := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := hf.expansion
  simp_rw [ha]
  apply ContDiffWithinAt.sum
  intro k _
  apply ContDiffWithinAt.smul _ contDiffWithinAt_const
  unfold monom
  apply contDiffWithinAt_prod
  intro j _
  cases k j with
  | none => exact contDiffWithinAt_const
  | some i => exact hg i

theorem contDiffAt (hf : IsPoly c n f)
    (hg : ∀ i, ContDiffAt ℝ m (fun z => c (g z) i) y) :
    ContDiffAt ℝ m (fun z => f (g z)) y :=
  contDiffWithinAt_univ.mp (hf.contDiffWithinAt fun i => (hg i).contDiffWithinAt)

variable {a : F → X → E}

theorem contDiffWithinAt_eval
    (ha : ∀ᶠ z in 𝓝[s] y, IsPoly c n (a z)) (hy : y ∈ s)
    (hd : ∀ x, ContDiffWithinAt ℝ m (fun z => a z x) s y)
    (hg : ∀ i, ContDiffWithinAt ℝ m (fun z => c (g z) i) s y) :
    ContDiffWithinAt ℝ m (fun z => a z (g z)) s y := by
  let G := grid c n
  exact (ContDiffWithinAt.sum (s := Finset.univ) fun i _ =>
    (contDiffWithinAt (G.mem i) hg).smul (hd (G.point i))).congr_of_eventuallyEq_of_mem
      (ha.mono fun _ h => (h.reconstruct G _).symm) hy

theorem contDiffAt_eval
    (ha : ∀ᶠ z in 𝓝 y, IsPoly c n (a z))
    (hd : ∀ x, ContDiffAt ℝ m (fun z => a z x) y)
    (hg : ∀ i, ContDiffAt ℝ m (fun z => c (g z) i) y) :
    ContDiffAt ℝ m (fun z => a z (g z)) y :=
  contDiffWithinAt_univ.mp (contDiffWithinAt_eval (ha.filter_mono nhdsWithin_le_nhds)
    (Set.mem_univ _) (fun x => (hd x).contDiffWithinAt) fun i => (hg i).contDiffWithinAt)

/-- Parameter differentiation preserves degree. -/
theorem of_hasFDerivWithinAt
    (ha : ∀ᶠ z in 𝓝[s] y, IsPoly c n (a z)) (hy : y ∈ s)
    (hu : UniqueDiffWithinAt ℝ s y)
    {D : X → F →L[ℝ] E} (hd : ∀ x, HasFDerivWithinAt (fun z => a z x) (D x) s y) :
    IsPoly c n D := by
  let G := grid c n
  rw [reconstruct_iff G]
  intro x
  apply hu.eq _ (hd x)
  have he : (fun z => a z x) =ᶠ[𝓝[s] y]
      ∑ i, G.atom i x • (fun z => a z (G.point i)) := by
    filter_upwards [ha] with z h
    simpa using (h.reconstruct G x).symm
  exact (HasFDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (hd (G.point i)).const_smul (G.atom i x)).congr_of_eventuallyEq
      he (he.eq_of_nhdsWithin hy)

theorem of_hasFDerivAt
    (ha : ∀ᶠ z in 𝓝 y, IsPoly c n (a z))
    {D : X → F →L[ℝ] E} (hd : ∀ x, HasFDerivAt (fun z => a z x) (D x) y) :
    IsPoly c n D :=
  of_hasFDerivWithinAt (ha.filter_mono nhdsWithin_le_nhds) (Set.mem_univ _)
    uniqueDiffWithinAt_univ (fun x => (hd x).hasFDerivWithinAt)

theorem fderiv
    (ha : ∀ᶠ z in 𝓝 y, IsPoly c n (a z))
    (hd : ∀ x, DifferentiableAt ℝ (fun z => a z x) y) :
    IsPoly c n (fun x => _root_.fderiv ℝ (fun z => a z x) y) :=
  of_hasFDerivAt ha fun x => (hd x).hasFDerivAt

end Analysis

end IsPoly

/-! ## Angular polynomials -/

local notation "SO3" => (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Type)

/-- Matrix coordinates. -/
def rotCoord (g : SO3) (i : Fin 3 × Fin 3) : ℝ := g.val i.1 i.2

theorem rotCoord_continuous (i : Fin 3 × Fin 3) :
    Continuous (fun g => rotCoord g i) :=
  continuous_subtype_val.matrix_elem _ _

/-- Degree bound in rotation-matrix entries. -/
abbrev APoly (n : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : SO3 → E) : Prop :=
  IsPoly rotCoord n f

namespace IsPoly

theorem rot (i j : Fin 3) : APoly 1 (fun g => g.val i j) :=
  coord rotCoord (i, j)

section
variable [AddCommGroup E] [Module ℝ E] {n : ℕ} {f : SO3 → E}

theorem rot_left (hf : APoly n f) (g : SO3) : APoly n (fun h => f (g * h)) := by
  apply comp hf
  rintro ⟨i, j⟩
  change APoly 1 (fun h => (g.val * h.val) i j)
  simp only [Matrix.mul_apply]
  exact sum fun k _ => (rot k j).const_mul _

theorem rot_right (hf : APoly n f) (g : SO3) : APoly n (fun h => f (h * g)) := by
  apply comp hf
  rintro ⟨i, j⟩
  change APoly 1 (fun h => (h.val * g.val) i j)
  simp only [Matrix.mul_apply]
  exact sum fun k _ => (rot i k).mul_const _

theorem rot_inv (hf : APoly n f) : APoly n (fun g => f g⁻¹) := by
  apply comp hf
  rintro ⟨i, j⟩
  change APoly 1 (fun g => star g.val i j)
  simp only [Matrix.star_apply, star_trivial]
  exact rot j i

end

section Modes

variable {φ : ℝ → SO3 → SO3}

private def TwoModes (φ : ℝ → SO3 → SO3) (u : SO3 → ℝ) : Prop :=
  ∃ (k : Bool → ℤ) (a : Bool → SO3 → ℂ),
    (∀ i, APoly 1 (a i)) ∧
    (∀ g, (u g : ℂ) = ∑ i, a i g) ∧
    ∀ i t g, a i (φ t g) = Complex.exp (k i * (t : ℂ) * Complex.I) * a i g

private theorem modes_const {u : SO3 → ℝ} (hu : APoly 1 u)
    (h : ∀ t g, u (φ t g) = u g) : TwoModes φ u := by
  refine ⟨fun _ => 0, fun _ g => u g * (2 : ℂ)⁻¹, fun _ => hu.ofReal.mul_const _,
    fun g => ?_, by simp [h]⟩
  rw [Fintype.sum_bool]
  ring

private theorem modes_rot {u v : SO3 → ℝ} (hu : APoly 1 u) (hv : APoly 1 v)
    (h : ∀ t g, u (φ t g) = Real.cos t * u g + Real.sin t * v g)
    (h' : ∀ t g, v (φ t g) = Real.cos t * v g - Real.sin t * u g) :
    TwoModes φ u := by
  let k (b : Bool) : ℤ := if b then 1 else -1
  refine ⟨k, fun b g => ((u g : ℂ) - v g * (k b * Complex.I)) * 2⁻¹,
    fun b => (hu.ofReal.sub (hv.ofReal.mul_const _)).mul_const _, fun g => ?_, ?_⟩
  · simp [k]
    ring
  · intro b t g
    rw [← mul_assoc (Complex.exp _)]
    apply congrArg (· * (2 : ℂ)⁻¹)
    rw [Complex.exp_mul_I]
    cases b <;> apply Complex.ext <;> simp [k, h, h'] <;> ring

private theorem modes_coord
    (p q : Fin 3)
    (hp : ∀ t g i, (φ t g).val i p = Real.cos t * g.val i p + Real.sin t * g.val i q)
    (hq : ∀ t g i, (φ t g).val i q = Real.cos t * g.val i q - Real.sin t * g.val i p)
    (he : ∀ t g i j, j ≠ p → j ≠ q → (φ t g).val i j = g.val i j)
    (j : Option (Fin 3 × Fin 3)) :
    TwoModes φ (fun g => Option.elim j 1 (rotCoord g)) := by
  rcases j with _ | ⟨i, j⟩
  · exact modes_const (const 1) fun _ _ => rfl
  change TwoModes φ (fun g => g.val i j)
  by_cases hj : j = p
  · subst j
    exact modes_rot (rot i p) (rot i q) (fun t g => hp t g i) fun t g => hq t g i
  by_cases hj' : j = q
  · subst j
    apply modes_rot (rot i q) (rot i p).neg <;> intro t g
    · rw [hq]; ring
    · rw [hp]; ring
  exact modes_const (rot i j) fun t g => he t g i j hj hj'

/-- Finite Fourier decomposition along a rotating column pair. -/
theorem rot_modes {n : ℕ} {f : SO3 → ℂ} (hf : APoly n f)
    (p q : Fin 3)
    (hp : ∀ t g i, (φ t g).val i p = Real.cos t * g.val i p + Real.sin t * g.val i q)
    (hq : ∀ t g i, (φ t g).val i q = Real.cos t * g.val i q - Real.sin t * g.val i p)
    (he : ∀ t g i j, j ≠ p → j ≠ q → (φ t g).val i j = g.val i j) :
    ∃ (α : Type) (_ : Fintype α) (k : α → ℤ) (a : α → SO3 → ℂ),
      (∀ i, APoly n (a i)) ∧
      (∀ g, f g = ∑ i, a i g) ∧
      ∀ i t g, a i (φ t g) = Complex.exp (k i * (t : ℂ) * Complex.I) * a i g := by
  obtain ⟨w, hw⟩ := hf.expansion
  choose k a ha hs hφ using modes_coord p q hp hq he
  refine ⟨(Fin n → Option (Fin 3 × Fin 3)) × (Fin n → Bool), inferInstance,
    fun i => ∑ j, k (i.1 j) (i.2 j),
    fun i g => (∏ j, a (i.1 j) (i.2 j) g) * w i.1, fun i => ?_, fun g => ?_, ?_⟩
  · apply mul_const
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
      prod (s := Finset.univ) (fun j _ => ha (i.1 j) (i.2 j))
  · rw [hw, Fintype.sum_prod_type]
    simp_rw [Complex.real_smul, monom, Complex.ofReal_prod, hs, Fintype.prod_sum, Finset.sum_mul]
  · intro i t g
    simp_rw [hφ, Finset.prod_mul_distrib, Int.cast_sum, Finset.sum_mul, Complex.exp_sum]
    rw [mul_assoc]

end Modes

end IsPoly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
