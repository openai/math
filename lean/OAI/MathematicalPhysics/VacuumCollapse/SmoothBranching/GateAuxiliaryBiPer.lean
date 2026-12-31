module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

/-!
# Periodicity in space and time

The reference frequencies for the auxiliary gate solve depend on station phase.
For the auxiliary solve on a spatial torus we use backgrounds periodic in both
space (unit lattice) and time (a station period).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set PDE

lemma PDE.PerOn.forall_half {q : V 4 → Prop} (h : PerOn univ q)
    (hc : ∀ x, ‖sp x‖ ≤ 1 / 2 → q x) : ∀ x, q x := by
  intro x
  exact (h.reduce4 (x := x) trivial).mp
    (hc (PDE.reduce4 x) (by rw [sp_reduce4]; exact norm_reduce_le _))

/-- Periodic in time with period `P` and in space with period one. -/
structure BiPer {E : Type*} (P : ℝ) (f : V 4 → E) : Prop where
  time : Function.Periodic f (tx P 0)
  space : PerOn univ f

namespace BiPer

variable {P : ℝ} {E F G : Type*} {f : V 4 → E}

lemma const (e : E) : BiPer P (fun _ => e) :=
  ⟨fun _ => rfl, PerOn.const e⟩

lemma shift (h : BiPer P f) (x : V 4) (k : ℤ) (n : Freq) :
    f (x + k • tx P (0 : V 3) + latt4 n) = f x :=
  (h.space.add_latt4 trivial n).trans (h.time.zsmul k x)

lemma mk' (h : ∀ x (k : ℤ) n, f (x + k • tx P (0 : V 3) + latt4 n) = f x) :
    BiPer P f := by
  constructor
  · intro x
    simpa only [one_smul, latt4_zero, add_zero] using h x 1 0
  · refine PerOn.mk fun x _ n => ?_
    simpa only [zero_smul, add_zero] using h x 0 n

lemma repr (hP : 0 < P) (x : V 4) :
    ∃ k : ℤ, ∃ n, x + k • tx P (0 : V 3) + latt4 n ∈ slabReps (Icc 0 P) := by
  obtain ⟨k, h, -⟩ := existsUnique_add_zsmul_mem_Ico hP (x 0) 0
  let y := x + k • tx P (0 : V 3)
  have hy : y ∈ slab (Icc 0 P) := by
    change y 0 ∈ Icc 0 P
    simpa only [y, Pi.add_apply, Pi.smul_apply, tx_zero, zero_add]
      using Ico_subset_Icc_self h
  obtain ⟨n, hn⟩ := exists_reduce4 y
  exact ⟨k, n, hn ▸ reduce4_mem_slabReps hy⟩

lemma isCompact_image {s : Set (V 4)} [TopologicalSpace E] (h : BiPer P f) (hP : 0 < P)
    (hs : BiPer P (fun x => x ∈ s)) (cs : IsClosed s) (cf : ContinuousOn f s) :
    IsCompact (f '' s) := by
  have : f '' (slabReps (Icc 0 P) ∩ s) = f '' s := by
    refine (image_mono inter_subset_right).antisymm ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, n, hkn⟩ := repr hP x
    exact ⟨_, ⟨hkn, (hs.shift x k n).mpr hx⟩, h.shift x k n⟩
  rw [← this]
  exact ((isCompact_slabReps isCompact_Icc).inter_right cs).image_of_continuousOn
    (cf.mono inter_subset_right)

lemma isCompact_range [TopologicalSpace E] (h : BiPer P f) (hP : 0 < P)
    (cf : Continuous f) : IsCompact (range f) := by
  rw [← image_univ]
  exact h.isCompact_image hP (const True) isClosed_univ cf.continuousOn

lemma comp (h : BiPer P f) (g : E → F) : BiPer P (fun x => g (f x)) :=
  mk' fun x k n => congrArg g (h.shift x k n)

lemma comp₂ (h : BiPer P f) {g : V 4 → F} (hg : BiPer P g) (b : E → F → G) :
    BiPer P (fun x => b (f x) (g x)) :=
  mk' fun x k n => congrArg₂ b (h.shift x k n) (hg.shift x k n)

lemma prodMk (h : BiPer P f) {g : V 4 → F} (hg : BiPer P g) :
    BiPer P (fun x => (f x, g x)) :=
  h.comp₂ hg Prod.mk

lemma pi {ι : Type*} {D : ι → Type*} {f : ∀ i, V 4 → D i} (h : ∀ i, BiPer P (f i)) :
    BiPer P (fun x i => f i x) :=
  mk' fun x k n => funext fun i => (h i).shift x k n

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv (h : BiPer P f) : BiPer P (fderiv ℝ f) := by
  refine ⟨fun x => ?_, h.space.fderiv isOpen_univ⟩
  rw [← fderiv_comp_add_right, show (fun x => f (x + tx P 0)) = f from funext h.time]

lemma pd (h : BiPer P f) (i : Fin 4) : BiPer P (pd i f) :=
  h.fderiv.comp fun L => L (Pi.single i 1)

lemma grad (h : BiPer P f) : BiPer P (grad f) :=
  pi h.pd

lemma iteratedFDeriv (h : BiPer P f) (m : ℕ) : BiPer P (iteratedFDeriv ℝ m f) := by
  refine ⟨fun x => ?_, h.space.iteratedFDeriv isOpen_univ m⟩
  rw [← iteratedFDeriv_comp_add_right, show (fun x => f (x + tx P 0)) = f from funext h.time]

lemma jnorm (h : BiPer P f) (m : ℕ) : BiPer P (jnorm m f) := by
  refine mk' fun x k n => eq_of_forall_ge_iff fun C => ?_
  simp only [jnorm_le_iff, (h.iteratedFDeriv _).shift]

end BiPer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
