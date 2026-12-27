module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Inflate

/-!
# Extend rational Betti coefficients (space versions)

Wrappers around `Dia.inflate` for a single topological space.
The short proofs are repeated here to avoid repeated definitional
reductions through `Dia.of` (expensive both here and downstream);
`inflate` is still definitionally the same as `Dia.inflate`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct ExtQ Function

namespace Sing

variable (S T : Type) [TopologicalSpace S] [TopologicalSpace T]
  (K : Type) [Field K] [CharZero K]

/-- Extend coefficients from Q to K. This is the coefficient comparison,
bijective for finite type. -/
def inflate : K ⊗[ℚ] (Betti S ℚ) →ₗ[K] Betti S K :=
  AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton K _ (bCoeff S (algebraMap ℚ K).toAddMonoidHom).overQ)

@[simp] theorem inflate_tmul (a x) :
    inflate S K (a ⊗ₜ x) = a • bCoeff S (algebraMap ℚ K).toAddMonoidHom x := by
  rw [inflate, AlgebraTensorModule.lift_tmul]; rfl

@[simp] theorem inflate_emb (x) :
    inflate S K (emb K x) = bCoeff S (algebraMap ℚ K).toAddMonoidHom x := by
  exact (inflate_tmul ..).trans (one_smul ..)

variable {S T}

theorem inflate_linear (f : Betti S ℚ →ₗ[ℚ] Betti T ℚ) (g : Betti S K →ₗ[K] Betti T K)
    (h : ∀ x, bCoeff T (algebraMap ℚ K).toAddMonoidHom (f x) =
      g (bCoeff S (algebraMap ℚ K).toAddMonoidHom x)) (x) :
    inflate T K (f.baseChange K x) = g (inflate S K x) := by
  induction x with
  | add _ _ u v => simp only [map_add, u, v]
  | tmul a x => rw [LinearMap.baseChange_tmul, inflate_tmul, inflate_tmul, h, map_smul]

theorem inflate_bPull {f : T → S} (hf : Continuous f) (x) :
    inflate T K ((bPull hf ℚ).overQ.baseChange K x) =
      bPull hf K (inflate S K x) :=
  inflate_linear K (bPull hf ℚ).overQ (bPull_linear hf K K).map
    (fun _ => (bPull_bCoeff ..).symm) _

theorem inflate_bilinear {U : Type} [TopologicalSpace U]
    (f : Betti S ℚ →ₗ[ℚ] Betti T ℚ →ₗ[ℚ] Betti U ℚ) (g : Betti S K →ₗ[K] Betti T K →ₗ[K] Betti U K)
    (h : ∀ x y, bCoeff U (algebraMap ℚ K).toAddMonoidHom (f x y) =
      g (bCoeff S (algebraMap ℚ K).toAddMonoidHom x) (bCoeff T (algebraMap ℚ K).toAddMonoidHom y))
    (x y) :
    inflate U K (ext₂ K f x y) = g (inflate S K x) (inflate T K y) := by
  induction x using induction_emb with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  | smul _ _ a => simp only [map_smul, LinearMap.smul_apply, a]
  | emb x =>
    induction y using induction_emb with
    | add _ _ a b => simp only [map_add, a, b]
    | smul _ _ a => simp only [map_smul, a]
    | emb y => simp only [inflate_emb, ext₂_emb, h]

variable (S)

theorem inflate_part (i x) :
    inflate S K (((Betti S ℚ).partLinear ℚ i).baseChange K x) =
      (Betti S K).part i (inflate S K x) := by
  apply inflate_linear K _ ((Betti S K).partLinear K i)
  intro
  simp [DG.Hom.part_apply]

variable {K} in
theorem inflate_changeV {L : Type} [Field L] [CharZero L] (σ : K →+* L) (x) :
    inflate S L (changeV σ x) = bCoeff S σ.toAddMonoidHom (inflate S K x) := by
  induction x with
  | add _ _ a b => simp only [map_add, a, b]
  | tmul a x =>
    rw [changeV_tmul, inflate_tmul, inflate_tmul]
    have h := bCoeff_semilinear S σ.toAddMonoidHom σ
      (by intro r x; exact map_mul σ r x)
    rw [h, bCoeff_bCoeff]
    congr 3
    exact congrArg RingHom.toAddMonoidHom
      (Subsingleton.elim (algebraMap ℚ L) (σ.comp (algebraMap ℚ K)))

theorem inflate_injective : Injective (inflate S K) :=
  Dia.inflate_injective (Dia.of (TopCat.of S)) K

/-- Coefficient base change (degree-wise). -/
def inflateN (i : ℤ) : K ⊗[ℚ] ((Betti S ℚ).slice i) →ₗ[K] (Betti S K).slice i :=
  (Betti S K).sliceProjLinear K i ∘ₗ inflate S K ∘ₗ
    ((Betti S ℚ).sliceIn ℚ i).baseChange K

theorem proj_inflate (i x) :
    (Betti S K).sliceProj i (inflate S K x) =
      inflateN S K i (((Betti S ℚ).sliceProjLinear ℚ i).baseChange K x) := by
  simp only [inflateN, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply ((Betti S ℚ).sliceIn ℚ i |>.baseChange K),
    ← LinearMap.baseChange_comp, DG.sliceIn_comp_proj, inflate_part]
  exact Subtype.ext (DG.deg_part ..).eq.symm

theorem inflateN_tmul (i a x) :
    inflateN S K i (a ⊗ₜ[ℚ] x) = a • (bCoeff S (algebraMap ℚ K).toAddMonoidHom).slice i x := by
  rw [inflateN, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, inflate_tmul, map_smul]
  congr 1
  exact Subtype.ext ((bCoeff S _).deg (DG.mem_slice.mp x.2) |>.cast (add_zero _) |>.eq)

theorem coe_inflateN (i x) :
    (inflateN S K i x : Betti S K) =
      inflate S K (((Betti S ℚ).sliceIn ℚ i).baseChange K x) := by
  induction x with
  | add _ _ a b => simp [a, b]
  | tmul a x => rw [inflateN_tmul, LinearMap.baseChange_tmul, inflate_tmul]; rfl

theorem inflateN_injective (i) : Injective (inflateN S K i) := by
  intro x y h
  have h' := congrArg Subtype.val h
  rw [coe_inflateN, coe_inflateN] at h'
  exact (BC.injective_bc K).mpr ((Betti S ℚ).sliceIn_injective ..) (inflate_injective S K h')

theorem inflateN_surjective_of (h : Surjective (inflate S K)) (i) :
    Surjective (inflateN S K i) := by
  intro y
  obtain ⟨x, hx⟩ := h y
  refine ⟨_, (proj_inflate S K i x).symm.trans ?_⟩
  rw [hx]
  exact Subtype.ext (DG.mem_slice.mp y.2).eq

@[simp] theorem inflateN_emb (i x) :
    inflateN S K i (emb K x) = (bCoeff S (algebraMap ℚ K).toAddMonoidHom).slice i x :=
  (inflateN_tmul ..).trans (one_smul ..)

theorem inflate_bCup (x y) :
    inflate S K (ext₂ K (bCup S ℚ).overQ x y) =
      bCup S K (inflate S K x) (inflate S K y) :=
  inflate_bilinear K (bCup S ℚ).overQ (bCup_bilinear S K).map (bCoeff_bCup _) x y

end Sing

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
