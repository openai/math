module

public import OAI.NumberTheory.Transcendence.Groups.Chevalley.Line
public import OAI.NumberTheory.Transcendence.Shared.TensorPoly
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineBasic
import OAI.NumberTheory.Transcendence.Groups.RSys.ProjFamily

/-!
# Plucker Plücker toolbox for Lamps

See also Chevalley.Line. Use Shared.TensorWedge.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate OAI.NumberTheory.Transcendence.MumfordTate.Spec PurePeriod TPower

namespace Plucker

variable {n : Type} [Fintype n] [DecidableEq n] (d : Type) [Fintype d] [DecidableEq d]

def mount : Mat n →* Mat (d → n) where
  toFun := tmat d
  map_one' := tmat_one
  map_mul' := tmat_mul

lemma regular_mount : Regular (mount (n := n) d) :=
  Regular.piKronecker (f := fun _ : d => id (α := Mat n)) fun _ => regular_id

lemma rational_mount : EquivariantOver qbar (mount (n := n) d) :=
  fun σ _ A => (tmat_map d A σ).symm

variable {d}

/-- Elementary slices. -/
def needle (t : d × (d → n)) : Matrix n (d → n) ℂ :=
  (1 : Mat (d → n)).submatrix (Function.update t.2 t.1) (Equiv.refl _)

lemma needle_rat (t : d × (d → n)) : IsRationalPoint qbar (needle t) :=
  isRationalPoint_one.submatrix _ _

lemma needle_mulVec (t : d × (d → n)) (x) :
    needle t *ᵥ x = slice t.1 t.2 x := by
  rw [needle, submatrix_mulVec_equiv,one_mulVec]; rfl

variable (d) in
def alt (S : Submodule ℂ (n → ℂ)) : Submodule ℂ ((d → n) → ℂ) :=
  Submodule.span ℂ (wedge '' {v | ∀ i, v i ∈ S})

variable (S : Submodule ℂ (n → ℂ))

omit [DecidableEq n] in
lemma alt_map (A : Mat n) :
    alt d (S.map A.mulVecLin) = (alt d S).map (tmat d A).mulVecLin := by
  rw [alt,alt,Submodule.map_span]
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨v,h,rfl⟩
    choose w hw e using fun i => Submodule.mem_map.mp (h i)
    exact ⟨_,⟨w,hw,rfl⟩,(tmat_mulVec_wedge A w).trans (congrArg wedge (funext e))⟩
  · rintro _ ⟨_,⟨v,h,rfl⟩,rfl⟩
    exact ⟨_,fun i => ⟨_,h i,rfl⟩,(tmat_mulVec_wedge A v).symm⟩

omit [Fintype n] [DecidableEq n] in
lemma alt_rat (h : DefinedOver qbar (SetLike.coe S)) :
    DefinedOver qbar (SetLike.coe (alt d S)) := by
  apply DefinedOver.sub_span
  intro σ e
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,fun i => h σ e (hv i),wedge_map v σ⟩

lemma alt_dims {r} (hr : Module.finrank ℂ S = r) :
    Module.finrank ℂ (alt (Fin r) S) = 1 ∧
      ∀ x ∈ alt (Fin r) S, x ≠ 0 →
        Submodule.span ℂ (range (fun t => needle t *ᵥ x)) = S := by
  subst r
  let B := Module.finBasis ℂ S
  let v := S.subtype ∘ B
  have e : Submodule.span ℂ (range v) = S := by
    rw [show range v = _ from range_comp S.subtype B, ← Submodule.map_span,
        B.span_eq,Submodule.map_top,Submodule.range_subtype]
  have hv i : v i ∈ S := (B i).property
  have nz : wedge v ≠ 0 :=
    wedge_ne_zero (B.linearIndependent.map' S.subtype S.ker_subtype)
  have eq : alt _ S = ℂ ∙ wedge v := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono
      (singleton_subset_iff.mpr ⟨_,hv,rfl⟩))
    rintro _ ⟨w,h,rfl⟩
    exact wedge_mem_span (fun i => e.ge (h i))
  rw [eq]
  refine ⟨finrank_span_singleton nz,fun x hx hn => ?_⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp_rw [needle_mulVec,map_smul]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨t,rfl⟩
    exact S.smul_mem _ (slice_mem _ _ (wedge_mem hv))
  · obtain ⟨i,h⟩ := Function.ne_iff.mp nz
    refine ((span_slice_wedge h).trans e).ge.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨k,rfl⟩
    exact (Submodule.smul_mem_iff _ (smul_ne_zero_iff.mp hn).1).mp
      (Submodule.subset_span ⟨(k,i),rfl⟩)
