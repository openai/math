module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Galois
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear frames

Redundant coordinate systems on the section space of a line. These will
be used for literal horizontal realizations; over an auxiliary number field
we'll use `Frame.Over`. This file covers only linear-algebraic definitions
and the basic API for matrices of maps.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open AG

/-- Raw frame data. The coordinate functionals are defined on *all*
raw functions, but we only put conditions on them on the section
space of interest. -/
structure Frame (X : Space KB) (ι : Type) where
  sec : ι → X.Fn
  coord : X.Fn →ₗ[KB] ι → KB

structure FinFrame (X : Space KB) where
  size : ℕ
  frame : Frame X (Fin size)

variable {X Y Z : Space KB} {ι κ τ : Type}

instance : Inhabited (Frame X ι) := ⟨⟨fun _ => 0, 0⟩⟩
instance : Inhabited (FinFrame X) := ⟨⟨0, default⟩⟩

namespace Frame

section
variable (F : Frame X ι) (G : Frame Y κ)

/-- Matrix for a linear map on sections. -/
def mat : (X.Fn →ₗ[KB] Y.Fn) →ₗ[KB] Matrix κ ι KB where
  toFun f := Matrix.of fun i j => G.coord (f (F.sec j)) i
  map_add' := by
    intros; ext
    simp
  map_smul' := by
    intros; ext
    simp

/-- Projector onto the section space in coordinates. -/
def proj : Matrix ι ι KB :=
  F.mat F LinearMap.id

lemma mat_apply (f : X.Fn →ₗ[KB] Y.Fn) (i : κ) (j : ι) :
    F.mat G f i j = G.coord (f (F.sec j)) i := rfl

lemma proj_apply (i j : ι) : F.proj i j = F.coord (F.sec j) i := rfl

lemma mat_id : F.mat F LinearMap.id = F.proj := rfl

variable [Fintype ι]

def synth : (ι → KB) →ₗ[KB] X.Fn where
  toFun x := ∑ i, x i • F.sec i
  map_add' _ _ := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp_rw [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; rfl

lemma synth_apply (x : ι → KB) : F.synth x = ∑ i, x i • F.sec i := rfl

lemma mat_mulVec (f : X.Fn →ₗ[KB] Y.Fn) (x : ι → KB) :
    (F.mat G f).mulVec x = G.coord (f (F.synth x)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, mat_apply, synth_apply, mul_comm]

lemma proj_mulVec (x : ι → KB) :
    F.proj.mulVec x = F.coord (F.synth x) :=
  F.mat_mulVec F LinearMap.id x

structure For (L : Line X) : Prop where
  sec_mem (i) : F.sec i ∈ L.sects
  synth_coord ⦃s⦄ : s ∈ L.sects → F.synth (F.coord s) = s

end

variable {F : Frame X ι} {G : Frame Y κ} {L : Line X} {M : Line Y}
variable {f : X.Fn →ₗ[KB] Y.Fn}

namespace For

variable [Fintype ι]

lemma synth_mem (hF : F.For L) (x : ι → KB) : F.synth x ∈ L.sects :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (hF.sec_mem i)

lemma range_synth (hF : F.For L) :
    LinearMap.range F.synth = L.sects.restrictScalars KB := by
  ext s
  constructor
  · rintro ⟨x,rfl⟩; exact hF.synth_mem x
  · intro h; exact ⟨_, hF.synth_coord h⟩

lemma coord_injOn (hF : F.For L) :
    Set.InjOn F.coord L.sects :=
  Set.LeftInvOn.injOn hF.synth_coord

lemma mat_congr (hF : F.For L) (G : Frame Y κ)
    {g : X.Fn →ₗ[KB] Y.Fn} (h : ∀ s ∈ L.sects, f s = g s) :
    F.mat G f = F.mat G g := by
  ext i j
  rw [mat_apply, mat_apply, h _ (hF.sec_mem j)]

lemma mat_mulVec_coord (hF : F.For L) (G : Frame Y κ)
    (f : X.Fn →ₗ[KB] Y.Fn) {s : X.Fn} (hs : s ∈ L.sects) :
    (F.mat G f).mulVec (F.coord s) = G.coord (f s) := by
  rw [mat_mulVec, hF.synth_coord hs]

lemma proj_mulVec_coord (hF : F.For L) {s : X.Fn} (hs : s ∈ L.sects) :
    F.proj.mulVec (F.coord s) = F.coord s :=
  hF.mat_mulVec_coord F LinearMap.id hs

variable [Fintype κ]

lemma mat_mul (hF : F.For L) (hG : G.For M)
    (hf : ∀ s ∈ L.sects, f s ∈ M.sects) (H : Frame Z τ) (g : Y.Fn →ₗ[KB] Z.Fn) :
    G.mat H g * F.mat G f = F.mat H (g.comp f) := by
  ext i j
  exact congrFun (hG.mat_mulVec_coord H g (hf _ (hF.sec_mem j))) i

omit [Fintype κ] in
lemma mat_mul_proj (hF : F.For L) (G : Frame Y κ) (f : X.Fn →ₗ[KB] Y.Fn) :
    F.mat G f * F.proj = F.mat G f :=
  hF.mat_mul hF (f := LinearMap.id) (fun _ h => h) G f

lemma proj_mul_mat (hF : F.For L) (hG : G.For M)
    (hf : ∀ s ∈ L.sects, f s ∈ M.sects) :
    G.proj * F.mat G f = F.mat G f :=
  hF.mat_mul hG hf G LinearMap.id

lemma proj_mul_proj (hF : F.For L) :
    F.proj * F.proj = F.proj :=
  hF.mat_mul_proj F LinearMap.id

omit [Fintype κ] in
lemma mat_range (hF : F.For L) (G : Frame Y κ) (f : X.Fn →ₗ[KB] Y.Fn) :
    (F.mat G f).mulVecLin.range =
      ((L.sects.restrictScalars KB).map f).map G.coord := by
  have he : (F.mat G f).mulVecLin = G.coord.comp (f.comp F.synth) :=
    LinearMap.ext fun x => F.mat_mulVec G f x
  rw [he, LinearMap.range_comp, LinearMap.range_comp, hF.range_synth]

lemma finrank_coord (hF : F.For L)
    {S : Submodule KB X.Fn} (hS : S ≤ L.sects.restrictScalars KB) :
    Module.finrank KB (S.map F.coord) = Module.finrank KB S := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj fun x y h =>
    Subtype.ext (hF.coord_injOn (hS x.property) (hS y.property) h)

/-- Rank of an operation can be computed in frame coordinates. -/
lemma rank_mat (hF : F.For L) (hG : G.For M)
    (hf : ∀ s ∈ L.sects, f s ∈ M.sects) :
    (F.mat G f).rank = Module.finrank KB ((L.sects.restrictScalars KB).map f) := by
  rw [Matrix.rank, hF.mat_range]
  refine hG.finrank_coord ?_
  rintro _ ⟨x,hx,rfl⟩
  exact hf x hx

lemma rank_proj (hF : F.For L) :
    F.proj.rank = Module.finrank KB L.sects := by
  rw [proj, hF.rank_mat hF (fun _ h => h), Submodule.map_id]
  rfl

end For

section
variable [X.GalStable] [Y.GalStable]

/-- Sections and projector defined over the number field. -/
structure Over (F : Frame X ι) (K : NF) : Prop where
  sec_over (i : ι) : (F.sec i).Over K
  proj_mem (i j : ι) : F.proj i j ∈ K

namespace Over

variable {K : NF}

lemma mono (hF : F.Over K) {K' : NF} (h : K ≤ K') : F.Over K' :=
  ⟨fun i => (hF.sec_over i).mono h, fun i j => h (hF.proj_mem i j)⟩

variable [Fintype ι]

lemma twist_synth (hF : F.Over K) {σ : Gal(KB/ℚ)}
    (h : σ ∈ K.fix) (x : ι → KB) :
    X.twist σ (F.synth x) = F.synth (fun i => σ (x i)) := by
  rw [synth_apply, synth_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Space.twist_smul, hF.sec_over i σ h]

lemma synth_over (hF : F.Over K) {x : ι → KB}
    (hx : ∀ i, x i ∈ K) : (F.synth x).Over K :=
  Space.Fn.Over.sum fun i _ => (hF.sec_over i).smul (hx i)

lemma coord_twist (hF : F.Over K) (hL : F.For L)
    {σ : Gal(KB/ℚ)} (h : σ ∈ K.fix) {s : X.Fn} (hs : s ∈ L.sects) (i : ι) :
    F.coord (X.twist σ s) i = σ (F.coord s i) := by
  rw [← hL.synth_coord hs, hF.twist_synth h, ← proj_mulVec, ← proj_mulVec]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [K.mem_iff_fix.mp (hF.proj_mem i j) σ h]

lemma coord_mem (hF : F.Over K) (hL : F.For L)
    {s : X.Fn} (hs : s ∈ L.sects) (h : s.Over K) (i : ι) :
    F.coord s i ∈ K := by
  rw [K.mem_iff_fix]; intro σ hσ
  rw [← hF.coord_twist hL hσ hs, h σ hσ]

lemma iff_coord (hF : F.Over K) (hL : F.For L)
    {s : X.Fn} (hs : s ∈ L.sects) :
    s.Over K ↔ ∀ i, F.coord s i ∈ K :=
  ⟨hF.coord_mem hL hs, fun h => (hL.synth_coord hs) ▸ hF.synth_over h⟩

lemma mat_mem [Fintype κ] (hF : F.Over K) (hG : G.Over K)
    (hL : F.For L) (hM : G.For M)
    (hf : ∀ s ∈ L.sects, f s ∈ M.sects)
    (hk : ∀ s ∈ L.sects, s.Over K → (f s).Over K) (i j) :
    F.mat G f i j ∈ K :=
  hG.coord_mem hM (hf _ (hL.sec_mem j)) (hk _ (hL.sec_mem j) (hF.sec_over j)) i

end Over
end

end Frame
end OAI.NumberTheory.BSD.RADCOM
