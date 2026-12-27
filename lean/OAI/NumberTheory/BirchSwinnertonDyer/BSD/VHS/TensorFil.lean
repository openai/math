module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Kron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames

/-!
Kronecker tensor of flags and frames.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker

variable {ι κ : Type*}
variable {F : Fil ι} {G : Fil κ} {w : ι → ℤ} {w' : κ → ℤ}

def tensorWeight (w : ι → ℤ) (w' : κ → ℤ) : ι × κ → ℤ :=
  fun i => w i.1 + w' i.2

/-- Decreasing tensor filtration (no hypotheses required). -/
def tensorFil (F : Fil ι) (G : Fil κ) : Fil (ι × κ) :=
  fun p => Submodule.span ℂ
    {z | ∃ i j, p ≤ i + j ∧ ∃ x ∈ F i, ∃ y ∈ G j, kronVec x y = z}

lemma tensorFil_mem' {i j p : ℤ} {x : ι → ℂ} {y : κ → ℂ}
    (h : p ≤ i+j) (hx : x ∈ F i) (hy : y ∈ G j) :
    kronVec x y ∈ tensorFil F G p :=
  Submodule.subset_span ⟨_,_,h,_,hx,_,hy,rfl⟩

lemma tensorFil_mem {i j : ℤ} {x : ι → ℂ} {y : κ → ℂ}
    (hx : x ∈ F i) (hy : y ∈ G j) :
    kronVec x y ∈ tensorFil F G (i+j) :=
  tensorFil_mem' le_rfl hx hy

lemma tensorFil_le {p : ℤ} {S : Submodule ℂ (ι × κ → ℂ)}
    (h : ∀ i j, p ≤ i+j → ∀ x ∈ F i, ∀ y ∈ G j, kronVec x y ∈ S) :
    tensorFil F G p ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,hij,x,hx,y,hy,rfl⟩
  exact h i j hij x hx y hy

lemma tensorFil_antitone (F : Fil ι) (G : Fil κ) : Antitone (tensorFil F G) :=
  fun _ _ h => tensorFil_le fun _ _ hij _ hx _ hy => tensorFil_mem' (h.trans hij) hx hy

/-- Top line criterion. -/
lemma tensorFil_span {i j : ℤ} {x : ι → ℂ} {y : κ → ℂ}
    (hi : ∀ k, i < k → F k = ⊥) (hj : ∀ k, j < k → G k = ⊥)
    (hx : F i = Submodule.span ℂ {x}) (hy : G j = Submodule.span ℂ {y}) :
    tensorFil F G (i+j) = Submodule.span ℂ {kronVec x y} := by
  apply le_antisymm
  · apply tensorFil_le
    intro p q hpq v hv u hu
    by_cases hp : i < p
    · rw [hi p hp, Submodule.mem_bot] at hv
      simp [hv]
    by_cases hq : j < q
    · rw [hj q hq, Submodule.mem_bot] at hu
      simp [hu]
    rw [show p = i by omega, hx] at hv
    rw [show q = j by omega, hy] at hu
    apply kronVec_mem_of_span hv hu
    rintro _ rfl _ rfl
    exact Submodule.subset_span rfl
  · apply Submodule.span_le.mpr
    rintro _ rfl
    apply tensorFil_mem
    · rw [hx]; exact Submodule.subset_span rfl
    · rw [hy]; exact Submodule.subset_span rfl

variable {g : Matrix ι ι ℂ} {g' : Matrix κ κ ℂ}

lemma tensor_colPure {i j : ℤ} {x : ι → ℂ} {y : κ → ℂ}
    (hx : x ∈ colPure w g i) (hy : y ∈ colPure w' g' j) :
    kronVec x y ∈ colPure (tensorWeight w w') (g ⊗ₖ g') (i+j) := by
  apply kronVec_mem_of_span hx hy
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact Submodule.subset_span ⟨(a,b), congrArg₂ (· + ·) ha hb, rfl⟩

lemma tensor_colFil (w : ι → ℤ) (w' : κ → ℤ)
    (g : Matrix ι ι ℂ) (g' : Matrix κ κ ℂ) :
    tensorFil (colFil w g) (colFil w' g') = colFil (tensorWeight w w') (g ⊗ₖ g') := by
  funext p
  apply le_antisymm
  · apply tensorFil_le
    intro i j hij x hx y hy
    apply kronVec_mem_of_span hx hy
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact Submodule.subset_span ⟨(a,b), hij.trans (add_le_add ha hb), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,hab,rfl⟩
    exact tensorFil_mem' (i:=w a) (j:=w' b) (x:=g.col a) (y:=g'.col b) hab
      (Submodule.subset_span ⟨a,by simp,rfl⟩) (Submodule.subset_span ⟨b,by simp,rfl⟩)

lemma signature_tensor [DecidableEq ι] [DecidableEq κ] (w : ι → ℤ) (w' : κ → ℤ) :
    signature (tensorWeight w w') = signature w ⊗ₖ signature w' := by
  simp [signature, tensorWeight, diagonal_kronecker_diagonal, zpow_add₀]

variable [Fintype ι] [Fintype κ]

lemma tensor_pushFil {ι' κ' : Type*} (A : Matrix ι' ι ℂ) (B : Matrix κ' κ ℂ)
    (F : Fil ι) (G : Fil κ) :
    tensorFil (pushFil A F) (pushFil B G) = pushFil (A ⊗ₖ B) (tensorFil F G) := by
  funext p
  apply le_antisymm
  · apply tensorFil_le
    intro i j hij x hx y hy
    obtain ⟨v,hv,rfl⟩ := (mem_pushFil ..).mp hx
    obtain ⟨u,hu,rfl⟩ := (mem_pushFil ..).mp hy
    exact (mem_pushFil ..).mpr ⟨_, tensorFil_mem' hij hv hu, mulVec_kronVec ..⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply tensorFil_le
    intro i j hij x hx y hy
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_kronVec]
    exact tensorFil_mem' hij (mulVec_mem_pushFil _ hx) (mulVec_mem_pushFil _ hy)

variable [DecidableEq ι] [DecidableEq κ]
variable {B : Matrix ι ι ℂ} {B' : Matrix κ κ ℂ}

lemma Frames.tensor (hg : Frames w F g) (hg' : Frames w' G g') :
    Frames (tensorWeight w w') (tensorFil F G) (g ⊗ₖ g') := by
  refine ⟨unit_kronecker hg.isUnit hg'.isUnit, ?_⟩
  rw [hg.flag, hg'.flag, tensor_colFil]

lemma Ortho.tensor (hg : Ortho w B F g) (hg' : Ortho w' B' G g') :
    Ortho (tensorWeight w w') (B ⊗ₖ B') (tensorFil F G) (g ⊗ₖ g') := by
  refine ⟨hg.toFrames.tensor hg'.toFrames, ?_⟩
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hg.pairing,
      hg'.pairing, signature_tensor]

lemma Polar.tensor (hF : Polar w B F) (hG : Polar w' B' G) :
    Polar (tensorWeight w w') (B ⊗ₖ B') (tensorFil F G) :=
  ⟨_, hF.frame.tensor hG.frame⟩

lemma Opposed.tensor (hF : Opposed w B F) (hG : Opposed w' B' G) :
    Opposed (tensorWeight w w') (B ⊗ₖ B') (tensorFil F G) := by
  obtain ⟨f,hf,h⟩ := hF
  obtain ⟨f',hf',h'⟩ := hG
  refine ⟨_, hf.tensor hf', fun i => ?_⟩
  rw [kronecker_col, star_kronVec, show -(tensorWeight w w' i) = -w i.1 + -w' i.2 from neg_add ..]
  exact tensor_colPure (h i.1) (h' i.2)

lemma extendMat_kronecker {R : Type*} [CommSemiring R]
    (S : Type*) [Semiring S] [Algebra R S] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    extendMat S (A ⊗ₖ B) = extendMat S A ⊗ₖ extendMat S B := by
  ext
  exact map_mul (algebraMap R S) ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
