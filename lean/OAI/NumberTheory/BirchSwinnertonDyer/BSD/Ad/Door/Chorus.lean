module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol

/-!
# Hodge direct sums for batches

`Batch` has a polarized VHS on a product of punctured lines, by direct sum.
Here are the tautological operations and the cusp along Quills.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Matrix VHS Topology Filter
open scoped Matrix.Norms.Operator

section
variable {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*}
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {g B : ∀ i, Matrix (J i) (J i) ℂ} {w : ∀ i, J i → ℤ}
  {F : ∀ i, Fil (J i)}

lemma block_frames (h : ∀ i, Frames (w i) (F i) (g i)) :
    Frames (fun x => w x.1 x.2) (blockFil F) (blockDiagonal' g) := by
  have hu i := (h i).isUnit
  have hU := block_unit hu
  refine ⟨hU, ?_⟩
  ext p x
  rw [mem_blockFil,(frames_colFil _ hU).mem_iff,block_inv hu]
  simp only [(h _).mem_iff,Sigma.forall,block_vec]

lemma block_colPure (h : ∀ i, IsUnit (g i)) :
    colPure (fun (x : Sigma J) => w x.1 x.2) (blockDiagonal' g) =
      blockFil (fun i => colPure (w i) (g i)) := by
  ext p x
  rw [mem_blockFil,mem_colPure (block_unit h),block_inv h]
  simp only [mem_colPure (h _),Sigma.forall,block_vec]

omit [∀ i, DecidableEq (J i)] in
lemma block_push :
    pushFil (blockDiagonal' g) (blockFil F) =
      blockFil (fun i => pushFil (g i) (F i)) := by
  ext p x
  rw [mem_pushFil,mem_blockFil]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    exact ⟨_, mem_blockFil.mp hy i, funext fun j => (block_vec g y i j).symm⟩
  · intro h
    choose y hy he using fun i => (mem_pushFil _ _).mp (h i)
    refine ⟨fun z => y z.1 z.2, mem_blockFil.mpr hy, ?_⟩
    ext ⟨i,j⟩
    rw [block_vec]
    exact congrFun (he i) _

lemma block_ortho (h : ∀ i, Ortho (w i) (B i) (F i) (g i)) :
    Ortho (fun x => w x.1 x.2) (blockDiagonal' B) (blockFil F) (blockDiagonal' g) where
  toFrames := block_frames fun i => (h i).toFrames
  pairing := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    simp only [(h _).pairing,signature,blockDiagonal'_diagonal]

lemma block_polar (h : ∀ i, Polar (w i) (B i) (F i)) :
    Polar (fun x => w x.1 x.2) (blockDiagonal' B) (blockFil F) :=
  ⟨_,block_ortho fun i => (h i).frame⟩

lemma block_opposed (h : ∀ i, Opposed (w i) (B i) (F i)) :
    Opposed (fun x => w x.1 x.2) (blockDiagonal' B) (blockFil F) := by
  choose g hg he using h
  refine ⟨_,block_ortho hg,?_⟩
  rintro ⟨i,j⟩
  rw [block_colPure fun k => (hg k).isUnit, mem_blockFil]
  intro k
  change (fun n => star (blockDiagonal' g ⟨k,n⟩ ⟨i,j⟩)) ∈ _
  by_cases hk : k = i
  · subst k
    simp only [blockDiagonal'_apply_eq]
    exact he i j
  · simp only [blockDiagonal'_apply_ne _ _ _ hk,star_zero]
    exact Submodule.zero_mem _

variable {H : ∀ i, ℂ → Fil (J i)} {z : ℂ}

lemma block_hol (h : ∀ i, HolFilAt (w i) (H i) z) :
    HolFilAt (fun x => w x.1 x.2) (fun t => blockFil (fun i => H i t)) z := by
  choose g hg he using h
  refine ⟨fun t => blockDiagonal' (fun i => g i t), ?_, ?_⟩
  · let L : (∀ i, Matrix (J i) (J i) ℂ) →ₗ[ℂ] Matrix (Sigma J) (Sigma J) ℂ :=
      { toFun := blockDiagonal'
        map_add' := blockDiagonal'_add
        map_smul' := fun x g => blockDiagonal'_smul x g }
    exact analytic_linear L (analyticAt_pi_iff.mpr hg)
  · exact (eventually_all.mpr he).mono fun _ => block_frames

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
lemma block_horiz (h : ∀ i, HorizAt (H i) z) :
    HorizAt (fun t => blockFil (fun i => H i t)) z := by
  intro p v hv hm i
  let L : (Sigma J → ℂ) →ₗ[ℂ] J i → ℂ :=
    { toFun := fun v j => v ⟨i,j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change L (deriv v z) ∈ _
  rw [← (deriv_linear L hv.differentiableAt.hasDerivAt).deriv]
  exact h i p _ (analytic_linear L hv) (hm.mono fun _ hx => hx i)

lemma block_good (h : ∀ i, GoodAt (w i) (B i) (H i) z) :
    GoodAt (fun x => w x.1 x.2) (blockDiagonal' B) (fun t => blockFil (fun i => H i t)) z where
  polar := block_polar fun i => (h i).polar
  hol := block_hol fun i => (h i).hol
  horiz := block_horiz fun i => (h i).horiz

end

open BSD.Common.TruncPath

namespace Batch
variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one} (b : Batch L t a)
  (u : b.J → Univ t.base) (γ : b.J → Loop t.base) (q : b.J → Quill)

lemma opposed : Opposed b.w b.BC (b.F u) :=
  block_opposed fun j => (b.seed j).opposed _

lemma ortho : Ortho b.w b.BC (b.F u) (b.g u) :=
  block_ortho fun j => (b.seed j).ortho _

lemma ortho_frame (z : ℂ) : Ortho b.w b.BC (b.F (b.points q z)) (b.frame q z) := b.ortho _

lemma equivariant (γ : b.J → Loop t.base) (u : b.J → Univ t.base) :
    b.F (γ • u) = pushFil (b.MC γ) (b.F u) := by
  rw [MC_apply,F,F,block_push]
  exact congrArg _ (funext fun j => (b.seed j).equivariant _ _)

lemma invariant : (b.MC γ)ᴴ * b.BC * b.MC γ = b.BC := by
  rw [MC_apply,BC,blockDiagonal'_conjTranspose,← blockDiagonal'_mul,← blockDiagonal'_mul]
  exact congrArg _ (funext fun j => (b.seed j).invariant_complex _)

lemma goodAt {f : ℂ → b.J → Univ t.base} {z : ℂ}
    (hf : ∀ j, PlotAt (fun s => f s j) z) :
    GoodAt b.w b.BC (b.F ∘ f) z :=
  block_good fun j => (b.seed j).goodAt (hf j)

lemma plot : ∀ᶠ z in high, ∀ j, PlotAt (fun s => b.points q s j) z :=
  eventually_all.mpr fun _ => t.plot_loc _

lemma cusp : Cusp b.w b.BC b.monC (b.F ∘ b.points q) where
  integral := ⟨_,rfl⟩
  invariant := b.invariant _
  equivariant := by
    filter_upwards [b.points_add_int q] with z hz
    have he := hz 1
    rw [Int.cast_one,zpow_one] at he
    rw [Function.comp_apply,he,b.equivariant]
    rfl
  regular := (b.plot q).mono fun _ => b.goodAt

end Batch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
