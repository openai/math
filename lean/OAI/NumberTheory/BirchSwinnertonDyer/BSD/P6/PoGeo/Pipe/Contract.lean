module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.TensorFil

/-!
# Kronecker tensors and Tate contraction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter ExtQ VHS Matrix
open scoped TensorProduct Topology Kronecker

namespace Pipe.Knit

variable {K : Type} [Field K] [CharZero K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def fold : (ι → ℚ) ⊗[ℚ] (κ → ℚ) →ₗ[ℚ] (ι × κ → ℚ) :=
  TensorProduct.lift kronVec

lemma fold_injective : Function.Injective (fold (ι := ι) (κ := κ)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_tensorProduct])).mpr
  exact LinearMap.range_eq_top.mp (top_of_kronVec fun x y => ⟨x ⊗ₜ y, rfl⟩)

lemma fold_col (x : K ⊗[ℚ] (ι → ℚ)) (y : K ⊗[ℚ] (κ → ℚ)) :
    BC.col ℚ K _ (fold.baseChange K (pair K x y)) =
      kronVec (BC.col ℚ K _ x) (BC.col ℚ K _ y) := by
  induction x using induction_emb <;> try simp only [map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, *]
  induction y using induction_emb <;> try simp only [map_add, map_smul, *]
  ext
  simp [BC.col_apply, fold, kronVec_apply]

variable [DecidableEq ι] [DecidableEq κ]
variable {G : Subgroup (GalAbs ℚ)}
variable (M : Matrix ι ι ℤ) (R : G → Matrix ι ι ℤ_[2])
variable (N : Matrix κ κ ℤ) (S : G → Matrix κ κ ℤ_[2])

local notation "A" => Leaf.mat M R
local notation "B" => Leaf.mat N S
local notation "C" => Leaf.mat (M ⊗ₖ N) (fun g ↦ R g ⊗ₖ S g)

lemma hom : ((A).tensor B).Hom C fold where
  mono x := by
    induction x with
    | add => simp [*]
    | tmul =>
      simp only [fold, Leaf.tensor, Leaf.mono_mat, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, extendMat_kronecker, mulVec_kronVec]
  gal := by
    apply Eventually.of_forall
    intro g z
    induction z using induction_pair with
    | pair =>
      apply (BC.col ℚ ℚ_[2] _).injective
      rw [Leaf.tensor_gal, fold_col, Leaf.col_gal_mat, Leaf.col_gal_mat, Leaf.col_gal_mat,
        fold_col, extendMat_kronecker, mulVec_kronVec]
    | add => simp [*]

def raw : Pipe C ((A).tensor B) :=
  (hom M R N S).reverse fold_injective

lemma hits_raw {F : Fil ι} (hF : Antitone F) (H : Fil κ) (n : ℤ) :
    (raw M R N S).hits (Leaf.flag (tensorFil F H) n) =
      overlay (Leaf.flag F) (Leaf.flag H) n := by
  let u := (BC.col ℚ ℂ (ι × κ)).toLinearMap ∘ₗ fold.baseChange ℂ
  have hu : Function.Injective u :=
    (BC.col ..).injective.comp ((BC.injective_bc _).mpr fold_injective)
  rw [raw, Leaf.Hom.hits_reverse]
  change (tensorFil F H n).comap u = _
  suffices tensorFil F H n = (overlay (Leaf.flag F) (Leaf.flag H) n).map u by
    rw [this, Submodule.comap_map_eq_of_injective hu]
  apply le_antisymm
  · apply tensorFil_le
    intro i j e x hx y hy
    obtain ⟨x, rfl⟩ := (BC.col ℚ ℂ _).surjective x
    obtain ⟨y, rfl⟩ := (BC.col ℚ ℂ _).surjective y
    refine ⟨_, ?_, fold_col x y⟩
    rw [← sub_add_cancel n j]
    exact overlay_mem (hF (by omega) hx) hy
  · rw [Submodule.map_le_iff_le_comap]
    apply overlay_le
    rintro i j rfl x hx y hy
    change BC.col ℚ ℂ (ι × κ) (fold.baseChange ℂ (pair ℂ x y)) ∈ tensorFil F H (i+j)
    rw [fold_col]
    exact tensorFil_mem hx hy

end Pipe.Knit

namespace Pipe.Endcap

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {K : Type} [Field K] [CharZero K]

def cap : V ⊗[ℚ] ℚ →ₗ[ℚ] V := (TensorProduct.rid ..).toLinearMap

lemma cap_pair (x : K ⊗[ℚ] V) (y) :
    cap.baseChange K (pair K x y) = aug K y • x := by
  suffices cap.baseChange K (pair K x (emb K 1)) = x by
    have e : aug K y • emb K 1 = y := (aug K).injective (by simp)
    conv_lhs => rw [← e, map_smul, map_smul, this]
  induction x using induction_emb with
  | emb => simp [cap]
  | add => simp [*]
  | smul => simp [*]

lemma hom (X : Leaf V) (b : ℤ) :
    (X.tensor (Leaf.tate b)).Hom (X.twist b) cap where
  mono z := by
    induction z with
    | tmul => simp [Leaf.tensor, Leaf.tate, cap, Leaf.twist]
    | add => simp [*]
  gal := by
    apply Eventually.of_forall
    intro g z
    induction z using induction_pair with
    | pair =>
      rw [Leaf.tensor_gal, cap_pair, cap_pair, map_smul]
      simp [Leaf.tate, Leaf.twist, smul_smul, mul_comm]
    | add => simp [*]

lemma hits (X : Leaf V) (b : ℤ) {F : Scroll V} {H : Scroll ℚ}
    (hF : Antitone F) (hH : Antitone H) {j : ℤ}
    (ht : H j = ⊤) (hb : H (j+1) = ⊥) (n : ℤ) :
    (hom X b).pipe.hits (overlay F H n) = F (n-j) := by
  rw [Leaf.Hom.hits_pipe]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply overlay_le
    rintro i k rfl x hx y hy
    rw [Submodule.mem_comap, cap_pair]
    by_cases h : j+1 ≤ k
    · simp [show y = 0 from hb.le (hH h hy)]
    exact Submodule.smul_mem _ _ (hF (by omega) hx)
  · intro x hx
    refine ⟨pair ℂ x (emb ℂ 1), ?_, by simp [cap_pair]⟩
    rw [← sub_add_cancel n j]
    exact overlay_mem hx (ht.ge trivial)

variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable (X : Leaf V) {Y : Leaf W} {b : ℤ}

def strip (p : Pipe Y (Leaf.tate b)) : Pipe (X.tensor Y) (X.twist b) :=
  ((Leaf.Hom.id X).pipe.tensor p).thenPipe (hom X b).pipe

lemma hits_strip [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (p : Pipe Y (Leaf.tate b)) {F : Scroll V} {H : Scroll W}
    (hF : Antitone F) (hH : Antitone H) {j : ℤ} (hp : p.Edge H j) (n : ℤ) :
    (strip X p).hits (overlay F H n) = F (n-j) := by
  have e : (Leaf.Hom.id X).pipe.hits ∘ F = F := by
    funext i
    simp [Leaf.Hom.hits_pipe]
  rw [strip, hits_thenPipe, hits_tensor _ _ hF hH, e]
  exact hits _ _ hF (fun _ _ h => p.hits_mono (hH h)) hp.1 hp.2 n

end Pipe.Endcap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
