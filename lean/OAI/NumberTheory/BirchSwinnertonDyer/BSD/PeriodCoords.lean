module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cris.PhiEquiv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep

/-!
# Period columns

Coordinates on the space of periods of a coordinate representation.
`Periods.col p x` for `x : Periods p (ι → ℚ_[p])`.
Also `MatRep.trivCris` for the trivial unit.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Module
open scoped Matrix

namespace Common.Hodge.Periods

variable (p : Nat.Primes) {ι κ : Type*}

/-- A period in coordinates. -/
def col : Periods p (ι → ℚ_[p]) →ₗ[BDR p] (ι → BDR p) where
  toFun x i := x (LinearMap.proj i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p}

lemma col_apply (x : Periods p (ι → ℚ_[p])) (i : ι) :
    col p x i = x (LinearMap.proj i) := rfl

lemma col_pure (v : ι → ℚ_[p]) :
    col p (pure p _ v) = algebraMap _ _ ∘ v := rfl

lemma col_gal_smul (g : Gp p) (x : Periods p (ι → ℚ_[p])) :
    col p (g • x) = g • col p x := rfl

lemma col_phi (x : Periods p (ι → ℚ_[p])) :
    col p (phi p _ x) = BDR.phi ∘ col p x := rfl

variable [Fintype ι]

lemma eval_col [DecidableEq ι] (x : Periods p (ι → ℚ_[p])) (l) :
    x l = ∑ i, l (Pi.single i 1) • col p x i := by
  have e : ∑ i : ι, l (Pi.single i 1) • LinearMap.proj i = l := by
    apply LinearMap.ext
    intro v
    have hv : ∑ i : ι, v i • Pi.single i (1 : ℚ_[p]) = v := by
      ext; simp [Pi.single_apply]
    rw [LinearMap.sum_apply]
    conv_rhs => rw [← hv, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [LinearMap.smul_apply, LinearMap.proj_apply, map_smul]
      exact mul_comm ..
  conv_lhs => rw [← e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul x ..

variable (p ι) in
lemma col_injective : Function.Injective (col p (ι := ι)) := by
  classical
  intro x y e
  ext l
  rw [eval_col, eval_col y, e]

lemma col_surjective (v : ι → BDR p) : ∃ x, col p x = v := by
  classical
  refine ⟨∑ i : ι, v i • pure p (ι → ℚ_[p]) (Pi.single i 1), ?_⟩
  rw [map_sum]
  funext i
  simp [col_pure, Pi.single_apply]

lemma eval_mem_iff (N : Submodule ℚ_[p] (BDR p)) (x : Periods p (ι → ℚ_[p])) :
    (∀ l, x l ∈ N) ↔ ∀ i, col p x i ∈ N := by
  classical
  refine ⟨fun h i => h _, fun h l => ?_⟩
  rw [eval_col]
  exact N.sum_mem fun i _ => N.smul_mem _ (h i)

lemma mem_fil_iff_col (k : ℤ) (x : Periods p (ι → ℚ_[p])) :
    x ∈ fil p _ k ↔ ∀ i, col p x i ∈ BDR.fil p k :=
  eval_mem_iff ((BDR.fil p k).restrictScalars ℚ_[p]) x

lemma col_map (M : Matrix κ ι ℚ_[p]) (x : Periods p (ι → ℚ_[p])) :
    col p (map p M.mulVecLin x) =
      M.map (algebraMap _ (BDR p)) *ᵥ col p x := by
  classical
  funext j
  rw [col_apply, map_apply, eval_col]
  simp [Matrix.mulVec_single, Algebra.smul_def]
  rfl

lemma col_map_int (M : Matrix κ ι ℤ_[p]) (x : Periods p (ι → ℚ_[p])) :
    col p (map p (M.map (algebraMap _ ℚ_[p])).mulVecLin x) =
      M.map (algebraMap _ (BDR p)) *ᵥ col p x := by
  rw [col_map, IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (BDR p)]
  rfl

variable (p ι) in
def colEquiv : Periods p (ι → ℚ_[p]) ≃ₗ[BDR p] (ι → BDR p) :=
  LinearEquiv.ofBijective (col p) ⟨col_injective .., col_surjective⟩

lemma colEquiv_apply (x : Periods p (ι → ℚ_[p])) :
    colEquiv p ι x = col p x := rfl

end Common.Hodge.Periods

namespace P4.MatRep

open Common Hodge

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section General

variable (K : Base p) (X : MatRep ℤ_[p] (GalAbs K) ι)

lemma col_gal (g : GalAbs K) (x : Periods p X.V) :
    Periods.col p (Periods.gal K X.V g x) =
      (X.act g).map (algebraMap _ (BDR p)) *ᵥ (K.iota g • Periods.col p x) := by
  rw [Periods.gal_def, ← Periods.map_smul_gal, ← Periods.col_gal_smul]
  exact Periods.col_map_int ..

lemma mem_DR_iff (x : Periods p X.V) :
    x ∈ DR.space K X.V ↔ ∀ g : GalAbs K,
      (X.act g).map (algebraMap _ (BDR p)) *ᵥ (K.iota g • Periods.col p x) =
      Periods.col p x := by
  rw [mem_DR]
  exact forall_congr' fun g => by rw [← col_gal K X, (Periods.col_injective ..).eq_iff]

lemma act_col {k : Kind} (v : D k K X.V) (g : GalAbs K) :
    (X.act g).map (algebraMap _ (BDR p)) *ᵥ (K.iota g • Periods.col p v.val) =
      Periods.col p v.val :=
  (mem_DR_iff K X _).mp (D_DR _ _ _ v.property) g

variable {K X}

lemma IsEquivariant.col_map {Y : MatRep ℤ_[p] (GalAbs K) κ} {A : Matrix κ ι ℤ_[p]}
    (h : X.IsEquivariant Y A) {k : Kind} (v : D k K X.V) :
    Periods.col p (D.map k K h.Vhom v).val =
      A.map (algebraMap _ (BDR p)) *ᵥ Periods.col p v.val :=
  Periods.col_map_int ..

end General

/-! ## The trivial period -/

variable (X : LocalRep p ι) (x : ι → ℚ_[p]) (h : ∀ g, X.rational.act g *ᵥ x = x)

/-- Constant period defined by an invariant vector. -/
def pureCris (x : ι → ℚ_[p]) (h : ∀ g, X.rational.act g *ᵥ x = x) :
    Cris (base p) X.V where
  val := Periods.pure p _ x
  property := by
    constructor
    · intro g
      rw [Periods.gal_pure]
      exact congrArg _ (h _)
    · intro l
      rw [Periods.pure_apply]
      exact (Kind.cris.ring p).algebraMap_mem _

lemma val_pureCris : (X.pureCris x h).val = Periods.pure p _ x := rfl

lemma phi_pureCris : Cris.phi (base p) X.V (X.pureCris x h) = X.pureCris x h := by
  apply D.ext; ext l
  exact BDR.phi_padic _

lemma pureCris_fil : (X.pureCris x h).val ∈ Periods.fil p _ 0 := by
  intro l
  rw [val_pureCris, Periods.pure_apply, BDR.mem_fil_zero]
  exact (BDR.plus p).algebraMap_mem _

variable (p)

/-- Unit crystalline period for the trivial line. -/
def trivCris : Cris (base p) (triv ℤ_[p] (Gp p) Unit).V :=
  pureCris _ (fun _ => 1) (fun g => by rw [rational_triv]; exact Matrix.one_mulVec _)

lemma val_trivCris : (trivCris p).val = Periods.pure p _ (fun _ => 1) := rfl

lemma col_trivCris : Periods.col p (trivCris p).val = fun _ => 1 := by
  rw [val_trivCris, Periods.col_pure]
  exact funext fun _ => map_one _

lemma phi_trivCris : Cris.phi (base p) _ (trivCris p) = trivCris p := phi_pureCris ..

lemma trivCris_fil : (trivCris p).val ∈ Periods.fil p _ 0 := by
  unfold trivCris
  exact pureCris_fil _ _ _

end P4.MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
