module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.VaporAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.BetaCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules

/-!
# Jet matrices on leg bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common.Hodge Disk P3 _root_.MeasureTheory MeasureTheory Module
open scoped _root_.Matrix

variable {p : Nat.Primes}

namespace Primary

variable (A : Primary)

lemma isFrame (p : Nat.Primes) (j : ℤ) :
    (A.obj.localRep p).IsFrame j ((A.obj.localRep p).frame j) :=
  (A.betaDR p).isFrame j

def jetCol (i j : ℤ) : A.dR p →ₗ[ℚ_[p]] Matrix A.obj.ι Unit (BDRPlus p) where
  toFun v := .of fun k _ => (A.obj.localRep p).jet i ((A.obj.localRep p).frame j) v k
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {κ : Type} [Fintype κ] [DecidableEq κ] {i j : ℤ}

def betaRow (l : Dual ℚ_[p] (A.dR p)) : Matrix Unit A.obj.ι (BDRPlus p) :=
  .of fun _ k => A.betaPair p l k

def jetIso (h : i < j) (b : Basis κ ℚ_[p] (A.dR p)) : MIso A.obj.ι κ (BDRPlus p) :=
  (A.isFrame p j).jetIso h b

private lemma exists_jetRow (p : Nat.Primes) (i j : ℤ) :
    ∃ f : Dual ℚ_[p] (A.dR p) →ₗ[ℚ_[p]] Matrix Unit A.obj.ι (BDRPlus p),
      ∀ (_ : i < j) (l : Dual ℚ_[p] (A.dR p)),
      (f l).map (incPlus p) = (A.betaRow l).map (incPlus p) *
        (((A.obj.localRep p).frame j).map (Mer.eval p i)).val := by
  by_cases h : i < j
  swap; · exact ⟨0,fun hh => (h hh).elim⟩
  obtain ⟨b,_⟩ := (A.betaDR p).exists_adapted
  let g : Dual ℚ_[p] (A.dR p) →ₗ[ℚ_[p]] Matrix Unit A.obj.ι (BDRPlus p) :=
    { toFun := fun l => .of fun _ k => algebraMap _ _ (l (b k))
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp [Algebra.smul_def] }
  refine ⟨{ toFun := fun l => g l * (A.jetIso h b).inv
            map_add' := fun _ _ => by rw [map_add, Matrix.add_mul]
            map_smul' := fun _ _ => by rw [map_smul, Matrix.smul_mul]; rfl }, fun _ l => ?_⟩
  change (g l * (A.jetIso h b).inv).map _ = _
  rw [Matrix.map_mul, ← MIso.inv_map, jetIso, MatRep.IsFrame.map_jetIso,
    MIso.inv_mul, MIso.inv_symm, ← Matrix.mul_assoc]
  congr 1
  ext _ k
  symm
  refine (congrFun (A.betaPair_eq p b l) k).trans ?_
  simp [Matrix.mul_apply, g, Matrix.vecMul, dotProduct, incPlus, ← IsScalarTower.algebraMap_apply]

@[no_expose] def jetRow (i j : ℤ) :
    Dual ℚ_[p] (A.dR p) →ₗ[ℚ_[p]] Matrix Unit A.obj.ι (BDRPlus p) :=
  (exists_jetRow A p i j).choose

def periodCol (v : A.dR p) : Matrix A.obj.ι Unit (BDR p) :=
  .of fun k _ => Periods.col p v.val k

lemma map_jetRow (h : i < j) (l : Dual ℚ_[p] (A.dR p)) :
    (A.jetRow i j l).map (incPlus p) = (A.betaRow l).map (incPlus p) *
      (((A.obj.localRep p).frame j).map (Mer.eval p i)).val :=
  (exists_jetRow A p i j).choose_spec h l

lemma map_jetCol (h : i < j) (v : A.dR p) :
    (A.jetCol i j v).map (incPlus p) =
      (((A.obj.localRep p).frame j).map (Mer.eval p i)).inv * A.periodCol v :=
  Matrix.ext fun k _ => congrFun ((A.isFrame p j).map_jet h v) k

lemma jetRow_col (h : i < j) (l : Dual ℚ_[p] (A.dR p)) (v : A.dR p) (u u' : Unit) :
    (A.jetRow i j l * A.jetCol i j v) u u' = algebraMap _ _ (l v) := by
  apply BDRPlus.inj p
  rw [← IsScalarTower.algebraMap_apply]
  change ((A.jetRow i j l * A.jetCol i j v).map (incPlus p)) u u' = _
  rw [Matrix.map_mul, map_jetRow _ h, map_jetCol _ h, Matrix.mul_assoc, MIso.val_inv_mul]
  exact A.betaPair_col p l v

lemma jetCol_basis (h : i < j) (b : Basis κ ℚ_[p] (A.dR p)) (m : κ) (k u) :
    A.jetCol i j (b m) k u = (A.jetIso h b).val k m := by
  rw [jetIso, MatRep.IsFrame.val_jetIso]
  rfl

lemma jetRow_basis (h : i < j) (b : Basis κ ℚ_[p] (A.dR p)) (m : κ) (u k) :
    A.jetRow i j (b.coord m) u k = (A.jetIso h b).inv m k := by
  apply BDRPlus.inj p
  change ((A.jetRow i j (b.coord m)).map (incPlus p)) u k =
    (((A.jetIso h b).map (incPlus p)).inv) m k
  rw [map_jetRow _ h, jetIso, MatRep.IsFrame.map_jetIso, MIso.inv_mul, MIso.inv_symm,
    Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun n _ =>
    congrArg (· * _) (A.betaPair_basis p b m n)

lemma jetCol_period (h : i < j) (n : ℤ) (v : A.dR p) :
    A.jetCol (i+n) (j+n) v = A.jetCol i j v := by
  apply Matrix.ext
  intro k u
  have e := (A.isFrame p j).jet_phi h n v
  rw [MatRep.map_phi_frame] at e
  exact congrFun e k

lemma jetRow_period (h : i < j) (n : ℤ) (l : Dual ℚ_[p] (A.dR p)) :
    A.jetRow (i+n) (j+n) l = A.jetRow i j l := by
  apply Matrix.map_injective (f := incPlus p) (BDRPlus.inj p)
  dsimp only
  rw [map_jetRow _ (by omega), map_jetRow _ h, ← MatRep.map_phi_frame,
    MIso.map_map, Mer.eval_comp_phi, add_sub_cancel_right]

end Primary

namespace Vapor

section

variable (a b : ℝ) (τ : ℕ) (c : ℝ)
variable {r s V : Type} [AddCommMonoid V] [Module ℚ_[p] V]
variable (f : ℤ → ℤ → V →ₗ[ℚ_[p]] Matrix r s (BDRPlus p))

private def spritz (v : V) (k : r) (l : s) (i : ℤ) : SimpleFunc (Phase p) (Jet p τ) :=
  (freq p c).map fun j => algebraMap _ _ (f i j v k l)

private def shower (v : V) : Matrix r s (Vapor p a b τ) :=
  .of fun k l => (realize a b (spritz τ c f v k l)).choose

private lemma eval_shower (v : V) (k l q i hi) :
    eval q i hi (shower a b τ c f v k l) =
      algebraMap _ _ (f i (freq p c q) v k l) :=
  (realize a b (spritz τ c f v k l)).choose_spec.2 q i hi

private def rain : V →ₗ[ℚ_[p]] Matrix r s (Vapor p a b τ) where
  toFun := shower a b τ c f
  map_add' _ _ := by ext; simp [eval_shower]
  map_smul' _ _ := by
    ext; simp [eval_shower, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

private lemma rainMist (v : V) (k l) : HasMist (rain a b τ c f v k l) :=
  (realize a b (spritz τ c f v k l)).choose_spec.1

end

variable (A : Primary) (a b : ℝ) (τ : ℕ) (c : ℝ)

/-- De Rham column in white coordinates. Use for cutoff c ≥ b. -/
@[no_expose] def col :
    A.dR p →ₗ[ℚ_[p]] Matrix A.obj.ι Unit (Vapor p a b τ) :=
  rain a b τ c A.jetCol

/-- De Rham row in white coordinates. Use for cutoff c ≥ b. -/
@[no_expose] def row :
    Dual ℚ_[p] (A.dR p) →ₗ[ℚ_[p]] Matrix Unit A.obj.ι (Vapor p a b τ) :=
  rain a b τ c A.jetRow

variable (v : A.dR p) (l : Dual ℚ_[p] (A.dR p))

lemma eval_col (q i hi) :
    (col A a b τ c v).map (eval q i hi) =
      (A.jetCol i (freq p c q) v).map (algebraMap _ (Jet p τ)) :=
  Matrix.ext fun _ _ => eval_shower ..

lemma eval_row (q i hi) :
    (row A a b τ c l).map (eval q i hi) =
      (A.jetRow i (freq p c q) l).map (algebraMap _ (Jet p τ)) :=
  Matrix.ext fun _ _ => eval_shower ..

lemma hasMist_col (k u) : HasMist (col A a b τ c v k u) :=
  rainMist ..

lemma hasMist_row (u k) : HasMist (row A a b τ c l u k) :=
  rainMist ..

variable {b c}

lemma lt_freq {a} (h : b ≤ c) (q : Phase p) (i) (hi : i ∈ freqs p a b q) :
    i < freq p c q :=
  ((Finset.mem_Ico.mp hi).2).trans_le (freq_mono q h)

lemma row_col (h : b ≤ c) :
    row A a b τ c l * col A a b τ c v = (l v) • (1 : Matrix Unit Unit _) := by
  ext ⟨⟩ ⟨⟩ q i hi
  change ((row A a b τ c l * col A a b τ c v).map (eval q i hi)) () () = _
  rw [Matrix.map_mul, eval_row, eval_col, ← Matrix.map_mul, Matrix.map_apply,
    Primary.jetRow_col _ (lt_freq h q i hi), ← IsScalarTower.algebraMap_apply]
  simp [Algebra.smul_def]

lemma sum_col_row (h : b ≤ c)
    {κ : Type} [Fintype κ] (d : Basis κ ℚ_[p] (A.dR p)) :
    ∑ m, col A a b τ c (d m) * row A a b τ c (d.coord m) = 1 := by
  classical
  ext k k' q i hi
  rw [Matrix.sum_apply, map_sum]
  have hp := lt_freq h q i hi
  let M := (A.jetIso hp d).map (algebraMap _ (Jet p τ))
  refine Eq.trans (b := (M.val * M.inv) k k') ?_ (by simp [Matrix.one_apply])
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ((col A a b τ c (d m) * row A a b τ c (d.coord m)).map (eval q i hi)) k k' = _
  rw [Matrix.map_mul, eval_col, eval_row, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.map_apply, Matrix.map_apply, A.jetCol_basis hp, A.jetRow_basis hp]
  rfl

variable {a τ}

lemma matrix_ext {r s : Type*} {M N : Matrix r s (Vapor p a b τ)}
    (h : ∀ q i hi, M.map (eval q i hi) = N.map (eval q i hi)) :
    M = N :=
  Matrix.ext fun k l => ext fun q i hi => congrArg (fun A => A k l) (h q i hi)

variable (c)
variable {a' b' : ℝ} {τ' : ℕ} (h : Set.Ico a' b' ⊆ Set.Ico a b) (hτ : τ' ≤ τ)

lemma shorten_col :
    (col A a b τ c v).map (shorten h hτ) = col A a' b' τ' c v := by
  ext k u q i hi
  rw [Matrix.map_apply, eval_shorten]
  change Jet.trunc hτ (((col A a b τ c v).map (eval q i (freqs_subset h q hi))) k u) =
    ((col A a' b' τ' c v).map (eval q i hi)) k u
  rw [eval_col, eval_col, Matrix.map_apply, Matrix.map_apply, AlgHom.commutes]

lemma shorten_row :
    (row A a b τ c l).map (shorten h hτ) = row A a' b' τ' c l := by
  ext u k q i hi
  rw [Matrix.map_apply, eval_shorten]
  change Jet.trunc hτ (((row A a b τ c l).map (eval q i (freqs_subset h q hi))) u k) =
    ((row A a' b' τ' c l).map (eval q i hi)) u k
  rw [eval_row, eval_row, Matrix.map_apply, Matrix.map_apply, AlgHom.commutes]

open Filter

lemma eventually_matrixMist {r s : Type*} [Finite r] [Finite s]
    (M : Matrix r s (Vapor p a b τ)) (h : ∀ k l, HasMist (M k l)) :
    ∀ᶠ n : ℕ in atTop, ∃ X : Matrix r s (Mist p),
      (p ^ n : Vapor p a b τ) • M = X.map (ofMist p a b τ) := by
  have hm : ∀ᶠ n : ℕ in atTop, ∀ k l, ∃ x,
      p ^ n * M k l = ofMist p a b τ x :=
    eventually_all.mpr fun k => eventually_all.mpr (h k)
  filter_upwards [hm] with n hn
  choose x hx using hn
  exact ⟨.of x, Matrix.ext hx⟩

end Vapor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
