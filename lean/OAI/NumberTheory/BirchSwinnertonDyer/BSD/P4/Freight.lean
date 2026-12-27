module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Wind
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Cargo closure

Extend the path and primary results to arbitrary finite sums of
tensors, quotients, etc. Here a quotient of a sum is expressed by
a family of integral matrices with jointly spanning images.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Columns Passport P2 P3
open scoped _root_.Matrix Kronecker

variable {R : Realization} [R.World] {P Q : SectorRep}

/-- Jointly surjective via sector-compatible integral matrices. -/
theorem Passport.Cargo.span {ι : Type*} {T : ι → SectorRep}
    (h : ∀ i, Cargo R (T i)) (M : ∀ i, Matrix (T i).ι Q.ι ℤ)
    (hm : ∀ i p n γ, (T i).G p n γ * (M i).castInt (ZMod (p.val ^ n)) =
      (M i).castInt (ZMod (p.val ^ n)) * Q.G p n γ)
    (surj : (⨆ i, LinearMap.range (M i).vecMulLinear) = ⊤) :
    Cargo R Q := by
  intro v
  rw [← mem_air]
  apply (show ⊤ ≤ air R Q ∅ from ?_) (Submodule.mem_top)
  rw [← surj]
  refine iSup_le fun i => ?_
  rintro _ ⟨x,rfl⟩
  exact (h i x).map (M i) (hm i) (by simp)

namespace Columns

/-- Tensor sector gauge. -/
abbrev SectorRep.tensor (P Q : SectorRep) : SectorRep where
  ι := .prod P.ι Q.ι
  G p n γ := P.G p n γ ⊗ₖ Q.G p n γ
  unit p n γ := by
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (P.unit p n γ)
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (Q.unit p n γ)
    refine isUnit_iff_exists_inv.mpr ⟨a ⊗ₖ b, ?_⟩
    rw [← Matrix.mul_kronecker_mul, ha, hb, Matrix.one_kronecker_one]
  lc p n := ((P.lc p n).prodMk (Q.lc p n)).comp (fun z => z.1 ⊗ₖ z.2)

private theorem dye_tensor {m : ℕ} {S : Type*} [Ring S]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : Matrix ι ι (ZMod m)) (h : Matrix κ κ (ZMod m))
    (a : ι → Dots S m) (b : κ → Dots S m) :
    (fun i : ι × κ => (a ᵥ* g.map (dye S m)) i.1 * (b ᵥ* h.map (dye S m)) i.2) =
      (fun i => a i.1 * b i.2) ᵥ* (g ⊗ₖ h).map (dye S m) := by
  funext i
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul]
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_assoc, (dye_commute S m (g u i.1) (b v)).left_comm, mul_assoc]

private theorem Files.tensor {m : ℕ} {k l : Pole} {t : Trial}
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : ArchSector → Matrix ι ι (ZMod m)} {H : ArchSector → Matrix κ κ (ZMod m)}
    {u : ι → Notes R t} {v : κ → Notes R t}
    (h : Files k m G u) (g : Files l m H v) :
    Files (k+l) m (fun γ => G γ ⊗ₖ H γ) fun i => u i.1 * v i.2 := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  refine ⟨fun i => a i.1 * b i.2, fun i => (ha _).mul (hb _), fun y => ?_⟩
  simp only [LocallyConstant.coe_mul, Pi.mul_apply, map_mul]
  rw [← dye_tensor _ _ (fun i => drip m (a i)) (fun i => drip m (b i)), ← ea, ← eb]

/-- Flying is closed under tensor product (plain version). -/
theorem Fly.tensor {a : P.ι → ℤ} {b : Q.ι → ℤ}
    (h : Fly R P a ∅) (g : Fly R Q b ∅) :
    Fly R (P.tensor Q) (fun i => a i.1 * b i.2) ∅ := by
  obtain ⟨c,hc,k,hk,u,h⟩ := h
  obtain ⟨d,hd,l,hl,v,g⟩ := g
  refine ⟨_, add_nonneg hc hd, _, add_nonneg hk hl, fun t y i => u t y i.1 * v t y i.2,
    ?_, ?_, by simp, ?_⟩
  · refine (h.light.mul g.light).subset ?_
    rintro t _ ⟨y,i,rfl⟩
    exact ⟨_,⟨y,i.1,rfl⟩,_,⟨y,i.2,rfl⟩,rfl⟩
  · intro t y i
    rw [Trial.α_add, Int.cast_mul,
      ← sub_add_sub_cancel _ (u t y i.1 * (b i.2 : Notes R t)), ← mul_sub, ← sub_mul]
    exact (Hush.mul_left (h.paid _ _ _) (g.echo ..)).add <|
      ((h.echo ..).int _).mono (le_add_of_nonneg_right (t.α_nonneg hd))
  · intro t y p n hn
    rw [Trial.β_add]
    exact (h.files _ _ _ _ hn).tensor (g.files _ _ _ _ hn)

end Columns

theorem Passport.Cargo.tensor (h : Cargo R P) (g : Cargo R Q) :
    Cargo R (P.tensor Q) := by
  intro v
  rw [← mem_air]
  change P.ι × Q.ι → ℤ at v
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : Pi.single i (v i) =
      fun j => (Pi.single i.1 (v i) : _ → ℤ) j.1 * (Pi.single i.2 1 : _ → ℤ) j.2 := by
    ext j
    by_cases k : j.2 = i.2 <;> simp [Pi.single_apply, Prod.ext_iff, k]
  rw [e]
  exact (h _).tensor (g _)

/-- Trivial gauges, e.g. empty tensor product. -/
abbrev Columns.SectorRep.triv (ι : Shape) : SectorRep where
  ι := ι
  G _ _ _ := 1
  unit _ _ _ := isUnit_one
  lc _ _ := .const _

theorem Passport.Cargo.triv (ι : Shape) : Cargo R (.triv ι) := by
  intro v
  refine ⟨0, le_rfl, 0, le_rfl, fun t _ i => (v i : Notes R t), ?_, ?_, by simp, ?_⟩
  · refine (Light.iUnion _ (fun i => Light.cast (v i))).subset ?_
    rintro t _ ⟨_,i,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,rfl⟩
  · intro t y i; rw [sub_self]; exact .zero
  · intro t y p n _
    rw [Trial.β_zero]
    refine ⟨fun i => (v i : Op (R.sWire t.x)), fun i => ?_, fun z => ?_⟩
    · simpa using (SharedCat.Motion.Admits.one (F:=R.sWire t.x)).zsmul (v i)
    · change _ = _ ᵥ* (1 : Matrix _ _ _).map _
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
      funext i
      exact congrArg _ (map_intCast (LocallyConstant.evalRingHom z) (v i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
