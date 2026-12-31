module

public import OAI.NumberTheory.Langlands.PeriodPair
public import OAI.NumberTheory.Langlands.FRep
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Coords
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Action.Cocycle

/-!
# Action for Galois groups

Relating `BdR` and `BSt` admissibility to the cocycle formalism.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

namespace Galois

open NumberTheory.Langlands

open _root_.Matrix Filter Topology Coords

variable [PeriodRings] [PeriodRingFacts]
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  (π : G →* Gp p)

local notation "P" => BdR.pair p
local notation "ι" => algebraMap (BSt p) (BdR p)
local notation "η" => algebraMap ℚ_[p] (BdR p)

omit [PeriodRingFacts] in
theorem cris_le (p : ℕ) [Fact p.Prime] :
    (algebraMap (BCris p) (BdR p)).range ≤ (algebraMap (BSt p) (BdR p)).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_, (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩

theorem constants (p : ℕ) [Fact p.Prime] :
    (algebraMap ℚ_[p] (BdR p)).range = (BdR.pair p).A ⊓ (BdR.pair p).O := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨(BdR.affine p).algebraMap_mem x, _, (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩
  · rintro x ⟨ha,hi⟩
    obtain ⟨y,hy,rfl⟩ := BdR.mem_affine.mp ha
    obtain ⟨a,rfl⟩ := BCris.constants y hy hi
    exact ⟨a, IsScalarTower.algebraMap_apply _ _ _ _⟩

def action : Action P G where
  σ g := MulSemiringAction.toRingHom _ _ (π g)
  map_aff g _ hx := BdR.smul_mem_affine (π g) hx
  map_int g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_, (BdR.smul_plus (π g) x).symm⟩
  S := (ι).range
  le := by
    intro x hx
    obtain ⟨y,-,rfl⟩ := BdR.mem_affine.mp hx
    exact cris_le p ⟨_,rfl⟩
  small := 𝓝 1
  map_t g d := by
    rw [map_zpow₀, BdR.pair_t]
    change _ / (π g • BdR.t p) ^ d ∈ _
    rw [BdR.smul_t, Algebra.smul_def, ← div_zpow, mul_comm,
      ← div_div, div_self (BdR.t_ne_zero p), one_div, ← map_inv₀, ← map_zpow₀,
      IsScalarTower.algebraMap_apply _ (BdRPlus p)]
    exact ⟨_, rfl⟩

local notation "D" => action π

variable {i : Type} [Fintype i] [DecidableEq i]

theorem σ_apply (g) (x) : (D).σ g x = π g • x := rfl

theorem σ_base (g) (x) : (D).σ g (η x) = η x :=
  smul_algebraMap _ _

variable (X : FRep ℚ_[p] G) (b : Module.Basis i ℚ_[p] X)

theorem framed (h : X.DRAdmissible π) :
    (D).Framed (mat (BdR p) X b) := by
  obtain ⟨M,hu,hm⟩ :=
    unit_of_span ((adm_iff X b (BdR.rep π) (D).σ (fun _ _ => rfl)).mp h)
  exact ⟨_, hu.inv, fun g => (Action.Arrow.of_period (Matrix.ext fun i j =>
    congrFun (hm j g) i)).inv hu⟩

omit [PeriodRingFacts] [TopologicalSpace G] in
theorem map_mat (g) :
    (mat (BSt p) X b g).map (ι) = mat (BdR p) X b g :=
  Matrix.ext fun i j => (IsScalarTower.algebraMap_apply _ _ _ (X.toMatrix b g i j)).symm

theorem σ_map (g) (x) : (D).σ g (ι x) = ι (π g • x) :=
  BdR.smul_st _ _

theorem σ_one (x) : (D).σ 1 x = x := by rw [σ_apply, map_one, one_smul]

theorem σ_mul (g h) (x) : (D).σ (g*h) x = (D).σ g ((D).σ h x) := by
  rw [σ_apply, σ_apply, σ_apply, map_mul, mul_smul]

theorem fixed_mat (g h) :
    (mat (BdR p) X b h).map ((D).σ g) = mat (BdR p) X b h :=
  Matrix.ext fun i j => σ_base π g (X.toMatrix b h i j)

def act (g) {j : Type} (M : Matrix i j (BdR p)) :=
  mat (BdR p) X b g * M.map ((D).σ g)

variable {j : Type}

theorem act_one (M : Matrix i j (BdR p)) : act π X b 1 M = M := by
  rw [act, mat, map_one, map_one_mat, Matrix.one_mul]
  exact Matrix.ext fun i j => σ_one π (M i j)

theorem act_mul (g h) (M : Matrix i j (BdR p)) :
    act π X b (g*h) M = act π X b g (act π X b h M) := by
  have : M.map ((D).σ (g*h)) = (M.map ((D).σ h)).map ((D).σ g) :=
    Matrix.ext fun i j => σ_mul π g h (M i j)
  rw [act, act, act, Matrix.map_mul, fixed_mat, this]
  simp only [mat, map_mul, Matrix.map_mul, Matrix.mul_assoc]

def stabilizer (M : Matrix i j (BdR p)) : Subgroup G where
  carrier := {g | act π X b g M = M}
  one_mem' := act_one π X b M
  mul_mem' := by
    intro g h
    simp only [Set.mem_ofPred]
    intro hg hh
    rw [act_mul,hh,hg]
  inv_mem' := by
    intro g
    simp only [Set.mem_ofPred]
    intro hg
    have := (act_mul π X b g⁻¹ g M).symm
    rwa [hg, inv_mul_cancel, act_one] at this

theorem pot_of_potential [IsTopologicalGroup G] (hp : (D).Potential (mat (BdR p) X b)) :
    X.PotStAdmissible π := by
  obtain ⟨k, _, _, x,y,hx,hy,hu,h⟩ := hp
  let H := stabilizer π X b x
  have ho : (H : Set G) ∈ 𝓝 (1 : G) := h.mono fun _ hg => hg.1.period
  obtain ⟨M,hM⟩ := Lives.lift (f := ι) hx
  obtain ⟨N,hN⟩ := Lives.lift (f := ι) hy
  have hmn : M * N = 1 := by
    apply map_inj_mat (BSt.injective p)
    rw [Matrix.map_mul, map_one_mat, hM, hN, hu]
  refine ⟨H, H.isOpen_of_mem_nhds ho, ?_⟩
  let σ (g : H) := MulSemiringAction.toRingHom _ (BSt p) (π g)
  apply adm_cols (X.comp H.subtype) b (BSt.rep (π.comp H.subtype)) σ (fun _ _ => rfl) hmn
  intro g
  change mat (BSt p) X b g * M.map (σ g) = M
  have : (M.map (σ g)).map (ι) = (M.map (ι)).map ((D).σ g) :=
    Matrix.ext fun i j => (σ_map π g (M i j)).symm
  apply map_inj_mat (BSt.injective p)
  rw [Matrix.map_mul, this, hM, map_mat]
  exact g.property

end Galois
end OAI.ArithmeticGeometry.Langlands.PeriodRR
