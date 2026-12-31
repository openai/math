module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Fil
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue

/-! # Integral maps and extension to rational scalars -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory RAdic

/-- Morphism from integral cohomology. -/
structure SeedMap (ℓ : ℕ) [Fact ℓ.Prime] (X : Spc)
    {K : Type} [Field K] [Algebra ℚ_[ℓ] K] (B : GAlg K) where
  run (i) : (co etale ℓ X i).lim →+ B i
  one (a : ℤ_[ℓ]) :
    run 0 (a • intOne etale ℓ X) = (algebraMap ℚ_[ℓ] K a) • B.one
  cup {i j k} (e : i+j=k) (x y) :
    run k ((intCup etale ℓ X e).lim x y) = B.cup e (run i x) (run j y)

namespace SeedMap

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc}
    {K : Type} [Field K] [Algebra ℚ_[ℓ] K] {B D : GAlg K} {i j k : ℕ}

local notation "H" => alg etale ℓ
local notation "M" => co etale ℓ
local notation "ι" => algebraMap ℚ_[ℓ] K

variable (F : SeedMap ℓ X B)

lemma smul (a : ℤ_[ℓ]) (x) : F.run i (a • x) = ι a • F.run i x := by
  have h : (intCup etale ℓ X (zero_add i)).lim (intOne etale ℓ X) x = x :=
    Tower.lim.ext' fun n => (Residue.alg etale (ℓ^(n+1)) X).one_cup _ (x.val n)
  have e := F.cup (zero_add i) (a • intOne etale ℓ X) x
  rwa [map_smul,LinearMap.smul_apply,h,F.one,
    map_smul (B.cup _),LinearMap.smul_apply,GAlg.one_cup] at e

local notation "jZ" => RingHom.comp (algebraMap ℚ_[ℓ] K) (algebraMap ℤ_[ℓ] ℚ_[ℓ])

def lin (i) : ℚ_[ℓ] →ₛₗ[jZ] (M X i).lim →ₛₗ[jZ] B i :=
  let f : (M X i).lim →ₛₗ[jZ] B i := { F.run i with map_smul' := F.smul }
  { toFun := fun a => ι a • f
    map_add' := fun _ _ => by rw [map_add,add_smul]
    map_smul' := fun _ _ => by rw [Algebra.smul_def,map_mul,mul_smul]; rfl }

def rat (i) : H X i →ₛₗ[ι] B i :=
  let g := TensorProduct.lift (F.lin i)
  { g with
    map_smul' := by
      intro a x
      revert x
      suffices ∀ x, g (a • x) = ι a • g x from this
      intro x
      induction x with
      | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
      | tmul b y =>
        rw [TensorProduct.smul_tmul',smul_eq_mul]
        change ι (a*b) • F.run i y = ι a • ι b • F.run i y
        rw [map_mul,mul_smul] }

lemma rat_of (x) : F.rat i ((M X i).of x) = F.run i x := by
  change ι 1 • F.run i x = _
  rw [map_one,one_smul]

def gen (i) (x : (M X i).lim) : (H X).baseChange K i :=
  (H X).inc K ((M X i).of x)

def linK (i) : (H X).baseChange K i →ₗ[K] B i := HTheory.extendSL (F.rat i)

lemma linK_gen (x) : F.linK i (gen i x) = F.run i x := by
  change (1 : K) • F.rat i ((M X i).of x) = _
  rw [one_smul,rat_of]

lemma induction {P : (H X).baseChange K i → Prop}
    (g : ∀ x, P (gen i x))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : K) x, P x → P (a • x)) (z) :
    P z := by
  refine GAlg.baseChange_induction ?_ add smul z
  intro x
  obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
  rw [GAlg.inc_smul]
  exact smul _ _ (g _)

lemma cup_gen (e : i+j=k) (x y) :
    ((H X).baseChange K).cup e (gen i x) (gen j y) =
      gen k ((intCup etale ℓ X e).lim x y) := by
  unfold gen; rw [← GAlg.inc_cup,RAdic.cup,Tower.Pair.Q_of]

def extend : ((H X).baseChange K).Hom B where
  f := F.linK
  map_one := by
    change F.linK 0 (gen 0 (intOne etale ℓ X)) = _
    rw [linK_gen]
    simpa using F.one 1
  map_cup e x y := by
    induction x using induction with
    | g x =>
      induction y using induction with
      | g y => rw [cup_gen,linK_gen,linK_gen,linK_gen,F.cup]
      | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
      | smul _ _ h => rw [map_smul,map_smul,h,map_smul,map_smul]
    | add _ _ h g => simp only [map_add,LinearMap.add_apply,h,g]
    | smul _ _ h => simp only [map_smul,LinearMap.smul_apply,h]

lemma extend_gen (x) : F.extend i (gen i x) = F.run i x := F.linK_gen _

lemma pull_gen (f : Y ⟶ X) (i x) :
    (pull etale ℓ f).baseChange K i (gen i x) =
      gen i ((intPull etale ℓ f i).lim x) := by
  unfold gen
  rw [GAlg.Hom.baseChange_inc,pull_apply,Tower.Hom.Q_of]

lemma natural (G : SeedMap ℓ Y D) (f : Y ⟶ X) (h : B i →ₗ[K] D i)
    (w : ∀ x, h (F.run i x) = G.run i ((intPull etale ℓ f i).lim x))
    (x) : h (F.extend i x) = G.extend i ((pull etale ℓ f).baseChange K i x) := by
  induction x using induction with
  | g x => rw [extend_gen,pull_gen,extend_gen,w]
  | add _ _ a b => simp only [map_add,a,b]
  | smul _ _ a => simp only [map_smul,a]

end SeedMap

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
