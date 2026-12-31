module

public import OAI.ArithmeticGeometry.Langlands.Monodromy.MonodromyAPI
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.InterpolationCore
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Galois.BK
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Standard
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Criterion
import OAI.ArithmeticGeometry.Langlands.PeriodRR.StandardEnd
import OAI.ArithmeticGeometry.Langlands.PeriodRR.Action.Simple

/-!
# Core monodromy argument on the period rings

Apply the monodromy theorem on cocycles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open NumberTheory.Langlands

namespace Galois

open _root_.Matrix Filter Topology Coords

variable [PeriodRings] [PeriodRingFacts]
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  (π : G →* Gp p)

local notation "P" => BdR.pair p
local notation "ι" => algebraMap (BSt p) (BdR p)
local notation "η" => algebraMap ℚ_[p] (BdR p)

local notation "D" => action π

variable {i : Type} [Fintype i] [DecidableEq i]

variable {c : G → Matrix i i (BdR p)}

theorem potential_integral (crit : Criterion π)
    (hc : ∀ g, Lives ((P).A ⊓ (P).O) (c g))
    {T} (ht : GoodMat (P).O T) (he : ∀ g, (D).Arrow g c 1 T) :
    (D).Potential c := by
  obtain ⟨ρ,hρ⟩ := represent_matrix π hc ⟨T,ht.unit,he⟩
  let f := algebraMap (BdRPlus p) (BdR p)
  obtain ⟨A,hu,ha⟩ := GoodMat.lift (f := f) ht.inv (BdRPlus.injective p)
  have hA (g) :
      (ρ g).map (algebraMap _ (BdRPlus p)) * A.map (fun x => π g • x) = A := by
    apply map_inj_mat (f := f) (BdRPlus.injective p)
    have h1 : ((ρ g).map (algebraMap _ (BdRPlus p))).map f = c g := by
      rw [← hρ]
      exact Matrix.ext fun i j => (IsScalarTower.algebraMap_apply _ _ _ (ρ g i j)).symm
    have h2 : (A.map (fun x => π g • x)).map f = (A.map f).map ((D).σ g) :=
      Matrix.ext fun i j => (BdR.smul_plus _ (A i j)).symm
    rw [Matrix.map_mul, h1, h2, ha]
    exact ((he g).inv ht.unit).period
  let θ := (BdRPlus.theta p).toRingHom
  have hB (g) :
      (ρ g).map (algebraMap _ (Cp p)) * (A.map θ).map (fun x => π g • x) = A.map θ := by
    have h1 : ((ρ g).map (algebraMap _ (BdRPlus p))).map θ =
        (ρ g).map (algebraMap _ (Cp p)) :=
      Matrix.ext fun i j => (BdRPlus.theta p).commutes (ρ g i j)
    have h2 : (A.map (fun x => π g • x)).map θ = (A.map θ).map (fun x => π g • x) :=
      Matrix.ext fun i j => BdRPlus.theta_smul _ (A i j)
    rw [← h1, ← h2, ← Matrix.map_mul, hA]
  obtain ⟨M,hM,h⟩ := crit ρ _ (hu.map θ).isUnit hB
  have hm := GoodMat.range (UnitMat.iff.mpr hM) (ι)
  refine Action.Potential.of_frame hm.inv (h.mono fun g hg => ?_)
  have h1 : ((ρ g).map (algebraMap _ (BSt p))).map (ι) = c g := by
    rw [← hρ]
    exact Matrix.ext fun i j => (IsScalarTower.algebraMap_apply _ _ _ (ρ g i j)).symm
  have h2 : (M.map (fun x => π g • x)).map (ι) = (M.map (ι)).map ((D).σ g) :=
    Matrix.ext fun i j => (σ_map π g (M i j)).symm
  apply Action.Arrow.inv _ hm.unit
  exact .of_period (by rw [← h1, ← h2, ← Matrix.map_mul, hg])

variable [IsTopologicalGroup G] [CompactSpace G] [SemistableExtension]

theorem laws (hπ : Continuous π) (inj : Function.Injective π)
    (op : IsOpen (π.range : Set (Gp p))) (crit : Criterion π)
    (seeds : ∀ n : ℕ, 0 < n → ∃ x, Standard.Seed p n x) :
    (D).Laws where
  standard n _ d := by
    obtain ⟨x,hx⟩ := seeds n (Nat.pos_of_ne_zero (NeZero.ne n))
    obtain ⟨F,hF⟩ := Standard.frame hx d
    exact ⟨_, (GoodMat.range hF.unit _).mono (cris_le p), hF.order,
      fun g => hF.action (π g), hF.generate⟩
  sen hc _ ht he := potential_integral π crit hc ht he
  bk hc hf hp z hz := bk π hπ inj op hc hf hp z hz

theorem monodromy [PeriodPairExtension] (hπ : Continuous π) (inj : Function.Injective π)
    (op : IsOpen (π.range : Set (Gp p))) (crit : Criterion π)
    (seeds : ∀ n : ℕ, 0 < n → ∃ x, Standard.Seed p n x)
    (X : FRep ℚ_[p] G) (h : X.DRAdmissible π) :
    X.PotStAdmissible π := by
  let b := Module.finBasis ℚ_[p] X
  obtain ⟨E⟩ := PeriodPairExtension.nonempty p
  have L := laws π hπ inj op crit seeds
  exact pot_of_potential π X b <| (Action.solve L E
    (fun _ _ _ => (BdR.affine p).algebraMap_mem _) (framed π X b h)).potential

end Galois

open FF

theorem proveMonodromy [Theory] [Theta] [TLaws] [ScalarTheory]
    [PeriodRings] [PeriodRingFacts] [PeriodPairExtension] [PeriodRealization]
    [CriterionWitness] [SemistableExtension] :
    Monodromy where
  pot_st π hπ inj op := Galois.monodromy π hπ inj op
    (CriterionWitness.criterion π hπ inj op) Realize.seeds

end OAI.ArithmeticGeometry.Langlands.PeriodRR
