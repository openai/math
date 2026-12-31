module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Twist
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse
public import OAI.NumberTheory.Langlands.FRep.Artin

import OAI.NumberTheory.Langlands.FRep.GermTransport

/-!
# P9 art:common (coefficient field)

Statement on a given family. Arithmetic goal: if healthy, then common.
Geometric goal: for correspondences produce the family and prove healthy.
Use canonical periods & WD.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Langlands

open Langlands.FRep

section

variable {k H G : Type} [Field k] [Group H] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  (X : FRep k (H × G))

def carry (h : H) : Module.End k (down X).Germ :=
  postGerm (act X h).toLinearMap (.of_forall (act X h).comm)

def jointMap (q : H × G) : Module.End k (down X).Germ :=
  carry X q.1 ∘ₗ (down X).germRep q.2

lemma jointMap_germ (q c) :
    jointMap X q ((down X).germ c) = (down X).germ
      (fun a => X.ρ q (c (q.2⁻¹ * a * q.2))) := by
  obtain ⟨h,g⟩ := q
  simp_rw [jointMap, carry, LinearMap.comp_apply, germRep_germ, postGerm_germ, together]
  rfl

def joint : Representation k (H × G) (down X).Germ where
  toFun := jointMap X
  map_one' := LinearMap.ext fun z => by
    induction z using Germ.inductionOn
    simp [jointMap_germ]
  map_mul' q r := LinearMap.ext fun z => by
    induction z using Germ.inductionOn
    simp [jointMap_germ,mul_assoc]

lemma joint_right (g z) : joint X (1,g) z = (down X).germRep g z := by
  induction z using Germ.inductionOn
  rw [germRep_germ]
  exact jointMap_germ ..

lemma joint_left (h z) : joint X (h,1) z = carry X h z := by
  change carry X h ((down X).germRep 1 z) = _
  rw [map_one]
  rfl

end

variable [PeriodRings]
  {F H : Type} [Field F] [NumberField F] [Group H]
  (p : ℕ) [Fact p.Prime]
  {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Algebra ℚ_[p] k]
  (X : FRep k (H × AbsGal F))

abbrev pool := (down X).selmerTowerSpace p ∅

@[instance_reducible]
def tower : Model k (H × AbsGal F) := Model.of <|
  (joint X).subrepresentation (pool p X) fun q z hz =>
    (down X).postGerm_mem_selmerTowerSpace p ∅ (act X q.1).toLinearMap
      (.of_forall (act X q.1).comm)
      ((down X).selmerTower p ∅ q.2 ⟨z,hz⟩).property

lemma tower_apply (q z) :
    ((tower p X).ρ q z).val = joint X q z.val := rfl

lemma along_tower :
    (tower p X).ρ.along (MonoidHom.inr ..) = (down X).selmerTower p ∅ :=
  DFunLike.ext _ _ fun g => LinearMap.ext fun z => Subtype.ext (joint_right X g z.val)

section

variable [TopologicalSpace H]

lemma admissible_tower (h : ((down X).selmerTower p ∅).Admissible) :
    (tower p X).ρ.Admissible := by
  have hh : ((tower p X).ρ.along (MonoidHom.inr ..)).Admissible := by rwa [along_tower]
  intro S hS
  let T := S.comap (MonoidHom.inr ..)
  have := hh T (hS.preimage (continuous_const.prodMk continuous_id))
  have hle : (tower p X).ρ.fixed S ≤ ((tower p X).ρ.along (MonoidHom.inr ..)).fixed T :=
    fun _ hx g => hx ⟨(1,g.val), g.property⟩
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective hle)

variable [DiscreteTopology H]

open Topology in
lemma smooth_tower : (tower p X).ρ.Smooth := by
  intro z
  have h₁ : ∀ᶠ q : H × AbsGal F in 𝓝 1, q.1 = 1 :=
    (continuous_fst.tendsto (1 : H × AbsGal F)).eventually (show ∀ᶠ x : H in 𝓝 1, x = 1 by
      rw [nhds_discrete]; simp)
  filter_upwards [h₁, (continuous_snd.tendsto (1 : H × AbsGal F)).eventually
    ((down X).smooth_selmerTower p ∅ z)] with q hq he
  rcases q with ⟨h,g⟩
  change h = 1 at hq
  subst h
  exact (Subtype.ext (joint_right X g z.val)).trans he

lemma sound_tower (h : ((down X).selmerTower p ∅).Admissible) :
    (tower p X).Sound :=
  ⟨smooth_tower p X, admissible_tower p X h⟩

end

variable {K : Type} [Field K] [NumberField K] (i : ClosureHom F K)

def levelAct (h : H) : ((down X).galRes i).Hom ((down X).galRes i) :=
  FRep.Hom.mk' _ _ (act X h).toLinearMap (fun g => (act X h).comm (i.galMap g))

omit [PeriodRings] in
lemma joint_left_galAt (h z) :
    joint X (h,1) ((down X).galAtGerm i z) =
      (down X).galAtGerm i ((levelAct X i h).pushH1 z) := by
  apply ((down X).galResGerm_bijective i).1
  rw [galResGerm_at, joint_left]
  exact resGerm_rep_post i.galMap.toMonoidHom i.galMap.continuous (levelAct X i h)
    (.of_forall (act X h).comm) ((down X).galResGerm_at i z)

end OAI.NumberTheory.Langlands.BlochKato.Poly

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Family

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

variable [PeriodRings] (Y : Family E F H)

/-- Required local representations. -/
def shadows : Shadows E (H × AbsGal F) := fun v => tower v.p.val (Y.M v)

variable [TopologicalSpace H] [LocalWDData]

structure Common : Prop where
  healthy : Y.Healthy
  continuous : ∀ v, (Y.M v).IsContinuous
  twist (x : View E) (χ : FRep ℂ (H × AbsGal F)) :
    χ.OpenKer → (Y.twist x χ).Geometric ∧ (Y.twist x χ).HasWeight x.ι (-1)
  existence : ∃ s, Y.shadows.Realizes s
  uniqueness : ∀ s t, Y.shadows.Realizes s → Y.shadows.Realizes t → s.Iso t
  multiplicity : ∀ s, Y.shadows.Realizes s →
    ∀ (x : View E) (χ : FRep ℂ (H × AbsGal F)),
      χ.OpenKer → ((s.map x.foot).mult χ : ℤ) = Y.order x χ

end Family

def CommonTheorem [PeriodRings] [LocalWDData] : Prop :=
  ∀ {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ∀ Y : Family E F H, Y.Healthy → Y.Common

end OAI.NumberTheory.Langlands.BlochKato.Poly
