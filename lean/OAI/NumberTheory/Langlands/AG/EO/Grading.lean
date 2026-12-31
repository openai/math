module

public import OAI.NumberTheory.Langlands.AG.EO.Basic
public import OAI.NumberTheory.Langlands.AG.Carries
public import OAI.NumberTheory.Langlands.AG.Op.HomogeneousPart
import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-!
# Homogeneous projections on EO
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace EO
open Space locus

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {s : Set X.Pt}

/-- Degree projection, intended for `s` closed. -/
def part [BM (Space k)] [Biv (Space k)] (i : ℤ) : EO G s →ₗ[ℚ] EO G s :=
  Classical.epsilon fun F => ∀ (t : Test G s) a, eval t (F a) = (eval t a).part i

def FiniteParts [BM (Space k)] [Biv (Space k)] (a : EO G s) : Prop :=
  ∃ f : Finset ℤ, ∀ i ∉ f, part i a = 0

lemma Test.closed (t : Test G s) (hs : IsClosed s) : IsClosed t.locus :=
  t.surj.fpqc.quotient_pt.isClosed_preimage.mp (t.cart ▸ hs.preimage (continuous_ptMap t.f))

end EO
namespace EO
open Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  {X : Space k} {G : GD X} {s : Set X.Pt}

lemma eval_part (hs : IsClosed s) (t : Test G s) (i : ℤ) (a) :
    eval t (part i a) = (eval t a).part i := by
  let b (a : EO G s) : EO G s := mk (fun t => (eval t a).part i) (by
    intro t u f e g sq
    rw [Op.part_base _ (Carries.of_closed (u.closed hs)).rep, base a e sq])
  let F : EO G s →ₗ[ℚ] EO G s := {
    toFun := b
    map_add' a b' := ext fun u => Op.part_add (Carries.of_closed (u.closed hs)).rep _ _ _
    map_smul' r a := ext fun u => Op.part_smul (Carries.of_closed (u.closed hs)).rep _ _ _
  }
  exact Classical.epsilon_spec (p := fun F : EO G s →ₗ[ℚ] EO G s =>
    ∀ t a, eval t (F a) = (eval t a).part i)
    ⟨F,fun _ _ => rfl⟩ t a

lemma part_degree (hs : IsClosed s) (i : ℤ) (a : EO G s) :
    HasDegree (part i a) i := by
  intro t
  rw [eval_part hs]
  exact Op.part_degree _ (Carries.of_closed (t.closed hs)).rep i

lemma part_ext (hs : IsClosed s) {a b : EO G s} (h : ∀ i, part i a = part i b) : a = b :=
  ext fun t => Op.part_ext (Carries.of_closed (t.closed hs)).rep fun i => by
    rw [← eval_part hs, ← eval_part hs, h]

lemma HasDegree.part_self {a : EO G s} {i} (ha : HasDegree a i) (hs : IsClosed s) :
    part i a = a :=
  ext fun t => (eval_part hs t i a).trans ((ha t).part_self (Carries.of_closed (t.closed hs)).rep)

lemma HasDegree.part_zero {a : EO G s} {i j} (ha : HasDegree a i) (hs : IsClosed s) (h : j ≠ i) :
    part j a = 0 :=
  ext fun t => (eval_part hs t j a).trans ((ha t).part_zero (Carries.of_closed (t.closed hs)).rep h)

lemma sum_part (hs : IsClosed s) (a : EO G s) (f : Finset ℤ) (h : ∀ i ∉ f, part i a = 0) :
    ∑ i ∈ f, part i a = a :=
  part_ext hs fun i => by
    rw [map_sum, Finset.sum_eq_single i]
    · exact (part_degree hs i a).part_self hs
    · exact fun j _ ne => (part_degree hs j a).part_zero hs ne.symm
    · intro hi; rw [h i hi,map_zero]

variable {Y : Space k} {H : GD Y} {t : Set Y.Pt} {f : Y ⟶ X}

lemma pull_part (m : GD.Map H G f) (hs : IsClosed s) (e : ptMap f ⁻¹' s = t)
    (i : ℤ) (a : EO G s) : pull m e (part i a) = part i (pull m e a) :=
  ext fun u => (eval_part hs (u.post m e) i a).trans
    (eval_part (e ▸ hs.preimage (continuous_ptMap f)) u i (pull m e a)).symm

lemma FiniteParts.pull {a : EO G s} (ha : FiniteParts a) (m : GD.Map H G f)
    (hs : IsClosed s) (e : ptMap f ⁻¹' s = t) : FiniteParts (pull m e a) := by
  obtain ⟨g,h⟩ := ha
  exact ⟨g,fun i hi => by rw [← pull_part m hs, h i hi,map_zero]⟩

end EO
end OAI.NumberTheory.Langlands.AG
