module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CostRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BanEvalImpl.Impl

/-!
# Real rank of arrows

Here the source has finite dimension, and we use the dimension of the image
in the underlying abelian category. In this situation it agrees with the
rank by closure (in particular, it controls the cost of shrinking).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
namespace BSD.P3.Vol.Ban
universe u
variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {X Y Z : Ban 𝕜 P}

/-- Real rank, to be used for finite source. -/
def arrowRank (f : X ⟶ Y) : ℝ := Vol.dim (image f.hom)

omit [P.Saturated] in
theorem arrowRank_nonneg (f : X ⟶ Y) : 0 ≤ arrowRank f := by
  unfold arrowRank Vol.dim
  split <;> positivity

theorem costRank (h : X.Finite) (f : X ⟶ Y) : IsCostRank f (arrowRank f) := by
  exact BanEvalImpl.costRank h f

theorem arrowRank_id (h : X.Finite) : arrowRank (𝟙 X) = X.dim := by
  exact BanEvalImpl.arrowRank_id h

variable (h : X.Finite)
include h

theorem arrowRank_eq_zero_iff (f : X ⟶ Y) : arrowRank f = 0 ↔ f = 0 :=
  (costRank h f).eq_zero_iff

theorem arrowRank_zero : arrowRank (0 : X ⟶ Y) = 0 :=
  (arrowRank_eq_zero_iff h _).mpr rfl

theorem arrowRank_add (f g : X ⟶ Y) : arrowRank (f+g) ≤ arrowRank f + arrowRank g :=
  (costRank h _).least ((costRank h _).growth.add (costRank h _).growth)

theorem arrowRank_neg (f : X ⟶ Y) : arrowRank (-f) = arrowRank f := by
  have b (g : X ⟶ Y) : arrowRank (-g) ≤ arrowRank g :=
    (costRank h _).least (costRank h _).growth.neg
  exact le_antisymm (b f) (by simpa using b (-f))

theorem arrowRank_sub (f g : X ⟶ Y) : arrowRank (f-g) ≤ arrowRank f + arrowRank g := by
  rw [sub_eq_add_neg]; exact (arrowRank_add h ..).trans (by rw [arrowRank_neg h])

theorem arrowRank_sub_comm (f g : X ⟶ Y) : arrowRank (f-g) = arrowRank (g-f) := by
  rw [←neg_sub,arrowRank_neg h]

theorem arrowRank_triangle (f g k : X ⟶ Y) :
    arrowRank (f-k) ≤ arrowRank (f-g) + arrowRank (g-k) := by
  simpa using arrowRank_add h (f-g) (g-k)

theorem abs_sub_arrowRank (f g : X ⟶ Y) : |arrowRank f - arrowRank g| ≤ arrowRank (f-g) := by
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add]
  · simpa using arrowRank_add h (f-g) g
  · rw [arrowRank_sub_comm h]
    simpa using arrowRank_add h (g-f) f

theorem arrowRank_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    arrowRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, arrowRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arrowRank_zero h]
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (arrowRank_add h ..).trans (by gcongr)

theorem arrowRank_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    arrowRank (f ≫ g) ≤ arrowRank f :=
  (costRank h _).least ((costRank h _).growth.post _)

theorem arrowRank_comp_le_right (k : Y.Finite) (f : X ⟶ Y) (g : Y ⟶ Z) :
    arrowRank (f ≫ g) ≤ arrowRank g :=
  (costRank h _).least ((costRank k _).growth.pre _)

theorem arrowRank_sub_comp (k : Y.Finite) (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    arrowRank (f ≫ g - f' ≫ g') ≤ arrowRank (f-f') + arrowRank (g-g') := by
  refine (arrowRank_triangle h _ (f' ≫ g) _).trans ?_
  rw [←Preadditive.sub_comp, ←Preadditive.comp_sub]
  exact add_le_add (arrowRank_comp_le_left h ..) (arrowRank_comp_le_right h k ..)

theorem arrowRank_le_source (f : X ⟶ Y) : arrowRank f ≤ X.dim := by
  simpa [arrowRank_id h] using arrowRank_comp_le_left h (𝟙 X) f

theorem arrowRank_le_target (k : Y.Finite) (f : X ⟶ Y) : arrowRank f ≤ Y.dim := by
  simpa [arrowRank_id k] using arrowRank_comp_le_right h k f (𝟙 Y)

theorem arrowRank_post_retract (f : X ⟶ Y) (i : Y ⟶ Z) (p : Z ⟶ Y) (ip : i ≫ p = 𝟙 Y) :
    arrowRank (f ≫ i) = arrowRank f :=
  le_antisymm (arrowRank_comp_le_left h ..)
    (by simpa [ip] using arrowRank_comp_le_left h (f ≫ i) p)

theorem arrowRank_pre_retract (k : Y.Finite) (i : Y ⟶ X) (p : X ⟶ Y)
    (ip : i ≫ p = 𝟙 Y) (f : Y ⟶ Z) :
    arrowRank (p ≫ f) = arrowRank f :=
  le_antisymm (arrowRank_comp_le_right h k ..)
    (by simpa [←Category.assoc, ip] using arrowRank_comp_le_right k h i (p ≫ f))

theorem arrowRank_post_iso (f : X ⟶ Y) (e : Y ⟶ Z) [IsIso e] :
    arrowRank (f ≫ e) = arrowRank f :=
  arrowRank_post_retract h f e (inv e) (IsIso.hom_inv_id _)

theorem arrowRank_pre_iso (k : Y.Finite) (e : X ⟶ Y) [IsIso e] (f : Y ⟶ Z) :
    arrowRank (e ≫ f) = arrowRank f :=
  arrowRank_pre_retract h k (inv e) e (IsIso.inv_hom_id _) f

open Filter Topology

theorem arrowRank_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → (X ⟶ Y)} {f : X ⟶ Y}
    (hl : Tendsto F l (𝓝 f)) {r : ℝ} (le : ∀ᶠ i in l, arrowRank (F i) ≤ r) :
    arrowRank f ≤ r :=
  IsCostRank.le_of_limit (costRank h) hl le

theorem arrowRank_lsc : LowerSemicontinuous (arrowRank (X:=X) (Y:=Y)) := by
  intro f r hr
  by_contra! ne
  let s := {g : X ⟶ Y | arrowRank g ≤ r}
  have : (𝓝[s] f).NeBot := frequently_iff_neBot.mp ne
  exact not_le.mpr hr (arrowRank_le_of_tendsto h
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=s))) self_mem_nhdsWithin)

/-- Rank is additive on orthogonal idempotents (even one-sided orthogonality). -/
theorem arrowRank_add_orthogonal (p q : X ⟶ X)
    (hp : p ≫ p = p) (hq : q ≫ q = q) (qp : q ≫ p = 0) :
    arrowRank (p+q) = arrowRank p + arrowRank q := by
  exact BanEvalImpl.arrowRank_add_orthogonal h p q hp hq qp

end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
