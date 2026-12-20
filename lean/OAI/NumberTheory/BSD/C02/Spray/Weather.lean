module
public import OAI.NumberTheory.BSD.C02.Spray.Read
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.HeckeWeil.T.Width.Hub
import OAI.NumberTheory.HeckeWeil.T.Scored

/-!
Tag site sets for merges and direct sums. Width control.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.T Filter Topology
open scoped Classical

namespace SprayWeather

-- For internal use.
theorem widths : WidthAPI := inferInstance
theorem scores : ScoreAPI := inferInstance
theorem full {I : Type*} {K : Type} [Field K] (a : Atmos I K) (i : I) :
    (a.tariff i).Full :=
  (a.tariff i).full_of_nonarch (a.na i)

attribute [scoped instance] widths scores full

end SprayWeather

universe u
variable {I : Type u} {U : Ultrafilter I}

namespace Tags

lemma mem_zero (i : I) : 0 ∈ (0 : Tags U).sites i := Finset.mem_singleton_self _

def union (t u : Tags U) : Tags U where
  sites i := t.sites i ∪ u.sites i
  ne i := (t.ne i).mono Finset.subset_union_left
  tiny := (t.tiny.union u.tiny).mono (.of_forall fun _ => (Finset.coe_union ..).subset)

lemma sites_union (t u : Tags U) (i : I) :
    ((t.union u).sites i : Set Arena2) = (t.sites i : Set Arena2) ∪ ↑(u.sites i) :=
  Finset.coe_union ..

def of (x : I → Set Arena2) (h : ∀ i, (x i).Finite) (ht : Tiny U x) : Tags U where
  sites i := insert 0 (h i).toFinset
  ne i := Finset.insert_nonempty ..
  tiny := ((Tiny.zero U).union ht).mono (.of_forall fun i => by simp)

lemma sites_of (x h ht) (i : I) :
    ((of (U := U) x h ht).sites i : Set Arena2) = insert 0 (x i) := by
  simp [of]

variable (t : Tags U)

theorem width_limit : Tendsto (fun i => width (t.sites i)) U (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun b h => .of_forall fun i => h.trans_le (width_nonneg _), fun b hb => ?_⟩
  filter_upwards [t.tiny (b/8) (by positivity)] with i hi
  apply (Width.ball (by positivity) hi).trans_lt
  have e : Module.finrank ℝ Arena2 = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq]
    simp
  rw [e]
  norm_num
  linarith

open scoped Pointwise

def strip (j : ℝ) (i : I) : Finset Arena2 :=
  t.sites i + {wall j, 0}

lemma mem_strip (j : ℝ) (i : I) (s : Arena2) :
    s ∈ t.strip j i ↔ (∃ a ∈ t.sites i, s = a + wall j) ∨ s ∈ t.sites i := by
  rw [strip, Finset.mem_add]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    simp at hb; rcases hb with rfl|rfl
    · exact .inl ⟨a,ha,rfl⟩
    · exact .inr (by rwa [add_zero])
  · rintro (⟨a,ha,rfl⟩|hs)
    · exact ⟨_,ha,_,by simp,rfl⟩
    · exact ⟨_,hs,0,by simp,add_zero s⟩

theorem bounded_strip (j : ℝ) :
    ∃ B : ℝ, ∀ᶠ i in U, ∀ s ∈ t.strip j i, ‖s‖ ≤ B := by
  refine ⟨1 + ‖wall j‖, ?_⟩
  filter_upwards [t.tiny 1 one_pos] with i hi s hs
  rcases (t.mem_strip ..).mp hs with ⟨a,ha,rfl⟩ | hs
  · exact (norm_add_le ..).trans (add_le_add_left (hi a ha) _)
  · exact (hi s hs).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem strip_limit {j : ℝ} (hj : 0 ≤ j) :
    Tendsto (fun i => width (t.strip j i)) U (𝓝 j) := by
  rw [show 𝓝 j = 𝓝 (0+j) by simp]
  refine (t.width_limit.add_const j).congr fun i => ?_
  rw [strip, Width.add (t.ne i) (Finset.insert_nonempty ..), width_pair]
  simp [abs_of_nonneg hj]

end Tags

namespace Mist

variable {K : Type} {B : Slot} {A : Row I} (x : Mist U K B A)

def tags : Tags U :=
  .of (fun i => (x i).fmt.supp) (fun i => (x i).fmt.view.fin) x.near

set_option backward.isDefEq.respectTransparency false in
lemma supp_tags (i : I) : (x i).fmt.supp ⊆ ↑(x.tags.sites i) := by
  rw [tags, Tags.sites_of]
  exact Set.subset_insert ..

end Mist

end OAI.NumberTheory.BSD.C02
