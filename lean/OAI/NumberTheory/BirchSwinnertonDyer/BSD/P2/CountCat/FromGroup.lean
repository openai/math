module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subgroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Internal subgroups as subobjects

Termwise subgroups into the counting category. Length by cardinality;
lattice and naturality laws by testing membership using the pair filter.
Note this is *not* a claim that every subobject is of this form.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.CountCat

open Count SharedCat

variable {σ : Scale} (X : CountCat σ) (S T : ∀ n, AddSubgroup (X n))

/-- Subobject given by an internal subgroup. -/
def fromGroup : Subobject X := Subobject.mk (X.subgroupι S)

theorem size_fromGroup :
    size (X.fromGroup S) = (rate σ fun n => Nat.card (S n)).toReal :=
  (size_mk _).trans (len_eq σ _)

variable {X S T} {I : Index}

theorem in_fromGroup {z : X.Test I} :
    In z (X.fromGroup S) ↔ ∃ x, (∀ n i, x n i ∈ S n) ∧ X.test I x = z := by
  rw [fromGroup, in_mk]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := Reduced.mk_surj y
    exact ⟨(fun n i => (show S n from x n i)), fun n i => (x n i).2, (subgroupι_test ..).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(X.subgroup S).test I (fun n i => ⟨x n i,hx n i⟩), subgroupι_test ..⟩

variable {x : ∀ n, I n → X n}

theorem test_in_fromGroup (hx : ∀ᶠ n in σ.f, ∀ i, x n i ∈ S n) :
    In (X.test I x) (X.fromGroup S) := by
  classical
  let y n i := if x n i ∈ S n then x n i else 0
  refine in_fromGroup.mpr ⟨y, fun n i => by unfold y; split; assumption; exact (S n).zero_mem, ?_⟩
  rw [Reduced.mk_eq_mk]
  refine (cost_congr ?_).trans (cost_zero σ)
  filter_upwards [hx] with n hn
  funext i; simp [y, hn]

theorem in_fromGroup_iff_pairs :
    In (X.test I x) (X.fromGroup S) ↔ ∀ᶠ r in pairs σ I, delta x r ∈ S r.n := by
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := in_fromGroup.mp hz
    rw [Reduced.mk_eq_mk, cost_sub_zero_iff_pairs] at he
    exact he.mono fun r e => e ▸ (S _).sub_mem (hy _ _) (hy _ _)
  · intro h
    obtain ⟨g,hg,h⟩ := pairs_center h
    rw [show X.test I x = X.test I (center g x) from (Reduced.mk_eq_mk ..).mpr (cost_sub_center hg x)]
    exact test_in_fromGroup h

theorem fromGroup_mono (h : ∀ᶠ n in σ.f, S n ≤ T n) : X.fromGroup S ≤ X.fromGroup T := by
  refine le_of_in fun _ z hz => ?_
  obtain ⟨x,hx,rfl⟩ := in_fromGroup.mp hz
  exact test_in_fromGroup (h.mono fun n hn i => hn (hx n i))

theorem fromGroup_congr (h : ∀ᶠ n in σ.f, S n = T n) : X.fromGroup S = X.fromGroup T :=
  le_antisymm (fromGroup_mono (h.mono fun _ h => h.le)) (fromGroup_mono (h.mono fun _ h => h.ge))

@[simp] theorem fromGroup_top : X.fromGroup ⊤ = ⊤ := by
  refine top_unique (le_of_in fun _ z _ => ?_)
  obtain ⟨x,rfl⟩ := Reduced.mk_surj z
  exact in_fromGroup.mpr ⟨x,fun _ _ => trivial,rfl⟩

@[simp] theorem fromGroup_bot : X.fromGroup ⊥ = ⊥ := by
  refine bot_unique (le_of_in fun _ z hz => ?_)
  obtain ⟨x,hx,rfl⟩ := in_fromGroup.mp hz
  rw [in_bot, show x = 0 from funext fun n => funext (hx n), map_zero]

variable (X S T)

theorem fromGroup_inf : X.fromGroup (S ⊓ T) = X.fromGroup S ⊓ X.fromGroup T := by
  refine eq_of_in fun _ z => ?_
  obtain ⟨x,rfl⟩ := Reduced.mk_surj z
  rw [in_inf, in_fromGroup_iff_pairs, in_fromGroup_iff_pairs, in_fromGroup_iff_pairs]
  rw [← eventually_and]
  rfl

theorem fromGroup_sup : X.fromGroup (S ⊔ T) = X.fromGroup S ⊔ X.fromGroup T := by
  refine le_antisymm (le_of_in fun I z hz => ?_) <| sup_le
    (fromGroup_mono (.of_forall fun n => show S n ≤ S n ⊔ T n from le_sup_left))
    (fromGroup_mono (.of_forall fun n => show T n ≤ S n ⊔ T n from le_sup_right))
  obtain ⟨x,hx,rfl⟩ := in_fromGroup.mp hz
  choose a ha b hb e using fun n i => AddSubgroup.mem_sup.mp (show x n i ∈ S n ⊔ T n from hx n i)
  exact in_sup.mpr ⟨X.test I a, X.test I b, in_fromGroup.mpr ⟨a,ha,rfl⟩, in_fromGroup.mpr ⟨b,hb,rfl⟩,
    by rw [←map_add, show a + b = x from funext fun n => funext (e n)]⟩

variable (Y : CountCat σ) (f : ∀ n, X n →+ Y n)

theorem fromGroup_map :
    Y.fromGroup (fun n => (S n).map (f n)) = (X.fromGroup S).push (ofAdd X Y f) := by
  refine eq_of_in fun I z => ?_
  rw [in_push, in_fromGroup]
  constructor
  · rintro ⟨x,hx,rfl⟩
    choose a ha e using fun n i => AddSubgroup.mem_map.mp (hx n i)
    exact ⟨_, in_fromGroup.mpr ⟨a,ha,rfl⟩, by rw [ofAdd_test,
      show (fun n i => f n (a n i)) = x from funext fun n => funext (e n)]⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩ := in_fromGroup.mp hw
    exact ⟨_, fun n i => ⟨_,hx n i,rfl⟩, (ofAdd_test ..).symm⟩

theorem fromGroup_comap (R : ∀ n, AddSubgroup (Y n)) :
    X.fromGroup (fun n => (R n).comap (f n)) = (Y.fromGroup R).pull (ofAdd X Y f) := by
  refine eq_of_in fun I z => ?_
  obtain ⟨x,rfl⟩ := Reduced.mk_surj z
  rw [in_pull, ofAdd_test, in_fromGroup_iff_pairs, in_fromGroup_iff_pairs]
  exact eventually_congr (.of_forall fun _ => by simp [delta])

end BSD.P2.CountCat

end OAI.NumberTheory.BirchSwinnertonDyer
