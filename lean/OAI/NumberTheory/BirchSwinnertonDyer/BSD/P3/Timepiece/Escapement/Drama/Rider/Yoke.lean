module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Needle

/-!
# Root commutation and the triangle rule
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open BSDSpec.Timepiece.Comb Trio Ramp

namespace Drama

variable [R.World] {A : Drama R z c p n} {K K' : Type}
variable {charts : K → Fob p} {charts' : K' → Fob p}

namespace Rider

variable {D : Block z I} {w : I → Wet R p}
variable (u : A.Rider charts D w) (v : A.Rider charts' D w)

theorem block_eq (i) : D.k (u.e i) = u.a i := u.sub.eq i

theorem write_mem (i j a) :
    (u.slot.write u.leaf a).entry i j ∈ A.support (Set.range u.a) := by
  have h := u.slot.supported u.leaf a i j
  rw [A.frame_reg] at h
  exact h

theorem part_mem (m : ℤ) (a b : ℝ) :
    (u.pair.track u.leaf).part m a b ∈ A.support {D.k u.tip} := by
  rw [pair, frame_track, tip, block_eq]
  exact Subring.sub_mem _ (A.rail_high_mem _ _ _ _) (A.rail_high_mem _ _ _ _)

theorem away (root : u.root = v.root) (ne : u.tip ≠ v.tip) :
    v.tip ∉ Set.range u.e := by
  rintro ⟨i, eq⟩
  have : i = u.leaf ∨ i = (!u.leaf) := by cases i <;> cases u.leaf <;> decide
  rcases this with rfl | rfl
  · exact ne eq
  · exact v.ne (root.symm.trans eq)

theorem on_strip (a b : ℝ) :
    onAxes u.e (u.pair.strip u.leaf a b) =
      diagonal (fun j => (u.pair.track u.leaf).part (j u.tip) a b) :=
  LM.onAxes_diagonal ..

theorem strip_strip (ne : u.tip ≠ v.tip) (a b c d) :
    Commute (onAxes u.e (u.pair.strip u.leaf a b)) (onAxes v.e (v.pair.strip v.leaf c d)) := by
  rw [on_strip, on_strip]
  apply Commute.map
  funext j
  have dis := Set.disjoint_singleton.mpr (D.k.injective.ne ne)
  exact A.support.commute dis _ (u.part_mem _ _ _) _ (v.part_mem _ _ _)

theorem run_strip (root : u.root = v.root) (ne : u.tip ≠ v.tip) (a c d) :
    Commute (u.run a) (onAxes v.e (v.pair.strip v.leaf c d)) := by
  have k := u.away v root ne
  have dis : Disjoint (Set.range u.a) {D.k v.tip} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨i, eq⟩
    exact k ⟨i, D.k.injective ((u.block_eq i).trans eq)⟩
  rw [run, on_strip]
  apply LM.ext
  intro i j
  rw [LM.entry_mul_diagonal, LM.entry_diagonal_mul, LM.entry_onAxes]
  split
  · rename_i off
    rw [off v.tip k]
    exact A.support.commute dis _ (u.write_mem _ _ _) _ (v.part_mem _ _ _)
  · rw [zero_mul, mul_zero]

theorem reciprocal (root : u.root = v.root) (ne : u.tip ≠ v.tip) (a c) :
    Commute (u.run a) (v.strip c) :=
  u.run_strip v root ne a c _

theorem all (root : u.root = v.root) (ne : u.tip ≠ v.tip) (j : I) :
    j = u.root ∨ j = u.tip ∨ j = v.tip := by
  have k := u.away v root ne
  by_cases hj : j ∈ Set.range u.e
  · obtain ⟨i, rfl⟩ := hj
    have : i = u.leaf ∨ i = (!u.leaf) := by cases i <;> cases u.leaf <;> decide
    rcases this with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inl rfl
  right
  right
  rcases u.small with surj | ⟨a, h⟩
  · exact (hj (surj j)).elim
  · exact (not_imp_comm.mp (h.exhaust _) hj).trans (not_imp_comm.mp (h.exhaust _) k).symm

variable [Fintype I] [LinearOrder I]

theorem yoke (root : u.root = v.root) (ne : u.tip ≠ v.tip) :
    Matches u.tape v.tape :=
  u.packed.pair_of_eq v.packed root ne (u.all v root ne) (u.reciprocal v root ne)
    (fun a c => v.reciprocal u root.symm ne.symm c a)

theorem commute (root : u.root = v.root) (ne : u.tip ≠ v.tip) (a c) :
    Commute (u.run a) (v.run c) :=
  (u.yoke v root ne).commutes ..

theorem restricts (h : v.kernel ≤ u.kernel) (a c) :
    u.run a * v.run c = u.run a :=
  u.packed.restricts (t' := v.tape) h a c

theorem triangle (root : u.root = v.root) (ne : u.tip ≠ v.tip)
    {K'' : Type} {charts'' : K'' → Fob p} (r : A.Rider charts'' D w)
    (h : r.kernel ≤ u.kernel ⊔ v.kernel) (a c t) :
    u.run a * v.run c * r.run t = u.run a * v.run c :=
  (u.yoke v root ne).triangle r.tape h a c t

end Rider
end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
