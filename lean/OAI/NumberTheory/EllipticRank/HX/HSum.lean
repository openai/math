module

public import OAI.NumberTheory.RankCircuits.HX.SumHom
public import OAI.NumberTheory.RankCircuits.HPerm
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}
variable {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

theorem sum_reindex (e : HEquiv I J) (f : J → (X ⟶ₕ Y)) (hf : Legal f := by legal) :
    (∑ₕ i, f (e i)) = ∑ₕ j, f j := by
  classical
  calc
    _ = ∑ₕ i, ∑ₕ j, (if e i = j then f j else 0) := by simp
    _ = _ := by
      rw [sum_comm]; apply sum_congr; intro j
      rw [sum_eq_single (hsymm e j)]
      · simp
      intro i hi
      have : e i ≠ j := by intro h; subst j; simp at hi
      simp [this]

theorem sum_pair (f : (I ×ᵢ J) → (X ⟶ₕ Y)) (hf : Legal f := by legal) :
    (∑ₕ x, f x) = ∑ₕ i, ∑ₕ j, f (ipair i j) := by
  classical
  calc
    _ = ∑ₕ x, ∑ₕ i, ∑ₕ j, (if ipair i j = x then f x else 0) := by
      apply sum_congr; intro x
      have hx (i j) : ipair i j = x ↔ i = ifst x ∧ j = isnd x := by
        standardize; cases x; simp
      rw [sum_eq_single (ifst x)]
      · simp [hx]
      intro i hi; simp [hx,hi]
    _ = _ := by
      rw [sum_comm]; apply sum_congr; intro i
      rw [sum_comm]; simp

theorem sum_bool (f : fixed Bool → (X ⟶ₕ Y)) :
    (∑ₕ x, f x) = f (std false) + f (std true) := by
  classical
  calc
    _ = ∑ₕ x, ((if x = std false then f (std false) else 0) +
        (if x = std true then f (std true) else 0)) := by
      apply sum_congr; intro x
      have ne : std false ≠ std true := by standardize; simp
      obtain e | e : x = std false ∨ x = std true := by standardize; simp
      · simp [e,ne]
      · simp [e,ne.symm]
    _ = _ := by rw [sum_add]; simp

/-- Sum indexed by a power of two: if doubling is mono the
sum of constant copies has no more kernel than the original. -/
theorem copies_two_ker (two : (id Y + id Y).ker = ⊥)
    (f : X ⟶ₕ Y) (b : ℕˢ) [G.Small (HFin (2^b))] :
    (∑ₕ _ : HFin (2^b), f).ker = f.ker := by
  let n (i : ℕˢ) : ℕˢ := 2^(min i b)
  have mod : G.Mod (2^b : ℕˢ) := by
    simpa using G.small_mod (HFin (2^b))
  have small (i) : G.Small (HFin (n i)) := by
    have le : (n i : ℝˢ) ≤ (2^b : ℕˢ) := by
      unfold n
      standardize
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)
    exact Scale.small_hFin (by trop)
  let c (i) := ∑ₕ _ : HFin (n i), f
  have start : c 0 = f := by
    obtain ⟨x,hx⟩ : ∃ x : HFin (n 0), ∀ y, y = x := by
      unfold n; standardize; rw [min_eq_left (Nat.zero_le b), pow_zero]; exact ⟨0,fun _ => Subsingleton.elim ..⟩
    exact sum_eq_single x fun y hy => (hy (hx y)).elim
  have stop : c b = ∑ₕ _ : HFin (2^b), f := by
    obtain ⟨e⟩ : Nonempty (HEquiv (HFin (n b)) (HFin (2^b))) := by
      unfold n; rw [min_self]; standardize; exact ⟨Equiv.refl _⟩
    exact sum_reindex e (fun _ => f)

  have step (i) (hi : i < b) : (c (i+1)).ker = (c i).ker := by
    have z : c (i+1) = (id Y + id Y).comp (c i) := by
      obtain ⟨e⟩ : Nonempty (HEquiv (fixed Bool ×ᵢ HFin (n i)) (HFin (n (i+1)))) := by
        unfold n; standardize with hi
        rw [min_eq_left hi.le, min_eq_left hi]
        exact ⟨Fintype.equivOfCardEq (by simp [pow_succ'])⟩
      unfold c
      rw [← sum_reindex e _, sum_pair _, sum_bool]
      ext; simp
    rw [z,ker,preimage_comp,←ker,two]; rfl
  have lb : (b : ℝˢ) ≤ (2^b : ℕˢ) := by standardize; exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le
  have h := Legal.descend (f:=fun i => (c i).ker.dim)
    (by unfold c n; legal) (n:=b) (by trop) (fun i hi => by rw [step i hi])
  rw [stop,start] at h
  refine Eq.symm (Sub.eq_of_le_of_dim_ge ?_ h)
  apply Sub.le_iff.mpr
  intro x hx
  simp at hx
  rw [mem_ker,sum_apply]; simp [hx]

end OAI.NumberTheory.RankCircuits.HX.Hom
