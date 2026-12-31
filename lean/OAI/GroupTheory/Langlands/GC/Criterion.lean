module

public import OAI.GroupTheory.Langlands.GC.Test

/-!
# Compact quality criterion
-/

public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Both localizations injective. -/
structure Detected (L : Loc G) (A : GMod G) : Prop where
  one : Function.Injective (L.locH A 1)
  two : Function.Injective (L.locH A 2)

variable {L : Loc G} {A D : GMod G} {p : ℕ}
  (inv : ∀ v, (D.res (L.r v)).H 2 →+ QZ)

theorem exists_trace [Fintype L.I]
    (h : ∀ x, ∑ v, inv v (L.locH D 2 x v) = 0) :
    ∃ t : L.Hc D 3 →+ QZ, ∀ y, t (L.bd D 2 y) = ∑ v, inv v (y v) := by
  let u : L.P D 2 →+ QZ := AddMonoidHom.mk' (fun y ↦ ∑ v, inv v (y v))
    fun x y ↦ by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  exact divisible_QZ.extend _ u (fun y hy ↦ by
    obtain ⟨x,rfl⟩ := (L.exact_bd D 2 y).mp hy
    exact h x)

theorem Detected.finite [IsTopologicalGroup G] [Finite A] [Finite L.I]
    (h : Detected L A)
    (k : ∀ v, (A.res (L.r v)).cx.FiniteLow) :
    A.cx.FiniteLow :=
  letI := fun v ↦ (k v).one
  letI := fun v ↦ (k v).two
  ⟨A.finite_H_zero,Finite.of_injective _ h.one,Finite.of_injective _ h.two⟩

theorem Detected.card (h : Detected L A) :
    Nat.card (L.P A 1) = Nat.card (A.H 1) * Nat.card (L.Hc A 2) :=
  SES.card ⟨h.one,L.exact_bd A 1,L.surjective_bd _ _ h.two⟩

variable [Fintype L.I] (t : L.Hc D 3 →+ QZ)
  (bd : ∀ y, t (L.bd D 2 y) = ∑ v, inv v (y v)) (X : DM p D)

include bd

private theorem cptSep {i j} (h : i+j=2)
    (k : Function.Injective (L.locH X.A i))
    (sep : ∀ v, SeparatesLeft (post (inv v) ((X.e.res (L.r v)).cup h))) :
    SeparatesLeft (post t (X.e.cupCpt L (show i+(j+1)=3 by omega))) := by
  classical
  intro x hx
  apply k
  rw [map_zero]
  funext v
  refine sep v _ (fun y ↦ ?_)
  have e := hx (L.bd X.B j (Pi.single v y))
  rw [post_apply,X.e.cupCpt_bd _ h,map_sign,bd,Finset.sum_eq_single v] at e
  · rw [Pi.single_eq_same] at e
    replace e := congrArg (sign i) e
    rw [sign_sign,map_zero] at e
    rwa [post_apply,L.locH_val]
  · intro w _ hw
    rw [Pi.single_eq_of_ne hw,map_zero,map_zero]
  · exact fun hn ↦ (hn (Finset.mem_univ _)).elim

theorem Test.quality_compact [IsTopologicalGroup G]
    (hA : Detected L X.A) (hB : Detected L X.B)
    (kA : ∀ v, (X.A.res (L.r v)).cx.FiniteLow)
    (kB : ∀ v, (X.B.res (L.r v)).cx.FiniteLow)
    (sep20 : ∀ v, SeparatesLeft
      (post (inv v) ((X.e.res (L.r v)).cup (show 2+0=2 from rfl))))
    (sep11 : ∀ v, SeparatesLeft
      (post (inv v) ((X.e.res (L.r v)).cup (show 1+1=2 from rfl))))
    (bound : Nat.card (L.P X.B 1) ≤ Nat.card (X.B.H 1) * Nat.card (X.A.H 1)) :
    (compact L p t).Quality X := by
  have b := hB.finite kB
  have c := L.finiteLow _ b kB
  refine ⟨hA.finite kA,c,cptSep inv t bd X _ hA.two sep20,?_⟩
  have := b.one
  have := c.two
  rw [hB.card] at bound
  exact ((cptSep inv t bd X _ hA.one sep11).nondegenerate_of_card
    (Nat.le_of_mul_le_mul_left bound Nat.card_pos)).right

end OAI.GroupTheory.Langlands.GC
