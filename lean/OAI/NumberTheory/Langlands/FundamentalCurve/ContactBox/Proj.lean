module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.End

/-!
# Projections in ranked lattices
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

structure Proj (L : Type*) [Lattice L] [BoundedOrder L] where
  A : L
  K : L
  compl : IsCompl A K

namespace Proj

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L] (P : Proj L)

def flip : Proj L := ⟨P.K, P.A, P.compl.symm⟩

-- gap x y = gap (A∩x) (A∩y) if y∨A = top and K ≤ x,y.
-- here want gap (A∩(K∨x)) y = gap x (K∨(A∩y)).
-- y replace by A∩y; then perspective.
private theorem gap_add_K {x y : L} (h : x ≤ P.A) (hy : y ≤ P.A) :
    gap (P.K ⊔ x) (P.K ⊔ y) = gap x y := by
  have e (z : L) (hz : z ≤ P.A) : rk (P.K ⊔ z) = rk z + (rk P.K - rk (⊥ : L)) := by
    have h₁ := rk_sup_add_rk_inf P.K z
    rw [(P.compl.symm.disjoint.mono_right hz).eq_bot] at h₁
    exact (eq_sub_of_add_eq h₁).trans (by rw [add_comm _ (rk z), add_sub_assoc])
  rw [gap_eq, gap_eq, sup_sup_sup_comm, sup_idem, e _ (sup_le h hy), e _ hy, add_sub_add_right_eq_sub]

private theorem eq₁ (x : L) : P.K ⊔ (P.A ⊓ (P.K ⊔ x)) = P.K ⊔ x := by
  rw [← sup_inf_assoc_of_le _ le_sup_left, P.compl.symm.sup_eq_top, top_inf_eq]

def op : End L where
  img x := P.A ⊓ (P.K ⊔ x)
  pre x := P.K ⊔ (P.A ⊓ x)
  gap_img x y := calc
    _ = gap (P.A ⊓ (P.K ⊔ x)) (P.A ⊓ y) := by
      rw [gap, gap, ← inf_assoc, inf_eq_left.mpr inf_le_left]
    _ = _ := by
      rw [← P.gap_add_K inf_le_left inf_le_left, eq₁, gap_eq, gap_eq, sup_assoc,
        sup_eq_right.mpr (le_sup_left.trans le_sup_right)]

theorem img (x) : P.op.img x = P.A ⊓ (P.K ⊔ x) := rfl
theorem pre (x) : P.op.pre x = P.K ⊔ (P.A ⊓ x) := rfl
theorem K_sup_img (x) : P.K ⊔ P.op.img x = P.K ⊔ x := P.eq₁ x
theorem img_le (x) : P.op.img x ≤ P.A := inf_le_left
theorem inf_le_img (x) : P.A ⊓ x ≤ P.op.img x := inf_le_inf_left _ le_sup_right

@[simp] theorem img_top : P.op.img ⊤ = P.A := by simp [img]
@[simp] theorem pre_bot : P.op.pre ⊥ = P.K := by simp [pre]

variable {x y : L}

theorem img_eq_of_le (h : x ≤ P.A) : P.op.img x = x := by
  rw [img, inf_comm, sup_comm, sup_inf_assoc_of_le _ h, P.compl.symm.inf_eq_bot, sup_bot_eq]

@[simp] theorem img_le_bot : P.op.img x ≤ ⊥ ↔ x ≤ P.K := by rw [P.op.gc, pre_bot]

abbrev Splits (x : L) := P.op.Fix x

theorem splits_A : P.Splits P.A := P.img_le _
theorem splits_K : P.Splits P.K := (P.img_le_bot.mpr le_rfl).trans bot_le

theorem img_eq (h : P.Splits x) : P.op.img x = P.A ⊓ x :=
  le_antisymm (le_inf (P.img_le x) h) (P.inf_le_img x)

theorem splits_iff : P.Splits x ↔ x = (P.A ⊓ x) ⊔ (P.K ⊓ x) := by
  constructor
  · intro h
    conv_rhs => rw [← sup_inf_assoc_of_le _ inf_le_right, ← P.img_eq h, sup_comm, P.K_sup_img,
      inf_eq_right.mpr le_sup_right]
  · intro h
    rw [h]
    exact End.Fix.sup (P.img_eq_of_le inf_le_left).le ((P.img_le_bot.mpr inf_le_left).trans bot_le)

theorem flip_splits : P.flip.Splits x ↔ P.Splits x := by
  rw [P.flip.splits_iff, P.splits_iff, sup_comm]; rfl

theorem inf_sup_of_split (h : P.Splits x) (k : P.Splits y) :
    P.A ⊓ (x ⊔ y) = (P.A ⊓ x) ⊔ (P.A ⊓ y) := by
  rw [← P.img_eq (h.sup k), ← P.img_eq h, ← P.img_eq k, End.img_sup]

theorem commute (e : End L) (ha : e.Fix P.A) (hk : e.Fix P.K) : Commute P.op e := by
  refine End.ext _ _ fun x => ?_
  have eq (y : L) : P.K ⊔ e.img y = P.K ⊔ e.img (P.K ⊔ y) := by
    rw [End.img_sup, ← sup_assoc, sup_eq_left.mpr hk]
  rw [End.mul_img, End.mul_img]
  conv_lhs => rw [P.img, eq, ← P.K_sup_img x, ← eq]
  exact P.img_eq_of_le ((e.img_mono (P.img_le x)).trans ha)

theorem commute_iff (e : End L) :
    Commute P.op e ↔ e.Fix P.A ∧ e.Fix P.K :=
  ⟨fun h => ⟨P.img_top ▸ (e.fix_top.img h.symm), P.pre_bot ▸ (e.fix_bot.pre h.symm)⟩,
    fun h => P.commute e h.1 h.2⟩

variable [Lattice M] [BoundedOrder M] [Ranked M]

theorem lifts (f : LatticeHom L M) (Q : Proj M) (ht : Q.Splits (f ⊤))
    (ha : f P.A = f ⊥ ⊔ (Q.A ⊓ f ⊤)) (hk : f P.K = f ⊥ ⊔ (Q.K ⊓ f ⊤)) :
    End.Lifts f P.op Q.op := by
  intro x
  have m := OrderHomClass.monotone f
  have eq : f (P.K ⊔ x) = (Q.K ⊔ f x) ⊓ f ⊤ := by
    rw [map_sup, hk, sup_assoc, sup_eq_right.mpr ((m bot_le).trans le_sup_right),
      sup_comm, sup_comm Q.K, sup_inf_assoc_of_le _ (m le_top)]
  rw [P.img, map_inf, ha, sup_inf_assoc_of_le _ (m bot_le), eq, inf_inf_inf_comm,
      inf_idem, ← Q.img, inf_eq_left.mpr ((Q.op.img_mono (m le_top)).trans ht)]

end Proj
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
