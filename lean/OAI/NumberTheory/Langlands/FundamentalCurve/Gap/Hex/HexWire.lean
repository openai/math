module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Hex
import OAI.NumberTheory.Langlands.WidthTransport
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Hexagonal commutator estimate
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

namespace Hex

open bipro Recording
open scoped Ac

open scoped BigOperators

variable {C : Ac} [Abel C] {J : Type*} [Fintype J]
  {S : Type*} [Finite S] (X : S → C)

section Lift
variable {E : C}

abbrev mix (J : Type*) [Fintype J] (E : C) :=
  copies.mix Bool (fun _ : J => E)
abbrev pj (E : C) (j : J) := proj (fun _ => E) j

@[simp] theorem mx (x : El (copies J (Two E))) (b : Bool) (j : J) :
    pj E j (pr (copies J E) b ((mix J E).hom x)) = pr E b (pj (Two E) j x) := by
  rw [← pr_sec]
  simp [sec, mix, pj]

@[simp] theorem mxi (x : El (Two (copies J E))) (b : Bool) (j : J) :
    pr E b (pj (Two E) j ((mix J E).inv x)) = pj E j (pr (copies J E) b x) := by
  rw [← mx]
  simp

def raise (u : IsoA (copies J E) (copies J E)) : IsoA (copies J (Two E)) (copies J (Two E)) :=
  (mix J E).trans ((iso (fun _ => u)).trans (mix J E).symm)

theorem coord (g : S → Equiv.Perm J) (x : El (copies J (Two (bipro X)))) (s : S) (j : J) :
    sec X s (pj (Two (bipro X)) j ((raise (wire X g)).hom x)) =
      sec X s (pj (Two (bipro X)) ((g s).symm j) x) := by
  apply el_ext
  intro b
  change pr (X s) b _ = pr (X s) b _
  simp only [pr_sec, raise, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_apply, mxi, iso_hom]
  rw [proj_map_apply, proj_wire_hom, mx]

def board (E : C) (z : J → Z) : IsoA (copies J (Two E)) (copies J (Two E)) :=
  iso fun j => phase E (z j)

@[simp] theorem board_pj (z : J → Z) (x : El (copies J (Two E))) (j : J) :
    pj (Two E) j ((board E z).hom x) = (phase E (z j)).hom (pj (Two E) j x) := by simp [pj,board]

theorem commutator (g : S → Equiv.Perm J)
    (hg : ∀ s, (g s).symm = g s) (z : J → Z) :
    let r := raise (wire X g)
    r.trans ((board _ z).trans (r.trans (board _ (-z)))) =
      iso (fun j => spin X (fun s => z (g s j) - z j)) := by
  exact IsoA.ext (Mor.ext fun x => el_ext fun j => sec_ext _ fun s => by
    rw [iso_hom, proj_map_apply]
    change sec X s (pj (Two (bipro X)) j _) = _
    simp only [IsoA.trans_hom, Mor.seq_apply, board_pj, sec_phase, coord, sec_spin]
    rw [hg]
    nth_rw 2 [← hg s]
    simp [phase_add, sub_eq_add_neg, pj])

end Lift

variable [Measured C] [LengthComplete C]

section
variable {E : C} (F : Score (Sb E))

def cost (u : IsoA E E) : ℝ := F.nd2 (u.score F)

theorem cost_nonneg (u : IsoA E E) : 0 ≤ cost F u := Score.nd2_nonneg ..

theorem cost_trans (h : F.L2) (u v : IsoA E E) :
    cost F (u.trans v) ≤ cost F u + cost F v := by
  unfold cost
  rw [IsoA.trans_score, add_comm]
  exact (Score.nd2_triangle h ((v.l2_score_iff F).mpr h) (by simpa)).trans (by simp)

theorem cost_zero (u : IsoA E E) (h : u.score F = F) : cost F u = 0 := by simp [cost,h]

theorem diag_l2 (h : F.L2) : (F.diag J).L2 := h.mapScore _

private theorem dd : F.diag J = Score.direct (fun _ => F) := rfl

theorem cost_raise (u : IsoA (copies J E) (copies J E)) :
    cost ((F.diag Bool).diag J) (raise u) = cost (F.diag J) u := by
  have hm : (mix J E).score ((F.diag Bool).diag J) = (F.diag J).diag Bool := by
    apply Score.ext
    funext t
    apply Sb.ext
    intro y
    simp only [IsoA.ge_score, Score.ge_diag, IsoA.mem_sub, Sb.mem_prodPi]
    change (∀ j b, pr E b (pj (Two E) j _) ∈ F.ge t) ↔ _
    simp only [mxi]
    exact forall_comm
  rw [cost, ← (mix J E).nd2_score, raise, IsoA.trans_score, IsoA.trans_score,
    IsoA.score_symm_score, hm, cost]
  rw [dd (F.diag J), iso_score_direct, ← dd, ← dd]
  exact (copies.rankHom Bool (copies J E)).nd2_mapScore (by simp) _ _

theorem phase_eq (z : Z) : (phase E z).score (F.diag Bool) = F.diag Bool := by
  have h (z : Z) : (phase E z).score (F.diag Bool) ≤ F.diag Bool :=
    fun t => Mor.sends_iff_push.mp (phase_sends E (F.ge t) z)
  apply le_antisymm (h z)
  nth_rw 1 [← show (phase E (-z+z)).score (F.diag Bool) = F.diag Bool by simp]
  rw [phase_add, IsoA.trans_score]
  intro t
  exact (phase E z).sub.monotone (h (-z) t)

theorem cost_board (z : J → Z) : cost ((F.diag Bool).diag J) (board E z) = 0 := by
  apply cost_zero
  rw [board, dd (F.diag Bool), iso_score_direct]
  simp [phase_eq]

theorem cost_iso (h : F.L2) (u : J → IsoA E E) :
    cost (F.diag J) (iso u) ^ 2 = 𝔼 j, cost F (u j) ^ 2 := by
  rw [cost, dd, iso_score_direct, Score.nd2_sq_eq,
    Score.d2_direct_sq (fun _ => h) (fun _ => by simpa), Sb.rk_top, copies.len_eq]
  simp only [cost, Score.nd2_sq_eq, Sb.rk_top, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Nat.card_eq_fintype_card, ← Finset.sum_div]
  ring

end

variable {X} (F : Score (Sb (bipro X)))

def price (z : S → Z) : ℝ := cost (F.diag Bool) (spin X z)
theorem price_nonneg (z : S → Z) : 0 ≤ price F z := cost_nonneg ..
@[simp] theorem price_zero : price F 0 = 0 := by
  apply cost_zero; simp
theorem price_add (h : F.L2) (z w : S → Z) : price F (z+w) ≤ price F z + price F w := by
  rw [price, spin_add]
  exact cost_trans _ (diag_l2 _ h) ..

theorem commutator_cost (h : F.L2) (g : S → Equiv.Perm J)
    (hg : ∀ s, (g s).symm = g s) (z : J → Z) :
    𝔼 j, price F (fun s => z (g s j) - z j) ^ 2 ≤ (2 * wireCost F g) ^ 2 := by
  unfold price
  rw [← cost_iso _ (diag_l2 _ h), ← commutator X g hg]
  apply pow_le_pow_left₀ (cost_nonneg ..)
  have ct := cost_trans _ (diag_l2 (J:=J) _ (diag_l2 (J:=Bool) _ h))
  refine (ct ..).trans ((add_le_add le_rfl ((ct ..).trans (add_le_add le_rfl (ct ..)))).trans ?_)
  rw [cost_raise, cost_board, cost_board, zero_add, add_zero, two_mul]
  exact le_rfl

end Hex
end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
