module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Tag
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Billing
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic

/-!
# Telescoping on age panels

Scope here: the active-slot argument. Reduce a change of potential
over a panel increment to changes/lengths over label steps in descending
ridge score. This lets us use the placement inclusions on individual steps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum
set_option linter.unusedSectionVars false

variable {W : Coh} {D : Drum W} {A B : Box}

namespace Drum

def panel (D : Drum W) (A B : Box) : W.G.Back.Cut :=
  (D.up A B 0).map (D.full A 0)

variable [W.Here] [BackAPI] (h : D.Good)

namespace Good
include h

@[wt] theorem panel_le (A B) : D.panel A B ≤ (W.H (D.S B 0)).full := by
  unfold panel; wt

theorem panel_self (B) : D.panel B B = D.full B 0 := by
  rw [panel, h.up_self, Ob.map_id, full_apply, inf_idem]

theorem panel_mono {C} (l : A ≤ C) (le : C ≤ B) :
    D.panel A B ≤ D.panel C B := by
  rw [panel, panel, ← h.up_comp le l, Arr.map_comp]
  exact Arr.map_mono _ (h.panel_le ..)

theorem panel_extend (A B X) :
    (D.extend X).panel A B = D.panel A B * (W.H X).full := by
  rwₒ [panel, panel, up_extend, full_apply, S_extend, W.H_mul, Ob.full_mul, Arr.map_mul_id]
  rfl

variable [DrumAPI]

theorem len_panel (l : A ≤ B) : len (D.panel A B) = W.r (D.S A 0) := by
  rwₒ [panel, (h.mono_up l _).len_map]
  exact W.rk_H _

theorem panel_reward {F} (f : D.Chord F) (tight : ∀ s, D.Tight (F s))
    (l : A ≤ B) :
    reward (atZero F B) (D.panel A B) =
      len (D.panel A B) * D.mean F := by
  rw [h.len_panel l, ← f.total A 0]
  apply pay_congr
  intro t
  have := (f.stable t A).regular 0
  rwₒ [panel, inf_comm, ← Arr.map_inf_comap, atZero, tight t l,
    inf_eq_right.mpr (f.le t A 0), (h.mono_up l _).len_map]

end Good

/-- Panel of an age prefix. -/
def page (D : Drum W) (B : Box) (n j : ℕ) := D.panel (age B n j) B

namespace Good
variable [DrumAPI] {n : ℕ}
include h

theorem len_page (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    len (D.page B n j) = W.r (D.S B 0) * j / n := by
  rw [page, h.len_panel (age_le B hn hj), h.rank_S, h.rank_S, age_mass]
  ring

theorem page_width (hn : 0 < n) (j : Fin n) :
    len (D.page B n (j.val+1)) - len (D.page B n j.val) = W.r (D.S B 0) / n := by
  rw [h.len_page hn j.isLt, h.len_page hn j.isLt.le]
  push_cast; ring

open scoped BigOperators

theorem telescope_pages (hn : 0 < n) (p : W.G.Back.Cut → ℝ) (c : Fin n → ℝ)
    (l : ∀ j : Fin n, p (D.page B n (j.val+1)) - p (D.page B n j.val) ≤
      c j * (len (D.page B n (j.val+1)) - len (D.page B n j.val))) :
    p (D.full B 0) - p ⊥ ≤ (𝔼 j, c j) * W.r (D.S B 0) := by
  have z : D.page B n 0 = ⊥ := by
    rw [← Cut.len_eq_zero, h.len_page hn n.zero_le]; simp
  have a : D.page B n n = D.full B 0 := by rw [page, age_self B hn, h.panel_self]
  rw [← z, ← a, ← Finset.sum_range_sub (fun j => p (D.page B n j)),
      ← Fin.sum_univ_eq_sum_range]
  refine (Finset.sum_le_sum fun j _ => l j).trans_eq ?_
  simp_rw [h.page_width hn, ← Finset.sum_mul, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Fintype.card_fin]
  ring

end Good
end Drum

namespace Ridge.Good
variable {R : Type*} [Fintype R] [W.Here] [BackAPI] [DrumAPI]
variable (h : D.Good) {Z : Ridge W R} {rel : Setoid R}
variable (z : Z.Good D rel)
include h z

theorem panel_crown (l : A ≤ B) (s) :
    D.panel A B ⊓ Z.crown s B 0 = (D.up A B 0).map (Z.crown s A 0) := by
  have sp (r) : (D.up A B 0).map (Z.sector r A 0) ≤ Z.sector r B 0 := (z.stitched r (-Z.M)).up l 0
  rw [crown_apply, panel, full_apply, ← (z.direct A 0).sup_eq, Arr.map_finset_sup,
    (z.direct B 0).sup_inf_sup sp (fun r => (z.ladder r).le s B 0),
    crown_apply, Arr.map_finset_sup]
  refine Finset.sup_congr rfl fun r _ => ?_
  rw [← Arr.map_inf_comap, z.tight r s l, inf_eq_right.mpr ((z.ladder r).le s A 0)]

theorem len_panel_crown (crown : D.Chord Z.crown) (l : A ≤ B) (s) :
    len (D.panel A B ⊓ Z.crown s B 0) =
      len (D.panel A B) * D.frac (Z.crown s) := by
  have := (crown.stable s A).regular 0
  rwₒ [h.len_panel l, z.panel_crown h l, (h.mono_up l _).len_map,
    (crown.stitched _).len]

variable {n j : ℕ}

theorem inAge_le (n j) (r s) : Z.inAge D B n j r s ≤ D.full B 0 := by
  unfold inAge
  rw [full_apply]; wt

omit h [BackAPI] [DrumAPI] in
theorem inAge_anti (B n j r) : Antitone (Z.inAge D B n j r) :=
  fun _ _ l => Arr.map_mono _ (z.anti _ l _ _)

theorem inAge_tier (l : age B n j ≤ B) (r s) :
    Z.inAge D B n j r s ≤ Z.tier r s B 0 :=
  (z.stitched _ _).up l _

theorem page_crown (l : age B n j ≤ B) (s) :
    D.page B n j ⊓ Z.crown s B 0 = Finset.univ.sup (fun r => Z.inAge D B n j r s) := by
  rw [page, z.panel_crown h l, crown_apply, Arr.map_finset_sup]; rfl

omit [W.Here] [BackAPI] [DrumAPI] h z in
private theorem propagate (p : W.G.Back.Cut → ℝ)
    {C X : W.G.Back.Cut} (cx : C ≤ X)
    (T : R → W.G.Back.Cut) (tx : ∀ r, T r ≤ X)
    (l : ∀ r U, C ≤ U → U ≤ X → p (U ⊔ T r) ≤ p U) (s : Finset R) :
    p (C ⊔ s.sup T) ≤ p C := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s _ ih =>
    rw [Finset.sup_insert, sup_comm (T r), ← sup_assoc]
    exact (l r _ le_sup_left (sup_le cx (Finset.sup_le fun i _ => tx i))).trans ih

/-- Telescope potential from old-age page to current-age page.
The cell bound need only be checked at ridge-score jumps `s` and
for prior cuts containing the higher levels in that label of
the current page. -/
theorem telescope (crown : D.Chord Z.crown)
    (hn : 0 < n) (i : Fin n)
    (p : W.G.Back.Cut → ℝ) (a k : ℝ)
    (l : ∀ r s, s ∈ jumps Z.crown →
      ∀ C, C ≤ D.full B 0 → (∀ t > s, Z.inAge D B n (i.val+1) r t ≤ C) →
      let C' := C ⊔ Z.inAge D B n (i.val+1) r s
      p C' - p C ≤ (a - k*s) * (len C' - len C)) :
    p (D.page B n (i.val+1)) - p (D.page B n i.val) ≤
      (a - k*D.mean Z.crown) * (len (D.page B n (i.val+1)) - len (D.page B n i.val)) := by
  let P := D.page B n i.val
  let Q := D.page B n (i.val+1)
  let c (U : Thread W) := P ⊔ Q ⊓ U B 0
  have pp := age_le B hn i.isLt.le
  have qq := age_le B hn i.isLt
  have pq : P ≤ Q := h.panel_mono (age_mono B n (Nat.le_succ _)) qq
  have qx : Q ≤ D.full B 0 := h.panel_le ..
  have cf : c D.full = Q := by
    dsimp only [c]; rw [inf_eq_left.mpr qx, sup_eq_right.mpr pq]
  have cz : c ⊥ = P := by simp [c]
  have tot : pay (fun s => len (c (Z.crown s))) =
      (len Q - len P) * D.mean Z.crown := by
    have eq (s) : len (c (Z.crown s)) =
        len P + (len Q - len P) * D.frac (Z.crown s) := by
      rw [add_comm, ← sub_eq_iff_eq_add]
      dsimp only [c, P, Q, page] at pq ⊢
      rw [sup_comm, Ladder.len_transfer _ _ _ pq,
        z.len_panel_crown h crown pp, z.len_panel_crown h crown qq, sub_mul]
    rw [pay_congr eq, pay_add, pay_const, zero_add, pay_const_mul]; rfl
  change p Q - p P ≤ (a - k*_) * (len Q - len P)
  calc
    _ = _ := (show p Q - p P = p (c D.full) - p (c ⊥) by rw [cf,cz]).trans
        (crown.telescope (fun U => p (c U))).symm
    _ ≤ ∑ s ∈ jumps Z.crown,
        (a - k*s) * (len (c (Z.crown s)) - len (c (after Z.crown s))) := ?_
    _ = _ := by
      simp_rw [sub_mul, mul_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        crown.telescope (fun U => len (c U)), cf, cz,
        ← crown.pay_jumps (fun U => len (c U)), tot]
      ring
  refine Finset.sum_le_sum fun s hs => ?_
  let p' := fun U => p U - (a-k*s)*len U
  let C := c (after Z.crown s)
  suffices p' (c (Z.crown s)) ≤ p' C by
    unfold p' C at this; linarith only [this]
  have cx : C ≤ D.full B 0 := (sup_le pq inf_le_left).trans qx
  have e : c (Z.crown s) = C ⊔ Q ⊓ Z.crown s B 0 := by
    dsimp only [C,c]
    rw [sup_assoc, sup_eq_right.mpr (inf_le_inf_left Q (crown.after_le s B 0))]
  dsimp only [Q] at e
  rw [e, z.page_crown h qq]
  refine propagate p' cx _ (fun _ => z.inAge_le h ..) ?_ _
  intro r U cu ux
  have hh := l r s hs U ux (fun t ht => le_trans (by
    change _ ≤ P ⊔ D.page B n (i.val+1) ⊓ after Z.crown s B 0
    refine le_sup_of_le_right (le_trans ?_ (inf_le_inf_left _ (crown.le_after ht B 0)))
    rw [z.page_crown h qq]
    exact Finset.le_sup (f := fun r => Z.inAge D B n (i.val+1) r t) (Finset.mem_univ r)
  ) cu)
  dsimp [p'] at hh ⊢
  linarith only [hh]

end Ridge.Good
end OAI.NumberTheory.BSD.RADCOM.C14
