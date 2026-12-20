module
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Take
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum

/-!
# Summing claims

Finitely many sectors at each prime on a suitable field. Thus the
different durations in their claims combine into one, by extension.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} [W.Zonal] {A : W.C.Ob} {X Y : W.G.Cut}

lemma sum_gap_part (F : NF) {r : RP} (a : (W.place r).Local A)
    {U V} (u : U ≤ A.full) (v : V ≤ A.full) :
    ∑ s : Sector F r, W.charge.gap (W.part s.zone A U) (W.part s.zone A V) = W.charge.gap U V := by
  simp_rw [W.charge.gap_eq_sup, ← W.part_sup]
  rw [Finset.sum_sub_distrib, W.sum_charge_part_sector _ a (sup_le u v),
    W.sum_charge_part_sector _ a v]

variable (x : W.Reg A X) (y : W.Reg A Y)
include x y

lemma sum_reward (F : NF) (r : RP) {d} (hd : 0 ≤ d) :
    ∑ s : Sector F r, Slice.reward ⟨r,F,s,d⟩ A X Y = (W.place r).cutDefect d A.id X Y := by
  simp only [Slice.reward, Slice.take, Slice.wt, Slice.part, Slice.spec,
    Slice.red, Slice.v]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    AV.sum_weight, sum_gap_part F ((W.place r).local_red hd A)
      ((x.dom _).spec_le hd) ((y.dom _).spec_le hd),
    (W.place r).cutDefect_id hd (x.dom _), W.place_weight]

lemma pay (b : Bill)
    (h : ∀ᶠ F in atTop, ∀ (r : RP) (s : Sector F r), 0 < b s.lift → Claim A X Y s (b s.lift)) :
    b.deg ≤ loss A X Y := by
  obtain ⟨F,hf,h⟩ := (b.eventually_over.and h).exists
  have c : Pairwise fun r s => (W.place r).Coprime (W.place s) := fun _ _ => W.coprime
  have i : A.id :ₒ A ⟶ A := ⟨rfl,rfl⟩
  have e : loss A X Y = W.cutLoss A.id X Y := by
    rw [W.cutLoss_id x.le y.le, loss]
    unfold Coh.qdeg
    ring
  rw [e]
  refine le_trans ?_ (Coh.tsum_totalCutDefect_le W.place c i x y)
  refine b.summable.tsum_le_tsum ?_ (Coh.summable_totalCutDefect W.place c i x y)
  intro r
  have ev : ∀ᶠ d in atTop, ∀ s : Sector F r, s.weight * b s.lift ≤ Slice.reward ⟨r,F,s,d⟩ A X Y := by
    rw [eventually_all]
    intro s
    by_cases p : 0 < b s.lift
    · obtain ⟨t,ht,h⟩ := h r s p
      filter_upwards [eventually_ge_atTop t] with d hd
      exact h.trans (Slice.reward_resize_le ⟨r,F,s,d⟩ ht.le hd x y)
    · filter_upwards [eventually_ge_atTop 0] with d hd
      exact (mul_nonpos_of_nonneg_of_nonpos s.weight_pos.le (not_lt.mp p)).trans
        (Slice.reward_nonneg _ hd x y)
  obtain ⟨d,hd,h⟩ := ((eventually_ge_atTop 0).and ev).exists
  refine le_trans ?_ ((W.place r).cutDefect_le_total i x y hd)
  rw [hf.localDeg_eq, ← sum_reward x y F r hd]
  exact Finset.sum_le_sum fun s _ => h s

omit x y in
public theorem provideAccounts : Accounts where
  pay := pay
  force := fun a b m => Slice.force _ a b m

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
