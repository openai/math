module

public import OAI.NumberTheory.BSD.C11.A.Twin.Bounds
public import OAI.NumberTheory.BSD.C11.A.Bridge.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
import OAI.NumberTheory.BSD.C11.A.Bridge.Transfer
import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.C05.Energy.Grad.Tilt
import OAI.NumberTheory.BSD.C05.Flags.Push
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Visible call bound

Consequence of the small-time Bridge. Turn the envelope bound into equality
of tilted calls on a common carrier with different regular domains, using
the same total-degree, energy comparison and area strictness. Then use
two-endpoint penalties. Only the visible-base degree needs USC (and only
on its regular domain).
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]

namespace Degree
open Penalty

private def chain {R : ℝ} (hR : 0 < R) : Levels where
  n := 2
  val := ![-(R+R), -R, 0]
  strictMono := Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> simp <;> linarith)

private lemma pair_flag (D : Degree L) {a b : L} (ha : D.reg a)
    (hb : D.reg b) (hab : a ≤ b) {R : ℝ} (hR : 0 < R) :
    ∃ A : F L, D.Simple A ∧ ∀ H : Degree L,
      H.penalize (one R a + one R b) = H.tilt A := by
  let f : Fin 2 → L := ![b,a]
  have hf : Antitone f := Fin.antitone_iff_succ_le.mpr (by intro i; fin_cases i; exact hab)
  let A : F L := (chain hR).flag f
  have hs : (chain hR).Supports A := (chain hR).supports_flag _
  have hc (j : Fin (chain hR).n) : cut A ((chain hR) j.succ) = f j := (chain hR).cut_flag hf j
  refine ⟨A, ⟨hs.simple, hs.cases_cut D.reg_top D.reg_bot (fun j => ?_)⟩, fun H => ?_⟩
  · rw [hc]; change Fin 2 at j; fin_cases j
    · exact hb
    · exact ha
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun x hx => ?_
  rw [H.d_penalize hx, H.d_tilt hx, pair_comm, indic, hs.pair_ind_eq]
  simp only [add_cost, one_cost, max_eq_left hR.le, gap_eq, inf_comm x, hc]
  erw [Fin.sum_univ_two]
  change _ = H.d x + (-(R+R) * len x +
    ((-R - -(R+R)) * len (b ⊓ x) + (0 - -R) * len (a ⊓ x)))
  ring

private lemma via_tilt {D E : Degree L} (hu : D.RegularUSC)
    (h : ∀ A, D.Simple A → (D.tilt A).call = (E.tilt A).call)
    {a b x} (ha : D.reg a) (hb : D.reg b) (s : ℝ)
    (hax : a ≤ x) (hxb : x ≤ b) (hx : E.reg x) :
    E.d x - D.d a - s * (len x - len a) ≤ D.callBetween a b s := by
  have k := D.tendsto_pressure_pair ha (hax.trans hxb) hb (hu a ha) (hu b hb) (-s)
  rw [neg_neg] at k
  have le : E.d x + -s * len x ≤ D.d a + -s * len a + D.callBetween a b s := by
    refine ge_of_tendsto k ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    obtain ⟨A,hA,eq⟩ := pair_flag D ha hb (hax.trans hxb) hR
    have eq' : D.pressure (-s + R) (one R a + one R b) =
        E.pressure (-s + R) (one R a + one R b) := by
      rw [pressure, pressure, eq, eq, h A hA]
    rw [eq']
    have r := E.le_pressure hx (-s + R) (one R a + one R b)
    simp only [add_cost, one_cost, max_eq_left hR.le, gap_eq,
      inf_eq_right.mpr hax, inf_eq_left.mpr hxb] at r
    linarith only [r]
  linarith only [le]

end Degree

namespace C11.Bridge

variable {i : L → M} {vis : L → Prop} {D : Degree L} {H : Degree M} {β c : ℝ}

private lemma call_tilt {E : Degree L}
    (h : Bridge i vis D H β c)
    (hi : Embed 1 i) (hf : D.Finite)
    (hd : ∀ x, D.reg x → E.reg x ∧ D.d x ≤ E.d x)
    (ht : D.d ⊤ = E.d ⊤)
    (he : ∀ x, E.reg x → vis x ∧ H.reg (i x) ∧ H.d (i x) = E.d x)
    (A) (hA : D.Simple A) : (D.tilt A).call = (E.tilt A).call := by
  have hb : (E.tilt A).Bound (D.tilt A).energy := by
    intro T hT
    rw [E.simple_tilt] at hT
    have hV : On vis T := ⟨hT.simple, fun s => (he _ (hT.reg s)).1⟩
    have hU : H.Simple (pushF i T) :=
      ⟨hT.simple.pushF hi.toPush, fun s => by
        rw [hi.toPush.cut_pushF]; exact (he _ (hT.reg s)).2.1⟩
    have hS : H.spread (pushF i T) = E.spread T := by
      have et := (he _ E.reg_top).2.2
      rw [hi.top] at et
      unfold Degree.spread spread
      congr 1
      funext s
      rw [layer, layer, hi.toPush.cut_pushF, (he _ (hT.reg s)).2.2, et]
    suffices r : E.gain 1 A T ≤ (D.tilt A).energy - size A ^ 2 / 2 by
      rw [E.gain_one _ hT] at r
      exact (sub_le_sub_iff_right _).mp r
    rw [Degree.gain, mul_one, ← hS, dist_comm]
    apply h.visible_le hA hV hU
    intro J hJ
    rw [D.gain_one _ hJ]
    exact sub_le_sub ((hf.tilt A).bound J (hJ.tilt A)) le_rfl
  refine hb.finite.call_eq_of_le rfl ?_ ?_ hb.energy_le
  · rw [D.d_tilt D.reg_top, E.d_tilt E.reg_top, ht]
  · intro s
    refine (D.tilt A).call_le (fun x hx => ?_)
    refine le_trans ?_ ((E.tilt A).le_call (hd _ hx).1 s)
    rw [D.d_tilt hx, E.d_tilt (hd _ hx).1]
    exact sub_le_sub (add_le_add (hd _ hx).2 le_rfl) le_rfl

public lemma visible
    (h : Bridge i vis D H β c)
    (hi : Embed 1 i) (hf : D.Finite) (hu : D.RegularUSC)
    (hd : ∀ x, D.reg x → vis x ∧ H.reg (i x) ∧ D.d x ≤ H.d (i x))
    (ht : D.d ⊤ = H.d ⊤)
    (h₁ : ∀ x y, vis x → vis y → vis (x ⊓ y))
    (h₂ : ∀ x y, vis x → vis y → vis (x ⊔ y)) :
    Matches i D H ∧ Bounds vis i D H := by
  let E : Degree L := Degree.of (fun x => vis x ∧ H.reg (i x)) (fun x => H.d (i x))
    ⟨(hd _ D.reg_bot).1, (hd _ D.reg_bot).2.1⟩
    ⟨(hd _ D.reg_top).1, (hd _ D.reg_top).2.1⟩
    (fun hx hy => ⟨h₁ _ _ hx.1 hy.1, by rw [hi.inf]; exact H.reg_inf hx.2 hy.2⟩)
    (fun hx hy => ⟨h₂ _ _ hx.1 hy.1, by rw [hi.sup]; exact H.reg_sup hx.2 hy.2⟩)
    (by rw [hi.bot, H.d_bot])
    (fun hx hy => by rw [hi.inf, hi.sup]; exact H.supermod hx.2 hy.2)
    (H.bdd.imp fun _ r _ hx => r _ hx.2)
  have eq (x) (hx : E.reg x) : E.d x = H.d (i x) := Degree.d_of hx
  have re (x) (hx : D.reg x) : E.reg x := ⟨(hd _ hx).1,(hd _ hx).2.1⟩
  have k := call_tilt (E := E) h hi hf
    (fun x hx => ⟨re x hx, (hd x hx).2.2.trans_eq (eq x (re x hx)).symm⟩)
    (by rw [eq _ E.reg_top, hi.top, ht])
    (fun x hx => ⟨hx.1,hx.2,(eq x hx).symm⟩)
  have m : Matches i D H := by
    intro x hx
    refine ⟨(hd x hx).2.1, le_antisymm ?_ (hd x hx).2.2⟩
    have l := Degree.via_tilt hu k hx hx 0 le_rfl le_rfl (re x hx)
    rwa [D.callBetween_self hx, eq x (re x hx), zero_mul, sub_zero, sub_nonpos] at l
  refine ⟨m, ?_⟩
  intro a b ha hb s x hax hxb hv hx
  rw [(m _ ha).2, hi.len_eq, hi.len_eq, one_mul, one_mul, ← eq x ⟨hv,hx⟩]
  exact Degree.via_tilt hu k ha hb s hax hxb ⟨hv,hx⟩

end C11.Bridge
end OAI.NumberTheory.BSD
