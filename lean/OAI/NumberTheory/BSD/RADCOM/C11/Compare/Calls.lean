module

public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.CallsSig
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Core
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Clamp
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# From vertical-horizontal comparison to interval calls
-/

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set
universe u

variable {L : Type u} [RankLat L] {d h : Deg L ℝ} {vis : Set L} {β c : ℝ}

/-- Restrict to visible locus; the visible bound now gives an upper
bound on charged energy there. -/
private theorem visible_energy
    (q : d.Compare h vis β c) (hd : d.EFin) (hh : h.EBase)
    {A : F L} (hA : d.FinReg A) :
    ((h.restrict (· ∈ vis)).charge A 1).energy ≤ (d.charge A 1).energy := by
  rw [← (hd.charge A zero_le_one).coe_s, energy_le_coe_iff]
  intro T hT
  have hT' : h.FinReg T := ⟨hT.simple, fun t => (hT.mem t).1⟩
  have u := q.visible_bound hd hA ⟨hT.simple, fun t => (hT.mem t).2⟩ hT'
  rw [cost_obj hh A hT'] at u
  exact (sub_le_sub_iff_right _).mp u

private def Beats (h d : Deg L ℝ) :=
  ∀ x, d.Reg x → h.Reg x ∧ d.deg x ≤ h.deg x

private theorem call_le (hd : d.Feasible) (hh : h.Feasible) (hle : Beats h d) (t : ℝ) :
    d.H t ≤ h.H t := by
  refine hd.H_le_iff.mpr fun x hx => ?_
  exact le_trans (sub_le_sub_right (hle x hx).2 _) (hh.score_le_H t (hle x hx).1)

/-- Cost domination opposite call domination gives equality. -/
private theorem call_eq (hd : d.EFin) (hh : h.EBase) (hle : Beats h d)
    (ht : d.deg ⊤ = h.deg ⊤) (he : h.energy ≤ d.energy) :
    d.H = h.H := by
  have hh' : h.EFin := ⟨hh,ne_top_of_le_ne_top hd.small he⟩
  have hc := call_le hd.feasible hh'.feasible hle
  have hp (t) : d.put t ≤ h.put t := by
    rw [put,put,score,score,ht]
    exact sub_le_sub_right (hc _) _
  rw [← hd.coe_s, ← hh'.coe_s, EReal.coe_le_coe_iff] at he
  funext t
  rw [← hd.slope_call, ← hh'.slope_call, hd.slope_eq_of_s hh' rfl hc hp he]

private theorem dil_charge (d : Deg L ℝ) (A : F L) {r : ℝ} (hr : 0 ≤ r) :
    d.charge (dil r A) 1 = d.charge A r := by
  simp [charge, plus, pair_dil_left hr, mul_comm]

public theorem provideCompareCalls : CompareCalls.{u} where
  callsAgree := by
    intro L _ d h vis β c q hb hd hh hu hv hle ht
    let k := h.restrict (· ∈ vis)
    have bt : Beats k d := by
      intro x hx
      obtain ⟨hx,hx',hle'⟩ := hle x hx
      exact ⟨⟨hx',hx⟩,hle'⟩
    have vb := (hle ⊥ hd.bot).1
    have vt := (hle ⊤ hd.top).1
    have hk : k.EBase :=
      ⟨hh.toLaw.restrict _ vb
        (fun _ _ x y => hv.supClosed x y) (fun _ _ x y => hv.infClosed x y),
       hh.top, vt⟩
    have fk : k.Feasible :=
      (q.eFin hb vb vt hd hh).feasible.restrict ⟨⊥,hh.bot,vb⟩
    have dw : d.Weak := ⟨hd.toLaw, hu, hd.feasible.bdd, hd.feasible.host⟩
    have ca {A} (hA : d.FinReg A) : (d.charge A 1).H = (k.charge A 1).H := by
      refine call_eq (hd.charge A zero_le_one) (hk.charge A zero_le_one) ?_ ?_
        (visible_energy q hd hh hA)
      · exact fun x hx => ⟨(bt x hx).1, add_le_add_left (bt x hx).2 _⟩
      · exact congrArg (· + _) ht
    have abs {a b} (ha : d.Reg a) (hb : d.Reg b) (hab : a ≤ b) :
        (d.restrict (· ∈ Icc a b)).H = (k.restrict (· ∈ Icc a b)).H := by
      have ne : ∃ x, k.Reg x ∧ x ∈ Icc a b := ⟨a,(bt a ha).1,le_rfl,hab⟩
      apply le_antisymm
      · exact call_le (hd.feasible.restrict ⟨a,ha,le_rfl,hab⟩) (fk.restrict ne)
          (fun x hx => ⟨⟨(bt x hx.1).1,hx.2⟩,(bt x hx.1).2⟩)
      · refine dw.restrict_le_of_clamp ha hb hab fk ne (fun n hn => ?_)
        rw [← dil_charge k _ hn, ← dil_charge d _ hn]
        exact (ca ((hd.finReg_clampFlag ha hb).dil n)).ge
    have sc {x} (hx : d.Reg x) (t) : d.score t x = k.score t x := by
      rw [← H_restrict_singleton hx, ← H_restrict_singleton (bt x hx).1, abs hx hx le_rfl]
    refine ⟨fun hx => (bt _ hx).1.1, ?_, ?_, abs⟩
    · intro x hx
      exact sub_left_inj.mp (sc hx 0)
    · intro a b ha hb hab
      change _ = (k.interval a b).H
      funext t
      rw [hd.feasible.H_interval_score ha hab, fk.H_interval_score (bt a ha).1 hab,
        abs ha hb hab, sc ha]

end OAI.NumberTheory.BSD.RADCOM.Deg
