module

public import OAI.NumberTheory.Langlands.BlochKato.Lottery.SlateAverage
public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic

/-!
# Lipschitz changes and reserve averaging
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Section.Fam
open scoped NNReal ENNReal

namespace Slate

variable {D : DivSys} {F : Fam D} [F.Sound] {L} (S : Slate F L)
variable [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private theorem potMean_axis (i) :
    (keys L).PotMean (fun k => (S.model k).axis i) :=
  (keys L).potMean _ fun k => (S.model k).axis_l2 i

theorem axis_mean_ft (i) : (S.axis i).hn.L2 := (S.potMean_axis i).l2

theorem reserve_avg (h : S.Decoupled)
    {c : keys L → ℝ} (e : ∀ k, (S.model k).pair.HasReserve (c k)) :
    S.pair.HasReserve ((keys L).avg c) :=
  Lottery.reserve_independent _ _ _ _ (fun k => (S.model k).axis_l2 false)
    (fun k => (S.model k).axis_l2 true) h.h h.v c e

variable [OrdinaryAPI]

private theorem axis_dom (i) :
    (S.axis i).potential.dom = (F.free.axis i).potential.dom := by
  ext x
  have mem := (S.potMean_axis i).mem x
  have eq k : ((S.model k).axis i).potential.dom = _ := F.ord.pot_dom _ F.free i
  obtain ⟨k,hk⟩ := (keys L).positive_atom
  exact mem.trans ⟨fun h => eq k ▸ h k hk, fun h k _ => (eq k).symm ▸ h⟩

private theorem axis_eq (i) {x} (hx : x ∈ (F.free.axis i).potential.dom) :
    (S.axis i).potential x = (keys L).avg fun k => ((S.model k).axis i).potential x :=
  (S.potMean_axis i).val (show x ∈ (S.axis i).potential.dom by rwa [axis_dom])

variable [BasicAPI] [Scope.SunAPI]

omit [RRAPI] [Degree.EnergyAPI] [Degree.GridAPI] in
private theorem lip_change (M : F.Model) (i) :
    ∃ C : ℝ, ∀ x ∈ (F.free.pot i).dom, ∀ y ∈ (F.free.pot i).dom,
      (M.pot i x - F.free.pot i x) - (M.pot i y - F.free.pot i y) ≤ C * dist x y := by
  obtain ⟨d,hd,l,u⟩ := M.bounds
  have h : Near (d : D) F.free M := by
    refine ⟨⟨1, zero_le_one, ?_⟩, ⟨1, zero_le_one, ?_⟩⟩
    · rwa [one_smul, le_twist_iff, ← line_zero, F.basic.twist_line, add_zero]
    · rwa [one_smul, ← line_zero, F.basic.twist_line, add_zero]
  rcases (D.deg_nonneg hd i).eq_or_lt with e|e
  · exact ⟨0,fun x hx y hy => by rw [F.ord.pot_J hd h hx,F.ord.pot_J hd h hy,← e]; simp⟩
  let R := F.axisScope d F.free i
  have v : R.Valid := F.valid_axisScope hd _ e
  refine ⟨D.deg d i * dist (R.pt M) 0,fun x hx y hy => ?_⟩
  rw [F.ord.pot_J hd h hx,F.ord.pot_J hd h hy,add_sub_cancel_left,
    add_sub_cancel_left,← mul_sub,mul_assoc]
  have p := ((Scope.SunAPI.sunFacts v).1.lip_J_left (R.pt M)).dist_le_mul x y
  rw [Real.dist_eq] at p
  exact mul_le_mul_of_nonneg_left (le_of_abs_le p) e.le

theorem projection_build [ReserveAPI] : S.Projection where
  pot_dom := S.axis_dom
  pot_eq i := S.axis_eq i
  lip i := by
    choose C h using fun k => lip_change (S.model k) i
    let P := keys L
    refine ⟨P.avg C,fun x hx y hy => ?_⟩
    have l := P.avg_le (fun k => h k x hx y hy)
    simp only [Lottery.avg_sub,Lottery.avg_const,Lottery.avg_mul] at l
    rw [S.axis_eq i hx,S.axis_eq i hy]
    exact l
  reserve h hf := S.reserve_avg h fun k => Model.hasReserve_chi (hf k)

end Slate

end OAI.NumberTheory.Langlands.BlochKato
