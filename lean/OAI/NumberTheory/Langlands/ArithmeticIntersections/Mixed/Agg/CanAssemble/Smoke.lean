module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FoldWin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-!
# Passing local inclusions against profile slots to an aggregate Hub
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg.CanAssemble

open Arith Filter
variable {I : Type} {U : UFrame I} {R : I → Arith} {ι : I → Type} {S : Arith} {A : Agg U R S ι}
  {T K B L} (D : A.CanAssemble T K B L) {x : HubGrid R ι}

include D

theorem smoke [HaveSpecWin] [WindowAPI] [LimitSpecAPI]
    {r w} (hx : x.Works U T K r w)
    {F} (hF : F ∈ L) (v f) {a b : ℝ} (hab : a ≤ b)
    {c d} (hc : A.Cut x.X c d) {e : ℝ}
    (clear : ∀ᶠ i in U.f, ∀ j, (e : EReal) ≤ (x i j).X.d (c i j))
    (h : ∀ᶠ i in U.f, ∀ j,
      ((T i F).spec v).sp a b _ ((x i j).slot F f) ≤ ((T i F).spec v).sp a b _ (c i j)) :
    ((B F).spec v).sp a b _ ((A.hub x).slot F f) ≤ ((B F).spec v).sp a b _ d := by
  have := A.finite
  have := A.nonempty
  have hm (i) : ((T i F).spec v).Good := (D.reaches.also i).spec hF v
  have hn := D.reaches.tgt.spec hF v
  obtain ⟨p⟩ := D.reaches.place hF v
  have hs := D.cut_slot hx hF f
  have tightC : Tight U _ (A.rowCut x.X c) := by
    refine tight_of_bdd _ e ?_
    filter_upwards [clear] with i hi
    simpa only [avgReal.const] using (D.ready.valid i).le_d _ _ (fun _ => e) hi
  have tightS := (D.transfer.controlled (D.hubs hx)).2.2 F hF f
  let m i := (T i F).spec v
  have incl := (WindowAPI.laws p (A.bridge x.X hc.ui) a b)
  erw [← LimitSpecAPI.tight p m _ _ hc.cut tightC a b,
      ← LimitSpecAPI.tight p m _ _ hs.cut tightS a b]
  apply incl.le
  filter_upwards [h] with i hi
  have eq (c : x.X.Cuts) :=
    (A.avg i).win_sp _ _ _ (x.X i) (HaveSpecWin.laws _ (m i) hab) (c i)
  erw [← eq (fun i j => (x i j).slot F f), ← eq c]
  rw [← inf_eq_left, ← Avg.win_inf]
  exact congrArg _ (funext (fun j => inf_eq_left.mpr (hi j)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg.CanAssemble
