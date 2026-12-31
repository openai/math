module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StageReady
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StageReflection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Stage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Viewpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Powered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitRetAPI.LimitRetClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Priced
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureFixed
import OAI.NumberTheory.Langlands.Base.WealthClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.LiftWireAPI.LiftWireClosure

/-!
# Release closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open Arith First

theorem release {D : Base} [D.Regular] [Full D.R] (p : StagePower D) :
    Release D := by
  intro o T M h k m W hm hw X P hr
  obtain ⟨E,hf,hs,d⟩ := diagram_of_return h hm hw hr
  let := avgHubAPI
  exact ⟨hr,E,hf,hs,d,fun {_} ts => p.copy viewpoint hw d.1.works ts⟩

theorem release_valid (D : Base) [D.Valid] : Release D := by
  apply release
  intro _ _ _ _ hw hx hs
  exact poweredAPI.identify hw hx hs

theorem power_literal {B D : Base} [B.Valid] [D.Regular] [Full D.R] [Trimmed D.R]
    {r : Base.Relay dockU (fun _ => B) D} (h : LiteralPower r) :
    StagePower D := by
  let := Arith.HaveTiltTrick.proved
  let := Arith.HaveCanSpec.proved
  let := Arith.haveGroupingKit
  let := haveHorizonFrob
  let := LimitRetAPI.proved
  let := Epoch.LiftWireAPI.proved
  intro _ _ _ _ hw hx hs
  exact literal_stage_power h hw hx hs

theorem release_literal {B D : Base} [B.Valid] [D.Regular] [Full D.R] [Trimmed D.R]
    {r : Base.Relay dockU (fun _ => B) D} (h : LiteralPower r) :
    Release D := by
  apply release
  intro _ _ _ _ hw hx hs
  exact power_literal h hw hx hs

theorem wide_literal {B D : Base} [B.Valid] [Full D.R] [Trimmed D.R]
    {r : Base.Relay dockU (fun _ => B) D} (h : LiteralPower r) :
    ∃ _ : D.Regular, Wide D := by
  let := Base.haveWealth
  have w := Base.HaveWealth.relay (fun _ => Base.HaveWealth.start B) r
  let := avgHubAPI
  have := w.regular
  refine ⟨this, w.ribbon, release_literal h, ?_⟩
  intro _ _ _ _ _ hw hx hs hi
  exact StagePower.both viewpoint (by
    intro _ _ _ _ hw hx hs
    exact power_literal h hw hx hs) hw hx hs hi

theorem stagebook : Stagebook := by
  obtain ⟨sun, fire, recg, f⟩ := fixed_theorem
  refine ⟨sun, fire, recg, ?_⟩
  intro B _
  obtain ⟨D, df, r, hr, ht, h⟩ := f B
  obtain ⟨hrg,hd⟩ := wide_literal hr
  refine ⟨D, hrg, df, r, hr, ht, hd, ?_⟩
  intro o T C N _ _ P G _ k m W hm hw
  have hh := (priced P G).1
  obtain ⟨A, ha⟩ := h P G k m W hm hw _ (inv_pos.mpr (m.r_pos hm _))
  exact ⟨hh, A, ha, Release.register (release_literal hr) hh hm hw ha⟩

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
