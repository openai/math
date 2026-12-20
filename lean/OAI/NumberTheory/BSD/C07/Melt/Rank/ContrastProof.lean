module

public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
public import OAI.NumberTheory.BSD.C07.Trial.EulerBridge
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Contrast

import OAI.NumberTheory.BSD.C07.Melt.Rank.Reach
import OAI.NumberTheory.BSD.C07.Melt.Rank.Act
import OAI.NumberTheory.BSD.C12.BLex.Linear
import OAI.NumberTheory.BSD.C06.LexCut.Pre
import OAI.NumberTheory.BSD.C12.Test.GenAPI

/-! Calibration contrast proof via the single-trial generic reading. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen
open Trial
open AG LexMod
open scoped RealInnerProductSpace

variable [RFClosed] [stage.GradeAPI] [EncodeAPI] [MarkAPI]
variable [stage.PDDAPI] [LexSiteAPI] [LexCogenAPI]
variable [XPAPI] [XPStageAPI] [LexCutXP] [EP.EulerAPI] [Probes.API]
variable [AmbientAPI] [CoupledActAPI] [EulerBridge]

namespace Scene

variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
variable {s : Scene S E ι} {L : Leg ι} {a₀ : ι → ℚ}

theorem Solo.cal (h : s.Solo L a₀) (hp : s.probes.Good S.k.N) (q : Fin 4)
    {W : s.Y.DCut} {e : ℝ} (X : (s.coupled L a₀).F.gen.Cut)
    (hx : X.Good (L.r.halfB L.d))
    (hs : ((s.coupled L a₀).splitMap s.a L.c₁).fiber.map
      (X.eval ((s.coupled L a₀).wt s.a L.c₁)) =
        ofDual (s.mask L S.A.genPoint W (some e))) :
    ∑ σ, sign σ * len (S.A.genPoint.dbox _ _ W ⊤ ⊓
      s.hit L S.A.genPoint (some e) (q, σ)) =
      4 * (δ : ℝ)^2 * L.d.r * L.d.s *
      ⟪qb q, (s.probes.gen.H (s.coupled L a₀).F.gen 0 -
        s.probes.gen.H X.sub 0).entry L.r.y L.r.z⟫ := by
  have hl := h.valid.linear.gen
  have hf := BLex.Good.gen h.good_half
  refine Eq.trans ?_ (EulerBridge.cal L.r L.d rfl hp.gen
    ⟨hl, hf.hasGood⟩ ⟨X.isLinear hl, hx.hasGood⟩ q)
  refine Finset.sum_congr rfl fun σ _ => congrArg (sign σ * ·) ?_
  rw [← observe_mask]
  exact (h.anchored hs).read (reach ..) hp.gen hl hf hx _

end Scene

public theorem cal : ContrastAPI where
  cal := by
    intro S E P tag d ι _ T m c K B w i a₀ a ah τ e W hp hT ha hi hf hh q r C z X hx hs
    let s : Scene S E ι := ⟨P,T,a,B,w⟩
    let L : Leg ι := ⟨i,r,d,τ⟩
    have ha' : ah L.i = L.d.aq / 2 := hh
    have eq : C.wt ah (fun _ => d.cq / 2) = L.r.halfB L.d := by
      refine (s.wt₁ L a₀ ah _).trans ?_
      rw [ha']; rfl
    rw [eq] at hx
    have h : s.Solo L a₀ := Scene.solo hT ha hi hf
    exact h.cal hp q X hx hs

end OAI.NumberTheory.BSD.C07.Rank
