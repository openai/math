module

public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C13.Light.Criterion
public import OAI.NumberTheory.BSD.C13.Realize.API
import OAI.NumberTheory.BSD.C13.Realize.Vertical
import OAI.NumberTheory.BSD.C13.Realize.Outer
import OAI.NumberTheory.BSD.C13.Realize.Profiled
import OAI.NumberTheory.BSD.C07.Profile.Price
import OAI.NumberTheory.BSD.C13.Frame.Good

noncomputable section
namespace OAI.NumberTheory.BSD.C13.Realize
open AG C07

private theorem profiles
    [Masks.GenericAPI] [Masks.InterpolationAPI] [StableAPI] [DiagTheory] [MasksKernel]
    [RFClosed] {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup}
    {R : Rot (S.goodEnv X.E) G}
    (D : Kit S X.E G (Fin d)) {K : ℝ} (h : D.Good K R)
    (B : Box) :
    ∃ c : Cost G, c.Good ∧ c.Regular (B.profile G) ∧
      ∀ (x : MObj R) (u : Shade c B), x.masks.BagGood B (.part u.p) := by
  have r : 0 < (D.pkt.R 1).rho := by rw [h.toValid.rho_one]; exact zero_lt_one
  have g := (h.good 1).kernel r
  refine ⟨_, g.cost_good, ((h.good 1).price r).regular_box r B, fun x u =>
    ⟨u.le, u.regular.lsc, (x.good.priceOf g).slotGood B u.regular⟩⟩

public theorem api
    [Masks.GenericAPI] [Masks.InterpolationAPI] [StableAPI] [DiagTheory] [MasksKernel]
    [LexLength] [SplitRank] [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCutXP]
    [Mixed.PureAPI] [BLex.ScoreAPI] [MarkAPI] [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] :
    RealizeAPI := by
  constructor
  intro _ _ X S T G e R R' v F dir d _ D K K' h h' hv J hJ L hl B w H p
  -- Common profiles, admissible also on the reborn side.
  obtain ⟨c, g, r, bag⟩ := profiles (X := X) D h B
  obtain ⟨O, mask, diag⟩ := vertical J B w h'.toValid (c := c) (fun a _ u =>
    (v.renew.bagGood _ _ _ (bag (D.obj h (.diag a)) u)).slotGood)
  obtain ⟨O', k⟩ := outer L.parts_stage p O
  -- Freeze each positive marker tuple.
  have pays : O'.Pays L.stageSplit L.lamp := by
    intro b hb
    let a : Fin d → ℚ := b ∘ y X
    have ha (i) : 0 < a i := hb (y X i) (y_mem X i)
    have eq : (vSplit X d).diag b = vWidth X a 0 := v_diag X b
    rw [show L.stageSplit.diag b = vWidth X a 0 from eq]
    have hd : GoodWidthIn (vScope X d) (vWidth X a 0) :=
      eq ▸ (vSplit X d).good_diag b
    constructor
    · refine k.refs _ L.lamp_refs hd ?_ (fun _ hw => F.aux_rank L.refs_uniform hw)
      intro W hw
      rw [L.lamp_g_refs _ hw.2]
      exact F.aux_stable L.refs_uniform hw
    obtain ⟨q⟩ := hJ B w ha
    let x := D.obj h (.diag a)
    refine ⟨_, BDiag.rho_nonneg x.x, dose v F L hv hl p hd x B w
      ⟨q.iso, q.naturality⟩ O' (bag x) ?_⟩
    intro u
    rw [k.splitTo, diag ha, q.diag_eq]
    rfl
  obtain ⟨t, P, l, I, lamp, low, m⟩ :=
    pays.realize (L.lamp_scope.trans L.stageSplit_u.symm) g r
  refine ⟨t, P, l, I, lamp, low, fun n i => ?_⟩
  rw [m, ← mask]
  exact k.mask _

end OAI.NumberTheory.BSD.C13.Realize
