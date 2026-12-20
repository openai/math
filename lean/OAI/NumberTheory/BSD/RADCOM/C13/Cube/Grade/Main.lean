module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Seeds
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.TransferService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.PairingService
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Base
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle

/-!
# Conservation on cubes from seeds
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

namespace Scene

variable (s : Scene)

private theorem fromP_cal
    {X X₀} (h : s.A.gen.FlatCut X) (k : s.fromP X X₀) :
    Calibration.From s.m s.ta s.tw s.A.gen (s.o.J.gen.obj 0) s.g X X₀ where
  lex := h.toLexCut
  diag {a w} ha hw := by
    have := k ha hw HMat.Width.zero
    dsimp only at this
    rwa [zero_add] at this

variable [Calibration.TransferService]

private theorem to_cal
    {ε} {u : Tiling s ε} {X} (hs : s.Sown u X)
    {p p'} (hp : ∀ k, s.fromP (p k) (X k))
    (good : Good s.m s.A s.H s.F s.ta s.tw s.B.nuLo ε ⟨u.n,p,p',u.q⟩)
    {τ e L Y} (safe : Safe s.B s.ta s.tw e L)
    (hy : s.fromP Y (s.cut τ e L)) (hflat : s.A.gen.FlatCut Y) :
    Cal s.m s.A s.ta s.tw (cutGram s.A.gen s.Q'.g) Y ε ⟨u.n,p,p',u.q⟩ := by
  have hm := s.panel.core
  have hgen : s.A.gen.IsMixed s.m.markers {va} (s.m.tail s.ta s.tw) :=
    ⟨hm.ex.gen, hm.linear.gen, hm.disjoint, hm.tail, hm.supp, hm.dom⟩
  have pk (k) := s.fromP_cal (good.lift k).left.flat (hp k)
  have cell (k) := Calibration.TransferService.transfer
    s.marks s.axis.goodQ'.good_g hgen s.relay.source_mixed s.relay.iso
    (s.fromP_cal hflat hy) (pk k) (pk (k+1)) (hs.cal safe τ k)
  exact ⟨fun k => (cell k).left_meet, fun ha hw i k _ => (cell k).cell ha hw i⟩

variable [TilingTheory] [SeedTheory] [SproutTheory]
    [SingleService] [PairingService] [JointService]

private theorem works : Stable s.s s.M s.o.J s.p s.B s.ta s.tw s.A s.F s.g where
  ready := by
    refine JointService.ready s.base ?_
    intro ε hε
    obtain ⟨u⟩ := TilingTheory.tiles s hε
    obtain ⟨X,hs⟩ := SeedTheory.sow s u
    obtain ⟨p,p',hp,good⟩ := SproutTheory.sprout s u hs.seed
    exact ⟨_,good⟩
  single safe hy lift := by
    have pair := PairingService.pairing s.axis.goodQ' s.base (s.axis.cal.gram rfl)
    refine SingleService.primary (ν := s.B.nuLo) s.base pair ⟨lift, ?_⟩
    intro ε hε
    obtain ⟨u⟩ := TilingTheory.tiles s hε
    obtain ⟨X,hs⟩ := SeedTheory.sow s u
    obtain ⟨p,p',hp,good⟩ := SproutTheory.sprout s u hs.seed
    exact ⟨_, good, s.to_cal hs hp good safe hy lift.left.flat⟩

end Scene

public theorem grade [Calibration.TransferService]
    [TilingTheory] [SeedTheory] [SproutTheory]
    [SingleService] [PairingService] [JointService] : Grade where
  stable i _ Q R K _ M _ _ j o _ v V Q' s p B ta tw A F g axis ok ta_pos tw_pos bh panel relay :=
    Scene.works {
      i, Q, R, K, M, j, o, v, V, Q', s, p, B, ta, tw, A, F, g, axis, ok, ta_pos, tw_pos, bh,
      panel, relay, T := _, W := _, D := _, Ps := _, G := _, n := _, d := _
    }

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
