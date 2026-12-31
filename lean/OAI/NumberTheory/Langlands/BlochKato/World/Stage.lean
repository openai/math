module

public import OAI.NumberTheory.Langlands.BlochKato.World.Glass
public import OAI.NumberTheory.Langlands.BlochKato.World.Scenes
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth
public import OAI.NumberTheory.Langlands.PointEval

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.WindowPays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap

/-!
# World with glasses yields the spine systems

At every prime the mirror in one evaluated ray suffices.
Use zero height to anchor on fresh slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

open Spines Arith
attribute [local instance] World.good

variable {W} [EvalRank] [LengthComplete B.R.G]
  [Stabilization] [RawSpace.HaveComplete] [Space.ULExists] [SatTheory] [PlugRect]
  [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit W.mega.S]

lemma portal (h : W.Aligned) {T : Surface (C.G k)} (hg : T.good = C.good)
    (hp : T.phi = C.phi k) (p) (g : W.GlassCover p) :
    Nonempty (Portal W.slots W.stage.slots Subtype.val W.fresh.emb 0 T p (W.radix p)) := by
  obtain ⟨e,he⟩ : ∃ e, p ∈ C.good → W.P.motion.h p e = T.phi p := by
    rw [hp]
    by_cases q : p ∈ C.good
    · obtain ⟨e,r⟩ := h.projector.exists_phi q
      exact ⟨e,fun _ => r⟩
    · exact ⟨Classical.ofNonempty,fun z => (q z).elim⟩
  obtain ⟨u,f⟩ := g.front e
  obtain ⟨P,q⟩ := u.point.isPoint
  let F : Fibre (W.spec p) u := ⟨P,fun X => (q X).trans (u.point_apply X)⟩
  obtain ⟨U,c,sat,rc⟩ := F.exists_glint (M := W.mega)
  have zero {a} (x : W.fresh.space.pred a) := (W.fresh_mem _).mp (W.fresh.emb_mem x)
  obtain ⟨i,ii⟩ := rc.embeds W.fresh.emb
    (fun x y t _ =>
      ((W.mega.window (W.spec p) (-t) 0).bonus_zero_iff_sup ..).mp
        (W.full.realizes.window_flatExact (W.spec p) (-t) 0 _ _ (zero x) (zero y)))
  have a := W.anchorSlots
  refine ⟨⟨U,W.slots.map i.toHom,i,c,⟨a,⟨a.source,?_,rfl⟩,?_⟩,
    (f.mirror rc).aperture h hg he⟩⟩
  · exact ⟨(W.slots.seams_map_iff i).mpr a.source.toSeams, sat⟩
  · intro X
    obtain ⟨_,_,_,rfl⟩ := X.exists_place
    rw [Cut.map_place,Cut.map_place,Obs.cut_place,ii]

variable {T : Surface (C.G k)}

def Data.Shows (d : W.Data T) : Prop :=
  ∀ p (P : Pack) t, 0 ≤ t → t ≤ P.size → d.ambient.solid p t P.chart = W.radix p P t

variable [E.R.Ambient] [Port.Observe]
    [Zoom] [ZoomGeometry] [FaceTheory] [DivisorTheory] [Extension] {S : Roll K}

theorem Valid.makeData (h : W.Valid S) (eq : T.score = C.score S k)
    (good : T.good = C.good) (phi : T.phi = C.phi k)
    (closed : T.opened = ∅) (fin : C.goodᶜ.Finite) (hs : (C.score S k).Sound)
    (cost : Lit W.slots) (g : ∀ p, W.GlassCover p) :
    ∃ d : W.Data T, d.Shows := by
  obtain ⟨s,t,o,r,a,u⟩ :=
    assemble W.anchorSlots cost closed h.fresh_radix h.independent
      (fun p => portal h.toAligned good phi p (g p))
  refine ⟨⟨?_,?_,?_,s,fun p => o p p.2,t,r,a⟩,u⟩
  · rw [eq]
    exact h.slotsPayload hs
  · rw [eq]
    exact h.stagePayload hs
  · rwa [good]

end OAI.NumberTheory.Langlands.BlochKato.World
