module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryMid
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryCombine

/-!
# Foundry licensed
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

variable [T2Space G]
variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [PaintAPI]
  [Scope.RoomAPI] [Scope.SunAPI] [Scope.MeasAPI] [Radar.BlendAPI]
  [Slate.API]
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

theorem Valid.licensed (h : S.Valid) : S.Licensed where
  law := {
    toKeeps := h.keeps
    trace := h.trace
    jensen_h := h.jensen_h
    jensen_v := h.jensen_v
    backed := fun _ p => (S.earns_iff.mp p).1
    rate := fun hf => h.rate hf
    solar := fun hf _ => h.solar hf
    mid := fun hf => h.midpoint hf
    upper := fun hf p => h.upper hf p
    combine := fun hf hg sep u v _ _ => h.combine ⟨hf,hg,sep⟩ u v }
  present hf := h.present hf.nonneg

end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
