module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.CastAPI
public import OAI.NumberTheory.Langlands.BlochKato.Cast
public import OAI.NumberTheory.Langlands.BlochKato.FoundryBasic

/-!
# Foundry of a blank-relative log

Insert a new relative chart: the cast slate changes by an overlay.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Lab EN SR

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}

namespace Plan

variable {X : Geo finiteKit} {R : Remote B X} {P : Plan R A}

namespace Log

lemma Good.sep₂ {L : P.Log} (h : L.Good) (k : P.both) :
    (L.rel.plus (L.axis false k.1)).Apart (L.axis true k.2) := by
  have left := h.rel.plus (h.axis false k.1) (h.sep _ _)
  refine ((h.axial true k.2).apart (h.axis true k.2).1 left.1 ?_).symm
  rw [Script.Chart.plus_total, map_add, ← h.relative.total, ← (h.axial false k.1).total]
  simp

@[instance_reducible]
def insert (L : P.Log) (σ) (C : Script.Chart B A) : Plan.Log { P with rel := σ } :=
  { L with rel := C }

lemma Good.insert {L : P.Log} (h : L.Good) {σ} {C : Script.Chart B A} (g : C.Presents σ)
    (r : C.Relative) : (L.insert σ C).Good :=
  ⟨g,h.axis,r,h.axial⟩

end Log

lemma Valid.blank_log (h : P.Valid) (hz : P.rel = 0) :
    ∃ L : P.Log, L.Good ∧ L.rel = .nil := by
  obtain ⟨L,g⟩ := h.exists_log
  exact ⟨{ L with rel := .nil }, ⟨by rw [hz]; exact Script.Chart.nil_presents,
    g.axis,Script.Chart.nil_relative,g.axial⟩, rfl⟩

end Plan

namespace Kit.Snap

open Analysis.Langlands

variable {F : Fam B.D} [Scene F] [Gates F] {K : Kit F} {P : Plan K.remote A}

@[instance_reducible]
noncomputable def foundry (S : K.Snap A) (L : P.Log) : Foundry F P.L where
  R := K.radar
  base := S.slate L
  wall k := ((L.axis false k.1).plus (L.axis true k.2)).total + K.deepSlot

variable [Fam.BasicAPI] {S : K.Snap A}

private lemma cast_glue [F.Sound] (hs : S.Valid) {L : P.Log} (hl : L.Good) (k : P.both) :
    Glue L.rel.total ((S.foundry L).wall k) (S.close L.rel)
      (S.cast ((L.axis false k.1).plus (L.axis true k.2)) P.rig)
      ((S.slate L).model k) :=
  hs.cast_prefix hl.rel.1 (hl.axis _ _).1 (hl.axis _ _).1 (hl.sep _ _) (hl.sep₂ k) _

variable (h : K.Valid) (hc : K.Castable) (hs : S.Valid)
  {L : P.Log} (hl : L.Good) (hz : L.rel = .nil)

include h hc hs hl hz

theorem valid_foundry : (S.foundry L).Valid := by
  have := h.cart.sound
  have wall (k) : (S.foundry L).wall k = (L.cell k).total + K.deepSlot := by
    simp [foundry,Plan.Log.cell,hz]
  exact {
    sound := h.score
    radar := h.radar
    decoupled := hc.decoupled hs hl
    wall_nonneg k := by
      rw [wall]
      exact add_nonneg (Script.Chart.Good.total_nonneg (hl.cell k).1) K.deepSlot_nonneg
    wall_age k := by
      simp only [foundry, Script.Chart.plus_total]
      rw [← (hl.axial _ _).total, ← (hl.axial true _).total]
      simp
    near k := by
      rw [wall]
      exact hs.near_cast (hl.cell k).1 _
    adm k := hc.cast hs (hl.cell k).1 _
  }

theorem modifies_insert {f : Age G} (hf : 0 ≤ f) {σ} {C : Script.Chart B A} (g : C.Presents σ)
    (r : C.Relative) {D : ℝ} (dp : 0 ≤ D) (b : B.age C.total ≤ D • f) :
    Foundry.Modifies f (S.close C) ∧
    (S.foundry L).overlay f (S.close C) = S.slate (L.insert σ C) := by
  have := h.cart.sound
  have le : C.total ≤ D • B.rel f := by
    rw [← r.total,← map_smul]
    exact B.rel.monotone b
  refine ⟨⟨Near.of_smul dp ((hs.near_close g.1).mono le), hc.close hs g.1⟩,
    (valid_foundry h hc hs hl hz).overlay_of_glue hf fun k => ?_⟩
  have h0 := (cast_glue hs hl k).2
  rw [hz, Script.Chart.nil_total, Near.zero] at h0
  have h1 := cast_glue hs (hl.insert g r) k
  exact ⟨h1.1,h0 ▸ Near.of_smul dp (h1.2.mono le)⟩

end Kit.Snap
end OAI.NumberTheory.Langlands.BlochKato
