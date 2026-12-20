module

public import OAI.NumberTheory.BSD.C06.Acquire
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
public import OAI.NumberTheory.BSD.C06.Match.ArithAPI
public import OAI.NumberTheory.BSD.C06.Pair.Spec
public import OAI.NumberTheory.BSD.C06.Frame.Output
public import OAI.NumberTheory.BSD.C05.GeoMark.Spec
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C06.Marked.Marking
public import OAI.NumberTheory.BSD.C06.Orient.API
public import OAI.NumberTheory.BSD.C06.Forge.API
import OAI.NumberTheory.BSD.Central.Arith.ExtOps
import OAI.NumberTheory.BSD.C07.Persistence.Packet.Map

/-!
# Assembly of the C06 milestone

Abstract rank stage extensions interpreted in the neutrals of strong
extensions of arithmetic systems.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06

open ShaFiniteness Stage Filter ArithSys

/-- Those rank stages that are neutral stages of suitable extensions of S. -/
def Further (S : ArithSys) (R : RankStage) : Prop :=
  ∃ T : ArithSys, T.A.Dense ∧ T.A.Trimmed ∧ Nonempty (S.Ext T) ∧ T.rankStage = R

theorem further_self (S : ArithSys) [S.A.Dense] [S.A.Trimmed] : Further S S.rankStage :=
  ⟨S, inferInstance, inferInstance, ⟨Ext.id S⟩, rfl⟩

section
variable [ArithSys.MatchAPI]

theorem ultraClosed_further (S : ArithSys) : RankStage.UltraClosed (Further S) := by
  rintro _ ⟨T, d, t, ⟨i⟩, rfl⟩
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have : UFree u := ⟨⟨id, tendsto_id.mono_left hu⟩⟩
  obtain ⟨V, d', t', j, l, lin⟩ := MatchAPI.neutralLimit T u
  exact ⟨V.rankStage, ⟨V, d', t', ⟨j.comp i⟩, rfl⟩, u, hu, ⟨{
    P := l.P
    linear := lin
    adm := l.adm
    limit := l.limit
  }⟩⟩

theorem split_further (S : ArithSys) :
    ∀ R, Further S R → R.SplitInto (Further S) := by
  rintro _ ⟨T, d, t, ⟨i⟩, rfl⟩ G _ _ _ _ _ _ A _ z hz
  obtain ⟨V, d', t', j, split⟩ := MatchAPI.mapsSplit T G
  obtain ⟨s, hs⟩ := split A z hz
  exact ⟨V.rankStage, ⟨V, d', t', ⟨j.comp i⟩, rfl⟩, j.rankMap, s, hs.symm⟩

end

/-! ## Persistence -/

open RankCircuits.EC (Geo)

section

variable [RFClosed] [SlotAPI] [Horiz.PktAPI] {S T : ArithSys} {E : Geo} {M : MarkAlg}

theorem Marked.extend (h : Marked S E M) (e : S.Ext T) : Marked T E M := by
  obtain ⟨K, pos, k⟩ := h
  refine ⟨K, pos, fun ι _ => ?_⟩
  obtain ⟨X, hv, μ, hm⟩ := k ι
  exact ⟨X.extend e, hv.extend e, X.extendMark e μ, hm.extend e⟩

theorem extend_rich (e : S.Ext T) (h : C04.Rich S E) : C04.Rich T E := by
  obtain ⟨K, pos, k⟩ := h
  refine ⟨K, pos, fun n => ?_⟩
  obtain ⟨X, hv⟩ := k n
  exact ⟨X.extend e, hv.extend e⟩

end

/-! ## The construction -/

variable [RFClosed] [SlotAPI] [Horiz.PktAPI] [AC.TestsWith.Transfer]
variable [C05.GeoRipe] [Marking]

theorem markings (X : Case) (h : C04.Milestone X) :
    ∃ S : ArithSys, S.A.Dense ∧ S.A.Trimmed ∧ S.Tests ∧
      Marked S X.E (geoMarkAlg X.E .E) ∧ (∀ c, Marked S auxCurve (geoMarkAlg X.E c)) := by
  have mark {A : ArithSys} [A.A.Dense] [A.A.Trimmed] {E : Geo} (hs : A.Tests)
      (hr : C04.Rich A E) (Y : Geo) (c : Color) :=
    Marking.get A hs E hr (geoMarkAlg Y c) (C05.GeoRipe.rich Y c) (C05.GeoRipe.ripe Y c)
  obtain ⟨S, d, t, tests, e, m⟩ := h auxCurve
  -- Mark packets for the case curve; this goes into the final payload.
  obtain ⟨S₁, d₁, t₁, ⟨f⟩, ee⟩ := mark tests e X.E .E
  have m₁ := extend_rich f m
  have tests₁ := tests.map f
  -- Mark packets for the auxiliary curve, for the pair theorem.
  obtain ⟨S₂, d₂, t₂, ⟨g⟩, me⟩ := mark tests₁ m₁ X.E .E
  have tests₂ := tests₁.map g
  obtain ⟨S₃, d₃, t₃, ⟨k⟩, mm⟩ := mark tests₂ (extend_rich g m₁) X.E .M
  refine ⟨S₃, d₃, t₃, tests₂.map k, ee.extend (k.comp g), ?_⟩
  rintro (_|_)
  · exact me.extend k
  · exact mm

variable [Pair.Theorem] [ArithSys.MatchAPI] [AG.stage.GradeAPI] [Frame.Theorem]
variable [Orient.API] [Forge.API]

public theorem assembly : Acquire where
  acquire X h := by
    obtain ⟨S, d, t, tests, ee, aux⟩ := markings X h
    obtain ⟨T, ⟨i⟩, d', t', inp⟩ := Pair.Theorem.build X.E S d t aux
    -- The next three steps operate abstractly on rank stages.
    have closed := ultraClosed_further T
    obtain ⟨R, r, out⟩ := Frame.Theorem.build closed inp (further_self T)
    obtain ⟨R', r', inp'⟩ := Orient.API.orient out (split_further T R r)
    obtain ⟨R'', r'', probes⟩ := Forge.API.synth closed r' inp'
    obtain ⟨V, d'', t'', ⟨j⟩, rfl⟩ := r''
    exact ⟨V, d'', t'', tests.map (j.comp i), ee.extend (j.comp i), probes⟩

end OAI.NumberTheory.BSD.C06
