module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bundle.InterpolationLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bundle.InterpolationBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bundle.Logo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellPair.NumericIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.NumericTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.StationSeams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex

/-!
# Corner bridge via physical slot data

Use on MS corner stabilization:
a) recognize input (`Physical` + `Match`), b) read off via theorem
`Physical.bridge` the horizontal and divisor theory on physical packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Cut
namespace Bundle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {κ : Type} {S : Space}
variable (x : Pack → MP G κ → Cut S)

/-- Output: normal form via bundling, at ground level and giving a
Scene on ultrapower (slots on ultrapower identified with the
physical ones via coordinate change). -/
def Bridge : Prop :=
  ∃ A : Slots G κ (space S), A.Seams ∧ (∀ p, Logo x p (A.core p)) ∧
    ∀ (U : UFrame ℕ) [U.CI],
      ∃ (S' : Space) (Q : Space.UL U (fun _ => space S) S'),
        (A.map Q.diag).Scene ∧
        ∀ p, ∃ a, Iso a (full S' p) (full S' p) ∧
          ∀ f, a.image ((x p f).map Q.diag) = (A.map Q.diag).atPack p f

attribute [local instance] satTheory

private theorem bridge {A : Slots G κ (space S)}
    (h : A.Seams) (l : ∀ p, Logo x p (A.core p)) :
    Bridge x := by
  refine ⟨A, h, l, fun U _ => ?_⟩
  obtain ⟨S', ⟨Q⟩⟩ := Space.ULExists.exists_ul U (fun _ => space S) (
    by simpa using Cardinal.aleph0_le_continuum)
  refine ⟨S', Q, ⟨h.map Q.diagEmb, Q.gaugeSat.sat⟩, ?_⟩
  intro p
  obtain ⟨a, -, ha, eq⟩ := l p
  let F : S.toPP.Hom S' := Q.diag
  refine ⟨a.map F, ?_, ?_⟩
  · have : (full S p).map F = full S' p := by simp [full]
    rw [← this]
    exact ha.map F
  · intro f
    change _ = copies _ (F (A.core p f))
    rw [← map_copies, ← eq, Cut.map_image]

def body (p : Pack) : CellPair.Slice (MP G κ) S :=
  ⟨full S p, x p⟩

variable {ι : Type} [LinearOrder ι] {K : WordKit}

/-- Agreement with station data on two wires. -/
def Match (B : Station G ι K) (σ : κ → ι) : Prop :=
  ∀ p q : Pack, p.wire ≠ q.wire → ∃ r s : Station.Slice G κ,
    r.width = p.size ∧ s.width = q.size ∧
    CellPair.law (body x p) (body x q) = law B σ r s

variable {x}

-- On principal keys: if X is supported by the duo, after bundling
-- it is supported on the bundle (i.e., the formal singleton).
-- Use explicit projection/coercion in smul_eq_map to avoid timeouts.
private theorem bundle_support {p : Pack} {X Y : Cut S} (le : X ≤ Y)
    (hx : Supports (duo p) X) (hy : Supports {p.wire} Y) :
    Supports (X := Cut (space S)) {p.wire} X := by
  have z : X.In (Key.zone {p.wire}) :=
    .of_le (hy.zone (.singleton _)) le
  intro g hg
  refine (Cut.In.smul_eq_map (A := ℝ) (S := (space S).toMobilePP) (X := X) z hg).trans ?_
  refine hx.map_rename (g := diagonal g) (local_duo p) ?_
  intro w hw
  have e : root (diagonal g • w) = root w := by
    rw [root_smul, root_of_mem _ hw]
    exact hg _ rfl
  have := congrArg Wire.copy e
  exact Wire.ext rfl this

private theorem body_law (hp : Physical x) {A : Slots G κ (space S)}
    (m : A.Mobile) (d : A.MDS) (l : ∀ p, Logo x p (A.core p))
    {p q : Pack} (ne : p.wire ≠ q.wire) :
    CellPair.law (body x p) (body x q) = A.pairLaw p.chart q.chart := by
  let b (r : Pack) : CellPair.Slice (MP G κ) (space S) := body x r
  have good (r : Pack) : (b r).OK r.wire :=
    ⟨hp.has r, bare_full r, supports_full r,
      fun f => bundle_support (hp.has r f).2
        ((hp.supports r f).mono (principal r)) (supports_full r).hiK⟩
  have rel (r : Pack) : ∃ a, (b r).Link (A.slice r.chart) r.wire a := by
    obtain ⟨a, s, h, e⟩ := l r
    refine ⟨a, ?_, ?_, ?_⟩
    · change Iso _ _ (A.obj r.chart)
      rw [d.obj_chart]
      exact h
    · exact bundle_support h.rel.2 s ((supports_full r).prodI (supports_full r)).hiK
    · intro f
      change _ = A.slot r.chart f
      rw [Slots.slot_chart]
      exact e f
  obtain ⟨_, r⟩ := rel p
  obtain ⟨_, s⟩ := rel q
  exact CellPair.iso_law (S := space S) (good _) (good _) (CellPair.slice_ok d m _)
    (CellPair.slice_ok d m _) r s ne

variable [T2Space G] [SecondCountableTopology G]

/-- Normalization and Scene from physical input matched to a station. -/
theorem Physical.bridge [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] [Infinite κ]
    (hp : Physical x) (B : Station G ι K)
    (T : K.Stabilization) (mds : B.MDS) (ind : B.Indisc T)
    {σ : κ → ι} (inj : Function.Injective σ)
    (h : Match x B σ) :
    Bridge x := by
  obtain ⟨A, m, d, l⟩ := hp.atlas
  obtain ⟨C, cs, hi⟩ := B.seams mds T ind
  have mimics : A.Mimics (C.reindex σ) := by
    intro p q ne
    obtain ⟨r, s, rwid, swid, e⟩ := h p q ne
    refine ⟨_, _, Station.wire_ne r s, (r.width_chart _).trans rwid,
      (s.width_chart _).trans swid, ?_⟩
    exact (body_law hp m d l ne).symm.trans (e.trans (law_eq B σ r s T C hi))
  exact Bundle.bridge x (mimics.seams d (cs.reindex inj) m) l

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
