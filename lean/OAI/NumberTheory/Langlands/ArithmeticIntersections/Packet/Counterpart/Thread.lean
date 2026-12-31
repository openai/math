module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Mill.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Treaty
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CompareSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Poll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.PollLace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CanPoll.PollCov
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.MPMore

/-!
# Seams on the stabilized system, with fresh polls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open _root_.Filter
open scoped Ac Topology

open Set TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι]
variable {S : Space}

open Pact

structure Thread (A : Slots G ι S) (P Q : Chart G ι) (z : TimeGroup G) (j : ι) where
  M : Mill
  scheduled : M.Scheduled z
  f : M.α → Profile G
  band : Band M.l z f M.m
  c : A.Compare P Q band False
  early : Early j c.U
  from_votes : ∀ᶠ i in M.l, ∃ s : Set (Vote G ι),
    (∀ v ∈ s, v.i < j) ∧ c.D i = A.draw P.pack.chart Q.pack.chart s

theorem thread [T2Space G] [SecondCountableTopology G] [NoMinOrder ι]
    {A : Slots G ι S} (can : A.CanPoll)
    (P Q : Chart G ι) (z : TimeGroup G) (j : ι)
    (sep : P.wire ≠ Q.wire) (width : P.width = scale z * Q.width) (pos : 0 < P.width) :
    Nonempty (Thread A P Q z j) := by
  obtain ⟨k, hk⟩ := exists_lt j
  obtain ⟨u, ju, mu⟩ := exists_jordan_mass (G := G) pos.le
  have : Nonempty ι := ⟨j⟩
  let l := thin z
  have b := Band.thin z
  let e := (Iio_infinite j).natEmbedding _
  let g n := (e n).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  let σ (s : Strip G) := g '' {n | 1 / ((n : ℕ) + 1 : ℝ) < s.mass}
  have inf (s) : (σ s).Infinite := by
    apply Infinite.image inj.injOn
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds s.mass_pos))
    exact (Ici_infinite n).mono fun m h => hn m h
  have esc (i) : ∀ᶠ s in l, i ∉ σ s := by
    by_cases h : i ∈ range g
    · obtain ⟨n, rfl⟩ := h
      filter_upwards [b.tendsto.eventually_le_const
        (show (0 : ℝ) < 1 / (n+1 : ℝ) by positivity)] with s hs
      rintro ⟨m, hm, eq⟩
      obtain rfl := inj eq
      exact (not_lt.mpr hs) hm
    exact .of_forall fun _ hi => h (image_subset_range _ _ hi)
  obtain ⟨p⟩ := can.poll (p := P.pack) (q := Q.pack) sep b σ inf
  let M : Mill := ⟨_, l, inferInstance, _, b.isScale, b.tendsto⟩
  let c : A.Compare P Q b False := {
    mds := can.mds, mobile := can.mobile, sep := sep, width := width, posP := pos
    jordP := False.elim, jordQ := False.elim
    D := fun i => A.draw P.pack.chart Q.pack.chart (p.votes i)
    supports := fun _ => can.mobile.supports_draw P.pack.chart Q.pack.chart _
    lace := p.lace can.mds can.mobile sep esc can.covariant
    U := .single k u
    jordan := (MP.jordan_single ..).mpr ju
    mass := (MP.mass_single ..).trans mu
  }
  refine ⟨⟨M, ⟨id, tendsto_id, fun _ => rfl⟩, _, b, c, ?_, ?_⟩⟩
  · intro i hi
    have e : i = k := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
    exact e.symm ▸ hk
  · refine .of_forall fun i => ⟨p.votes i, ?_, rfl⟩
    intro v hv
    obtain ⟨n, -, hn⟩ := p.early i v hv
    rw [← hn]
    exact (e n).prop

namespace Thread

open Langlands

variable {A : Slots G ι S} {P Q : Chart G ι} {z : TimeGroup G} {j : ι}
  (t : Thread A P Q z j)

theorem fullL : t.M.Close
    (fun i => t.c.D i ⊔ (A.box P (t.c.L i)).lo) (fun i => (A.box P (t.c.L i)).hi) :=
  t.c.deficiencyL.transfer (.of_forall fun i => by
    dsimp only
    rw [Cut.dist_eq_gap, Cut.gap_of_le (sup_le (t.c.hiL i) (A.box _ _).le), zero_add])

theorem fullR : t.M.Close
    (fun i => t.c.D i ⊔ (A.box (t.c.R i) Q).lo) (fun i => (A.box (t.c.R i) Q).hi) :=
  t.c.deficiencyR.transfer (.of_forall fun i => by
    dsimp only
    rw [A.box_comm (t.c.R i), Cut.dist_eq_gap,
      Cut.gap_of_le (sup_le (t.c.hiR i) (A.box _ _).le), zero_add])

theorem test (x) : t.M.Close
    (fun i => t.c.D i ⊓ (A.box (P.cut x) (t.c.L i)).lo)
    (fun i => t.c.D i ⊓ (A.box (t.c.R i) (Q.cut (x.zoom z))).lo) :=
  (t.c.dist_slot (X := x) False.elim).transfer (.of_forall fun i => by
    dsimp only
    rw [t.c.mds.cyl_slot, t.c.mds.cyl_slot, A.box_comm (t.c.R i)])

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem eadd {x y : MP G ι} (s : NNReal) (p : Early j x) (q : Early j y) :
    Early j (x + s • y) := by
  intro i hi
  by_contra h
  have hx : i ∉ x.support := fun w => h (p _ w)
  have hy : i ∉ y.support := fun w => h (q _ w)
  simp at hx hy
  simp [hx, hy] at hi

theorem earlyL (hq : Early j Q.base) (i) : Early j (t.c.L i).base :=
  eadd (t.c.rate i) hq (y := t.c.U.zoom z) (by
    intro k hk; rw [MP.support_zoom] at hk; exact t.early k hk)

theorem earlyR (hp : Early j P.base) (i) : Early j (t.c.R i).base :=
  eadd (t.c.rate i) hp t.early

end Thread

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
