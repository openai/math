module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seeded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeSeed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeAligned
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Pair.TriangleLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Covariant.TriangleCovariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.LaceCut

/-!
# Deriving full seams from seed estimates and comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space}
    {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

namespace Slots

variable {A : Slots G ι S} {P Q : Chart G ι}

namespace MDS

variable (h : A.MDS) (P Q : Chart G ι)
include h

theorem has_kernel (g X Y) : (A.box P Q).Has (A.kernel P Q g X Y) :=
  ⟨le_inf (A.has_tri ..).1 (h.box_cut X Y).lo_le, inf_le_left.trans (A.has_tri ..).2⟩

theorem lo_cut_mono {X Y X' Y'} (hx : X ≤ X') (hy : Y ≤ Y') :
    (A.box (P.cut X) (Q.cut Y)).lo ≤ (A.box (P.cut X') (Q.cut Y')).lo :=
  sup_le_sup (Cut.tensor_mono (h.slot_mono P hx) le_rfl)
    (Cut.tensor_mono le_rfl (h.slot_mono Q hy))

theorem kernel_mono (g) {X Y X' Y'} (hx : X ≤ X') (hy : Y ≤ Y') :
    A.kernel P Q g X Y ≤ A.kernel P Q g X' Y' :=
  inf_le_inf le_rfl (h.lo_cut_mono P Q hx hy)

end MDS

theorem Pair.lower_seed [Infinite ι] [T2Space G] [SecondCountableTopology G]
    (h : A.Pair P Q) (b : Band l z f m)
    {X Y X₀ Y₀} (k : Knee l z m P.width Q.width X Y X₀ Y₀) :
    b.isScale.Le
      (fun a => Seam.target z P.width Q.width X₀ Y₀ * m a)
      (fun a => (A.tri P Q (f a)).gap (A.kernel P Q (f a) (X a) (Y a))) :=
  (Seam.target_le_baseBound b k).trans (b.isScale.of_eventually
    (b.jordan.mono fun _ hj => h.lower_project hj _ _))

namespace Generated

variable [Infinite ι] (h : A.Generated) (sep : P.wire ≠ Q.wire)
include h sep

theorem kernel_cut (X Y g X' Y') :
    A.kernel (P.cut X) (Q.cut Y) g X' Y' =
      A.kernel P Q g (X + X') (Y + Y') ⊔ (A.box (P.cut X) (Q.cut Y)).lo :=
  lost_proj h.mds (h.tri_cut sep ..) ..

theorem uniform (cov : A.Covariant) (f : α → Profile G) :
    Seam.Uniform (fun a => A.tri P Q (f a)) (fun a => A.kernel P Q (f a)) := by
  intro a X Y X' Y' hx hy
  rw [← h.tri_cut_gap sep, ← h.tri_cut_gap sep]
  exact cov.size_tri_eq
    (show (P.cut X).wire ≠ (Q.cut Y).wire from sep)
    (show (P.cut X').wire ≠ (Q.cut Y').wire from sep) (by rw [P.width_cut, P.width_cut, hx])
    (by rw [Q.width_cut, Q.width_cut, hy]) _

theorem law_cut {b : Band l z f m} (w : A.Law P Q b False)
    (U V) : A.Law (P.cut U) (Q.cut V) b False := by
  have c : A.Lace P Q b (fun a => A.tri P Q (f a)) False := ⟨w, fun _ => A.has_tri ..⟩
  exact (c.cut h.mds (fun _ => A.has_tri ..)
    (.of_forall fun _ => h.tri_cut sep ..)).toLaw

end Generated

namespace Seeded
variable [l.NeBot]

theorem law_pack (s : A.Seeded) {p q : Pack} (sep : p.wire ≠ q.wire)
    (b : Band l z f m) : A.Law p.chart q.chart b True :=
  Seam.Seed.law (s.seed sep b)

/-- After comparison, projection and rank covariance give uniform loss.
This upgrades the knee law to arbitrary knees. Then project from the parent
charts for the full law. -/
theorem law [Infinite ι] [T2Space G] [SecondCountableTopology G]
    (s : A.Seeded) (h : A.Generated) (cov : A.Covariant)
    (sep : P.wire ≠ Q.wire) (b : Band l z f m) :
    A.Law P Q b False := by
  have sep₀ : P.pack.wire ≠ Q.pack.wire := sep
  have sep' : (P.pack.chart : Chart G ι).wire ≠ (Q.pack.chart : Chart G ι).wire := sep
  obtain ⟨U, a, _⟩ := MP.allot (G := G) (ι := ι) infinite_univ (fun _ : Unit => ∅)
    (fun _ => 1) (fun _ => zero_le_one)
  have w : A.Law P.pack.chart Q.pack.chart b False :=
    Seam.Seed.full (s.seed sep₀ b) (h.uniform sep' cov f) (a ()).2.1 (a ()).1
  have k := h.law_cut sep' w P.base Q.base
  have e (R : Chart G ι) : R.pack.chart.cut R.base = R := by
    ext1 <;> simp
  rwa [e, e] at k

end Seeded

namespace Law

open Langlands

variable {p : Prop} {b : Band l z f m}
    (w : A.Law P Q b p) (hp : 0 < P.width) (hq : 0 < Q.width)
    {X Y : α → MP G ι} {X₀ Y₀ : MP G ι}
    (k : Seam.Bend p l z m P.width Q.width X Y X₀ Y₀)
include w hp hq

theorem band :
    b.isScale.Match
      (fun a => (A.box P Q).size (A.tri P Q (f a)))
      (fun a => (P.width + scale z * Q.width) * m a) := by
  refine (w.loss (Seam.Bend.zero b hp hq)).transfer (.of_forall fun a => ?_)
  rw [kernel_zero_zero, (A.has_tri ..).size_eq_gap]
  simp [Seam.target]

include k
theorem size_kernel :
    b.isScale.Match
      (fun a => (A.box P Q).size (A.kernel P Q (f a) (X a) (Y a)))
      (fun a => (X₀.mass + scale z * Y₀.mass) * m a) := by
  refine ((w.band hp hq).sub (w.loss k)).transfer (.of_forall fun a => ?_)
  rw [Cut.gap_of_ge (show A.kernel P Q (f a) (X a) (Y a) ≤ _ from inf_le_left),
    Ivl.size_def, Ivl.size_def, Seam.target]
  ring

omit hp hq in
theorem tendsto_gap {X' Y' X₁ Y₁}
    (k' : Seam.Bend p l z m P.width Q.width X' Y' X₁ Y₁)
    (e : (Seam.combine z X₀ Y₀ - Seam.combine z X₁ Y₁).mass = 0) :
    Tendsto (fun a => (A.kernel P Q (f a) (X a) (Y a)).gap
        (A.kernel P Q (f a) (X' a) (Y' a)) / m a) l (𝓝 0) := by
  refine b.isScale.match_const_iff.mp ⟨?_, b.isScale.of_eventually (.of_forall fun a => ?_)⟩
  · have g := w.gap k k'
    rwa [e] at g
  · rw [zero_mul]
    exact Cut.gap_nonneg ..

end Law

/-- Combining menu covariance and generation with the seeds and scalar
Market. -/
theorem Seeded.seams [Infinite ι] [T2Space G] [SecondCountableTopology G]
    (s : A.Seeded) (h : A.Generated) (cov : A.Covariant)
    (market : Market A.number) : A.Seams where
  toGenerated := h
  market := market
  size := cov.size
  band_size {_ l _ _ _} b {_ _} sep hp hq := by
    rcases eq_or_ne l ⊥ with rfl | hl
    · exact tendsto_bot
    have : l.NeBot := ⟨hl⟩
    exact b.isScale.match_const_iff.mp ((s.law h cov sep b).band hp hq)
  kernel_size {_ l _ _ _} b {_ _} sep hp hq {_ _ _ _} k := by
    rcases eq_or_ne l ⊥ with rfl | hl
    · exact tendsto_bot
    have : l.NeBot := ⟨hl⟩
    exact b.isScale.match_const_iff.mp
      ((s.law h cov sep b).size_kernel hp hq ⟨k, False.elim, False.elim⟩)
  kernel_gap {_ l _ _ _} b {_ _} sep _ _ {_ _ _ _} k {_ _ _ _} k' e := by
    rcases eq_or_ne l ⊥ with rfl | hl
    · exact tendsto_bot
    have : l.NeBot := ⟨hl⟩
    exact (s.law h cov sep b).tendsto_gap ⟨k, False.elim, False.elim⟩
      ⟨k', False.elim, False.elim⟩ e

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
