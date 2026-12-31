module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Pact.InterpolationCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Quiet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart

/-!
# Raw kernel witness gives full treaty
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

open Set TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}

variable [NoMinOrder ι] [T2Space G]

theorem Arm.quiet {A : Station G ι K} (h : A.MDS) {n : ℕ} {X H : Word}
    {M : Mill} (u : Arm K M X (stationWord n) H)
    {D : M.α → (K.sys H).pred Mat.one}
    (r : u.Rate) (fit : u.raw.Fit D) {j} (W : Pane (A.gauge j))
    (b : A.gauge j X u.base = 0)
    (e : ∀ᶠ i in M.l, A.gauge j H (D i) = 0 ∧
      ∃ p, u.aux i = A.slot n p ∧ Pact.Early j p) :
    u.Quiet W D where
  rate := r
  fit := fit
  flat := by
    filter_upwards [e] with i hi
    obtain ⟨hd, p, eqn, hp⟩ := hi
    exact ⟨hd, flat_add (flat_cyl b u.f) (flat_cyl (eqn.symm ▸ h.flat n j p hp) u.g)⟩
  drift := by
    filter_upwards [e] with i hi
    obtain ⟨-, p, eqn, hp⟩ := hi
    rw [eqn]
    intro _ _
    exact W.zero_drift h _ _ u.sep _ p (h.flat n j p hp)

namespace Pact.Core

variable {A : Station G ι K} {P Q : Slice G ι} {z : TimeGroup G}
  {T : Pact A P Q z} {j : ι}

theorem treaty (c : T.Core j) (h : A.MDS) : T.Treaty j where
  toProper := c.toProper
  generic b := c.generic b h
  measured hp hq b W := by
    have r := c.rig b h
    have u : (T.left b).Quiet W (T.cloth b) :=
      Arm.quiet h _ (c.rate_l b h) r.left W (flat_cyl (h.flat _ _ _ hp) b.lx)
        ((c.flat hp hq).mono fun _ a => ⟨flat_cyl a.2.2 b.pair, _, rfl, a.2.1⟩)
    have v : (T.right b).Quiet W (T.cloth b) :=
      Arm.quiet h _ (c.rate_r b h) r.right W (flat_cyl (h.flat _ _ _ hq) b.ry)
        ((c.flat hp hq).mono fun _ a => ⟨flat_cyl a.2.2 b.pair, _, rfl, a.1⟩)
    exact ⟨(r.specialize u v).related, fun t => t.specialize u v, r.mark u v⟩

end Pact.Core

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
