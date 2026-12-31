module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Rotate
import OAI.NumberTheory.Langlands.Mark.Rename
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Nuisance wires reduction for tandem

It is enough to prove the tandem after choosing local nuisance
wires determined by left placement and left rigs. In the application,
these carry approximating sequences for horizontal insertions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN
open ArithmeticIntersections.Packet
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
variable {A Y : Lab finiteKit}

namespace Kit

open Analysis.Langlands

variable {K : Kit F}
variable {ι : Type}

variable [Fintype B.Bad]

structure TenderTest (K : Kit F) {A : Lab finiteKit} (p : Place A) (z : K.remote.Refs A)
    (i : Bool) (u : Set Wire) : Prop where
  passive {ι : Type} [Fintype ι] {Y : Lab finiteKit}
    (q : Place Y) (d : Disjoint p.wires q.wires) (away : Disjoint u q.wires)
    {f : ι → Age G} (hf : Pitched B f)
    {x} (hx : K.Paved p x)
    {w} (hw : K.remote.OneSide i w) :
    K.reckoning (p.prod q d) f x (K.remote.tens z w) =
      K.reckoning p f x z
  insert {ι : Type} [Fintype ι] {Y : Lab finiteKit}
    {q : Place Y} {d : Disjoint p.wires q.wires} (away : Disjoint u q.wires)
    {f : ι → Age G} (hf : Pitched B f)
    (stairs : ∀ j, (Set.range (f j).sig).Finite)
    {x y} (hx : K.Paved p x) (hy : K.Paved q y)
    {w : K.remote.Refs Y}
    (hw : K.remote.OneSide i w)
    {c : ι → ℝ} {V} (hc : ∀ j, 0 ≤ c j) (upper : K.Ceiling p q d y c V z w) :
    K.reckoning p f x z + K.reckoning q f y w ≤
      K.reckoning (p.prod q d) f (x+y) (K.remote.tens z w)
open Rotate

private theorem relocate {p : Place A} {q : Place Y} {u z i} (e : K.TenderTest p z i u)
    (l : Local u) (d : Disjoint p.wires q.wires) :
    ∃ g : Sym, K.TenderTest (g • p) z i u ∧ Disjoint u (g • q).wires := by
  obtain ⟨g,a,b⟩ := (Local.of_finite q.finite).relocate_fix l (.of_finite p.finite)
    (d.symm.mono_left Set.inter_subset_left)
  exact ⟨g, by rwa [p.supports g b], a.symm⟩

variable [Fam.SweepAPI] [Cart.WindowAPI] [Fam.UnfoldAPI] [SiteAPI] [Scope.ActionAPI]
  [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]

theorem tested_tandem (v : K.Valid)
    (t : ∀ {A : Lab finiteKit} (p : Place A) z i, ∃ u, Local u ∧ K.TenderTest p z i u) :
    K.Tandem where
  passive := by
    intro _ _ _ _ p q d _ hf _ hx z _ i hw
    obtain ⟨_,l,e⟩ := t p z i
    obtain ⟨g,h,a⟩ := relocate e l d
    have k := h.passive _ (apart g d) a hf (paved g hx) hw
    rwa [← Rotate.prod g _ _ d, symmetry v g hf, symmetry v g hf] at k
  insert := by
    intro _ _ _ _ p _ d _ hf f _ _ hx hy z _ i hw _ _ hc c
    obtain ⟨_,l,e⟩ := t p z i
    obtain ⟨g,h,a⟩ := relocate e l d
    have k := h.insert a hf f (paved g hx) (paved g hy) hw hc (ceiling v g c)
    rwa [← add, ← Rotate.prod g _ _ d, symmetry v g hf, symmetry v g hf, symmetry v g hf] at k

end Kit
end OAI.NumberTheory.Langlands.BlochKato
