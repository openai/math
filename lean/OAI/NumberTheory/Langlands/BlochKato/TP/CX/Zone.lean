module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern.Unwind
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern.Moor

/-!
# Final testing algebra

We want to demand that nominal test results vanish simultaneously
on both sides. It suffices to test membership in the inverse image
of a correspondence in higher cohomology.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

namespace Path

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {X Y : Node R D} {a b : D}

/-- Inverse image test; vacuous if price not met. -/
def zone (p : Path X Y) (a : D) (s : Submodule R (Y.obj b)) :
    Submodule R (X.obj a) :=
  ⨅ h : a + p.fee ≤ b, s.comap (p.map h)

theorem mem_zone {p : Path X Y} {s : Submodule R (Y.obj b)} {x : X.obj a} :
    x ∈ zone p a s ↔ ∀ y, Lands p x y → y ∈ s := by
  rw [zone, Submodule.mem_iInf]
  constructor
  · intro h y l
    rw [l.uniq ((p.runs l.le).lands x)]
    exact h l.le
  · intro h k
    exact h _ ((p.runs k).lands x)

end Path

namespace Lantern
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {E : Point} {I : Batch}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {U P X : Hull E I G} {D ι : Type}
variable {x y z : ℕ} {K : Set (HD I G)} {d d' e e' fee : HD I G}
variable {S : Finset (Place ℚ)}

variable {l : Lantern U P X D ι} {a : Trip I G x z}
variable {gamma : Submodule E.R (l.V (a.add K) e d2)} {v : l.V K d d1}

variable [Fintype ι] {m : l.Bill fee} {s : Fuse I G x y z}

/-- For a primed pair, move payment to the output. Reduce the
membership test to: start unpaid, test, and *then* pay. -/
theorem Primed.test (p : l.Primed s m d' v) (ok : m.OK S)
    (b : l.Here K) (ha : a.Ok (Envoy S)) (target : e' + fee = e)
    (earn : ∀ w : l.V K d' d1, l.Seed s w →
      ∀ u : l.V (a.add K) e' d2, Lands (l.assay a K) w u →
        ∀ paid : l.V (a.add K) e d2, Lands (l.bill m (a.add K) d2) u paid →
          paid ∈ gamma) :
    v ∈ zone (l.assay a K) d gamma := by
  obtain ⟨w,seed,pay⟩ := p
  rw [mem_zone]
  intro paid test
  have whole := pay.seq test
  rw [← ok.assay_bill b ha] at whole
  obtain ⟨u,h,k⟩ := whole.splitBefore target
  exact earn w seed u h paid k

end Lantern
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
