module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Book
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig.Stitch
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Square

/-!
# Probe via recovered leaves

An active y component sees observer x via any heavy-card probe,
even if x is not active.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream
open Filter Crown
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)}
  {S : Finset (Place ℚ)}

variable [Fintype J] [DecidableEq J] [PaletteAPI K] [Fabric.ForestTheorem]
  {p : Panel K} {M : Roll F J} {spin : F.Spin}

lemma Rig.spy (r : Rig p S M spin)
    {v : Poles K} {η : ℝ} (hη : 0 < η) (recov : Recovers S η M spin (offset I v))
    {A : Set ℕ} (ha : A.Nontrivial) {x y : ℕ} (hy : y ∈ A) (xy : x ≠ y)
    {e : Seam K} (he : Heavy (width p.b v y + 1) e) :
    ∀ᶠ δ in atTop,
      ((probe S (offset I v) M x y e).pull (selectLeaf y)).ker δ =
        (recov.observe ha x).ker δ := by
  classical
  have h : (S.erase Arc.archPin).Nonempty := by
    obtain ⟨_,a,b⟩ := r.finite
    exact ⟨_,Finset.mem_erase.mpr ⟨b,a⟩⟩
  filter_upwards [freeze_glimpse r.use.loom h xy he] with δ cold
  apply Submodule.ext
  intro u
  let w := recov.extend ha u
  change u.leaf y ∈ (probe S _ M x y e).ker δ ↔ view x δ w = 0
  have hi : w.leaf y = u.leaf y := Subtype.ext (recov.extend_here ha u hy)
  rw [← hi]
  exact probe_leaf (r.sits xy he.card) w
    ((r.related_iff_heavy xy hη _).mp (w.rel x trivial y trivial xy) e he) δ
    (slot_inj (arc_pos he.card.nonneg) _ 1 (cold _ (by decide)))

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
