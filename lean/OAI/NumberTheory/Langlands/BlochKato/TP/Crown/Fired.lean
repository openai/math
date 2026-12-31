module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Native
import OAI.NumberTheory.Langlands.BlochKato.TP.Spot

/-!
# Fired tests

A gallery presenting finite tests by heating level towers is fired:
the test, peel and exam are all Stone whenever of finite length.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Filter Scale Studio CMP

namespace Gallery

variable {E : Point}

structure Fired (G : Gallery E) : Prop where
  exam : Stony E G.exam
  full (b p i) : Stony E (G.display b p i).H
  shaved (b p i) : Stony E (G.display b p i).Y

variable {G : Gallery E} {X : Type} [AddCommGroup X] [Module E.R X]
    {g : Gaze E X} {Δ : Type} [Fintype Δ] {r w : ℕ} {z : ℝ}

@[expose] def Victory (G : Gallery E) (g : Gaze E X) (Δ : Type) (r w : ℕ) : Prop :=
  ∀ᶠ b in FIN.boards, ∀ p, ∀ᶠ i in depths,
    Accord g Δ (G.display b p i) G.exam w r

theorem Prize.victory (h : G.Prize True g Δ r z w) (gc : g.Clear) (ok : G.Fired) :
    G.Victory g Δ r w := by
  filter_upwards [h.shows] with b hb
  intro p
  filter_upwards [(hb p).2 trivial] with i hi
  exact hi.1.accord hi.2 gc ok.exam (ok.full b p i) (ok.shaved b p i)

end Gallery

section

variable {E : Point} (T : Zoom E) {X Y : ℕ → Type}
    [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]

private theorem kilnStony (P : ∀ n, Submodule E.R (X n)) :
    Stony T.target (T.submodule P) :=
  T.stone_sub_of_length (Eventually.of_forall fun _ ↦ le_rfl) _

private theorem peelStony (P : ∀ n, Submodule E.R (X n)) (f : ∀ n, X n →ₗ[E.R] Y n) :
    Stony T.target (T.lin f ∘ₗ (T.submodule P).subtype).range := by
  rw [LinearMap.range_comp, Submodule.range_subtype, ← T.submodule_map]
  exact kilnStony T _

private theorem examStony :
    Stony T.target (T.Obj X) :=
  fun hf ↦ (T.full_of_length (Eventually.of_forall fun _ ↦ le_rfl) hf).stone

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime] {S : Finset VPlace} {s : Stage K} {e : Court s}
  {I : Type} [Fintype I] [DecidableEq I]
  {kit : BKF.Kit p I} {w : kit.Wing} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}

open FIN

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem tray (T : Zoom s.E) (Q : Bench s p I) (w t t' le) :
    let book := (heat T Q).fill (kiln T Q w t t' le)
    Stony T.target book.H ∧ Stony T.target book.Y := by
  intro _
  let band := fun n ↦ Q.band w t t' le (height p n)
  exact ⟨kilnStony T band, peelStony T band (fun n ↦ Q.shave (height p n))⟩

theorem Uniform.fired (T : Zoom s.E) (u : Uniform e S w ρ) (a : Axes s.b) :
    (u.gallery T a).Fired := by
  let h (b) (w : (u.gallery T a).Pin) (i : Depth) :=
    tray T (u.bench a b i.1) w.1 i.2.1 (max i.2.1 i.2.2) (le_max_left ..)
  exact ⟨examStony T (X := fun n ↦ u.sheets a (height p n)),
    fun b w i ↦ (h b w i).1, fun b w i ↦ (h b w i).2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
