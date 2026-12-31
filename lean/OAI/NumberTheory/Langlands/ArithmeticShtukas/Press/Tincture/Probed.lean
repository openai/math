module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.DG.Discrete
import OAI.NumberTheory.Langlands.Probe.SubLine.Discrete
import OAI.NumberTheory.Langlands.DG.Pointwise
import OAI.NumberTheory.Langlands.DG.Control
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.High

/-!
# Reading positive footprints

Positive tags on the probe canvas suffice to read and lift. No fit of
the probes with a core seal is required at this level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture

open Filter
open scoped Ac

open _root_.CategoryTheory DG Probe.SubLine

variable {K : Ac} [Tensor K] {S : Store} {W : Stock K S}
  {T : DGCat.{0}} [Stable T] (R : Tincture W T) {ι : Type} [Finite ι] (d : ι → ℕ)

def Discrete : Prop :=
  ∀ X Y, T.NoNeg (R.coat X) (R.coat Y)

variable [PatchAPI.{0}]
  {X Y : (Probe.cat ℚ d T).Obj}

private theorem conservative (s : Set (Level ι)) (p : Patch s) {f : X ⟶ Y}
    (hf : ∀ i ∈ s, IsIso ((Probe.eval ℚ d T i).map f)) : IsIso f := by
  let F := (restrict d s T).h
  have : F.Full := ⟨fun {x y} => (PatchAPI.bijective p x y).surjective⟩
  have : F.Faithful := ⟨fun {x y} => (PatchAPI.bijective p x y).injective⟩
  have : IsIso (F.map f) := by
    refine isIso_of_atV _ fun i => ?_
    dsimp only [F, restrict]
    rw [atV_pull]
    exact hf i.level i.ok
  exact isIso_of_reflects_iso _ F

theorem reflects : (R.probed d).Reflects X Y := by
  intro f h
  obtain ⟨z, hz⟩ := eventually_atTop.1 h
  exact conservative d (Set.Ici z) (.tail z .rfl) hz

variable {R d}
  {u v : Level ι → K}

omit [Finite ι] [PatchAPI.{0}] in
private theorem on_tail (h : R.Discrete)
    (a : (R.probed d).Tag X u) (b : (R.probed d).Tag Y v)
    (z : Level ι) : ∃ w, z ≤ w ∧ Clean (Set.Ici w) X Y := by
  obtain ⟨w, hw⟩ := eventually_atTop.1 ((eventually_ge_atTop z).and (a.high.and b.high))
  refine ⟨w, (hw w le_rfl).1, ?_⟩
  intro i hi j hj
  exact (h (u i) (v j)).of_iso
    (@asIso _ _ _ _ (a.ink i) (hw i hi).2.1) (@asIso _ _ _ _ (b.ink j) (hw j hj).2.2)

namespace Discrete

theorem noNeg (h : R.Discrete)
    (a : (R.probed d).Tag X u) (b : (R.probed d).Tag Y v) :
    (Probe.cat ℚ d T).NoNeg X Y := by
  obtain ⟨w, _, e⟩ := on_tail h a b 0
  exact (Patch.tail w .rfl).noNeg e

private theorem checks (h : R.Discrete)
    (a : (R.probed d).Tag X u) (b : (R.probed d).Tag Y v) :
    (R.probed d).Checks X Y := by
  intro f g hfg
  obtain ⟨z, hz⟩ := eventually_atTop.1 hfg
  obtain ⟨w, hw, e⟩ := on_tail h a b z
  exact (Patch.tail w .rfl).ext e fun i hi => hz i (hw.trans hi)

private theorem full (h : R.Discrete)
    (a : (R.probed d).Tag X u) (b : (R.probed d).Tag Y v) :
    (R.time d).Full X Y := by
  intro g hg
  obtain ⟨z, hz⟩ := high_box hg
  obtain ⟨w, hw, e⟩ := on_tail h a b z
  obtain ⟨f, hf⟩ := (Patch.tail w .rfl).exists_lift e (fun i _ => g i)
    (fun i hi j hj m => hz i j (hw.trans hi) (hw.trans hj) m.edge)
  exact ⟨f, (eventually_ge_atTop w).mono hf⟩

variable (d)

theorem reads (h : R.Discrete) : (R.time d).Reads where
  reflects := fun e => reflects R d e
  checks := h.checks
  lift := by
    intro _ _ _ _ a b _ _ ha hb _ hs
    exact (h.full a b).lift ha hb hs

end Discrete
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture
