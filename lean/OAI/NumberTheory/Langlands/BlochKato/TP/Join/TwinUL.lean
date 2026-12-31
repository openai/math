module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Twin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridUL
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingWire
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.ULPlan.TensorSub

/-!
# Swap cost in the ultralimit

For exact grids and raw grid limits.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Script Twist Filter
open scoped Ac

variable {I : Type} [Serre.Available.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (U : UFrame I)

section

variable {H : Type} [Fintype H]

local notation "L" => U.ranked C

private theorem tendsto_cost (X : (U.ranked C).cat) (p : ∀ i, Probe H (Sb (X.rep i)))
    (q : Probe H (Sb X))
    (e : ∀ j k, (L).sub X (fun i => p i j k) = q j k) :
    Tendsto (fun i => (p i).cost) U.f (nhds q.cost) := by
  obtain ⟨a,b⟩ := Probe.pointwise p ((L).sub X) ((L).sub_sup X) ((L).sub_inf X) e
  unfold Probe.cost gap
  rw [← a, ← b, ← (L).sub_inf]
  exact ((U.ranked_transfers C).sb ..).sub ((U.ranked_transfers C).sb ..)

end

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

private theorem tendsto_due {H : Type} [Fintype H] (X Y : (U.ranked C).cat)
    (x : ∀ i, Node H → Sb (X.rep i)) (y : ∀ i, Node H → Sb (Y.rep i))
    (x' : Node H → Sb X) (y' : Node H → Sb Y)
    (e : ∀ j, (U.ranked C).sub X (fun i => x i j) = x' j)
    (d : ∀ j, (U.ranked C).sub Y (fun i => y i j) = y' j) :
    Tendsto (fun i => due (x i) (y i)) U.f (nhds (due x' y')) := by
  refine tendsto_cost U (X ⊗ₒ Y) (fun i => toProbe (x i) (y i)) (toProbe x' y') ?_
  intro j k
  simp only [toProbe]
  rw [ULPlan.sub_tensor, e,d]

omit [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)] in
private theorem tracks_ul {Q : Type} [SemilatticeSup Q] [Nonempty Q]
    {H : Type} (g : ∀ i, Grid (C i) Q) (ok)
    {p : Node H → Q} (le : ∀ i, p i ≤ p .root) (j) :
    (U.ranked C).sub ((Grid.ul (U.ranked C) g ok).obj (p .root))
        (fun i => tracks (g i) le j) =
      tracks (Grid.ul (U.ranked C) g ok) le j := by
  rw [tracks, Grid.ul_inc, ← ULPlan.sub_range]
  rfl

theorem Twin.ul {P : Type} [AddCommGroup P] [Lattice P]
    {A : Anch} {b : Piers P} {k : Beacon P A}
    (W : ∀ i, Grid (C i) P) (Z : ∀ i, Grid (C i) (WPin A)) (ok ok')
    (h : ∀ i, Twin b k (W i) (Z i)) :
    Twin b k (Grid.ul (U.ranked C) W ok) (Grid.ul (U.ranked C) Z ok') := by
  intro n g hg le
  have lim := tendsto_due U
    ((Grid.ul (U.ranked C) W ok).obj (k.pole b n g .root))
    ((Grid.ul (U.ranked C) Z ok').obj (k.shore n g .root))
    (fun i => tracks (W i) le) (fun i => tracks (Z i) (k.shore_le n g))
    _ _ (tracks_ul U W ok _) (tracks_ul U Z ok' _)
  exact le_of_tendsto_of_tendsto' lim
    (((U.ranked_transfers C _).mul (U.ranked_transfers C _)).const_mul _)
    (fun i => h i n g hg le)

variable {U}
variable {H : Type} [Fintype H]
variable {P Q : Type} [SemilatticeSup P] [Nonempty P] [SemilatticeSup Q] [Nonempty Q]
  {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
  {b : ∀ i, Raw (C i) Q} {l : Grid (U.ranked C).cat Q}
  (c : Raw.Coding a g) (d : Raw.Coding b l)
  {p : Node H → P} {q : Node H → Q}
  (le : ∀ i, p i ≤ p .root) (le' : ∀ i, q i ≤ q .root)

include le in
omit [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)] in
private theorem raw_root :
    ∃ x : ∀ i, Node H → Sb ((g.obj (p .root)).rep i),
      (∀ j, (U.ranked C).sub (g.obj (p .root)) (fun i => x i j) = tracks g le j) ∧
      ∀ᶠ i in U.f, ∀ j, (c.out (p .root) i).push (x i j) = (a i).w (p j) := by
  refine ⟨_, fun _ => (c.range _).symm, eventually_all.mpr ?_⟩
  intro j
  obtain ⟨f,_,h⟩ := c.map (le j)
  filter_upwards [c.onto (p j),h] with i hi he
  rw [Mor.push_pull, ← hi.2, ← he, Mor.range_seq]

  exact inf_eq_left.mpr (Mor.push_le_range ..)

include c d in
theorem tendsto_due_raw :
    Tendsto (fun i => due (fun j => (a i).w (p j)) (fun j => (b i).w (q j)))
      U.f (nhds (due (tracks g le) (tracks l le'))) := by
  obtain ⟨x,sx,ex⟩ := raw_root c le
  obtain ⟨y,sy,ey⟩ := raw_root d le'
  apply (tendsto_due U (g.obj _) (l.obj _) x y _ _ sx sy).congr'
  filter_upwards [ex,ey,c.onto (p .root),d.onto (q .root)] with i hx hy rx ry
  exact (due_monic _ _ _ _ rx.1 ry.1 hx hy).symm

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
