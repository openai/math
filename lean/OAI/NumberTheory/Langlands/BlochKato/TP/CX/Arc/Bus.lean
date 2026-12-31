module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Cable
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PowOp

/-!
# Bus wires: packing a message array
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc


variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {E : Point} (T : Zoom E) (F : ℕ → Fabric E.R D)
  (I : Type) [Fintype I] (k : Set D) (a : ℕ → D)

abbrev lineX (n : ℕ) := (F n).slot k (a n)

abbrev busX (n : ℕ) := ((F n).pow I).slot k (a n)

def emit (i : I) : Cable (lineX F k a) (busX F I k a) :=
  fun n => (((F n).powSpokes I).inl k i).diag _

def readBus (i : I) : Cable (busX F I k a) (lineX F k a) :=
  fun n => (((F n).powSpokes I).pr k i).diag _

def pack : (I → Wire T (lineX F k a)) →ₗ[T.target.R] Wire T (busX F I k a) :=
  ∑ i, (send T (emit F I k a i)).comp (LinearMap.proj i)

theorem pack_eq (x) : pack T F I k a x = ∑ i, send T (emit F I k a i) (x i) :=
  LinearMap.sum_apply ..

theorem read_emit (i j : I) (x) :
    send T (readBus F I k a i) (send T (emit F I k a j) x) = if i = j then x else 0 := by
  apply T.ext
  filter_upwards [send_live T (readBus F I k a i) (send T (emit F I k a j) x),
    send_live T (emit F I k a j) x, T.rep_zero (X := fun n => (lineX F k a n).H 1)]
    with _ h g z
  rw [h,g,← LinearMap.comp_apply, ← DC.Hom.comp_H]
  unfold readBus emit
  rw [Spokes.pr_inl_diag]
  split <;> simp [z]


theorem read_pack (i : I) (x) : send T (readBus F I k a i) (pack T F I k a x) = x i := by
  simp [pack_eq, read_emit]

theorem pack_injective : Function.Injective (pack T F I k a) := by
  intro x y e
  funext i
  rw [← read_pack T F I k a i x, e, read_pack]

theorem read_ext {x y} (h : ∀ i, send T (readBus F I k a i) x = send T (readBus F I k a i) y) :
    x = y := by
  apply T.ext
  filter_upwards [eventually_all.mpr fun i => send_live T (readBus F I k a i) x,
    eventually_all.mpr fun i => send_live T (readBus F I k a i) y] with _ f g
  apply (((F _).powSpokes I).H_bij k _ 1).1
  exact funext fun i => ((f i).symm.trans (congrArg (fun z => T.rep z _) (h i))).trans (g i)


variable (b : ℕ → D)

theorem read_lift (e : ∀ᶠ n in uf.f, a n ≤ b n) (i : I) (x) :
    send T (readBus F I k b i)
      (send T (fun _ => sendUp _ k (a _) (b _)) x) =
    send T (fun _ => sendUp ..) (send T (readBus F I k a i) x) := by
  apply send_square
  filter_upwards [e] with _ h
  unfold readBus
  rw [sendUp_eq _ _ h, sendUp_eq _ _ h, powSpokes_pr, Op.coeff_diag, Op.coeff_diag]
  exact DC.Hom.ext_apply fun _ => powEval_up _ _ _ _


theorem read_res {l} (r : k ⊆ l) (i : I) (x) :
    send T (readBus F I l a i) (send T (fun _ => res _ r _) x) =
      send T (fun _ => res _ r _) (send T (readBus F I k a i) x) := by
  apply send_square
  filter_upwards with _
  unfold readBus
  simp only [powSpokes_pr, Op.coeff_diag]
  exact DC.Hom.ext_apply fun _ => powEval_res _ _ _ _

variable {c : ℕ → D} (v : ∀ n, Matrix I I (Fabric.Op (F n) (F n) k (c n)))

def car (n) := ((F n).powSpokes I).block ((F n).powSpokes I) (v n)

def drive : Cable (busX F I k a) (busX F I k b) :=
  fun n => dispatch (car F I k v n) _ _

theorem read_drive (e : ∀ᶠ n in uf.f, a n + c n ≤ b n) (i) (x) :
    send T (readBus F I k b i) (send T (drive F I k a b v) (pack T F I k a x)) =
    ∑ j, send T (fun n => dispatch (v n i j) _ _) (x j) := by
  rw [pack_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← send_comp]
  apply send_chain
  filter_upwards [e] with n h
  unfold cableComp readBus emit drive car
  rw [dispatch_eq _ h, dispatch_eq _ h, ← Op.putL_map, ← Op.putR_map, ← Spokes.entry_apply,
    Spokes.entry_block]


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
