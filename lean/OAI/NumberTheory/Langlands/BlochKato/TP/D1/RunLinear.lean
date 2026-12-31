module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pass
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
# Scaled operators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio DC

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
 {F G L : ∀ i, Fabric (src i).R D} {J K N : Set D} {a b c d e : D} {j : ℤ}

section
variable {X Y : I → Type}
 [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)]
 [∀ i, AddCommGroup (Y i)] [∀ i, Module (src i).R (Y i)]
  (f g : ∀ i, X i →ₗ[(src i).R] Y i) (x : Double T X)

lemma twice_add :
    twice T (fun i => f i + g i) x = twice T f x + twice T g x := by
  funext b
  let y := x b
  change T.lin (fun i => f i + g i) y = T.lin f y + T.lin g y
  apply T.ext
  filter_upwards [T.rep_lin f y, T.rep_lin g y, T.rep_lin (fun i => f i + g i) y,
    T.rep_add (T.lin f y) (T.lin g y)] with _ a b c d
  rw [c,d,a,b]
  rfl

end

section
variable {r : D}
  (f g : ∀ i, (F i).Op (G i) K r) (le : d+r ≤ e) (x : Case T F K d j)

lemma run_add :
    run T (fun i => f i + g i) le j x =
      run T f le j x + run T g le j x := by
  unfold run twiceH
  simp only [Fabric.Op.add_map, Hom.add_H]
  exact twice_add ..

def runAt : (∀ i, (F i).Op (G i) K r) →+ Case T G K e j :=
  .mk' (fun h => run T h le j x) (fun _ _ => run_add ..)

lemma run_zsmul (n : ℤ) :
    run T (fun i => n • f i) le j x = n • run T f le j x :=
  map_zsmul (runAt T le x) n f

end

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
