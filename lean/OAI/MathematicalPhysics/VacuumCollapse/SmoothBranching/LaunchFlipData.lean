module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Reversal of Cauchy data

Used for crossing from the spacetime future convention to outward time on
a past leg (or vice versa).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

sb_fix_matrix

open scoped ContDiff Matrix.Norms.Elementwise

namespace Data

/-- Reverse $k$ for opposite time convention. -/
def flipK (d : Data) : Data := fun x => (d.h x, -d.k x)

variable (d : Data)

@[simp] lemma h_flipK : d.flipK.h = d.h := rfl

@[simp] lemma k_flipK : d.flipK.k = -d.k := rfl

@[simp] lemma h_flipK_apply (x : V 3) : d.flipK.h x = d.h x := rfl

@[simp] lemma k_flipK_apply (x : V 3) : d.flipK.k x = -d.k x := rfl

@[simp] lemma flipK_flipK : d.flipK.flipK = d := by
  funext x
  change (d.h x, - -d.k x) = _
  rw [neg_neg]

lemma flipK_pullback (f : V 3 → V 3) :
    (d.pullback f).flipK = d.flipK.pullback f := by
  funext x
  simp [flipK, pullback, Data.h, Data.k, Coord.pullback, pull]

lemma ham_flipK (x : V 3) : d.flipK.ham x = d.ham x := by
  simp [ham, Coord.ham]

private lemma nabla_neg (x : V 3) (i j k : Fin 3) :
    Coord.nabla d.h (-d.k) x i j k = -Coord.nabla d.h d.k x i j k := by
  unfold Coord.nabla pd
  rw [fderiv_neg]
  simp [← neg_add, -neg_add_rev]
  rw [sub_eq_add_neg, add_comm]

lemma mom_flipK (x : V 3) : d.flipK.mom x = -d.mom x := by
  funext j
  unfold mom
  rw [h_flipK, k_flipK]
  have hs (a b : ℝ) : -a - -b = -(a - b) := by rw [neg_sub_neg, neg_sub]
  simp only [Coord.mom, Pi.neg_apply, nabla_neg, hs, mul_neg, Finset.sum_neg_distrib]

variable {d} {x : V 3} {Λ : ℝ}

lemma ValidAt.flipK (hd : d.ValidAt x) : d.flipK.ValidAt x :=
  ⟨hd.pos, hd.symm.neg⟩

lemma VacAt.flipK (hd : d.VacAt x) : d.flipK.VacAt x :=
  ⟨hd.toValidAt.flipK, by rw [ham_flipK, hd.ham], by rw [mom_flipK, hd.mom, neg_zero]⟩

lemma VacAtΛ.flipK (hd : d.VacAtΛ Λ x) : d.flipK.VacAtΛ Λ x :=
  ⟨hd.toValidAt.flipK, by rw [ham_flipK, hd.ham], by rw [mom_flipK, hd.mom, neg_zero]⟩

lemma SmoothVac.flipK (hd : d.SmoothVac) : d.flipK.SmoothVac :=
  ⟨hd.cd.fst.prodMk hd.cd.snd.neg, fun x => (hd.vac x).flipK⟩

lemma SmoothVacΛ.flipK (hd : d.SmoothVacΛ Λ) : d.flipK.SmoothVacΛ Λ :=
  ⟨hd.cd.fst.prodMk hd.cd.snd.neg, fun x => (hd.vac x).flipK⟩

end Data

lemma TendsCAt.data_flipK {ι : Type*} {l : Filter ι} {f : ι → Data} {d : Data}
    {n : ℕ∞ω} {x : V 3} (h : TendsCAt n l f d x) :
    TendsCAt n l (fun i => (f i).flipK) d.flipK x :=
  h.andThen (contDiffAt_fst.prodMk contDiffAt_snd.neg).tendsCAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
