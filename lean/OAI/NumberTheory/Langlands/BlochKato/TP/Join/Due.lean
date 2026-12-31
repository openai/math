module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Calculus of swap probe costs
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open CategoryTheory.Langlands

noncomputable section

open scoped Ac

variable {H : Type} [Fintype H]
  {C : Ac.{0}} [Abel C] [Measured C] {X Y X' Y' : C}

theorem rk_push {f : Mor X Y} (m : f.Monic) (x : Sb X) : rk (f.push x) = rk x :=
  (len C).sb_push_monic m x

theorem cost_monic (w : Probe H (Sb X)) (z : Probe H (Sb Y))
    {f : Mor X Y} (m : f.Monic)
    (e : ∀ i j, f.push (w i j) = z i j) : z.cost = w.cost := by
  simpa only [mul_one] using
    Probe.scales f.push f.push_sup m.push_inf e 1 (by simp [rk_push m])

variable [Tensor C]

def toProbe (x : Node H → Sb X) (y : Node H → Sb Y) :
    Probe H (Sb (X ⊗ₒ Y)) :=
  fun i j => (x i).tensor (y j)

/-- The due amount for a pair of wires. -/
def due (x : Node H → Sb X) (y : Node H → Sb Y) :=
  (toProbe x y).cost

variable [TensorMeasured C]

theorem rk_tensor (x : Sb X) (y : Sb Y) :
    rk (x.tensor y) = rk x * rk y := by
  exact ((len C).rk_monic (x.incl_monic.tensor y.incl_monic)).trans (len_tObj _ _)

theorem tensor_inf (x x' : Sb X) (y y' : Sb Y) :
    (x ⊓ x').tensor (y ⊓ y') = x.tensor y ⊓ x'.tensor y' := by
  rw [Sb.tensor_eq_inf, (tRight_exact _).sub_inf, (tLeft_exact _).sub_inf,
    inf_inf_inf_comm, ← Sb.tensor_eq_inf, ← Sb.tensor_eq_inf]

theorem due_monic (x : Node H → Sb X) (y : Node H → Sb Y)
    (x' : Node H → Sb X') (y' : Node H → Sb Y')
    {f : Mor X X'} {g : Mor Y Y'} (mf : f.Monic) (mg : g.Monic)
    (e : ∀ i, f.push (x i) = x' i) (d : ∀ i, g.push (y i) = y' i) :
    due x' y' = due x y := by
  apply cost_monic _ _ (mf.tensor mg)
  intro i j
  simp [toProbe, Sb.push_tensor, e, d]

omit [Tensor C] [TensorMeasured C] in
private theorem transpose (p : Probe H (Sb X)) :
    (Probe.cost (fun i j => p j i)) = p.cost := by
  unfold Probe.cost Probe.corners Probe.veil
  rw [sup_comm]
  rw [show Probe.slot (fun i j => p j i) = p.slot from funext fun _ => sup_comm _ _]

omit [TensorMeasured C] in
theorem due_comm (x : Node H → Sb X) (y : Node H → Sb Y) :
    due x y = due y x := by
  simp only [due]
  rw [← transpose (toProbe x y)]
  apply cost_monic _ _ (tBraid Y X).hom_monic
  exact fun i j => Sb.braid_push_tensor _ _

variable (x : Node H → Sb X) (y : Node H → Sb Y)

theorem due_spectator {Z : C} (z : Sb Z) :
    due x (fun i => (y i).tensor z) = due x y * rk z := by
  let p : Probe H (Sb ((X ⊗ₒ Y) ⊗ₒ Z)) :=
    fun i j => (toProbe x y i j).tensor z
  have h : p.cost = due x y * rk z :=
    Probe.scales (fun t => t.tensor z)
      (fun _ _ => Sb.sup_tensor ..)
      (fun a b => by simpa using tensor_inf a b z z)
      (fun _ _ => rfl) _ (fun t => rk_tensor t z)
  rw [← h]
  exact cost_monic _ _ (tAssoc X Y Z).hom_monic fun _ _ => Sb.assoc_push_tensor _ _ _

theorem due_right (Z : C) :
    due x (fun i => (tRight Z).sub (y i)) = due x y * len C Z := by
  simpa only [Sb.tensor_top, Sb.rk_top] using due_spectator x y (⊤ : Sb Z)

theorem due_push {g : Mor Y Y'} (mg : g.Monic) :
    due x (fun i => g.push (y i)) = due x y :=
  due_monic _ _ _ _ (IsoA.refl X).hom_monic mg (fun _ => Mor.aid_push _) (fun _ => rfl)

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
