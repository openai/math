module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Statements
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Laws
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Cloud
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Shape.Gradient

/-!
# Rectangular independence
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

variable {C : Ac.{0}} [Tensor C]
variable {I J : Type} {X U : C} {Y : I → C} {V : J → C}
variable {K : Type}

public theorem intrinsic [Finite I] (r : Rank C) (A : Rows X Y) :
    Intrinsic r A where
  reading _ _ := ⟨Reading.eq, by rintro rfl; exact entropy_reading ..⟩
  continuous := entropy_joint_cts A
  mono hz := entropy_order A (sup_le_sup hz le_rfl)
  homog z {_} hc := entropy_scale r A hc z
  convex := (entropy_shape r A).convex
  submodular := entropy_sub r A
  natural _ _ keep := entropy_natural keep A
  exp_derivative := (entropy_shape r A).exp_path

section

variable [Finite I] [Finite J] [Finite K]

structure Mark (r : Rank C) (I : Type) [Finite I] where
  X : C
  Y : I → C
  A : Rows X Y
  z : I → ℝ
  hz : 0 ≤ z
  pos : 0 < entropy r A z

namespace Mark

variable {r : Rank C} (a : Mark r I) (b : Mark r J) (c : Mark r K)

def both : Mark r (I × J) where
  X := _
  Y := _
  A := joint a.A b.A
  z := grid a.z b.z
  hz := grid_nonneg a.hz b.hz
  pos := (entropy_joint r a.A b.A a.hz b.hz).symm ▸ mul_pos a.pos b.pos

def cloud := (entropy_shape r a.A).cloud a.hz a.pos

lemma M (x) : a.cloud.M x =
    entropy r a.A (fun i => a.z i * Real.exp (x i)) / entropy r a.A a.z := rfl

lemma pair : Cloud.Pair a.cloud b.cloud (a.both b).cloud := by
  intro x y
  rw [M, M, M, div_mul_div_comm]
  have l : 0 ≤ fun i => a.z i * Real.exp (x i) :=
    fun i => mul_nonneg (a.hz i) (Real.exp_pos _).le
  have r' : 0 ≤ fun i => b.z i * Real.exp (y i) :=
    fun i => mul_nonneg (b.hz i) (Real.exp_pos _).le
  rw [← entropy_joint _ _ _ l r', ←entropy_joint _ _ _ a.hz b.hz]
  dsimp only [both]
  congr 2
  ext; simp [grid, Real.exp_add]
  rw [mul_mul_mul_comm]

lemma same (e : I ≃ J) (t : IsoA a.X b.X)
    (p : ∀ i, IsoA (a.Y i) (b.Y (e i)))
    (h : ∀ i, a.A i ≫ₐ (p i).hom = t.hom ≫ₐ b.A (e i))
    (l : ∀ i, a.z i = b.z (e i)) :
    Cloud.Project a.cloud b.cloud e := by
  intro x
  rw [M, M, entropy_same _ e t p h l]
  exact congrArg (· / _) (entropy_same _ e t p h (by simp [l]))

lemma assoc :
    Cloud.Project ((a.both b).both c).cloud (a.both (b.both c)).cloud
      (Equiv.prodAssoc I J K) :=
  same _ _ _ (tAssoc a.X b.X c.X)
    (fun i => tAssoc (a.Y i.1.1) (b.Y i.1.2) (c.Y i.2))
    (fun _ => tAssoc_nat ..) (fun _ => mul_assoc ..)

lemma swap :
    Cloud.Project ((a.both b).both c).cloud ((b.both a).both c).cloud
      (fun i => ((i.1.2, i.1.1), i.2)) := by
  refine same _ _ (Equiv.prodCongr (Equiv.prodComm I J) (Equiv.refl K))
    ((tBraid a.X b.X).tensor (.refl c.X))
    (fun i => (tBraid (a.Y i.1.1) (b.Y i.1.2)).tensor (.refl (c.Y i.2))) ?_ ?_
  · rintro ⟨⟨i, j⟩, k⟩
    change (a.A i ⊗ₐ b.A j) ⊗ₐ c.A k ≫ₐ (tBraid _ _).hom ⊗ₐ aid _ =
      (tBraid _ _).hom ⊗ₐ aid _ ≫ₐ (b.A j ⊗ₐ a.A i) ⊗ₐ c.A k
    simp [tMap_seq_tMap, tBraid_nat]
  · exact fun _ => congrArg (· * _) (mul_comm ..)

lemma right :
    Cloud.Project ((a.both b).both c).cloud (b.both c).cloud
      (fun i => (i.1.2, i.2)) :=
  fun x => (a.assoc b c (x ∘ Prod.snd)).trans ((a.pair (b.both c)).snd x)

lemma left :
    Cloud.Project ((a.both b).both c).cloud (a.both c).cloud
      (fun i => (i.1.1, i.2)) :=
  fun x => (a.swap b c (fun i => x (i.1.2, i.2))).trans (b.right a c x)

lemma again (n) : Cloud.CanRepeat b.cloud n a.cloud (a.both b).cloud := by
  induction n generalizing I with
  | zero => exact .start (a.pair b)
  | succ _ ih =>
    exact .step (a.pair b) _ _ (a.pair a) (a.left a b) (a.right a b) (ih (a.both a))

lemma D x : a.cloud.D x = rho r a.A a.z x := Shape.cloud_d ..

end Mark

variable (r : Rank C) (A : Rows X Y) (B : Rows U V)

lemma events {z w x y} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (pa : 0 < entropy r A z) (pb : 0 < entropy r B w)
    (hx : Binary x) (hy : Binary y) :
    rho r (joint A B) (grid z w) (grid x y) = rho r A z x * rho r B w y ∧
    rho r (joint A B) (grid z w) ((x ∘ Prod.fst) ⊔ (y ∘ Prod.snd)) =
      rho r A z x + rho r B w y - rho r A z x * rho r B w y := by
  let a : Mark r I := ⟨_, _, A, z, hz, pa⟩
  let b : Mark r J := ⟨_, _, B, w, hw, pb⟩
  have h := Cloud.independence (a.again b) hx.clamp hy
  simp only [Mark.D] at h
  rw [hy.grid_inf hx.clamp]
  exact h

lemma change_eq {z x} (hz : 0 ≤ z) (hx : Binary x) :
    change (entropy r A) z (z * x) = rho r A z x * entropy r A z := by
  by_cases h : entropy r A z = 0
  · obtain ⟨l, u⟩ := (entropy_shape r A).change_clamp hz hx.clamp.1 hx.clamp.2
    rw [h, mul_zero]
    exact (u.trans_eq h).antisymm l
  rw [rho, div_mul_cancel₀ _ h]

public lemma change_rect {z w x y} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hx : Binary x) (hy : Binary y) :
    change (entropy r (joint A B)) (grid z w) (grid z w * grid x y) =
      change (entropy r A) z (z * x) * change (entropy r B) w (w * y) := by
  have hb : Binary (grid x y) := by
    intro p
    rcases hx p.1 with e|e <;> rcases hy p.2 with f|f <;> simp [grid, e, f]
  rw [change_eq r _ (grid_nonneg hz hw) hb, change_eq r A hz hx, change_eq r B hw hy,
    entropy_joint _ _ _ hz hw]
  rcases (entropy_nn r A z).eq_or_lt with h|pa
  · simp [←h]
  rcases (entropy_nn r B w).eq_or_lt with h|pb
  · simp [←h]
  rw [(events r A B hz hw pa pb hx hy).1, mul_mul_mul_comm]

end

public theorem rectangle [Fintype I] [Fintype J] (r : Rank C) (A : Rows X Y) (B : Rows U V) :
    Rectangle r A B where
  product := entropy_joint r A B
  events := events r A B
  gradient {z w} hz hw _ _ d d' :=
    let a : 0 ≤ z := fun i => (hz i).le
    let b : 0 ≤ w := fun i => (hw i).le
    (entropy_shape r A).product_diff (entropy_shape r B) (entropy_shape r _) hz hw d d'
      (entropy_joint r A B a b) (fun _ _ => change_rect r A B a b)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
