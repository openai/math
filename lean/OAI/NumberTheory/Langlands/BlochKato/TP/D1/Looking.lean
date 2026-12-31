module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Dew
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Return

/-!
# First-layer meromorphic criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable (D : Day K E) (S : Finset (Place ℚ)) (k r : ℝ)

structure Mirror : Prop where
  big : 1 ≤ k
  reserve : 0 < r
  move (f : Flint K) {a c} (h : Hop f a c) {x y} (n : x ≠ y)
      {v} (l : k*f.b ≤ v) :
    ∃ g : ((D.bulb x c).F 1).Op ((D.bulb y a).F 1) {f.mark x y} (toll K S x (r*c)),
      Round ((D.staff.move x y f.e c 0 a 0 (toll K S x v)).op 1) g
  raise (y) {c} (p : 0 < c) :
    ∃ g : ((D.bulb y c).F 1).Op ((D.bulb y 0).F 1) ∅ (toll K S y (r*c)),
      Returns ((D.staff.raise y 0 0 c 0).op 1) g
  sandwich (y J) :
    ((D.dim y J).op 1).putL ((D.lamp y J).op 1) = Fabric.Op.id _ _ ∧
    ((D.lamp y J).op 1).putL ((D.dim y J).op 1) = Fabric.Op.id _ _

variable {D S k r}

lemma toll_add (x) (a b : ℝ) :
    toll K S x a + toll K S x b = toll K S x (a+b) := by
  unfold toll
  rw [← map_add]
  congr 1
  ext w
  change Pixel.stamp S a w + Pixel.stamp S b w = _
  simp [Pixel.stamp_apply,apply_ite₂]

lemma Mirror.loupe (m : Mirror D S k r) : Loupe D S k (k+r) := by
  intro f x y n a fa d u e le
  have p := f.pos.trans fa
  obtain ⟨g,-,z⟩ := m.move f (a:=0)
    ⟨le_rfl,fa,mul_pos (Real.exp_pos _) p⟩ n le_rfl
  have t := (z.cut (f.sub x y)).inside (m.sandwich y _).2
  refine t.range ?_ (f.pay S k x y d) le 0
  have kpos : 0 < k := lt_of_lt_of_le zero_lt_one m.big
  have w : toll K S x (r*a) + f.fee S k x ≤ toll K S x ((k+r)*a) := by
    rw [Flint.fee,toll_add,add_mul,add_comm]
    exact toll_mono x (add_le_add (mul_le_mul_of_nonneg_left fa.le kpos.le) le_rfl)
  show e + u + _ ≤ d - f.fee S k x + u
  rw [add_right_comm]
  refine add_le_add_left (le_sub_iff_add_le.mpr ?_) _
  rw [add_assoc]
  exact (add_le_add_right w _).trans (sub_add_cancel ..).le

lemma Mirror.dew (m : Mirror D S k r) : Dew D S k (1+r) where
  shoot g _ _ _ c p x y n J d le := by
    obtain ⟨_,z,-⟩ := m.move p.flint.flip p.back n.symm
      (p.cheap.trans (half_le_self p.pos.le))
    refine E.length_mono ((z.cut (g.sub x y J)).ker le_rfl ?_ le 1)
    rw [add_assoc,toll_add,add_mul,one_mul]
  step {δ} pos y J d le := by
    obtain ⟨_,z⟩ := m.raise y pos
    have t := (z.cut (Set.empty_subset J)).outside (m.sandwich y _).1
    refine E.length_mono (t.ker (add_zero d).le ?_ le 1)
    exact add_le_add le_rfl (toll_mono y (by linarith))

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
