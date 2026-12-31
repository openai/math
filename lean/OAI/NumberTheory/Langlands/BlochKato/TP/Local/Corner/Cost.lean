module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Window
public import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.ENNReal.Operations
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Basic.ENNReal.Real

/-!
# Corner: cost of additive interpolation

Kernel argument. Interpolation conditions linear on unknowns X
and seed data (k arbitrary elements of B). Upper bound solution length
using data recovery and uniqueness. Lower bound via target lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

abbrev Grid (p k : ℕ) := Fin k → ZMod p

variable {A : Type} [CommRing A] {ℓ : Lens A} [NeZero ℓ.p]

open scoped ENNReal

/-- If a read system forces additive data into a smaller space with no free
variables, the loss in data costs at least that much too. -/
theorem Window.cost (W : Window ℓ) (k : ℕ) (B D : W.Space)
    {X Y : Type} [AddCommGroup X] [Module W.E.R X] [AddCommGroup Y] [Module W.E.R Y]
    (finX : W.E.length X ≠ ⊤) (finY : W.E.length Y ≠ ⊤)
    (read : Grid ℓ.p k → (X →ₗ[W.E.R] Y)) (diag : B →ₗ[W.E.R] Y)
    (force : ∀ (F : Grid ℓ.p k →+ B) (x : X),
      (∀ i, read i x = diag (F i)) →
      (∀ i, (F i : W.V) ∈ D) ∧ ((∀ i, F i = 0) → x = 0)) :
    k * W.len B + (W.E.length X).toReal ≤
    Fintype.card (Grid ℓ.p k) * (W.E.length Y).toReal + k * W.len D := by
  have char : (ℓ.p : Module.End W.E.R B) = 0 := by
    rw [← nsmul_one]
    ext b
    exact W.torsion _
  let h := ZMod.castHom (ringChar.dvd char) (Module.End W.E.R B)
  let R := (Fin k → B) × X
  let dot (i : Grid ℓ.p k) : (Fin k → B) →ₗ[W.E.R] B :=
    ∑ j, (h (i j)).comp (LinearMap.proj j)
  let cols (g : Fin k → B) : Grid ℓ.p k →+ B := {
    toFun i := dot i g
    map_zero' := by simp [dot]
    map_add' := by intros; simp [dot,Finset.sum_add_distrib] }
  have fetch (g) (j : Fin k) : cols g (Pi.single j 1) = g j := by
    change dot _ _ = _
    simp [dot,LinearMap.sum_apply,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]; rfl
    · intro _ _ ne; rw [ite_eq_right ne]; rfl
    · simp
  let L : R →ₗ[W.E.R] (Grid ℓ.p k → Y) := LinearMap.pi fun i =>
    (read i).comp (LinearMap.snd ..) - diag.comp ((dot i).comp (LinearMap.fst ..))
  have kf (v : L.ker) := force (cols v.val.1) v.val.2 fun i =>
    sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp v.property) i)
  let f : L.ker →ₗ[W.E.R] (Fin k → D) := {
    toFun v j := ⟨v.val.1 j, fetch v.val.1 j ▸ (kf v).1 (Pi.single j 1)⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro v hv
    have e : v.val.1 = 0 := funext fun j =>
      Subtype.ext (congrArg (fun x : D => x.val) (congrFun hv j))
    exact Subtype.ext (Prod.ext e ((kf v).2 (fun i => by change dot i _ = _; rw [e,map_zero])))
  have le : W.E.length ((Fin k → B) × X) ≤ W.E.length (Grid ℓ.p k → Y) + W.E.length (Fin k → D) :=
    (W.E.length_range_add_length_ker L).symm.trans_le (add_le_add
      (W.E.length_submodule_le _) (W.E.length_le_of_injective f inj))
  rw [Point.length_prod,Point.length_pi,Point.length_pi,Point.length_pi] at le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  have m := fun (n : ℕ) {a : ℝ≥0∞} (ha : a ≠ ⊤) =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ha
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨m _ finY,m _ (W.finite D)⟩) le
  rw [ENNReal.toReal_add (m _ (W.finite B)) finX,
    ENNReal.toReal_add (m _ finY) (m _ (W.finite D))] at r
  simpa only [Window.len,ENNReal.toReal_mul,ENNReal.toReal_natCast] using r

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
