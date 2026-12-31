module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafAlbum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FilmPanel

/-!
# Ordinary panel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Ordinary

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {D : o.replica} {U V : OShell p (fun n => D.seq n)}

open First

@[instance_reducible] def panel (o : OrdFrame) (t : PosReal) (n : ℕ) : Panel n.factorial where
  belt := (crown o).belt n
  axis := Rollup t n
  factor := fac n
  pos := fp _

lemma gain (t n) :
    (panel o t n).gain = (drum o t).weight n / fac n ^ 2 := by
  rw [Panel.gain_eq _ ((drum o t).ordinary_calibrated n), Drum.weight]
  exact (mul_div_assoc _ _ _).symm.trans (congrArg (· / _) (mul_comm ..))

lemma gain_limit (t) :
    Tendsto (fun n => (panel o t n).gain * fac n ^ 2 * o.R n) o.U.f (𝓝 t.val) := by
  refine (drum o t).tends.congr fun n => ?_
  rw [gain,div_mul_cancel₀ _ (pow_ne_zero _ (fp n).ne')]
  rfl

lemma primary (o : OrdFrame) (n) :
    (panel o 1 n).gain * fac n ^ 2 * o.R n = 1 := by
  rw [gain,div_mul_cancel₀ _ (pow_ne_zero _ (fp n).ne')]
  exact (1 : DialWeight o).primary n

variable [VerticalSystem] [∀ n, PPower p (D.seq n)]

lemma display (t) (j : Lantern p) (hu : (o.digit p D).valid U)
    (hs : Stony (Digit.delta (fac j.n*j.m) (U j.n))) :
    (album o T sch E).tailor.sample ⟨D,U⟩ t j =
      j.w.display (panel o t j.n) j.k j.m (D.seq j.n) (U j.n) := by
  change j.frame _ (j.whirl (Rollup t j.n) (fold ⟨D,U⟩ j)) = _

  have h : fold ⟨D,U⟩ j = fun s => j.ear.r.rub
      (Button.incline (fac j.n) (red s)) (Digit.delta (fac j.n*j.m) (U j.n)) := by
    funext s
    rw [fold,Button.press,ite_eq_left]
    exact ⟨⟨inferInstance,hu⟩,inferInstance,hs⟩
  rw [h]; rfl

lemma displayOften [PeriodAPI] [PacketAPI] [Digit.RowAPI]
    (t) (hu : (o.digit p D).valid U) :
    ∀ᶠ j in sky o.U p, IsShell (U j.n) ∧ Stony (Digit.delta (fac j.n*j.m) (U j.n)) ∧
      (album o T sch E).tailor.sample ⟨D,U⟩ t j =
        j.w.display (panel o t j.n) j.k j.m (D.seq j.n) (U j.n) := by
  filter_upwards [raw hu] with j hj
  exact ⟨(hj none).shell,(hj none).stony,display t j hu (hj none).stony⟩

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
