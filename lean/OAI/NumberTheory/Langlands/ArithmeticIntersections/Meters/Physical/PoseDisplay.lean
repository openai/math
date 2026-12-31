module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseAlbum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FilmPanel

/-!
# Physical panels display the physical album
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} (d : DialWeight u.single)

@[instance_reducible] def panel (t w : PosReal) (n : ℕ) : Panel n.factorial where
  belt := (crown d).belt n
  axis := Wheel.stereo (Slot t n) (K u w n)
  factor := 1
  pos := zero_lt_one

lemma gain (t w n) :
    (panel d t w n).gain = (d.drum t).weight n * Nat.card (K u w n) := by
  rw [Panel.gain_eq _ ((d.drum t).phys_calibrated n)]
  simp only [panel, Wheel.size,Wheel.stereo, one_pow, div_one]
  rw [Nat.card_prod,Nat.cast_mul]
  change (DialWeight.count t n * _) * d.weight n = d.weight n * DialWeight.count t n * _
  ring

lemma gain_limit (t w) :
    Tendsto (fun n => (panel d t w n).gain) u.U.f (𝓝 (t.val * w.val)) := by
  simp only [gain]
  exact (d.drum t).spread (tendsto u w)

lemma primary (u : Basis) (w) :
    ∀ᶠ n in u.U.f, (panel (tuned u w) 1 w n).gain = w.val := by
  simp only [gain]
  exact eff u w


variable [VerticalSystem] (D : ALab finiteKit) [PPower p D] {U : DShell p D}

lemma display (t w) (j : Lantern p) (hu : IsShell U)
    (hs : Stony (Digit.delta (1*j.m) U)) :
    (album d T).tailor.sample (w,⟨D,U⟩) t j =
      j.w.display (panel d t w j.n) j.k j.m D U := by
  change j.frame ((crown d).belt j.n) (j.whirl (Rollup t j.n) (Reel.photo u w (pose ⟨D,U⟩) j)) =
    j.frame ((crown d).belt j.n)
      (fun s => (Wheel.stereo (Slot t j.n) (K u w j.n)).spin D.lab
        (j.ear.r.rub (Button.incline 1 (red s)) (Digit.delta (1*j.m) U)))
  refine congrArg (j.frame _) (funext fun s => ?_)
  erw [Lantern.whirl,Reel.photo,pose,Button.press,ite_eq_left, Wheel.mono_spin,Wheel.stereo_spin]
  · rfl
  exact ⟨⟨inferInstance,hu⟩,inferInstance,hs⟩

lemma displayOften [PeriodAPI] (t w) (hu : IsShell U) :
    ∀ᶠ j in sky u.U p, Stony (Digit.delta (1*j.m) U) ∧
      (album d T).tailor.sample (w,⟨D,U⟩) t j =
      j.w.display (panel d t w j.n) j.k j.m D U := by
  obtain ⟨a,_,h⟩ := hu.bounded
  filter_upwards [(sky_M u.U p).eventually (eventually_ge_atTop (-a))] with j hj
  have hs := Button.stable hu h (t := 1*j.m) (by linarith)
  exact ⟨hs,display d D t w j hu hs⟩

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
