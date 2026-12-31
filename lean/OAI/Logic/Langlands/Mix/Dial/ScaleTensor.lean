module

public import OAI.Logic.Langlands.Mix.Dial.Scale
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.CategoryTheory.Langlands.FBWin
public import OAI.NumberTheory.Langlands.Length.WinLength
public import OAI.NumberTheory.Langlands.ConcreteBasic

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open scoped NumberTheory.Langlands.Ac
open NumberTheory.Langlands.Depths

namespace Dial

open CategoryTheory.Langlands NumberTheory.Langlands

variable (s : Dial) {C : Ac}

instance [SemTensor C] : SemTensor (s.cat C) := ‹SemTensor C›

instance [StarTensor C] : StarTensor (s.cat C) := ‹StarTensor C›

variable [Abel C] [TauDepth C]

def bundle (X : FB C) : FB (s.cat C) := FB.Tower.toFB {
  obj d := win (C := C) (s.old d) X
  down h := down (C := C) X (s.mono.monotone h)
  trans h k := down_trans (C := C) X (s.mono.monotone h) (s.mono.monotone k)
  epic h := epic_down (C := C) X (s.mono.monotone h)
  exact h := exact_tau_down (C := C) X (s.mono.monotone h)
  prefix_exists {d e} h := by
    have g := s.mono.monotone h
    refine ⟨up (C := C) X g, ?_, monic_up (C := C) X g⟩
    change down (C := C) X g ≫ₐ up (C := C) X g = tau (s.old (e - d)) _
    rw [down_up, s.sub]
}

theorem up_bundle (X : FB C) {d e} (h : d ≤ e) :
    s.un.map (up (s.bundle X) h) = up (C := C) X (s.mono.monotone h) := by
  apply (epic_down (C := C) X (s.mono.monotone h)).cancel.mp
  have h' := down_up X (s.mono.monotone h)
  rw [← s.sub] at h'
  refine Eq.trans ?_ h'.symm
  exact down_up (s.bundle X) h

theorem oldKilled {d : ℝ} {X : s.cat C} (hx : Killed d X) :
    Killed (s.old d) (s.un X) := (s.killed ..).mp hx

variable [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]

instance : TailTensor (s.cat C) where
  rightExact X := TailTensor.rightExact (C := C) (s.un X)
  tau_tensor t X Y := tau_tensor (C := C) (s.old t) (s.un X) (s.un Y)
  profile_tensor e X Y t := by
    rw [s.profile, s.profile, s.profile]
    exact profile_tensor (s.point e) (s.un X) (s.un Y) _
  unit := s.bundle (winUnit C)
  evlen_unit e := by
    rw [s.ev]
    change s.factor * evlen _ (win (s.old 1) (winUnit C)) = _
    rw [Length.win_eq, TailTensor.evlen_unit, mul_one,
        max_eq_left (s.nonneg zero_le_one), s.factor_mul_old]
  winTail d X := winTail (C := C) (s.old d) (s.un X)
  winTail_epi d X := winTail_epi (C := C) _ (s.un X)
  winTail_exact d X := winTail_exact (C := C) (s.old d) (s.un X)
  winTail_nat d {_ _} f := winTail_nat (C := C) _ (s.un.map f)
  winTail_triangle d X Y := winTail_triangle (C := C) _ (s.un X) (s.un Y)
  winTail_down h X := winTail_down (C := C) (s.mono.monotone h) (s.un X)

variable [StarTensor C] [WindowTensor C]

theorem image (e : Eval (s.cat C)) {d : ℝ} {X Y : s.cat C} (hd : 0 ≤ d)
    (hx : Killed d X) (hy : Killed d Y) :
    s.factor * (evlen (s.point e)).sb (winComp (s.old d) (s.un X) (s.un Y)).range =
      ∫ t in (0:ℝ)..d, (evlen e).profile X (d-t) * (evlen e).profile Y t := by
  rw [winComp_image _ (s.nonneg hd) ((s.killed ..).mp hx) ((s.killed ..).mp hy)]
  simp only [s.profile, s.sub]
  let f := fun t => (evlen (s.point e)).profile (s.un X) (s.old d - t) *
    (evlen (s.point e)).profile (s.un Y) t
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := d) f s.pos_old.ne'
  rw [inv_inv, smul_eq_mul, mul_zero] at h
  exact h.symm

instance : WindowTensor (s.cat C) where
  leftExact X := WindowTensor.leftExact (C := C) (s.un X)
  tau_star t X Y := tau_star (C := C) (s.old t) (s.un X) (s.un Y)
  profile_star e X Y t := by
    rw [s.profile, s.profile, s.profile]
    exact profile_star (s.point e) (s.un X) (s.un Y) _
  winPref d X := winPref (C := C) (s.old d) (s.un X)
  winPref_mono d X := winPref_mono (C := C) (s.old d) (s.un X)
  winPref_exact d X := winPref_exact (C := C) (s.old d) (s.un X)
  winPref_nat d {_ _} f := winPref_nat (C := C) (s.old d) (s.un.map f)
  winPref_triangle d X Y := winPref_triangle (C := C) (s.old d) (s.un X) (s.un Y)
  up_winPref {d d'} h X := by
    let follow := fun f : Mor (win (s.old d) (winUnit C)) (win (s.old d') (winUnit C)) =>
      s.un X ◁ₛ f ≫ₐ winPref (s.old d') (s.un X)
    exact (congrArg follow (s.up_bundle (C := C) (winUnit C) h)).trans
      (up_winPref (s.mono.monotone h) (s.un X))
  winComp d X Y := winComp (C := C) (s.old d) (s.un X) (s.un Y)
  winComp_nat hx hy hx' hy' f g := winComp_nat (C := C) (s.oldKilled hx) (s.oldKilled hy)
    (s.oldKilled hx') (s.oldKilled hy') (s.un.map f) (s.un.map g)
  winComp_braid hx hy := winComp_braid (C := C) (s.oldKilled hx) (s.oldKilled hy)
  winComp_assoc hx hy hz :=
    winComp_assoc (C := C) (s.oldKilled hx) (s.oldKilled hy) (s.oldKilled hz)
  winComp_unit hx := winComp_unit (C := C) (s.oldKilled hx)
  winComp_subdivide {d d' _ Y _} h hx hy hy' {p i} hp hi hpi := by
    have hpi' : s.un.map p ≫ₐ s.un.map i = tau (s.old d' - s.old d) (s.un Y) := by
      rw [← s.sub]
      exact hpi
    exact winComp_subdivide (C := C) (s.mono.monotone h)
      (s.oldKilled hx) (s.oldKilled hy) (s.oldKilled hy') hp hi hpi'
  winComp_image e {_ _ _} hd hx hy := image s e hd hx hy

end Dial

end OAI.Logic.Langlands.Mix
