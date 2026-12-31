module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp

/-!
# Light: film of a sharp rectangular system

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular

open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {E : Point} {R : Rates K}

/-- Film at two active axes of a rectangular system. -/
def film (X : Rectangular K E) (i j : ℕ) : Film K E X.A (ℕ →₀ Pole K) where
  x := Finsupp.singleAddHom i
  y := Finsupp.singleAddHom j
  u d := (X.weight d).w i
  v d := (X.weight d).w j
  f d := (X.weight d).coeff {i,j}
  w := X.W
  z F := X.J i j (Reads F)

variable {X : Rectangular K E} {i j : ℕ}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem film_meet (ne : i ≠ j) {a b : Bool → Pole K}
    (ab : a ⊓ b = 0) (d : ℕ →₀ Pole K) :
    (d - duet i j a) ⊓ (d - duet i j b) =
    d - duet i j a - duet i j b := by
  rw [sub_sub, ← inf_add_sup, show duet i j a ⊓ duet i j b = 0 from ?_, zero_add,sub_sup]
  ext1 k
  have h (u) : a u ⊓ b u = 0 := congrFun ab u
  by_cases x : k = i
  · simp [duet_def,x,ne.symm,h]
  by_cases y : k = j
  · simp [duet_def,y,ne,h]
  simp [duet_def,Ne.symm x,Ne.symm y]

theorem OK.litPulse (h : X.OK R.catalog.pulse) (ne : i ≠ j) : (X.film i j).Lit R := by
  apply Film.Wheel.lit
  refine {
    clear := h.clear
    u_cut := fun d a => ?_
    v_cut := fun d a => ?_
    f_cut := fun d a => ?_
    f_nonneg := fun d => (X.weight d).coeff_nn _
    meet := fun ab d => (h.inf _ _).symm.trans (congrArg X.W (film_meet ne ab d))
    small := fun d => ⟨h.stone d,h.finite d⟩
    length := fun d => ?_
    read := fun _ _ _ => X.le_J
    sharp := fun e x y => ?_
  }
  · change (X.weight (d - duet i j a)).w i = (X.weight d).w i - _
    simp [weight_w,duet_def,ne.symm,add_sub_assoc]
  · change (X.weight (d - duet i j a)).w j = (X.weight d).w j - _
    simp [weight_w,duet_def,ne,add_sub_assoc]
  · apply X.t.atBox_congr
    intro k hk
    change (d - duet i j a) k = _
    simp at hk
    simp [duet_def,Ne.symm hk.1,Ne.symm hk.2]
  · change (E.length (X.W d)).toReal = _
    rw [h.length,ENNReal.toReal_ofReal (show 0 ≤ (X.weight d).vol from (X.weight d).coeff_nn ∅)]
    exact (X.weight d).vol_two ne
  · have s := h.sharp ne e x y
    have z := funext fun F => funext fun a => X.plane_z R.catalog.pulse i j e F a
    rw [z] at s
    exact s

theorem OK.lit (h : X.OK R.catalog) (ne : i ≠ j) : (X.film i j).Lit R := by
  have h' : X.OK R.catalog.pulse := {
    toRect := h.toRect
    width := h.width
    sharp n e x y := sharp_pulse (h.sharp n e x y)
  }
  exact h'.litPulse ne

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular
