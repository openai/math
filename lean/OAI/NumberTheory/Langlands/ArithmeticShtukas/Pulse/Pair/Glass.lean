module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Twist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath

/-! Lift a split row matrix to the integral prism. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open ArithmeticGeometry.Langlands

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {L : Lines ι E}

open _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {T : PlaceTower} {v : AbovePrime E p}

local notation "Q" => ℚ_[p.val]
local notation "A" => AinfC p.val
local notation "Ω" => Cp p.val

variable {g : GL ι ℚ_[p.val]}

local notation "V" => v.val.Comp
local notation "R" => FrameC p.val

private lemma lift (M : GL ι V) (h : Whole M) (h' : Whole M⁻¹) :
    ∃ B : GL ι (unitBall V), ∀ i j, (B.val i j).val = M.val i j := by
  let f := (unitBall V).subtype
  have hinj : Function.Injective (f.mapMatrix (m := ι)) :=
    fun _ _ e => Matrix.ext fun i j => Subtype.ext (congrArg (fun x : Matrix ι ι V => x i j) e)
  let X : Matrix ι ι (unitBall V) := of fun i j => ⟨_, h i j⟩
  let Y : Matrix ι ι (unitBall V) := of fun i j => ⟨_, h' i j⟩
  exact ⟨⟨X, Y, hinj (by rw [map_mul, map_one]; exact M.val_inv),
    hinj (by rw [map_mul, map_one]; exact M.inv_val)⟩, fun _ _ => rfl⟩

open scoped Laurent.PAdic in
lemma glass (l : T.Lens E v) (hs : L.Splits v g) :
    ∃ (H : GL ι A) (z : ι → Vˣ),
      ∀ i j, up l ((L.chart v g).val i j) = up l (z i) * Laurent.of (H.val i j) := by
  obtain ⟨z, h⟩ := hs
  let M := (gdiag z)⁻¹ * L.chart v g
  obtain ⟨B, hB⟩ := lift M h.2 (by unfold M; rw [_root_.mul_inv_rev, inv_inv]; exact h.1)
  let r : unitBall V →+* unitBall (CpUnram p.val) :=
    (l.nr.toRingHom.comp (unitBall V).subtype).codRestrict _ fun x => by
      change ‖l.nr x‖ ≤ 1
      rw [show ‖l.nr x‖ = ‖x.val‖ from by simpa using l.iso.dist_eq x 0]
      exact x.property
  let f := (CpUnram.toAinf p.val).comp r
  refine ⟨GeneralLinearGroup.map f B, z, fun i j => ?_⟩
  have e : L.chart v g = gdiag z * M := (mul_inv_cancel_left _ _).symm
  rw [e, gdiag_mul, map_mul, ← hB]
  exact congrArg (_ * ·) (CpUnram.of_toAinf p.val (r (B.val i j))).symm

lemma glass_eye (l : T.Lens E v) (H : GL ι A) (z : ι → Vˣ)
    (h : ∀ i j, up l ((L.chart v g).val i j) = up l (z i) * Laurent.of (H.val i j)) :
    ∃ c, L.eye T v * Fr.rat g =
      gdiag c * GeneralLinearGroup.map (algebraMap A R) H := by
  let m := GeneralLinearGroup.map (n := ι) l.fr.toRingHom
  have e : L.eye T v * Fr.rat g = m (L.chart v g) := by
    rw [L.eye_eq l, Lines.chart, map_mul]
    refine congrArg (_ * ·) (Units.ext (Matrix.ext fun i j => ?_))
    exact (l.fr.commutes (g.val i j)).symm
  refine ⟨fun i => Units.map l.fr (z i), ?_⟩
  rw [e]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [gdiag_mul]
  change Frame.of (up l ((L.chart v g).val i j)) =
      Frame.of (up l (z i)) * algebraMap A R (H.val i j)
  rw [h, map_mul, Frame.algebraMap_eq]

lemma turn_chart (l : T.Lens E v) (n : ℤ) (i j : ι) :
    turn (-n) (up l ((L.chart v g).val ((L.perm (v.val.arFrob ℚ) ^ n) i) j)) =
    ∑ k, algebraMap _ Ω (T.cast E v (L.coeff.val i k)) * algebraMap Q Ω (g.val k j) := by
  rw [Lines.chart, Units.val_mul, Matrix.mul_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul]
  change turn (-n) (up l (algebraMap _ _ (L.coeff.val _ _))) *
    turn (-n) (up l (algebraMap _ _ (g.val k j))) = _
  rw [turn_up, (up l).commutes, turn_rat, ← map_zpow, L.law, zpow_neg]
  rw [show ∀ (f : Gal(E/ℚ)) x, f⁻¹ (f x) = x from fun f => f.symm_apply_apply]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
