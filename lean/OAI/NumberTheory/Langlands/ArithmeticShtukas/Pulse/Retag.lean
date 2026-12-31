module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! Changing idèle representatives does not change a scene trajectory. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Matrix.GeneralLinearGroup

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {E : GField} {P : PlaceTower}
variable {p : Nat.Primes} {v : AbovePrime E p}

lemma Lines.eye_moves (L : Lines ι E) (X : P.Lens E v) {g : GL ι ℚ}
    (hg : ∃ a, L.coeff * castQ E g = gdiag a * L.coeff) :
    ∃ b, L.eye P v * Fr.rat (castQ _ g) = gdiag b * L.eye P v := by
  obtain ⟨a, e⟩ := hg
  have h : Fr.rat (castQ ℚ_[p.val] g) =
      map X.fr.toRingHom (map (algebraMap E _) (castQ E g)) := by
    ext i j
    exact DFunLike.congr_fun
      (Subsingleton.elim ((algebraMap ℚ_[p.val] (FrameC p)).comp (algebraMap ℚ _))
        (X.fr.toRingHom.comp ((algebraMap E _).comp (algebraMap ℚ _)))) (g i j)
  rw [L.eye_eq X, Lines.loc, h, ←map_mul, ←map_mul, e, map_mul, map_mul, map_gdiag, map_gdiag]
  exact ⟨_, rfl⟩

lemma Lines.eye_twist (L : Lines ι E) (X : P.Lens E v) {g : GL ι ℚ}
    (hg : ∃ a, L.coeff * castQ E g = gdiag a * L.coeff)
    (h : GL ι ℚ_[p.val]) (z) :
    Fr.rat (castQ _ g) * twist (L.eye P v) h z = twist (L.eye P v) (castQ _ g * h) z := by
  obtain ⟨b,e⟩ := L.eye_moves X hg
  apply mul_left_cancel (a := L.eye P v)
  rw [←mul_assoc, e, twist, twist, map_mul, mul_assoc (gdiag b),
    ←mul_assoc (L.eye P v), mul_inv_cancel_left, ←mul_assoc (L.eye P v),
    mul_inv_cancel_left, ←mul_assoc (L.eye P v), e, mul_assoc (gdiag b)]
  exact ((Commute.all b z).map gdiag).left_comm _

namespace BandData
variable {J : Type} {D : BandData ι κ J E} {x y : J → Idele E} {g : GL ι ℚ}

lemma Warp.trans_one (h : D.Warp x y g 0) :
    (D.period x).trans (D.period y) g = 1 := by
  let f := (D.period x).trans (D.period y) g
  ext i j
  have hf (z) : lin f z = z := by
    have hz : ‖lin f z - z‖ ≤ 0 := (h.arch z).trans_eq (zero_mul _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (hz.antisymm (norm_nonneg _)))
  have hh := congrFun (hf (Pi.single j 1)) i
  change (Matrix.mulVec f.val _ i) = _ at hh
  change f.val i j = (1 : Matrix ι ι ℝ) i j
  simpa [Matrix.one_apply, Pi.single_apply] using hh

variable [Fintype κ]

def shot (D : BandData ι κ J E) (P : PlaceTower) {p : Nat.Primes} (v : AbovePrime E p)
    (x : J → Idele E) : Traj p ι := ⟨D.period x, (D.scene x).path P v⟩

lemma Warp.fully (h : D.Warp x y g 0) (ht : clocks x = clocks y) (X : P.Lens E v) :
    (D.shot P v x).Fully (D.shot P v y) 1 := by
  intro d
  refine ⟨g, ⟨?_, ?_, ?_⟩, h.trans_one⟩
  · intro q q' _
    exact (same_iff_lat_eq _ _).mp (h.finite ⟨q, q'.out⟩)
  all_goals
    intro u _
    dsimp only
    have hm (z) : (D.shot P v z).M u =
        Pulse.twist (D.lines.eye P v) ((D.period z).fin _)
          ((D.sheet z).fold (Digit.logP p) ((D.scene x).θ v) (betaU p) u) := rfl
    have he : D.sheet x = D.sheet y := by unfold sheet; rw [ht]
    rw [hm, hm, he, D.lines.eye_twist X h.lines]
    unfold Pulse.twist
    apply Fr.SubAt.left
    apply Fr.SubAt.left
    have he' := (same_iff_lat_eq _ _).mp (h.finite p)
  · exact Fr.subAt_rat he'.le
  · exact Fr.subAt_rat he'.ge

lemma Suited.fully_of_quiet [Fintype J] {S} {z}
    (h : D.Suited S) (ht : clocks x = clocks y) (hz : ∀ j, Quiet S (z j))
    (e : classes (y/x) = classes z) (X : P.Lens E v) :
    (D.shot P v x).Fully (D.shot P v y) 1 := by
  obtain ⟨_,m⟩ := h.small_zero hz x y e
  exact m.fully ht X

end BandData
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
