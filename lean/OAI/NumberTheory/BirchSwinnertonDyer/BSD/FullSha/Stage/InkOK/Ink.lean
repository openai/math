module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Loaded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lift

/-!
# Gate perturbation bound at an inked branch

When matching a RAM gate to a local transport, the associated vertical place
is typically one at a coarser number field level than the horizontal test.
Also the ferry need not compare the transport to the desired gate directly:
it may compare to a perturbed gate, with generic displacement estimate
from an absorption property. We show how the displacement estimate enters
the accuracy score ("miss") by undoing the charge at that place.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 H _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat

open SimpleScore

namespace Stage.InkOK
variable {A : Arith} [Shifts A] {p : Nat.Primes} {K₀ K K' : Level}
variable {k : Knob} {s : Stage k} {V M : A.C}

section
omit [Shifts A]

private theorem scale_bias (s : Stage k) (f : SimpleScore (Cut V)) :
    (f.shift (2/s.α)).scale s.α = s.ink f := by
  ext t : 1
  rw [ink, level_scale _ s.α_pos, level_shift, level_shift,
    level_scale _ s.α_pos, sub_div]

variable {Q : Pins K p → SimpleScore (Cut V)} (hQ : s.InkOK Q)

include hQ in
private theorem bias_nonpos (v) :
    (Q v).shift (2/s.α) ≤ 0 := by
  rw [← scale_le_scale _ _ s.α_pos, zero_scale, scale_bias]
  exact hQ.nonpos v

private theorem compare [Bundle V] {Z : SimpleScore (Cut V)} (hZ : Z.Rational)
    (d : Depth A) (u v : V ≅ V) :
    ((u ▶ₐ Z).spec d (hZ.slideIso u)).d₁ ((v ▶ₐ Z).spec d (hZ.slideIso v)) =
      (Z.spec d hZ).d₁ (((u ≪≫ v.symm) ▶ₐ Z).spec d (hZ.slideIso _)) := by
  let z := (u ≪≫ v.symm) ▶ₐ Z
  have hz := hZ.slideIso (u ≪≫ v.symm)
  have he : u ▶ₐ Z = v ▶ₐ z := by
    dsimp only [z]; rw [slideIso_trans, slideIso_slideIso_symm]
  have eq : ((u ▶ₐ Z).spec d (hZ.slideIso u)) = ((v ▶ₐ z).spec d (hz.slideIso v)) := by
    congr 1
  let w : d.red V ≅ d.red V := d.R.mapIso v
  have M {x : SimpleScore (Cut V)} (hx : x.Rational) :
      (v ▶ₐ x).spec d (hx.slideIso _) = (x.spec d hx).move w := spec_slideIso ..
  rw [eq, M hz, M hZ, d₁_move_torsion, d₁_comm]

end

variable [Bundle V] [Bundle M] {Q : Pins K p → SimpleScore (Cut V)}
variable (hQ : s.InkOK Q) {h : K₀ ≤ K}

include hQ in
private theorem adjust (σ : Branch h) (i : K ≤ K') :
    s.cell Q σ = (Region.pins A K' p).modify fun u =>
      ((Q (σ.target (u.down i))).shift (2/s.α)).scale s.α := by
  simp only [scale_bias]
  exact ((Region.refines_pins A p i).modify_eq (fun v => hQ.rational_ink (σ.target v))
    (fun v => hQ.nonpos (σ.target v))).symm

include hQ in
/-- Generic perturbation estimate at the associated vertical place transfers
to an estimate for the lift of the gate after reduction. -/
theorem bias_bound (hV : mass V = 1) (hM : mass M = 1)
    {Y : SimpleScore (Cut M)} (hY : Y.Rational) (σ : Branch h)
    {f : Gate (s.cell Q σ : A.C) M} {F : Gate V M}
    (hf : Gate.Hom (s.cell Q σ).arrow f F) (i : K ≤ K') (u : Pins K' p)
    {D : ℝ} (hD : 0 ≤ D) :
    let d := A.shiftAt K' u.1 D
    let q := Q (σ.target (u.down i))
    ((Y.cylR _).spec d (hY.cylR _)).d₁ ((f ▶ₐ Y.cylR _).spec d ((hY.cylR _).slideIso f)) ≤
      d.cost * ((q ⊠ₐ Y).d₁ (F ▶ₐ (q ⊠ₐ Y)) + 2*(D/s.α)) := by
  have := undoTag hV hM (Region.pins A K' p)
    _ s.α_pos (hQ.adjust σ i) hf u
      ((hQ.rational _).shift _) (hQ.bias_nonpos _) hD hY
  dsimp only at this
  rw [shift_tensor, slideIso_shift, d₁_shift] at this
  exact this

/-- Change of target gate in the accuracy bound. -/
theorem miss_le (hV : mass V = 1) (hM : mass M = 1)
    {Y : SimpleScore (Cut M)} (hY : Y.Rational) (σ : Branch h)
    (e : RIso (V ⊗ M) (V ⊗ M)) (G G' : Gate V M)
    (hg : ∀ v, G.Fixes (Q v)) (hg' : ∀ v, G'.Fixes (Q v))
    (i : K ≤ K') (u : Pins K' p) {D : ℝ} (hD : 0 ≤ D) :
    let d := A.shiftAt K' u.1 D
    let q := Q (σ.target (u.down i))
    hQ.miss σ e G Y hg hY d ≤ hQ.miss σ e G' Y hg' hY d +
      d.cost * ((q ⊠ₐ Y).d₁ ((G' ≪≫ G.symm) ▶ₐ (q ⊠ₐ Y)) + 2*(D/s.α)) := by
  dsimp only [miss]
  refine (d₁_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [compare (hY.cylR _)]
  exact hQ.bias_bound hV hM hY σ
    ((hQ.hom_gate σ G' hg').trans (hQ.hom_gate σ G hg).symm) i u hD

private theorem loss_bound (hL : 4 ≤ s.L) (D : ℝ) (hD : D ≤ s.P) :
    s.L^(-30:ℝ) + (s.L^(-30:ℝ) + 2*(D/s.α)) ≤ s.L^(-20:ℝ) := by
  have h₁ : s.L^(-30:ℝ) ≤ s.L^(-21:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le s.one_lt_L.le (by norm_num)
  have h₂ : D / s.α ≤ s.L^(-21:ℝ) := by
    calc D / s.α
      _ ≤ s.P / s.α := by gcongr; exact s.α_pos.le
      _ = s.P^(1-1.25:ℝ) := by rw [Real.rpow_sub s.P_pos, Real.rpow_one, α]
      _ ≤ s.P^((0.01:ℝ)* -21) :=
        Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)
      _ ≤ s.L^(-21:ℝ) := by
        rw [L, ← Real.rpow_mul s.log_P_pos.le]
        exact Real.rpow_le_rpow_of_nonpos s.log_P_pos (Real.log_le_self s.P_pos.le) (by norm_num)
  calc
    _ ≤ 4 * s.L^(-21:ℝ) := by linarith only [h₁, h₂]
    _ ≤ s.L * s.L^(-21:ℝ) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by rw [← show (1:ℝ) + -21 = -20 by norm_num, Real.rpow_add s.L_pos, Real.rpow_one]

variable {R : A.C} [Bundle R]

lemma gate_after (σ : Branch h) (G : Gate V M) (hg : ∀ v, G.Fixes (Q v)) (R : A.C) [Bundle R] :
    hQ.gate σ (G.after R) (fun v => (hg v).after _) = (hQ.gate σ G hg).after R :=
  (hQ.hom_gate ..).unique ((hQ.hom_gate σ G hg).after _)

/-- Specialization to a spectator augmented by an auxiliary neutral factor.
We have a tighter miss bound for a perturbed gate and generic displacement
control on the perturbation. We deduce the RAM miss bound. -/
lemma by_perturbation
    (hV : mass V = 1) (hM : mass M = 1) (hR : mass R = 1) (hL : 4 ≤ s.L)
    {Y : SimpleScore (Cut M)} (hY : Y.Rational) (σ : Branch h)
    (e : RIso (V ⊗ (M ⊗ R)) (V ⊗ (M ⊗ R)))
    (G G' F : Gate V M) (pert : G' = F ≪≫ G)
    (hg : ∀ v, G.Fixes (Q v)) (hg' : ∀ v, G'.Fixes (Q v))
    (i : K ≤ K') (d : Drum s p K') (t : d.Point)
    (refined : hQ.miss σ e (G'.after R) (Y.cylL R)
      (fun v => (hg' v).after R) (hY.cylL R) (d.depth A t) ≤
        (d.depth A t).cost * s.L^(-30:ℝ))
    (generic :
      let q := Q (σ.target (t.1.down i))
      (F ▶ₐ (q ⊠ₐ Y)).d₁ (q ⊠ₐ Y) ≤ s.L^(-30:ℝ)) :
    hQ.miss σ e (G.after R) (Y.cylL R)
      (fun v => (hg v).after R) (hY.cylL R) (d.depth A t) ≤
        (d.depth A t).cost * s.L^(-20:ℝ) := by
  have mm : mass (M ⊗ R) = 1 := by rw [mass_tensor, hM, hR, mul_one]
  refine (hQ.miss_le hV mm (hY.cylL _) σ e _ (G'.after R)
    _ (fun v => (hg' v).after _) i t.1 (d.len_pos t).le).trans ?_
  refine (add_le_add refined le_rfl).trans ?_
  have comp : G'.after R ≪≫ (G.after R).symm = F.after R := by
    rw [pert, Gate.after_trans]; ext; simp
  rw [← mul_add, comp]
  apply mul_le_mul_of_nonneg_left _ (d.cost_pos A t).le
  refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) (loss_bound hL _ (d.len_le t))
  rw [d₁_comm, ← tensor_zero, ← tensor_assoc, Gate.slide_after_assoc, d₁_slideIso,
    tensor_zero, tensor_zero, d₁_cylL, hR, one_mul]
  exact generic

end Stage.InkOK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
