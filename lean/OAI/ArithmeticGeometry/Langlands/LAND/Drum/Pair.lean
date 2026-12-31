module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Pressure
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.ShiftTicket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WireAPI
import OAI.NumberTheory.Langlands.Tensor.ComparisonChange

/-! # Pair-of-slots cost -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]
    {a : S} {g : Price S F}
open scoped RealInnerProductSpace

def pairFmt (A : Type) (x y : S) : Format S (A × A) :=
  (Format.single y).prod (.single x)

def pair (a : S) (g : Price S F) (A : Type) [Fintype A] (x y : S) : ℝ :=
  cost a g (pairFmt A x y) (.prodComm ..) 0

variable [ScoreAPI] [VolXAPI] (geo : Geo a g) {A B : Type}
    [Fintype A] [Nonempty A] [Fintype B]
include geo


omit [ScoreAPI] in
lemma pair_congr (e : A ≃ B) (x y : S) : pair a g A x y = pair a g B x y :=
  cost_eqv geo (e.prodCongr e)
    (by intro s i j; simp [pairFmt])
    (by intro; rfl) _

lemma pair_scale (hom : g.Homogeneous) (v : S) {r : ℝ} (hr : 0 < r) :
    pair a g A 0 (r • v) = r * pair a g A 0 v := by
  unfold pair pairFmt
  rw [←cost_scale_self geo hom hr, Format.map_prod,
    Format.map_single, Format.map_single, smul_zero, mul_zero]

lemma pair_translate [PlacementAPI] (x y : S) (hx : ⟪a,x⟫ = 0) :
    |pair a g A x y - pair a g A 0 (y-x)| ≤ ‖x‖ * Real.log 2 := by
  have := shift_ticket geo (.prodComm ..) (pairFmt A 0 (y-x)) hx
  rwa [pairFmt,Format.map_prod,Format.map_single,Format.map_single,
    add_sub_cancel, add_zero] at this

private def two (A : Type) : (Bool → A) ≃ A × A where
  toFun f := (f true, f false)
  invFun p b := if b then p.1 else p.2
  left_inv := by intro; ext i; cases i <;> rfl
  right_inv := by intro; rfl

def colors (v : S) (b : Bool) : S := if b then v else 0

omit [ScoreAPI] in
lemma pair_two (v : S) :
    cost a g (slots A (colors v)) (roll A (Equiv.swap false true)) 0 = pair a g A 0 v :=
  cost_eqv geo (two A)
    (by intro s i j; simp [pairFmt, two, slots, colors, and_comm])
    (by intro; rfl) _


set_option backward.isDefEq.respectTransparency.types false in
omit [VolXAPI] [Nonempty A] in
lemma pair_wire (v : S) (z : ℂ → S) (hz : Isometry z)
    (hf : ∀ J : ℝ, z (J : ℂ) = J • a) (hv : z Complex.I = v) :
    pair a g A 0 v = (Tri.swapWire F A).vol (g.along z) := by
  have e : Tri.swapWire F A =
      let X := cable F (Equiv.refl (A × A))
      X.cat ((X.move (.prodComm ..)).shift (-0)) := by
    have he : Tri.twoWire F A = cable F (Equiv.refl (A × A)) := by
      ext <;> simp [Tri.twoWire,cable]
    rw [Tri.swapWire,he]
    ext i (j|j)
    · rfl
    · rfl
    · cases i <;> simp [Tri.cat,Tri.shift,Tri.bump]; rfl
  rw [pair, cost, start, ←ticket_cable geo.score (.refl _)
    (d := Format.single v) (fit := by rw [center]; intro _ _ _; rfl), ← e]
  have hs : (Tri.swapWire F A).scores = fun _ ↦ 0 := by
    funext ⟨_,_,j⟩; cases j <;> rfl
  change limUnder .. = limUnder ..
  congr 1
  funext J
  rw [Runway.net,Tri.centered,Tri.priced,Runway.priced,hs,geo.score.const,
    (geo.law.along hz).toLaw.score.const, Price.along_eval, Tri.fmt,
    Format.map_prod, Format.map_prod, Format.map_single, Format.map_single, Format.map_single,
    hf,hv,show z 0 = 0 from by simpa using hf 0, Runway.fmt, center]
  rfl

omit geo [ScoreAPI] [VolXAPI] in
lemma plane {v : S} (ha : ‖a‖ = 1) (hv : ‖v‖ = 1) (hp : ⟪a,v⟫ = 0) :
    ∃ z : ℂ → S, Isometry z ∧ (∀ J : ℝ, z J = J • a) ∧ z Complex.I = v := by
  refine ⟨fun w ↦ w.re • a + w.im • v, isometry_iff_dist_eq.mpr fun x y ↦ ?_, by simp, by simp⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_eq_norm, dist_eq_norm,add_sub_add_comm,
    ← sub_smul, ← sub_smul, Complex.sq_norm, Complex.normSq_apply,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,hp]
  simp [norm_smul,ha,hv,Real.norm_eq_abs, ← sq]

omit [VolXAPI] in
lemma pair_lower [WireAPI] : ∃ c : ℝ, 0 < c ∧ ∀ v : S, ‖v‖ = 1 → ⟪a,v⟫ = 0 →
    ∃ᶠ j in atTop, c ≤ pair a g (Tape (2^j)) 0 v / root j := by
  obtain ⟨c,hc,h⟩ := WireAPI.lower
  refine ⟨c * √(Real.log 2), by positivity, fun v hv hp ↦ ?_⟩
  obtain ⟨z,hz,hf,he⟩ := plane geo.unit hv hp
  refine (h (geo.law.along hz) Bool (by simp)).mono fun j hj ↦ ?_
  rw [le_div_iff₀ (root_pos _), pair_wire geo v z hz hf he]
  rw [Real.sqrt_mul (by positivity),Fintype.card_bool,Nat.cast_ofNat] at hj
  exact le_trans (by unfold root; ring_nf; exact le_rfl) hj

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
