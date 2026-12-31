module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Dot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar

/-!
# Internal scalar action

Regard internal scalars as sequences in QpBar (outer index).
If the norms are eventually bounded by a fixed constant — equivalently
they tend along the ultrafilter to a real number — they act as scalars
via the raw mapping. This commutes with spectral projections and adds
their limiting valuation, both at global and profile level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}

open Topology
open scoped RealInnerProductSpace

variable [Engine] [Nontrivial N] [Good M]
variable {z : Ω → QpBar p}

lemma dot_scalar (a) (hz : ∀ᶠ n in D.U, Grade (z n) b) :
    Dot a (M.val w t (Raw.scalars z)) := by
  have hc : w.Compact (Raw.scalars z) :=
    ⟨t,b,0,0,fun _ _ => by simpa using World.val_scalars hz,
      fun _ _ => by simpa using World.val_scalars hz⟩
  intro q hq
  refine top_unique (firm fun r _ => ?_)
  let v := ((r-b)/‖q‖^2) • q
  have e : ⟪v,q⟫ + b = r := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hq)),sub_add_cancel]
  rw [← e]
  exact (read_iff_level (M := M) hc t a v b).mp (World.has_full_scalars hz).full.read q

lemma val_scalar_zero (hz : Tendsto (fun n => ‖z n‖) D.U (𝓝 0)) :
    M.val w t (Raw.scalars z) = 0 :=
  eq_zero_of_grade fun b =>
    let v := World.val_scalars (w := w) (t := t) (b := b)
      (hz.eventually_le_const (Real.exp_pos _))
    (grade_val v.1 b).mpr v

omit [Engine] [Nontrivial N] in
private lemma dowry (hz : Tendsto (fun n => ‖z n‖) D.U (𝓝 (Real.exp (-b)))) {r : ℝ} (hr : r < b) :
    ∀ᶠ n in D.U, Grade (z n) r :=
  hz.eventually_le_const (Real.exp_lt_exp.mpr (neg_lt_neg hr))

private lemma stake (hz : Tendsto (fun n => ‖z n‖) D.U (𝓝 (Real.exp (-b)))) :
    D.rawData.Live w t (Raw.scalars z) ∧ Grade (M.val w t (Raw.scalars z)) b := by
  have l := (World.val_scalars (w := w) (t := t) (dowry hz (sub_one_lt b))).1
  exact ⟨l,grade_of_lt fun _ hr => (grade_val l _).mpr (World.val_scalars (dowry hz hr))⟩

theorem grade_scalar_iff (hz : Tendsto (fun n => ‖z n‖) D.U (𝓝 (Real.exp (-b))))
    (x : M.A w t) (r : ℝ) :
    Grade (M.val w t (Raw.scalars z) * x) (b+r) ↔ Grade x r := by
  obtain ⟨l,g⟩ := stake (M := M) (w := w) (t := t) hz
  refine ⟨fun h => ?_,g.mul⟩
  have hi : Tendsto (fun n => ‖(z⁻¹) n‖) D.U (𝓝 (Real.exp (- -b))) := by
    rw [Real.exp_neg]
    simpa using hz.inv₀ (Real.exp_pos _).ne'
  obtain ⟨l',g'⟩ := stake (M := M) (w := w) (t := t) hi
  have e : ∀ᶠ n in D.U, (Raw.scalars z⁻¹ * Raw.scalars z : Raw p Ls) n = (1 : Raw p Ls) n := by
    rw [← map_mul,← map_one Raw.scalars]
    filter_upwards [hz.eventually_const_lt (Real.exp_pos _)] with n hn

    funext _
    exact congrArg MvPolynomial.C (inv_mul_cancel₀ (norm_pos_iff.mp hn))
  have k := g'.mul h
  rwa [← mul_assoc, ← Good.val_mul l' l,val_congr (BaseLaw.live_mul l' l) e,val_one,
    one_mul,neg_add_cancel_left] at k

theorem level_scalar (hz : Tendsto (fun n => ‖z n‖) D.U (𝓝 (Real.exp (-b))))
    (a) (x : M.A w t) (q) :
    level a (M.val w t (Raw.scalars z) * x) q = level a x q + ↑b := by
  refine level_shift _ (fun C r => ?_) q
  rw [(dot_scalar a (dowry hz (sub_one_lt b))).proj_mul, add_comm, grade_scalar_iff hz]

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
