module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleSections
import OAI.NumberTheory.Langlands.LMS.Resize.ResizeLaws

/-! # Pitch profiles in scale changes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch

open Arith ProbabilityTheory BLine Filter
local notation "K(" p ")" => Tilt p (Cp p)

variable [HaveSun] [EvalSimplex] {p : Nat.Primes} {B : Base} {a : Row B.R.B} (c : PosReal)
  {X : Type} {D : X → X → ℝ} {o : X}
  {x : X → (B.prime p).system a} (hx : Plays D o x)
include hx
local notation "σ" => Arith.Place.scales_scale (B.prime p) c
local notation "y" => (fun i => Arith.Place.Scales.resize σ (x i))

theorem plays_scale : Plays (B := B.scale c) (fun i j => c.val^2 * D i j) o y := by
  refine ⟨?_,fun i => (σ).good_resize (hx.good i),?_,?_⟩
  · simp only [hx.zero]
    exact (σ).resize.map_center a
  · intro i j
    rw [(σ).resize.dist_eq,mul_pow,hx.dist_sq]
  · intro i j e
    erw [← (σ).there_exact (hx.good i), ← (σ).there_exact (hx.good j)]
    let f := (σ).eval.symm e
    have g := ((σ).there e).gaussian (by rw [hx.dist_eval i j f,hx.dist_sq,hx.eval])
    rw [((σ).there e).dist_eq,mul_pow,hx.dist_eval,hx.dist_sq] at g
    exact g

theorem played_scale {m : Marking B} (hm : m.Sound) {S : Study K(p)} {V : Set (BLine K(p))}
    (d : S.Domain V) {u : K(p) → X} (hu : Played m x S V u) :
    Played (maxScale c m) y S V u := by
  apply (plays_scale c hx).played_down d
  · obtain ⟨M,hM⟩ := hu.1.bounded
    exact ⟨c.val*M,fun z hz => ((σ).resize.dist_zero _).trans_le
      (mul_le_mul_of_nonneg_left (hM z hz) c.prop.le)⟩
  · exact fun z hz => (hu.2 z hz).mono fun _ eq => congrArg ((σ).resize ·) eq
  · intro W sub d' e' e len
    obtain rfl : e = (σ).eval.symm e' := Arith.Place.Eval.ext fun k _ =>
      mul_left_cancel₀ c.prop.ne' ((len k).symm.trans ((σ).len_back e' k))
    refine ⟨a,_,m.le_hull _ _ _ _ _ ((hm p).anti _ d d' sub _ (hu.1.mem _)),
      .refl _,fun z _ => ?_⟩
    erw [LMS.act_refl]
    exact (σ).there_exact (hx.good _) e'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
