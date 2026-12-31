module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sail.Gust
public import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.API

/-!
# The MGF identity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Directed
open scoped Ac

namespace Sail

open Analysis.Langlands

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {N : Type}
variable (p : Scene C (RayStar N) good)
variable {U V W : C} {X Y Z : Type} [Finite X] [Finite Y] [Finite Z]

open Tensor (Format soft wlog wexp)
open Entropy.Comparison

lemma ensemble (x y : RayStar N × ℝ) (f : X → ℝ) [DecidableEq (RayStar N × ℝ)] :
    (p.score x id f * (p.record y id).val).price =
      wExtend (soft (p.width {x,y}) (fun i => (↑(f i) : WithBot ℝ))) := by
  let A (_ : X) : Format _ Unit := .single x
  let s (i : X) (_ : Unit) := f i
  let e : (Σ _ : X, Unit) ≃ X := ⟨Sigma.fst, fun i => ⟨i, ()⟩, fun _ => rfl, fun _ => rfl⟩
  have hs (i) : (A i).LocalSum (s i) := .single ..
  let w := ({x,y} : Finset _)
  have he : w.Nonempty := ⟨x,by simp [w]⟩
  have hw (i) : (A i).On w := fun _ _ _ _ => (Format.single_eqAt ..).mpr fun _ => Subsingleton.elim ..
  let F := Format.direct w he A hw
  let r (z : Σ _ : X, Unit) := s z.1 z.2
  have hr : F.LocalSum r := .direct w he hw hs
  have h : (p.score x id f * (p.record y id).val).pull e = p.tag F r id := by
    rw [Scene.val_record, Probe.pull_mul, Scene.pull_score, Scene.pull_score,
      Scene.score, Scene.score, p.tag_mul (.single ..) (.single ..)]
    refine p.tag_eq ((Format.LocalSum.single ..).prod (.single ..)) hr ?_ (fun _ => add_zero _)
    intro t i j
    change _ ∧ _ ↔ F.eqAt t i j
    simp only [Format.single_eqAt, id_eq]
    rw [← or_imp, show t = x ∨ t = y ↔ t ∈ w by simp [w]]
    constructor
    · intro h
      by_cases hv : t ∈ w
      · rw [e.injective (h hv)]
      · exact Format.on_direct w he A hw hv i j
    · intro h hv
      exact Format.direct_eqAt_tag w he A hw _ _ _ hv h
  rw [← Probe.price_pull_equiv e, h, p.price_tag_id hr]
  have ha (i) : Allowed good .one .one (A i) (s i) (fun _ => aid _) :=
    ⟨.one,.one,hs i,fun _ => .forward (fun t => nomatch t)⟩
  change wExtend (p.val _ _ (.direct w he A hw) (fun z => s z.1 z.2) _) = _
  rw [p.law.direct w he hw .one .one (fun t => nomatch t) (fun t => nomatch t) ha]
  simp [w,A,s,p.law.single,p.law.unit]

lemma soft_eq [Nonempty X] {H} (h : 0 < H) (f : X → ℝ) :
    soft H (fun i => (↑(f i) : WithBot ℝ)) = ↑(mgf H f) := by
  rw [soft, ite_eq_left h, mgf]
  simp only [← WithBot.coe_mul, ← div_eq_inv_mul]
  have hw (a : ℝ) : wexp a = Real.exp a := rfl
  simp only [hw, wlog]
  rw [ite_eq_left, WithBot.coe_mul]
  let := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma boiled (law : p.toPrice.BookLaw good) [Nonempty X] {H} (h : 0 < H) (f : X → ℝ) :
    (p.score (0,-H) id f * top p X).price = ↑(mgf H f) := by
  classical
  have e : p.width {(0,-H),(0,0)} = H := by
    rw [law.width_pair]
    simp [Book.distE, Real.sqrt_sq_eq_abs, abs_of_pos h]
  rw [top, ensemble, e, soft_eq h, wExtend_coe]

end Sail
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
