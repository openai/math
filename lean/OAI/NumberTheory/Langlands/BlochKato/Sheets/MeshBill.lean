module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Tale

/-!
# Through-stop mesh energy bookkeeping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q U : Part E}

open scoped RealInnerProductSpace

@[simp]
lemma tune_eval (f : m.Index → ℝ) (s : m.Index) : (tune m f).eval s.val = f s :=
  Curve.eval_valueEquiv_symm f s

namespace Through

variable {r : m.Index} {f g : m.Index → ℝ}

lemma mono {s} (l : s ≤ r) : Through r f → Through s f
  | ⟨a,h⟩ => ⟨a,fun _ k => h _ (k.trans l)⟩

lemma zero : Through r 0 := ⟨0, fun _ _ => (zero_mul _).symm⟩

lemma add : Through r f → Through r g → Through r (f + g)
  | ⟨a,h⟩, ⟨b,k⟩ => ⟨a+b, fun s l => by rw [Pi.add_apply,h s l,k s l,add_mul]⟩

lemma sub : Through r f → Through r g → Through r (f - g)
  | ⟨a,h⟩, ⟨b,k⟩ => ⟨a-b, fun s l => by rw [Pi.sub_apply,h s l,k s l,sub_mul]⟩

lemma smul (c : ℝ) : Through r f → Through r (c • f)
  | ⟨a,h⟩ => ⟨c*a, fun s l => by rw [Pi.smul_apply,h s l,mul_assoc,smul_eq_mul]⟩

lemma curv_eq_zero (h : Through r f) {t} (lt : t < r) :
    (tune m f).curv t = 0 := by
  obtain ⟨a,h⟩ := h
  let y : Curve m := ⟨fun s => if s ≤ r then 0 else (tune m f).curv s⟩
  let b := ∑ s, y.curv s
  have lo : ∀ s : m.Index, s ≤ r → y.eval s.val = b * s.val := by
    intro s l
    rw [Curve.eval, show b = _ from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases k : i ≤ r
    · simp [y,k]
    · rw [min_eq_right (show s.val ≤ i.val from l.trans (le_of_not_ge k))]
  let z := tune m f - y - (a-b) • Curve.tent r
  have w : z.pair z = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rcases le_or_gt s r with l|l
    · apply mul_eq_zero_of_right
      simp only [z, Curve.eval_sub, tune_eval, h s l, lo s l,
        Curve.eval_smul, Curve.eval_tent, min_eq_right (show s.val ≤ r.val from l), sub_mul, sub_self]
    · apply mul_eq_zero_of_left
      simp [z, y, Curve.tent, l.not_ge, l.ne']
  have v := congrArg (fun x => x.curv t) ((Curve.pair_pos z).2 w)
  simpa [z, y, Curve.tent, lt.le, lt.ne] using v

lemma orthog (h : Through r f) (k : ∀ s, r ≤ s → g s = 0) :
    ⟪tune m f,tune m g⟫ = 0 := by
  rw [← Curve.pair_eq_inner]
  apply Finset.sum_eq_zero
  intro s _
  rcases lt_or_ge s r with l|l
  · simp [h.curv_eq_zero l]
  · simp [k s l]

lemma billing {i : m.Index → ℝ} (h : Through r f) (k : ∀ s, r ≤ s → g s = i s) (P : Curve m) :
    ‖P + tune m (f-g)‖^2 - ‖P + tune m (f-i)‖^2 =
      ‖P - tune m g‖^2 - ‖P - tune m i‖^2 := by
  have v := h.orthog (g := g-i) (fun s l => sub_eq_zero.mpr (k s l))
  rw [map_sub, inner_sub_right] at v
  rw [map_sub, map_sub, ← add_sub_assoc, ← add_sub_assoc]
  simp only [norm_sub_sq_real, inner_add_left]
  linarith only [v]

end Through

namespace Stencil

lemma avg_congr (S : Stencil E) {f g : S.I → ℝ} (h : ∀ i, f i = g i) :
    S.avg f = S.avg g := congrArg S.avg (funext h)

lemma avg_mul (S : Stencil E) (c : ℝ) (f : S.I → ℝ) :
    S.avg (fun i => c * f i) = c * S.avg f := by
  simp_rw [mul_comm c]
  exact S.avg_scale f c

lemma avg_sum (S : Stencil E) {J : Type*} [Fintype J] (f : S.I → J → ℝ) :
    S.avg (fun i => ∑ j, f i j) = ∑ j, S.avg (fun i => f i j) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

variable {S : Stencil E} {f : S.I → m.Index → ℝ}
  (center : ∀ s, S.avg (fun i => f i s) = 0) (x : Curve m)
include center

lemma center_inner :
    S.avg (fun i => ⟪x,tune m (f i)⟫) = 0 := by
  simp only [← Curve.pair_eq_inner, Curve.pair, tune_eval, avg_sum, avg_mul,
    center, mul_zero, Finset.sum_const_zero]

lemma center_add :
    S.avg (fun i => ‖x + tune m (f i)‖^2) = ‖x‖^2 + S.avg (fun i => ‖tune m (f i)‖^2) := by
  simp only [norm_add_sq_real, avg_add, avg_const, avg_mul, center_inner center, mul_zero, add_zero]

lemma center_sub :
    S.avg (fun i => ‖x - tune m (f i)‖^2) = ‖x‖^2 + S.avg (fun i => ‖tune m (f i)‖^2) := by
  simp only [norm_sub_sq_real, avg_add, avg_sub, avg_const, avg_mul, center_inner center, mul_zero, sub_zero]

end Stencil

end OAI.NumberTheory.Langlands.BlochKato.Sheets
