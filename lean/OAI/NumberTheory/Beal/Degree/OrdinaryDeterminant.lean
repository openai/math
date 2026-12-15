module

public import OAI.NumberTheory.Beal.Degree.Gain
public import OAI.NumberTheory.Beal.Degree.Span

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix
open scoped BigOperators

variable {L : PriceModel} {X I J : Type} {n : ℕ}

/-- Isometries are nonexpanding. -/
theorem close_mul {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {M : GL (Fin n) K} (hm : Iso v M) {x y : Fin n → K} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r, v (x r - y r) ≤ t) (r : Fin n) :
    v ((M.val *ᵥ x) r - (M.val *ᵥ y) r) ≤ t := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  unfold mulVec dotProduct
  refine av_sum_le hv ht (fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hm.1 _ _)).trans (h i)

namespace Scene
variable [Finite X] (C : Scene L X I J)

/-- Any mixer induces an approximate symmetry on assignments. -/
def Symmetry (q : ℝ) (S : Subring L.K) : Prop :=
  ∀ (n : ℕ) (G : Mixers L.av S I n),
    ∃ e : Equiv.Perm (Fin n → X), copies C.base n ≤ (copies C.base n).comap e ∧
      ∀ x i r, L.av (((G.val i).val *ᵥ C.data n x i) r - C.data n (e x) i r) ≤ exp (-q)

variable {C} {q : ℝ} {S : Subring L.K} {w : Data L X I n}
variable [Fintype I] [DecidableEq I]

theorem Symmetry.act (h : C.Symmetry q S) (hw : C.Near q w)
    (s : I → J → ℝ) (d : J → I → ℕ) (G : Mixers L.av S I n) :
    ∃ w' : {w : Data L X I n // C.Near q w}, ∃ e : Equiv.Perm (Fin n → X),
      ((C.stage n).c.comap e).Sim L.int (C.stage n).c ∧
      ∀ j x, (block s d w).act (fun j => rep (d j) G.val) j x =
        block s d w'.val j (e x) := by
  obtain ⟨e,he,hg⟩ := h n G
  let m i := (G.val i).val
  let w' : Data L X I n := fun x i => m i *ᵥ w (e.symm x) i
  have ne : C.Near q w' := by
    intro y i r
    obtain ⟨x,rfl⟩ := e.surjective y
    unfold w'
    rw [e.symm_apply_apply, ← sub_add_sub_cancel _ ((m i *ᵥ C.data n x i) r)]
    exact (L.ultra _ _).trans (max_le
      (close_mul L.ultra (G.2 i).1 (exp_pos _).le (hw x i) _) (hg x i r))
  have g := C.stage_gen n
  refine ⟨⟨w',ne⟩,e,(g.le_iff (g.comap e)).mp he,fun j x => ?_⟩
  rw [Lines.act, block_eq, block_eq, rep_action]
  simp [w',m,mulVec_smul]

end Scene

variable [Fintype I] [DecidableEq I] [NeZero n]

/-- Uniform-composition expected gain. -/
def mean (d : I → ℕ) (n : ℕ) [NeZero n] (g : (I → ℕ) → ℝ) : ℝ :=
  𝔼 m : Keys n d, g (parts m 0)

theorem expect_gain (d : I → ℕ) (g : (I → ℕ) → ℝ) (r : Fin n) :
    (𝔼 m : Keys n d, g (parts m r)) = mean d n g := by
  let σ := Equiv.swap 0 r
  let f (m : Keys n d) : Keys n d := fun i =>
    ⟨(m i).val ∘ σ, (Equiv.sum_comp σ (m i).val).trans (m i).property⟩
  have inv : Function.Involutive f := fun m => funext fun i =>
    Subtype.ext (funext fun r => by simp [f,σ])
  refine Fintype.expect_equiv (Function.Involutive.toPerm f inv) _ _ fun m => ?_
  change g (parts m r) = g (parts m (σ 0))
  rw [Equiv.swap_apply_left]

namespace Scene

theorem lcd_mat (d : J → I → ℕ) (g : J → (I → ℕ) → ℝ) (j : J) :
    lcd L.av (mat L g n d j) / Fintype.card (Keys n (d j)) = n * mean (d j) n (g j) := by
  rw [mat, lcd_dia, ← Fintype.expect_eq_sum_div_card]
  simp only [factor, sp_prod]
  rw [Finset.expect_sum_comm]
  simp [sp, expect_gain]

variable [Finite X] [Nonempty X] [Fintype J] [Costs] [CharZero L.K]
variable {C : Scene L X I J} {s : I → J → ℝ} {d : J → I → ℕ}

def loss (n : ℕ) (d : I → ℕ) (a t w : ℝ) : ℝ :=
  (∑ i, (6*a*d i - (n*t + d i / t) * w)) / n

theorem Good.gain {q ε a t : ℝ}
    (h : C.Good s ε n d)
    (hq : 0 < q) {S : Subring L.K} (hs : S ≤ L.int)
    (sym : C.Symmetry q S)
    (ha : 0 < a) (hu : ∃ x ∈ S, L.av x = exp (-a))
    {p : ℕ} (hp : p.Prime) (hl : L.av p < 1)
    (ht : 0 < t)
    (M : J → Leg L X) (g : J → (I → ℕ) → ℝ)
    (load : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j)) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, (mean (d j) n (g j) - loss n (d j) a t (log (L.av p))) ≤
    (C.body M).ord + budget I C.d C.h q := by
  have nw : C.Near q (C.data n) := by
    intro x i r
    simpa [data] using (exp_pos (-q)).le
  have b := (C.stage n).det
    (fun w : {w : Data L X I n // C.Near q w} => block s d w.val)
    (fun G : Mixers L.av S I n => fun j => rep (d j) G.val)
    (fun G j => rep_iso L.int (fun _ => Iff.rfl) _ _ (fun i => (G.2 i).1))
    (fun w G => sym.act w.2 s d G)
    _ (fun j => rep_span L.ultra (fun _ hx => hs hx) ha hu (d j) hp hl ht)
    (mat L g n d) ⟨_,nw⟩ h
    (fun w => Near.val_bound w.2 hq M load hm d)
  simp_rw [lcd_mat] at b
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp only [mul_sub (n:ℝ) (mean _ n _), loss, mul_div_cancel₀ _ pn.ne']
  exact b

end Scene
end OAI.NumberTheory.Beal.Degree
