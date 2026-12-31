module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
public import OAI.NumberTheory.Langlands.ED.Diagonal

/-!
# Diagonal section actions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

abbrev D := I → ℚ
abbrev Fn := (I → P) → K0

def sep (x y z : P → K0) : Fn := (fun p => x (p 0) * (y (p 1) * z (p 2)) : Fn)

lemma sep_def (x y z) : sep x y z = (fun p => x (p 0) * (y (p 1) * z (p 2))) := rfl

variable [Division] [TorsionData] [TorsionLaws]

theorem sep_mem {d : D} {x y z}
    (hx : x ∈ unary (d 0)) (hy : y ∈ unary (d 1)) (hz : z ∈ unary (d 2)) :
    sep x y z ∈ gamma (Width.diag d) := by
  have h : ∀ i, ![x,y,z] i ∈ unary (d i) := by
    intro i
    fin_cases i
    exact hx
    exact hy
    exact hz
  simpa [Fin.prod_univ_succ, sep_def] using gamma_diag d h

variable [Division.Laws]

@[elab_as_elim] theorem diag_ind {d : D} {p : Fn → Prop} {f} (hf : f ∈ gamma (Width.diag d))
    (sep' : ∀ x ∈ unary (d 0), ∀ y ∈ unary (d 1), ∀ z ∈ unary (d 2), p (sep x y z))
    (add : ∀ a b, p a → p b → p (a + b)) :
    p f := by
  refine gamma_diag_induction 1 1 (one_mul _) (one_mul _) d (by simpa) ?_ add
  intro g hg c
  simpa [Fin.prod_univ_succ, sep_def, mul_assoc] using
    sep' _ (Submodule.smul_mem _ c (hg 0)) _ (hg 1) _ (hg 2)

variable {R : Type} [CommRing R] [Algebra K0 R] (w : Wall R)

omit [Division] [TorsionData] [TorsionLaws] [Division.Laws] in
theorem actor_sep (d : D) (x y z) :
    w.actor d (sep x y z) =
      w.x.eval (d 0) x * (w.y.eval (d 1) y * w.z.eval (d 2) z) :=
  w.actor_apply ..

theorem actor_mul (x : w.x.Regular) (y : w.y.Regular) (z : w.z.Regular)
    {d e : D} {f g} (hf : f ∈ gamma (Width.diag d)) (hg : g ∈ gamma (Width.diag e)) :
    w.actor (d + e) (f * g) = w.actor d f * w.actor e g := by
  refine diag_ind hf ?_ ?_
  swap; intro _ _ _ _; simp [add_mul, *]
  intro a ha b hb c hc
  refine diag_ind hg ?_ ?_
  swap; intro _ _ _ _; simp [mul_add, *]
  intro a' ha' b' hb' c' hc'
  have e : sep a b c * sep a' b' c' = sep (a*a') (b*b') (c*c') := by
    funext
    simp only [Pi.mul_apply, sep]
    ac_rfl
  simp only [e, actor_sep, Pi.add_apply, x.mul ha ha', y.mul hb hb', z.mul hc hc']
  ac_rfl

section
omit [Division.Laws]
open Wall

theorem along_mem {r} {f} (hf : f ∈ unary r) : along f ∈ gamma (sumWidth r) := by
  unfold along sumWidth
  simpa [dotProduct, Fin.sum_univ_succ, add_assoc] using gamma_of_unary hf (1 : I → P)

theorem along_test {r} {f} (hf : f ∈ unary r) {d : D} {c}
    (hc : c ∈ gamma (Width.diag d - sumWidth r)) :
    along f * c ∈ gamma (Width.diag d) := by
  simpa using gamma_mul (along_mem hf) hc

theorem col_mem (i : Bool) : col i ∈ unary 2 := by
  cases i
  · change (fun p => thetaFn p ^ 2) ∈ unary 2
    simp_rw [pow_two]
    simpa [one_add_one_eq_two] using! unary_mul unary_theta unary_theta
  exact unary_thetaX

theorem row_mem (i : Bool) : row i ∈ unary 2 := by
  cases i
  exact Submodule.neg_mem _ (col_mem true)
  exact col_mem false

theorem unary_negative {r : ℚ} (hr : r < 0) {f} (hf : f ∈ unary r) : f = 0 := by
  obtain ⟨m, hm, n, he, hk⟩ := unary_iff.mp hf
  have hn : n < 0 := by
    have : (n : ℚ) < 0 := he ▸ mul_neg_of_pos_of_neg (by positivity) hr
    exact_mod_cast this
  rw [TorsionLaws.neg hn, Submodule.mem_bot] at hk
  funext x
  simpa [hm.ne'] using congrFun hk ((m : P)⁻¹ * x)

end

theorem diag_negative {d : D} (h : ¬0 ≤ d) {f} (hf : f ∈ gamma (Width.diag d)) :
    f = 0 := by
  change ¬∀ i, 0 ≤ d i at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine diag_ind hf ?_ ?_
  · intro _ h0 _ h1 _ h2
    funext p
    fin_cases i
    · simp [sep, unary_negative hi h0]
    · simp [sep, unary_negative hi h1]
    · simp [sep, unary_negative hi h2]
  · rintro _ _ rfl rfl
    simp
