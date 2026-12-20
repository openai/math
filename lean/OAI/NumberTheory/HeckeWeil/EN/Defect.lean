module
public import OAI.NumberTheory.HeckeWeil.EN.ReadRules

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

@[simp] lemma diff_eval (f : Value A B) (i) :
    Gate.difference f i = ((Gate.shear f).symm.trans (.swap _ _)) i := rfl

lemma difference_dist (x : G A) (f : Value A B) (y : G B) :
    dist (y ⊗ₑ x) ((Gate.difference f).act (x ⊗ₑ y)) = disp x f y := by
  rw [Gate.difference, Gate.act_trans, ← Gate.act_swap, Gate.dist_act]
  exact Gate.disp_symm ..

lemma difference_emit {x : G A} {f : Value A B} {y : G B} (h : Emit x f y) :
    (Gate.difference f).act (x ⊗ₑ y) = y ⊗ₑ x :=
  (dist_eq_zero.mp ((difference_dist ..).trans h.disp)).symm

lemma defect_nonneg (x : G A) (f : Value A B) (y : G B) :
    0 ≤ defect x f y := by
  have h := entropy_both ((Gate.difference f).act (x ⊗ₑ y))
  rw [Gate.len_act, len_tensor, ← Gate.act_trans,
    entropy_change _ (Gate.refl A) (by simp), entropy_tensor] at h
  unfold defect
  linarith

lemma defect_le (x : G A) (f : Value A B) (y : G B) :
    defect x f y ≤ Real.sqrt B.rate * disp x f y := by
  have h := (abs_le.mp (entropy_abs (y ⊗ₑ x) ((Gate.difference f).act (x ⊗ₑ y)))).1
  rw [difference_dist, entropy_tensor] at h
  unfold defect
  linarith

/-- If the test passes after cooling the target by `t`, shear displacement
is controlled by defect — by the heat inequality. -/
lemma disp_sq_le {x : G A} {f : Value A B} {y : G B} {t : ℝ}
    (ht : 0 ≤ t) (h : Emit x f (shift y (-t))) :
    disp x f y ^ 2 ≤ 2 * t * defect x f y := by
  rw [← difference_dist, ← show heat (shift y (-t) ⊗ₑ x) t = y ⊗ₑ x by
    simp [heat_tensor _ _ ht, shift_shift]]
  apply (heat_inequality _ _ ht).trans
  rw [entropy_tensor, ← difference_emit h, Gate.dist_act, dist_tensor_right, dist_sq_shift]
  simp only [len_shift, dist_self, G.rate_eq, defect]
  exact le_of_eq (by ring)

/-- Negation of a label. -/
def negGate (A : Reg s) : Gate A A := fun _ => Equiv.neg _

@[simp] lemma negGate_apply (i) (x) : negGate A i x = -x := rfl

/-- Emission controls length: apply defect nonnegativity in reverse
(the two difference readings are negatives of each other). -/
lemma len_le {x y : G A} (h : Emit x (Value.id _) y) :
    len y ≤ len x := by
  let p := Gate.difference (Value.id A)
  have d : 0 ≤ entropy (p.act (y ⊗ₑ x)) + len x := defect_nonneg y (Value.id A) x
  rw [← Gate.act_swap, ← Gate.act_trans, entropy_congr_gate _ _ p (negGate _) (by simp [p])]
    at d
  rw [difference_emit h, entropy_tensor] at d
  linarith

lemma len_nonneg {x : G A} (h : Lower x 0) : 0 ≤ len x := by
  simpa using len_le h.arrow

open Gate in
lemma defect_comp (x : G A) (f : Value A B) (y : G B) (g : RHom B C) (z : G C) :
    defect x (g.val ∘ₑ f) z ≤ defect x f y + defect y g.val z := by
  -- Work on ((a,c), b). Write d = c-gf(a), u = b-f(a), v = c-g(b).
  let w := (x ⊗ₑ z) ⊗ₑ y
  let base := (difference (g.val ∘ₑ f)).prod (.refl B)
  let p := (base.trans (.assoc _ _ _)).trans ((Gate.refl _).prod (difference f))
  -- H(d)+H(all) ≤ H(d,u)+H(d,a)
  have h := entropy_cross (p.act w)
  simp only [← act_trans, len_act] at h
  -- H(d,a) = H(a,c), H(d) ignores b
  rw [entropy_congr w p (base.trans (.assoc _ _ _)) (by simp [p]),
    entropy_congr w _ base (by simp [p])] at h
  -- H(d,u) = H(u,v) ≤ H(u)+H(v)
  let r := (swap C B).trans (shear g.val).symm
  let q := (p.trans (assoc _ _ _).symm).trans (r.prod (.refl _))
  rw [entropy_congr_gate w _ q r (by simp [q])] at h
  have k := entropy_sub (q.act w)
  simp only [← act_trans] at k
  let qu := ((last A C B).trans ((difference f).prod (.refl _))).trans (.assoc _ _ _)
  let qv := (((assoc A C B).trans (.swap _ _)).trans
    (((swap C B).trans (difference g.val)).prod (.refl _))).trans (.assoc _ _ _)
  rw [entropy_congr w _ qu (by simp [q, qu, p, base, r, Gate.last]),
    entropy_congr w _ qv (by simp [q, qv, p, base, r, -Equiv.addRight_add])] at k
  have m := h.trans (add_le_add k le_rfl)
  simp [base, qu, qv, w, entropy_pad] at m
  unfold defect
  linarith

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
