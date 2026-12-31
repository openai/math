module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Turn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame

/-!
Binomial gate toll matches the rate of the supplied translation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

private theorem bound_jump {E : IntermediateField ℚ_[p] (QpBar p)}
    (k : End) (a b) : PolyBound E (a+b) (k.jump a b (.X ())) := by
  have nat (n : ℕ) : PolyBound E 0 (n : Poly p Unit) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact bound_zero
    | succ n ih => rw [Nat.cast_succ]; exact ih.add bound_one
  cases k <;> exact ((bound_X.pow _).mul (nat _)).mono (by simp; omega)

private theorem gauss_binom (a b : ℕ) (d : Unit → ℝ) :
    Gauss d (binom a b (.X () : Poly p Unit)) (((a:ℝ) - b)*d ()) := by
  by_cases h : a < b
  · rw [binom_zero h]; exact gauss_zero
  have nat (n : ℕ) : Gauss d (n : Poly p Unit) 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact gauss_zero
    | succ n ih => rw [Nat.cast_succ]; exact ih.add gauss_one
  simpa only [binom, Nat.cast_sub (le_of_not_gt h), add_zero] using
    (((gauss_X ()).pow (a-b)).mul (nat (a.choose b)))

private theorem gauss_jump (k : End) (r : Port) (a b) :
    Gauss (fun _ ↦ k.b r) (k.jump a b (.X () : Poly p Unit))
      (((a:ℝ) - b)*k.cost r) := by
  cases k
  · rw [End.cost, mul_neg, ← neg_mul, neg_sub]
    exact gauss_binom _ _ _
  · exact gauss_binom _ _ _

namespace Turn

variable (u : Turn) (f : Frame s) (d : Penalty) (q : Caps) (D : Signal p L)

theorem fed (K : Kit s p N L)
    (hr : K.osc.port u.o = u.r) (live : K.Live u.time D) :
    Fed K (gate u f K.osc d q D) (fun _ ↦ D) (script u f K.osc d q D) := by
  have time : u.pane.At K.osc u.time := by
    intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    rw [hr]
    exact End.time_eq ..
  obtain ⟨src,dst,grade⟩ := u.pane.plug_ports f K.osc d q u.one time
    (fun i ↦ Empty.elim i) (fun i ↦ Empty.elim i) rfl
  refine ⟨src,dst,grade,fun _ ↦ live, ?_, fun _ _ _ ↦ rfl, ?_⟩
  · refine tame_of_bound (u.pane.old q u.o + u.pane.new u.o) (Eventually.of_forall
      fun E ↦ Eventually.of_forall fun i ↦ ?_)
    rintro _ ⟨_,_,y,x,rfl⟩
    obtain ⟨ha,hb⟩ := u.pane.plug_ok f K.osc d q u.one i y x
    rw [add_mul]
    exact (bound_jump ..).mono (add_le_add ((ha.le _).trans
      (Nat.mul_le_mul_left _ (f.k_le i))) ((hb.le _).trans (Nat.mul_le_mul_left _ (f.k_le i))))
  · intro l t i y x
    suffices ∀ a b, u.k.jump a b (D l) =
        MvPolynomial.bind₁ (fun _ ↦ D l) (u.k.jump a b (MvPolynomial.X ())) from this _ _
    cases u.k <;> simp [End.jump,binom]

set_option backward.isDefEq.respectTransparency.types false in
theorem paid (M : Osc p L) (hr : M.port u.o = u.r) (hd : d u.o = none) :
    PaidScript f (gate u f M d q D) (script u f M d q D) (fun _ ↦ u.rate) := by
  intro ε he
  refine Eventually.of_forall fun i l t y x ↦ ?_
  have hk : (0:ℝ) < f.k i := by exact_mod_cast f.k_pos i
  refine Gauss.mono ?_ (mul_le_mul_of_nonneg_right (sub_le_self _ he.le) hk.le)
  unfold gate
  rw [Pane.plug_fee]
  have toll (a) : u.pane.toll f M d i a = u.k.cost u.r * ((a u.o : ℝ) / f.k i) := by
    simp only [Pane.toll,pane, Finset.sum_singleton,hr,hd,End.score_eq,Frame.pos]
  have eq (x : Path (L := L) (p := p) u.one i) :
      u.pane.fee f M d (G := u.one) t i x * f.k i = ((x.a u.o : ℝ) - x.b u.o) * u.k.cost u.r := by
    simp only [Pane.fee,toll,Gate.total,one,Gate.one,Bundle.score_one,zero_add]
    field_simp
  rw [eq]
  exact gauss_jump _ _ _ _

end Turn
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
