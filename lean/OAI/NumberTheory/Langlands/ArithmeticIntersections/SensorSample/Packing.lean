module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Frame

/-!
# Packing estimates

If points lie in a controlled coordinate box for a frame, and hashes
are given by the frame's code to bounded error, the number of point-hash
pairs is controlled. We apply this to differences of samples (to verify
the matching size hypothesis), and to subtraction errors within a sample
(small range after allowing for carry vectors).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField Function

variable {ι : Type} [Fintype ι]

private abbrev Cell (L : ℕ) := Set.Icc (-(L : ℤ)) (L : ℤ)

private lemma card_cell (L : ℕ) : Nat.card (Cell L) = 2 * L + 1 := by
  simp [Cell, Nat.card_eq_fintype_card]
  omega

private lemma in_cell {L : ℕ} {x : ι → ℝ} {k : ι → ℤ} (h : ‖x - vec k‖ ≤ L) :
    ∃ a : ι → Cell (L+1), k = nearest x + fun i => (a i).val := by
  have hn : ‖vec (k - nearest x)‖ ≤ L + 1 := by
    rw [map_sub]
    exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      (add_le_add (by rwa [norm_sub_rev]) ((nearest_error _).trans (by norm_num)))
  refine ⟨fun i => ⟨(k - nearest x) i, ?_⟩, by ext; simp⟩
  have := (norm_le_pi_norm (vec (k - nearest x)) i).trans hn
  rw [Real.norm_eq_abs, vec_apply] at this
  apply abs_le.mp
  exact_mod_cast this

namespace Frame

variable {F : Type} [Field F] [NumberField F] {w : FinPlace F} (T : Frame ι w)
    {N : ℕ} [NeZero N] {b : Bool} (c : Code ι N b)

/-- A point with an approximately accurate hash. -/
def Accurate (y : 𝓞 F) (z : output ι N) (ε : ℝ) : Prop :=
  y ∈ T.I ∧ ∃ k, residue N k = z ∧ ‖c.M (T.x y) - vec k‖ ≤ ε

lemma accurate_grid (a : Cells ι w N) :
    T.Accurate c (T.letter a) ((T.grid c).hash a) (1/2) :=
  ⟨T.mem a, _,rfl,nearest_error _⟩

variable {T c} in
lemma Accurate.sub {y y' z z' ε ε' δ} (h : T.Accurate c y z ε) (h' : T.Accurate c y' z' ε')
    (hδ : ε + ε' ≤ δ) : T.Accurate c (y - y') (z - z') δ := by
  obtain ⟨hy,k,rfl,hk⟩ := h
  obtain ⟨hy',k',rfl,hk'⟩ := h'
  refine ⟨T.I.sub_mem hy hy', k - k', map_sub _ _ _, ?_⟩
  rw [map_sub, map_sub, map_sub, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hk hk').trans hδ)

private lemma count {A E : Type} [Finite E] (p : A → 𝓞 F × output ι N)
    (h : ∀ a, T.Accurate c (p a).1 (p a).2 3)
    (L : ℕ) (key : E → Q w) (off : E → ι → ℝ)
    (hk : ∀ a, ∃ e, red w (p a).1 = key e ∧ ‖T.x (p a).1 - off e‖ ≤ L) :
    (Set.range p).ncard ≤ Nat.card E * (2*(L+2)+1) ^ Fintype.card ι *
      9 ^ Fintype.card (Bool × ι) := by
  let y (r : E × (ι → Cell (L+2))) :=
    (T.keys (key r.1) (nearest (off r.1) + fun i => (r.2 i).val)).choose
  let f (s : (E × (ι → Cell (L+2))) × (Bool × ι → Cell 4)) : 𝓞 F × output ι N :=
    (y s.1, residue N (nearest (c.M (T.x (y s.1))) + fun i => (s.2 i).val))
  have hf : Set.range p ⊆ Set.range f := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨e,he,ho⟩ := hk a
    have hn : ‖off e - vec (nearest (T.x (p a).1))‖ ≤ ((L+1 : ℕ) : ℝ) := by
      push_cast
      exact (norm_sub_le_norm_sub_add_norm_sub _ (T.x (p a).1) _).trans
        (add_le_add (by rwa [norm_sub_rev]) ((nearest_error _).trans (by norm_num)))
    obtain ⟨i,hi⟩ := in_cell hn
    obtain ⟨hm,k,hr,hc⟩ := h a
    have hy : y (e,i) = (p a).1 := by
      obtain ⟨h1,h2,h3⟩ := (T.keys (key e) (nearest (off e) + fun j => (i j).val)).choose_spec
      exact T.eq_of_keys h1 hm (h2.trans he.symm) (h3.trans hi.symm)
    obtain ⟨j,hj⟩ := in_cell (L := 3) (k := k) (x := c.M (T.x (p a).1)) (by simpa)
    refine ⟨((e,i),j), Prod.ext hy ?_⟩
    change residue N (nearest (c.M (T.x (y (e,i)))) + fun i => (j i).val) = _
    rw [hy, ← hj, hr]
  refine (Set.ncard_le_ncard hf).trans
    ((Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))).trans ?_)
  simp only [Nat.card_prod, Nat.card_fun, card_cell]
  simp [Nat.card_eq_fintype_card]

/-- Bound constant, depending on the dimension and coordinate cutoff B. -/
def coef (ι : Type) [Fintype ι] (B : ℕ) : ℝ :=
  2 * (2*B+7) ^ Fintype.card ι * 9 ^ Fintype.card (Bool × ι)

lemma coef_pos (ι : Type) [Fintype ι] (B : ℕ) : 0 < coef ι B := by unfold coef; positivity

lemma few_grid (s : Sample F (output ι N)) (hi : Injective s.y)
    (ha : ∀ a, T.Accurate c (s.y a) (s.hash a) 2)
    (B : ℕ) (hx : ∀ a, ‖T.x (s.y a)‖ ≤ (B : ℝ) * N)
    (hc : (T.grid c).amount ≤ 2 * s.amount) :
    s.Few (T.grid c) (coef ι B) := by
  refine ⟨fun _ _ h => hi (congrArg Prod.fst h),
    fun _ _ h => T.letter_injective (congrArg Prod.fst h), ?_⟩
  have h := count T c (fun a : s.A × (T.grid c).A => s.point a.1 - (T.grid c).point a.2)
    (fun a => (ha _).sub (T.accurate_grid c a.2) (by norm_num))
    ((B+1) * N) (id : Q w → Q w) (fun _ => 0) (by
      intro a
      refine ⟨_,rfl,?_⟩
      rw [sub_zero]
      change ‖T.x (s.y a.1 - T.letter a.2)‖ ≤ _
      rw [map_sub, add_mul, one_mul, Nat.cast_add, Nat.cast_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hx _) (T.bound_letter _)))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [card_Q]
  push_cast
  have hl : (T.grid c).amount / 2 ≤ min s.amount (T.grid c).amount :=
    le_min (by linarith) (by linarith [(T.grid c).amount_pos])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (coef_pos _ _).le)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  calc
    _ ≤ w.q * (((2*B+7) * N : ℝ) ^ Fintype.card ι) * 9 ^ Fintype.card (Bool × ι) := by
      gcongr
      linarith
    _ = _ := by rw [coef, amount, mul_pow]; ring

private lemma carry (x y : ZMod N) :
    ∃ b : Bool, ((y-x).val : ℝ) - (y.val - (x.val : ℝ)) = if b then (N : ℝ) else 0 := by
  rcases lt_or_ge ((y-x).val + x.val) N with h|h
  · have e := congrArg (Nat.cast : ℕ → ℝ) (ZMod.val_add_of_lt h)
    rw [sub_add_cancel, Nat.cast_add] at e
    exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩
  have e := congrArg (Nat.cast : ℕ → ℝ) (ZMod.val_add_val_of_le h)
  rw [sub_add_cancel, Nat.cast_add, Nat.cast_add] at e
  exact ⟨true, by simp only [↓reduceIte]; linarith⟩

/-- Subtraction discrepancy pairs have uniformly bounded range. -/
lemma subtract_count :
    (Set.range (fun p : Cells ι w N × Cells ι w N =>
      (T.grid c).point (p.2 - p.1) - ((T.grid c).point p.2 - (T.grid c).point p.1))).ncard ≤
    2 ^ Fintype.card ι * 9 ^ Fintype.card ι * 9 ^ Fintype.card (Bool × ι) := by
  rw [show 2 ^ Fintype.card ι = Nat.card (ι → Bool) by
    simp [Nat.card_fun, Nat.card_eq_fintype_card]]
  let off (e : ι → Bool) (i) : ℝ := if e i then (N : ℝ) else 0
  refine count T c _ (fun p => ?_) 2 (fun _ => 0) off ?_
  · exact (T.accurate_grid c _).sub ((T.accurate_grid c _).sub (T.accurate_grid c _) le_rfl)
      (by norm_num)
  rintro ⟨x,y⟩
  choose e he using fun i => carry (x.2 i) (y.2 i)
  change ∃ a, red w (T.letter (y-x) - (T.letter y - T.letter x)) = 0 ∧
    ‖T.x (T.letter (y-x) - (T.letter y - T.letter x)) - off a‖ ≤ _
  refine ⟨e,by simp [T.red_letter],?_⟩
  have ho : off e = vec (liftVec (y-x).2) - (vec (liftVec y.2) - vec (liftVec x.2)) := by
    funext i; simpa [vec_apply, liftVec, off] using (he i).symm
  rw [ho, ← T.nearest_letter, ← T.nearest_letter, ← T.nearest_letter, map_sub, map_sub,
    sub_sub_sub_comm]
  rw [sub_sub_sub_comm (T.x (T.letter y))]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (nearest_error _)
    ((norm_sub_le _ _).trans (add_le_add (nearest_error _) (nearest_error _)))) (by norm_num))

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
