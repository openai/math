module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.Layout.Reads

/-!
# Replacement by Laurent readings

Paper 1, `mixed:sections`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.Layout

open Filter Literal Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p} {E : Subfield (Cp p)} {o v : Pt P} {b : Pin p}
  {G : Layout (Cp p)}

private theorem stageImage_mono {E F : IntermediateField ℚ_[p] (QpBar p)} (h : E ≤ F) :
    stageImage E ≤ stageImage F := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

private theorem stages_le_again : ∀ᶠ E in stages p, ∀ᶠ F in stages p, E ≤ F := by
  simp only [stages, OC.stages, eventually_map]
  refine .of_forall fun s => ?_
  filter_upwards [eventually_ge_atTop s] with t h
  apply stageImage_mono
  exact IntermediateField.adjoin.mono _ _ _ h

private theorem eventually_order (δ : PosReal) (t : ℕ) :
    ∀ᶠ L : PosReal in atTop, ∀ l, 0 < l → t*l + order δ l < order L l := by
  filter_upwards [eventually_ge_atTop
    (⟨t + (δ : ℝ) + 1, by have := δ.prop; positivity⟩ : PosReal)] with L h l hl
  change t + (δ : ℝ) + 1 ≤ (L : ℝ) at h
  apply Nat.le_floor
  push_cast
  have hn : (order δ l : ℝ) ≤ δ * l :=
    Nat.floor_le (mul_nonneg δ.prop.le (by positivity))
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans hl')]

private theorem eventually_outer (hf : G.Fine b) (d : G.Descends E) (hE : b.FieldOK P E)
    (ho : Over E o) (hv : Over E v) (hg : ¬ G.Guard v.z) (δ : PosReal) (c : ℝ) :
    ∀ᶠ L : PosReal in atTop, ∀ l, 0 < l → ∀ k : Fin (order δ l),
      G.ReadFit E δ b o L l (Real.exp (c*l)) (fun w i => Segue.outer δ b o v w l i k) := by
  obtain ⟨a, ha⟩ := not_forall.mp hg
  let C := base b * b.R
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (base_one b) b.R_ge
  let D := c - Real.log C * δ
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (Real.exp_pos D) (ratio_lt ha)
  filter_upwards [eventually_order δ t] with L hN l hl k
  apply outer hf d hE ho hv ha (hN l hl) k
  rw [mul_right_comm, ← mul_pow, pow_mul]
  refine (mul_le_mul (pow_order_le_exp hC δ l)
    (pow_le_pow_left₀ (by positivity) ht.le l) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  dsimp [D]
  ring

variable {m : ℕ} {pole : Fin m → Pt P}

private theorem ready (hf : G.Fine b) (d : G.Descends E) (hE : b.FieldOK P E)
    (ho : Over E o) (hpole : ∀ i, Over E (pole i)) (hg : ∀ i, ¬ G.Guard (pole i).z)
    (δ : PosReal) (c : ℝ) :
    ∀ᶠ L : PosReal in atTop, ∀ (l : ℕ) (j : (Segue.block δ m).idx l),
      G.ReadFit E δ b o L l (if j.1 = 0 then 0 else Real.exp (c*l))
        (fun w i => readings δ b o pole w l i j) := by
  filter_upwards [eventually_order δ 0,
    eventually_all.mpr (fun i => eventually_outer hf d hE ho (hpole i) (hg i) δ c)]
    with L hn h l
  rintro ⟨i,k⟩
  change Fin (order δ l) at k
  have hl : 0 < l := Nat.pos_of_ne_zero (by
    rintro rfl
    simpa [order] using k.isLt)
  have hN : order δ l ≤ order L l := by simpa using (hn l hl).le
  simp only [readings, Matrix.of_apply]
  refine Fin.cases ?_ (Fin.cases ?_ ?_) i
  · simpa [entries] using filler hf d ho hN k
  · simpa only [entries, ite_eq_right (Fin.succ_ne_zero _), Fin.cases_succ, Fin.cases_zero] using
      center hf d hE ho hN k (Real.exp_nonneg (c*l))
  · intro j
    simpa [entries] using h j l hl k

/-- The coefficient matrix can even be chosen with cost bounded by a
constant (depending only on the pin) times `δ`. -/
theorem can (hf : G.Fine b) (d : G.Descends (algField p))
    (ho : Good o) (hpole : ∀ i, Good (pole i)) (hg : ∀ i, ¬ G.Guard (pole i).z)
    (δ : PosReal) (c : ℝ) :
    ∀ᶠ L in atTop, ∃ M : Ink (Segue.block δ m) (G.block P L) K,
      M.Blue ∧ M.Bound (Real.log (base b) * δ) ∧
      ∀ w : Pt P, G.Guard w.z →
        (M.seq (G.reads δ b o L w) - readings δ b o pole w).Bound c ∧
          Fills (M.seq (G.reads δ b o L w)) := by
  obtain ⟨E, le, dE, hE, hoE, hpE⟩ := (stages_le_again.and (d.stages.and
    ((b.fieldOK P).and ((stages_over ho).and
      (eventually_all.mpr (fun i => stages_over (hpole i))))))).exists
  filter_upwards [ready hf dE hE hoE hpE hg δ c] with L h
  unfold ReadFit at h
  choose C hE' hB h using h
  let M : Ink (Segue.block δ m) (G.block P L) K :=
    fun l => Matrix.of (fun i j => C l j i)
  refine ⟨M, ?_, ?_, fun w hw => ⟨?_, ?_⟩⟩
  · filter_upwards [le] with F hF l i j
    exact hF (hE' l j i)
  · exact Ink.Bound.of_eventually (.of_forall (fun l i j =>
      (hB l j i).trans (pow_order_le_exp (base_one b) δ l)))
  · refine Ink.Bound.of_eventually (.of_forall (fun l i j => ?_))
    rw [Pi.sub_apply, Matrix.sub_apply, Ink.seq, Matrix.mul_apply]
    refine (h l j w hw i).trans ?_
    split
    · exact Real.exp_nonneg _
    · exact le_rfl
  · intro l i j
    rw [← readings_fills b o pole w, Ink.seq, Matrix.mul_apply]
    refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    simpa only [M, Matrix.of_apply, ↓reduceIte] using h l (0,j) w hw i

/-- On the layout, for all sufficiently long Laurent truncations (length
parameter `L`), Laurent short jet readings can replace the echo readings
at requested precision `c`. -/
theorem replaces (hf : G.Fine b) (d : G.Descends (algField p))
    (ho : Good o) (hpole : ∀ i, Good (pole i)) (hg : ∀ i, ¬ G.Guard (pole i).z)
    {points : Set (Pt P)} (h : ∀ w ∈ points, Good w ∧ G.Guard w.z)
    (δ : PosReal) (c : ℝ) :
    ∀ᶠ L in atTop, Replaces b o pole points c (G.reads δ b o L) := by
  filter_upwards [can hf d ho hpole hg δ c] with L hL
  obtain ⟨M, hM, hB, hr⟩ := hL
  exact ⟨rank_pos o L, fun w hw => blue hf d ho (h w hw).1 (h w hw).2,
    ⟨_, fun w hw => bound hf d (h w hw).2⟩,
    M, hM, ⟨_, hB⟩, fun w hw => hr w (h w hw).2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.Layout
