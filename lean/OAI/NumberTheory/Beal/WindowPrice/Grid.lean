module

public import OAI.NumberTheory.Beal.WindowPrice.Solo
public import OAI.NumberTheory.Beal.WindowPrice.Factors

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Filter Topology Sensor Cone OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {D : Type} {n : ℕ}

abbrev WindowProtocol (D : Type) (n : ℕ) := D → Fin (n+1)

abbrev Fiber (n : ℕ) (i : D) := WindowProtocol {i' : D // i' ≠ i} n

variable [DecidableEq D]

def line (i : D) : Fin (n+1) × Fiber n i ≃ WindowProtocol D n :=
  (Equiv.piSplitAt i (fun _ => Fin (n+1))).symm

private lemma coord (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    line i (j, f) i = j := by simp [line]

private lemma other (i : D) (f : Fiber n i) (j : Fin (n+1)) (k : {k : D // k ≠ i}) :
    line i (j, f) k = f k := by simp [line, k.property]

variable [Fintype D]

def gridOffset (s : WindowProtocol D n) : ℝ :=
  ((n + 1 : ℕ) : ℝ) + 1 + ∑ i : D, (((n + 1 : ℕ) : ℝ) - (s i).val)

omit [DecidableEq D] in
lemma lt_gridOffset (s : WindowProtocol D n) : ((n + 1 : ℕ) : ℝ) < gridOffset s :=
  lt_add_of_lt_of_nonneg (lt_add_one _) (Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr (Nat.cast_le.mpr (s i).isLt.le))

lemma gridOffset_line (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    gridOffset (line i (j, f)) = gridOffset (line i (0, f)) - j.val := by
  unfold gridOffset
  conv_lhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [coord, other, Fin.val_zero, Nat.cast_zero]
  ring

variable {K : Type} [Field K] {X : Type} {A : Env X}
  (P : Mux K A Unit D 1) (g : Factor)

def ratioProd (s : WindowProtocol D n) : Factor :=
  ⟨∏ i, ratio (P.base i) ^ (s i).val, Finset.prod_pos fun _ _ => pow_pos (ratio_pos _) _⟩

/-- Scale of solo on sheet s. -/
def factor (s : WindowProtocol D n) : Factor :=
  g * P.ratioProd s

private lemma factor_line (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    (P.factor g (line i (j, f))).val =
      (P.factor g (line i (0, f))).val * ratio (P.base i) ^ j.val := by
  simp only [factor, Positive.val_mul, ratioProd]
  conv_lhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [coord, other, Fin.val_zero, pow_zero, one_mul]
  ring

/-- Dilated solo (also stretches bands inversely). -/
def stretch : Mux K A Unit D 1 :=
  P.scale g.val g.val⁻¹ (inv_pos.mpr g.property)

/-- Multiplex the entire grid. -/
def grid (n : ℕ) : Mux K A (WindowProtocol D n) (Σ i : D, Fiber n i) (n+1) where
  off := gridOffset
  off_pos s := lt_trans (by positivity) (lt_gridOffset s)
  tap s := (P.stretch (P.factor g s)).tap ()
  win F := P.win F.1
  base F := (P.stretch (P.factor g (line F.1 (0, F.2)))).base F.1
  start F := gridOffset (line F.1 (0, F.2))
  start_gt F := lt_gridOffset _
  page F j := line F.1 (j, F.2)
  page_off F j := gridOffset_line ..
  top F j := (P.stretch (P.factor g (line F.1 (j, F.2)))).top F.1 0

private lemma band_grid (F : Σ i : D, Fiber n i) (j : Fin (n+1)) :
    (P.grid g n).band F j =
      (P.stretch (P.factor g (line F.1 (j, F.2)))).base F.1 := by
  ext <;> simp [band, bandAt, grid, stretch, factor_line _ _ _ _ j, mul_assoc]

variable [NumberField K] [Finite X]

lemma cost_grid [Nonempty X] {v : FinPlace K} {κ} (L : ScaledModel v κ) (δ : D → ℝ) (n : ℕ) :
    (P.grid g n).cost L (fun F => δ F.1) =
      ∑ s : WindowProtocol D n, (P.stretch (P.factor g s)).cost L δ := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [solo_cost]
  congr 2
  rw [solo_read, read]
  refine congrArg (_ ⊔ ·) (le_antisymm (Finset.sup_le fun F _ =>
    Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_))
  · split
    · next e =>
        subst s
        unfold slot
        rw [band_grid]
        refine Finset.le_sup_of_le (Finset.mem_univ F.1) ?_
        exact le_rfl
    · exact bot_le
  · obtain ⟨⟨j,f⟩, rfl⟩ := (line i).surjective s
    refine (Finset.le_sup_of_le (Finset.mem_univ ⟨i,f⟩)
      (Finset.le_sup_of_le (Finset.mem_univ j) ?_))
    rw [ite_eq_left (by rfl), slot, band_grid]
    exact le_rfl

/-- Fee per scaled sheet for the grid with n+1 slots, after division
by that sheet's scale factor. -/
def gridFee (n : ℕ) : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms) /
    ∑ j : Fin (n+1), ratio (P.base i) ^ j.val

lemma fee_grid (n : ℕ) :
    (P.grid g n).fee =
      (∑ s : WindowProtocol D n, (P.factor g s).val) * P.gridFee n := by
  rw [fee, Fintype.sum_sigma, gridFee, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (line i).sum_comp (fun s => (P.factor g s).val), Fintype.sum_prod_type_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have eq :=
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => P.factor_line g i f j
  have pos : 0 < ∑ j : Fin (n+1), ratio (P.base i) ^ j.val :=
    Finset.sum_pos (fun _ _ => pow_pos (ratio_pos _) _) Finset.univ_nonempty
  rw [eq, ← Finset.mul_sum, mul_assoc, mul_div_cancel₀ _ pos.ne']
  simp [grid, stretch, weight, div_eq_mul_inv]
  ring

omit [DecidableEq D] in
lemma Match.limit_gridFee [Nonempty X] {t : Test K A} (hm : P.Match t) :
    Tendsto (P.gridFee) atTop (𝓝 t.fee) := by
  rw [← hm.fee]
  refine tendsto_finsetSum _ fun i _ => ?_
  let q := ratio (P.base i)
  have lim : Tendsto (fun n : ℕ => ∑ j : Fin (n+1), q ^ j.val) atTop
      (𝓝 (1-q)⁻¹) := by
    simp only [Fin.sum_univ_eq_sum_range (fun j => q^j)]
    exact (hasSum_geometric_of_lt_one (ratio_pos _).le
      (ratio_lt _)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have width : (P.base i).width = (1-q) / (P.base i).lo := by
    rw [Band.width, sub_div, show q = _ / _ from rfl,
      div_right_comm (P.base i).lo, div_self (P.base i).pos.ne']
  rw [show (Cmd.win (P.win i) (P.base i)).fee =
      P.weight i * (psi q + (P.win i).rms) / (1-q)⁻¹ by
        simp only [Cmd.fee, width, weight, div_inv_eq_mul, q, ratio]; ring]
  exact tendsto_const_nhds.div lim
    (inv_ne_zero (sub_pos.mpr (ratio_lt _)).ne')

end OAI.NumberTheory.Beal.WindowPrice.Mux
