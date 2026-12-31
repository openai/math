module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Glass
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stencil.Collapse

/-!
# External chamber brackets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section
open scoped ENNReal

variable {D : DivSys} {F : Fam D} {E : Type} [CompleteLattice E] [Ranked E]

open Set

namespace Glass

variable (g : Glass F E) (S : Stencil E)

/-- Join of chamber restrictions. -/
def bracket (x : S.I → F) := row (fun i => x i ⊓ g.inc (S.pin i)) univ

variable {S}

lemma le (x : S.I → F) (i) : x i ⊓ g.inc (S.pin i) ≤ g.bracket S x :=
  le_row (fun i => x i ⊓ g.inc (S.pin i)) (mem_univ i)

lemma bracket_mono {x y : S.I → F} (h : ∀ i, x i ≤ y i) :
    g.bracket S x ≤ g.bracket S y :=
  row_le fun i _ => (inf_le_inf (h i) le_rfl).trans (g.le y i)

lemma cut_bracket (p) (x : S.I → F) :
    F.cut p (g.bracket S x) = g.bracket S (fun i => F.cut p (x i)) := by
  simp only [bracket, row,map_iSup,map_inf,g.cut]

lemma null {x y : S.I → F} (j : Gap F) (h : ∀ i, j (x i) (y i) = 0) :
    j (g.bracket S x) (g.bracket S y) = 0 := by
  suffices k : ∀ s : Set S.I,
      j (row (fun i => x i ⊓ g.inc (S.pin i)) s) (g.bracket S y) = 0 from k univ
  intro s
  induction s, toFinite s using Set.Finite.induction_on with
  | empty => simp
  | @insert i s _ _ ih =>
    rw [row_insert, Gap.sup_zero]
    exact ⟨nonpos_iff_eq_zero.mp (((j.anti_right (g.le y i)).trans
      (j.inf_diag_le ..)).trans_eq (h i)), ih⟩

lemma stripes {x : F} (h : Quiet x) (s : Set S.I) :
    x ⊓ g.inc (row S.pin s) = row (fun i => x ⊓ g.inc (S.pin i)) s := by
  induction s, toFinite s using Set.Finite.induction_on with
  | empty => simp
  | @insert i s _ _ ih => rw [row_insert, row_insert,g.union h,ih]

lemma flat (S : Stencil E) {x : F} (h : Quiet x) : g.bracket S (fun _ => x) = x := by
  rw [bracket, ← g.stripes h, S.full, map_top, inf_top_eq]

lemma collapse {T : Stencil E} (c : S.Collapse T) {x : T.I → F}
    (m : Antitone x) (q : ∀ i, Quiet (x i)) :
    g.bracket S (fun i => x (c.cell i)) = g.bracket T x := by
  refine le_antisymm (row_le fun i _ => (inf_le_inf le_rfl
    (g.mono (c.le_pin i))).trans (g.le x (c.cell i))) (row_le fun i _ => ?_)
  rw [← c.pin,g.stripes (q _)]
  exact row_le fun k hk =>
    (inf_le_inf (m (show c.cell k ≤ i from hk)) le_rfl).trans (g.le (fun i => x (c.cell i)) k)


private lemma row_base (x : S.I → F) (s) :
    row (fun i => x i ⊓ g.inc (S.pin i)) s ≤ g.inc (row S.pin s) :=
  row_le fun _ h => inf_le_right.trans (g.mono (le_row _ h))

private lemma splice (j : Gap F) {X Y x y : F} (a : Y ≤ X) (b : y ≤ x)
    (k : X ⊓ y ≤ Y) :
    j (x ⊔ X) (y ⊔ Y) = j x ((x ⊓ X) ⊔ y) + j X Y := by
  rw [← j.add (sup_le_sup b le_rfl) (sup_le_sup le_rfl a)]
  congr 1
  · rw [j.trim_sup _ le_sup_right, inf_sup_assoc_of_le _ b, j.inf, sup_comm y]
  · rw [sup_comm y X, j.trim_sup _ le_sup_left, ← j.inf, ← inf_sup_assoc_of_le _ a,
      sup_of_le_right k]

private lemma prev_lo {x : S.I → F} (m : Antitone x) {s : Set S.I} {i}
    (lt : Iio i ⊆ s) (q : Quiet (x i)) :
    x i ⊓ g.inc (S.prev i) ≤ row (fun i => x i ⊓ g.inc (S.pin i)) s := by
  rw [g.stripes q]
  exact row_le fun k hk => (inf_le_inf (m (mem_Iio.mp hk).le) le_rfl).trans
    (le_row (fun i => x i ⊓ g.inc (S.pin i)) (lt hk))

private lemma prev_hi (x : S.I → F) (z : F) {s : Set S.I} (hs : IsLowerSet s)
    {i} (hi : i ∉ s) (lt : Iio i ⊆ s) :
    (z ⊓ g.inc (S.pin i)) ⊓ row (fun i => x i ⊓ g.inc (S.pin i)) s ≤
      z ⊓ g.inc (S.prev i) := by
  rw [inf_assoc, ← S.meet_edge hs hi lt, map_inf]
  exact inf_le_inf le_rfl (inf_le_inf le_rfl (g.row_base ..))

local notation "ofR" => ENNReal.ofReal

private lemma term (j : Gap F) {x y : F} (l : y ≤ x) {c : ℝ} (cp : 0 ≤ c)
    (z : rk (⊥ : E) = 0)
    (loss : ∀ u, j (x ⊓ g.inc u) (y ⊓ g.inc u) = ofR (rk u * c))
    {a b : E} {w} (ab : a ≤ b) (r : rk b = w + rk a) :
    j (x ⊓ g.inc b) ((x ⊓ g.inc a) ⊔ (y ⊓ g.inc b)) = ofR (w * c) := by
  have wn : 0 ≤ w := nonneg_of_le_add_left (r ▸ rk_mono ab)
  have wa : 0 ≤ rk a := z ▸ rk_mono bot_le
  have e := loss b
  rw [r,add_mul, ENNReal.ofReal_add (mul_nonneg wn cp) (mul_nonneg wa cp),
    ← j.add (sup_le (inf_le_inf le_rfl (g.mono ab)) (inf_le_inf l le_rfl))
      le_sup_right, j.sup, ← j.inf (x ⊓ _) (y ⊓ _),
    inf_inf_inf_comm, inf_of_le_right l, inf_of_le_left (g.mono ab), loss] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp e

/-- If chamberwise cost scales across all coefficient prefixes, then the
nested bracket cost is its weighted sum. -/
theorem charge (j : Gap F) {x y : S.I → F}
    (m : Antitone x) (n : Antitone y)
    (u : ∀ i, Quiet (x i)) (v : ∀ i, Quiet (y i)) (l : ∀ i, y i ≤ x i)
    (c : S.I → ℝ) (cp : ∀ i, 0 ≤ c i)
    (loss : ∀ i a, j (x i ⊓ g.inc a) (y i ⊓ g.inc a) = ofR (rk a * c i)) :
    j (g.bracket S x) (g.bracket S y) = ofR (S.avg c) := by
  let X i := x i ⊓ g.inc (S.pin i)
  let Y i := y i ⊓ g.inc (S.pin i)
  let w i := ofR (S.wt i * c i)
  let P (s : Set S.I) := j (row X s) (row Y s) = ∑ i, s.indicator w i
  suffices t : P univ by
    rw [Stencil.avg, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (S.nonneg i) (cp i))]
    simpa only [P, indicator_univ, X,Y,w,bracket] using t
  refine lower_induction (P := P) (by simp [P]) (fun i s hs hi lt ih => ?_) isLowerSet_univ
  have le (k) : Y k ≤ X k := inf_le_inf (l _) le_rfl
  have a : row Y s ≤ row X s := row_le fun k h => (le k).trans (le_row X h)
  have b : row X s ⊓ Y i ≤ row Y s := by
    rw [inf_comm]
    exact (g.prev_hi x (y i) hs hi lt).trans (g.prev_lo n lt (v i))
  have e : X i ⊓ row X s = x i ⊓ g.inc (S.prev i) :=
    le_antisymm (g.prev_hi x (x i) hs hi lt)
      (le_inf (inf_le_inf le_rfl (g.mono (S.prev_le i))) (g.prev_lo m lt (u i)))
  unfold P at ih ⊢
  rw [row_insert,row_insert,tally_insert hi,splice j a (le i) b, e, ih]
  exact congrArg (· + _) (g.term j (l i) (cp i) S.zero (loss i) (S.prev_le i) (S.rk_pin i))

end Glass

end OAI.NumberTheory.Langlands.BlochKato.Sheets
