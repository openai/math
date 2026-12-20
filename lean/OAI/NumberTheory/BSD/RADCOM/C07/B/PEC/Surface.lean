module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.LegalAPI
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Fraction
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracSlice
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.C07.A.CellAnalysis
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-!
# Separate affinity on the diagonal

The rank formulas (rectangle and event) are affine in each
coordinate once legal. For events we slice at the one pair affected
by varying that coordinate; the integral over the physical cap sees
a constant integrand on the added interval.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint
open HMat Cones Filter MeasureTheory

/-- Unit-step midpoint identity (all we need of separate affinity). -/
def Separate (s : Finset ℕ) (p : HMat ℕ → Prop) (f : HMat ℕ → ℝ) : Prop :=
  ∀ ⦃A i⦄, A ∈ Pen.dpSet s p → i ∈ s →
    f A + f (A + diagId {i} + diagId {i}) = 2 * f (A + diagId {i})

variable {Λ : Type*} {y z : Finset ℕ} {B : Box}

theorem axis_mem {j} (hj : j ∈ y.disjSum z) : sumAxis j ∈ y ∪ z := by
  cases j
  · exact Finset.mem_union_left _ (by simpa using hj)
  · exact Finset.mem_union_right _ (by simpa using hj)

theorem axis_inj (hd : Disjoint y z) : Set.InjOn sumAxis (y.disjSum z) := by
  rintro (i|i) hi (j|j) hj (hij : i = j)
  all_goals subst j; simp at hi hj ⊢
  · exact Finset.disjoint_left.mp hd hi hj
  · exact Finset.disjoint_left.mp hd hj hi


/-! ## Large legal widths -/

private theorem rat_gt (r : ℝ) : ∀ᶠ q : ℚ in atTop, r < q := by
  obtain ⟨q, hq⟩ := exists_rat_gt r
  filter_upwards [eventually_ge_atTop q] with x hx
  exact hq.trans_le (by exact_mod_cast hx)

variable {m : Pairing Λ} {e : Event} {r : Rect Λ}

theorem rect_nonempty (hr : r.Valid B (y.disjSum z)) :
    (Pen.dpSet (y ∪ z) r.Legal).Nonempty := by
  have h : ∀ᶠ q : ℚ in atTop, r.Legal (q • diagId (y ∪ z)) := by
    unfold Rect.Legal
    rw [eventually_all_finset]
    intro j hj
    simpa [diagonal_rat_smul, diagonal_diagId, axis_mem (hr.axes hj)]
      using (rat_gt (r.d j))
  obtain ⟨q, hq, h⟩ := ((eventually_gt_atTop 0).and h).exists
  exact ⟨_, (DP.diagId _).rat_smul hq, h⟩

theorem event_nonempty (hp : m.Valid y z) (he : e.Valid B m.s) :
    (Pen.dpSet (y ∪ z) (e.Legal B m)).Nonempty := by
  have h : ∀ᶠ q : ℚ in atTop, e.Legal B m (q • diagId (y ∪ z)) := by
    unfold Event.Legal
    rw [e.finite_vars.eventually_all]
    rintro (t|_) hv
    case box => exact Eventually.of_forall fun _ => trivial
    have ht : t.Valid B m.s := he _ hv
    obtain ⟨u, _, hu⟩ := (show IsCompact B.cc from isCompact_Icc).exists_isMaxOn
      (Set.nonempty_Icc.mpr B.lo_lt_hi.le) ht.price.level.continuousOn
    filter_upwards [eventually_gt_atTop 0, rat_gt (t.price.level u / cap 1 1 B.lo)] with q hq h
    intro j hj x hx
    rw [diagonal_rat_smul, diagonal_diagId, ite_eq_left (hp.union.left (ht.sub hj)),
      diagonal_rat_smul, diagonal_diagId, ite_eq_left (hp.union.right _ (ht.sub hj)), cap_mul]
    exact lt_of_le_of_lt (hu hx) <| lt_of_lt_of_le
      ((div_lt_iff₀ (cap_pos one_pos one_pos B.lo)).mp h)
      (mul_le_mul_of_nonneg_left (cap_mono one_pos one_pos le_rfl le_rfl hx.1) (by positivity))
  obtain ⟨q, hq, h⟩ := ((eventually_gt_atTop 0).and h).exists
  exact ⟨_, (DP.diagId _).rat_smul hq, h⟩

/-! ## Rectangles -/

private theorem later {s : Finset ℕ} {p} (o : Pen.PDOpen s p)
    {A i} (ha : A ∈ Pen.dpSet s p) (hi : i ∈ s) :
    A + diagId {i} ∈ Pen.dpSet s p := by
  simpa using o.grid.step ha hi zero_le_one

private theorem prod_inc {i} {s : Finset ℕ} (hi : i ∉ s) (A : HMat ℕ) :
    ∏ j ∈ s, (A + diagId {i}).diagonal j = ∏ j ∈ s, A.diagonal j :=
  Finset.prod_congr rfl fun _ hj => by simp [diagonal_diagId, ne_of_mem_of_not_mem hj hi]

private theorem prod_mid (s : Finset ℕ) (A : HMat ℕ) (i) :
    let f (X : HMat ℕ) := ∏ j ∈ s, X.diagonal j
    f A + f (A + diagId {i} + diagId {i}) = 2 * f (A + diagId {i}) := by
  dsimp only
  by_cases hi : i ∈ s
  · rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi,
      ← Finset.mul_prod_erase _ _ hi]
    simp_rw [prod_inc (s.notMem_erase i)]
    simp only [diagonal_add]
    ring
  · rw [prod_inc hi, prod_inc hi, two_mul]

theorem separate_rect {f} (c : ℝ)
    (hd : Disjoint y z) (hr : r.Valid B (y.disjSum z))
    (eval : ∀ ⦃A : HMat ℕ⦄, A.DP (y ∪ z) →
      f A = (c * ∏ j ∈ y ∪ z, A.diagonal j) * r.b.mass *
        ∏ j ∈ r.axes, min (r.d j) (A.diagonal (sumAxis j)) / A.diagonal (sumAxis j)) :
    Separate (y ∪ z) r.Legal f := by
  let s := r.axes.image sumAxis
  have sub : s ⊆ y ∪ z := by
    intro j hj
    obtain ⟨_, hm, rfl⟩ := Finset.mem_image.mp hj
    exact axis_mem (hr.axes hm)
  have eq {A} (h : A ∈ Pen.dpSet (y ∪ z) r.Legal) :
      f A = (c * r.b.mass * ∏ j ∈ r.axes, r.d j) *
        ∏ j ∈ (y ∪ z) \ s, A.diagonal j := by
    have prod : ∏ j ∈ s, A.diagonal j = ∏ j ∈ r.axes, A.diagonal (sumAxis j) :=
      Finset.prod_image ((axis_inj hd).mono hr.axes)
    have ne : ∏ j ∈ s, A.diagonal j ≠ 0 :=
      (Finset.prod_pos fun j hj => h.1.pos (sub hj)).ne'
    rw [eval h.1, Finset.prod_div_distrib, ← prod, ← Finset.prod_sdiff sub]
    rw [Finset.prod_congr rfl (g := r.d) (fun j hj => min_eq_left (h.2 j hj).le)]
    field_simp
  intro A i ha hi
  have o := r.pdOpen_legal (y ∪ z)
  have hb := later o ha hi
  rw [eq ha, eq hb, eq (later o hb hi), ← mul_add, prod_mid, mul_left_comm]

/-! ## Slicing in one pair -/

private theorem slice_high (he : e.Valid B m.s)
    {x : ℝ × ℝ} (hx : x ∈ B.cell.closed)
    {h : ℕ → ℝ} (hp : ∀ j ∈ m.s, 0 < h j)
    {i} (high : ∀ t : Test, .cone t ∈ e.vars → i ∈ t.s → t.price.level x.1 < h i)
    {r : ℝ} (hr : h i ≤ r) :
    (e.slice i (fun _ => r)).share h x = (e.slice i (fun _ => h i)).share h x := by
  refine le_antisymm (Event.share_slice_anti hr) ?_
  apply Event.share_le
  intro u hu
  rw [Event.holds_slice, Event.holds_slice]
  apply PosExpr.interpret_mono
  rintro (t|_) ht
  · -- The test wasn't using this pair, or already failed.
    rw [Atom.holds_cone, Atom.holds_cone]
    unfold Test.Holds
    by_cases hi : i ∈ t.s
    · intro hin
      have hv := Atom.valid_cone.mp (he _ ht)
      have low := Finset.single_le_sum
        (f := fun j => if j = i then h i else u j * h j) (s := t.s)
        (fun j hj => by
          split
          · exact (hp i (hv.sub hi)).le
          · exact (mul_pos (hu j).1 (hp j (hv.sub hj))).le)
        hi
      rw [ite_eq_left rfl] at low
      exact False.elim ((high t ht hi).not_ge (low.trans (hin.trans (sub_le_self _
        (mul_nonneg ((Real.exp_pos _).le.trans (hv.price.le _ hx.1)) hx.2.1)))))
    · rw [Finset.sum_congr (s₁ := t.s) (g := fun j => if j = i then r else u j * h j)
        (h := rfl) (fun j hj => by simp [ne_of_mem_of_not_mem hj hi])]
      exact id
  · exact id

/-- Change in event fraction due to changing one cap. -/
private theorem share_change (he : e.Valid B m.s)
    {x : ℝ × ℝ} (hx : x ∈ B.cell.closed)
    {h : ℕ → ℝ} (hp : ∀ j ∈ m.s, 0 < h j)
    {i} (hi : i ∈ m.s)
    (high : ∀ t : Test, .cone t ∈ e.vars → i ∈ t.s → t.price.level x.1 < h i) :
    ∃ a b, ∀ k : ℕ → ℝ, h i ≤ k i → (∀ j ∈ m.s, j ≠ i → k j = h j) →
      e.share k x = a * (k i)⁻¹ + b := by
  let g (r : ℝ) := (e.slice i (fun _ => r)).share h x
  refine ⟨h i * e.share h x - h i * g (h i), g (h i), ?_⟩
  intro k hk heq
  have same (r : ℝ) : (e.slice i (fun _ => r)).share k x = g r :=
    (he.slice i continuous_const).share_congr fun _ hj =>
      heq _ (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  have hk' := (hp i hi).trans_le hk
  have change :
      k i * e.share k x = h i * e.share h x + (k i - h i) * g (h i) := by
    rw [Event.mul_share hk'.le, Event.mul_share (hp i hi).le]
    simp_rw [same]
    have disj : Disjoint (Set.Ioc 0 (h i)) (Set.Ioc (h i) (k i)) :=
      Set.disjoint_left.mpr fun _ l r => r.1.not_ge l.2
    have hint {a b} : IntegrableOn g (Set.Ioc a b) := Event.share_slice_integrable
    rw [← Set.Ioc_union_Ioc_eq_Ioc (hp i hi).le hk,
      setIntegral_union disj measurableSet_Ioc hint hint]
    rw [setIntegral_congr_fun (measurableSet_Ioc (a := h i) (b := k i))
        (g := fun _ => g (h i)) (fun _ hx' => slice_high he hx hp high hx'.1.le),
      setIntegral_const, Real.volume_real_Ioc_of_le hk, smul_eq_mul]
  field_simp
  linarith only [change]

/-! ## Events -/

abbrev ceiling (m : Pairing Λ) (A : HMat ℕ) (j : ℕ) :=
  cap (A.diagonal j) (A.diagonal (m.j j))

variable (hd : Disjoint y z) (hp : m.Valid y z) (he : e.Valid B m.s)
include hd hp he

private theorem line {A : HMat ℕ} (ha : A ∈ Pen.dpSet (y ∪ z) (e.Legal B m))
    (i) {x : ℝ × ℝ} (hx : x ∈ B.cell.closed) :
    ∃ a b, ∀ D : HMat ℕ, A.diagonal ≤ D.diagonal →
      (∀ j, j ≠ i → D.diagonal j = A.diagonal j) →
      D.diagonal i * e.frac (ceiling m D) x = D.diagonal i * a + b := by
  have disj (j) (hj : j ∈ m.s) (k) (hk : k ∈ m.s) : j ≠ m.j k :=
    Finset.disjoint_iff_ne.mp hd _ (hp.left hj) _ (hp.right _ hk)
  have hpa j (hj : j ∈ m.s) := ha.1.pos (hp.union.left hj)
  have hpb j (hj : j ∈ m.s) := ha.1.pos (hp.union.right _ hj)
  by_cases hit : ∃ j ∈ m.s, i = j ∨ i = m.j j
  case neg =>
    refine ⟨e.frac (ceiling m A) x, 0, fun D _ hD => ?_⟩
    rw [add_zero]
    have eq : e.frac (ceiling m D) x = e.frac (ceiling m A) x := by
      apply he.frac_congr
      intro j hj
      push Not at hit
      unfold ceiling
      rw [hD _ (hit j hj).1.symm, hD _ (hit j hj).2.symm]
    rw [eq]
  obtain ⟨j, hj, h⟩ := hit
  obtain ⟨a, b, hab⟩ := share_change he hx
    (h := fun k => ceiling m A k x.1)
    (fun k hk => cap_pos (hpa k hk) (hpb k hk) _) hj
    (fun t ht ht' => (show t.Legal .. from ha.2 _ ht) j ht' _ hx.1)
  have eq (D : HMat ℕ) (hl : A.diagonal ≤ D.diagonal)
      (hD : ∀ k, k ≠ i → D.diagonal k = A.diagonal k) :
      e.frac (ceiling m D) x =
      a * ((Real.exp x.1 * D.diagonal j)⁻¹ + (D.diagonal (m.j j))⁻¹) + b := by
    rw [← cap_inv ((hpa j hj).trans_le (hl _)) ((hpb j hj).trans_le (hl _))]
    refine hab _ (cap_mono (hpa j hj) (hpb j hj) (hl _) (hl _) le_rfl) ?_
    intro k hk ne
    have nj : k ≠ i ∧ m.j k ≠ i := by
      rcases h with rfl|rfl
      · exact ⟨ne,(disj _ hj _ hk).symm⟩
      · exact ⟨disj _ hk _ hj, fun he => ne (hp.inj hk hj he)⟩
    unfold ceiling
    rw [hD _ nj.1, hD _ nj.2]
  have haj := hpa j hj
  have haj' := hpb j hj
  have ne := disj j hj j hj
  rcases h with h|h <;> subst i
  · refine ⟨a * (A.diagonal (m.j j))⁻¹ + b, a * (Real.exp x.1)⁻¹, fun D hl hD => ?_⟩
    rw [eq D hl hD, hD _ ne.symm]
    have := haj.trans_le (hl _)
    field_simp
    ring
  · refine ⟨a * (Real.exp x.1 * A.diagonal j)⁻¹ + b, a, fun D hl hD => ?_⟩
    rw [eq D hl hD, hD _ ne]
    have := haj'.trans_le (hl _)
    field_simp
    ring

private theorem point {A : HMat ℕ} (ha : A ∈ Pen.dpSet (y ∪ z) (e.Legal B m))
    {i} (hi : i ∈ y ∪ z) {x : ℝ × ℝ} (hx : x ∈ B.cell.closed) (c : ℝ) :
    let f (D : HMat ℕ) :=
      (c * ∏ j ∈ y ∪ z, D.diagonal j) * e.frac (ceiling m D) x
    f A + f (A + diagId {i} + diagId {i}) = 2 * f (A + diagId {i}) := by
  dsimp only
  obtain ⟨a,b,hab⟩ := line hd hp he ha i hx
  have expn (D : HMat ℕ) (hl : A ≤ D)
      (hn : ∀ j, j ≠ i → D.diagonal j = A.diagonal j) :
      (c * ∏ j ∈ y ∪ z, D.diagonal j) * e.frac (ceiling m D) x =
      (c * ∏ j ∈ (y ∪ z).erase i, D.diagonal j) * (D.diagonal i * a + b) := by
    rw [← hab D (diagonal_mono hl) hn, ← Finset.prod_erase_mul _ _ hi]
    ring
  have hl : A ≤ A + diagId {i} := le_add_of_nonneg_right (diagId_nonneg _)
  rw [expn A le_rfl (fun _ _ => rfl), expn _ hl (by
      intro j hj; simp [diagonal_diagId, hj]),
    expn _ (hl.trans (le_add_of_nonneg_right (diagId_nonneg _))) (by
      intro j hj; simp [diagonal_diagId, hj])]
  simp_rw [prod_inc ((y ∪ z).notMem_erase i)]
  simp only [diagonal_add]
  ring

theorem separate_event {f} (c : ℝ)
    (eval : ∀ ⦃A : HMat ℕ⦄, A.DP (y ∪ z) →
      f A = (c * ∏ j ∈ y ∪ z, A.diagonal j) * B.cell.integral (e.frac (ceiling m A))) :
    Separate (y ∪ z) (e.Legal B m) f := by
  intro A i ha hi
  let g (D : HMat ℕ) (x : ℝ × ℝ) :=
    (c * ∏ j ∈ y ∪ z, D.diagonal j) * e.frac (ceiling m D) x
  have hint {D : HMat ℕ} (h : D.DP (y ∪ z)) : IntegrableOn (g D) B.cell.half :=
    (he.integrableOn_frac (fun j hj =>
      (continuous_cap (h.pos (hp.union.left hj)) (h.pos (hp.union.right _ hj))).measurable)
      (B.cell.measure_half_lt_top volume)).const_mul _
  have eq {D : HMat ℕ} (h : D.DP (y ∪ z)) : f D = ∫ x in B.cell.half, g D x :=
    (eval h).trans (integral_const_mul ..).symm
  have o := he.pdOpen_legal hp.union
  have hb := later o ha hi
  have hc := later o hb hi
  rw [eq ha.1, eq hb.1, eq hc.1, ← integral_add (hint ha.1) (hint hc.1),
    ← integral_const_mul]
  exact B.cell.integral_congr (fun _ hx => point hd hp he ha hi hx c)

end OAI.NumberTheory.BSD.RADCOM.VMark.Paint
