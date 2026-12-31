module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.FitsEcho
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Arch

/-!
# Short jet evaluation on Laurent columns

We define the matrix, give basic bounds, and pass approximation to jets.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.Layout

open Filter Literal Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p} {E : Subfield (Cp p)} {o v w : Pt P} {b : Pin p}
  {G : Layout (Cp p)} {n N : ℕ}
  {δ L : PosReal}

abbrev block (G : Layout K) (P : Panel p) (L : PosReal) :=
  ((Block.length L).copies P.F.natDegree).copies (G.holes + 1)

/-- The Laurent columns read in a short jet at `w`. -/
@[expose]
def reads (G : Layout K) (δ : PosReal) (b : Pin p) (o : Pt P)
    (L : PosReal) (w : Pt P) : Ink (G.block P L) (jet δ) K :=
  fun l => Matrix.of fun (i : Fin (order δ l)) (j : G.Idx (order L l) P.F.natDegree) =>
    b.jet w o.z (order δ l) (fun y => G.col j y.z y.u) i

theorem degree_pos (o : Pt P) : 0 < P.F.natDegree := by
  by_contra! h
  have he : diffU o o = 0 := by
    simp [diffU, Nat.eq_zero_of_le_zero h, gs]
  have hl := le_diffU o
  rw [he, norm_zero] at hl
  norm_num at hl

theorem rank_pos (o : Pt P) (L : PosReal) : 0 < (G.block P L).rank := by
  have := degree_pos o
  exact mul_pos (by positivity) (mul_pos (by positivity) L.prop)

theorem Descends.stages (d : G.Descends (algField p)) :
    ∀ᶠ E in Literal.stages p, G.Descends E := by
  have hc : ∀ᶠ E in Literal.stages p, ∀ i, G.ctr i ∈ E :=
    eventually_all.mpr (fun i => stages_mem (d.ctr i))
  have hr : ∀ᶠ E in Literal.stages p, ∀ i, G.rad i ∈ E :=
    eventually_all.mpr (fun i => stages_mem (d.rad i))
  filter_upwards [hc, hr, stages_mem d.scale] with E hc hr hs
  exact ⟨hc, hr, hs⟩

theorem Descends.control (d : G.Descends E) (j : G.Idx N P.F.natDegree) :
    Control {w : Pt P | G.Guard w.z} (‖G.scale‖ ^ P.F.natDegree) E
      (fun w => G.col j w.z w.u) where
  bound w hw := by
    refine Ultra.left ?_ ?_
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (Guard.gauge_norm hw _)
    · rw [norm_pow, norm_mul]
      exact (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (norm_nonneg _) w.norm_u) _).trans
        (pow_le_pow_right₀ G.scale_norm j.2.1.isLt.le)
  over w _ hw := by
    refine E.mul_mem (E.pow_mem ?_ _) (E.pow_mem (E.mul_mem d.scale hw.2) _)
    unfold gauge
    split
    · exact E.div_mem (d.rad _) (E.sub_mem hw.1 (d.ctr _))
    · exact E.div_mem (E.sub_mem hw.1 (d.ctr _)) (d.rad _)
  reg {Ω A w} _ h hw := by
    refine A.mul (A.pow ?_ _) (A.pow (A.mul (A.const _) h.2) _)
    by_cases e : j.1 ≠ 0
    · simp only [gauge, ite_eq_left e]
      refine A.div (A.const _) (A.sub h.1 (A.const _)) (G.rad_pos j.1) ?_
      intro x
      simpa only [allows, ite_eq_left e] using hw x j.1
    · simp only [gauge, ite_eq_right e]
      exact A.div (A.sub h.1 (A.const _)) (A.const _) (G.rad_pos j.1) (fun _ => le_rfl)

theorem blue (hf : G.Fine b) (d : G.Descends (algField p))
    (ho : Good o) (hw : Good w) (hg : G.Guard w.z) :
    (G.reads δ b o L w).Blue := by
  filter_upwards [b.fieldOK P, d.stages, stages_over ho, stages_over hw]
    with E hE d ho hw l i j
  exact ((d.control j).jet hf.guard hE ho.1 o.norm_z _ _).over hg hw

theorem pow_order_le_exp {x : ℝ} (hx : 1 ≤ x) (δ : PosReal) (l : ℕ) :
    x ^ order δ l ≤ Real.exp (Real.log x * δ * l) := by
  rw [← Real.exp_log (zero_lt_one.trans_le hx)] -- ease power
  rw [Real.log_exp, ← Real.exp_nat_mul, mul_comm _ (Real.log x), mul_assoc, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg δ.prop.le (by positivity)))
    (Real.log_nonneg hx)

theorem bound (hf : G.Fine b) (d : G.Descends (algField p)) (hg : G.Guard w.z) :
    (G.reads δ b o L w).Bound (Real.log b.R * δ) := by
  intro c hc
  have hs : Filter.Tendsto (fun l : ℕ => Real.exp ((c - Real.log b.R * δ) * l)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hc))
  filter_upwards [hs.eventually (eventually_ge_atTop (‖G.scale‖ ^ P.F.natDegree))]
    with l hl i j
  refine (((d.control j).small hf.guard hg).jet o.norm_z _ _).trans ?_
  have := b.R_pos
  exact (mul_le_mul hl (pow_order_le_exp b.R_ge δ l) (by positivity)
    (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add, ← add_mul, sub_add_cancel])

private theorem jet_error {ι : Type} [Fintype ι] {g : ι → Pt P → K} (c : ι → K)
    {f : Pt P → K} (hf : b.On w f) (hg : ∀ j, b.On w (g j))
    {ε : ℝ} (he : ∀ y, dist y w ≤ ‖b.a‖ → ‖f y - ∑ j, g j y * c j‖ ≤ ε)
    (i : ℕ) :
    ‖(∑ j, b.jet w o.z n (g j) i * c j) - b.jet w o.z n f i‖ ≤ ε * b.R ^ n := by
  let D := diskArena K
  have hm (j) : b.On w (fun y => g j y * c j) := D.mul (hg j) (D.const _)
  have hs : b.On w (fun y => ∑ j, g j y * c j) := D.sum (fun _ _ => hm _)
  have h : b.Small w (fun y => f y - ∑ j, g j y * c j) ε := ⟨D.sub hf hs, he⟩
  suffices b.jet w o.z n (fun y => f y - ∑ j, g j y * c j) i =
      b.jet w o.z n f i - (∑ j, b.jet w o.z n (g j) i * c j) by
    rw [norm_sub_rev, ← this]
    exact h.jet o.norm_z n i
  simp_rw [← Pin.jet_mul_const (hg _)]
  simp only [Pin.jet, Pin.coef_sub hf hs, Pin.coef_sum (fun j _ => hm j),
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- At one truncation index and one column, approximate target reads. -/
@[expose]
def ReadFit (G : Layout K) (E : Subfield K) (δ : PosReal) (b : Pin p) (o : Pt P)
    (L : PosReal) (l : ℕ) (err : ℝ) (target : Pt P → Fin (order δ l) → K) : Prop :=
  ∃ c : (G.block P L).idx l → K, (∀ j, c j ∈ E) ∧ (∀ j, ‖c j‖ ≤ base b ^ order δ l) ∧
    ∀ w : Pt P, G.Guard w.z → ∀ i : Fin (order δ l),
      ‖(∑ j, G.reads δ b o L w l i j * c j) - target w i‖ ≤ err

theorem ReadFit.ofFits (hf : G.Fine b) (d : G.Descends E) {l : ℕ} {ε : ℝ} {f : Pt P → K}
    (h : (G.table P E (order L l)).Fits (base b ^ order δ l) ε f)
    (hr : ∀ w : Pt P, G.Guard w.z → b.On w f)
    {err : ℝ} (he : ε * b.R ^ order δ l ≤ err) :
    G.ReadFit E δ b o L l err (fun w i => b.jet w o.z (order δ l) f i) := by
  obtain ⟨c, hc, hb, h⟩ := h
  exact ⟨c, hc, hb, fun w hw i =>
    (jet_error (o := o) c (hr w hw) (fun j => ((d.control j).small hf.guard hw).reg)
      (fun y hy => h y (hf.guard hw hy)) i).trans he⟩

variable {l : ℕ} {err : ℝ}

theorem filler (hf : G.Fine b) (d : G.Descends E) (ho : Over E o)
    (hN : order δ l ≤ order L l) (k : Fin (order δ l)) :
    G.ReadFit E δ b o L l 0 (fun _ i => Ink.id (S := K) (jet δ) l i k) := by
  have he (w : Pt P) (i : Fin (order δ l)) :
      Ink.id (S := K) (jet δ) l i k =
        b.jet w o.z (order δ l) (fun y => (y.z - o.z) ^ (k : ℕ)) i := by
    change (1 : Matrix (Fin (order δ l)) _ K) i k = _
    rw [Matrix.one_apply, Segue.filler _ _ _ _ _ k.isLt]
    simp [Fin.ext_iff]
  conv => enter [9, w, i]; rw [he w i]
  refine .ofFits hf d (ε := 0) ?_ ?_ (by simp)
  · simpa only [pow_zero, mul_one] using (fits_poly (z := Pt.z (P := P)) (u := Pt.u)
      d ho.1 o.norm_z (k.isLt.trans_le hN) (degree_pos o)).mono
        (one_le_pow₀ (n := order δ l) (base_one b)) le_rfl
  · intro w _
    let D := diskArena K
    exact D.pow (D.sub (b.reg_ball w).1 (D.const _)) _

theorem center (hf : G.Fine b) (d : G.Descends E) (hE : b.FieldOK P E) (ho : Over E o)
    (hN : order δ l ≤ order L l) (k : Fin (order δ l)) (h : 0 ≤ err) :
    G.ReadFit E δ b o L l err (fun w i => Segue.center δ b o w l i k) :=
  ReadFit.ofFits hf d (fits_center d hE ho hN k.rev.isLt)
    (fun w _ => ((Pin.center_control hE ho k.rev.isLt).small
      (fun _ _ _ _ => trivial) (Set.mem_univ w)).reg)
    (by rw [zero_mul]; exact h)

theorem outer (hf : G.Fine b) (d : G.Descends E) (hE : b.FieldOK P E)
    (ho : Over E o) (hv : Over E v)
    {a : G.Axis} (ha : ¬ G.allows a v.z) {s : ℕ} (hN : s + order δ l < order L l)
    (k : Fin (order δ l))
    (h : base b ^ order δ l * ‖G.ratio a v.z‖ ^ s * b.R ^ order δ l ≤ err) :
    G.ReadFit E δ b o L l err (fun w i => Segue.outer δ b o v w l i k) := by
  refine ReadFit.ofFits hf d (fits_outer hf d hE ho hv ha hN k.rev) ?_ h
  intro w hw
  have hd := hf.far (v := v) (fun hg => ha (hg a)) hw
  have hg : Panel.Guard b {y | dist v w ≤ dist y v} := by
    intro x hx y hy
    change dist v w ≤ dist x v at hx
    change dist v w ≤ dist y v
    rw [dist_comm _ v] at hx ⊢
    exact guard_far hd v hx hy
  exact ((Pin.outer_control hE ho hd hv _ _).small hg (dist_comm v w).le).reg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.Layout
