module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Ring

/-!
# Convergence with costs on names
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] [Nontrivial N] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

/-- Can reach grade `b` paying cost at most `ε`. -/
def Close (ε b : ℝ) (X : d.Name w t) : Prop :=
  ∃ u, ∃ c : d.Cost w u ε, Grade (map c.le X) b

variable {b b' ε ε' : ℝ}

omit [Nontrivial N] in
lemma close_of_grade (hb : Grade X b) (h : 0 ≤ ε) : Close ε b X :=
  ⟨_, cost_refl.mono h, by rwa [map_refl]⟩

omit [Nontrivial N] in
lemma Close.mono (hx : Close ε b X) (h : ε ≤ ε') (hb : b' ≤ b) :
    Close ε' b' X := by
  obtain ⟨_, c, g⟩ := hx
  exact ⟨_, c.mono h, g.mono hb⟩

lemma Close.rep (hx : Close ε b X) :
    ∃ u, d.Cost w u ε ∧ ∃ x, X.Rep u x ∧ d.Val u t x b := by
  obtain ⟨_, c, g⟩ := hx
  obtain ⟨_, k, _, hx⟩ := (map c.le X).realize
  exact ⟨_, c.trans_free k, _, hx.2, hx.of_grade g⟩

omit [Nontrivial N] in
lemma Rep.close (hx : X.Rep u x) (c : d.Cost w u ε) (g : d.Val u t x b) :
    Close ε b X :=
  ⟨_, c, (hx.map c.le le_rfl).grade cost_refl g⟩

lemma Close.extend (hx : Close ε b X) (h : w ≤ u) : Close ε b (map h X) := by
  obtain ⟨_, c, _, hx, g⟩ := hx.rep
  obtain ⟨ρ, _, fix, hz, k⟩ := Law.replay c h
  exact (((hx.rename fix).extend hz).map h k.le).close k ((g.rename ρ).extend hz)

lemma Close.at_rep (h : Close ε b X) (hx : X.Rep u x) :
    ∃ v, d.Cost u v ε ∧ d.Val v t x b := by
  obtain ⟨_, c, g⟩ := h.extend hx.le
  rw [map_trans] at g
  exact ⟨_, c, ((hx.extend c.le).map _ le_rfl).of_grade g⟩

lemma grade_of_close (h : ∀ ε : ℝ, 0 < ε → Close ε b X) : Grade X b := by
  obtain ⟨_, c, _, hx⟩ := X.realize
  refine hx.grade c ⟨hx.live, read_reflect hx.live fun ε he => ?_⟩
  obtain ⟨_, k, g⟩ := (h ε he).at_rep hx
  exact ⟨_, k, g.2⟩

omit [Nontrivial N] in
lemma close_trans (c : d.Cost w u ε) (h : Close ε' b (map c.le X)) :
    Close (ε+ε') b X := by
  obtain ⟨_, k, g⟩ := h
  rw [map_trans] at g
  exact ⟨_, cost_trans c k, g⟩

omit [Nontrivial N] in
lemma close_of_free (c : d.Free w u) (h : Close ε b (map c.le X)) : Close ε b X := by
  simpa using close_trans c h

lemma Close.both (hx : Close ε b X) (hy : Close ε' b' Y) :
    ∃ u, ∃ c : d.Cost w u (ε+ε'), Grade (map c.le X) b ∧ Grade (map c.le Y) b' := by
  obtain ⟨_, c, gx⟩ := hx
  obtain ⟨_, k, gy⟩ := hy.extend c.le
  rw [map_trans] at gy
  exact ⟨_, cost_trans c k, map_trans c.le k.le X ▸ map_grade k.le gx, gy⟩

lemma Close.neg (hx : Close ε b X) : Close ε b (-X) := by
  obtain ⟨_, c, g⟩ := hx
  exact ⟨_, c, by rwa [map_neg, grade_neg]⟩

lemma Close.symm (h : Close ε b (X-Y)) : Close ε b (Y-X) := by
  rw [← neg_sub]; exact h.neg

lemma Close.add (hx : Close ε b X) (hy : Close ε' b Y) : Close (ε+ε') b (X+Y) := by
  obtain ⟨_, c, gx, gy⟩ := hx.both hy
  exact ⟨_, c, by rw [map_add]; exact gx.add gy⟩

lemma Close.sub (hx : Close ε b X) (hy : Close ε' b Y) : Close (ε+ε') b (X-Y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Close.trans {Z} (h : Close ε b (X-Y)) (k : Close ε' b (Y-Z)) :
    Close (ε+ε') b (X-Z) := by
  rw [← sub_add_sub_cancel X Y Z]; exact h.add k

lemma Close.trans_half {Z} (h : Close (ε/2) b (X-Y)) (k : Close (ε/2) b (Y-Z)) :
    Close ε b (X-Z) := by
  simpa using h.trans k

/-- Convergence at low cost. -/
def Limits (f : ℕ → d.Name w t) (X : d.Name w t) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ b, ∀ᶠ n in atTop, Close ε b (f n - X)

variable {f g : ℕ → d.Name w t}

lemma limits_const (X : d.Name w t) : Limits (fun _ => X) X := by
  intro ε he b
  refine Eventually.of_forall fun _ => close_of_grade ?_ he.le
  rw [sub_self]; exact grade_zero

lemma Limits.unique (hx : Limits f X) (hy : Limits f Y) : X = Y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_grade
  intro b
  apply grade_of_close
  intro ε he
  obtain ⟨_, gx, gy⟩ := ((hx _ (half_pos he) b).and (hy _ (half_pos he) b)).exists
  exact gx.symm.trans_half gy

omit [Nontrivial N] in
lemma Limits.congr (hx : Limits f X) (h : ∀ᶠ n in atTop, f n = g n) : Limits g X :=
  fun ε he b => (h.and (hx ε he b)).mono fun _ hn => hn.1 ▸ hn.2

lemma Limits.eq (hx : Limits f X) (hy : Limits g Y) (h : ∀ᶠ n in atTop, f n = g n) :
    X = Y :=
  (hx.congr h).unique hy

lemma Limits.extend (hx : Limits f X) (h : w ≤ u) :
    Limits (fun n => map h (f n)) (map h X) := by
  intro ε he b
  filter_upwards [hx ε he b] with n hn
  rw [← map_sub]
  exact hn.extend h

omit [Nontrivial N] in
lemma limits_of_free (c : d.Free w u)
    (hx : Limits (fun n => map c.le (f n)) (map c.le X)) : Limits f X := by
  intro ε he b
  filter_upwards [hx ε he b] with n hn
  apply close_of_free c
  rwa [map_sub]

lemma Limits.grade (hx : Limits f X) (h : ∀ᶠ n in atTop, Grade (f n) b) : Grade X b := by
  apply grade_of_close
  intro ε he
  obtain ⟨_, h₁, h₂⟩ := (h.and (hx ε he b)).exists
  simpa using (close_of_grade h₁ le_rfl).sub h₂

lemma Limits.add (hx : Limits f X) (hy : Limits g Y) :
    Limits (fun n => f n + g n) (X+Y) := by
  intro ε he b
  filter_upwards [hx _ (half_pos he) b, hy _ (half_pos he) b] with n hx hy
  rw [add_sub_add_comm]
  simpa using hx.add hy

lemma Limits.neg (hx : Limits f X) : Limits (fun n => -f n) (-X) := by
  intro ε he b
  filter_upwards [hx ε he b] with n hx
  simpa [sub_eq_add_neg, add_comm] using hx.neg

lemma Limits.sub (hx : Limits f X) (hy : Limits g Y) :
    Limits (fun n => f n - g n) (X-Y) := by
  simp only [sub_eq_add_neg]; exact hx.add hy.neg

lemma Limits.mul (hx : Limits f X) (hy : Limits g Y) :
    Limits (fun n => f n * g n) (X*Y) := by
  obtain ⟨r, gx⟩ := exists_grade X
  obtain ⟨s, gy⟩ := exists_grade Y
  intro ε he b
  filter_upwards [hx _ (half_pos he) (max (b-s) r), hy _ (half_pos he) (b-r)] with n hx hy
  obtain ⟨_, c, hx, hy⟩ := hx.both hy
  refine ⟨_, c.mono (by rw [add_halves]), ?_⟩
  rw [show f n * g n - X*Y = (f n - X)*Y + f n * (g n - Y) by ring, map_add, map_mul, map_mul]
  apply Grade.add
  · simpa using (hx.mono (le_max_left ..)).mul (map_grade c.le gy)
  · have g : Grade (map c.le (f n)) r := by
      simpa using (hx.mono (le_max_right ..)).add (map_grade c.le gx)
    simpa using g.mul hy

lemma Limits.smul (hx : Limits f X) (r : Cp p) :
    Limits (fun n => r • f n) (r • X) := by
  simp only [Algebra.smul_def]
  exact (limits_const _).mul hx

/-! ## Completeness for bounded sequences -/

def CostCauchy (f : ℕ → d.Name w t) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ b, ∀ᶠ i in atTop, ∀ j ≥ i, Close ε b (f i - f j)

lemma Limits.cauchy (hx : Limits f X) : CostCauchy f := by
  intro ε he b
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hx _ (half_pos he) b)
  filter_upwards [eventually_ge_atTop k] with i hi j hj
  exact (hk i hi).trans_half (hk j (hi.trans hj)).symm

lemma rename_close {ρ} (fix : d.Fixes ρ w) (h : w ≤ u) (hx : d.Live u t x)
    (hc : Close ε b (map h X - val u t x)) :
    Close ε b (map (fix.le h) X - val _ _ (d.renameZ ρ x)) := by
  obtain ⟨_, c, _, hz, g⟩ := hc.rep
  have hy := hz.add ((rep_val hx).extend c.le)
  rw [sub_add_cancel] at hy
  have hy' := (hy.2.rename fix).map (fix.le h) (Law.rename_le ρ c.le)
  have hx' := (rep_val (hx.rename ρ)).extend (Law.rename_le ρ c.le)
  apply (hy'.sub hx').close (Law.rename_cost ρ c)
  rw [map_add, add_sub_cancel_right]
  exact g.rename ρ

lemma exists_limit_of_free (c : d.Free w u) (hx : d.Live u t x)
    (h : Limits (fun i => map c.le (f i)) (val u t x)) :
    ∃ X, Limits f X := by
  have proto : Proto w t (fun v y =>
      ∃ k : w ≤ v, d.Live v t y ∧ Limits (fun i => map k (f i)) (val v t y)) := {
    valid := by rintro _ _ ⟨k, hy, _⟩; exact ⟨k, hy⟩
    extend := by
      rintro _ _ _ ⟨k, hy, h⟩ le
      exact ⟨k.trans le, hy.extend le,
        by simpa only [map_trans, map_val le hy] using h.extend le⟩
    rename := by
      rintro _ _ _ ⟨k, hy, h⟩ fix
      exact ⟨fix.le k, hy.rename _, fun ε he b =>
        (h ε he b).mono fun _ => rename_close fix k hy⟩
    realize := ⟨_, c, _, c.le, hx, h⟩
    unique := by
      rintro _ _ _ ⟨_, hy, h⟩ ⟨_, hz, k⟩
      exact (val_eq_iff hy hz).mp (h.unique k)
  }
  refine ⟨proto.name, limits_of_free c ?_⟩
  rw [(proto.rep ⟨c.le, hx, h⟩).map_eq]
  exact h

omit [Nontrivial N] in
lemma realize_seq (f : ℕ → d.Name w t) :
    ∃ u, d.Free w u ∧ ∀ i, ∃ x, (f i).Rep u x := by
  have h (i) (u : Set.Ici w) :
      ∃ v : Set.Ici w, d.Free u v ∧ ∃ x, (f i).Rep v x := by
    obtain ⟨_, c, _, hx⟩ := (map u.property (f i)).realize
    exact ⟨⟨_, hx.2.le⟩, c, _, hx.2⟩
  choose next cost rep using h
  let g : ℕ → Set.Ici w := Nat.rec ⟨w, le_rfl⟩ next
  obtain ⟨_, hg⟩ := Law.chain_free (fun i => (g i).val) (fun i => cost i (g i))
  refine ⟨_, hg 0, fun i => ?_⟩
  obtain ⟨_, hx⟩ := rep i (g i)
  exact ⟨_, hx.extend (hg (i+1)).le⟩

lemma CostCauchy.exists_limit (hc : CostCauchy f)
    (hb : ∀ᶠ i in atTop, Grade (f i) b) :
    ∃ X, Limits f X := by
  -- Extract milestones for the diagonal obligations.
  let e (i : ℕ) : ℝ := 1 / (i+1)
  obtain ⟨φ, mono, fast⟩ := extraction_forall_of_eventually fun i =>
    hb.and (hc (e i) (by unfold e; positivity) i)
  obtain ⟨u, c, h⟩ := realize_seq f
  choose x hx using h
  have g (i) := (hx (φ i)).of_grade (fast i).1
  obtain ⟨z, hz, diag⟩ := Law.diagonal _ b g (fun i => i) e fun i j le =>
    ((fast i).2 (φ j) (mono.monotone le)).symm.at_rep ((hx _).sub (hx _))
  apply exists_limit_of_free c hz.1
  intro ε he r
  have small : ∀ᶠ i in atTop, e i < ε / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos he))
  obtain ⟨i, hi, hr⟩ := (small.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r))).exists
  obtain ⟨_, k, g⟩ := diag i
  have goal := (((rep_val hz.1).sub ((hx (φ i)).map c.le le_rfl)).extend k.le).close k g
  filter_upwards [eventually_ge_atTop (φ i)] with j hj
  have step := ((fast i).2 j hj).extend c.le
  rw [map_sub] at step
  exact (step.symm.mono hi.le hr).trans_half (goal.symm.mono hi.le hr)

instance : CompleteSpace (d.Name w t) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have h (b) : ∀ᶠ i in atTop, ∀ j ≥ i, Grade (f i - f j) b := by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hf _ (Real.exp_pos (-b))
    filter_upwards [eventually_ge_atTop k] with i hi j hij
    rw [Grade, ← dist_eq_norm]
    exact (hk i hi j (hi.trans hij)).le
  have hc : CostCauchy f := fun _ he b =>
    (h b).mono fun _ hi _ hij => close_of_grade (hi _ hij) he.le
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  have hb (i) : Grade (f i) (-C) := by
    rw [Grade, neg_neg]
    exact (hC _ ⟨i, rfl⟩).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  obtain ⟨X, hx⟩ := hc.exists_limit (Eventually.of_forall hb)
  refine ⟨X, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨b, hb⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds he)).exists
  filter_upwards [h b] with i hi
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (((limits_const (f i)).sub hx).grade
    ((eventually_ge_atTop i).mono hi)) hb

omit [Nontrivial N] in
/-- Closeness transfers if grade does at every world. -/
lemma Close.transfer (hx : Close ε b X)
    (h : ∀ (u) (k : w ≤ u), Grade (map k X) b → Grade (map k Y) b) :
    Close ε b Y :=
  let ⟨_, c, g⟩ := hx; ⟨_, c, h _ _ g⟩

omit [Nontrivial N] in
lemma Limits.transfer (hx : Limits f X)
    (h : ∀ i u (k : w ≤ u) b,
      Grade (map k (f i) - map k X) b → Grade (map k (g i) - map k Y) b) :
    Limits g Y := by
  intro ε he b
  filter_upwards [hx ε he b] with i hi
  apply hi.transfer
  simpa only [map_sub] using fun u k => h i u k b

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
