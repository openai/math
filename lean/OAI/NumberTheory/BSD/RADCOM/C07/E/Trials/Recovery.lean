module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Access

/-!
# Simultaneous phase recovery

On two cells with related expressions including matched sub-bands
and arbitrarily late matched trials:

* The log-frequency is readable from the lattice of matched events.
* For a common width and shifted thresholds, the limiting success
  rate is a simultaneous observable.
* Send the width to infinity, with threshold scaling accordingly.
  This reads all phase coordinates.
-/

open MeasureTheory Set Filter
open scoped Topology symmDiff Quaternion RealInnerProductSpace
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Decode

variable {C D' : Sheet} [C.Length] [D'.Length]

structure Couple (C D' : Sheet) [C.Length] [D'.Length] where
  c : Cell C
  d' : Cell D'
  R : Expr → Expr → Prop
  l : ℝ
  u : ℝ
  left : c.Good
  right : d'.Good
  matched : c.Match d' R l u

namespace Couple

open Sum

variable (p : Couple C D')

def μ : Measure (Ω ⊕ Ω) := p.c.μ.map inl + p.d'.μ.map inr

instance : IsFiniteMeasure p.μ := by
  have := p.left.finite
  have := p.right.finite
  unfold μ
  infer_instance

lemma embL : MeasurableEmbedding (@inl Ω Ω) :=
  ⟨inl_injective, measurable_inl, fun _ => MeasurableSet.inl_image⟩

lemma embR : MeasurableEmbedding (@inr Ω Ω) :=
  ⟨inr_injective, measurable_inr, fun _ => MeasurableSet.inr_image⟩

lemma ae {P : Ω ⊕ Ω → Prop} : (∀ᵐ ω ∂p.μ, P ω) ↔
    (∀ᵐ ω ∂p.c.μ, P (inl ω)) ∧ (∀ᵐ ω ∂p.d'.μ, P (inr ω)) := by
  rw [μ, ae_add_measure_iff, embL.ae_map_iff, embR.ae_map_iff]

def seed : Set (MeasuredSets p.μ) :=
  {X | ∃ e f, p.R e f ∧ event e = inl ⁻¹' X.1 ∧ event f = inr ⁻¹' X.1}

lemma seeds : Seeds p.seed where
  bot := ⟨.bot, .bot, p.matched.bot, rfl, rfl⟩
  top := ⟨.top, .top, p.matched.top, rfl, rfl⟩
  union_mem := by
    rintro _ _ ⟨_, _, h, l, r⟩ ⟨_, _, h', l', r'⟩
    exact ⟨_, _, p.matched.sup h h', congrArg₂ (· ∪ ·) l l', congrArg₂ (· ∪ ·) r r'⟩
  inter_mem := by
    rintro _ _ ⟨_, _, h, l, r⟩ ⟨_, _, h', l', r'⟩
    exact ⟨_, _, p.matched.inf h h', congrArg₂ (· ∩ ·) l l', congrArg₂ (· ∩ ·) r r'⟩

def joint (e f : Expr) : Set (Ω ⊕ Ω) :=
  Sum.elim (event e) (event f)

lemma access {e f} (h : p.R e f) : Reach p.seed (joint e f) :=
  reach_mem ⟨joint e f, measurableSet_sum_iff.mpr
    ⟨measurableSet_event e, measurableSet_event f⟩⟩ ⟨e, f, h, rfl, rfl⟩

/-- Reachability gives simultaneous approximation. -/
lemma project {X} (hx : Reach p.seed X) :
    ∃ e f : ℕ → Expr, (∀ n, p.R (e n) (f n)) ∧
      Tendsto (fun n => p.c.token (e n)) atTop (𝓝 ⟨inl ⁻¹' X, measurable_inl hx.meas⟩) ∧
      Tendsto (fun n => p.d'.token (f n)) atTop (𝓝 ⟨inr ⁻¹' X, measurable_inr hx.meas⟩) := by
  obtain ⟨x,hx,xt⟩ := mem_closure_iff_seq_limit.mp hx.mem
  choose e f h ef ff using hx
  refine ⟨e, f, h, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at xt
  change Tendsto (fun n => p.μ ((x n).1 ∆ X)) _ _ at xt
  simp_rw [μ, Measure.add_apply, embL.map_apply, embR.map_apply,
    preimage_symmDiff, ← ef, ← ff] at xt
  rw [tendsto_iff_edist_tendsto_0, tendsto_iff_edist_tendsto_0]
  constructor <;> apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds xt (fun _ => zero_le)
  · exact fun _ => le_self_add
  · exact fun _ => le_add_self

def coord := Sum.elim p.c.model.coord p.d'.model.coord
def g := Sum.elim p.c.model.g p.d'.model.g
def freq (ω) := (p.coord ω).1

lemma coord_meas : Measurable p.coord :=
  p.left.laws.coord_law.measurable.sumElim p.right.laws.coord_law.measurable

lemma g_meas : Measurable p.g :=
  p.left.laws.measurable_g.sumElim p.right.laws.measurable_g

lemma freq_ae : ∀ᵐ ω ∂p.μ, p.freq ω ∈ p.c.box.carrier :=
  p.ae.mpr ⟨p.left.laws.in_rect.mono fun _ h => h.1,
    p.right.laws.in_rect.mono fun _ h => Ioo_subset_Ioo p.matched.band.1 p.matched.band.2 h.1⟩

lemma clockBand {c : Cell C} (hc : c.Good) {I : Band} (hi : I ≤ c.box.band) :
    ∀ᵐ ω ∂c.μ, ω ∈ event (clock (c.box.withBand I)) ↔ (c.model.coord ω).1 ∈ I.carrier := by
  filter_upwards [hc.laws.in_rect, hc.laws.coord_ae (c.box.withBand_le hi)] with ω hm he
  exact he.to_iff.symm.trans (and_iff_left hm.2)

lemma reachBand {I : Band} (hi : I ≤ p.c.box.band) :
    Reach p.seed (p.freq ⁻¹' I.carrier) := by
  have m := measurableSet_Ioo (a := I.lo) (b := I.hi) |>.preimage p.coord_meas.fst
  by_cases h : I.Disj p.d'.box.band
  · refine (p.access (p.matched.disj hi h)).congr_mem m (p.ae.mpr ⟨clockBand p.left hi, ?_⟩)
    filter_upwards [p.right.laws.in_rect] with ω hm
    exact iff_of_false (fun h => h) (disjoint_right.mp h.carrier hm.1)
  · refine (p.access (p.matched.subband hi h)).congr_mem m (p.ae.mpr ⟨clockBand p.left hi, ?_⟩)
    filter_upwards [p.right.laws.in_rect,
      clockBand p.right (Band.inter_le_right h)] with ω hm he
    rw [Band.carrier_inter] at he
    exact he.trans (and_iff_left hm.1)

lemma reachIoo {a b} (ha : p.c.box.lo ≤ a) (hb : b ≤ p.c.box.hi) :
    Reach p.seed (p.freq ⁻¹' Ioo a b) := by
  by_cases h : a < b
  · exact p.reachBand (I := ⟨a,b,h,(sub_le_sub hb ha).trans p.c.box.small⟩) ⟨ha,hb⟩
  · rw [Ioo_eq_empty h]
    exact p.seeds.empty

lemma freq_fields : Measurable[p.seeds.fields] p.freq := by
  have m : Measurable p.freq := p.coord_meas.fst
  apply p.seeds.sees_both
  · intro t
    refine (p.reachIoo (le_max_left _ t) le_rfl).congr_mem
      (measurableSet_lt measurable_const m) ?_
    filter_upwards [p.freq_ae] with ω hm
    simp [hm.1, hm.2]
  · intro t
    refine (p.reachIoo le_rfl (min_le_left _ (-t))).congr_mem
      (measurableSet_lt measurable_const m.neg) ?_
    filter_upwards [p.freq_ae] with ω hm
    simp [hm.1, hm.2]
    constructor <;> intro <;> linarith

def thresh (e : ℝ) : Ω ⊕ Ω → ℝ := Sum.elim (fun _ => e) (fun _ => e+p.u)

def pred (w : Width) (e) (i s) (ω) :=
  prediction w (p.thresh e ω) p.l i s (p.coord ω) (p.g ω)

section
-- Hide the explicit formulas during unification.

attribute [local irreducible] Width.A d

lemma pred_meas (w : Width) (e) (i s) : Measurable (p.pred w e i s) := by
  have c : Continuous (fun x : ℝ × (ℝ × ℝ) × ℍ => prediction w x.1 p.l i s x.2.1 x.2.2) := by
    unfold prediction
    fun_prop
  have m : Measurable (p.thresh e) := measurable_const.sumElim measurable_const
  exact c.measurable.comp (m.prodMk (p.coord_meas.prodMk p.g_meas))

lemma pairs (P : ℕ → ℕ → Prop) (h : ∀ k, ∃ a ≥ k, ∃ b ≥ k, P a b) :
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧ ∀ n, P (a n) (b n) := by
  choose a ha b hb g using h
  let f : ℕ → ℕ := Nat.rec 0 (fun _ i => max (a i) (b i) + 1)
  exact ⟨a ∘ f, b ∘ f,
    strictMono_nat_of_lt_succ fun n => lt_of_lt_of_le
      (Nat.lt_succ_of_le (le_max_left ..)) (ha (f (n+1))),
    strictMono_nat_of_lt_succ fun n => lt_of_lt_of_le
      (Nat.lt_succ_of_le (le_max_right ..)) (hb (f (n+1))),
    fun _ => g _⟩

lemma seen_pred {w : Width} {e} (hc : w.Legal p.c.box e p.l)
    (hd : w.Legal p.d'.box (e+p.u) p.l) (i s) :
    Seen p.seed (p.pred w e i s) := by
  obtain ⟨a,b,ha,hb,g⟩ := pairs _ (p.matched.successes w)
  let x k : Trial := ⟨a k,e,p.l⟩
  let y k : Trial := ⟨b k,e+p.u,p.l⟩
  have hx k : p.c.Legal (x k) := by simpa only [Cell.Legal, x, (g k).1] using hc
  have hy k : p.d'.Legal (y k) := by simpa only [Cell.Legal, y, (g k).2.1] using hd
  let A k := joint (success (x k) i s) (success (y k) i s)
  let F k := (A k).indicator (fun _ => (1 : ℝ))
  apply p.seeds.seen_limit (F := fun n ω => av n (fun k => F k ω)) _ (p.pred_meas ..)
  · rw [p.ae]
    exact ⟨ae_limit p.left p.left.laws x hx ha.injective (fun k => (g k).1)
        tendsto_const_nhds tendsto_const_nhds i s,
      ae_limit p.right p.right.laws y hy hb.injective (fun k => (g k).2.1)
        tendsto_const_nhds tendsto_const_nhds i s⟩
  · intro n
    have v k : Seen p.seed (F k) :=
      p.seeds.seen_indicator (p.access ((g k).2.2 e (hx k) (hy k) i s))
    exact p.seeds.seen_mul (p.seeds.seen_sum _ v) (by positivity)

end

def slope (t : ℝ) := δ^2 / 4 * Real.sqrt (Real.exp t) / Real.exp t

def read (t a : ℝ) :=
  (2 + 4*δ + δ^2) / 8 * (1 + Real.exp t) / Real.exp t + slope t * a

lemma mono_read (t) : StrictMono (read t) := by
  have h : 0 < slope t := by have := δ_pos; unfold slope; positivity
  intro _ _ ha
  unfold read
  gcongr

lemma diag_formula (n e l i s x g) :
    prediction (.diag n) e l i s x g =
      (max (e - l*x.2) 0 / ((n:ℝ)+1)^2) * read x.1 ⟪ray i s, g⟫ := by
  rw [prediction, Width.A, Width.b, Width.diag_a, Width.diag_c, Width.diag_y, Width.diag_z,
    d, D, read, slope]
  field_simp
  ring

lemma diag_limit {k : ℝ} (hk : 0 < k) (i s ω) :
    Tendsto (fun n : ℕ => p.pred (.diag n) (k*((n:ℝ)+1)^2) i s ω)
      atTop (𝓝 (k * read (p.freq ω) ⟪ray i s, p.g ω⟫)) := by
  let u := p.thresh 0 ω - p.l * (p.coord ω).2
  have eq e : p.thresh e ω - p.l * (p.coord ω).2 = e + u := by
    cases ω <;> simp [u, thresh] <;> ring
  simp_rw [pred, diag_formula, eq]
  apply Tendsto.mul _ tendsto_const_nhds
  have h := (tendsto_const_nhds (x := k)).add
    (tendsto_const_nhds (x := u) |>.div_atTop Width.tendsto_diag)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [(Width.tendsto_diag.const_mul_atTop hk).eventually
    (eventually_ge_atTop (-u))] with n hn
  rw [max_eq_left (by linarith), add_div, mul_div_cancel_right₀ _ (by positivity)]

lemma read_meas : Measurable (Function.uncurry read) := by
  unfold Function.uncurry read slope
  fun_prop

lemma seen_ray (i s) : Seen p.seed (fun ω => ⟪ray i s, p.g ω⟫) := by
  obtain ⟨k,kpos,kmax⟩ := exists_between (show (0:ℝ) < min (p.c.box.nuLo / 8) (1/8) by positivity)
  obtain ⟨kc,k1⟩ := lt_min_iff.mp kmax
  have h : Seen p.seed (fun ω => k * read (p.freq ω) ⟪ray i s, p.g ω⟫) := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((Width.eventually_diag_legal_shift p.matched.slope kpos kc k1 0).and
        (Width.eventually_diag_legal_shift p.matched.slope kpos kc k1 p.u))
    simp only [add_zero] at hn
    apply p.seeds.seen_limit (F := fun j =>
      p.pred (.diag (j+n)) (k*(((j+n : ℕ):ℝ)+1)^2) i s)
    · intro j
      obtain ⟨a,b⟩ := hn (j+n) (Nat.le_add_left ..)
      exact p.seen_pred a (b.mono p.matched.band b.nonneg le_rfl) i s
    · exact measurable_const.mul (read_meas.comp (p.coord_meas.fst.prodMk
        ((continuous_const.inner continuous_id).measurable.comp p.g_meas)))
    · exact .of_forall fun ω => (p.diag_limit kpos i s ω).comp (tendsto_add_atTop_nat _)
  intro t
  have m : Measurable[p.seeds.fields] (fun ω => k * read (p.freq ω) t) :=
    measurable_const.mul (read_meas.comp (p.freq_fields.prodMk measurable_const))
  convert p.seeds.seen_lt h m using 1
  ext ω
  simp only [mem_ofPred, mul_lt_mul_iff_right₀ kpos, (mono_read _).lt_iff_lt]

lemma g_fields : Measurable[p.seeds.fields] p.g := by
  have meas i : Measurable[p.seeds.fields] (fun ω => ⟪axis i, p.g ω⟫) := by
    apply p.seeds.sees_both
    · simpa [ray, sign] using p.seen_ray i true
    · simpa [ray, sign] using p.seen_ray i false
  rw [← show (fun ω => ∑ i, ⟪axis i, p.g ω⟫ • axis i) = p.g from funext fun ω => recompose _]
  exact Finset.measurable_fun_sum _ fun _ _ => (meas _).smul measurable_const

lemma recovery {M : Set Zraw} (h : MeasurableSet M) :
    ∃ e f : ℕ → Expr, (∀ n, p.R (e n) (f n)) ∧
      ∃ (hx : p.c.Access (p.c.maskEvent M)) (hy : p.d'.Access (p.d'.maskEvent M)),
        Tendsto (fun n => p.c.token (e n)) atTop (𝓝 ⟨_,hx.meas⟩) ∧
        Tendsto (fun n => p.d'.token (f n)) atTop (𝓝 ⟨_,hy.meas⟩) := by
  obtain ⟨e,f,r,left,right⟩ := p.project (p.freq_fields.prodMk p.g_fields h).1
  exact ⟨e, f, r, ⟨_, mem_closure_of_tendsto left (.of_forall fun _ => mem_range_self _)⟩,
    ⟨_, mem_closure_of_tendsto right (.of_forall fun _ => mem_range_self _)⟩, left, right⟩

end Couple
end OAI.NumberTheory.BSD.RADCOM.Trials.Decode

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Cell

variable {C D' : Sheet} [C.Length] [D'.Length] {c : Cell C} {c' : Cell D'}

public lemma Good.access_mask (hc : c.Good) {M} (h : MeasurableSet M) :
    c.Access (c.maskEvent M) := by
  have m : c.Match c (fun _ _ => True) c.box.nuHi 0 := by
    refine ⟨le_rfl, trivial, trivial, by intros; trivial, by intros; trivial,
      by intros; trivial, by intros; trivial, le_rfl, fun w k => ?_⟩
    obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp (hc.repeat_width w) k
    exact ⟨n,hn,n,hn,hn',hn',by intros; trivial⟩
  obtain ⟨_, _, _, hx, _⟩ := Decode.Couple.recovery ⟨_, _, _, _, _, hc, hc, m⟩ h
  exact hx

public lemma Match.simultaneous [C.Complete] [D'.Complete] {R l u}
    (hm : c.Match c' R l u) (hc : c.Good) (hc' : c'.Good) {M} (h : MeasurableSet M) :
    (c.mask M, c'.mask M) ∈
      closure ((fun p : Expr × Expr => (c.kern p.1, c'.kern p.2)) '' {p | R p.1 p.2}) := by
  obtain ⟨e,f,r,hx,hy,left,right⟩ :=
    Decode.Couple.recovery ⟨_, _, _, _, _, hc, hc', hm⟩ h
  exact mem_closure_of_tendsto
    ((hc.tendsto_kern hx left).prodMk_nhds (hc'.tendsto_kern hy right))
    (.of_forall fun i => ⟨(e i,f i), r i, rfl⟩)

end OAI.NumberTheory.BSD.RADCOM.Trials.Cell
