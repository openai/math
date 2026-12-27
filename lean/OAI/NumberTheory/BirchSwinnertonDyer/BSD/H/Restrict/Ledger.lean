module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Margin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-!
# Lower ledger bound

Control total exceptional mass by a tilt.
Then integrate over the query threshold. See `ledger`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Prob P2 SharedCat ProbabilityTheory MeasureTheory Real Set

set_option maxHeartbeats 30000

variable {ι : Type} [Fintype ι] {r : Round ι}

variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

namespace Stage

variable (s : Stage r)

/-- Integrand of deficit. -/
def lacking (P : ℝ → Y) (z) (g : Score Y) (u : ℝ) :=
  dirDist (P z) ((g.scale s.Δ⁻¹).level u)

lemma lacking_mono (P : ℝ → Y) (z) (g : Score Y) :
    Monotone (s.lacking P z g) := fun _ _ h =>
  dirDist_mono le_rfl (Score.antitone _ h)

variable [CompleteSpace Y] {a t b : ℝ}

private lemma clip (hab : a ≤ b) (p : Y) (g : Score Y) :
    ((g.restrict p ⊔ Score.const a) ⊓ Score.const b).L1 ∧
      (∫ u in a..b, dirDist p (g.level u)) =
        b * size p - ((g.restrict p ⊔ Score.const a) ⊓ Score.const b).trace := by
  let f := (g.restrict p ⊔ Score.const a) ⊓ Score.const b
  have ha : Score.const a ≤ f := le_inf le_sup_right (Score.const_mono hab)
  have hb : f ≤ Score.const b := inf_le_right
  refine ⟨Score.Bounded.l1 ⟨_,_,ha,hb⟩,?_⟩
  have e : (∫ u in a..b, size (f.level u)) = ∫ u in a..b, size (p ⊓ g.level u) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [uIoc_of_le hab] at hu
    simp [f,hu.1.not_ge,hu.2,size_Iic,inf_comm]
  change _ = _ - f.trace
  unfold dirDist
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Antitone.intervalIntegrable (fun _ _ h => size_mono (inf_le_inf_left _ (g.antitone h)))),
    intervalIntegral.integral_const,Score.trace_interval hab ha hb,e,smul_eq_mul,
    show size (⊤ : Iic p) = size p from size_Iic _]
  ring

private lemma cross_gap (hat : a ≤ t) (htb : t ≤ b) (p : Y) (g g' : Score Y) :
    b * size p - crossAt p g g' a t b =
      (∫ u in a..t, dirDist p (g.level u)) + ∫ u in t..b, dirDist p (g'.level u) := by
  rw [crossAt, Score.trace_shift (clip htb p g').1,(clip hat p g).2,(clip htb p g').2,
    show size (⊤ : Iic p) = size p from size_Iic _]
  ring

lemma deficit_eq (hr : r.Ok) (P : ℝ → Y) (z) (g g' : Score Y)
    (hat : a ≤ t) (htb : t ≤ b) :
    s.deficit P g g' a t b z * (exp (-z)*s.advance) =
      (∫ u in a..t, s.lacking P z g u) + ∫ u in t..b, s.lacking P z g' u := by
  rw [deficit,div_mul_cancel₀ _ (mul_pos (exp_pos _) (hr.advance_pos s)).ne',
    cross_gap hat htb]; rfl

lemma deficit_unit_le (hr : r.Ok) (P : ℝ → Y) (z) (g : Score Y) :
    s.deficit P g g 0 0 1 z ≤ size (P z) / (exp (-z)*s.advance) := by
  rw [le_div_iff₀ (mul_pos (exp_pos _) (hr.advance_pos s)),
    deficit_eq s hr P z g g le_rfl zero_le_one,
    intervalIntegral.integral_same,zero_add]
  refine le_trans (intervalIntegral.integral_mono zero_le_one
    (s.lacking_mono P z g).intervalIntegrable intervalIntegrable_const
      (fun _ => dirDist_le_size ..)) (by simp)

/-- Level-wise claims to integral. -/
private lemma deficit_lb (hr : r.Ok) (P : ℝ → Y) (z) (g g' : Score Y)
    (hat : a ≤ t) (htb : t ≤ b)
    {L : Type} [Fintype L] (amt pred : L → ℝ) (err : ℝ)
    (hn : ∀ l, 0 ≤ amt l) (ha : ∀ l, a ≤ pred l)
    (h : ∀ u, (∑ l, (Ioi (pred l)).indicator (fun _ => amt l) u) ≤ s.lacking P z g u + err)
    (h' : ∀ u, (∑ l, (Ioi (pred l)).indicator (fun _ => amt l) u) ≤ s.lacking P z g' u + err) :
    ∑ l, amt l * max 0 (b - pred l) ≤
      s.deficit P g g' a t b z * (exp (-z)*s.advance) + (b-a)*err := by
  let f l := (Ioi (pred l)).indicator (fun _ => amt l)
  have mono l : Monotone (f l) := by
    intro x y xy
    by_cases hx : pred l < x
    · simp [f,hx,hx.trans_le xy]
    · simp [f,hx,indicator_nonneg (fun _ _ => hn l)]
  let claim u := (∑ l, f l u) - err
  have sum_mono : Monotone (fun u => ∑ l, f l u) := fun _ _ xy =>
    Finset.sum_le_sum fun l _ => mono l xy
  have mono' : Monotone claim := fun _ _ xy => sub_le_sub (sum_mono xy) le_rfl
  have e l : (∫ u in a..b, f l u) = amt l * max 0 (b - pred l) := by
    rw [intervalIntegral.integral_of_le (hat.trans htb), setIntegral_indicator measurableSet_Ioi,
      Ioc_inter_Ioi,max_eq_right (ha l),setIntegral_const,volume_real_Ioc,
      smul_eq_mul,mul_comm,max_comm]
  have tot : (∫ u in a..b, claim u) = (∑ l, amt l * max 0 (b-pred l)) - (b-a)*err := by
    unfold claim
    rw [intervalIntegral.integral_sub sum_mono.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_finsetSum (fun l _ => (mono l).intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [e]
  rw [← sub_le_iff_le_add, ← tot,s.deficit_eq hr P z g g' hat htb,
    ← intervalIntegral.integral_add_adjacent_intervals
      (b := t) mono'.intervalIntegrable mono'.intervalIntegrable]
  exact add_le_add
    (intervalIntegral.integral_mono hat mono'.intervalIntegrable
      (s.lacking_mono P z _).intervalIntegrable (fun u => sub_le_iff_le_add.mpr (h u)))
    (intervalIntegral.integral_mono htb mono'.intervalIntegrable
      (s.lacking_mono P z _).intervalIntegrable (fun u => sub_le_iff_le_add.mpr (h' u)))

end Stage

def Stage.penny (s : Stage r) (z : ℝ) := exp (-(s.T^2/2 + z + r.N))

/-- Witness accepted by P up to discounted tiny error. -/
def Stage.Proxy (s : Stage r) (P : ℝ → Y) (f : Score Y) :=
  ∀ {z : ℝ}, |z| ≤ log r.L → dirDist (f.level (s.cut z)) (P z) ≤ s.penny z

namespace Prob.Show

variable {K L : Type} [Fintype K] (d : Show Y K L) (s : Stage r)

structure Pool (P : ℝ → Y) {W : Type} [Fintype W] (w : W → Score Y) : Prop where
  cover : d.Covers w
  count : s.q * (Fintype.card W : ℝ) ≤ r.M * (2 * (r.k:ℝ))^r.D * s.advance
  proxy : ∀ i, s.Proxy P (w i)

/-- Forecast via loan on g, scaled. Allow a margin above the predicted value. -/
def Forecast (g : Score Y) (pred : L → ℝ) : Prop :=
  ∃ (v : L → Take Y K) (B : ℝ), 0 < B ∧ d.Loan (g.scale (√r.W)⁻¹) v ∧
    (∀ l, cvs (v l).law (coord d.port) (coord d.port) ≤ B^2) ∧
    ∀ l, s.T * cvs (v l).law (d.read l) (coord d.port) + (r.N+1)*B ≤ pred l * s.Λ

variable {s d} {P : ℝ → Y} {W : Type} [Fintype W] {w : W → Score Y}

private lemma Pool.buy (p : d.Pool s P w) {z} (hz : |z| ≤ log r.L) :
    ∃ Q : Y,
      (∀ l, (d.witness l).level (s.cut z) ≤ Q) ∧
      dirDist Q (P z) ≤ s.penny z * Fintype.card W := by
  let f i := (w i).level (s.cut z)
  refine ⟨Finset.univ.sup f,fun l => ?_,?_⟩
  · obtain ⟨i,hi⟩ := p.cover l
    rw [←hi]
    exact Finset.le_sup (f := f) (Finset.mem_univ i)
  refine (dirDist_mono le_rfl (Finset.sup_le (s := Finset.univ (α := W)) fun _ _ => le_rfl)).trans ?_
  exact (dirDist_finset_sup_le ..).trans ((Finset.sum_le_sum fun i _ => p.proxy i hz).trans
    (by simp [mul_comm]))

variable [Fintype L] [CompleteSpace Y]


private lemma Forecast.claim (hr : r.Ok) (p : d.Pool s P w) {z} (hz : |z| ≤ log r.L)
    {g : Score Y} {pred : L → ℝ} (h : d.Forecast s g pred) (u : ℝ) :
    (∑ l, (Ioi (pred l)).indicator (fun _ => d.dividend (s.cut z) l) u) ≤
      s.lacking P z g u + r.ε * (exp (-z)*s.advance) := by
  obtain ⟨v,B,hb,hv,hq,hpr⟩ := h
  let A l := {x | s.cut z ≤ d.read l x} ∩ {x | pred l*s.Λ ≤ coord d.port x}
  have tail : (∑ l, (v l).law.real (d.scene l ∩ A l)) ≤ s.penny z * Fintype.card W := by
    rw [Stage.penny]
    refine hv.tail p.cover _
      (fun l => s.T • d.read l + B⁻¹ • coord d.port) ⟨_,_,fun _ => rfl⟩ A
      (fun _ => (measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_le measurable_const (by fun_prop))) ?_
    rintro l x ⟨high,pred⟩
    have a := mul_le_mul_of_nonneg_left high (hr.T_pos s).le
    rw [hr.T_mul_cut] at a
    have b := (hpr l).trans pred
    rw [cg_add]
    simp only [add_apply,smul_apply,cg,Take.avg_zero,map_smul,hv.std,smul_eq_mul]
    field_simp
    linear_combination (2*B^2)*a + (2*B)*b + hq l + sq_nonneg B
  let event l := d.scene l ∩ {x | coord d.port x < u*s.Λ} ∩ {x | s.cut z ≤ d.read l x}
  obtain ⟨Q,high,cheap⟩ := p.buy hz
  calc
    _ ≤ ∑ l, ((v l).law.real (event l) + (v l).law.real (d.scene l ∩ A l)) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [indicator]
      split
      next hu =>
        rw [hv.dividend_eq]
        refine (measureReal_mono ?_).trans (measureReal_union_le ..)
        rintro x ⟨hx,k⟩
        rcases lt_or_ge (coord d.port x) (u*s.Λ) with g|g
        · exact Or.inl ⟨⟨hx,g⟩,k⟩
        · exact Or.inr ⟨hx,k,(mul_le_mul_of_nonneg_right
            (show pred l < u from hu).le (hr.Λ_pos s).le).trans g⟩
      · exact add_nonneg measureReal_nonneg measureReal_nonneg
    _ ≤ (dirDist Q (P z) + s.lacking P z g u) + s.penny z * Fintype.card W := by
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ tail
      have eq : (g.scale s.Δ⁻¹).level u = (g.scale (√r.W)⁻¹).level (u*s.Λ) := by
        rw [Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s)),
          Score.level_scale _ (inv_pos.mpr (sqrt_pos_of_pos hr.W_pos)),
          div_inv_eq_mul,div_inv_eq_mul,Stage.Δ]
        congr 1
        ring
      rw [Stage.lacking,eq]
      exact (hv.debt Q (s.cut z) (u*s.Λ) high).trans (dirDist_triangle ..)
    _ ≤ _ := by
      have eq : 2*s.penny z * Fintype.card W =
          exp (-z) * (2*s.T*exp (-(r.N:ℝ)) * (s.q*Fintype.card W)) := by
        have := hr.T_pos s
        rw [Stage.penny,Stage.q, neg_add, neg_add,exp_add,exp_add]
        field_simp
      have tiny : 2*s.penny z * Fintype.card W ≤ r.ε * (exp (-z)*s.advance) := by
        rw [eq,mul_left_comm r.ε]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have := hr.T_pos s
        have := hr.q_pos s
        refine (mul_le_mul ?_ p.count (by positivity)
          (show 0 ≤ 4*s.T*exp (-(r.N:ℝ)) by positivity)).trans ?_
        · gcongr; norm_num
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hr.pool_margin s) (hr.advance_pos s).le
      linarith only [cheap,tiny]

/-- A lower bound on deficit in terms of leaf dividends. -/
theorem ledger (hr : r.Ok) {z} (hz : |z| ≤ log r.L)
    (p : d.Pool s P w) {g g' : Score Y} {pred : L → ℝ}
    (h : d.Forecast s g pred) (h' : d.Forecast s g' pred)
    {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) (ha : ∀ l, a ≤ pred l) :
    ∑ l, d.dividend (s.cut z) l * max 0 (b - pred l) ≤
      (s.deficit P g g' a t b z + (b-a)*r.ε) * (exp (-z)*s.advance) := by
  rw [add_mul, mul_assoc (b-a)]
  exact s.deficit_lb hr P z g g' hat htb _ _ _ (d.dividend_nonneg _) ha
    (h.claim hr p hz) (h'.claim hr p hz)

end Prob.Show

/-! ## Transfer from approximate witnesses -/

open Filter Topology

private lemma fray (t : ℝ) {z : ℝ} (hz : 0 < z) :
    (gaussianReal 0 1).real (Icc (t-z) (t+z)) ≤ 2*z := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _ in Icc (t-z) (t+z), (1:ℝ) :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict (integrable_const _) fun x => by
        rw [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,mul_one]
        refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans ?_
        · exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith only [two_le_pi]))
        · exact exp_le_one_iff.mpr (by nlinarith)
    _ = _ := by rw [setIntegral_const,volume_real_Icc_of_le (by linarith),smul_eq_mul]; ring

variable [CompleteSpace Y]
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  {G : Score X → Score Y}

private lemma fee (h : Broad G) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z)
    {f g : Score X} (hf : f.L2) (hg : g.L2) (hunit : a^2 * f.inner f = 1)
    (hfg : f.d₂ g ≤ z^2) (t : ℝ) :
    dirDist (((G f).scale a).level t) (((G g).scale a).level t) ≤ 2*z + a^2*z^2 := by
  obtain ⟨u,ef,eg,vf,vg,c⟩ := h.duet hf hg ha ha
  rw [←ef, ←eg,u.gap]
  let Z : StrongDual ℝ (Bool → ℝ) := coord false - coord true
  have var : Var[Z; u.law] / z^2 ≤ a^2 * z^2 := by
    have eq : cvs u.law Z Z = a^2 * (f.d₂ g)^2 := by
      rw [Score.d₂_sq_inner hf hg]
      simp only [Z,map_sub,sub_apply]
      rw [cvs_comm _ (coord true) (coord false),vf,vg,c]
      ring
    rw [← cvs_self, eq,div_le_iff₀ (by positivity), mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Score.d₂_nonneg ..) hfg 2) (sq_nonneg _)
  have memZ : MemLp Z 2 u.law := (memLp_id u.law).continuousLinearMap_comp _
  have cheb := meas_ge_le_variance_div_sq memZ hz
  simp only [← avg_eq,u.avg_zero,sub_zero] at cheb
  have tail : u.law.real {x | z ≤ |Z x|} ≤ a^2 * z^2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (cheb.trans (ENNReal.ofReal_le_ofReal var))
  have law : u.law.map (coord false) = gaussianReal 0 1 := by
    simpa only [u.avg_zero,vf,hunit,toNNReal_one] using map_normal u.law (coord false)
  refine le_trans ?_ (add_le_add (fray t hz) (le_refl _))
  rw [←law, map_measureReal_apply (by fun_prop) measurableSet_Icc]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans (add_le_add le_rfl tail))
  rintro x ⟨(hl : t ≤ coord false x),(hr : coord true x < t)⟩
  rcases le_total (coord false x) (t+z) with e | e
  · exact Or.inl ⟨by linarith,e⟩
  · exact Or.inr (le_trans (by linarith : z ≤ coord false x - coord true x) (le_abs_self _))

lemma Round.proxy_exists (hr : r.Ok) (hX : size (⊤:X) = r.W)
    (h : Broad G) (P : Stage r → ℝ → Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Stage r) (f : Score X), Geo.Approximate f (r.Permit G P s) δ →
      s.Proxy (P s) ((G f).scale (√r.W)⁻¹) := by
  let a := (√r.W)⁻¹
  have ev : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ s : Stage r,
      2*z + a^2*z^2 ≤ s.penny (log r.L) := by
    have h : Tendsto (fun z => 2*z + a^2*z^2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z => 2*z + a^2*z^2) from by fun_prop).tendsto 0
    exact eventually_all.mpr fun s =>
      (h.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (exp_pos _))
  obtain ⟨z,hz,he⟩ := (eventually_mem_nhdsWithin.and ev).exists
  change 0 < z at hz
  refine ⟨z^2,by positivity,?_⟩
  rintro s f ⟨hf,hn,g,⟨hg,ok⟩,hfg⟩
  have hu : a^2 * f.inner f = 1 := by simp [a,hn,hX,sq_sqrt hr.W_pos.le,hr.W_pos.ne']
  intro y hy
  refine (dirDist_mono le_rfl (ok y)).trans
    ((fee h (by unfold a; positivity) hz hf.l2 hg.l2 hu hfg (s.cut y)).trans
      ((he s).trans ?_))
  exact exp_le_exp.mpr (by linarith only [abs_le.mp hy])

lemma Prob.square_bound {f : Score X} {B : ℝ}
    (hl : Score.const (-B) ≤ f) (hu : f ≤ Score.const B) :
    f.inner f ≤ size (⊤:X) * B^2 := by
  rw [Score.inner_self,← f.law_univ,← smul_eq_mul,← integral_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const _) ?_
  filter_upwards [(f.const_le_iff_ae _).mp hl, (f.le_const_iff_ae _).mp hu] with x hx hx'
  nlinarith only [hx,hx']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
