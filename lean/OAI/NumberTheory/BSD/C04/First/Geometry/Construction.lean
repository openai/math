module
public import OAI.NumberTheory.BSD.C04.First.Geometry.Gateway
import OAI.NumberTheory.BSD.C04.First.Geometry.Core
import OAI.NumberTheory.BSD.C04.B.Complete.Field
import OAI.NumberTheory.ShaFiniteness.Twist.Hull

noncomputable section
set_option autoImplicit false

/-!
## Recipe along a final segment
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC

open BSD.C02 BSD.AG Finset Filter Topology Label

structure Setup (g : GRW) where
  c : Chart (Fin g.g)
  walls : Finset (Wall (Fin g.g))
  t : Wall (Fin g.g) → ℚ
  ht : ∀ w ∈ walls, 0 ≤ t w
  hA : c.A + ∑ w ∈ walls, t w • Herm.outer (w.col.vec ℚ) = (g.R : ℚ) • 1

private lemma grows (d : ℕ+ → ℕ) (a : ℝ) (ha : 0 < a)
    (hd : Tendsto (fun n : ℕ+ => (d n : ℝ) / n) divF (𝓝 a)) :
    Tendsto d divF atTop := by
  apply tendsto_natCast_atTop_iff (R := ℝ) |>.mp
  refine (hd.pos_mul_atTop ha tendsto_real).congr (fun n => ?_)
  exact div_mul_cancel₀ _ (by positivity)

private lemma err [UnaryBasisAPI] (E : Geo) (d : ℕ+ → ℕ) (a : ℝ) (ha : 0 < a)
    (hd : Tendsto (fun n : ℕ+ => (d n : ℝ) / n) divF (𝓝 a)) :
    Tendsto (fun n => unaryErr E (d n) / n) divF (𝓝 0) := by
  have g := grows d a ha hd
  rw [← zero_mul a]
  refine (((UnaryBasisAPI.err_lim E).comp g).mul hd).congr' ?_
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with n hn
  simp [← mul_div_assoc, hn.ne']

namespace Setup

def D (g : GRW)
    (n : ℕ+) (_ : Fin g.g) : ℕ := n * g.R

instance (g : GRW) (n : ℕ+) (i : Fin g.g) : NeZero (D g n i) :=
  ⟨(Nat.mul_pos n.pos g.R_pos).ne'⟩

variable {g : GRW} (s : Setup g) (l : ℕ)

def mult (n : ℕ+) (w : s.walls) : ℕ :=
  ⌊(n : ℚ) * (s.t w / (L l : ℚ)^2)⌋₊

structure Ready (n : ℕ+) : Prop where
  exact_d (i) : (s.c.d n i : ℚ) + 2 = n * s.c.a i
  positive (i) : 0 < s.c.d n i
  exact_mult (w) : (s.mult l n w : ℚ) = n * (s.t w / (L l : ℚ)^2)

lemma final_ready : ∀ᶠ n in divF, s.Ready l n := by
  have h₁ := eventually_all.mpr s.c.eventually_d
  have h₂ := eventually_all.mpr fun i => (grows _ _ (s.c.spans_pos i) (s.c.tendsto_d i)).eventually
    (eventually_gt_atTop 0)
  have h₃ := eventually_all.mpr fun w : s.walls =>
    eventually_floor (div_nonneg (s.ht _ w.property) (sq_nonneg (L l : ℚ)))
  filter_upwards [h₁,h₂,h₃] with n h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def row (w : s.walls) (i : Fin g.g) : ℤ := w.val.col i * L l

def z (w : s.walls) : Z := (-target l w.val.col w.val.label).up

lemma kill (w) : L l • pr (s.z l w) = 0 := by
  rw [z, pr_up, smul_neg, mem_grid.mp (target_grid ..), neg_zero]

lemma tors (w) : IsOfFinAddOrder (pr (s.z l w)) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, L_pos l, s.kill l w⟩

lemma detect (w) (x) :
    run (s.row l w) x + pr (s.z l w) = 0 ↔ Hit l w x := by
  rw [z, pr_up, ← sub_eq_add_neg, sub_eq_zero, Hit, smul_sum, run]
  simp_rw [row, mul_comm _ (L l : ℤ), mul_smul, natCast_zsmul]

def recipe (n : ℕ+) (h : s.Ready l n) :
    Recipe s.c (s.c.d n) (D g n) s.walls where
  row := s.row l
  z := s.z l
  k := s.mult l n
  nonzero w :=
    (w.val.col.exists_ne_zero).imp fun _ hi =>
      mul_ne_zero hi (Nat.cast_ne_zero.mpr (L_pos l).ne')
  tors := s.tors l
  balanced w i := by rw [row, mul_smul, natCast_zsmul, s.kill, smul_zero]
  identity i j := by
    have e := s.hA
    rw [add_comm, ← sum_attach] at e
    replace e := congrArg (fun A => (n : ℚ) * A.mat i j) e
    simp only [Chart.A, Herm.mat_add, Herm.mat_sum, Matrix.sum_apply, Matrix.add_apply,
      Herm.smul_apply, Herm.outer_apply, Herm.mat_one, Matrix.one_apply, Col.vec_apply,
      star_trivial, smul_eq_mul, mul_add, mul_sum] at e
    apply Int.cast_injective (α := ℚ)
    unfold square row D
    push_cast
    simp_rw [h.exact_d, h.exact_mult]
    refine Eq.trans ?_ (e.trans ?_)
    · refine congrArg₂ (· + ·) (sum_congr rfl fun _ _ => ?_) (sum_congr rfl fun _ _ => ?_)
      · have := L_pos l
        field_simp
      · rw [mul_assoc]
    · split <;> simp

set_option backward.isDefEq.respectTransparency false in
lemma mass_eq (n) (h : s.Ready l n) (x) :
    (s.recipe l n h).mass x = n * charge s.walls s.t l x / (L l : ℝ)^2 := by
  rw [Recipe.mass, charge, mul_sum, sum_div, ← sum_attach s.walls]
  refine sum_congr rfl fun w _ => ?_
  have e : (s.mult l n w : ℝ) = n * ((s.t w : ℝ) / (L l : ℝ)^2) := by
    exact_mod_cast h.exact_mult w
  simp only [recipe, wt, e]
  split
  · rename_i hx
    rw [ite_eq_left ((s.detect l w x).mp hx), Nat.cast_one]
    ring
  · rename_i hx
    simp [mt (s.detect l w x).mpr hx]

variable (E : Geo)

def major (C : ℝ) : ℝ :=
  C * ((∑ w : s.walls, (s.t w : ℝ)) * sigmaCost E) + 1

lemma major_pos {C : ℝ} (hC : 0 < C) : 0 < s.major E C := by
  have h : 0 ≤ ∑ w : s.walls, (s.t w : ℝ) :=
    sum_nonneg (fun w _ => Rat.cast_nonneg.mpr (s.ht _ w.property))
  have := sigmaCost_pos E
  unfold major
  positivity

def ratio (C : ℝ) (n : ℕ+) : ℝ :=
  C * ((∑ i, unaryErr E (D g n i) / n) +
    (((∑ w : s.walls, (s.t w : ℝ)) / (L l : ℝ)^2 +
      2 * Fintype.card (Fin g.g) / n) * sigmaCost E +
      ∑ i, unaryErr E (s.c.d n i) / n) + 1 / n)

lemma cost_eq (C : ℝ) (n) (h : s.Ready l n) :
    C * ((s.recipe l n h).cost E + 1) / n = s.ratio l E C n := by
  rw [Recipe.cost, Recipe.bill, ratio, ← sum_div, ← sum_div]
  have e (w : s.walls) :
      ((s.recipe l n h).k w : ℝ) = n * ((s.t w : ℝ) / (L l : ℝ)^2) := by
    exact_mod_cast h.exact_mult w
  simp_rw [e, ← mul_sum, ← sum_div]
  generalize (_ / (L l : ℝ)^2) = x
  field_simp

lemma final_bound [UnaryBasisAPI] (C : ℝ) :
    ∀ᶠ n in divF, ∀ h : s.Ready l n,
      C * ((s.recipe l n h).cost E + 1) ≤ (s.major E C / (L l : ℝ)^2) * n := by
  let x := (∑ w : s.walls, (s.t w : ℝ)) / (L l : ℝ)^2
  have cst (y : ℝ) := (tendsto_const_nhds (x := y)).div_atTop tendsto_real
  have ht : Tendsto (s.ratio l E C) divF (𝓝 (C * (x * sigmaCost E))) := by
    have ha := tendsto_finsetSum univ fun i _ =>
      err E _ _ (s.c.spans_pos i) (s.c.tendsto_d i)
    have hb := tendsto_finsetSum univ fun i _ =>
      err E _ _ (Nat.cast_pos.mpr g.R_pos) (g.tendsto_spans i)
    have hc := ((cst (2 * Fintype.card (Fin g.g))).const_add x).mul_const (sigmaCost E)
    unfold ratio D
    simpa only [sum_const_zero, add_zero, zero_add] using
      ((hb.add (hc.add ha)).add (cst 1)).const_mul C
  have hm : C * (x * sigmaCost E) < s.major E C / (L l : ℝ)^2 := by
    have := L_pos l
    rw [major, add_div, mul_div_assoc, mul_div_right_comm]
    exact lt_add_of_pos_right _ (by positivity)
  filter_upwards [ht.eventually (ge_mem_nhds hm)] with n hn h
  rw [← div_le_iff₀ (by positivity), cost_eq]
  exact hn

end Setup
end OAI.NumberTheory.BSD.C04.First.GeoInj

/-!
## Transfer finite tests to weighted rays and back
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC

open BSD.C02 Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (E : Geo) (K : NF) {s : Scale} {X : Coord s} {a : ι → ℝ}
  (l : Layout X a) (n : ℕ+)

def Narrow : Prop :=
  ∀ i, l.d n i ≤ n * a i ∧ n * a i ≤ (l.d n i : ℝ) + 2

abbrev slice (v : X n → ℂ) (z : l.aux n) (j : MI (l.d n)) : ℂ :=
  v ((l.idx n).symm (z,j))

lemma row_eq (x : ι → Pt) (v : X n → ℂ) (z : l.aux n) (j : MI (l.d n))
    (p : Nat.Primes) :
    (l.jet E K x p n).mulVec v ((l.idx n).symm (z,j)) =
      jetRow E (l.d n) K.field p x (slice l n v z) j := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (l.idx n).symm,
    Fintype.sum_prod_type]
  simp only [Layout.jet, Layout.prod, Matrix.of_apply, Equiv.apply_symm_apply,
    ite_mul, zero_mul, ← ite_sum_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  rfl

variable (β : ι → ℝ)

omit [DecidableEq ι] in
lemma rate_error (hl : Narrow l n) (hβ : ∀ i, 0 < β i)
    (z : l.aux n) (j : MI (l.d n)) (k : ι → ℕ)
    (hk : ∀ i, (j i).val ≤ k i ∧ k i ≤ (j i).val + 1) :
    |(n : ℝ) * (∑ i, β i * l.y n ((l.idx n).symm (z,j)) i) -
      ∑ i, (k i : ℝ) * β i| ≤ 3 * ∑ i, β i := by
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [mul_left_comm, mul_comm (k i : ℝ), ← mul_sub, abs_mul,
    abs_of_pos (hβ i), mul_comm _ (β i)]
  refine mul_le_mul_of_nonneg_left ?_ (hβ i).le
  rw [Layout.y, Equiv.apply_symm_apply]
  dsimp only
  have hj : ((j i).val : ℝ) + 1 ≤ l.d n i := by exact_mod_cast (j i).isLt
  have hd : 0 < (l.d n i : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (j i).isLt
  have hk' : ((j i).val : ℝ) ≤ k i ∧ (k i : ℝ) ≤ (j i).val + 1 := by exact_mod_cast hk i
  rw [abs_le, ← mul_div_assoc]
  obtain ⟨h1,h2⟩ := hl i
  rw [le_sub_iff_add_le, le_div_iff₀ hd, sub_le_iff_le_add, div_le_iff₀ hd]
  constructor <;> nlinarith

variable [∀ i, NeZero (l.d n i)] [AG.JetMatAPI]

set_option backward.isDefEq.respectTransparency false in
lemma of_pass (hl : Narrow l n) (hβ : ∀ i, 0 < β i)
    (x : ι → Z) (hx : ∀ i, pr (x i) ∈ ShaFiniteness.Defined E K.field)
    (r : ℝ) (v : X n → ℂ)
    (h : Pass E K l β (pr ∘ x) r v)
    (z : l.aux n) :
    Van β (germ E (l.d n) (slice l n v z) x) (n * r - 3 * ∑ i, β i) := by
  obtain ⟨k, hk, he⟩ := (exact_test E _ _ ⟨2,Nat.prime_two⟩ x hx
    (slice l n v z) β hβ).1
  rw [he]
  intro j hj
  rw [← row_eq]
  apply h
  apply (mul_lt_mul_iff_right₀ (show 0 < (n : ℝ) by positivity)).mp
  have := abs_le.mp (rate_error l n β hl hβ z j _ (hk j))
  linarith

set_option backward.isDefEq.respectTransparency false in
lemma to_pass (hl : Narrow l n) (hβ : ∀ i, 0 < β i)
    (x : ι → Z) (hx : ∀ i, pr (x i) ∈ ShaFiniteness.Defined E K.field)
    (r : ℝ) (v : X n → ℂ)
    (h : ∀ z, Van β (germ E (l.d n) (slice l n v z) x)
      (n * r + 3 * ∑ i, β i)) :
    Pass E K l β (pr ∘ x) r v := by
  intro j'
  obtain ⟨⟨z,j⟩,rfl⟩ := (l.idx n).symm.surjective j'
  intro hj
  rw [row_eq]
  obtain ⟨k, hk, he⟩ := (exact_test E _ _ ⟨2,Nat.prime_two⟩ x hx
    (slice l n v z) β hβ).1
  refine (he _).mp (h z) _ ?_
  have := abs_le.mp (rate_error l n β hl hβ z j _ (hk j))
  linarith [mul_lt_mul_of_pos_left hj (show (0:ℝ) < n by positivity)]

end OAI.NumberTheory.BSD.C04.First.GeoInj

/-!
## Construction of the geometric injection API
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC

open BSD.C02 BSD.AG ShaFiniteness Label Filter

namespace Setup
variable {g : GRW} (s : Setup g) (E : Geo) (l : ℕ)

def FieldOK (K : NF) : Prop :=
  ∀ σ, Fixes σ K.field →
    (∀ w, Stable E σ (s.z l w)) ∧ (∀ t i, Stable E σ (aux s.c t i))

lemma field_exists : ∃ K₀ : NF, ∀ K ≥ K₀, s.FieldOK E l K := by
  let shift := Sum.elim (s.z l) (Function.uncurry (aux s.c))
  have hz : ∀ i, IsOfFinAddOrder (pr (shift i)) := by
    rintro (_|_)
    · exact s.tors ..
    · exact aux_tors ..
  obtain ⟨F,hF,h⟩ := common_field E shift hz
  refine ⟨promote (hull F), fun K hK σ hσ => ?_⟩
  specialize h σ (hσ.mono ((le_hull F).trans ((le_promote _).trans (NF.le_def.mp hK))))
  exact ⟨fun w => h (.inl w), fun t i => h (.inr (t,i))⟩

lemma lift (x : Fin g.g → Pt) : ∃ X : Fin g.g → Z, pr ∘ X = x :=
  ⟨fun i => (x i).up, funext fun _ => pr_up _⟩

variable [JetMatAPI] (K : NF)

lemma comparison (n) [∀ i, NeZero (s.c.d n i)] (hn : s.Ready l n)
    (A : Matrix (g.coord K n) (s.c.coord K n) ℂ) (z : ℂ)
    (hz : z ≠ 0) (ha : (s.recipe l n hn).Represents E A z)
    (β : Fin g.g → ℝ) (hβ : s.c.M = 1 ∨ ∀ i j, β i = β j)
    (lo hi : ℝ) (hlo : 0 < lo) (hmin : ∀ i, lo ≤ β i)
    (hmax : ∀ i, β i ≤ hi) (ε : ℝ) (hε : 8 * ∑ i, β i ≤ n * ε) :
    BridgeStep E s.c s.walls s.t l K β lo hi ε n A := by
  let : ∀ i, NeZero ((s.c.layout K).d n i) :=
    fun i => inferInstanceAs (NeZero (s.c.d n i))
  let : ∀ i, NeZero ((g.layout K).d n i) :=
    fun i => inferInstanceAs (NeZero (D g n i))
  have hb (i) : 0 < β i := hlo.trans_le (hmin i)
  have hb' : 0 ≤ ∑ i, β i := Finset.sum_nonneg fun i _ => (hb i).le
  have hc : Narrow (s.c.layout K) n := by
    intro i
    have e : (((s.c.layout K).d n i) : ℝ) + 2 = n * s.c.spans i := by
      unfold Chart.spans
      exact_mod_cast hn.exact_d i
    rw [← e]
    exact ⟨by linarith, le_rfl⟩
  have hg : Narrow (g.layout K) n := by
    intro i
    have e : (((g.layout K).d n i) : ℝ) = n * g.spans i :=
      Nat.cast_mul _ _
    rw [e]
    exact ⟨le_rfl, by linarith⟩
  constructor
  · intro x hx r v hp
    obtain ⟨x,rfl⟩ := lift x
    have hy := s.c.act_mem (Defined E K.field) hx
    have he : s.c.act (pr ∘ x) = pr ∘ s.c.act x :=
      funext fun _ => run_map _ x pr
    rw [he] at hy hp
    refine to_pass E K _ n β hg hb x hx _ _ (fun t => ?_)
    have hu : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst t
    refine (ha.push v β hβ lo hi hlo hmin hmax x _
      (of_pass E K _ n β hc hb _ hy r v hp)).mono ?_
    rw [mass_eq]
    simp only [div_eq_mul_inv]
    linarith only [hε,hb']
  · intro y hy hlifts r v hp
    obtain ⟨y,rfl⟩ := lift y
    refine to_pass E K _ n β hc hb y hy r v
      (ha.pull hz v β hβ lo hi hlo hmin hmax y _ (fun x hx => ?_))
    refine (of_pass E K _ n β hg hb x (hlifts _ hx) _ _ (hp _ hx)
      (0 : Fin 1)).mono ?_
    rw [mass_eq]
    simp only [div_eq_mul_inv]
    linarith only [hε,hb']

structure Ticket (R : ℝ) (n : ℕ+) (A : Matrix (g.coord K n) (s.c.coord K n) ℂ) : Prop where
  mem (i j) : A i j ∈ K.field
  intg (i j) : IsIntegral ℤ (A i j)
  height (i j) (σ : AutC) : ‖σ (A i j)‖ ≤ Real.exp ((R / (L l : ℝ)^2) * n)
  inj : Function.Injective A.mulVec
  cmp (β : Fin g.g → ℝ) (hβ : s.c.M = 1 ∨ ∀ i j, β i = β j)
      (lo hi : ℝ) (hlo : 0 < lo) (hmin : ∀ i, lo ≤ β i)
      (hmax : ∀ i, β i ≤ hi) (ε : ℝ) (hε : 8 * ∑ i, β i ≤ n * ε) :
    BridgeStep E s.c s.walls s.t l K β lo hi ε n A

variable [UnaryBasisAPI]

lemma bridge_exists (C : ℝ) (hp : 0 < C) (hc : ClearCost E C)
    (hk : s.FieldOK E l K) :
    ∃ A, Bridge E s.c s.walls s.t (s.major E C) l K A := by
  let P := s.Ticket E l K (s.major E C)
  have ht : ∀ᶠ n in divF, ∃ A, P n A := by
    filter_upwards [s.final_ready l, s.final_bound l E C] with n hn h
    let : ∀ i, NeZero (s.c.d n i) := fun i => ⟨(hn.positive i).ne'⟩
    obtain ⟨A,⟨z,hz,ha⟩,hm,hi,hb⟩ := (s.recipe l n hn).cleared_exists E C hc K.field
      (fun σ hσ => (hk σ hσ).1) (fun σ hσ => (hk σ hσ).2)
    exact ⟨A, hm, hi, fun i j σ => (hb i j σ).trans (Real.exp_le_exp.mpr (h hn)),
      ha.injective hz K.field ⟨2,Nat.prime_two⟩, s.comparison E l K n hn A z hz ha⟩
  let A : Tbl (g.coord K) (s.c.coord K) ℂ := fun n => Classical.epsilon (P n)
  have ev : ∀ᶠ n in divF, P n (A n) := ht.mono fun _ h => Classical.epsilon_spec h
  refine ⟨A, ⟨⟨ev.mono (fun _ h => h.mem), ev.mono (fun _ h => h.intg)⟩,
    div_nonneg (s.major_pos E hp).le (sq_nonneg _), ?_⟩,
    ev.mono (fun _ h => h.inj), ?_⟩
  · intro ε hε
    filter_upwards [ev] with n h i j σ
    exact (h.height i j σ).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (by positivity)))
  · intro β hβ lo hi hlo hmin hmax ε hε
    filter_upwards [ev, (tendsto_real.atTop_mul_const hε).eventually
      (eventually_ge_atTop (8 * ∑ i, β i))] with n h he
    exact h.cmp β hβ lo hi hlo hmin hmax ε he

end Setup

public theorem geometry [UnaryBasisAPI] [JetMatAPI] : GeometryAPI where
  gateway E g c walls t ht hA := by
    let s : Setup g := ⟨c,walls,t,ht,hA⟩
    obtain ⟨C,hp,hc⟩ := clearCost_exists E
    refine ⟨_, s.major_pos E hp, fun l => ?_⟩
    obtain ⟨K₀,hk⟩ := s.field_exists E l
    exact ⟨K₀, fun K hK => s.bridge_exists E l K C hp hc (hk K hK)⟩

end OAI.NumberTheory.BSD.C04.First.GeoInj
