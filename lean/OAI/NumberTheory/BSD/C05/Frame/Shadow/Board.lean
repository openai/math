module
public import OAI.NumberTheory.BSD.C05.Frame.Shadow.Defs
public import OAI.NumberTheory.BSD.C05.Frame.Shadow.Marginal
import OAI.NumberTheory.BSD.C05.Flags.LatPi

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Reflections
open Paints Variation Filter HeckeWeil.AR ShaFiniteness
open scoped Matrix Topology

variable {P : Paint} {C : Canvas.{1} P} {block : Bool → P.I} {ι : Type}

@[expose] public section

structure Board (C : Canvas.{1} P) (block : Bool → P.I) (ι : Type) where
  unit : ∑ i, C.w i = 1
  Z (b : Bool) : Matrix (P.axis (block b)) ι ℝ
  Slot : Type
  [fin : Fintype Slot]
  cells : Slot → Type 1
  [lat : ∀ i, RankLat (cells i)]
  pos (i) : 0 < total (cells i)
  whole : total (LatPi cells) = 1
  raw : Bool → Slot → Herm ι ℝ
  p : (C.Lane → ℝ) → F (LatPi cells)
  err : Bool → (ι → ℝ) → ℝ

attribute [instance] Board.fin Board.lat

namespace Board

variable (B : Board C block ι)

def m (i : B.Slot) : ℝ := total (B.cells i)

theorem nn : 0 ≤ B.m := fun i => (B.pos i).le

theorem mass : ∑ i, B.m i = 1 := by
  simpa [WProd.total_eq, m] using B.whole

def lane (b : Bool) (i : C.Lane) : Herm ι ℝ := (C.g i (block b)).push (B.Z b)ᵀ

structure Projection where
  k : ℕ
  index : Fin k ≃ B.Slot
  chain : Fin (k+1) → C.Cut
  mono : Monotone chain
  first : chain 0 = ⊥
  last : chain (Fin.last k) = ⊤
  massive (j : Fin k) : 0 < C.r 0 (chain j.succ) - C.r 0 (chain j.castSucc)

def Projection.mass {B : Board C block ι} (D : B.Projection) (i : B.Slot) : ℝ :=
  C.r 0 (D.chain (D.index.symm i).succ) - C.r 0 (D.chain (D.index.symm i).castSucc)

variable [Fintype ι]

def test (b : Bool) (v : ι → ℝ) : P.Swatch :=
  P.probe (block b) (B.Z b *ᵥ v)

abbrev c (b : Bool) : (ι → ℝ) → C.Lane → ℝ := eval (B.lane b)
abbrev a (b : Bool) : (ι → ℝ) → B.Slot → ℝ := eval (B.raw b)

namespace Projection
variable {B} (D : B.Projection)

def call (i : B.Slot) (b : Bool) (v : ι → ℝ) (s : ℝ) : ℝ :=
  C.call (D.chain (D.index.symm i).castSucc) (D.chain (D.index.symm i).succ) (B.test b v) s

structure Recovers (R ρ : ℝ) : Prop where
  rel (i) : |D.mass i - B.m i| ≤ ρ * B.m i
  fits (b v s) : ‖v‖ ≤ R → |s| ≤ R →
    ∑ i, |D.call i b v s - B.m i * (B.a b v i - s)⁺| ≤ B.err b v + ρ

end Projection

structure Valid : Prop where
  atomic (f) : Atomic C.w f (B.p f)
  size_eq (f) : size (B.p f) = wnorm C.w f
  compare (b v f) : wdot C.w (B.c b v) f ≤
    pair (B.p f) (LatPi.central (B.a b v)) + B.err b v * wnorm C.w f
  recovery (R ρ : ℝ) : 0 < ρ → ∃ D : B.Projection, D.Recovers R ρ

def target (β : ℝ) (b b' : Bool) (v v' : ι → ℝ) : ℝ :=
  if b = b' then 0 else β * (v ⬝ᵥ v') ^ 2

structure Tight (β R M ε : ℝ) : Prop where
  bound (b v) : ‖v‖ ≤ R → wnorm C.w (B.c b v) ≤ M
  err (b v) : ‖v‖ ≤ R → B.err b v ≤ ε
  gram (b b' v v') : ‖v‖ ≤ R → ‖v'‖ ≤ R →
    |wdot B.m (B.a b v) (B.a b' v') - wdot C.w (B.c b v) (B.c b' v') - target β b b' v v'|
      ≤ ε

end Board

structure Series {p : ℕ → Paint} {c : ∀ n, Canvas.{1} (p n)} {b : ∀ n, Bool → (p n).I}
    [Fintype ι] (B : ∀ n, Board (c n) (b n) ι) (β K : ℝ) : Prop where
  valid (n) : (B n).Valid
  tight (R : ℝ) : ∃ M, ∀ ε > 0, ∀ᶠ n in atTop, (B n).Tight β R M ε
  moment (k : ℕ) (hk : 2 ≤ k) : ∀ᶠ n in atTop, ∀ b i j,
    Moment (c n).w k (K*k) (entry ((B n).lane b) i j)

end

namespace Board
variable [Fintype ι] (B : Board C block ι)

private def restored (b : Bool) := restore (fun v => B.p (B.c b v))
private abbrev r (b : Bool) := eval (B.restored b)

variable {B}

private def Projection.shadow (D : B.Projection) : Shadow C block ι where
  unit := B.unit
  Z := B.Z
  k := D.k
  chain := D.chain
  mono := D.mono
  first := D.first
  last := D.last
  mass_pos := D.massive
  tag j b := B.restored b (D.index j)

private theorem mass_shadow (D : B.Projection) (j : Fin D.k) :
    D.shadow.mass j = D.mass (D.index j) := by
  unfold Projection.mass
  rw [D.index.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem diff_shadow (D : B.Projection) (φ : (Bool → Herm ι ℝ) → ℝ) :
    D.shadow.stage.diff φ =
      ∑ i, D.mass i * φ (fun b => B.restored b i) -
      ∑ i, C.w i * φ (fun b => B.lane b i) := by
  rw [Shadow.diff_eq, ← D.index.sum_comp]
  apply congrArg₂ (· - ·) _ rfl
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mass_shadow]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem err_shadow (D : B.Projection) (b v s) :
    D.shadow.callErr b v s = ∑ i, |D.call i b v s - D.mass i * (B.r b v i - s)⁺| := by
  rw [Shadow.callErr, ← D.index.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mass_shadow, Projection.call, D.index.symm_apply_apply]
  rfl

/-! ## Comparison on lists -/

variable {β R M ε : ℝ}

private theorem Tight.bound_a (ht : B.Tight β R M ε) (he : ε ≤ 1)
    (b v) (hv : ‖v‖ ≤ R) :
    wnorm B.m (B.a b v) ≤ M + 1 := by
  have hw : 0 ≤ C.w := fun i => (C.w_pos i).le
  have h := (le_abs_self _).trans ((ht.gram b b v v hv hv).trans he)
  rw [target, ite_eq_left rfl, sub_zero, ← wnorm_sq B.nn, ← wnorm_sq hw] at h
  refine le_trans ?_ (add_le_add (ht.bound b v hv) le_rfl)
  nlinarith only [h, wnorm_nonneg C.w (B.c b v)]

private theorem sum_bound {σ τ : Type*} [Fintype σ] [Fintype τ] {w : τ → ℝ}
    (hw : 0 ≤ w) {f : σ → τ → ℝ} (hf : ∀ i, wnorm w (f i) ≤ M) :
    wnorm w (∑ i, f i) ≤ Fintype.card σ * M :=
  (wnorm_sum_le hw ..).trans ((Finset.sum_le_sum fun i _ => hf i).trans_eq (by simp))

private def cost (N M ε : ℝ) := √(N*(N*ε) + 2*(N*(ε*(N*M))))

private theorem Tight.couple (ht : B.Tight β R M ε) (hv : B.Valid) (he : 0 ≤ ε)
    {σ : Type} [Fintype σ] (b : σ → Bool) (v : σ → ι → ℝ)
    (hb : ∀ i, ‖v i‖ ≤ R)
    (ho : ∀ i j, target β (b i) (b j) (v i) (v j) = 0) :
    dist (LatPi.central (∑ i, B.a (b i) (v i))) (B.p (∑ i, B.c (b i) (v i))) ≤
      cost (Fintype.card σ) M ε := by
  let u := ∑ i, B.c (b i) (v i)
  let z := ∑ i, B.a (b i) (v i)
  let N : ℝ := Fintype.card σ
  have hw : 0 ≤ C.w := fun i => (C.w_pos i).le
  have hu : wnorm C.w u ≤ N*M := sum_bound hw (fun i => ht.bound _ _ (hb i))
  have gram : wdot B.m z z - wdot C.w u u ≤ N*(N*ε) := by
    unfold z u
    simp_rw [wdot_sum_left, wdot_sum_right, ← Finset.sum_sub_distrib]
    rw [show N*(N*ε) = ∑ _ : σ, ∑ _ : σ, ε by simp [N]]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa only [ho, sub_zero] using
      (le_abs_self _).trans (ht.gram (b i) (b j) _ _ (hb i) (hb j))
  have cmp : wdot C.w u u ≤ pair (B.p u) (LatPi.central z) + N*(ε*(N*M)) :=
    calc
      _ = ∑ i, wdot C.w (B.c (b i) (v i)) u := wdot_sum_left ..
      _ ≤ ∑ i, (pair (B.p u) (LatPi.central (B.a (b i) (v i))) + ε*(N*M)) :=
        Finset.sum_le_sum fun i _ => (hv.compare ..).trans (add_le_add le_rfl
          (mul_le_mul (ht.err _ _ (hb i)) hu (wnorm_nonneg ..) he))
      _ = _ := by
        rw [Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) ?_ (by simp [N])
        simp only [LatPi.pair_central, z, Finset.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
  change dist (LatPi.central z) (B.p u) ≤ cost N M ε
  rw [dist_comm]
  apply Real.le_sqrt_of_sq_le
  have hz : size (LatPi.central (M := B.cells) z) ^ 2 = wdot B.m z z := by
    rw [LatPi.size_central_sq, wdot_self]; rfl
  rw [dist_sq_eq, hv.size_eq, wnorm_sq hw, hz]
  linarith only [cmp,gram]

private theorem Tight.couple_one (ht : B.Tight β R M ε) (hv : B.Valid) (he : 0 ≤ ε)
    (b v) (hb : ‖v‖ ≤ R) :
    dist (LatPi.central (B.a b v)) (B.p (B.c b v)) ≤ cost 1 M ε := by
  simpa using ht.couple hv he (fun _ : Unit => b) (fun _ => v) (fun _ => hb) (by simp [target])

/-! ## Quantitative law estimates -/

private structure Test (D : B.Projection) (β R M ε : ℝ) : Prop where
  range : 2 ≤ R
  pos : 0 < ε
  small : ε ≤ 1
  valid : B.Valid
  tight : B.Tight β R M ε
  recovers : D.Recovers R ε

private def fee (d : ℕ) (R M ε : ℝ) :=
  ((d : ℝ)^2 * R^2 * (3/2)) * cost 1 M ε

private def callBudget (d : ℕ) (R M ε : ℝ) :=
  (ε+ε) + (2 * fee d R M ε + ε*(M+1 + R))

private def lipBudget (d : ℕ) (N R M ε : ℝ) :=
  (2*(N * fee d R M ε) + ε*(N*(M+1) + 1)) + cost N M ε

private def mixBudget (d : ℕ) (R M ε : ℝ) :=
  let u := M+1
  let v := fee d R M ε
  (ε*((u+v)*(u+v)) + (v*(u+v) + u*v)) + ε

private theorem Projection.Recovers.reweight {D : B.Projection}
    (hr : D.Recovers R ε) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Reweight B.m D.mass ε := ⟨B.nn, B.mass, ⟨he, he'⟩, hr.rel⟩

namespace Test

variable {D : B.Projection} (t : Test D β R M ε)
include t

private theorem weight : Reweight B.m D.mass ε := t.recovers.reweight t.pos.le t.small

private theorem shift_bound (b v) (hv : ‖v‖ ≤ R) :
    wnorm B.m (B.r b v - B.a b v) ≤ fee (Fintype.card ι) R M ε :=
  restore_close B.pos (fun _ hx =>
    t.tight.couple_one t.valid t.pos.le _ _ (hx.trans t.range)) hv

private theorem call (b v s) (hv : ‖v‖ ≤ R) (hs : |s| ≤ R) :
    D.shadow.callErr b v s ≤ callBudget (Fintype.card ι) R M ε := by
  let φ (x : ℝ) := (x - s)⁺
  have hl : LipschitzWith 1 φ := by
    simpa using! (LipschitzWith.id.sub (LipschitzWith.const s)).max (LipschitzWith.const 0)
  have hp : |φ 0| ≤ R := by
    rw [abs_of_nonneg (posPart_nonneg _)]
    exact max_le (by simpa using (neg_le_abs s).trans hs) ((abs_nonneg _).trans hs)
  rw [err_shadow]
  refine (Finset.sum_le_sum fun i _ =>
    abs_sub_le _ (B.m i * φ (B.a b v i)) _).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ((t.recovers.fits b v s hv hs).trans (add_le_add
    (t.tight.err _ _ hv) le_rfl)) ?_
  simp_rw [abs_sub_comm (B.m _ * _)]
  exact (t.weight.lip hl (B.a b v) (B.r b v)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (t.shift_bound b v hv) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add (t.tight.bound_a t.small b v hv) hp) t.pos.le))

private theorem mixed (v w) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |D.shadow.stage.diff (fun g => (g false).quad v * (g true).quad w) -
      β * (v ⬝ᵥ w)^2| ≤ mixBudget (Fintype.card ι) R M ε := by
  rw [diff_shadow]
  simp only [← mul_assoc]
  change |wdot D.mass (B.r false v) (B.r true w) - wdot C.w (B.c false v) (B.c true w)
    - target β false true v w| ≤ _
  refine (abs_sub_le _ (wdot B.m (B.a false v) (B.a true w) -
    wdot C.w (B.c false v) (B.c true w)) _).trans
      (add_le_add ?_ (t.tight.gram _ _ _ _ hv hw))
  rw [sub_sub_sub_cancel_right]
  refine (t.weight.dot ..).trans ?_
  have huge {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y')
      (nx : 0 ≤ x) (ny : 0 ≤ y) := mul_le_mul hx hy ny (nx.trans hx)
  have sx := t.shift_bound false v hv
  have sy := t.shift_bound true w hw
  have ax := t.tight.bound_a t.small false v hv
  have ay := t.tight.bound_a t.small true w hw
  refine add_le_add
    (mul_le_mul_of_nonneg_left (huge (add_le_add ax sx) (add_le_add ay sy) ?_ ?_) t.pos.le)
    (add_le_add (huge sx (add_le_add ay sy) ?_ ?_) (huge ax sy ?_ ?_))
  all_goals first | exact wnorm_nonneg .. | exact add_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..)

private theorem ortho {σ : Type} [Fintype σ] (b : σ → Bool) (v : σ → ι → ℝ)
    (hv : ∀ i, ‖v i‖ ≤ R)
    (ho : ∀ i j, target β (b i) (b j) (v i) (v j) = 0)
    (φ : ℝ → ℝ) (hl : LipschitzWith 1 φ) (hp : |φ 0| ≤ 1) :
    |D.shadow.stage.diff (fun g => φ (∑ i, (g (b i)).quad (v i)))| ≤
      lipBudget (Fintype.card ι) (Fintype.card σ) R M ε := by
  let a := ∑ i, B.a (b i) (v i)
  let c := ∑ i, B.c (b i) (v i)
  let r := ∑ i, B.r (b i) (v i)
  suffices |∑ j, D.mass j * φ (r j) - ∑ j, C.w j * φ (c j)| ≤
      lipBudget (Fintype.card ι) (Fintype.card σ) R M ε by
    rw [diff_shadow]
    simpa only [r, c, Finset.sum_apply] using! this
  refine (abs_sub_le _ (∑ i, B.m i * φ (a i)) _).trans (add_le_add ?_
    (((t.valid.atomic c).lip B.whole a hl).trans
      (t.tight.couple t.valid t.pos.le b v hv ho)))
  rw [← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs ..).trans (t.weight.lip hl a r)).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add ?_ hp) t.pos.le))
  · dsimp only [a,r]
    rw [← Finset.sum_sub_distrib]
    exact sum_bound B.nn fun i => t.shift_bound _ _ (hv i)
  · exact sum_bound B.nn fun i => t.tight.bound_a t.small _ _ (hv i)

end Test

private theorem Projection.moment (D : B.Projection) {K : ℝ}
    (hv : B.Valid) (hr : D.Recovers R ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (hK : 0 ≤ K)
    (hm : ∀ b i j, Moment C.w k (K*k) (entry (B.lane b) i j))
    (b c : Bool) (i j : ι) :
    (D.shadow.stage.P b).E (fun w => |D.shadow.stage.g b w c i j| ^ k) ≤
      (8*K*k)^k := by
  have hh : 0 ≤ K*(k:ℝ) := by positivity
  cases b
  · exact (hm c i j).mono hh (by linarith)
  change ∑ l : Fin D.k, D.shadow.mass l * |B.restored c (D.index l) i j|^k ≤ _
  simp_rw [mass_shadow]
  have hi := (hr.reweight he he').moment hk (by positivity) (moment_restore
    B.pos (fun _ => hv.atomic _) hh (hm c) i j)
  unfold Moment at hi
  rw [show 8*K*(k:ℝ) = 2*(4*(K*k)) by ring]
  rwa [← D.index.sum_comp] at hi

private theorem toll {d : ℕ} (R M N : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ callBudget d R M ε < δ ∧
      mixBudget d R M ε < δ ∧ lipBudget d N R M ε < δ := by
  have hc : Continuous (cost N M) := by unfold cost; fun_prop
  have hf : Continuous (fee d R M) := by unfold fee cost; fun_prop
  have e₁ : Continuous (callBudget d R M) := by unfold callBudget; fun_prop
  have e₂ : Continuous (mixBudget d R M) := by unfold mixBudget; fun_prop
  have e₃ : Continuous (lipBudget d N R M) := by unfold lipBudget; fun_prop
  have aux {f : ℝ → ℝ} (h : Continuous f) (h0 : f 0 = 0) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < δ :=
    h.continuousWithinAt.eventually (gt_mem_nhds (h0.trans_lt hδ))
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine (show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and ?_
  exact (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)).and
    ((aux e₁ (by simp [callBudget, fee, cost])).and
      ((aux e₂ (by simp [mixBudget, fee, cost])).and
        (aux e₃ (by simp [lipBudget, fee, cost]))))

private theorem Projection.Recovers.mono {D : B.Projection} (hr : D.Recovers R ε)
    {r δ : ℝ} (hr' : r ≤ R) (he : ε ≤ δ) : D.Recovers r δ where
  rel i := (hr.rel i).trans (mul_le_mul_of_nonneg_right he (B.nn i))
  fits b v s hv hs :=
    (hr.fits b v s (hv.trans hr') (hs.trans hr')).trans (add_le_add le_rfl he)

end Board

namespace Series
open Board

variable [Fintype ι] {p : ℕ → Paint} {c : ∀ n, Canvas.{1} (p n)} {b : ∀ n, Bool → (p n).I}
  {B : ∀ n, Board (c n) (b n) ι} {β K : ℝ} (h : Series B β K)

include h

private theorem projects :
    ∃ D : ∀ n, (B n).Projection, ∀ R, ∀ ε > 0, ∀ᶠ n in atTop, (D n).Recovers R ε := by
  choose D hD using fun n => (h.valid n).recovery n (1/(n+1 : ℝ)) (by positivity)
  refine ⟨D, fun R ε he => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds he)] with n hR hε
  exact (hD n).mono hR hε

variable {D : ∀ n, (B n).Projection}
  (hD : ∀ R, ∀ ε > 0, ∀ᶠ n in atTop, (D n).Recovers R ε)

include hD

private theorem testing {R δ : ℝ} (hR : 2 ≤ R) (hδ : 0 < δ) (N : ℝ) :
    ∃ M ε, callBudget (Fintype.card ι) R M ε < δ ∧
      mixBudget (Fintype.card ι) R M ε < δ ∧
      lipBudget (Fintype.card ι) N R M ε < δ ∧
      ∀ᶠ n in atTop, Test (D n) β R M ε := by
  obtain ⟨M, hM⟩ := h.tight R
  obtain ⟨ε, he, he', hc, hm, hl⟩ := toll (d := Fintype.card ι) R M N δ hδ
  refine ⟨M,ε,hc,hm,hl,?_⟩
  filter_upwards [hM ε he, hD R ε he] with n ht hr
  exact ⟨hR, he, he', h.valid n, ht, hr⟩

private theorem orth_limit {σ : Type} [Fintype σ] (q : σ → Bool) (v : σ → ι → ℝ)
    (ho : ∀ i j, target β (q i) (q j) (v i) (v j) = 0)
    (φ : ℝ → ℝ) (hl : LipschitzWith 1 φ) (hp : |φ 0| ≤ 1) :
    Tendsto (fun n => (D n).shadow.stage.diff
      (fun g => φ (∑ i, (g (q i)).quad (v i)))) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := Finite.exists_le fun i => ‖v i‖
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨_,_,_,_,h₀,hT⟩ := h.testing hD (le_max_left 2 R) hδ (Fintype.card σ)
  filter_upwards [hT] with n hn
  rw [Real.dist_eq, sub_zero]
  exact (hn.ortho q v (fun i => (hR i).trans (le_max_right ..)) ho φ hl hp).trans_lt h₀

private theorem law (hK : 0 ≤ K) : ShadowLaw (fun n => (D n).shadow) β (8*K) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a q i j k hk
    filter_upwards [hD 0 1 zero_lt_one, h.moment k hk] with n hr hm
    exact (D n).moment (h.valid n) hr zero_le_one le_rfl (by omega) hK hm a q i j
  · intro m n v w hv φ hl hp
    let q : Fin m ⊕ Fin n → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let u := Sum.elim v w
    have ho (i j) : target β (q i) (q j) (u i) (u j) = 0 := by
      cases i <;> cases j <;> simp [target, q, u, hv]
      rw [dotProduct_comm, hv]
      exact Or.inr rfl
    simpa [Fintype.sum_sum_type, q, u] using h.orth_limit hD q u ho φ hl (hp 0)
  · intro v w
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨_,_,_,h₀,_,hT⟩ := h.testing hD (le_max_left 2 (max ‖v‖ ‖w‖)) hδ 0
    filter_upwards [hT] with n hn
    rw [Real.dist_eq]
    exact (hn.mixed v w (by simp) (by simp)).trans_lt h₀
  · intro q R δ hδ
    obtain ⟨_,_,h₀,_,_,hT⟩ := h.testing hD (le_max_left 2 R) hδ 0
    filter_upwards [hT] with n hn
    intro v s hv hs
    exact (hn.call q v s (hv.trans (le_max_right ..)) (hs.trans (le_max_right ..))).trans_lt h₀

omit hD

public theorem shadow (hK : 0 ≤ K) :
    ∃ S : ∀ n, Shadow (c n) (b n) ι, ShadowLaw S β (8*K) := by
  obtain ⟨_,hD⟩ := h.projects
  exact ⟨_, h.law hD hK⟩

end Series
end OAI.NumberTheory.BSD.C05.Reflections
