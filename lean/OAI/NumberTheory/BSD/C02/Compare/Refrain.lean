module

public import OAI.NumberTheory.BSD.C02.Compare.Pattern
public import OAI.NumberTheory.BSD.C02.Compare.Basecoat
public import OAI.NumberTheory.BSD.C02.Compare.Steam
import OAI.NumberTheory.BSD.C02.Compare.Thaw
import OAI.NumberTheory.BSD.C02.Compare.Tuning
import OAI.NumberTheory.BSD.C02.Compare.StockProof
import OAI.NumberTheory.BSD.C02.Rot.PF
import OAI.NumberTheory.HeckeWeil.T.Score.Base

/-!
# Common rational price for a stock

Apply the product formula on integral arrays and go to individual
samples using support. The sector argument in Thaw upgrades this to
all scored rational tensors.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open RankCircuits Transcendence.Tensor Filter Topology Rot

section Gap

variable {F : NF} (P : PF F)
variable {X : Type} [Finite X]

omit [Finite X] in
private theorem cast_asInt {K K' : Type} [Field K] [Field K']
    (f : K →+* K') (T : X → ℤ) :
    f ∘ asInt K T = asInt K' T :=
  funext fun _ => map_intCast ..

private theorem dom (T : X → ℤ) (t : ℕ+) (v : F.Pl) (L : Layout Site X) (i) :
    (P.hot t v i).price.val L (asInt _ T) ≤
      P.cold.price.val L (asInt _ T) := by
  have h : ∀ x, ‖v.2 (asInt F T x)‖ ≤ 1 := by
    intro x
    rw [asInt, map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one ..
  have k := P.hot_dom L (asInt F T) t v i h
  rwa [cast_asInt] at k

private def loss (T : X → ℤ) (L : Layout Site X) {t : ℕ+} {p : Nat.Primes} (H : Hot p t) : ℝ :=
  P.cold.price.real L (asInt _ T) - H.price.real L (asInt _ T)

variable (T : X → ℤ) (hT : T ≠ 0)
include hT

private theorem loss_on (t : ℕ+) (v : F.Pl) (L : Layout Site X) :
    Mean.Bounded (fun i => loss P T L (P.hot t v i)) ∧
    ∀ i, 0 ≤ loss P T L (P.hot t v i) := by
  refine ⟨(Mean.Bounded.const _).sub (P.bounded_hot ..), fun i => sub_nonneg.mpr ?_⟩
  rw [← WithBot.coe_le_coe, ← P.cold.price.val_eq_real _ (asInt_ne _ hT),
    ← (P.hot t v i).price.val_eq_real _ (asInt_ne _ hT)]
  exact dom ..

omit hT in
private theorem fee_bound (t : ℕ+) (r : ℝ) :
    (tariff t).charge r ≤ ↑(Real.log r / t) := by
  unfold HeckeWeil.T.Tariff.charge ExtendedRiemannHypothesis.logBot
  split
  · exact bot_le
  · rw [ExtendedRiemannHypothesis.scaleBot_coe]
    exact WithBot.coe_le_coe.mpr (le_of_eq (inv_mul_eq_div ..))

private theorem warm_bound (t : ℕ+) (σ : Arch F) (L : Layout Site X) :
    (P.arch t σ).avg (fun i => (P.warm t σ i).real L (σ ∘ asInt F T)) -
        P.cold.price.real L (asInt _ T) ≤
      Real.log ((tariff 1).F (asInt ℂ T)) / t := by
  rw [sub_le_iff_le_add', cast_asInt]
  refine (P.arch t σ).le_const (P.bounded_warm ..) fun i => ?_
  have h := P.warm_dom L (asInt F T) t σ i
  rw [cast_asInt] at h
  rw [← WithBot.coe_le_coe, WithBot.coe_add, (P.warm t σ i).general.coe_real _ (asInt_ne _ hT),
    ← P.cold.price.val_eq_real _ (asInt_ne _ hT)]
  exact h.trans (add_le_add le_rfl (fee_bound ..))

private theorem loss_budget :
    ∃ C : ℝ, ∀ (v : F.Pl) (t : ℕ+) (L : Layout Site X),
      (P.fin t v).avg (fun i => loss P T L (P.hot t v i)) ≤ C / t := by
  classical
  refine ⟨∑ _ : Arch F, Real.log ((tariff 1).F (asInt ℂ T)), fun v t L => ?_⟩
  have h := P.pf L (asInt F T) (fun _ => isIntegral_intCast _) t {v}
  rw [Finset.sum_singleton, cast_asInt] at h
  unfold loss
  rw [Mean.sub, Mean.const, Finset.sum_div]
  exact h.trans (Finset.sum_le_sum fun σ _ => warm_bound P T hT t σ L)

end Gap

namespace Stock

variable {B : Bench} (S : Stock B) {X : Type} [Finite X]

private def u (B : Bench) (l : Gear) (i : Time) : ℝ := B.fuel i.n / l

private theorem upos (B : Bench) (l : Gear) (i : Time) : 0 < u B l i :=
  div_pos (B.fuel_pos _) l.2

private def layout (L : Layout Arena2 X) (B : Bench) (l : Gear) (i : Time) : Layout Site X :=
  L.map fun z => loc (u B l i • z)

private theorem loss_zero (T : X → ℤ) (hT : T ≠ 0) (v : B.V)
    (s : S.run.sample v) (L : Time → Layout Site X) :
    Tendsto (fun x : Raw v => loss S.pf T (L x.1) x.2) (S.run.filter v s).toFilter (𝓝 0) := by
  refine S.tends_zero (.of_forall fun i => loss_on S.pf T hT i.t v (L i)) ?_ s
  obtain ⟨C,h⟩ := loss_budget S.pf T hT
  refine squeeze_zero ?_ (fun i => h v i.t (L i))
    ((tendsto_real.comp Time.tendsto_t).const_div_atTop C)
  intro i
  obtain ⟨hb,h0⟩ := loss_on S.pf T hT i.t v (L i)
  exact (S.pf.fin _ _).ge_const hb h0

variable (Q : Basecoat)
  (hQ : ∀ {X : Type} [Finite X] (L : Layout Arena2 X) (T : X → ℚ),
    S.pf.cold.price.val (L.map loc) (Rat.castHom B.F ∘ T) = Q.base.val L T)
include hQ

private theorem cold (L : Layout Arena2 X) (T : X → ℤ) (l : Gear) (i : Time) :
    S.pf.cold.price.val (layout L B l i) (asInt _ T) =
      ExtendedRiemannHypothesis.scaleBot (u B l i) (Q.base.val L (asInt _ T)) := by
  have e : (fun z => loc (u B l i • z)) = (u B l i • ·) ∘ loc :=
    funext fun z => loc_smul _ z
  rw [layout, e, Layout.map_comp, S.pf.cold.hom _ _ (upos ..),
    ← hQ, cast_asInt]

omit hQ in
private theorem hot (L : Layout Arena2 X) (T : X → ℤ) (v : B.V) (l : Gear) (x : Raw v) :
    x.2.price.val (layout L B l x.1) (asInt _ T) =
      ExtendedRiemannHypothesis.scaleBot (u B l x.1) ((S.price v l x).val L (asInt _ T)) :=
  (S.ok v l x).val L (asInt _ T)

private theorem loss_eq (L : Layout Arena2 X) (T : X → ℤ) (hT : T ≠ 0)
    (v : B.V) (l : Gear) (x : Raw v) :
    Q.base.real L (asInt _ T) - loss S.pf T (layout L B l x.1) x.2 / u B l x.1 =
      (S.price v l x).real L (asInt _ T) := by
  have e := S.cold Q hQ L T l x.1
  have f := S.hot L T v l x
  rw [S.pf.cold.price.val_eq_real _ (asInt_ne _ hT), ← real_coe Q.base _ (asInt_ne _ hT),
    ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_eq_coe] at e
  rw [x.2.price.val_eq_real _ (asInt_ne _ hT), ← real_coe _ _ (asInt_ne _ hT),
    ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_eq_coe] at f
  rw [loss, e, f, ← mul_sub, mul_div_cancel_left₀ _ (upos ..).ne', sub_sub_cancel]

omit hQ in
private theorem real_zero {K : Type} [Field K] {D : HeckeWeil.T.Tariff K}
    (P : HeckeWeil.T.Price Arena2 D) (L : Layout Arena2 X) :
    P.real L (asInt _ 0) = 0 := by
  rw [HeckeWeil.T.Price.real, P.val_eq_bot.mpr (by ext; simp [asInt])]
  rfl

private theorem frosty (v : B.V) (l : Gear) (s : S.run.sample v) :
    Frost (S.run.filter v s).toFilter (fun x : Raw v => B.tariff v l x.1) (S.price v l) Q.base where
  scalar _ _ := by
    rw [← zero_mul (Real.log _)]
    exact (tendsto_const_nhds.div_atTop (B.tendsto_rate.comp (S.projects_time s))).mul_const _
  tends L T := by
    by_cases hT : T = 0
    · subst T; simp_rw [real_zero]; exact tendsto_const_nhds
    have hu : Tendsto (fun x : Raw v => u B l x.1) (S.run.filter v s).toFilter atTop :=
      ((tendsto_feed B.grid B.size).comp (Time.tendsto_n.comp (S.projects_time s))).atTop_div_const l.2
    rw [← sub_zero (Q.base.real ..)]
    exact (tendsto_const_nhds.sub ((S.loss_zero T hT v s (layout L B l)).div_atTop hu)).congr
      (S.loss_eq Q hQ L T hT v l)
  le := by
    filter_upwards [S.image s] with x hx X _ L T
    rw [← ExtendedRiemannHypothesis.scaleBot_le_scaleBot (upos B l x.1), ← S.cold Q hQ, ← S.hot]
    obtain ⟨j,e⟩ := hx
    rw [← e]
    exact dom ..

omit hQ

private theorem tune {I : Type*} {K : Type} [Field K] [CharZero K]
    (c : Canvas I K) (p : Backdrop) (h : Frost c.U c.tariff c.price p) :
    c.Tuned p := by
  intro G T
  unfold Canvas.score
  by_cases ht : T = 0
  · subst T
    rw [show (fun x : G => (((0 : G → ℚ) x) : K)) = 0 by ext; simp]
    simp_rw [HeckeWeil.T.Price.sc_zero]
    exact Cost.mkB_bot _
  · have hk : (fun x => (T x : K)) ≠ 0 := fun e =>
      ht (funext fun x => Rat.cast_eq_zero (α := K) |>.mp (congrFun e x))
    rw [← p.coe_sc G.sep G.score ht]
    simp_rw [← HeckeWeil.T.Price.coe_sc _ G.sep G.score hk]
    rw [Cost.mkB_coe, Cost.mk_eq_real.mpr (h.scored G.sep G.valid T ht)]
    rfl

/-- Common rational cold price for the run. -/
public theorem tuned [Convert] : ∃ P : Basecoat, S.run.Tuned P.base := by
  obtain ⟨P,h⟩ := coat S.pf.cold
  exact ⟨P, fun v l s => tune (S.run.cv v l s) _ (S.frosty P h v l s)⟩

end Stock
end OAI.NumberTheory.BSD.C02.Rehearsal
