module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Ask
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Mist

/-!
# Branch laws

Construct by cash-completion on Folio requests, using the jet length
formula. Any licit depth can be approximated by converting masked
truncations; all laws pass to the limit (with common masks).
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

open Witt NumberField

variable {S : Scene} (F : Frame S)
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (σ : K →+* Cp p)
  {α : Type} [Finite α] [Nonempty α]
  (x : F.M) (f : α → 𝓞 K) (q : ℕ)

def toll (g h : F.M → ℝ) : ℝ := q * ∫ u, ((h u)⁺ - (g u)⁺)⁺ ∂Λ _

lemma int_toll {g h : F.M → ℝ} (i : Licit g) (j : Licit h) :
    Integrable (fun u => ((h u)⁺ - (g u)⁺)⁺) (Λ _) :=
  (Integrable.sub j i).pos_part

lemma toll_le {g h k : F.M → ℝ} (i : Licit g) (j : Licit h) (m : Licit k)
    (a : ∀ᵐ u ∂Λ _, h u ≤ (k u)⁺) :
    toll F q g h ≤ toll F q g k :=
  mul_le_mul_of_nonneg_left (integral_mono_ae (int_toll _ i j) (int_toll _ i m)
    (a.mono fun _ hu => posPart_mono
      (sub_le_sub_right (max_le hu (posPart_nonneg _)) _))) (Nat.cast_nonneg _)

@[simp] lemma toll_self (g : F.M → ℝ) : toll F q g g = 0 := by simp [toll]

structure Conv (rs) (g : F.M → ℝ) : Prop where
  ok : Licit g
  ker : ∀ᵐ u ∂Λ _, (Rows.uniform rs (g u)).ker = jet σ 0 q (g u)

section
variable [JetRowAPI]

lemma path_fee (a b : ℝ) :
    colength (jet σ 0 q a ⊓ jet σ 0 q b) - colength (jet σ 0 q a) =
      q * (b⁺ - a⁺)⁺ := by
  rcases le_total a b with e|e
  · rw [inf_eq_right.mpr (jet_anti σ _ _ e), JetRowAPI.length, JetRowAPI.length,
      ← mul_sub, posPart_eq_self.mpr (sub_nonneg.mpr (posPart_mono e))]
    rfl
  · rw [inf_eq_left.mpr (jet_anti σ _ _ e), sub_self,
      posPart_eq_zero.mpr (sub_nonpos.mpr (posPart_mono e)), mul_zero]

variable [PayAPI]

lemma path_pay {rs ss g h} (a : Conv F σ q rs g) (b : Conv F σ q ss h) :
    roll F x f rs g + roll F x f ss h ≤ roll F x f rs g + cash (toll F q g h) := by
  refine (PayAPI.pay F x f (.uniform _ a.ok) (.uniform _ b.ok)).trans ?_
  refine add_le_add_right (cash_le_cash (le_of_eq ?_)) _
  rw [toll, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [a.ker,b.ker] with u ha hb
  rw [Folio.eval_uniform, Folio.eval_uniform, Rows.len, Rows.len, Rows.ker_append, ha, hb]
  exact path_fee σ q _ _

def bids (h : F.M → ℝ) : Set (Ledger S p α) :=
  {l | ∃ rs g, Licit g ∧
    (∀ᵐ u ∂Λ F.M, g u ≤ (h u)⁺ ∧ (Rows.uniform rs (g u)).ker = jet σ 0 q (g u)) ∧
    l = ask F x f (Folio.uniform rs g)}

lemma path_limit {h : F.M → ℝ} (i : Licit h)
    {rs : ℕ → List (Row p (𝓞 K))} {g : ℕ → F.M → ℝ}
    (a : ∀ n, Conv F σ q (rs n) (g n)) (b : ∀ n u, g n u ≤ (h u)⁺)
    (lim : Tendsto (fun n => toll F q (g n) h) atTop (𝓝 0)) :
    Tendsto (fun n => roll F x f (rs n) (g n)) atTop (𝓝 (branch F σ x f q h)) := by
  let l n := roll F x f (rs n) (g n)
  have mem (n) : l n ∈ bids F σ x f q h :=
    ⟨_,_,(a n).ok, (a n).ker.mono fun _ e => ⟨b _ _,e⟩, rfl⟩
  have bid (n) {L} (hl : L ∈ bids F σ x f q h) :
      L ≤ l n + cash (toll F q (g n) h) := by
    obtain ⟨ss,k,j,w,rfl⟩ := hl
    refine le_trans (le_add_of_nonneg_left (token_nn (roll F x f (rs n) (g n)))) ?_
    refine (path_pay F σ x f q (a n) ⟨j,w.mono fun _ hu => hu.2⟩).trans ?_
    exact add_le_add_right (cash_le_cash (toll_le F q (a n).ok j i (w.mono fun _ hu => hu.1))) _

  have c : CauchySeq l := by
    refine cauchy_fog.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds hε))
    exact ⟨n,fun k hk m hm => ⟨
      (bid m (mem k)).trans (add_le_add_right (cash_le_cash (hn m hm)) _),
      (bid k (mem m)).trans (add_le_add_right (cash_le_cash (hn k hk)) _)⟩⟩
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete c
  have lub : IsLUB (bids F σ x f q h) z := by
    refine ⟨fun L hl => ?_, fun L hl => le_of_tendsto' hz (fun n => hl (mem n))⟩
    simpa using ge_of_tendsto' (hz.add (continuous_cash.continuousAt.tendsto.comp lim))
      (fun n => bid n hl)
  have lub' : IsLUB (bids F σ x f q h) (branch F σ x f q h) :=
    chooseToken_spec ⟨z, lub, token_of_tendsto hz (.of_forall fun _ => inferInstance)⟩
  rwa [lub'.unique lub]

lemma path_conversion {rs h} (a : Conv F σ q rs h) :
    branch F σ x f q h = roll F x f rs h :=
  tendsto_nhds_unique (path_limit F σ x f q a.ok (fun _ => a)
    (fun _ _ => le_posPart _) (by simp)) tendsto_const_nhds

end

def cutDepth (r : F.M → ℝ) (n : ℕ) (g : F.M → ℝ) (u : F.M) :=
  if (r u)⁺ ≤ n then g u else 0

structure Screen (r g : F.M → ℝ) : Prop where
  i : Licit r
  j : Licit g
  le : g ≤ r

namespace Screen
variable {F} {r g h : F.M → ℝ}

lemma one (j : Licit g) : Screen F g g := ⟨j,j,le_rfl⟩
lemma l (j : Licit g) (k : Licit h) : Screen F (fun u => max (g u) (h u)) g :=
  ⟨j.max k,j,fun _ => le_max_left ..⟩
lemma rgt (j : Licit g) (k : Licit h) : Screen F (fun u => max (g u) (h u)) h :=
  ⟨j.max k,k,fun _ => le_max_right ..⟩

variable (s : Screen F r g)
include s

lemma cut (n : ℕ) : Licit (cutDepth F r n g) := by
  have m : NullMeasurableSet {u | (r u)⁺ ≤ n} (Λ _) :=
    nullMeasurableSet_le (Integrable.aemeasurable s.i) aemeasurable_const
  refine (Integrable.indicator₀ s.j m).congr ?_
  filter_upwards with u
  by_cases h : (r u)⁺ ≤ n <;> simp [Set.indicator, h, cutDepth]

lemma fade :
    Tendsto (fun n => toll F q (cutDepth F r n g) g) atTop (𝓝 0) := by
  unfold toll
  rw [← mul_zero (q:ℝ)]
  refine Tendsto.const_mul _ ?_
  rw [← integral_zero (μ := Λ F.M) _ ℝ]
  refine tendsto_integral_of_dominated_convergence (fun u => (g u)⁺)
    (fun n => (int_toll F (s.cut n) s.j).aestronglyMeasurable) s.j ?_ ?_
  · exact fun _ => .of_forall fun _ =>
      (Real.norm_of_nonneg (posPart_nonneg _)).trans_le
        (max_le (sub_le_self _ (posPart_nonneg _)) (posPart_nonneg _))
  · filter_upwards with u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r u)⁺)]
      with n hn
    change (r u)⁺ ≤ (n:ℝ) at hn
    simp [cutDepth, hn]
end Screen

variable [JetRowAPI]

def trunk (n : ℕ) := (exists_jet_rows σ q n).choose

namespace Screen
variable {F} {r g : F.M → ℝ}

lemma app (s : Screen F r g) (n : ℕ) :
    Conv F σ q (trunk σ q n) (cutDepth F r n g) := by
  refine ⟨s.cut n, .of_forall fun u => (exists_jet_rows σ q n).choose_spec _ ?_⟩
  unfold cutDepth
  split
  next e => exact ((s.le u).trans (le_posPart _)).trans e
  exact Nat.cast_nonneg _

lemma lim [PayAPI] (s : Screen F r g) :
    Tendsto (fun n => roll F x f (trunk σ q n) (cutDepth F r n g))
      atTop (𝓝 (branch F σ x f q g)) :=
  path_limit F σ x f q s.j (s.app σ q)
    (fun n u => by unfold cutDepth; split; exact le_posPart _; exact posPart_nonneg _) (s.fade q)
end Screen

omit [JetRowAPI] [NumberField K] [IsGalois ℚ K] in
lemma path_anti {q k : ℕ} (e : q ≤ k) (a : ℝ) :
    jet σ 0 k a ≤ jet σ 0 q a := by
  suffices jetIdeal σ 0 k a ≤ jetIdeal σ 0 q a from fun _ h => this h
  exact iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
    sup_le_sup (Ideal.pow_le_pow_right e) le_rfl

variable [PayAPI] {g h : F.M → ℝ}

lemma tree_step {q k : ℕ} (e : q ≤ k) (i : Licit g) :
    branch F σ x f q g ≤ branch F σ x f k g := by
  have s := Screen.one i
  refine le_of_tendsto_of_tendsto' (s.lim σ x f q) (s.lim σ x f k) fun n => ?_
  refine ask_weaken F x f (.uniform _ (s.cut n)) (.uniform _ (s.cut n)) ?_
  filter_upwards [(s.app σ k n).ker, (s.app σ q n).ker] with u a b
  rw [Folio.eval_uniform, Folio.eval_uniform, a, b]
  exact path_anti σ e _

lemma tree_pay (i : Licit g) (j : Licit h) :
    branch F σ x f q g + branch F σ x f q h ≤
      branch F σ x f q g + cash (toll F q g h) := by
  have l := Screen.l i j
  have r := Screen.rgt i j
  refine le_of_tendsto_of_tendsto' ((l.lim σ x f q).add (r.lim σ x f q))
    ((l.lim σ x f q).add tendsto_const_nhds) fun n => ?_
  refine (path_pay F σ x f q (l.app σ q n) (r.app σ q n)).trans
    (add_le_add_right (cash_le_cash (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) _)
  refine integral_mono (int_toll F (l.cut n) (r.cut n)) (int_toll F i j) ?_
  intro u
  dsimp only [cutDepth]
  split
  · exact le_rfl
  · rw [sub_self, posPart_zero]; exact posPart_nonneg _

lemma tree_mono (i : Licit g) (j : Licit h) (a : ∀ᵐ u ∂Λ _, g u ≤ (h u)⁺) :
    branch F σ x f q g ≤ branch F σ x f q h := by
  refine (le_add_of_nonneg_left (token_nn _)).trans ((tree_pay F σ x f q j i).trans ?_)
  simpa using add_le_add_right (cash_le_cash (toll_le F q j i j a)) (branch F σ x f q h)


variable [Dusk.DigitAPI]

lemma tree_zero : branch F σ x f q 0 = stamp S p (F.site x) f := by
  obtain ⟨rs,e⟩ := exists_jet_rows σ q 0
  apply Eq.trans _ (roll_zero F x f rs)
  exact path_conversion F σ x f q ⟨.zero, .of_forall fun _ => e 0 le_rfl⟩

lemma tree_stamp (i : Licit g) : stamp S p (F.site x) f ≤ branch F σ x f q g := by
  rw [← tree_zero F σ x f q]
  exact tree_mono F σ x f q .zero i (.of_forall fun _ => posPart_nonneg _)

lemma tree_none (i : Licit g) : branch F σ x f 0 g = stamp S p (F.site x) f := by
  refine le_antisymm ?_ (tree_stamp F σ x f 0 i)
  refine (le_add_of_nonneg_left (token_nn _)).trans ((tree_pay F σ x f 0 .zero i).trans ?_)
  simp [toll, tree_zero]

lemma tree_join (i : Licit g) (j : Licit h) :
    branch F σ x f q g + branch F σ x f q h =
      branch F σ x f q (fun u => max (g u) (h u)) := by
  have l := Screen.l i j
  have r := Screen.rgt i j
  refine tendsto_nhds_unique_of_eventuallyEq ((l.lim σ x f q).add (r.lim σ x f q))
    ((Screen.one (i.max j)).lim σ x f q) (.of_forall fun n => ?_)
  refine (roll_join F x f _ (l.cut n) (r.cut n)).trans (congrArg (roll F x f _) ?_)
  funext u
  unfold cutDepth
  split <;> simp

lemma tree_move (y : F.M) (i : Licit g) (j : Licit h)
    (a : ∀ᵐ u ∂Λ _, h u ≤ ((g u)⁺ - ⟪y-x,u⟫)⁺) :
    branch F σ y f q h ≤ branch F σ x f q g + stamp S p (F.site y) f := by
  have l := Screen.l i j
  have r := Screen.rgt i j
  refine le_of_tendsto_of_tendsto' (r.lim σ y f q) ((l.lim σ x f q).add tendsto_const_nhds)
    fun n => roll_move F x f _ y (l.cut n) (r.cut n) ?_
  filter_upwards [a] with u hu
  unfold cutDepth
  split
  · exact hu
  · exact posPart_nonneg _

lemma trees : BranchLaws F σ α where
  conversion x f q _ i _ hc := path_conversion F σ x f q ⟨i,hc⟩
  zero x f q := tree_zero F σ x f q
  none x f _ i := tree_none F σ x f i
  stamp x f q _ i := tree_stamp F σ x f q i
  step x f _ _ h _ i := tree_step F σ x f h i
  mono x f q _ _ i j a := tree_mono F σ x f q i j a
  join x f q _ _ i j := tree_join F σ x f q i j
  pay x f q _ _ i j := tree_pay F σ x f q i j
  move x y f q _ _ i j a := tree_move F σ x f q y i j a
  pre z x f q _ i :=
    tendsto_nhds_unique_of_eventuallyEq
      ((continuous_pre z).continuousAt.tendsto.comp ((Screen.one i).lim σ x f q))
      ((Screen.one i).lim σ x (f ∘ z) q)
      (.of_forall fun n => pre_ask F x z f (.uniform _ ((Screen.one i).cut n)))
  const x a q _ i :=
    tendsto_nhds_unique_of_eventuallyEq ((Screen.one i).lim σ x _ q) tendsto_const_nhds
      (.of_forall fun n => ask_const F x a (.uniform _ ((Screen.one i).cut n)))
  add x f g q _ i :=
    le_of_tendsto_of_tendsto' ((Screen.one i).lim σ x (f+g) q)
      (((Screen.one i).lim σ x f q).add ((Screen.one i).lim σ x g q))
      (fun n => ask_add F x f g (.uniform _ ((Screen.one i).cut n)))
  neg x f q _ i :=
    tendsto_nhds_unique_of_eventuallyEq ((Screen.one i).lim σ x (-f) q)
      ((Screen.one i).lim σ x f q)
      (.of_forall fun n => ask_neg F x f (.uniform _ ((Screen.one i).cut n)))

public theorem branchService : BranchAPI where
  branchLaw F _ _ _ _ _ σ _ _ _ := trees F σ

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
