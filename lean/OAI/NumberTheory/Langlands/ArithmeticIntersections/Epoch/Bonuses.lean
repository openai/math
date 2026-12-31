module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Echo
import OAI.NumberTheory.Langlands.RawPP.Height.HeightZeros
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.CutsShear
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Bonuses on horizons

For a fixed pair of predicates of finite height in the later gauge,
bonuses vanish on all horizons to this gauge  with at most countably
many exceptions. We do not need separability or even countability
of the set of possible queries within a horizon: a single offending
query per bad horizon suffices.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet Filter
open scoped Topology ENNReal

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} (T : Stage G ℝ S)

/-- Joint bonus bound, one query per horizon. -/
theorem bonus_bound (j : ℝ) {a} (p q : S.pred a)
    {κ : Type} [Fintype κ] (i : κ → ℝ) (hi : ∀ k, i k < j)
    (inj : Function.Injective i) (s : κ → Strip G) :
    ENNReal.ofReal (∑ k, (win T j (i k) (s k)).bonus p q) ≤ T.gauge j p + T.gauge j q := by
  have h := T.pays j i (fun k => (s k).cell) (fun k => (s k).age)
    hi (fun k => (s k).pos.le) (fun _ _ hne he => (hne (inj he)).elim) p q
  simp only [one_mul] at h
  exact le_trans le_add_self h

theorem bonus_fresh {i j : ℝ} (hi : i < j) (s : Strip G) {a} (p q : S.pred a)
    (hp : T.gauge j p = 0) (hq : T.gauge j q = 0) :
    (win T j i s).bonus p q ≤ 0 := by
  simpa [hp, hq] using bonus_bound T j p q (fun _ : Unit => i) (fun _ => hi)
    (fun _ _ _ => rfl) (fun _ => s)

theorem bonus_finite (j : ℝ) {a} (p q : S.pred a)
    (hp : T.gauge j p < ∞) (hq : T.gauge j q < ∞) :
    ∀ᶠ i in cocountable, i < j → ∀ s, (win T j i s).bonus p q ≤ 0 := by
  let B := {i | ¬ (i < j → ∀ s, (win T j i s).bonus p q ≤ 0)}
  have bad (i : B) := i.prop
  simp only [B, Set.mem_ofPred_eq, Classical.not_imp, not_forall, not_le] at bad
  choose s hs using fun i => (bad i).2
  let f (i : B) := (win T j i (s i)).bonus p q
  have hf : Summable f := by
    apply summable_of_sum_le (fun i => (hs i).le) (c := (T.gauge j p + T.gauge j q).toReal)
    intro u
    rw [← u.sum_attach, ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hp.ne,hq.ne⟩)]
    exact bonus_bound T j p q (fun i : u => i.val.val) (fun i => (bad _).1)
      (Subtype.val_injective.comp Subtype.val_injective) (fun i => s i.val)
  apply mem_cocountable.mpr
  change B.Countable
  rw [← Set.countable_coe_iff, ← Set.countable_univ_iff]
  exact hf.countable_support.mono fun i _ => (hs i).ne'

end

/-! Exactness from vanishing bonus. -/

section

open bip

variable {C : Ac} {S : RankPP C}

private theorem prod_cancel {a b} {p p' : S.pred a} {q q' : S.pred b}
    (h : S.prod p q = S.prod p' q') : p = p' ∧ q = q' := by
  simp only [pp_chase] at *
  exact ⟨fun x => by simpa using h x 0, fun y => by simpa using h 0 y⟩

private theorem inf_exact {w : S.Window} {a} {p q : S.pred a} (h : w.bonus p q ≤ 0) :
    w.sp (p ⊓ q) = w.sp p ⊓ w.sp q := by
  by_contra hne
  exact (w.dst.strict (lt_of_le_of_ne (w.sp_inf_le ..) hne)).not_ge (sub_nonpos.mp h)

private theorem sup_exact {w : S.Window} {a} {p q : S.pred a} (h : w.bonus p q ≤ 0) :
    w.sp (p ⊔ q) = w.sp p ⊔ w.sp q := by
  by_contra hne
  apply (w.dst.strict (lt_of_le_of_ne (w.le_sp_sup ..) (Ne.symm hne))).ne
  apply add_right_cancel (b := w.dst.len (w.sp p ⊓ w.sp q))
  rw [w.dst.len.sup_add_inf, ← inf_exact h, w.len, w.len, w.len, w.len,
      ← mul_add, ← mul_add, S.len.sup_add_inf]

private theorem exact_terms (L : Filter S.Window) (U : S.Closed)
    (h : ∀ {a} {p q : S.pred a}, U.mem p → U.mem q → ∀ᶠ w in L, w.bonus p q ≤ 0)
    {V : C → Type} (x : ∀ {a}, V a → S.pred a)
    (hx : ∀ {a} (v : V a), U.mem (x v)) {a} (t : PPTerm V a) :
    ∀ᶠ w in L, Exact w t x := by
  have hm {a} (t : PPTerm V a) : U.mem (t.eval x) := by
    induction t with
    | var v => exact hx v
    | top => exact U.top
    | bot => exact U.bot
    | sup _ _ hs ht => exact U.sup hs ht
    | inf _ _ hs ht => exact U.inf hs ht
    | map _ _ ht => exact U.map _ ht
    | pre _ _ ht => exact U.pre _ ht
  have hp {a b} {p : S.pred a} {q : S.pred b} (f : Mor a b) (mp : U.mem p) (mq : U.mem q) :
      ∀ᶠ w in L, w.bonus (S.prod p q) (S.map (shear f).hom (S.prod p q)) ≤ 0 := by
    have h0 : U.mem (S.prod p q) := U.inf (U.pre _ mp) (U.pre _ mq)
    exact h h0 (U.map _ h0)
  unfold Exact
  induction t with
  | var v => exact .of_forall fun _ => rfl
  | top => exact .of_forall fun w => w.sp_top
  | bot => exact .of_forall fun w => w.sp_bot
  | sup s t hs ht =>
    filter_upwards [hs, ht, h (hm s) (hm t)] with w hs ht hb
    rw [PPTerm.eval, PPTerm.eval, sup_exact hb, hs, ht]
  | inf s t hs ht =>
    filter_upwards [hs, ht, h (hm s) (hm t)] with w hs ht hb
    rw [PPTerm.eval, PPTerm.eval, inf_exact hb, hs, ht]
  | map f t ht =>
    filter_upwards [ht, hp f (hm t) U.bot] with w ht hb
    rw [PPTerm.eval, PPTerm.eval, ← ht]
    have e := sup_exact hb
    rw [S.prod_sup_shear, bot_sup_eq, w.sp_prod, w.sp_map_iso, w.sp_prod,
        w.dst.prod_sup_shear, w.sp_bot, bot_sup_eq] at e
    exact (prod_cancel e).2
  | pre f t ht =>
    filter_upwards [ht, hp f U.top (hm t)] with w ht hb
    rw [PPTerm.eval, PPTerm.eval, ← ht]
    have e := inf_exact hb
    rw [S.prod_inf_shear, top_inf_eq, w.sp_prod, w.sp_map_iso, w.sp_prod,
        w.dst.prod_inf_shear, w.sp_top, top_inf_eq] at e
    exact (prod_cancel e).1

attribute [local instance] RankMetric.topologicalLattice

private theorem exact_limit {V : C → Type} {a} (t : PPTerm V a)
    (x : ∀ {a}, V a → S.pred a) (y : ℕ → ∀ {a}, V a → S.pred a)
    (hy : ∀ {a} (v : V a), Tendsto (fun n => y n v) atTop (𝓝 (x v)))
    {w : S.Window} (h : ∀ n, Exact w t (y n)) : Exact w t x := by
  have aux {S : RankPP C} (x : ∀ {a}, V a → S.pred a) (y : ℕ → ∀ {a}, V a → S.pred a)
      (hy : ∀ {a} (v : V a), Tendsto (fun n => y n v) atTop (𝓝 (x v))) {a} (t : PPTerm V a) :
      Tendsto (fun n => t.eval (y n)) atTop (𝓝 (t.eval x)) := by
    induction t with
    | var v => exact hy v
    | top | bot => simp only [PPTerm.eval]; exact tendsto_const_nhds
    | sup _ _ hs ht => exact hs.sup_nhds ht
    | inf _ _ hs ht => exact hs.inf_nhds ht
    | map f _ ht => exact (S.continuous_map f).continuousAt.tendsto.comp ht
    | pre f _ ht => exact (S.continuous_pre f).continuousAt.tendsto.comp ht
  unfold Exact
  apply tendsto_nhds_unique (w.continuous.continuousAt.tendsto.comp (aux x y hy t))
  exact (aux (fun v => w.sp (x v)) (fun n {_} v => w.sp (y n v))
    (fun v => w.continuous.continuousAt.tendsto.comp (hy v)) t).congr (fun n => (h n).symm)

end

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} (T : Stage G ℝ S)


/-- Active slots lie in the closure of finite-height predicates. -/
@[expose] def Active (j : ℝ) : Prop :=
  ∀ p f, T.slot p (.single j f) ∈ closure {v | T.gauge j v < ∞}

private theorem co_all {p : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ i in cocountable, p n i) :
    ∀ᶠ i in cocountable, ∀ n, p n i := by
  apply mem_cocountable.mpr
  refine (Set.countable_iUnion (fun n => mem_cocountable.mp (h n))).mono ?_
  intro x hx
  exact Set.mem_iUnion.mpr (not_forall.mp hx)

theorem active_exact {j : ℝ} (ha : Active T j) : ActiveExact T j := by
  intro κ a t x
  let L : Filter S.Window := cocountable.bind fun i =>
    𝓟 {w | i < j ∧ ∃ s, win T j i s = w}
  have aux (P : S.Window → Prop) :
      (∀ᶠ w in L, P w) ↔ ∀ᶠ i in cocountable, i < j → ∀ s, P (win T j i s) := by
    rw [eventually_bind]
    apply eventually_congr
    exact .of_forall fun _ => ⟨fun h hij s => h ⟨hij,s,rfl⟩, fun h _ ⟨hij,s,e⟩ => e ▸ h hij s⟩
  have hy {a} (v : SlotVar G κ a) : assign T j x v ∈ closure {p | T.gauge j p < ∞} := by
    cases v; apply ha
  choose y hy hy' using fun a v => mem_closure_iff_seq_limit.mp (@hy a v)
  have hx (n : ℕ) : ∀ᶠ w in L, Exact w t (fun v => y _ v n) :=
    exact_terms L (T.gauge j).toHeight.fin
      (fun hp hq => (aux _).mpr (bonus_finite T j _ _ hp hq))
      _ (fun v => hy _ v n) t
  simp only [aux] at hx
  filter_upwards [co_all hx] with i hi hij s
  exact exact_limit t _ (fun n {_} v => y _ v n) (fun v => hy' _ v) (fun n => hi n hij s)

theorem fresh_exact : FreshExact T := by
  intro i j hij s κ a t x
  have h : ∀ᶠ w in pure (win T j i s), Exact w t (assign T i x) := by
    apply exact_terms _ (T.gauge j).toHeight.zeros
    · exact fun hp hq => eventually_pure.mpr (bonus_fresh T hij s _ _ hp hq)
    · rintro a ⟨p,f⟩; exact T.fresh p (x p f) hij
  exact eventually_pure.mp h

theorem fresh_sup {i j : ℝ} (hij : i < j) (s : Strip G) (p : Pack) (f g : Profile G) :
    let w := win T j i s
    w.sp (T.slot p (.single i f) ⊔ T.slot p (.single i g)) =
      w.sp (T.slot p (.single i f)) ⊔ w.sp (T.slot p (.single i g)) :=
  sup_exact (bonus_fresh T hij s _ _ (T.fresh p f hij) (T.fresh p g hij))

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
