module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Cloud

/-! # Menus on TPM clouds -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K : Type} [Field K]

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Deck E}

open PF

variable (m : Menu D.S K) (c : Card D.S K)
    {v : Flavor K} {t : ℕ+}

namespace Primer
variable (P : Primer D K)

-- Use P as first argument even though m is earlier section variable by spelling explicitly
def merit (P : Primer D K) (c : Card D.S K) (t : ℕ+) :=
  c.score t + c.rate * P.cost ((c.round t).lay.map c.site) (c.round t).tensor

def play (P : Primer D K) (m : Menu D.S K) (t : ℕ+) :=
  ⨆ a : Option m.I, a.elim m.floor (fun i => P.merit (m.card i) t)

lemma option_le_play (a : Option m.I) :
    a.elim m.floor (fun i => P.merit (m.card i) t) ≤ P.play m t :=
  le_ciSup (Set.finite_range (fun a : Option m.I =>
    a.elim m.floor (fun i => P.merit (m.card i) t))).bddAbove a

lemma floor_le_play : m.floor ≤ P.play m t := by
  exact P.option_le_play m none

lemma merit_le_play (i : m.I) : P.merit (m.card i) t ≤ P.play m t := by
  exact P.option_le_play m (some i)

lemma merit_scale (r : ℝ) (hr : 0 < r) :
    P.merit (c.scale r hr) t = P.merit c t := by
  change c.score t + c.rate / r * P.cold.real
    ((c.round t).lay.map ((r • ·) ∘ c.site)) (P.σ₀ ∘ (c.round t).tensor) = _
  unfold merit cost
  rw [Layout.map_comp, P.hom _ _ hr, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

lemma play_scale (r : ℝ) (hr : 0 < r) :
    P.play (m.scale r hr) t = P.play m t := by
  simp only [play, Menu.scale, merit_scale]

lemma winner :
    P.play m t = m.floor ∨ ∃ i, P.play m t = P.merit (m.card i) t := by
  obtain ⟨_ | i, h⟩ := exists_eq_ciSup_of_finite
    (f := fun a : Option m.I => a.elim m.floor (fun i => P.merit (m.card i) t))
  · exact .inl h.symm
  · exact .inr ⟨i,h.symm⟩
end Primer

namespace Panel
variable {P : Primer D K}

/-- Panel pricing a card. -/
def merit (p : Panel P v t) (c : Card D.S K) :=
  c.score t + c.rate * p.cost ((c.round t).lay.map c.site) (c.round t).tensor

def play (p : Panel P v t) (m : Menu D.S K) :=
  m.play (v.emb P.σ₀) p.state

lemma floor_le_play (p : Panel P v t) : m.floor ≤ p.play m :=
  m.floor_le _ _

lemma merit_le_play (p : Panel P v t) (i : m.I) : p.merit (m.card i) ≤ p.play m :=
  m.card_le (v.emb P.σ₀) p.state i

lemma play_le (p : Panel P v t) {r} (hf : m.floor ≤ r)
    (h : ∀ i, p.merit (m.card i) ≤ r) : p.play m ≤ r :=
  m.play_le _ _ hf h

lemma cold_play (p : Panel P .cold t) : p.play m = P.play m t := by
  change (⨆ a : Option m.I, a.elim m.floor (fun i => p.merit (m.card i))) = _
  simp only [Primer.play, Primer.merit, merit, cold_cost]

lemma play_fin {q : FinPlace K} (p : Panel P (.fin q) t) : p.play m ≤ P.play m t := by
  refine p.play_le m (P.floor_le_play m) (fun i => le_trans ?_ (P.merit_le_play m i))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (p.cost_dom_fin _ ((m.card i).round t).integral) (m.card i).pos.le)

variable {u : Ultrafilter ℕ+}

lemma merit_arch (P : Primer D K) (hu : u.toFilter ≤ atTop)
    (σ : Arch K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u.toFilter, ∀ p : Panel P (.arch σ) t,
      p.merit c ≤ P.merit (c.pay 1) t + ε := by
  obtain ⟨C,hC⟩ := c.format
  have hz := ((log_div_zero hu).const_mul C).const_mul c.rate
  rw [mul_zero, mul_zero] at hz
  filter_upwards [(cofinal_nat hu).eventually c.arch, (cofinal_nat hu).eventually hC,
    hz.eventually (gt_mem_nhds hε)] with t ht hf he p
  have hl : c.rate * (Real.log (Nat.card (c.round t).X) / t) ≤ ε := by
    apply le_trans _ (le_of_lt he)
    rw [← mul_div_assoc C]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hf (by positivity)) c.pos.le
  unfold merit
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (p.cost_dom_arch _ (c.round t).nonzero (ht σ)) c.pos.le)) ?_
  rw [mul_add, mul_add, mul_div_cancel₀ _ c.pos.ne', ← add_assoc]
  refine add_le_add ?_ hl
  rw [show P.merit (c.pay 1) t = (c.score t + 1 * c.bill) +
    c.rate * P.cost ((c.round t).lay.map c.site) (c.round t).tensor from rfl,
    one_mul, add_assoc, add_comm c.bill]

lemma play_arch (P : Primer D K) (hu : u.toFilter ≤ atTop)
    (σ : Arch K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u.toFilter, ∀ p : Panel P (.arch σ) t,
      p.play m ≤ P.play (m.pay 1) t + ε := by
  filter_upwards [eventually_all.mpr (fun i => merit_arch (m.card i) P hu σ hε)] with t ht p
  exact p.play_le m ((P.floor_le_play (m.pay 1)).trans (le_add_of_nonneg_right hε.le))
    fun i => (ht i p).trans (add_le_add (P.merit_le_play (m.pay 1) i) le_rfl)
end Panel

variable [NumberField K]
namespace Board
variable (B : Board D K)

lemma bounded_merit (v : Flavor K) (t) :
    Mean.Bounded (fun p : B.Panel v t => p.merit c) :=
  (Mean.Bounded.const _).add ((B.bounded_cost ..).const_mul _)

lemma bounded_play (v : Flavor K) (t) :
    Mean.Bounded (fun p : B.Panel v t => p.play m) := by
  choose f hf using fun i => B.bounded_merit (m.card i) v t
  obtain ⟨z,hz⟩ := (Set.finite_range f).bddAbove
  exact Mean.Bounded.sandwich (.const m.floor) (.const (max m.floor z))
    (fun p => p.floor_le_play m)
    (fun p => p.play_le m (le_max_left ..) (fun i =>
      (abs_le.mp (hf i p)).2.trans
        ((hz (Set.mem_range_self _)).trans (le_max_right ..))))

def payback (B : Board D K) (m : Menu D.S K) (v : Flavor K) (t : ℕ+) :=
  (B.μ v t).avg (fun p => p.play m)

lemma pf_merit (t : ℕ+) (s : Finset (FinPlace K)) :
    ∑ q ∈ s, (B.merit c t - (B.μ (.fin q) t).avg (fun p => p.merit c)) ≤
      ∑ σ, ((B.μ (.arch σ) t).avg (fun p => p.merit c) - B.merit c t) := by
  simp only [Primer.merit, TPM.Panel.merit, Mean.add, Mean.const, Mean.const_mul,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (B.pf t s _ _ (c.round t).integral) c.pos.le

lemma pf_play (t : ℕ+) (s : Finset (FinPlace K)) :
    ∑ q ∈ s, (B.play m t - B.payback m (.fin q) t) ≤
      ∑ σ, (B.payback m (.arch σ) t - B.play m t) := by
  rcases B.winner (t := t) m with h|⟨i,h⟩
  · rw [h]
    have low v : m.floor ≤ B.payback m v t :=
      (B.μ v t).ge_const (B.bounded_play ..) fun p => p.floor_le_play m
    exact le_trans (Finset.sum_nonpos fun _ _ => sub_nonpos.mpr (low _))
      (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (low _))
  · rw [h]
    have low v : (B.μ v t).avg (fun p => p.merit (m.card i)) ≤ B.payback m v t :=
      (B.μ v t).mono (B.bounded_merit ..) (B.bounded_play ..)
        fun p => p.merit_le_play m i
    exact le_trans (Finset.sum_le_sum fun _ _ => sub_le_sub le_rfl (low _))
      ((B.pf_merit (m.card i) t s).trans
        (Finset.sum_le_sum fun _ _ => sub_le_sub (low _) le_rfl))
end Board

variable {B : Board D K} {u : Ultrafilter ℕ+} (C : Cloud B u)

def Sample.eval (s : Sample B u v) (m : Menu D.S K) :=
  m.eval (v.emb B.σ₀) s.rep

lemma Sample.tendsto_eval (s : Sample B u v) :
    Tendsto (fun i : B.Packet v => i.2.play m) s.f (𝓝 (s.eval m)) :=
  s.tendsto_play m

lemma Sample.tendsto_coldPlay (s : Sample B u .cold) :
    Tendsto (B.play m) u (𝓝 (s.eval m)) := by
  rw [show u.toFilter = Filter.map Sigma.fst s.f.toFilter from
    congrArg Ultrafilter.toFilter s.fst.symm, tendsto_map'_iff]
  exact (s.tendsto_eval m).congr fun i => i.2.cold_play m

namespace Cloud

def eval (C : Cloud B u) (v : Flavor K) (m : Menu D.S K) :=
  (C.mean v).avg (fun s => s.eval m)

lemma eval_cold (s : Sample B u .cold) :
    s.eval m = C.eval .cold m := by
  unfold eval
  have h y := tendsto_nhds_unique (Sample.tendsto_coldPlay m y) (s.tendsto_coldPlay m)
  simp only [h, Mean.const]

lemma tendsto_coldPlay :
    Tendsto (B.play m) u (𝓝 (C.eval .cold m)) := by
  obtain ⟨s⟩ := (C.mean .cold).nonempty
  rw [← C.eval_cold m s]
  exact s.tendsto_coldPlay m

include C in
lemma controlled_play (v : Flavor K) :
    Controlled u (fun i : B.Packet v => i.2.play m) := by
  suffices h : ∃ c, ∀ᶠ t in u.toFilter, ∀ p : B.Panel v t, p.play m ≤ c by
    obtain ⟨c,hc⟩ := h
    exact ⟨max (-m.floor) c, hc.mono fun _ ht p => abs_le.mpr
      ⟨(neg_le.mp (le_max_left _ _)).trans (p.floor_le_play m),
        (ht p).trans (le_max_right ..)⟩⟩
  have hi (m' : Menu D.S K) :
      ∀ᶠ t in u.toFilter, B.play m' t ≤ C.eval .cold m' + 1 :=
    (C.tendsto_coldPlay m').eventually (ge_mem_nhds (lt_add_one _))
  cases v with
  | cold => exact ⟨_, (hi m).mono fun _ ht p => (p.cold_play m).trans_le ht⟩
  | fin q => exact ⟨_, (hi m).mono fun _ ht p => (p.play_fin m).trans ht⟩
  | arch σ =>
    refine ⟨C.eval .cold (m.pay 1) + 1 + 1, ?_⟩
    filter_upwards [hi (m.pay 1), Panel.play_arch m B.toPrimer C.cofinal σ zero_lt_one]
      with t ht h p
    exact (h p).trans (add_le_add ht le_rfl)

lemma tendsto_play_mean (v : Flavor K) :
    Tendsto (B.payback m v) u (𝓝 (C.eval v m)) :=
  C.tendsto_mean (C.controlled_play m v) fun s => s.tendsto_eval m

end Cloud

lemma Sample.eval_le_cold_fin {q : FinPlace K} (s : Sample B u (.fin q)) :
    s.eval m ≤ C.eval .cold m :=
  le_of_tendsto_of_tendsto' (s.tendsto_eval m)
    ((C.tendsto_coldPlay m).comp s.tendsto_u) fun i => i.2.play_fin m

lemma Sample.eval_le_cold_arch {σ : Arch K} (s : Sample B u (.arch σ)) :
    s.eval m ≤ C.eval .cold (m.pay 1) := by
  refine le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto_of_tendsto (s.tendsto_eval m)
      (((C.tendsto_coldPlay (m.pay 1)).comp s.tendsto_u).add_const ε) ?_
  filter_upwards [s.tendsto_u.eventually (Panel.play_arch m B.toPrimer C.cofinal σ hε)]
    with i hi
  exact hi i.2

lemma Sample.bounded_eval :
    Mean.Bounded (fun s : Sample B u v => s.eval m) :=
  (m.bounded _ (v.mode B.σ₀)).comp Sample.rep

namespace Cloud
lemma pf_play (s : Finset (FinPlace K)) :
    ∑ q ∈ s, (C.eval .cold m - C.eval (.fin q) m) ≤
      ∑ σ, (C.eval (.arch σ) m - C.eval .cold m) :=
  le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ fun _ _ => (C.tendsto_coldPlay m).sub (C.tendsto_play_mean m _))
    (tendsto_finsetSum _ fun _ _ => (C.tendsto_play_mean m _).sub (C.tendsto_coldPlay m))
    (fun t => B.pf_play m t s)

lemma eval_scale (r : ℝ) (hr : 0 < r) :
    C.eval .cold (m.scale r hr) = C.eval .cold m :=
  tendsto_nhds_unique
    ((C.tendsto_coldPlay (m.scale r hr)).congr fun _ => B.play_scale m r hr)
    (C.tendsto_coldPlay m)

def table : Table B u where
  toCloud := C
  pf := ⟨{
    toMeans := C.means
    fin := fun m q => (C.mean (.fin q)).le_const (Sample.bounded_eval m)
      fun s => s.eval_le_cold_fin m C
    arch := fun m σ => (C.mean (.arch σ)).le_const (Sample.bounded_eval m)
      fun s => s.eval_le_cold_arch m C
    pf := fun m => C.pf_play m
    scale := fun m => C.eval_scale m
  }, rfl⟩
end Cloud

theorem table_done : TableTheorem := by
  intro E _ _ _ D K _ _ B u hu
  exact (cloud_exists B hu).map Cloud.table

end OAI.NumberTheory.BSD.RADCOM.TPM
