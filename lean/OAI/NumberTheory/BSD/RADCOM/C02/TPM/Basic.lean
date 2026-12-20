module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Sigma
import OAI.NumberTheory.RankCircuits.Place.Basic

/-! # TPM basic facts -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K : Type} [Field K]

namespace OAI.NumberTheory.RankCircuits.Config.Flavor

variable (v : Flavor K)

section
variable (p : FinPlace K) (σ : Arch K) (t : ℕ+)

lemma cold_na : (cold : Flavor K).na = true := rfl
lemma fin_na : (fin p).na = true := rfl
lemma arch_na : (arch σ).na = false := rfl

lemma cold_k : (cold : Flavor K).k = 0 := rfl
lemma fin_k : (fin p).k = 1 := rfl
lemma arch_k : (arch σ).k = 1 := rfl

lemma mode : PF.Mode (v.emb σ) v.av v.na v.k := by
  cases v with
  | cold => exact .cold σ
  | fin p => exact .fin p.2 _ one_pos
  | arch σ' => exact .arch σ' _ one_pos
end

lemma NA_iff : v.NA ↔ v.na := by
  constructor
  · intro h; cases h <;> rfl
  · cases v
    · exact fun _ => .cold
    · exact fun _ => .fin
    · exact fun h => Bool.noConfusion (show false = true from h)

lemma k_nonneg : 0 ≤ v.k := by cases v; exact le_rfl; exact zero_le_one; exact zero_le_one

lemma k_le : v.k ≤ 1 := by cases v; exact zero_le_one; exact le_rfl; exact le_rfl

lemma tariff_arch (t) : (v.tariff t).arch ↔ ¬v.na := by
  cases v
  · exact ⟨False.elim, fun h => (h rfl).elim⟩
  · exact ⟨False.elim, fun h => (h rfl).elim⟩
  · exact ⟨fun _ => Bool.false_ne_true, fun _ => trivial⟩

variable {X : Type}

lemma mass_zero : v.mass (0 : X → v.L) = 0 := by
  simp [mass]

variable [Finite X]

lemma mass_na {T : X → v.L} (hT : T ≠ 0) (hn : v.na)
    {d : ℝ} (h : ∀ x, v.av (T x) ≤ Real.exp d) :
    v.mass T ≤ d := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  have : Nonempty X := ⟨x⟩
  rw [mass, ite_eq_left hn, Real.log_le_iff_le_exp]
  · exact ciSup_le h
  · exact (v.av.pos hx).trans_le (le_ciSup (Set.finite_range (fun x => v.av (T x))).bddAbove x)

lemma mass_le {T : X → v.L} (hT : T ≠ 0)
    {d : ℝ} (h : ∀ x, v.av (T x) ≤ Real.exp d) :
    v.mass T ≤ d + Real.log (Nat.card X) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  have : Nonempty X := ⟨x⟩
  have hc : (1:ℝ) ≤ Nat.card X := by exact_mod_cast Nat.card_pos
  by_cases hn : v.na
  · exact (v.mass_na hT hn h).trans (le_add_of_nonneg_right (Real.log_nonneg hc))
  let := Fintype.ofFinite X
  rw [mass, ite_eq_right hn, finsum_eq_sum_of_fintype, Real.log_le_iff_le_exp,
    Real.exp_add, Real.exp_log (zero_lt_one.trans_le hc)]
  · simpa [Nat.card_eq_fintype_card, mul_comm (Real.exp d)] using
      Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  · exact Finset.sum_pos' (fun _ _ => v.av.nonneg _) ⟨x, Finset.mem_univ x, v.av.pos hx⟩

lemma fin_mass_nonpos (p : FinPlace K) {T : X → K} (hT : ∀ x, IsIntegral ℤ (T x)) :
    (fin p).mass (p.2 ∘ T) ≤ 0 := by
  by_cases h : p.2 ∘ T = 0
  · rw [h, mass_zero]
  apply mass_na _ h rfl
  intro x
  rw [Real.exp_zero]
  exact finEmb_norm_le_one p.2 ⟨T x, hT x⟩

end OAI.NumberTheory.RankCircuits.Config.Flavor

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Deck E}

lemma lift_zero {L X : Type} [Field L] (e : K →+* L) : e ∘ (0 : X → K) = 0 :=
  funext fun _ => map_zero _

lemma lift_ne {L X : Type} [Field L] (e : K →+* L) {T : X → K} (hT : T ≠ 0) : e ∘ T ≠ 0 :=
  fun h => hT (e.injective.comp_left (h.trans (lift_zero e).symm))

variable {v : Flavor K} {t : ℕ+}

namespace Panel
variable {P : Primer D K} (p : Panel P v t)
    {X : Type} [Finite X]

lemma cost_dom (L : Layout D.S.Site X) (T : X → K) :
    p.cost L T ≤ P.cost L T + v.k / (t : ℝ) * v.mass (v.emb P.σ₀ ∘ T) :=
  p.dom L T

lemma cost_dom_fin {q : FinPlace K} (p : Panel P (.fin q) t)
    (L : Layout D.S.Site X) {T : X → K} (hT : ∀ x, IsIntegral ℤ (T x)) :
    p.cost L T ≤ P.cost L T :=
  (p.dom L T).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg zero_le_one (by positivity)) (Flavor.fin_mass_nonpos q hT)))

lemma cost_dom_arch {σ : Arch K} (p : Panel P (.arch σ) t)
    (L : Layout D.S.Site X) {T : X → K} (hT : T ≠ 0)
    {a : ℝ} (h : ∀ x, ‖σ (T x)‖ ≤ Real.exp (t * a)) :
    p.cost L T ≤ P.cost L T + a + Real.log (Nat.card X) / t := by
  have hm := (Flavor.arch σ).mass_le (lift_ne σ hT) h
  refine (p.cost_dom L T).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (div_nonneg zero_le_one (by positivity)))).trans_eq ?_)
  have : (t : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma cold_real (p : Panel P .cold t) (L : Layout D.S.Site X) (T) :
    p.price.real L T = P.cold.real L T :=
  p.cold rfl L T

lemma cold_cost (p : Panel P .cold t) (L : Layout D.S.Site X) (T) :
    p.cost L T = P.cost L T :=
  p.cold_real _ _

lemma core_dist (x y : ℝ) :
    p.price.dist (D.S.core x) (D.S.core y) = Dist.dist x y +
      (if v.na then 0 else 1 / (t : ℝ)) := by
  rw [← D.a.site_xy_zero, ← D.a.site_xy_zero, p.dist,
    WithLp.prod_dist_eq_of_L2]
  simp [Scene.xy, Real.sqrt_sq dist_nonneg]

@[simp] lemma state_t : p.state.t = (t : ℕ) := rfl

lemma state_price : p.state.price = p.price := rfl

end Panel

variable [NumberField K] {B : Board D K} {u : Ultrafilter ℕ+}

lemma Board.bounded_cost (B : Board D K) (v : Flavor K) (t : ℕ+)
    {X : Type} [Finite X] (L : Layout D.S.Site X) (T) :
    Mean.Bounded (fun p : B.Panel v t => p.cost L T) :=
  B.bounded _ _ _ _

namespace Sample
variable (s : Sample B u v)

lemma tendsto_u : Tendsto Sigma.fst s.f.toFilter u.toFilter := by
  change (s.f.map Sigma.fst).toFilter ≤ _
  rw [s.fst]

lemma tendsto_rep : Tendsto (fun i : B.Packet v => i.2.state) s.f s.rep.f := le_rfl

lemma eventually_rep {P : _ → Prop} :
    (∀ᶠ x in s.rep.f, P x) ↔ ∀ᶠ i in s.f.toFilter, P i.2.state :=
  Iff.rfl

lemma tendsto_nat : Tendsto (fun i : B.Packet v => (i.1 : ℕ)) s.f atTop :=
  s.rep.good.temp.comp s.tendsto_rep

lemma tendsto_real : Tendsto (fun i : B.Packet v => (i.1 : ℝ)) s.f atTop :=
  tendsto_natCast_atTop_atTop.comp s.tendsto_nat

lemma tendsto_play (m : PF.Menu D.S K) :
    Tendsto (fun i : B.Packet v => m.play (v.emb B.σ₀) i.2.state) s.f
      (𝓝 (m.eval (v.emb B.σ₀) s.rep)) :=
  (m.tendsto _ _ (v.mode _)).comp s.tendsto_rep
def typical : Typical u (B.μ v) :=
  ⟨s.f, s.fst, s.nonnull⟩

lemma tendsto_of_controlled {g : B.Packet v → ℝ} (hg : Controlled u g) :
    Tendsto g s.f (𝓝 (limUnder s.f.toFilter g)) :=
  hg.tendsto s.typical

lemma tendsto_zero {g : B.Packet v → ℝ}
    (hb : ∀ᶠ t in u.toFilter, Mean.Bounded (fun p => g ⟨t,p⟩))
    (hn : ∀ᶠ t in u.toFilter, ∀ p, 0 ≤ g ⟨t,p⟩)
    (hz : Tendsto (fun t => (B.μ v t).avg (fun p => g ⟨t,p⟩)) u (𝓝 0)) :
    Tendsto g s.f (𝓝 0) :=
  s.typical.tendsto_zero hb hn hz

end Sample

lemma Controlled.sample_bounded {g : B.Packet v → ℝ} (hg : Controlled u g) :
    Mean.Bounded (fun s : Sample B u v => limUnder s.f.toFilter g) :=
  (hg.lim_bounded _).comp Sample.typical

lemma Cloud.tendsto_mean (C : Cloud B u) {g : B.Packet v → ℝ} (hg : Controlled u g)
    {h : Sample B u v → ℝ} (hs : ∀ s : Sample B u v, Tendsto g s.f (𝓝 (h s))) :
    Tendsto (fun t => (B.μ v t).avg (fun p => g ⟨t,p⟩)) u (𝓝 ((C.mean v).avg h)) := by
  simpa only [(hs _).limUnder_eq] using C.disintegrate v g hg

end OAI.NumberTheory.BSD.RADCOM.TPM
