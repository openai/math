module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Route

/-! Depth budgets. Package local fee estimates over finitely many places. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Filter
open scoped NNReal

/-- Sufficient width arrows for propagation deeper, with delay gain. -/
structure Mileage (R : Route) (P : Holes → Holes → Prop) (r : ℝ) : Prop where
  cold : P R.cold R.cold
  gain {s t : ℝ} : R.D ≤ s → t ≤ r*s → P (blanket R.S s) (blanket R.S t)

/-- Sufficient width arrows for representing PP's. -/
structure LongTrip (R : Route) (P : Holes → Holes → Prop) (w) (h h' : ℝ≥0) : Prop where
  hot : P (R.hot h) (R.hot h')
  stake : P (R.stake w h) (R.stake w h')
  wide : P (R.wide w h) (R.wide w h')

/-- A rectangular family of eligible moves. Only finitely many places, with
eventual gain at positive depths and no need to quantify reverse bound at negative. -/
def Tickets (S : Finset VPlace) (P : Holes → Holes → Prop) (r : ℝ) : Prop :=
  ∃ ok : VPlace → ℝ → ℝ → Prop,
    (∀ d e, Here S d → Here S e → (∀ v ∈ S, ok v (d v) (e v)) → P d e) ∧
    (∀ v ∈ S, ∀ᶠ s in atTop, ∀ t, t ≤ r*s → ok v s t) ∧
    (∀ v ∈ S, ∀ s, ∀ᶠ t in atBot, ok v s t)


structure Access (R : Route) (P : Holes → Holes → Prop) (r : ℝ) : Prop
    extends Mileage R P r where
  trips (w) : w ∈ R.S → w ≠ arch → ∀ h, ∀ᶠ h' in atTop, LongTrip R P w h h'

namespace Tickets

variable {S : Finset VPlace} {P : Holes → Holes → Prop} {r : ℝ}

lemma mono {Q} (h : Tickets S P r) (pq : ∀ d e, P d e → Q d e) :
    Tickets S Q r :=
  let ⟨o,m,k⟩ := h
  ⟨o, fun d e x y s => pq d e (m d e x y s), k⟩

lemma all {ι : Type} [Finite ι] {Q : ι → Holes → Holes → Prop}
    (h : ∀ i, Tickets S (Q i) r) :
    Tickets S (fun d e => ∀ i, Q i d e) r := by
  choose ok f g h using h
  refine ⟨fun v s t => ∀ i, ok i v s t,
    fun d e x y z i => f i d e x y (fun v hv => z v hv i),?_,?_⟩
  · intro v hv
    filter_upwards [eventually_all.mpr (fun i => g i v hv)] with s hs
    exact fun t l i => hs i t l
  · exact fun v hv s => eventually_all.mpr (fun i => h i v hv s)

end Tickets

lemma duration_top : Tendsto (fun h : ℝ≥0 => (h:ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

lemma falling (a : ℝ) : Tendsto (fun h : ℝ≥0 => a - h) atTop atBot :=
  tendsto_atBot.mpr fun b =>
    (duration_top.eventually (eventually_ge_atTop (a-b))).mono fun x hx => by
      linarith


private lemma accessOf (R : Route) {P} {r : ℝ} (archS : arch ∈ R.S) (r1 : 1 ≤ r)
    (ok : VPlace → ℝ → ℝ → Prop)
    (f : ∀ d e, Here R.S d → Here R.S e → (∀ v ∈ R.S, ok v (d v) (e v)) → P d e)
    (g : ∀ s : ℝ, R.D ≤ s → ∀ v ∈ R.S, ∀ t, t ≤ r*s → ok v s t)
    (l : ∀ v ∈ R.S, ∀ s, ∀ᶠ t in atBot, ok v s t) : Access R P r := by
  have gain (s t : ℝ) (h : R.D ≤ s) (k : t ≤ r*s) :
      P (blanket R.S s) (blanket R.S t) := by
    apply f _ _ (blanket_here _ _) (blanket_here _ _)
    intro v hv
    rw [blanket_eq _ _ hv,blanket_eq _ _ hv]
    exact g s h v hv t k
  have stay : R.D ≤ r * R.D := le_mul_of_one_le_left R.D.coe_nonneg r1
  refine ⟨⟨gain _ _ le_rfl stay,fun {s t} => gain s t⟩,?_⟩
  intro w W N h
  filter_upwards [
    (tendsto_neg_atTop_atBot.comp duration_top).eventually (l arch archS (-(h:ℝ))),
    (falling R.D).eventually (l w W (R.D-h))] with k a b
  have steady (v) (hv : v ∈ R.S) : ok v (R.cold v) (R.cold v) := by
    rw [R.cold_eq hv]
    exact g _ le_rfl v hv _ stay

  have hot (v) (hv : v ∈ R.S) : ok v (R.hot h v) (R.hot k v) := by
    rcases eq_or_ne v arch with rfl|n
    · rw [R.hot_arch archS,R.hot_arch archS]
      exact a
    rw [R.hot_ne n,R.hot_ne n]
    exact steady v hv
  have stake (v) (hv : v ∈ R.S) : ok v (R.stake w h v) (R.stake w k v) := by
    rcases eq_or_ne v w with rfl|n
    · rw [R.stake_eq W,R.stake_eq W]
      exact b
    rw [R.stake_ne n,R.stake_ne n]
    exact steady v hv
  exact ⟨f _ _ (R.hot_here archS) (R.hot_here archS) hot,
    f _ _ (R.stake_here W) (R.stake_here W) stake,
    f _ _ (R.wide_here archS W) (R.wide_here archS W) (by
      intro v hv
      rcases eq_or_ne v w with rfl|n
      · rw [R.wide_eq_stake N,R.wide_eq_stake N]
        exact stake v hv
      rw [R.wide_ne n,R.wide_ne n]
      exact hot v hv)⟩

lemma Tickets.access {S P r} (t : Tickets S P r)
    (archS : arch ∈ S) (r1 : 1 ≤ r) (J : Finset ℕ) (b : Board) :
    ∀ᶠ D in atTop, Access ⟨J,S,b,D⟩ P r := by
  obtain ⟨o,f,g,l⟩ := t
  filter_upwards [duration_top.eventually
    (eventually_forall_ge_atTop.mpr ((eventually_all_finset S).mpr g))] with D h
  exact accessOf _ archS r1 o f h l

lemma here_sum {S : Finset VPlace} {d : Holes} (h : Here S d) :
    ∑ v ∈ S, Finsupp.single v (d v) = d := by
  classical
  ext v
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv,h v hv]

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
