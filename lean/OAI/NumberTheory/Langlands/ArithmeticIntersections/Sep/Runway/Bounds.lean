module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Good.Prices
public import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Net price bounds uniform in the ray time
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor
open scoped Classical

namespace Runway

variable {F S : Type} [Field F] [PseudoMetricSpace S]

namespace Good

variable [ScoreAPI]
  {r : Runway S} {g : Price S F} {τ : Tariff F}
  (h : r.Good g τ) {J : ℝ}
  {R T C R' T' C' α β : Type}
  [Fintype R] [Fintype T] [Fintype C]
  [Fintype R'] [Fintype T'] [Fintype C']
  {x : Tri F R T C}

include h
lemma format_mono [Finite α] {A B : Format S α} {σ} (hs : A.LocalSum σ)
    (f : ∀ z i j, A.eqAt z i j → B.eqAt z i j)
    (t : α → F) :
    g.score B t σ ≤ g.score A t σ := by
  have e : (fun j => ∑ᶠ i : {i // id i = j}, t i) = t := by
    funext i
    exact finsum_eq_single (fun p : {j // id j = i} => t p) ⟨i,rfl⟩ (fun p n => (n (Subtype.ext p.property)).elim)
  simpa only [e] using h.score.push_le h.na B t id σ hs (fun _ _ _ _ _ => f _ _ _) (fun _ _ => le_rfl)

lemma soft_bound [Finite α] {A : Format S α} {s : Finset S} (hs : s.Nonempty) (ha : A.On s)
    (t : α → F) (σ : α → ℝ) :
    g.score A t σ ≤ soft (g.width τ s) (fun i => τ.charge (t i) + ↑(σ i)) := by
  apply (h.format_mono (.diag s hs σ) _ t).trans
  · rw [h.score.diag,h.na,add_zero]
  · intro z i j he
    by_cases hz : z ∈ s
    · rw [he hz]
    exact ha hz _ _

omit h in
lemma has_bound (r : Runway S) (τ : Tariff F) [Finite α]
    (A : Format S α) (t : α → F) (σ : α → ℝ) :
    ∃ M : ℝ, ∀ g : Price S F, r.Good g τ → g.score A t σ ≤ ↑M := by
  let s := insert r.center A.support
  refine ⟨_, fun g hg => (hg.soft_bound (Finset.insert_nonempty r.center _)
    (A.on_support.mono (Finset.subset_insert ..)) t σ).trans
    ((soft_parameter (v := ∑ z ∈ s, dist r.center z) ?_ _).trans
      (WithBot.le_coe_unbotD _ 0))⟩
  simpa [hg.law.gap_eq] using hg.law.width_star s r.center
lemma cord [Finite α] (x y : S) (σ : α → ℝ) :
    g.score ((Format.single x).prod (.single y))
        (fun i : α × α => if i.1 = i.2 then 1 else 0) (fun i => σ i.1) =
      soft (dist x y) (fun i => ↑(σ i)) := by
  let D : Format S α := .diag {x,y} (by simp)
  trans g.score D (fun _ => 1) σ
  · symm
    refine h.score.pad (fun i => (i,i)) ?_ (.diag _ _ _)
      (.site x (fun _ _ he => congrArg σ (he.1 (Finset.mem_singleton_self _))))
      (fun _ _ => rfl)
    constructor
    · simp [D, or_imp]
    · simp
    · rintro ⟨i,j⟩ n
      exact ite_eq_right (fun eq => n ⟨i, Prod.ext rfl eq⟩)
  · rw [h.score.diag, h.na, add_zero, ← Price.gap_def, h.law.gap_eq]
    simp

lemma cord_zero [Nonempty R] (x y : S) :
    g.score ((Format.single x).prod (.single y))
        (fun i : R × R => if i.1 = i.2 then 1 else 0) (fun _ => 0) =
      ↑(dist x y * Real.log (Fintype.card R)) := by
  simpa [soft_const dist_nonneg] using (h.cord x y (fun _ : R => 0))
omit h in
lemma window (r : Runway S) (τ : Tariff F) (D : Format S T)
    (hx : x.Sound) (J : ℝ) :
    ∃ a b, ∀ g : Price S F, r.Good g τ →
      ∀ K, J ≤ K → r.net g D x K ∈ Set.Icc a b := by
  let A : Format S R := Format.single r.center
  let A' : Format S (T × C) := D.prod (.single r.center)
  have := hx.1
  choose a ha using hx.2
  let W : (T × C) × R → F := fun i => a i.2 i.1.1 i.1.2
  let ψ : (T × C) × R → ℝ := fun i => -x.score i.1.2
  obtain ⟨M,hM⟩ := has_bound r τ (A'.prod A) W ψ
  obtain ⟨N,hN⟩ := has_bound r τ (r.fmt J D) x.entries x.scores
  refine ⟨-M, N - J * Real.log (Fintype.card R), fun g hg K hk => ⟨?_,?_⟩⟩
  · have w : g.score ((Format.single (r.far K)).prod A)
          (fun z => ∑ᶠ p, x.entries (z.1,p) * W (p,z.2)) (fun _ => 0) ≤
        g.score (r.fmt K D) x.entries x.scores + g.score (A'.prod A) W ψ :=
      hg.score.contract hg.na _ _ _ (r.scores_local ..)
        (.site r.center (fun _ _ h => congrArg (fun i => -x.score i)
          (h.1.2 (Finset.mem_singleton_self _))))
        (fun _ _ _ _ => (add_neg_cancel _).symm.le)
    have eq : (fun z : R × R => ∑ᶠ p, x.entries (z.1,p) * W (p,z.2)) =
        fun z => if z.1 = z.2 then 1 else 0 := by
      funext z
      rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
      exact ha ..
    rw [eq,hg.cord_zero,hg.priced _ hx] at w
    have b := w.trans (add_le_add_right (hM g hg) _)
    rw [← WithBot.coe_add,WithBot.coe_le_coe,center,hg.iso.dist_eq,Real.dist_eq,sub_zero] at b
    unfold net
    linarith [mul_le_mul_of_nonneg_right (le_abs_self K)
      (Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card R by exact_mod_cast Fintype.card_pos))]
  · refine (hg.net_anti D hx hk).trans (sub_le_sub_right ?_ _)
    apply WithBot.coe_le_coe.mp
    rw [← hg.priced _ hx]
    exact hN _ hg

open Filter
open scoped Topology

lemma tendsto (D : Format S T) (hx : x.Sound) :
    Tendsto (r.net g D x) atTop (𝓝 ((r.ofPrice g).val D x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨a,b,w⟩ := window r τ D hx 0
  refine ⟨_, tendsto_atTop_ciInf (h.net_anti D hx) ⟨a, ?_⟩⟩
  rintro _ ⟨j,rfl⟩
  exact (w _ h (max j 0) (le_max_right ..)).1.trans (h.net_anti D hx (le_max_left ..))
end Good

open scoped Classical in
/-- Copy the spectator index to center. -/
def shelf (r : Runway S) (g : Price S F) {T : Type} [Finite T] (D : Format S T) :
    WithBot ℝ :=
  g.score (D.prod (.single r.center))
    (fun i : T × T => if i.1 = i.2 then 1 else 0) (fun _ => 0)

namespace Good

variable [ScoreAPI]
  {r : Runway S} {g : Price S F} {τ : Tariff F}
  (h : r.Good g τ) {J : ℝ}
  {R T C R' T' C' α β : Type}
  [Fintype R] [Fintype T] [Fintype C]
  [Fintype R'] [Fintype T'] [Fintype C']
  {x : Tri F R T C}

include h

variable (D : Format S T)

lemma shelf_nonneg [Nonempty T] : 0 ≤ r.shelf g D :=
  calc
    _ = τ.charge (if Classical.arbitrary T = Classical.arbitrary T then 1 else 0) + ↑(0 : ℝ) := by
      simp
    _ ≤ _ := h.score.entry_le (D.prod (.single r.center))
      (fun i => if i.1 = i.2 then 1 else 0) (fun _ => 0) (Classical.arbitrary T,Classical.arbitrary T)

lemma shelf_single [Nonempty T] (z : S) :
    r.shelf g (.single (α := T) z) = ↑(dist r.center z * Real.log (Fintype.card T)) := by
  rw [dist_comm]
  exact h.cord_zero ..

lemma shelf_le [Nonempty T] :
    r.shelf g D ≤
      ↑(g.width τ (insert r.center D.support) * Real.log (Fintype.card T)) := by
  let A := D.prod (.single r.center (α := T))
  let e : T ↪ T × T := ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩
  have eq : r.shelf g D = g.score (A.pull e) (fun _ => 1) (fun _ => 0) := by
    symm
    refine h.score.pad e ?_ (.const _) (.const _) (fun _ _ => rfl)
    constructor
    · exact fun _ _ _ => Iff.rfl
    · exact fun _ => ite_eq_left rfl
    · rintro ⟨i,j⟩ n
      exact ite_eq_right (fun t => n ⟨i,Prod.ext rfl t⟩)
  have on : (A.pull e).On (insert r.center D.support) := by
    intro z hz i j
    simp only [Finset.mem_insert,not_or] at hz
    exact ⟨D.on_support hz.2 _ _, fun k => (hz.1 (Finset.mem_singleton.mp k)).elim⟩
  rw [eq]
  apply (h.soft_bound (Finset.insert_nonempty ..) on _ _).trans
  simp [soft_const (h.law.width_nonneg _)]

lemma base_score (σ : R → ℝ) :
    g.score (r.fmt J D) (Tri.base F R T).entries (fun i => σ i.1) =
      soft |J| (fun i => ↑(σ i)) + r.shelf g D := by
  have e : |J| = dist (r.far J) r.center := by rw [center,h.iso.dist_eq,Real.dist_eq,sub_zero]
  have loc : ((Format.single (r.far J)).prod (Format.single r.center (α := R))).LocalSum
      (fun i => σ i.1) := .site (r.far J) (fun _ _ h =>
        congrArg σ (h.1 (Finset.mem_singleton_self _)))
  rw [e, ← h.cord, shelf, ← h.score.prod _ _ loc (.const _)]
  let f : (R × R) × (T × T) ≃ R × T × (R × T) :=
    (Equiv.prodProdProdComm ..).trans (Equiv.prodAssoc ..)
  refine h.equiv f (loc.prod (.const _)) (.site (r.far J) (fun _ _ h =>
    congrArg σ (h.1 (Finset.mem_singleton_self _)))) ?_ ?_ ?_
  · intro z i j
    simp [fmt,f,imp_and]
    tauto
  · intro i
    simp [Tri.base,Tri.entries,f,ite_and]
    split_ifs <;> rfl
  · simp [f]
open Filter
open scoped Topology

lemma vol_base [Nonempty R] [Nonempty T] :
    ↑((r.ofPrice g).val D (.base F R T)) = r.shelf g D := by
  obtain ⟨z,hz⟩ : ∃ z : ℝ, ↑z = r.shelf g D := by
    have := h.shelf_nonneg D
    cases e : r.shelf g D
    · simp [e] at this
    · exact ⟨_,rfl⟩
  rw [← hz,WithBot.coe_eq_coe]
  refine tendsto_nhds_unique (h.tendsto D (.base ..))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with j hj
  unfold net
  symm
  rw [sub_eq_iff_eq_add,← WithBot.coe_eq_coe, ← h.priced D (.base ..)]
  change g.score _ _ (fun _ => 0) = _
  rw [h.base_score D (fun _ => 0),abs_of_nonneg hj,WithBot.coe_add,hz,add_comm]
  simp [soft_const hj]

end Good
end Runway
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
