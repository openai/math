module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.Axis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Band

/-!
# Basic narrow costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

lemma Cost.le (h : u.Cost v a) : u ≤ v := by
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  exact (h _ (lt_add_one a)).mono fun n e => (e.choose_spec (r n)).sub

lemma Cost.mono (h : u.Cost v a) (k : a ≤ b) : u.Cost v b :=
  fun _ hb => h _ (k.trans_lt hb)

lemma Cost.refl : w.Free w :=
  fun _ hb => w.good.mono fun _ h =>
    ⟨0, fun _ => (Band.refl h).mono le_rfl (by linarith)⟩

lemma Cost.trans (h : u.Cost v a) (k : v.Cost w b) : u.Cost w (a+b) := by
  intro z hz
  obtain ⟨c, ha, hc⟩ := exists_between (show a < z-b by linarith)
  filter_upwards [h _ ha, k (z-c) (by linarith)] with _ h k
  obtain ⟨a', h⟩ := h
  obtain ⟨b', k⟩ := k
  exact ⟨a'+b', fun i => ((h i).trans (k i)).mono le_rfl (by linarith)⟩

lemma Free.trans (h : u.Free v) (k : v.Free w) : u.Free w :=
  (Cost.trans h k).mono (by simp)

lemma diag_cost_of_gt {u v : ℕ → A.World}
    (h : ∀ c, a < c → ∀ᶠ i in atTop, (u i).Cost (v i) c) :
    ∀ᶠ g in A.diagonal, (diag g u).Cost (diag g v) a := by
  refine Vertical.World.eventually_gt ?_ ?_
  · intro _ x y k h
    exact h.mono fun _ hn =>
      let ⟨_, h⟩ := hn
      ⟨_, fun i => (h i).mono le_rfl (add_le_add le_rfl k)⟩
  intro z hz
  obtain ⟨c, ha, hc⟩ := exists_between hz
  filter_upwards [diag_k u, diag_k v, eventually_slow ((h _ ha).mono fun _ h => h _ hc)]
    with _ hu hv h
  rw [hu, hv]; exact h

lemma diag_cost {u v : ℕ → A.World}
    (h : ∀ᶠ i in atTop, (u i).Cost (v i) a) :
    ∀ᶠ g in A.diagonal, (diag g u).Cost (diag g v) a :=
  diag_cost_of_gt fun _ k => h.mono fun _ h => h.mono k.le

/-- Chain spending along a nonnegative remaining budget, has an upper
bound. Includes the all-free case. -/
lemma chain_cost (f : ℕ → A.World) (r : ℕ → ℝ) (hn : ∀ i, 0 ≤ r i)
    (h : ∀ i, (f i).Cost (f (i+1)) (r i - r (i+1))) :
    ∃ v, ∀ i, (f i).Cost v (r i) := by
  have step i j (hij : i ≤ j) : (f i).Cost (f j) (r i - r j) := by
    induction j, hij using Nat.le_induction with
    | base => rw [sub_self]; exact Cost.refl
    | succ j _ ih => exact (ih.trans (h j)).mono (by linarith)
  have : ∀ᶠ g in A.diagonal, ∀ i, (f i).Cost (diag g f) (r i) := by
    refine eventually_countable_forall.mpr fun i => ?_
    simpa only [diag_const] using diag_cost (u := fun _ => f i)
      ((eventually_ge_atTop i).mono fun j hij => (step i j hij).mono
        (sub_le_self _ (hn j)))
  obtain ⟨_, h⟩ := this.exists
  exact ⟨_, h⟩

lemma chain_free (f : ℕ → A.World) (h : ∀ i, (f i).Free (f (i+1))) :
    ∃ v, ∀ i, (f i).Free v :=
  chain_cost f (fun _ => 0) (by simp) fun i => by simpa only [sub_self] using h i

lemma Cost.normalized (h : u.Cost v a) :
    ∃ c : Ω → ℝ, ∀ z : ℝ, a < z → ∀ᶠ n in A.U, ∀ i,
      Band (A.policy n i) (A.pins n) (u.k n) (v.k n) (c n) (c n + z) := by
  obtain ⟨b, _, hb, t⟩ := exists_seq_strictAnti_tendsto a

  have tg : ∀ᶠ g in A.diagonal, Tendsto g A.U atTop := tendsto_slow
  obtain ⟨g, tg, hg⟩ := (tg.and (eventually_slow (.of_forall fun j => h _ (hb j)))).exists
  let Q n c := ∀ i, Band (A.policy n i) (A.pins n) (u.k n) (v.k n) c (c + b (g n))
  refine ⟨fun n => Classical.epsilon (Q n), fun z hz => ?_⟩
  filter_upwards [hg, (t.comp tg).eventually (gt_mem_nhds hz)] with n hn hz i
  exact (Classical.epsilon_spec (show ∃ c, Q n c from hn) i).mono le_rfl
    (add_le_add le_rfl (le_of_lt hz))

/-- Generic attainment along free extensions, for countably many
tasks. -/
def future (w : A.World) : Filter A.World where
  sets := {s | ∀ u, w.Free u → ∃ v, u.Free v ∧ ∀ z, v.Free z → z ∈ s}
  univ_sets u _ := ⟨u, Cost.refl, fun _ _ => trivial⟩
  sets_of_superset h k u hu := by
    obtain ⟨v, hv, h⟩ := h u hu
    exact ⟨v, hv, fun _ f => k (h _ f)⟩
  inter_sets h k u hu := by
    obtain ⟨v, hv, h⟩ := h u hu
    obtain ⟨z, hz, k⟩ := k v (hu.trans hv)
    exact ⟨z, hv.trans hz, fun _ f => ⟨h _ (hz.trans f), k _ f⟩⟩

lemma future_iff {P : A.World → Prop} :
    (∀ᶠ v in w.future, P v) ↔ ∀ u, w.Free u → ∃ v, u.Free v ∧ ∀ z, v.Free z → P z :=
  Iff.rfl

lemma attained {P : A.World → Prop} (h : ∀ᶠ v in w.future, P v) :
    ∃ v, w.Free v ∧ P v := by
  obtain ⟨v, hv, h⟩ := future_iff.mp h w Cost.refl
  exact ⟨v, hv, h v Cost.refl⟩

lemma future_free : ∀ᶠ v in w.future, w.Free v :=
  future_iff.mpr fun u hu => ⟨u, Cost.refl, fun _ h => hu.trans h⟩

instance (w : A.World) : CountableInterFilter w.future where
  countable_sInter_mem S hc h := by
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    let := ne.to_subtype
    let := hc.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat S
    choose g hg hstep using fun n => h (f n) (f n).property
    intro u hu
    let p : ℕ → {v // w.Free v} :=
      Nat.rec ⟨u, hu⟩ fun n v => ⟨g n v v.property, v.property.trans (hg n _ v.property)⟩
    obtain ⟨_, k⟩ := chain_free (fun n => (p n).val) (fun n => hg n _ (p n).property)
    refine ⟨_, k 0, fun z hz s hs => ?_⟩
    obtain ⟨n, e⟩ := hf ⟨s, hs⟩
    have h := hstep n _ (p n).property z ((k (n+1)).trans hz)
    rw [e] at h
    exact h

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
