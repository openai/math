module

public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic

/-!
## Scaling trials
-/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Tensor Cone OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

variable {A B ν X : Type} [Field A] [Field B]

/-- Two bodies can use the same generating family before re-placement. -/
def MatchBody {p q : PriceAt B} (b : Body p.lab X) (c : Body q.lab X) : Prop :=
  ∃ t : Fam B X, b.Gen t ∧ c.Gen t

namespace MatchBody

variable {p q : PriceAt B}

theorem add {b b' : Body p.lab X} {c c' : Body q.lab X} :
    MatchBody b c → MatchBody b' c' → MatchBody (b+b') (c+c') := by
  rintro ⟨t,h,k⟩ ⟨t',h',k'⟩
  exact ⟨_,h.add h',k.add k'⟩

theorem sum {J : Type*} {b : J → Body p.lab X} {c : J → Body q.lab X}
    (s : Finset J) (h : ∀ j ∈ s, MatchBody (b j) (c j)) :
    MatchBody (∑ j ∈ s, b j) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨_,Body.zero_gen,Body.zero_gen⟩
  | insert j s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h j (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem leg {J : Type} [Finite J] {m : Leg p.lab X} {n : Leg q.lab X}
    {f : J → X → B} (hm : m.Gen f) (hn : n.Gen f) (a : Plane) :
    MatchBody (m.atSite a) (n.atSite a) :=
  ⟨_,hm.atSite a,hn.atSite a⟩

variable [Finite X]

theorem view (V : View Plane X) : MatchBody (Body.view p.lab V) (Body.view q.lab V) :=
  ⟨_,Body.view_gen _ _,Body.view_gen _ _⟩

variable [Costs] {g : ℝ} {hg : 0 < g}

theorem ord_scale {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) : b.ord = g⁻¹ * (c.map (g • ·)).ord := by
  obtain ⟨t,h,k⟩ := h
  rw [Costs.ord_eq h, Costs.ord_eq (k.map _)]
  exact PriceAt.scale_real _ _ _ _

theorem cost_scale [Nonempty X] {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) (hb : b.Sep) (hc : c.Sep) (E : Env X) :
    b.cost E = g⁻¹ * (c.map (g • ·)).cost E := by
  obtain ⟨R,rfl⟩ := E.rows_exists
  have ht : Tendsto (fun r => g*r) atTop atTop := tendsto_id.const_mul_atTop hg
  refine tendsto_nhds_unique (Costs.tendsto_cost R hb) ?_
  refine (((Costs.tendsto_cost R (hc.map _)).comp ht).const_mul g⁻¹).congr (fun r => ?_)
  have h' : MatchBody (b.backed R r) (c.backed R r) := h.add (view _)
  have e : (R.backs r).map (g • ·) = R.backs (g*r) := by
    simp only [Rows.backs, View.map_map, Function.comp_def, smul_smul]
  dsimp only [Function.comp_apply]
  rw [h'.ord_scale]
  simp only [Body.backed, Body.add_map, Body.map_view, e]
  rw [mul_sub, mul_assoc g r, inv_mul_cancel_left₀ hg.ne']

end MatchBody

variable [Costs] [Finite X] [Nonempty X]

theorem view_scale (p : PriceAt B) {g : ℝ} (hg : 0 < g)
    (V : View Plane X) (hV : V.Separates) (E : Env X) :
    (Body.view (p.scale hg).lab V).cost E =
      g⁻¹ * (Body.view p.lab (V.map (g • ·))).cost E := by
  rw [← Body.map_view]
  exact (MatchBody.view V).cost_scale (Body.sep_view hV) (Body.sep_view hV) _

theorem Trial.price_scale [Finite ν]
    (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)
    {g : ℝ} (hg : 0 < g) :
    T.price (a.scale g) (p.scale hg) w = g⁻¹ * (T.scale g).price a p (g • w) := by
  have h : MatchBody (T.body (a.scale g) (p.scale hg) w) (T.body a p (g • w)) := by
    unfold body
    refine (MatchBody.view T.tap).add (MatchBody.sum _ fun s _ => ?_)
    exact MatchBody.leg (T.gen_leg _ _ _ _) (T.gen_leg _ _ _ _) _
  have e : (T.body a p (g • w)).map (g • ·) = (T.scale g).body a p (g • w) := by
    simp only [body, Body.add_map, Body.sum_map, Body.map_view, Leg.map_atSite]; rfl
  rw [Trial.price, h.cost_scale (T.body_sep ..) (T.body_sep ..), e]
  rfl

end OAI.NumberTheory.Beal.Gauss
