module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Stock
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-!
# Joint reverse billing

Given a family of requests on a single word (windows with denominators on
that word, points supported on it), all paid by a single valid budget.
We allow uncountably many requests for notation at first, but for validity
select a countable family.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open Filter CategoryTheory Shadow Topology

variable {k : Type} [Field k] [Points k] (X : Desk k) [X.Geared]

omit [X.Geared] in
lemma cashbox_mono (C) : Monotone (X.cashbox C) :=
  fun _ _ h => ⟨⟨h,le_rfl⟩,le_rfl,le_rfl,le_rfl⟩

omit [Points k] in
lemma approve_stock {s} (hs : s ⊆ X.stock) (hc : s.Countable) (I)
    (hI : ∀ p ∈ s, p.1 ∈ X.B.word I) : Cost.Approved X.d s := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact .empty
  obtain ⟨p,he⟩ := hc.exists_eq_range hn
  subst s
  have h n := hs (Set.mem_range_self n)
  obtain ⟨m,hm,hp⟩ := X.gear.marked.pack I
  exact .pack hm (hp (fun n => (p n).1) (fun n => (p n).2) 1
    (fun n => hI _ (Set.mem_range_self n)) (fun n => (h n).2.1)
    (fun n => (h n).1) (fun n => by rw [one_mul]; exact (h n).2.2))

lemma valid_mapped {s} (hs : s ⊆ X.stock) (hc : s.Countable) (I C) :
    ∀ᶠ c in X.fuse I, ((X.cashbox C s).map (X.fold c.f)).Valid X.d := by
  have : Countable s := hc
  have h : ∀ᶠ c in X.fuse I, ∀ p : s, c.f.map p.val.1 ∈ X.B.word c.J :=
    eventually_countable_forall.mpr (fun _ => Stage.map_coalesce ..)
  filter_upwards [h] with c h
  refine X.approve_stock ?_ (hc.image _) c.J ?_
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := hs hp
    refine ⟨h₁, c.good.strict h₂, ?_⟩
    change X.s.height (c.f.atModel _ (X.act p.1)) ≤ p.2
    rwa [c.good.height h₂.rat, mul_one]
  · rintro _ ⟨p,hp,rfl⟩
    exact h ⟨p,hp⟩

namespace Window

variable {X} (V : X.Window)

lemma pay_fused {I} {b : Budget X.R} {p t} (h : b.Pays V.map V.dec p t)
    (hu : V.u ∈ X.B.word I) (hp : V.toOpen.On (X.B.word I) p) (c : X.Fusion I) :
    (b.map (X.fold c.f)).Pays V.map V.dec p t := by
  obtain ⟨j,hj⟩ := V.retrace_fusion hu c
  have he := hp j (𝟙 _) (fun _ h => hj.fixed h)
  simpa only [he, Phi.map_id] using h.map hj hj.ok

end Window

variable [Points.HeightAPI k] [Points.AccessAPI k] [HaveComponent k] [ClockRead k]

lemma invoice {ι : Type*} [Countable ι] (V : ι → X.Window)
    (p : (i : ι) → Phi (V i).S) (hp : ∀ i, p i ∈ (V i).toOpen.Pb)
    {I} (hu : ∀ i, (V i).u ∈ X.B.word I)
    (hon : ∀ i, (V i).toOpen.On (X.B.word I) (p i)) {C} (hc : 0 < C) :
    ∃ b : Budget X.R, b.Valid X.d ∧
      ∀ i t, ‖(V i).toOpen.val (p i)‖ < C*t →
        b.Pays (V i).map (V i).dec (p i) t := by
  let J := {x : ι × ℚ // ‖(V x.1).toOpen.val (p x.1)‖ < C*x.2}
  choose s sf hs pay using fun j : J => (V _).payment (hp _) hc j.2
  have sc := Set.countable_iUnion (fun j => (sf j).countable)
  obtain ⟨c,hc'⟩ := (X.valid_mapped (Set.iUnion_subset hs) sc I C).exists
  refine ⟨_,hc',fun i t ht => ?_⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((div_lt_iff₀' hc).mpr ht)
  let j : J := ⟨(i,q), (div_lt_iff₀' hc).mp hq⟩
  exact (V i).pay_fused
    (((pay j).mono (X.cashbox_mono C (Set.subset_iUnion s j))).le hq'.le) (hu i) (hon i) c

namespace Window

variable {X} (V : X.Window)

lemma invoice {ι : Type*} [Countable ι] (p : ι → Phi V.S)
    (hp : ∀ i, p i ∈ V.toOpen.Pb)
    {I} (hon : ∀ i, V.toOpen.On (X.B.word I) (p i)) {C} (hc : 0 < C) :
    ∃ b : Budget V.S, b.Valid V.dec ∧
      ∀ i t, ‖V.toOpen.val (p i)‖ < C*t → b.Pays (𝟙 _) V.dec (p i) t := by
  classical
  obtain ⟨J,hu⟩ := cover V.u
  obtain ⟨b,hb,h⟩ := X.invoice (I := J ⊔ I) (fun _ => V) p hp
    (fun _ => X.B.word_mono le_sup_left hu)
    (fun i _ f g h => hon i f g fun _ hx => h _ (X.B.word_mono le_sup_right hx)) hc
  refine ⟨_, hb.map V.ok, fun i t ht => ?_⟩
  simpa only [Phi.map_id] using (h i t ht).map
    (g := V.map) (f' := 𝟙 _) rfl V.dec.hom_id

lemma symbol {a x} (h : V.toOpen.Represents a x) : IsSymbol V.dec a := by
  obtain ⟨_,⟨I,rfl⟩,hon⟩ := h.written
  refine ⟨h.pb, ?_, ?_⟩
  · obtain ⟨C,hC⟩ := h.lim.norm.bddAbove_range
    obtain ⟨b,hb,hp⟩ := V.invoice a h.pb hon (show 0 < |C|+1 by positivity)
    exact ⟨b,hb, fun n => hp n 1 ((hC (Set.mem_range_self n)).trans_lt (by
      rw [mul_one]; exact (le_abs_self C).trans_lt (lt_add_one _)))⟩
  · obtain ⟨b,hb,hp⟩ := V.invoice (fun i : ℕ × ℕ => a i.1 - a i.2)
      (fun _ => sub_mem (h.pb _) (h.pb _)) (I := I)
      (fun _ _ f g e => by rw [map_sub, map_sub, hon _ f g e, hon _ f g e])
      zero_lt_one
    refine ⟨_,hb,fun ε hε => eventually_atTop_prod_self.mpr ?_⟩
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.lim.cauchySeq ε hε
    exact ⟨_,fun m n hm hn => hp (m,n) ε (by
      rw [map_sub, one_mul, ← dist_eq_norm_sub]; exact hN _ hm _ hn)⟩

omit [Points.AccessAPI k]

lemma budget_bound {b : Budget V.S} (hb : b.Valid V.dec) :
    ∃ C : ℝ, ∀ p t, b.Pays (𝟙 _) V.dec p t → ‖V.toOpen.val p‖ ≤ C*t := by
  have sub x y : X.s.height (V.act (x-y)) ≤ X.s.height (V.act x) + X.s.height (V.act y) := by
    rw [map_sub, sub_eq_add_neg, ← X.s.height_neg (V.rat y)]
    exact X.s.height_add (V.rat x) (X.s.rat_neg (V.rat y))
  obtain ⟨C,hc,h⟩ := Cost.Valid.bounded hb (fun x => X.s.height (V.act x))
    (by simp) sub (fun _ hm _ => V.height_closed hm _)
  let a := (Reading.fixed X.eval).price X.probe.meter
  have ht : Budget.Test V.dec V.into := .inl ⟨_, V.dec.mer_merLift _ (fun _ => V.unit_denom)⟩
  have hr := X.probe.rational_eval X.rat
  have hm := X.probe.manyUnits X.rat
  have he : X.q = a.q := hr.ok.q_eq_price hm
  refine ⟨b.factorBound * √C, fun p t hp => ?_⟩
  change ‖X.q.of _‖ ≤ _
  rw [he]
  exact hp.bound a hm ht hc fun _ _ hx => (X.price_le hr _).trans (h _ _ hx)

lemma symbol_lim (a : Symbol V.dec) :
    ∃ x, Tendsto (fun n => V.toOpen.val (a n)) atTop (𝓝 x) := by
  obtain ⟨b,hb,h⟩ := a.isSymbol.difference
  obtain ⟨C,hc⟩ := V.budget_bound hb
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hd : 0 < ε / (|C| + 1) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp (h _ hd)
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm_sub, ← map_sub]
  refine (hc _ _ (hN _ _ hm hn)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
  exact mul_lt_mul_of_pos_left ((le_abs_self C).trans_lt (lt_add_one _)) hε
