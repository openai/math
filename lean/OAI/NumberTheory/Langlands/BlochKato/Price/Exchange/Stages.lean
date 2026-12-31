module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Weigh
public import OAI.NumberTheory.Langlands.BlochKato.Price.Region

public import OAI.NumberTheory.Langlands.BlochKato.Price.GlueAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Kiosk
public import OAI.NumberTheory.Langlands.BlochKato.Price.DualityAPI

import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Stall

/-!
# Price compactness

For each large finite patch, we will have a charge preserving pure
coupons with width by inclusion-exclusion at the given patch. Use a
cofinal ultrafilter limit for possibly infinitely many positions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Exchange
open scoped Classical NNReal

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
  {p b : Finset I}

def rate (C : Room k s) (D : Room k t) (p : Finset I) : ℝ :=
  C.width (portion s p) + D.width (portion t p) - C.width (portion (s ∩ t) p)

def FullRate (C : Room k s) (D : Room k t) {P : Pre (o k) k (s ∪ t)} (h : Charge P) :=
  ∀ p : Finset I, Active (s ∪ t) p → s ∪ t ⊆ (p : Set I) → h.width p = rate C D p

variable {C : Room k s} {D : Room k t}

set_option backward.isDefEq.respectTransparency.types false in
/-- Local price. -/
structure Stage (C : Room k s) (D : Room k t) (E : Loom C.toPre D.toPre) where
  p : Finset I
  active : Active (s ∪ t) p
  fee : Charge (E.pre.restrict active.2)
  width : fee.width p = rate C D p
  pure {x y} (hx : C.Lives p x) (hy : D.Lives p y) :
    fee.h ⟨E.sew x y, E.here_sew hx hy⟩ = C.h x * D.h y

variable {E : Loom C.toPre D.toPre}
namespace Stage
variable (S : Stage C D E)

def h (x : E.pre.V) := if hx : E.pre.Lives S.p x then S.fee.h ⟨x, hx⟩ else 0

lemma cost {x} (hx : E.pre.Lives S.p x) : S.h x = S.fee.h ⟨x, hx⟩ := dite_eq_left hx

lemma nn (x) : 0 ≤ S.h x := by
  unfold h
  split
  · exact S.fee.nn _
  · exact le_rfl

lemma zero : S.h 0 = 0 :=
  (S.cost (E.pre.lives_zero _)).trans S.fee.zero

lemma unit : S.h E.pre.u = 1 :=
  (S.cost (E.pre.lives_u _)).trans S.fee.unit

lemma prod {x y} (hx : E.pre.Lives S.p x) (hy : E.pre.Lives S.p y) :
    S.h (E.pre.t x y) = S.h x * S.h y := by
  rw [S.cost hx, S.cost hy, ← S.fee.prod, S.cost (hx.t hy)]
  rfl

lemma act {x} (hx : E.pre.Lives S.p x) (i : ↥(s ∪ t)) (hi : i.val ∈ S.p) (a) :
    S.h (E.pre.act i a x) ≤ S.h x := by
  rw [S.cost hx, S.cost (hx.act hi a)]
  exact S.fee.act ⟨_, hi⟩ a ⟨_, hx⟩

lemma sew {x y} (hx : C.Lives S.p x) (hy : D.Lives S.p y) :
    S.h (E.sew x y) = C.h x * D.h y :=
  (S.cost (E.here_sew hx hy)).trans (S.pure hx hy)

lemma pair (hp : Active (↑S.p : Set I) p)
    {x y} (hx : E.pre.Lives p x) (hy : E.pre.Lives p y) :
    S.h (E.pre.pair p x y) = soft (S.fee.width p) (S.h x) (S.h y) := by
  let r := E.pre.region S.active.2
  rw [S.cost (hx.mono hp.2), S.cost (hy.mono hp.2),
    S.cost ((hx.pair hy).mono hp.2),
    ← S.fee.pair hp]
  · exact congrArg S.fee.h (r.injective ((r.inc_pair hp.2
      ⟨x, hx.mono hp.2⟩ ⟨y, hy.mono hp.2⟩).symm))
  · exact r.lives_iff.mpr hx
  · exact r.lives_iff.mpr hy

lemma two (hp : Active (↑S.p : Set I) p) :
    S.h (E.pre.pair p E.pre.u E.pre.u) = 2 ^ S.fee.width p := by
  rw [S.pair hp (E.pre.lives_u _) (E.pre.lives_u _), unit,
    soft_self (S.fee.width_nonneg hp) zero_le_one, mul_one]

end Stage

open Filter Topology

def Large (U : Filter (Stage C D E)) :=
  ∀ p, Active (s ∪ t) p → ∀ᶠ S in U, Active (↑S.p : Set I) p

private theorem exists_large
    (i : ↥(s ∩ t))
    (h : ∀ p : Finset I, Active (s ∪ t) p → (i : I) ∈ p → ∃ S : Stage C D E, S.p = p) :
    ∃ U : Ultrafilter (Stage C D E), Large U.toFilter := by
  let r (p : Finset I) := insert (i : I) (portion (s ∪ t) p)
  have hr p : Active (s ∪ t) (r p) := by
    refine ⟨Finset.insert_nonempty .., ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact .inl i.property.1
    · exact (mem_portion.mp hj).2
  choose S e using fun p => h (r p) (hr p) (Finset.mem_insert_self ..)
  refine ⟨(Ultrafilter.of atTop).map S, fun p hp => Ultrafilter.of_le atTop ?_⟩
  filter_upwards [eventually_ge_atTop p] with q hq
  change Active (↑(S q).p : Set I) p
  rw [e]
  exact ⟨hp.1, fun _ hm => Finset.mem_insert_of_mem
    (mem_portion.mpr ⟨hq hm, hp.2 hm⟩)⟩

private lemma Large.mem {U} (hu : Large (C := C) (D := D) (E := E) U) {i} (hi : i ∈ s ∪ t) :
    ∀ᶠ S in U, i ∈ S.p := by
  simpa [Active] using hu {i} (by simp [Active]; exact hi)

private lemma Large.lives {U} (hu : Large (C := C) (D := D) (E := E) U)
    {v : Set I} (P : Pre (o k) k v) (h : v ⊆ s ∪ t) (x) :
    ∀ᶠ S in U, P.Lives S.p x := by
  obtain ⟨p, hp, hx⟩ := P.lives x
  rcases p.eq_empty_or_nonempty with rfl | ne
  · exact Eventually.of_forall fun _ => hx.mono (by simp)
  exact (hu p ⟨ne, hp.trans h⟩).mono fun _ hm => hx.mono hm.2

private lemma values (U : Ultrafilter (Stage C D E)) (hu : Large U.toFilter)
    (i : ↥(s ∩ t)) (z) :
    ∃ v, Tendsto (fun S => S.h z) U.toFilter (𝓝 v) := by
  have here := hu.mem (i := i) (.inl i.property.1)
  obtain ⟨S, hi, hz⟩ := (here.and (hu.lives E.pre subset_rfl z)).exists
  obtain ⟨x, y, _, _, a, e⟩ := E.cover hz hi i.property.1 i.property.2
  have b : ∀ᶠ S in U.toFilter, S.h z ∈ Set.Icc 0 (C.h x * D.h y) := by
    filter_upwards [here, hu.lives C.toPre Set.subset_union_left x,
      hu.lives D.toPre Set.subset_union_right y] with T hi hx hy
    refine ⟨T.nn z, ?_⟩
    rw [← e, ← T.sew hx hy]
    exact T.act (E.here_sew hx hy) _ hi a
  obtain ⟨v, _, h⟩ := (isCompact_Icc (a := 0) (b := C.h x * D.h y)).ultrafilter_le_nhds'
    (U.map (fun S : Stage C D E => S.h z)) b
  exact ⟨v, h⟩

section
variable {U : Filter (Stage C D E)} [U.NeBot]
  {f : E.pre.V → ℝ} (hu : Large U)
  (hf : ∀ z, Tendsto (fun S => S.h z) U (𝓝 (f z)))
include hu hf

private lemma width_lim (hp : Active (s ∪ t) p) :
    Tendsto (fun S => S.fee.width p) U
      (𝓝 (Real.log (f (E.pre.pair p E.pre.u E.pre.u)) / Real.log 2)) := by
  let x := E.pre.pair p E.pre.u E.pre.u
  have nz : 1 ≤ f x := ge_of_tendsto (hf x) ((hu p hp).mono fun S hS =>
    (S.two hS).ge.trans' (Real.one_le_rpow (by norm_num) (S.fee.width_nonneg hS)))
  refine (((hf x).log (ne_of_gt (zero_lt_one.trans_le nz))).div_const _).congr' ?_
  filter_upwards [hu p hp] with S hS
  dsimp [x]
  rw [S.two hS, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num)).ne']

private lemma assemble :
    ∃ Q : Charge E.pre,
      (∀ x y, Q.h (E.sew x y) = C.h x * D.h y) ∧ FullRate C D Q := by
  let Q : Charge E.pre := {
    h := f
    nn z := ge_of_tendsto (hf z) (.of_forall fun S => S.nn z)
    zero := tendsto_nhds_unique_of_eventuallyEq (hf 0) tendsto_const_nhds
      (.of_forall fun S => S.zero)
    unit := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
      (.of_forall fun S => S.unit)
    prod x y := tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y)) (by
      filter_upwards [hu.lives E.pre subset_rfl x,
        hu.lives E.pre subset_rfl y] with S hx hy using S.prod hx hy)
    act i a x := le_of_tendsto_of_tendsto (hf _) (hf _) (by
      filter_upwards [hu.lives E.pre subset_rfl x, hu.mem i.property]
        with S hx hi using S.act hx i hi a)
    tag {p} hp := by
      have hw := width_lim hu hf hp
      have ev := (hu p hp).mono (fun S hS => S.fee.width_nonneg hS)
      refine ⟨_, ge_of_tendsto hw ev, fun x y hx hy =>
        tendsto_nhds_unique_of_eventuallyEq (hf _)
          (tendsto_soft hw (hf x) (hf y) (ge_of_tendsto hw ev)
            (ev.mono fun S h => ⟨h, S.nn x, S.nn y⟩))
          ((hu p hp).mono fun S h => S.pair h hx hy)⟩
  }
  refine ⟨Q, fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds ?_,
    fun p hp r => tendsto_nhds_unique_of_eventuallyEq (width_lim hu hf hp) tendsto_const_nhds ?_⟩
  · filter_upwards [hu.lives C.toPre Set.subset_union_left x,
      hu.lives D.toPre Set.subset_union_right y] with S hx hy using S.sew hx hy
  · filter_upwards [hu p hp] with S hS
    have e : (p : Set I) = S.p := Set.Subset.antisymm hS.2 (S.active.2.trans r)
    rw [Finset.coe_injective e, S.width]

end

lemma stages_compact
    (i : ↥(s ∩ t))
    (h : ∀ p : Finset I, Active (s ∪ t) p → (i : I) ∈ p → ∃ S : Stage C D E, S.p = p) :
    ∃ Q : Charge E.pre,
      (∀ x y, Q.h (E.sew x y) = C.h x * D.h y) ∧ FullRate C D Q := by
  obtain ⟨U, hu⟩ := exists_large i h
  choose f hf using values U hu i
  exact assemble hu hf

lemma ground (Q : Charge E.pre) (h : ∀ x y, Q.h (E.sew x y) = C.h x * D.h y)
    (a : k) (z) : Q.h (a • z) = ‖a‖ * Q.h z := by
  have fee : Q.h (a • E.pre.u) = ‖a‖ := by
    change Q.h (a • E.sew C.u D.u) = ‖a‖
    simpa [Room.h_smul] using h C.u (a • D.u)
  rw [← fee, ← Q.prod, map_smul, LinearMap.smul_apply, ← map_smul, Q.prod, Q.unit, one_mul]

lemma width_exists {R : Room k (↑b : Set I)}
    (hb : b = portion (s ∩ t) p)
    (h : Access C R) (h' : Access D R) :
    ∃ w, Width C D p w ∧ (w : ℝ) = rate C D p := by
  have hp : b ⊆ p := hb ▸ fun _ hi => (mem_portion.mp hi).1
  obtain ⟨w, e⟩ := exists_add_of_le (le_add_of_le_of_nonneg (h.le hp)
    (zero_le : 0 ≤ D.wN (portion t p)))
  rw [← h.width, add_comm _ w] at e
  refine ⟨w, by rw [Width, ← hb]; exact e.symm, ?_⟩
  rw [rate, ← hb, eq_sub_iff_add_eq,
    ← C.coe_wN h.active, ← C.coe_wN (portion_active h.active hp),
    ← D.coe_wN (portion_active h'.active hp)]
  exact_mod_cast e.symm

lemma FullRate.additive {Q : Charge E.pre} (h : FullRate C D Q)
    (overlap : (s ∩ t).Nonempty)
    (p q : Finset I) (hp : (↑p : Set I) = s) (hq : (↑q : Set I) = t) :
    Q.width (p ∪ q) = C.width p + D.width q - C.width (p ∩ q) := by
  have eq : (↑(p ∪ q) : Set I) = s ∪ t := by rw [Finset.coe_union, hp, hq]
  have l : portion s (p ∪ q) = p := by ext; rw [← hp]; simp; tauto
  have r : portion t (p ∪ q) = q := by ext; rw [← hq]; simp; tauto
  have m : portion (s ∩ t) (p ∪ q) = p ∩ q := by ext; rw [← hp, ← hq]; simp; tauto
  have ne : (p ∪ q).Nonempty :=
    (show (↑(p ∪ q) : Set I).Nonempty from overlap.mono fun _ hi => eq.symm.subset (.inl hi.1))
  rw [h _ ⟨ne, eq.subset⟩ eq.symm.subset, rate, l, r, m]

section
variable (C D E) (hp : Active (s ∪ t) p)

/-- Pure product prices to exhibit to the kiosk. -/
def Post (z : (E.pre.restrict hp.2).V) (a : ℝ) :=
  ∃ x y, C.Lives p x ∧ D.Lives p y ∧
    (E.pre.region hp.2).inc z = E.sew x y ∧ a = C.h x * D.h y

lemma post_pure {x y} (hx : C.Lives p x) (hy : D.Lives p y) :
    Post C D E hp ⟨_, E.here_sew hx hy⟩ (C.h x * D.h y) :=
  ⟨x, y, hx, hy, rfl, rfl⟩

lemma post_unit : Post C D E hp (E.pre.restrict hp.2).u 1 :=
  ⟨C.u, D.u, C.lives_u _, D.lives_u _, rfl, by simp⟩

variable {C D E hp}

lemma Post.nn {z a} (h : Post C D E hp z a) : 0 ≤ a := by
  obtain ⟨x, y, _, _, _, rfl⟩ := h
  exact mul_nonneg (C.nn _) (D.nn _)

lemma Post.times {z a z' a'} (h : Post C D E hp z a) (h' : Post C D E hp z' a') :
    Post C D E hp ((E.pre.restrict hp.2).t z z') (a * a') := by
  obtain ⟨x, y, hx, hy, e, rfl⟩ := h
  obtain ⟨x', y', hx', hy', e', rfl⟩ := h'
  refine ⟨_, _, hx.t hx', hy.t hy', ?_, by rw [C.h_t, D.h_t, mul_mul_mul_comm]⟩
  rw [(E.pre.region hp.2).inc_t, e, e']
  rfl

variable (C D E hp) in
lemma post_cover (i : ↥(s ∩ t)) (hi : (i : I) ∈ p)
    (z : (E.pre.restrict hp.2).V) :
    ∃ x a, Post C D E hp x a ∧ (E.pre.restrict hp.2).Supply p x z := by
  let r := E.pre.region hp.2
  obtain ⟨x, y, hx, hy, a, e⟩ := E.cover (z := r.inc z) z.property hi i.property.1 i.property.2
  refine ⟨_, _, post_pure C D E hp hx hy, (r.supply_iff subset_rfl).mpr ?_⟩
  rw [← e]
  exact Pre.gives_act (C := E.pre) (p := p)
    (i := ⟨i, .inl i.property.1⟩) hi a _

lemma post_sum {w : ℝ≥0} {m : ℕ} {x : Fin m → _} {c : Fin m → ℝ}
    (hx : ∀ i, Post C D E hp (x i) (c i)) :
    ∃ (y : Fin m → C.V) (y' : Fin m → D.V),
      (∀ i, C.Lives p (y i)) ∧ (∀ i, D.Lives p (y' i)) ∧
      (E.pre.region hp.2).inc
        (∑ i : Fin m, (E.pre.restrict hp.2).tag p i (x i)) =
        ∑ i : Fin m, E.pre.tag p i (E.sew (y i) (y' i)) ∧
      softs w c = N w (fun i => C.hN (y i) * D.hN (y' i)) := by
  choose y y' hy hy' e f using hx
  refine ⟨y, y', hy, hy', ?_, ?_⟩
  · simp only [map_sum, (E.pre.region hp.2).inc_tag subset_rfl, e]
  · rw [coe_N, funext f]
    rfl

lemma post_compare {R : Room k (↑b : Set I)} (hb : b = portion (s ∩ t) p)
    (h : Access C R) (h' : Access D R)
    {w} (hw : Width C D p w)
    {m n : ℕ} {x : Fin n → _} {y : Fin m → _} {c : Fin n → ℝ} {d : Fin m → ℝ}
    (hx : ∀ i, Post C D E hp (x i) (c i))
    (hy : ∀ i, Post C D E hp (y i) (d i))
    (hs : (E.pre.restrict hp.2).Supply p
      (∑ i : Fin n, (E.pre.restrict hp.2).tag p i (x i))
      (∑ i : Fin m, (E.pre.restrict hp.2).tag p i (y i))) :
    softs w d ≤ softs w c := by
  obtain ⟨_, _, hx, hx', e, f⟩ := post_sum (w := w) hx
  obtain ⟨_, _, hy, hy', e', f'⟩ := post_sum (w := w) hy
  have := ((E.pre.region hp.2).supply_iff subset_rfl).mp hs
  rw [e, e'] at this
  rw [f, f', NNReal.coe_le_coe]
  exact weigh E hb h h' hw _ _ _ _ hx hx' hy hy' this

end

/-! ## Stages via match -/

private def OnGrid (R : Room k (↑b : Set I)) :=
  R.wN b = 0 → ∀ x, ∃ a : k, R.hN x = ‖a‖₊

private lemma access_grid (active : Active s b) {R : Room k (↑b : Set I)}
    (h : C.profile.cut b ≤ R.profile) (g : OnGrid R) : Access C R := by
  have le τ (ht : Test.On τ (↑b : Set I)) : C.profile τ ≤ R.profile τ := by
    simpa [Profile.cut, ht] using h τ
  exact ⟨active, congrArg Real.toNNReal (Room.width_eq_of_le active.2 subset_rfl le), le, g⟩

private lemma realize_grid [DualityAPI] {φ : Profile k I}
    (ne : b.Nonempty) (h : φ.Realized b) :
    ∃ R : Room k (↑b : Set I), R.profile = φ ∧ OnGrid R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hz : R.wN b = 0
  · obtain ⟨S, w, g⟩ := DualityAPI.room k (↑b : Set I)
    refine ⟨S, ?_, fun _ x => (g x).imp fun _ e => NNReal.eq e⟩
    have act : Active (↑b : Set I) b := ⟨ne, subset_rfl⟩
    funext τ
    by_cases ht : τ.On b
    · exact DualityAPI.zero S R act act (w b act) (by rw [← R.coe_wN act, hz]; rfl) ht
    simp [Room.profile, ht]
  exact ⟨R, rfl, fun h => (hz h).elim⟩

private lemma access_pair [DualityAPI] (m : C.Match D)
    (hb : Active (s ∩ t) b) : ∃ R : Room k (↑b : Set I), Access C R ∧ Access D R := by
  obtain ⟨φ, phase, h, h'⟩ := m b hb
  obtain ⟨R, rfl, g⟩ := realize_grid hb.1 phase.1
  exact ⟨R, access_grid ⟨hb.1, fun _ hi => (hb.2 hi).1⟩ h g,
    access_grid ⟨hb.1, fun _ hi => (hb.2 hi).2⟩ h' g⟩

theorem Loom.pricing [DualityAPI] (api : KioskAPI)
    (E : Loom C.toPre D.toPre)
    (overlap : (s ∩ t).Nonempty) (m : C.Match D) :
    ∃ Q : Charge E.pre,
      (∀ x y, Q.h (E.sew x y) = C.h x * D.h y) ∧ FullRate C D Q := by
  obtain ⟨a, ha⟩ := overlap
  apply stages_compact ⟨a, ha⟩
  intro p hp hi
  have hb : Active (s ∩ t) (portion (s ∩ t) p) :=
    ⟨⟨a, mem_portion.mpr ⟨hi, ha⟩⟩, fun _ hj => (mem_portion.mp hj).2⟩
  obtain ⟨R, h, h'⟩ := access_pair m hb
  obtain ⟨w, hw, e⟩ := width_exists rfl h h'
  have stall : Counter.Stall _ p (w : ℝ) (Post C D E hp) := {
    full := rfl
    width := w.coe_nonneg
    nn := Post.nn
    ne := hp.1
    one := post_unit C D E hp
    times := fun f g => ⟨_, f.times g, Pre.bill_t ..⟩
    reach := by
      intro P _ _ down pure z
      obtain ⟨x, v, q, sup⟩ := post_cover C D E hp ⟨a, ha⟩ hi z
      exact down z x (Pre.bill_le_iff.mpr sup) (pure _ _ q)
    compare := post_compare rfl h h' hw
  }
  obtain ⟨fee, width, price⟩ := stall.charge api
  exact ⟨⟨p, hp, fee, width.trans e,
    fun hx hy => price _ _ (post_pure C D E hp hx hy)⟩, rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Exchange
