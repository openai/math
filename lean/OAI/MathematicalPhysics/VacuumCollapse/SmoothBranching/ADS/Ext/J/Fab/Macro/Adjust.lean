module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.MacroDrum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Adjusting macroscopic layouts

Real preparation lemmas used by both catalogues. Moving charges
into bounded-coefficient general position is easy, because after
any small charge moves we can pay for balance on a single pivot,
and still keep angular reach at every template. No quantitative
constants for the real geometry are needed.

This file also contains the deck-coordinate argument for obtaining
the Latin sampling displays. In real variables a small box of
dial positions stays in any desired stencil neighborhood after
restoration. Sampling this box finely is enough: round all the desired
movements themselves, which are the movements that would already
be balanced, and restore. Shadow and price control of restoration
gives coverage.

* `exists_distinct`: angular reach with bounded-coefficient
  charge independence (modulo balance);
* `finite_cover`: passing from neighborhoods to the circuit;
* `adjust`: restore at a single pivot. Continuity (real case),
  shadows, liftability and price control (`K` case);
* `display_covers`: sampling with coverage from arbitrary local
  nets (`Nets`). Constructing a suitably small digit alphabet is
  separate.
* `makeDrumTheory`: these services packaged for both catalogues,
  including actual digit alphabets at decimal price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Macro

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Det
open Filter
open scoped Topology
variable {N : ℕ}

/-! ## Generic charges -/

variable {α : Type} [Fintype α]

/-- Bounded-coefficient relation tests, allowing a specified set of relations. -/
def Avoid (M : ℕ) (P : (α → ℤ) → Prop) (x : α → ℝ) : Prop :=
  ∀ a, (∀ i, (a i).natAbs ≤ M) → ∑ i, (a i : ℝ) * x i = 0 → P a

theorem Avoid.eventually {M : ℕ} {P : (α → ℤ) → Prop} {x : α → ℝ}
    (h : Avoid M P x) : ∀ᶠ y in 𝓝 x, Avoid M P y := by
  have hf : {a : α → ℤ | ∀ i, (a i).natAbs ≤ M}.Finite :=
    Set.Finite.pi' (t := fun _ => {n : ℤ | n.natAbs ≤ M}) fun _ =>
      (Set.finite_Icc (-(M : ℤ)) M).subset fun n (hn : n.natAbs ≤ M) =>
        ⟨by omega, by omega⟩
  apply (eventually_all_finite hf).mpr
  intro a ha
  by_cases hp : P a
  · exact Eventually.of_forall fun _ _ => hp
  have hx : ∑ i, (a i : ℝ) * x i ≠ 0 := mt (h a ha) hp
  have hc : Continuous fun x : α → ℝ => ∑ i, (a i : ℝ) * x i := by fun_prop
  exact (hc.continuousAt.eventually_ne hx).mono fun _ hy e => (hy e).elim

theorem dense_avoid (M : ℕ) : Dense {x : α → ℝ | Avoid M (· = 0) x} := by
  classical
  have key : Dense (⋂ a : {a : α → ℤ // a ≠ 0},
      {x : α → ℝ | ∑ i, (a.val i : ℝ) * x i ≠ 0}) := by
    apply dense_iInter_of_isOpen
    · exact fun _ => isOpen_ne_fun (by fun_prop) continuous_const
    rintro ⟨a, ha⟩ x
    by_cases hx : ∑ i, (a i : ℝ) * x i = 0
    · obtain ⟨j, hj : a j ≠ 0⟩ := Function.ne_iff.mp ha
      let f (t : ℝ) (i : α) := x i + (if i = j then 1 else 0) * t
      have hc : Continuous f := by unfold f; fun_prop
      have tend := hc.continuousAt.continuousWithinAt (x := 0) (s := Set.Ioi 0)
      have hf : f 0 = x := funext fun _ => by simp only [f, mul_zero, add_zero]
      unfold ContinuousWithinAt at tend
      rw [hf] at tend
      apply mem_closure_of_tendsto tend
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simpa [f, mul_add, Finset.sum_add_distrib, hx] using mul_ne_zero
        (show (a j : ℝ) ≠ 0 by exact_mod_cast hj) ht.ne'
    · exact subset_closure hx
  refine key.mono ?_
  intro x hx a _ ha
  by_contra h
  exact (Set.mem_iInter.mp hx ⟨a, h⟩) ha

/-! ## Restore balance at a pivot -/

section
variable {F : Type} [Field F]

def fillQ (p : Quire N) (w : Shape F N) : F :=
  -∑ i ∈ Finset.univ.erase p, (w i).q

def fillB (p : Quire N) (w : Shape F N) : F :=
  -∑ i ∈ Finset.univ.erase p, (w i).q * (w i).y

/-- Change the (charge, pitch) of just the pivot. -/
def adjust (p : Quire N) (w : Shape F N) : Shape F N :=
  Function.update w p ((fillQ p w, fillB p w / fillQ p w, (w p).spin), (w p).I)

variable {w : Shape F N} {p i : Quire N}

theorem adjust_self (p : Quire N) (w : Shape F N) :
    adjust p w p = ((fillQ p w, fillB p w / fillQ p w, (w p).spin), (w p).I) :=
  Function.update_self ..

theorem adjust_else (w : Shape F N) (h : i ≠ p) : adjust p w i = w i :=
  Function.update_of_ne h ..

theorem adjust_spin (p : Quire N) (w : Shape F N) (i : Quire N) :
    (adjust p w i).spin = (w i).spin := by
  by_cases h : i = p
  · subst i; rw [adjust_self]
  · rw [adjust_else _ h]

theorem adjust_I (p : Quire N) (w : Shape F N) (i : Quire N) :
    (adjust p w i).I = (w i).I := by
  by_cases h : i = p
  · subst i; rw [adjust_self]
  · rw [adjust_else _ h]

theorem adjust_balanced (hq : fillQ p w ≠ 0)
    (hs : ∀ i, (w i).spin = 1 ∨ (w i).spin = -1) :
    (adjust p w).Balanced where
  spin i := by rw [adjust_spin]; exact hs i
  charge := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), adjust_self]
    have eq := Finset.sum_congr (s₁ := Finset.univ.erase p) rfl (fun i hi =>
      congrArg Leg.q (adjust_else w (Finset.mem_erase.mp hi).1))
    rw [eq]
    exact neg_add_cancel _
  pitch := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), adjust_self]
    have eq := Finset.sum_congr (s₁ := Finset.univ.erase p) rfl (fun i hi =>
      congrArg (fun v => v.q*v.y) (adjust_else w (Finset.mem_erase.mp hi).1))
    rw [eq]
    change fillQ p w * (fillB p w / fillQ p w) + _ = 0
    rw [mul_div_cancel₀ _ hq]
    exact neg_add_cancel _

theorem fillQ_of_balanced (h : w.Balanced) (p : Quire N) :
    fillQ p w = (w p).q :=
  (eq_neg_of_add_eq_zero_left
    ((Finset.add_sum_erase _ _ (Finset.mem_univ p)).trans h.charge)).symm

theorem fillB_of_balanced (h : w.Balanced) (p : Quire N) :
    fillB p w = (w p).q * (w p).y :=
  (eq_neg_of_add_eq_zero_left
    ((Finset.add_sum_erase _ _ (Finset.mem_univ p)).trans h.pitch)).symm

theorem adjust_of_balanced (h : w.Balanced) (hq : (w p).q ≠ 0) :
    adjust p w = w := by
  funext i
  by_cases hi : i = p
  · subst i
    rw [adjust_self, fillQ_of_balanced h, fillB_of_balanced h, mul_div_cancel_left₀ _ hq]
  · exact adjust_else _ hi
end

theorem continuous_fillQ (p : Quire N) : Continuous (fillQ (F := ℝ) p) := by
  unfold fillQ Leg.q
  fun_prop

theorem continuous_fillB (p : Quire N) : Continuous (fillB (F := ℝ) p) := by
  unfold fillB Leg.q Leg.y
  fun_prop

theorem continuousAt_adjust {w : Shape ℝ N} {p : Quire N} (hq : fillQ p w ≠ 0) :
    ContinuousAt (adjust p) w := by
  rw [continuousAt_pi]
  intro i
  by_cases hi : i = p
  · subst i
    simp only [adjust_self, Leg.I, Leg.spin]
    have a := (continuous_fillQ p).continuousAt (x := w)
    have b := (continuous_fillB p).continuousAt.div a hq
    have c : ContinuousAt (fun y => y p) w := (continuous_apply p).continuousAt
    exact (a.prodMk_nhds (b.prodMk_nhds c.fst.snd.snd)).prodMk_nhds c.snd
  · simp only [adjust_else _ hi]
    exact (continuous_apply i).continuousAt

/-! ## Persistence of signs and genericity -/

theorem eventually_ahead {w : Shape ℝ N} (h : Ahead w) :
    ∀ᶠ v in 𝓝 w, Ahead v := by
  have q (i : Quire N) :
      Tendsto (fun v => (v i).q) (𝓝 w) (𝓝 (w i).q) :=
    (continuous_apply i).fst.fst.continuousAt
  obtain ⟨a, b, c, d, e, f⟩ := h
  unfold Ahead
  simp only [eventually_and, eventually_all]
  exact ⟨q _ (lt_mem_nhds a), q _ (gt_mem_nhds b), q _ (lt_mem_nhds c),
    q _ (lt_mem_nhds d), q _ (gt_mem_nhds e), fun i => q _ (lt_mem_nhds (f i))⟩

theorem Distinct.eventually {w : Shape ℝ N} {M : ℕ} (h : Distinct M w) :
    ∀ᶠ v in 𝓝 w, Distinct M v := by
  have c : Continuous fun (v : Shape ℝ N) i => (v i).q :=
    continuous_pi fun i => (continuous_apply i).fst.fst
  change Avoid M (fun a => ∃ k, ∀ i, a i = k) (fun i => (w i).q) at h
  exact (c.tendsto w).eventually h.eventually

/-- Independence modulo balance, from independence away from one pivot. -/
theorem distinct_of_free {w : Shape ℝ N} (hw : w.Balanced)
    (p : Quire N) (M : ℕ) {x : Quire N → ℝ}
    (hx : Avoid (2*M) (· = 0) x) (he : ∀ i, i ≠ p → (w i).q = x i) :
    Distinct M w := by
  intro a ha h
  have aux : (fun i => a i - a p) = 0 := by
    apply hx
    · exact fun i => (Int.natAbs_sub_le ..).trans (by rw [two_mul]; exact add_le_add (ha i) (ha p))
    · calc
        ∑ i, ((a i - a p : ℤ) : ℝ) * x i
            = ∑ i, ((a i - a p : ℤ) : ℝ) * (w i).q := by
                congr 1
                ext i
                by_cases hi : i = p
                · simp only [hi, sub_self, Int.cast_zero, zero_mul]
                · rw [he i hi]
        _ = 0 := by
          simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, h]
          rw [← Finset.mul_sum, hw.charge, mul_zero, sub_zero]
  exact ⟨a p, fun i => sub_eq_zero.mp (congrFun aux i)⟩

theorem setI_fst {F : Type} (w : Shape F N) (I : Fin 5 → F) (i : Quire N) :
    (w.setI I i).1 = (w i).1 := by cases i <;> rfl

/-- Move all charges except that of the pivot, staying nearby, with
spin fixed and directions of extras fixed. -/
structure Move (w : Shape ℝ N) (q : Quire N → ℝ) (v : Shape ℝ N) : Prop where
  charge (i) : i ≠ .inl 0 → (v i).q = q i
  spin (i) : (v i).spin = (w i).spin
  dir (i) : (v (.inr i)).dir = (w (.inr i)).dir

theorem move_balanced {w : Shape ℝ N} (hw : w.Balanced) (hne : (w (.inl 0)).q ≠ 0)
    {U : Set (Shape ℝ N)} (hu : U ∈ 𝓝 w) :
    ∀ᶠ q in 𝓝 (fun i => (w i).q), ∃ v ∈ U, Move w q v ∧ v.Balanced := by
  let p : Quire N := .inl 0
  have hq : fillQ p w ≠ 0 := (fillQ_of_balanced hw p).trans_ne hne
  -- First move the charges, then rebalance.
  let q₀ := fun i => (w i).q
  let v : (Quire N → ℝ) → Shape ℝ N :=
    fun q i => ((q i, (w i).1.2), (w i).I)
  have tv : Tendsto v (𝓝 q₀) (𝓝 w) := by
    have : Continuous v := by unfold v; fun_prop
    exact this.tendsto q₀
  have ta : Tendsto (fun q => adjust p (v q)) (𝓝 q₀) (𝓝 w) := by
    have c := (continuousAt_adjust hq).tendsto
    rw [adjust_of_balanced hw hne] at c
    exact c.comp tv
  have charge := tv.eventually ((continuous_fillQ p).continuousAt.eventually_ne hq)
  filter_upwards [ta hu, charge] with q hu hq
  refine ⟨adjust (.inl 0) (v q), hu, ?_, adjust_balanced hq hw.spin⟩
  refine ⟨fun i hi => ?_, fun i => adjust_spin .., fun i => ?_⟩
  · rw [adjust_else _ hi]
  · rw [adjust_else _ Sum.inr_ne_inl]; rfl

variable [Stencil]

theorem move_target {m : Model} (kit : PatternKit m) {w : Shape ℝ N} {e : Event ℝ N}
    (hw : Target m w e) {U : Set (Shape ℝ N)} (hu : U ∈ 𝓝 w) :
    ∀ᶠ q in 𝓝 (fun i => (w i).q), ∃ v ∈ U, Move w q v ∧ ∃ e', Target m v e' ∧ e'.s = e.s := by
  have arr := kit.arranged ⟨_, hw⟩
  have t : Tendsto (fun v => (v, e.s)) (𝓝 w) (𝓝 (w, e.s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have near := move_balanced arr.balanced (arr.charge _)
    (t.eventually (kit.restore hw U hu))
  filter_upwards [near] with q ⟨v, g, h, b⟩
  obtain ⟨I, e', hu, he⟩ := g b
  refine ⟨_, hu, ?_, _, he⟩
  refine ⟨?_, ?_, h.dir⟩
  · simpa only [Leg.q, setI_fst] using h.charge
  · simpa only [Leg.spin, setI_fst] using h.spin

theorem exists_distinct {m : Model} (kit : PatternKit m) (t : ℝ) (M : ℕ) :
    ∃ (w : Shape ℝ N) (e : Event ℝ N),
      Target m w e ∧ e.s = t ∧ ∀ᶠ v in 𝓝 w, Ahead v ∧ Distinct M v := by
  obtain ⟨w, e, hw, rfl, ha, _⟩ :=
    kit.build N t 1 0 _ (.inl rfl) isOpen_univ dense_univ
  have near := move_target kit hw (U := {v | Ahead v}) (eventually_ahead ha)
  obtain ⟨q, gen, _, ha, mv, _, g, r⟩ := (dense_avoid (2*M)).inter_nhds_nonempty near
  refine ⟨_, _, g, r, (eventually_ahead ha).and (Distinct.eventually ?_)⟩
  exact distinct_of_free (kit.arranged ⟨_, g⟩).balanced _ _ gen mv.charge

omit [Stencil] in
theorem finite_cover {X : Type*} (P : X → ℝ → Prop)
    (h : ∀ t : ℝ, ∃ x, ∀ᶠ t' in 𝓝 t, ∀ u, Model.SameAngle u t' → P x u) :
    ∃ (n : ℕ) (f : Fin n → X), ∀ t, ∃ i, P (f i) t := by
  choose x hx using h
  let D := 2 * Real.pi
  obtain ⟨s, _, hs⟩ := (isCompact_Icc (a := 0) (b := 0 + D)).elim_nhds_subcover
    (fun t => {t' | ∀ u, Model.SameAngle u t' → P (x t) u}) (fun t _ => hx t)
  refine ⟨s.card, fun i => x (s.equivFin.symm i), fun t => ?_⟩
  have hd : 0 < D := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico hd t 0).exists
  obtain ⟨a, ha, hp⟩ := Set.mem_iUnion₂.mp (hs (Set.Ico_subset_Icc_self hm))
  refine ⟨s.equivFin ⟨a, ha⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hp t ⟨m, by rw [zsmul_eq_mul]; exact (sub_add_cancel _ _).symm⟩

end

/-! ## Transfers and estimates -/

open ZoomCalc Det

variable [Zoom] {N : ℕ} {p : Quire N} {v : Shape K N} {w : Shape ℝ N}

theorem fillQ_shadows (p : Quire N) (h : Shadows v w) :
    Shadows (fillQ p v) (fillQ p w) :=
  .neg (.sum fun i _ => (h.apply i).fst.fst)

theorem fillB_shadows (p : Quire N) (h : Shadows v w) :
    Shadows (fillB p v) (fillB p w) :=
  .neg (.sum fun i _ => (h.apply i).fst.fst.mul (h.apply i).fst.snd.fst)

theorem adjust_shadows (h : Shadows v w) (hq : fillQ p w ≠ 0) :
    Shadows (adjust p v) (adjust p w) := by
  apply Shadows.pi
  intro i
  by_cases hi : i = p
  · subst i; rw [adjust_self, adjust_self]
    have q := fillQ_shadows p h
    exact (q.pair (((fillB_shadows p h).div q hq).pair
      (h.apply p).fst.snd.snd)).pair (h.apply p).snd
  · rw [adjust_else _ hi, adjust_else _ hi]
    exact h.apply i

theorem adjust_lifts {A R : Type} [Reps A R] {f : A → Shape K N} (h : Lifts f)
    (hq : ∀ a, fillQ p (f a) ≠ 0) : Lifts (fun a => adjust p (f a)) := by
  apply LiftsOn.pi
  intro i
  by_cases hi : i = p
  · subst i
    simp only [adjust_self]
    have q : Lifts fun a => fillQ p (f a) :=
      .neg (.sum fun j _ => (h.apply j).fst.fst)
    have b : Lifts fun a => fillB p (f a) :=
      .neg (.sum fun j _ => (h.apply j).fst.fst.mul (h.apply j).fst.snd.fst)
    exact (q.pair ((b.div q (fun a _ => hq a)).pair
      (h.apply p).fst.snd.snd)).pair (h.apply p).snd
  · simp only [adjust_else _ hi]
    exact h.apply i

variable {r : ℝ}

theorem mul_price_lip {x₁ x₂ y₁ y₂ : K}
    (hx : Price 0 x₁) (hy : Price 0 y₂)
    (gx : Price r (x₁ - x₂)) (gy : Price r (y₁ - y₂)) :
    Price r (x₁ * y₁ - x₂ * y₂) := by
  rw [show x₁ * y₁ - x₂ * y₂ = x₁ * (y₁-y₂) + (x₁-x₂) * y₂ by ring]
  exact Price.add (zero_add r ▸ hx.mul gy) (add_zero r ▸ gx.mul hy)

theorem div_price_lip {x₁ x₂ y₁ y₂ : K}
    (hx : Price 0 x₂) (h₁ : Low 0 y₁) (h₂ : Low 0 y₂)
    (gx : Price r (x₁ - x₂)) (gy : Price r (y₁ - y₂)) :
    Price r (x₁ / y₁ - x₂ / y₂) := by
  rw [show x₁ / y₁ - x₂ / y₂ = ((x₁-x₂) - x₂ / y₂ * (y₁-y₂)) / y₁ by
    field_simp [h₁.ne_zero, h₂.ne_zero]
    ring]
  have h := (hx.div h₂).mul gy
  rw [sub_zero, zero_add] at h
  exact sub_zero r ▸ (gx.sub h).div h₁

theorem adjust_price {u : Shape K N} (hu : Shadows u w) (hv : Shadows v w)
    (hq : fillQ p w ≠ 0) (g : Price r (u-v)) :
    Price r (adjust p u - adjust p v) := by
  have q : Price r (fillQ p u - fillQ p v) := by
    unfold fillQ
    rw [← neg_sub', ← Finset.sum_sub_distrib]
    exact .neg (.sum fun i _ => (g.apply i).fst.fst)
  have b : Price r (fillB p u - fillB p v) := by
    unfold fillB
    rw [← neg_sub', ← Finset.sum_sub_distrib]
    exact .neg (.sum fun i _ => mul_price_lip
      (hu.apply i).fst.fst.price (hv.apply i).fst.snd.fst.price
      (g.apply i).fst.fst (g.apply i).fst.snd.fst)

  intro i
  rw [Pi.sub_apply]
  by_cases hi : i = p
  · subst i
    rw [adjust_self, adjust_self]
    exact ⟨⟨q, div_price_lip (fillB_shadows p hv).price
      ((fillQ_shadows p hu).low hq) ((fillQ_shadows p hv).low hq) b q,
      (g.apply p).fst.snd.snd⟩, (g.apply p).snd⟩
  · rw [adjust_else _ hi, adjust_else _ hi]
    exact g.apply i

theorem promote_shadows (a : Leg ℝ) : Shadows (promote a) a :=
  .pair (.pair (.real _) (.pair (.real _) (.real _))) (.real _)

def promoted (w : Shape ℝ N) : Shape K N := fun i => promote (w i)

theorem promoted_shadows (w : Shape ℝ N) : Shadows (promoted w) w :=
  Shadows.pi fun _ => promote_shadows _

theorem promoted_balanced (h : w.Balanced) : (promoted w).Balanced where
  spin i := by
    change K.real (w i).spin = 1 ∨ K.real (w i).spin = -1
    rcases h.spin i with h|h
    · left; rw [h, map_one]
    · right; rw [h, map_neg, map_one]
  charge := by
    change ∑ i, K.real (w i).q = 0
    rw [← map_sum, h.charge, map_zero]
  pitch := by
    change ∑ i, K.real (w i).q * K.real (w i).y = 0
    simp_rw [← map_mul]
    rw [← map_sum, h.pitch, map_zero]

theorem exact_sign {x : K} {a : ℝ} (h : Shadows x a)
    (hs : x = 1 ∨ x = -1) : K.real a = x := by
  rcases hs with rfl|rfl
  · rw [h.uniq Shadows.one, map_one]
  · rw [h.uniq Shadows.one.neg, map_neg, map_one]

end
end

noncomputable section

/-! ## Drum displays by gridding principal legs -/

section
open Det ZoomCalc Filter
open scoped Topology

abbrev Dial := Fin 5 ⊕ Fin 5 ⊕ Cell

namespace Dial
variable {N : ℕ}

section
variable {F : Type}

/-- Write the configurations into dial coordinates. -/
def of (w : Shape F N) (I : Cell → F) : Dial → F
  | .inl i => (w (.inl i)).q
  | .inr (.inl i) => (w (.inl i)).y
  | .inr (.inr c) => I c

def center (w : Shape F N) : Dial → F :=
  of w (fun c => (w (.inl c.1)).I)

/-- Overwrite the principal settings. -/
def paint (w : Shape F N) (l : Line) (x : Dial → F) : Shape F N
  | .inl i =>
      ((x (.inl i), x (.inr (.inl i)), (w (.inl i)).spin), x (.inr (.inr (l.cell i))))
  | .inr i => w (.inr i)

theorem paint_center (w : Shape F N) (l : Line) : paint w l (center w) = w := by
  funext i
  cases i <;> rfl

theorem paint_spin (w : Shape F N) (l : Line) (x : Dial → F) (i) :
    (paint w l x i).spin = (w i).spin := by cases i <;> rfl

theorem paint_stack (w : Shape F N) (l l' : Line) (x : Dial → F) (i) :
    (paint w l x i).1 = (paint w l' x i).1 := by cases i <;> rfl

theorem adjust_stack [Field F] (p : Quire N) (w : Shape F N) (l l' : Line)
    (x : Dial → F) (i) :
    (adjust p (paint w l x) i).1 = (adjust p (paint w l' x) i).1 := by
  by_cases hi : i = p
  · subst i
    simp only [adjust_self, fillQ, fillB, Leg.q, Leg.y, Leg.spin, paint_stack w l l']
  · rw [adjust_else _ hi, adjust_else _ hi, paint_stack w l l']

theorem paint_of (w v : Shape F N) (l : Line) (I : Cell → F)
    (hs : ∀ i, (w i).spin = (v i).spin)
    (he : ∀ i, v (.inr i) = w (.inr i)) :
    paint w l (of v I) = v.setI (I ∘ l.cell) := by
  funext i
  rcases i with i|i
  · rw [paint, hs]
    rfl
  · exact (he i).symm

end

theorem continuous_center : Continuous (center (N := N) (F := ℝ)) := by
  apply continuous_pi
  rintro (i|i|i)
  · exact (continuous_apply _).fst.fst
  · exact (continuous_apply _).fst.snd.fst
  · exact (continuous_apply _).snd

theorem continuous_paint (w : Shape ℝ N) (l : Line) : Continuous (paint w l) := by
  apply continuous_pi
  rintro (i|i)
  · exact ((continuous_apply _).prodMk
      ((continuous_apply _).prodMk continuous_const)).prodMk (continuous_apply _)
  · exact continuous_const

variable [Zoom]

theorem of_shadows {v : Shape K N} {w : Shape ℝ N} (hv : Shadows v w) {I : Cell → K}
    (hi : ∀ c, Shadows (I c) (w (.inl c.1)).I) :
    Shadows (of v I) (center w) := by
  apply Shadows.pi
  rintro (i|i|i)
  · exact (hv.apply _).fst.fst
  · exact (hv.apply _).fst.snd.fst
  · exact hi _

theorem paint_lifts (v : Shape K N) (l : Line) {D : Tablet} {f : D → Dial → K}
    (hf : Lifts f) : Lifts (fun d => paint v l (f d)) := by
  apply LiftsOn.pi
  rintro (i|i)
  · exact ((hf.apply _).pair ((hf.apply _).pair (.const _))).pair (hf.apply _)
  · exact .const _

theorem paint_shadows (w : Shape ℝ N) (l : Line) {x : Dial → K} {y : Dial → ℝ}
    (h : Shadows x y) :
    Shadows (paint (promoted w) l x) (paint w l y) := by
  apply Shadows.pi
  rintro (i|i)
  · exact ((h.apply _).pair ((h.apply _).pair (.real _))).pair (h.apply _)
  · exact promote_shadows _

theorem paint_price (v : Shape K N) (l : Line) {x y : Dial → K} {r : ℝ}
    (h : Price r (x - y)) :
    Price r (paint v l x - paint v l y) := by
  rintro (i|i)
  · refine ⟨⟨h.apply _, h.apply _, ?_⟩, h.apply _⟩
    change Price _ ((v _).spin - (v _).spin)
    rw [sub_self]; exact .zero
  · rw [Pi.sub_apply, paint, paint, sub_self]; exact .zero

end Dial

variable [Zoom]

/-- Enough to generate any local display. -/
def Nets (D : Tablet) (r : ℝ) : Prop :=
  ∀ (x : Dial → ℝ) (U : Set (Dial → ℝ)), U ∈ 𝓝 x →
    ∃ f : D → Dial → K, Lifts f ∧
      (∀ d, ∃ y ∈ U, Shadows (f d) y) ∧
      ∀ᶠ y in 𝓝 x, ∀ z : Dial → K, Shadows z y →
        ∃ d, Shadows (f d) y ∧ Price r (f d - z)

variable {N : ℕ} {w : Shape ℝ N} {p : Quire N}

theorem display_local {D : Tablet} {r : ℝ} (H : Nets D r)
    {U : Set (Shape ℝ N)} (hu : U ∈ 𝓝 w)
    (hw : w.Balanced) (hq : (w (.inl 0)).q ≠ 0) :
    ∃ a : Display D w U, ∀ᶠ w' : Shape ℝ N in 𝓝 w,
      ∀ (v : Shape K N) (I : Cell → K), v.Balanced → Shadows v w' →
      (∀ i, (w i).spin = (w' i).spin) →
      (∀ i, v (.inr i) = promoted w (.inr i)) →
      (∀ c, Shadows (I c) (w' (.inl c.1)).I) →
      ∃ d, ∀ l, Price r (a.rot d l - v.setI (I ∘ l.cell)) := by
  let p : Quire N := .inl 0
  have hq₀ : fillQ p w ≠ 0 := (fillQ_of_balanced hw p).trans_ne hq

  have good : ∀ᶠ x in 𝓝 (Dial.center w),
      ∀ l, adjust p (Dial.paint w l x) ∈ U ∧ fillQ p (Dial.paint w l x) ≠ 0 := by
    rw [eventually_all]
    intro l
    have t := (Dial.continuous_paint w l).tendsto (Dial.center w)
    rw [Dial.paint_center] at t
    have u := (continuousAt_adjust hq₀).tendsto
    rw [adjust_of_balanced hw hq] at u
    exact t.eventually ((u.eventually (p := fun z => z ∈ U) hu).and
      ((continuous_fillQ p).continuousAt.eventually_ne hq₀))
  obtain ⟨f, hf, hst, hit⟩ := H _ _ good
  have dne (l : Line) d : fillQ p (Dial.paint (promoted w) l (f d)) ≠ 0 := by
    obtain ⟨y, hy, g⟩ := hst d
    exact (fillQ_shadows p (Dial.paint_shadows w l g)).ne_zero (hy l).2
  let a : Display D w U := {
    rot := fun d l => adjust p (Dial.paint (promoted w) l (f d))
    lifts := LiftsOn.pi fun l => adjust_lifts (Dial.paint_lifts _ _ hf) (dne l)
    balanced d l := adjust_balanced (dne l d) (fun i => by
      rw [Dial.paint_spin]
      exact (promoted_balanced hw).spin i)
    shadow d l :=
      let ⟨_, hy, g⟩ := hst d
      ⟨_, (hy l).1, adjust_shadows (Dial.paint_shadows w l g) (hy l).2⟩
    extra _ _ _ := adjust_else _ Sum.inr_ne_inl
    stack _ l l' := Dial.adjust_stack _ _ l l' _

    cell d l l' i e := Prod.ext (Dial.adjust_stack ..) (by
      change Leg.I _ = Leg.I _
      rw [adjust_I, adjust_I]
      exact congrArg (fun c => f d (.inr (.inr c))) e)
  }
  refine ⟨a, ((Dial.continuous_center.tendsto w).eventually (hit.and good)).mono ?_⟩
  rintro w' ⟨hit', good'⟩ v I hb hv hs he hi
  obtain ⟨d, hf', price⟩ := hit' _ (Dial.of_shadows hv hi)
  refine ⟨d, fun l => ?_⟩
  have cross := adjust_price (Dial.paint_shadows w l hf')
    (Dial.paint_shadows w l (Dial.of_shadows hv hi))
    (good' l).2 (Dial.paint_price _ l price)
  have hspin (i) : (promoted w i).spin = (v i).spin := by
    change K.real (w i).spin = _
    rw [hs]
    exact exact_sign ((hv.apply i).fst.snd.snd) (hb.spin i)
  -- Adjust does nothing on the desired balanced square.
  rw [Dial.paint_of _ v _ I hspin he] at cross
  have hb' : (v.setI (I ∘ l.cell)).Balanced := by
    constructor
    · intro i; simpa only [Leg.spin, setI_fst] using hb.spin i
    · simpa only [Leg.q, setI_fst] using hb.charge
    · simpa only [Leg.q, Leg.y, setI_fst] using hb.pitch
  have ne := (fillQ_shadows p (Dial.paint_shadows w l (Dial.of_shadows hv hi))).ne_zero
    (good' l).2
  rw [Dial.paint_of _ v _ I hspin he, fillQ_of_balanced hb'] at ne
  rw [adjust_of_balanced hb' ne] at cross
  exact cross

variable [Request] [Design] [Forecast] [Stencil]

theorem display_covers {s : Stage} {D : Tablet} {e : Event ℝ N}
    (kit : PatternKit s.model) (h : Nets D (s.ny 0.2))
    (hw : Target s.model w e) {U : Set (Shape ℝ N)} (hu : U ∈ 𝓝 w) :
    ∃ a : Display D w U, ∀ᶠ t in 𝓝 e.s,
      ∀ u : ℝ, Model.SameAngle u t → Coverage s a.rot u := by
  have arr := kit.arranged (w := w) ⟨_, hw⟩
  obtain ⟨a, ha⟩ := display_local h hu arr.balanced (arr.charge _)
  have near := kit.restore hw _ ha
  have t : Tendsto (fun t => (w, t)) (𝓝 e.s) (𝓝 (w, e.s)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨a, (t.eventually near).mono ?_⟩
  intro s' g u hu
  obtain ⟨J, e', he, hj, hs⟩ := g arr.balanced
  dsimp only at he hj hs
  have tar := kit.period hj (hs.symm ▸ hu)
  have arr' := kit.arranged (w := w.setI J) ⟨_, tar⟩
  exact ⟨_, _, _, tar, rfl, promoted_balanced arr'.balanced, promoted_shadows _,
    fun v I hb hv => he v I hb hv (fun _ => by rw [Leg.spin, Leg.spin, setI_fst])⟩

end

/-! ## Nets and chirp enumeration -/

open scoped DPrice
open Det ZoomCalc

variable [Zoom]

/-- Digits with entries from an interval. -/
abbrev GridDigits (ι : Type) (a : K) := ι → (Zed.floor a).set

theorem card_fun (ι : Type) [Fintype ι] (A : Type) {R : Type} [Reps A R] [Tabular A] :
    tabCard (ι → A) = tabCard A ^ Fintype.card ι := by
  classical
  have h := (Tabulates.pi (t := fun _ : ι => tableZ A) (fun _ => tabulates A)).reads_tabCard
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Nat.cast_pow] at h
  exact Reps.unique h ((reads_tabCard A).pow _)

variable {a : K}
open scoped ZoomCalc.Tablet

theorem in_keys (z : Zed) : z ∈ (Zed.floor a).set ↔ |z.val| ≤ a := by
  rw [Zed.mem_set, Zed.le_floor, Zed.val_abs]

theorem keys_nonempty {ι : Type} (ha : 0 ≤ a) : Nonempty (GridDigits ι a) :=
  ⟨fun _ => ⟨0, (in_keys _).mpr (by rwa [Zed.val_zero, abs_zero])⟩⟩

theorem keys_price (ι : Type) [Fintype ι] {p : ℝ}
    (ha : 0 ≤ a) (hp : p ≤ 0) (h : Price p a) :
    Price (Fintype.card ι * p) (tabCard (GridDigits ι a)) := by
  have hz : 0 ≤ (Zed.floor a).val := show (0 : Zed) ≤ _ from Zed.le_floor.mpr ha
  have c := h.of_le hz a.floor_le
  rw [card_fun, Zed.card_set, max_eq_left (by positivity)]
  exact ((c.add c).add (Price.one.mono hp)).pow _

theorem key_lifts {ι : Type} (i : ι) :
    Lifts (fun d : GridDigits ι a => (d i).val.val) := by
  exact Zed.lifts_val_iff.mpr ((show Lifts (fun d : GridDigits ι a => d) from LiftsOn.id).apply i)

theorem grid_unit (ha : 0 < a) (x : K) (hx : |x| ≤ 1) :
    ∃ d : (Zed.floor a).set, |d.val.val / a - x| ≤ a⁻¹ := by
  have aux (y : K) (hy : 0 ≤ y) (h : y ≤ 1) :
      ∃ d : Zed, |d.val| ≤ a ∧ |d.val - y*a| ≤ 1 := by
    refine ⟨Zed.floor (y*a), ?_, ?_⟩
    · have he : (0 : Zed) ≤ Zed.floor (y*a) := Zed.le_floor.mpr (mul_nonneg hy ha.le)
      rw [abs_of_nonneg (show 0 ≤ (Zed.floor (y*a)).val from he)]
      exact (K.floor_le _).trans (mul_le_of_le_one_left ha.le h)
    · rw [Zed.val_floor, abs_le]
      constructor
      · linear_combination K.lt_floor_add_one (y*a)
      · linear_combination K.floor_le (y*a)
  obtain ⟨d, h, k⟩ : ∃ d : Zed, |d.val| ≤ a ∧ |d.val - x*a| ≤ 1 := by
    rcases le_total 0 x with h|h
    · exact aux x h ((le_abs_self _).trans hx)
    · obtain ⟨d, hd, e⟩ := aux (-x) (neg_nonneg.mpr h) ((neg_le_abs _).trans hx)
      rw [neg_mul] at e
      refine ⟨-d, by rwa [Zed.val_neg, abs_neg], ?_⟩
      rwa [Zed.val_neg, ← abs_neg, neg_sub', neg_neg]
  refine ⟨⟨d, (in_keys _).mpr h⟩, ?_⟩
  rw [div_sub' ha.ne', mul_comm a x, abs_div, abs_of_pos ha, ← one_div]
  exact div_le_div_of_nonneg_right k ha.le

theorem grid_nets (ha : 0 < a) {r : ℝ} (hr : 0 < r) (h : Price r a⁻¹) :
    Nets (Tablet.of (GridDigits Dial a)) r := by
  intro x U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hδ' : 0 < K.real δ := (Shadows.real δ).pos hδ
  let f (d : GridDigits Dial a) (i : Dial) :=
    K.real (x i) + (d i).val.val / a * K.real δ
  refine ⟨f, ?_, ?_, ?_⟩
  · exact LiftsOn.pi fun i => (LiftsOn.const _).add
      (((key_lifts i).div (.const _) (fun _ _ => ha.ne')).mul (.const _))
  · intro d
    have b (i : Dial) : |f d i - K.real (x i)| ≤ K.real δ := by
      dsimp only [f]
      rw [add_sub_cancel_left, abs_mul, abs_div, abs_of_pos ha, abs_of_pos hδ']
      exact mul_le_of_le_one_left hδ'.le
        (div_le_one_of_le₀ ((in_keys _).mp (d i).property) ha.le)
    have lim (i : Dial) : Limited (f d i) := by
      have t := (Limited.real δ).of_abs_le ((b i).trans (le_abs_self _))
      exact sub_add_cancel (f d i) (K.real (x i)) ▸ t.add (.real _)
    choose y g using lim
    refine ⟨y, hball (Metric.mem_closedBall.mpr ((dist_pi_le_iff hδ.le).mpr ?_)), .pi g⟩
    intro i
    rw [Real.dist_eq]
    exact ((g i).sub (.real _)).abs.le (.real _) (b i)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  intro z hz
  have b (i : Dial) : |(z i - K.real (x i)) / K.real δ| ≤ 1 := by
    have g := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hy) i
    rw [Real.dist_eq] at g
    rw [abs_div, abs_of_pos hδ']
    exact div_le_one_of_le₀ (((hz.apply i).sub (.real _)).abs.lt (.real _) g).le hδ'.le
  choose d hd using fun i => grid_unit ha _ (b i)
  have g : Price r (f d - z) := by
    intro i
    rw [Pi.sub_apply]
    dsimp only [f]
    have u := (h.of_abs_le ((hd i).trans (le_abs_self _))).mul (Price.real δ)
    rw [sub_mul, div_mul_cancel₀ _ hδ'.ne', add_zero] at u
    convert u using 1
    abel
  have same := (g.high hr).shadows.add hz
  rw [sub_add_cancel, zero_add] at same
  exact ⟨d, same, g⟩

variable [Request] [Design] [Forecast] [Stencil] [StencilLaw]

theorem exists_drum (s : Stage) (hs : s.Valid) : Nonempty (Drum s) := by
  have kit : PatternKit s.model := StencilLaw.kit hs.frame.plane.model_jcond
  have hn : 0 < s.n := mon_pos _
  have hq := hs.Q_pos
  have pn : ExactPrice (s.fy (-s.β)) s.n := ExactPrice.mon _
  have dec : s.fy (-s.β) ≤ 0 := by eprice [s.weight_pos]
  have rise : 0 < s.ny 0.2 := by eprice [s.weight_pos]
  have g := grid_nets hn rise (by dprice s.weight_pos [pn])
  refine ⟨{
    Digit := Tablet.of (GridDigits Dial s.n)
    size := ?_
    nonempty := keys_nonempty hn.le
    show_rot hw hu := display_covers kit g hw hu
    Chirp := Tablet.of (GridDigits Cell (s.n.sqrt / s.Q))
    size_chirp := ?_
    step := fun d i => (d i).val.val * s.Q
    step_lifts := LiftsOn.pi fun i => (key_lifts i).mul (.const _)
    step_ok := ?_
    step_covers := ?_
  }⟩
  · apply (keys_price Dial hn.le dec pn.price).mono
    rw [show Fintype.card Dial = 35 by simp [Dial, Cell]]
    norm_num1
    eprice [s.weight_pos]
  · have p : Price (s.fy (-s.β)) (s.n.sqrt / s.Q) := by
      rw [div_eq_mul_inv]
      dprice s.weight_pos [pn.price.sqrt, hs.Q_inv_price]
    apply (keys_price Cell (div_nonneg (K.sqrt_nonneg _) hq.le) dec p).mono
    rw [show Fintype.card Cell = 25 by simp [Cell]]
    norm_num1
    eprice [s.weight_pos]
  · intro d i
    constructor
    · rw [mul_div_cancel_right₀ _ hq.ne']
      exact (d i).val.int
    · rw [abs_mul, abs_of_pos hq, ← le_div_iff₀ hq]
      exact (in_keys _).mp (d i).property
  · intro f hf
    let z (i) : Zed := ⟨f i / s.Q, (hf i).1⟩
    have h (i) : |(z i).val| ≤ s.n.sqrt / s.Q := by
      change |f i / s.Q| ≤ _
      rw [abs_div, abs_of_pos hq]
      exact div_le_div_of_nonneg_right (hf i).2 hq.le
    exact ⟨fun i => ⟨z i, (in_keys _).mpr (h i)⟩, funext fun i => div_mul_cancel₀ _ hq.ne'⟩

end

public section
section
open Det

theorem makeDrumTheory [Request] [Design] [Forecast] [Stencil] [StencilLaw] :
    DrumTheory where
  distinct _ t M h := exists_distinct (StencilLaw.kit h) t M
  roll := exists_drum
  finite_cover := finite_cover

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.Macro.makeDrumTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Macro
