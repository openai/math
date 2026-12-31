module

public import OAI.Geometry.Langlands.EF.Currency.Issue
import OAI.Geometry.Langlands.EF.Currency.Spokes.Pack.SpokeFactor
import OAI.Geometry.Langlands.EF.CurrencyVolume
import OAI.Geometry.Langlands.EF.DSLOps

/-!
Making the rim-message factorization of a job term,
branching over events. Then assembling a stage.
-/

public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

namespace Window

open Param Template

variable {k Z : ℕ} {p : Plan k Z} {c : Catalog p} {t : Tuning c}
    {P K v : ℕ} (w : Window t P K v)
variable (h : Span p)

open Spokes Filter

private def pack (e : Event c h) :
    Pack (p.wires h.val) (e.size w.n) (2^t.param.b) v :=
  (Spokes.pack _ _ w.pos (fun i => (w.dues_lt e i).le)).some

section

variable (a : Fin h.val → t.param.Tok K v) (j : t.param.Job K v h.val)

private def hub (m : Fin (h.val+1) → t.param.Msg v) : ℤ :=
  select (w.Accept h a j) (fun e => (w.pack h e).hub m)

private def node (i : Fin (h.val+1)) (x : t.param.Port v × t.param.Port v)
    (m : t.param.Msg v) : ℤ :=
  select (w.Accept h a j) (fun e =>
    (w.pack h e).node (w.year.gates e (knob h a j)) i (t.sides x) m)

private lemma factors (x) :
    w.term h a j x = ∑ᶠ m, w.hub h a j m * ∏ᶠ i, w.node h a j i (nodePorts x i) (m i) := by
  by_cases ok : ∃ e, w.Accept h a j e
  · obtain ⟨e,ha⟩ := ok
    rw [term_yes ha]
    simp only [hub, node, select_yes (w.unique h a j) ha]
    exact (w.pack h e).factor _ _ _ (t.agree x)
  · simp [term_no ok, hub, select_no ok]

private lemma bounded_select {f} (small : ∀ e, (f e : ℤ).natAbs ≤ 2 ^ total (e.size w.n)) :
    (select (w.Accept h a j) f).natAbs ≤ 2^(t.param.M*v) := by
  by_cases ok : ∃ e, w.Accept h a j e
  · obtain ⟨e,ha⟩ := ok
    rw [select_yes (w.unique h a j) ha]
    refine (small _).trans (Nat.pow_le_pow_right (by decide) ((w.event_width _).trans ?_))
    exact Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans t.height)
  · simp [select_no ok]

private lemma active_select {f} (ne : select (w.Accept h a j) f ≠ 0)
    {i m} (good : ∀ e, f e ≠ 0 → Spokes.Active (p.wires h.val) (e.size w.n) i m) :
    Param.Active j i m := by
  by_cases ok : ∃ e, w.Accept h a j e
  · obtain ⟨e,ha⟩ := ok
    rw [select_yes (w.unique h a j) ha] at ne
    rw [Param.Active, dues ha]
    exact good _ ne
  · exact (ne (select_no ok _)).elim

end

private def weight (C : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 272 * (C + weight C n) + 1

section

variable {X : Type} [Bits X]

private lemma tv_sum {I : Type} [Finite I] {C n : ℕ} (hn : 0 < n)
    {f : I → X → ℤ} (h : ∀ i, TV (C*n) (f i)) :
    TV (weight C (Nat.card I)*n) (fun x => ∑ᶠ i, f i x) := by
  classical
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, weight, one_mul, Finset.sum_empty]
    exact TV.zero.mono hn
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, weight, Finset.sum_insert hi]
    refine ((h i).add ih).mono ?_
    rw [add_mul, mul_assoc, add_mul, one_mul]
    exact Nat.add_le_add_left hn _

private lemma tv_select {a : X → Fin h.val → t.param.Tok K v} {j : X → t.param.Job K v h.val}
    (ra : Rewire a) (rj : Rewire j) {C} {f : X → Event c h → ℤ}
    (hf : ∀ e, TV (C * pace v) (fun x => f x e)) :
    TV (weight (2+C) (Nat.card (Event c h)) * pace v)
      (fun x => select (w.Accept h (a x) (j x)) (f x)) := by
  refine tv_sum (lt_of_lt_of_le w.pos (le_pace v)) fun e => ?_
  refine ((tv_and (tv_same ((ra.cget _).csnd.csnd) (.const _))
    (tv_same rj.csnd.csnd (.const _))).mul (hf e)).mono ?_
  rw [width_prod, width_bitVec, width_fun, Nat.card_fin, width_bitVec, add_mul 2, two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (w.tag_small.trans (le_pace _))
    ((w.tags_small h).trans (le_pace _))) _

private lemma knob_rw {a : X → Fin h.val → t.param.Tok K v} {j : X → t.param.Job K v h.val}
    (ra : Rewire a) (rj : Rewire j) :
    Rewire (fun x => knob h (a x) (j x)) :=
  .pair (.pi fun i => .pair (ra.cget i).cfst (ra.cget i).csnd.cfst) (.pair rj.cfst rj.csnd.cfst)

end

variable (t) in
private def hubCost :=
  weight (2 + ((h.val+1) * 2^t.param.b + t.T)) (Nat.card (Event c h))

private lemma tv_hub :
    TV (hubCost t h * pace v)
      (fun (a,j,m) => w.hub h a j m) := by
  refine w.tv_select h .fst (.comp .fst .snd) (fun e => ?_)
  refine ((w.pack h e).tv_hub.rewire (.comp .snd .snd)).mono ?_
  rw [add_mul, Nat.card_fin, mul_assoc]
  have hp := le_pace v
  have := (w.event_width e).trans (Nat.mul_le_mul_left _ hp)
  gcongr

variable (t K) in
private def nodeCost :=
  weight (2 + (2^t.param.b + Nat.card (Dot k) * Year.weight k h.val * K + t.T))
    (Nat.card (Event c h))

private lemma tv_node (i) :
    TV (nodeCost t K h * pace v)
      (fun (a,j,x,m) => w.node h a j i x m) := by
  refine w.tv_select h .fst (.comp .fst .snd) (fun e => ?_)
  refine (((w.pack h e).tv_node i (w.year.small e)).rewire
    (.pair (knob_rw h .fst (.comp .fst .snd))
      (.pair (t.sides_rw.comp (.comp .fst (.comp .snd .snd)))
        (.comp .snd (.comp .snd .snd))))).mono ?_
  simp only [add_mul, mul_assoc]
  have hp := le_pace v
  have := (w.event_width e).trans (Nat.mul_le_mul_left _ hp)
  gcongr

variable (t K v) in
private def Wide : Prop :=
  ∀ h, hubCost t h * pace v ≤ K*v*(1+v.log2)^K ∧
       nodeCost t K h * pace v ≤ K*v*(1+v.log2)^K

private def path (wide : Wide t K v) : Path t.param K v h.val where
  hub := w.hub h
  node i a j := w.node h a j i
  hub_tv := (w.tv_hub h).mono (wide h).1
  node_tv i := (w.tv_node h i).mono (wide h).2
  hub_height _ _ _ :=
    w.bounded_select h _ _ (fun e => (w.pack h e).height_hub _)
  node_height _ _ _ _ _ :=
    w.bounded_select h _ _ (fun e => (w.pack h e).height_node ..)
  hub_zero ne i :=
    w.active_select h _ _ ne (fun e ne => (w.pack h e).active_hub ne i)
  node_zero ne :=
    w.active_select h _ _ ne (fun e ne => (w.pack h e).active_node _ ne)

private lemma tensor (wide : Wide t K v) : (w.path h wide).tensor = w.term h :=
  funext fun _ => funext fun _ => funext fun _ => (w.factors h ..).symm

private def stage (target : p.Target) (wide : Wide t K v) : Stage t.param P K v where
  arc := w.arc
  one := w.one
  path valid := w.path ⟨_, valid⟩ wide
  two valid a bins x := by
    rw [tensor]
    exact w.two ⟨_,valid⟩ a bins x
  cheap valid a _ j := by
    rw [tensor]
    exact w.cheap ⟨_,valid⟩ a target j

private lemma enough (hk : 2 ≤ K) (C : ℕ) :
    ∀ᶠ v in atTop, C * pace v ≤ K*v*(1+v.log2)^K := by
  filter_upwards [log2_large C] with v hv
  calc C * pace v ≤ (1+v.log2) * pace v := Nat.mul_le_mul_right _ (by omega)
       _ = v * (1+v.log2)^2 := by unfold pace; ring
       _ ≤ K*v*(1+v.log2)^K := by
          have : v ≤ K*v := Nat.le_mul_of_pos_left _ (by omega)
          gcongr

variable (t)

lemma stages (target : p.Target) (avail : c.Available) (P) (hP : 0 < P) :
    ∃ K, ∀ᶠ v in atTop, Nonempty (Stage t.param P K v) := by
  obtain ⟨K, hk, ev⟩ := windows t avail P hP
  have wide : ∀ᶠ v in atTop, Wide t K v :=
    eventually_all.mpr fun _ => (enough hk _).and (enough hk _)
  refine ⟨K, ?_⟩
  filter_upwards [ev, wide] with v w hw
  exact ⟨w.some.stage target hw⟩

end Window

end OAI.Geometry.Langlands.EF.Currency
