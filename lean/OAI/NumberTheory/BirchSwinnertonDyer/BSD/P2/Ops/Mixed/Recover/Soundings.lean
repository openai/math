module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Recover

open Canvas Mirage Real

variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}
   {c : Factorial} {X : Rectangle K} {F : Level} {I : Index}

@[expose] public section

abbrev pool (c : Factorial) (F : Level) (K : Type) [Fintype K] (I : Index) :=
  pairs ((cv c F).scale K) I

def diff (X : Rectangle K) (x : Lists I (Canvas.Box P X.2)) (r : Pair I) :=
  inflate P (degrees P X.2 r.n) (delta x r)

/-- A constraint on ordinary representatives, simultaneously realizable
with any finite number of such constraints by centering lists. -/
def Forces (U : Subobject (tape P c F X)) (p : ℕ → Sec P → Prop) :=
  ∀ (I : Index) (x : Lists I (Canvas.Box P X.2)),
    BB ((cv c F).scale K) F (std X.1) x →
    In ((cv c F).read P X.2 (std X.1) I x) U →
    ∀ᶠ r in pool c F K I, p r.n (diff X x r)

end

omit [DecidableEq K] in
public lemma upstream {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ r in pool c F K I, p r.n := (pairs_tendsto _ _).eventually (c.toFilter_le h)

section Mesh

variable {p : ℝ → ℕ → Sec P → Prop} (hx : (std X.1).Valid F)

structure Stable (p : ℝ → ℕ → Sec P → Prop) : Prop where
  zero : ∀ u n, p u n 0
  add : ∀ u v, u < v → ∀ᶠ n in atTop, ∀ a b, p v n a → p v n b → p u n (a+b)

def Through (p : ℝ → ℕ → Sec P → Prop) (t : ℝ) (U : Subobject (tape P c F X)) :=
  ∀ u, u < t → Forces U (p u)

include hx

lemma step {f g : Score (Subobject (tape P c F X))}
    (hp : Stable p) (hf : f.Bounded)
    (h : ∀ a b, Through p (a+b) (f.level a ⊓ g.level b))
    (t) : Through p t ((f+g).level t) := by
  intro u hut
  obtain ⟨v, huv, hvt⟩ := exists_between hut
  obtain ⟨s, le⟩ := hf.finite_mesh (g:=g) hvt
  suffices hz : Through p v (s.sup (fun a => f.level a ⊓ g.level (v-a))) by
    intro _ _ bx h
    exact hz u huv _ _ bx (h.mono le)
  refine Finset.sup_induction (p := Through p v) ?_ ?_ (fun a _ => by simpa using h a (v-a))
  · intro w _ I x bx h
    have e := (roomRead_eq_zero hx bx).mp (in_bot.mp h)
    filter_upwards [(cost_zero_iff_delta ..).mp e] with r e
    rw [diff, e, map_zero]; exact hp.zero ..
  intro U hU V hV w hw I x bx h
  obtain ⟨y, z, hy, hz, e⟩ := in_sup.mp h
  obtain ⟨y, by', rfl⟩ := roomRead_surj hx y
  obtain ⟨z, bz, rfl⟩ := roomRead_surj hx z
  have ec := (roomRead_eq hx bx (by'.add bz)).mp ((roomRead_add hx by' bz).trans e).symm
  obtain ⟨l, hwl, hl⟩ := exists_between hw
  filter_upwards [(cost_sub_zero_iff_pairs ..).mp ec, hU l hl _ _ by' hy, hV l hl _ _ bz hz,
    upstream (hp.add _ _ hwl)] with r e a b add
  rw [diff, e, delta_add, map_add]; exact add _ _ a b

end Mesh

section Jets
variable (z : Pt P) (w : K → ℝ)

def weighs (l : List K) (t : ℝ) (n : ℕ) (s : Sec P) : Prop :=
  ∀ m : K → ℕ, see (trows z m) s ≠ 0 →
    n.factorial * t ≤ (l.map (fun i => w i * m i)).sum

omit [DecidableEq K] in
lemma stable (l : List K) : Stable (weighs z w l) := by
  constructor
  · simp [weighs]
  · exact fun u v huv => Eventually.of_forall fun n a b ha hb m hm =>
      (mul_le_mul_of_nonneg_left huv.le (by positivity)).trans (by
        by_cases h : see (trows z m) a = 0
        · rw [map_add, h, zero_add] at hm; exact hb m hm
        exact ha m h)

variable [∀ i, (P i).IsArith]
 (hx : (std X.1).Valid F)
 (hz : ∀ i, (P i).GoodPoint (z i) F) (hw : ∀ i, 0 < w i)

include hx hz hw

lemma leaf_case (i : K) (t : ℝ) :
    Forces (((leaf P c F X (.jet i (z i))).scale (w i)).level t) (weighs z w [i] t) := by
  rw [Score.level_scale _ (hw i)]
  have hr := (Rows.rows (cv c F) (t / w i)).add_one
  intro I x bx h
  change In _ (((cv c F).jetScore _ _ _ i (z i)).level _) at h
  rw [jetScore_level_eq hx (hz i) hr] at h
  filter_upwards [(in_jetCut hx (hz i) hr bx).mp h] with r h m hm
  rw [vanish_iff_order, ←Sec.order_jet] at h
  have he : rows (t / w i) r.n + 1 ≤ m i := by
    by_contra! hlt
    apply hm
    rw [diff, ← see_jet z m _ i, PowerSeries.coeff_of_lt_order _ ((Nat.cast_lt.mpr hlt).trans_le h), map_zero]
  rw [List.map_singleton, List.sum_singleton, ←div_le_iff₀' (hw i), mul_div_assoc]
  refine (Nat.lt_floor_add_one _).le.trans ?_
  exact_mod_cast he

lemma jet_case (i : K) (l : List K) (t : ℝ) :
    Through (weighs z w (i::l)) t (((stick z w i l).eval (leaf P c F X)).level t) := by
  induction l generalizing i t with
  | nil =>
    intro u h I x bx hx'
    exact leaf_case z w hx hz hw i u I x bx (hx'.mono (Score.antitone _ h.le))
  | cons j l ih =>
    simp only [stick, Term.eval]
    apply step hx (stable ..) ((mark_bounded ..).scale _)
    intro a b u hu I x bx h
    rw [in_inf] at h
    filter_upwards [leaf_case z w hx hz hw i a I x bx h.1, ih j b (u-a) (by linarith) I x bx h.2]
      with r h k m hm
    have := h m hm
    rw [List.map_singleton, List.sum_singleton] at this
    rw [List.map_cons, List.sum_cons, show u = a+(u-a) by ring, mul_add]
    exact add_le_add this (k m hm)

end Jets

@[expose] public section

/-- The literal bounds, reading scale `K = n!`. -/
structure Listed (F : Level) (X : Rectangle K) (n : ℕ) (s : Sec P) : Prop where
  pure : s.Pure (degrees P X.2 n)
  field : s.AtLevel F
  cheap : ∀ (v : AbsPlace) m, v.abs (s.coeff m) ≤ exp (n.factorial * std X.1 (.inl v))

lemma listed (hx : (std X.1).Valid F) (U : Subobject (tape P c F X)) :
    Forces U (Listed F X) := by
  intro I x bx _
  filter_upwards [BB.pairs_exact ((cv c F).coords P X.2) bx hx] with r h
  have h := (all_coeff_inflate P _ _ _ Exact.zero).mpr h
  exact ⟨pure_inflate _ _ _, fun m => (h m).1, fun v m => (h m).2 v⟩

end

public lemma steer : Tendsto Nat.factorial atTop atTop :=
  tendsto_atTop_mono Nat.self_le_factorial tendsto_id

lemma absorbs {e : ℝ} (he : 0 < e) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A ≤ exp (n.factorial * e) :=
  (tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp steer).atTop_mul_const he)).eventually
    (eventually_ge_atTop A)

section Disk

variable (D : Disk P) (p : Pole)

def sounds (t : ℝ) (n : ℕ) (s : Sec P) : Prop :=
  ∀ (v : AbsPlace), D.here v →
    gauge v D.x D.rate s ≤ exp (n.factorial * (p (.inl v) - t))

omit [DecidableEq K] in
lemma sound_stable : Stable (sounds D p) := by
  constructor
  · intro u n v _; rw [Mirage.gauge_zero]; positivity
  intro a b h
  filter_upwards [absorbs (sub_pos.mpr h) 2] with n hn x y hx hy v hv
  refine ((gauge_add ..).trans (add_le_add (hx v hv) (hy v hv))).trans ?_
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
  rw [← exp_add, ←mul_add, add_comm (b-a), sub_add_sub_cancel]

def localBound (t : ℝ) (n : ℕ) (s : Sec P) : Prop :=
  ∀ (v : AbsPlace), D.here v → norm v s ≤ exp (n.factorial * (p (.inl v) - t))

omit [DecidableEq K] in
lemma improves (l : List K) (he : l = Finset.univ.toList)
    {n s a b}
    (h : localBound D p a n s)
    (k : weighs D.x (fun _ => 1) l (b / D.rate) n s) :
    sounds D p (a+b) n s := by
  intro v hv
  let r : ℝ := n.factorial * (b / D.rate)
  have hs : deep D.x s ⌈r⌉₊ := by
    intro m hm
    by_contra! h'
    rw [Nat.lt_ceil] at hm
    exact hm.not_ge (by simpa [he, r] using k m h')
  apply ((gauge_cost _ _ _ hs).trans (mul_le_mul_of_nonneg_right (h v hv) (exp_pos _).le)).trans
  rw [←exp_add, exp_le_exp]
  have m : n.factorial * b ≤ (⌈r⌉₊ : ℝ) * D.rate :=
    (div_le_iff₀ D.pos).mp (by rw [mul_div_assoc]; exact Nat.le_ceil _)
  linarith

variable (hx : (std X.1).Valid F) (hD : D.cell.Valid F)

include hx hD

lemma local_case (a) :
    Through (localBound D (std X.1)) a ((leaf P c F X (.pin D.cell)).level a) := by
  intro u hu I x bx h
  have hm := (in_pinScore hx hD D.cell_pos bx a).mp h
  let ε := (a-u)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hu)
  filter_upwards [hm, upstream (absorbs he (cap P)),
    (pairs_tendsto _ I).eventually (((cv c F).coords P X.2).slow _ he)]
    with r h hc hn v hv
  let A := exp (r.n.factorial * ε)
  let B := exp (r.n.factorial * (std X.1 (.inl v) - a⁺))
  have hb j : v.abs (delta x r j) ≤ B := by
    have := (h j).2 v
    simp [D.cell_apply, hv] at this
    exact this
  rw [diff, inflate_def]
  apply ((norm_sum ..).trans (Finset.sum_le_card_nsmul _ _ (B*A) (fun j _ =>
    (norm_smul ..).trans (mul_le_mul (hb j) ((norm_ofMon ..).trans hc) (norm_nonneg ..)
      (exp_pos _).le)))).trans
  rw [Finset.card_univ, nsmul_eq_mul]
  apply le_trans (b := A*(B*A)) (mul_le_mul_of_nonneg_right hn (by unfold A B; positivity))
  unfold A B
  rw [← exp_add, ←exp_add, exp_le_exp,
    ←mul_add, ←mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold ε; linarith [le_posPart a]) (by positivity)

lemma disk_case [∀ i, (P i).IsArith] (hz : ∀ i, (P i).GoodPoint (D.x i) F) (t : ℝ) :
    Through (sounds D (std X.1)) t ((((Test.disk D).expr).eval (leaf P c F X)).level t) := by
  rw [Test.expr]
  cases hl : (Finset.univ (α:=K)).toList with
  | nil =>
    intro u hu I x bx h
    filter_upwards [local_case D hx hD t u hu I x bx h] with r h v hv
    exact (gauge_le_norm ..).trans (h v hv)
  | cons i l =>
    simp only [Disk.listen, Term.eval]
    apply step hx (sound_stable ..) (mark_bounded ..)
    intro a b u hu I x bx h
    obtain ⟨d, hd, hda⟩ := exists_between (show u-b < a by linarith)
    rw [in_inf, Score.level_scale _ D.pos] at h
    have he : (u-d) / D.rate < b / D.rate := (div_lt_div_iff_of_pos_right D.pos).mpr (by linarith)
    filter_upwards [local_case D hx hD a d hda I x bx h.1,
      jet_case D.x _ hx hz (fun _ => zero_lt_one) i l _ _ he I x bx h.2]
      with r h k
    simpa using improves D _ _ hl.symm h k

end Disk

@[expose] public section

structure Stage (P : K → Pencil) where
  c : Factorial
  X : Rectangle K
  t : Twist P
  L : ℝ

structure Reading (P : K → Pencil) where
  F : Level
  n : ℕ
  s : Sec P

namespace Stage

variable (d : Stage P)

abbrev Y := d.X + d.t.enlarge d.L

abbrev gate (F) (T : Test P) :=
  (T.expr.eval (leaf P d.c F d.Y)).level (T.threshold d.t d.L)

def screen (F) (A : Finset (Test P)) :=
  ⨅ T ∈ A, d.gate F T

lemma screen_anti (F) : Antitone (d.screen F) :=
  fun _ _ h => le_iInf₂ (fun T hT => iInf₂_le T (h hT))

/-- Ordinary constraints ensured by finitely many tests. -/
def evidence : Filter (Reading P) where
  sets := {p | ∃ A, ∀ᶠ F in atTop, Forces (d.screen F A) (fun n s => (⟨F, n, s⟩ : Reading P) ∈ p)}
  univ_sets := ⟨∅, Eventually.of_forall fun _ _ _ _ _ => Eventually.of_forall fun _ => trivial⟩
  sets_of_superset := fun ⟨A, h⟩ e => ⟨A, h.mono fun _ h _ _ b i => (h _ _ b i).mono fun _ a => e a⟩
  inter_sets := by
    classical
    rintro _ _ ⟨A, h⟩ ⟨B, k⟩
    use A ∪ B
    filter_upwards [h, k] with F h k _ _ b i
    exact (h _ _ b (i.mono (d.screen_anti F Finset.subset_union_left))).and
      (k _ _ b (i.mono (d.screen_anti F Finset.subset_union_right)))

lemma ensure {p} : d.evidence.Eventually p ↔
    ∃ A, ∀ᶠ F in atTop, Forces (d.screen F A) (fun n s => p ⟨F, n, s⟩) := Iff.rfl

lemma field : Tendsto Reading.F d.evidence atTop := fun _ h =>
  d.ensure.mpr ⟨∅, (eventually_mem_set.mpr h).mono fun _ h _ _ _ _ => Eventually.of_forall fun _ => h⟩

lemma index : Tendsto Reading.n d.evidence atTop := fun _ h =>
  d.ensure.mpr ⟨∅, Eventually.of_forall fun _ _ _ _ _ => upstream (eventually_mem_set.mpr h)⟩

lemma scale : Tendsto (fun r => r.n.factorial) d.evidence atTop := steer.comp d.index

lemma bounds : ∀ᶠ r in d.evidence, Listed r.F d.Y r.n r.s :=
  d.ensure.mpr ⟨∅, (std_valid d.Y.1).mono fun _ h => listed h _⟩

lemma test (T : Test P) {p} (h : ∀ᶠ F in atTop, Forces (d.gate F T) p) :
    ∀ᶠ r in d.evidence, p r.n r.s :=
  d.ensure.mpr ⟨{T}, h.mono fun _ h => by simpa [screen]⟩

variable [∀ i, (P i).IsArith]

lemma divisor (S : Slice P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in d.evidence, ∀ m : K → ℕ,
      (∑ i, S.wt i * m i) < r.n.factorial * (d.t.meter S.quota - ε) →
      see (trows S.x m) r.s = 0 := by
  let T := Test.divisor S
  let t := d.t.meter S.quota - ε
  have ht : t < T.threshold d.t d.L := by
    rw [Test.threshold, show T.slope = 0 from rfl, zero_mul, zero_add]; exact sub_lt_self _ he
  have h : ∀ᶠ r in d.evidence,
      weighs S.x S.wt (S.i :: S.others.toList) t r.n r.s := by
    apply d.test T (p := weighs _ _ _ _)
    filter_upwards [std_valid d.Y.1, eventually_all.mpr
      (fun i => Pencil.eventually_goodPoint (P i) (S.x i))]
      with F hx hz
    exact jet_case S.x S.wt hx hz S.wt_pos S.i S.others.toList _ _ ht
  filter_upwards [h] with r h m hm
  by_contra! h'
  apply hm.not_ge
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.i)]
  simpa [Slice.others] using h m h'

omit [Fintype K] [DecidableEq K] [∀ i, (P i).IsArith] in
lemma capY : std d.Y.1 = std d.X.1 + d.L • Pole.H :=
  (map_add ..).trans (congrArg _ (std_pin (Pole.isPin_H.smul _)))

lemma disk (D : Disk P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in d.evidence, ∀ v, D.here v →
      gauge v D.x D.rate r.s ≤ exp (r.n.factorial * (std d.X.1 (.inl v) + d.t.meter D.g + ε)) := by
  let T := Test.disk D
  let t := T.threshold d.t d.L - ε
  have h : ∀ᶠ r in d.evidence, sounds D (std d.Y.1) t r.n r.s := by
    apply d.test T (p := sounds _ _ _)
    filter_upwards [std_valid d.Y.1, D.cell.eventually_atLevel,
      eventually_all.mpr (fun i => Pencil.eventually_goodPoint (P i) (D.x i))]
      with F hx hc hz
    exact disk_case D hx ⟨D.isPin, hc⟩ hz _ _ (sub_lt_self _ he)
  filter_upwards [h] with r h v hv
  have e (s : Twist P) : s.meter T.mark = -s.meter D.g := by
    clear h hv he
    induction s using Twist.induction <;> simp_all only [Twist.meter, Twist.total_add, Twist.total_zero,
      Twist.total_twist, T, Test.mark] <;> ring
  apply (h v hv).trans_eq
  rw [d.capY]; congr 2
  simp [t, Test.threshold, e, show T.slope = D.alpha from rfl, D.alpha_eq hv]
  ring

end Stage
end
end Recover
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
