module
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Path

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy Filter

/-- Schedule and meet a countable family of demands for each state reached.
Assume each can be met in some extension from any state. -/
theorem schedule {Q : Type*} [Preorder Q] (D : Q → Type*)
    (hc : ∀ q, Countable (D q)) (done : ∀ {q}, D q → Q → Prop)
    (step : ∀ {q} (d : D q) (r : Q), ∃ r', r ≤ r' ∧ done d r') (q₀ : Q) :
    ∃ s : ℕ → Q, s 0 = q₀ ∧ Monotone s ∧
      ∀ a (d : D (s a)), ∃ b, a ≤ b ∧ done d (s b) := by
  classical
  choose g hg using (fun q => exists_surjective_nat (Option (D q)))
  have hdense (q : Q) (n : ℕ) (r : Q) : ∃ r', r ≤ r' ∧ ∀ d, g q n = some d → done d r' := by
    cases g q n
    · exact ⟨r, le_rfl, fun _ h => by cases h⟩
    · next d =>
      obtain ⟨r', hl, hd⟩ := step d r
      exact ⟨r', hl, fun _ h => by cases h; exact hd⟩
  choose f hf hd using hdense

  let s : ℕ → Q := Nat.strongRec (motive := fun _ => Q) fun
    | 0, _ => q₀
    | n + 1, h =>
      f (h n.unpair.1 (Nat.lt_succ_of_le (Nat.unpair_left_le n)))
        n.unpair.2 (h n (Nat.lt_succ_self _))
  have seq (n) : s (n+1) = f (s n.unpair.1) n.unpair.2 (s n) :=
    Nat.strongRec_eq _ _
  refine ⟨s, Nat.strongRec_eq _ _, monotone_nat_of_le_succ ?_, ?_⟩
  · intro n; rw [seq]; exact hf ..
  · intro a d
    obtain ⟨c, he⟩ := hg _ (some d)
    refine ⟨Nat.pair a c + 1, ?_, ?_⟩
    · exact Nat.le_succ_of_le (by simpa using Nat.unpair_left_le (Nat.pair a c))
    · rw [seq, Nat.unpair_pair]
      exact hd _ _ _ _ he

namespace Builder

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- Finite statistics to reflect. -/
abbrev Stats (v : Dims B) (k l : ℕ) :=
  Fin l → ℝ × Form v × (Fin l → ℝ) × (Fin k → ℝ)

def stats {k l} (r : O.Term → ℝ) (d : O.Term → Form v)
    (F : Fin k → O.Term) (V : Fin l → O.Term) : Stats v k l :=
  fun j => (r (V j), d (V j), fun b => r (V j ⊓ V b), fun a => r (V j ⊓ F a))

structure Test where
  k : ℕ
  l : ℕ
  test : (Fin k → O.Term) → (Fin l → O.Term) → Stats v k l → Prop

def closureTest : Test O :=
  ⟨2, 2, fun F V _ => V 0 = F 0 ⊓ F 1 ∧ V 1 = F 0 ⊔ F 1⟩

structure State where
  i : O.Stage
  s : Set O.Term
  count : s.Countable
  fresh ⦃x⦄ : x ∈ s → O.Fresh i x

variable {O}

instance : Preorder (State O) :=
  Preorder.lift (fun q => (q.i, q.s))

def Checks (p : Test O) (F : Fin p.k → O.Term) (i : O.Stage) (V : Fin p.l → O.Term) : Prop :=
  p.test F V (stats O (O.r i) (O.d i) F V)

def Done (p : Test O) (F : Fin p.k → O.Term) (q : State O) : Prop :=
  (∃ i, q.i ≤ i ∧ ∃ V, (∀ j, O.Fresh i (V j)) ∧ Checks p F i V) →
  ∃ V, (∀ j, V j ∈ q.s) ∧ Checks p F q.i V

lemma done_dense (h : O.Basic) (p : Test O) (F : Fin p.k → O.Term) (q : State O) :
    ∃ q', q ≤ q' ∧ Done p F q' := by
  by_cases he : ∃ i, q.i ≤ i ∧ ∃ V, (∀ j, O.Fresh i (V j)) ∧ Checks p F i V
  · obtain ⟨i, hi, V, hf, hc⟩ := he
    let q' : State O := {
      i
      s := q.s ∪ Set.range V
      count := q.count.union (Set.countable_range V)
      fresh := by
        rintro x (hx | ⟨j, rfl⟩)
        · exact h.fresh_mono hi (q.fresh hx)
        · exact hf j
    }
    exact ⟨q', ⟨hi, Set.subset_union_left⟩, fun _ => ⟨V, fun j => Or.inr ⟨j, rfl⟩, hc⟩⟩
  · exact ⟨q, le_rfl, fun h' => (he h').elim⟩

def Named (q : ℕ → State O) (x : O.Term) : Prop := ∃ n, x ∈ (q n).s

lemma chain (h : O.Basic) (t : Set (Test O)) (ht : t.Countable) (q₀ : State O) :
    ∃ q : ℕ → State O, q 0 = q₀ ∧ Monotone q ∧
      ∀ p ∈ t, ∀ F : Fin p.k → O.Term, (∀ a, Named q (F a)) →
      ∃ b, (∀ a, F a ∈ (q b).s) ∧ Done p F (q b) := by
  let D (q : State O) := (p : t) × (Fin p.1.k → q.s)
  have hD (q) : Countable (D q) := by
    have := ht.to_subtype
    have := q.count.to_subtype
    unfold D
    infer_instance
  let done {q} (d : D q) := Done d.1.1 (fun a => (d.2 a).1)
  obtain ⟨q, h0, hm, hd⟩ :=
    schedule D hD done (fun _ => done_dense h _ _) q₀
  refine ⟨q, h0, hm, ?_⟩
  intro p hp F hn
  have hf : ∀ᶠ n in atTop, ∀ a, F a ∈ (q n).s := by
    rw [eventually_all]
    intro a
    obtain ⟨n, hx⟩ := hn a
    exact eventually_atTop.mpr ⟨n, fun _ hn' => (hm hn').2 hx⟩
  obtain ⟨n, hf⟩ := hf.exists
  obtain ⟨b, hb, hd⟩ := hd n ⟨⟨p, hp⟩, fun a => ⟨F a, hf a⟩⟩
  exact ⟨b, fun a => (hm hb).2 (hf a), hd⟩

def Captures (P : O.Path) (p : Test O) : Prop :=
  ∀ F, (∀ a, P.Named (F a)) →
  ∀ᶠ n in atTop, ∀ i, P.stage n ≤ i →
    ∀ V, (∀ j, O.Fresh i (V j)) → Checks p F i V →
      ∃ W, (∀ j, P.Named (W j)) ∧ p.test F W (stats O P.r P.d F W)

lemma closures (h : O.Basic) (q : ℕ → State O)
    (hd : ∀ F : Fin 2 → O.Term, (∀ a, Named q (F a)) →
      ∃ b, (∀ a, F a ∈ (q b).s) ∧ Done (closureTest O) F (q b))
    {x y} (hx : Named q x) (hy : Named q y) :
    Named q (x ⊓ y) ∧ Named q (x ⊔ y) := by
  obtain ⟨b, hf, hd⟩ := hd ![x, y] (by intro a; fin_cases a; exact hx; exact hy)
  have hx' : O.Fresh (q b).i x := (q b).fresh (hf 0)
  have hy' : O.Fresh (q b).i y := (q b).fresh (hf 1)
  obtain ⟨V, hv, hinf, hsup⟩ :=
    hd ⟨_, le_rfl, ![x ⊓ y, x ⊔ y], by
      intro (a : Fin 2)
      fin_cases a
      · exact h.fresh_inf hx' hy'
      · exact h.fresh_sup hx' hy',
      rfl, rfl⟩
  change Fin 2 → O.Term at V
  change ∀ j : Fin 2, V j ∈ (q b).s at hv
  change V 0 = x ⊓ y at hinf
  change V 1 = x ⊔ y at hsup
  rw [← hinf, ← hsup]
  exact ⟨⟨b, hv 0⟩, ⟨b, hv 1⟩⟩

lemma stats_congr (h : O.Basic) (i : O.Stage) (P : O.Path)
    (e : ∀ x, O.Fresh i x → O.r i x = P.r x ∧ O.d i x = P.d x)
    {k l} {F : Fin k → O.Term} {V : Fin l → O.Term}
    (hF : ∀ a, O.Fresh i (F a)) (hV : ∀ j, O.Fresh i (V j)) :
    stats O (O.r i) (O.d i) F V = stats O P.r P.d F V := by
  funext j
  unfold stats
  exact Prod.ext (e _ (hV j)).1 (Prod.ext (e _ (hV j)).2
    (Prod.ext
      (funext fun b => (e _ (h.fresh_inf (hV j) (hV b))).1)
      (funext fun a => (e _ (h.fresh_inf (hV j) (hF a))).1)))

theorem path (h : O.Basic) (t : Set (Test O)) (ht : t.Countable) (i : O.Stage)
    (s : Set O.Term) (hs : s.Countable) (hf : ∀ x ∈ s, O.Fresh i x) :
    ∃ P : O.Path, P.stage 0 = i ∧ (∀ x ∈ s, P.Named x) ∧
      ∀ p ∈ t, Captures P p := by
  classical
  let q₀ : State O := {
    i
    s := s ∪ Set.range O.piece
    count := hs.union (Set.countable_range _)
    fresh := by
      rintro x (hx | ⟨S, rfl⟩)
      · exact hf _ hx
      · exact h.fresh_piece ..
  }
  obtain ⟨q, h0, hm, hd⟩ := chain h _ (ht.insert (closureTest O)) q₀
  let m (x : O.Term) : ℕ :=
    if e : ∃ n, O.Fresh (q n).i x then Nat.find e else 0
  let r (x : O.Term) := O.r (q (m x)).i x
  let d (x : O.Term) := O.d (q (m x)).i x
  have e (n x) (hx : O.Fresh (q n).i x) :
      O.r (q n).i x = r x ∧ O.d (q n).i x = d x := by
    have he : ∃ b, O.Fresh (q b).i x := ⟨n, hx⟩
    have hle : m x ≤ n := by
      unfold m; rw [dite_eq_left he]; exact Nat.find_min' he hx
    have hf' : O.Fresh (q (m x)).i x := by
      unfold m; rw [dite_eq_left he]; exact Nat.find_spec he
    exact ⟨h.r_stable (hm hle).1 hf', h.d_stable (hm hle).1 hf'⟩
  have np (S) : Named q (O.piece S) :=
    ⟨0, by rw [h0]; exact Or.inr ⟨_, rfl⟩⟩
  let P : O.Path := {
    stage n := (q n).i
    mono _ _ hle := (hm hle).1
    Named := Named q
    r
    d
    named_bot := h.piece_empty ▸ np ∅
    named_top := h.piece_univ ▸ np Set.univ
    named_piece := np
    named_inf hx hy := (closures h q (hd _ (Set.mem_insert ..)) hx hy).1
    named_sup hx hy := (closures h q (hd _ (Set.mem_insert ..)) hx hy).2
    realize := by
      rintro x ⟨b, hx⟩
      filter_upwards [eventually_ge_atTop b] with n hn
      have hxn := (q n).fresh ((hm hn).2 hx)
      exact ⟨hxn, e n x hxn⟩
  }
  refine ⟨P, congrArg State.i h0,
    fun x hx => ⟨0, by rw [h0]; exact Or.inl hx⟩, ?_⟩
  intro p hp F hF
  obtain ⟨b, hF', hd⟩ := hd p (Or.inr hp) F hF
  filter_upwards [eventually_ge_atTop b] with n hn i' hi V hf' hc
  obtain ⟨W, hw, hwc⟩ := hd ⟨i', (P.mono hn).trans hi, V, hf', hc⟩
  refine ⟨W, fun j => ⟨b, hw j⟩, ?_⟩
  rw [← stats_congr h (q b).i P (e b)
    (fun a => (q b).fresh (hF' a)) (fun j => (q b).fresh (hw j))]
  exact hwc

lemma mass_nonneg (h : O.Basic) (i x) : 0 ≤ O.r i x :=
  (h.r_bot i).symm.trans_le (h.r_mono i bot_le)

lemma mass_le (h : O.Basic) (P : O.Path) {n i} (hi : P.stage n ≤ i) (x) :
    O.r i x ≤ O.r (P.stage 0) ⊤ :=
  (h.r_mono i le_top).trans_eq
    (h.r_stable ((P.mono (Nat.zero_le n)).trans hi) (h.fresh_top _))

open TopologicalSpace

def ballTest (O : Orchard v) (k l : ℕ) (δ : ℚ) (z : ℕ) : Test O :=
  ⟨k, l, fun _ _ m => dist m (denseSeq (Stats v k l) z) < δ⟩

lemma reflects (h : O.Basic) (P : O.Path)
    (hc : ∀ k l δ z, Captures P (ballTest O k l δ z)) : P.Reflects := by
  intro l k F hF C ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn (half_pos hε)
  let R := max C (O.r (P.stage 0) ⊤)
  have hR : 0 ≤ R := (mass_nonneg h _ _).trans (le_max_right _ _)
  let c := denseSeq (Stats v k l)
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ,
      Metric.closedBall 0 R ⊆ ⋃ z ∈ s, Metric.ball (c z) δ :=
    (isCompact_closedBall ..).elim_finite_subcover _ (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr
        (Metric.denseRange_iff.mp (denseRange_denseSeq _) x δ hδ))
  have hev : ∀ᶠ n in atTop, ∀ z ∈ s, ∀ i, P.stage n ≤ i →
      ∀ V, (∀ j, O.Fresh i (V j)) →
        dist (stats O (O.r i) (O.d i) F V) (c z) < δ →
        ∃ W, (∀ j, P.Named (W j)) ∧ dist (stats O P.r P.d F W) (c z) < δ := by
    rw [eventually_all_finset]
    exact fun z _ => hc k l δ z F hF
  filter_upwards [hev] with n hn i hi V hf hd
  have hor (x) : ‖O.r i x‖ ≤ R := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg h i x)]
    exact (mass_le h P hi x).trans (le_max_right _ _)
  have hmem : stats O (O.r i) (O.d i) F V ∈ Metric.closedBall 0 R := by
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR,
      Prod.norm_def, max_le_iff, stats]
    exact fun j => ⟨hor _, (hd j).trans (le_max_left ..), fun _ => hor _, fun _ => hor _⟩
  obtain ⟨z, hz, hzV⟩ := Set.mem_iUnion₂.mp (hs hmem)
  obtain ⟨W, hw, hzW⟩ := hn z hz i hi V hf hzV
  have he : dist (stats O P.r P.d F W) (stats O (O.r i) (O.d i) F V) < ε :=
    (dist_triangle_right _ _ (c z)).trans_lt
      ((add_lt_add hzW hzV).trans (by linarith only [hδε]))
  simp only [stats, dist_pi_lt_iff hε, Prod.dist_eq, max_lt_iff, Real.dist_eq] at he
  refine ⟨W, hw, fun j => (he j).1, fun j => ?_, fun j => (he j).2.2.1, fun j => (he j).2.2.2⟩
  rw [← dist_eq_norm]
  exact (he j).2.1

def scoreTest (O : Orchard v) (X : Form v) (q a : ℚ) : Test O :=
  ⟨2, 1, fun F W m => F 0 ≤ W 0 ∧ W 0 ≤ F 1 ∧
    a < X.dot (m 0).2.1 - q * (m 0).1⟩

lemma sees (h : O.Basic) (P : O.Path) (X : Form v)
    (hc : ∀ q a, Captures P (scoreTest O X q a)) : P.Sees X := by
  intro U V hU hV t a ε hε
  obtain ⟨b, hbl, hb⟩ := exists_rat_btwn (show a - ε < a from sub_lt_self _ hε)
  let R := O.r (P.stage 0) ⊤ + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (mass_nonneg h _ _) zero_lt_one
  obtain ⟨q, hq, hqu⟩ :=
    exists_rat_btwn (lt_add_of_pos_right t (div_pos (sub_pos.mpr hb) hR))
  have hF : ∀ j, P.Named (![U, V] j) := by intro j; fin_cases j; exact hU; exact hV
  filter_upwards [hc q b _ hF] with n hn i hi Y hf hl hr hY
  have hsmall : (q - t : ℝ) * O.r i Y < a - b := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show O.r i Y ≤ R from (mass_le h P hi _).trans (le_add_of_nonneg_right zero_le_one))
      (sub_pos.mpr hq).le)
    exact (lt_div_iff₀ hR).mp (by linarith only [hqu])
  have better : b < X.dot (O.d i Y) - q * O.r i Y := by
    linarith only [hsmall, hY]
  obtain ⟨W, hw, hwl, hwr, hw'⟩ :=
    hn i hi (fun _ => Y) (fun _ => hf) ⟨hl, hr, better⟩
  let Y' := W (0 : Fin 1)
  refine ⟨Y', hw (0 : Fin 1), hwl, hwr, ?_⟩
  have hw'' : b < X.dot (P.d Y') - q * P.r Y' := hw'
  have hy' : 0 ≤ P.r Y' := by
    obtain ⟨_, _, e, _⟩ := (P.realize (show P.Named Y' from hw (0 : Fin 1))).exists
    exact (mass_nonneg h _ _).trans_eq e
  exact ((hbl.trans hw'').trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hq.le hy') _))

end Builder

open Builder

/-- Generic paths through any given stage, with named terms and probes
specified from countable sets. -/
public theorem Basic.hasPaths {B : Blocks} {v : Dims B} {O : Orchard v}
    (h : O.Basic) : O.HasPaths := by
  intro i s hs hf Z hZ
  let ball (x : ℕ × ℕ × ℚ × ℕ) := ballTest O x.1 x.2.1 x.2.2.1 x.2.2.2
  let score (x : Z × ℚ × ℚ) := scoreTest O x.1 x.2.1 x.2.2
  have := hZ.to_subtype
  obtain ⟨P, h0, hn, hc⟩ :=
    path h _ ((Set.countable_range ball).union (Set.countable_range score)) i s hs hf
  exact ⟨P, h0, hn,
    reflects h P (fun k l δ z => hc _ (Or.inl ⟨(k,l,δ,z), rfl⟩)),
    fun X hX => sees h P X (fun q a => hc _ (Or.inr ⟨(⟨X,hX⟩,q,a), rfl⟩))⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
