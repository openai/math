module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Four.Hierarchy
import OAI.MathematicalPhysics.NewtonianGravity.Four.Randomness
import OAI.MathematicalPhysics.NewtonianGravity.Normalization
import OAI.MathematicalPhysics.NewtonianGravity.Four.Threshold
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

noncomputable section

open Set Filter MeasureTheory

variable {B C : Oracle}

section

variable {μ : Measure Oracle}

/-! ### Majority for predicates -/

/-- Relativize a Σ test to a varying oracle, uniformly per program. -/
lemma sections (B : Oracle) (n : ℕ) (α : Type) [Rep α] [Disc α] :
    ∃ p : ℕ → Oracle × α → Prop, (∀ i, EffS B n (p i)) ∧
      ∀ o s, EffS o n s → ∃ i, ∀ x, p i (o, x) ↔ s x := by
  induction n generalizing α with
  | zero =>
    let : Based α := Based.ofDisc
    obtain ⟨e, ce, he⟩ := Comp.universal α
    refine ⟨fun i z => e z.1 i z.2, fun _ => effS_zero.mpr (by effective),
      fun o s h => ?_⟩
    obtain ⟨i, rfl⟩ := he o s h
    exact ⟨i, fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨p, cp, hp⟩ := ih (α × ℕ)
    refine ⟨fun i z => ∃ k, ¬p i (z.1, z.2, k), fun i => ?_, fun o s h => ?_⟩
    · exact EffP.exists ((cp i).not.comp (by effective))
    · obtain ⟨r, hr, he⟩ := effS_succ'.mp h
      obtain ⟨i, hi⟩ := hp o r hr
      exact ⟨i, fun x => by simp only [hi, he]⟩

lemma fix_program {ι : Type} [Countable ι] {P : Oracle → ι → Prop}
    (h : ∃ᵐ o ∂μ, ∃ i, P o i) : ∃ i, ∃ᵐ o ∂μ, P o i := by
  contrapose! h
  exact ae_all_iff.mpr h

public lemma Comp.majority_jump [IsProbabilityMeasure μ] (n : ℕ)
    {α : Type} [Rep α] [Disc α] {s : α → Prop} (cm : Comp B μ)
    (h : ∃ᵐ o ∂μ, Comp (iterJump o n) s) : Comp (iterJump B n) s := by
  obtain ⟨p, cp, hp⟩ := sections B n α
  obtain ⟨i, hi⟩ := fix_program (h.mono fun o ho => hp o s (effS_disc.mpr ho))
  exact (cp i).majority cm (pos_iff_ne_zero.mpr (frequently_ae_iff.mp hi))

/-! ### C.e.-ness of degree via stabilized answers -/

/-- A relation `V (i, s, y)` giving tentative votes for the value `y` of
`g i` at stage `s`, with locks `L (i, s)` guaranteeing that all later
stages give exactly one vote, and it is correct. -/
def Stabilizes {Y : Type} (g : ℕ → Y) (V : ℕ × ℕ × Y → Prop) (L : ℕ × ℕ → Prop) :=
  (∀ i, ∃ s, L (i, s)) ∧
  (∀ i s, L (i, s) → ∀ t ≥ s, ∀ y, V (i, t, y) ↔ g i = y)

/-- C.e.-ness from a computable approximation with relative modulus
of stabilization, by encoding changes. -/
public lemma Ce.of_approx {a : ℕ → ℕ → ℕ} {m : ℕ → ℕ} (ca : Comp B a)
    (cm : Comp (ojoin B C) m) (h : ∀ i t, m i ≤ t → a i t = C i) : Ce B C := by
  let changeAfter i s := ∃ t, a i (max s t) ≠ a i s
  let w (k : ℕ) := changeAfter k.unpair.1 k.unpair.2
  refine ⟨w, by unfold w changeAfter; effective, ?_, ?_⟩
  · -- `w` computes `C`
    have cw : Comp (ojoin B (bits w)) (fun k => ans (w k)) :=
      Comp.bits_iff.mp Comp.ojoin_right
    have cn : Comp (ojoin B (bits w)) (fun i s => ¬changeAfter i s) := by
      refine Comp.of_iff₂ (q := fun i s => ¬w (Nat.pair i s))
        (by simp [w]) (by effective)
    obtain ⟨s, cs, hs⟩ := cn.search fun i => ⟨m i, fun ⟨t, ht⟩ =>
      ht ((h i _ (le_max_left ..)).trans (h i _ le_rfl).symm)⟩
    refine ((ca.mono Comp.ojoin_left).apply cs).congr fun i => ?_
    by_contra he
    exact hs i ⟨m i, (h i _ (le_max_right ..)).symm ▸ Ne.symm he⟩
  · -- decide membership with bounded search
    have e (i s) : changeAfter i s ↔ ∃ t ≤ m i, a i (max s t) ≠ a i s := by
      refine ⟨?_, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
      rintro ⟨t, ht⟩
      rcases le_total t (m i) with ht' | ht'
      · exact ⟨t, ht', ht⟩
      · rw [h i _ (le_max_of_le_right ht')] at ht
        exact ⟨m i, le_rfl, by rw [h i _ (le_max_right ..)]; exact ht⟩
    have : Comp (ojoin B C) a := ca.mono Comp.ojoin_left
    apply Comp.bits_iff.mpr
    simp only [w, e]
    effective

section

variable {Y : Type} [Rep Y] [Disc Y] {g : ℕ → Y}

/-- Find an answer at or after each stage; this gives computable guesses. -/
lemma Stabilizes.approx {V L} (h : Stabilizes g V L)
    (cv : Comp B V) (cl : Comp (ojoin B C) L) :
    ∃ (a : ℕ → ℕ → Y) (m : ℕ → ℕ), Comp B a ∧ Comp (ojoin B C) m ∧
      ∀ i t, m i ≤ t → a i t = g i := by
  obtain ⟨m, cm, hm⟩ := cl.curry.search h.1
  have cy : Comp B (fun (p : ℕ × ℕ) y => ∃ t, p.2 ≤ t ∧ V (p.1, t, y)) := by effective
  obtain ⟨a, ca, ha⟩ := cy.search fun (i, s) => ⟨g i, max s (m i), le_max_left ..,
    (h.2 i _ (hm i) _ (le_max_right ..) _).mpr rfl⟩
  refine ⟨fun i t => a (i, t), m, ca.curry, cm, fun i s hs => ?_⟩
  obtain ⟨t, ht, hv⟩ := ha (i, s)
  exact ((h.2 i _ (hm i) _ (hs.trans ht) _).mp hv).symm

abbrev Tape := ℕ → Bool

/-- Interpret the reduction from the set to `g` on variable bit tapes,
functionalizing to give at most one answer even on wrong tapes. -/
lemma decoder {w : ℕ → Prop} (h : Comp (ojoin B (bits w)) g) :
    ∃ D : Tape → ℕ → Y → Prop, Comp B D ∧
      (∀ i, D (fun n => ans (w n)) i (g i)) ∧
      (∀ x i y z, D x i y → D x i z → y = z) := by
  let : Based Y := Based.ofDisc
  obtain ⟨e, ce, he⟩ := Comp.universal (ℕ × Y)
  obtain ⟨k, hk⟩ := he _ (fun p => g p.1 = p.2) (show Comp (ojoin B (bits w)) _ by effective)
  let r (p : Tape × ℕ) y := e (ojoin B (fun n => (p.1 n).toNat)) k (p.2, y)
  let S p := ∃ y, r p y
  have cr : Comp B r := by unfold r; effective
  have : Comp B (fun p : Subtype S => r p.val) := by effective
  obtain ⟨f, cf, hf⟩ := this.search fun p => p.2
  have : Comp B S := by unfold S; effective
  refine ⟨fun x i y => ∃ h, f ⟨(x, i), h⟩ = y, by effective, fun i => ?_,
    by rintro _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl⟩
  have iff (y) : r ((fun n => ans (w n)), i) y ↔ g i = y := iff_of_eq (congrFun hk (i, y))
  have hit : S ((fun n => ans (w n)), i) := ⟨g i, (iff _).mpr rfl⟩
  exact ⟨hit, ((iff _).mp (hf ⟨_, hit⟩)).symm⟩

/-- Build stabilized votes. Given a c.e. bit set of the desired
degree, put its stagewise approximation on the decoder tape.
At the true tape a given query has a (correct) decoder answer.
This persists on an open neighborhood; so it persists throughout
some compact tape interval between a sufficiently late stage
and the true tape, covering every later stage too. Such persistence
is recognizable with `C`, giving the locks.

This implements the same principle as in the paper (approximating
the tape monotonically; locking in the result by verifying a finite
computation). -/
lemma votes (h : Ce B C) (hg : Comp (ojoin B C) g) :
    ∃ V L, Comp B V ∧ Comp (ojoin B C) L ∧ Stabilizes g V L := by
  obtain ⟨w, cw, h₁, h₂⟩ := h
  obtain ⟨D, cd, hd, unique⟩ := decoder (w := w) (hg.mono (Comp.ojoin_left.join h₁))
  obtain ⟨b, cb, hb⟩ := cw.split
  let y : Tape := fun n => ans (w n)
  let q (s : ℕ) : Tape := fun n => ans (∃ k ≤ s, b n k = true)
  have qmono : Monotone q := by
    intro s t h n
    simp only [q, Bool.le_iff_imp, ans_eq_true]
    exact fun ⟨k, hk, hbk⟩ => ⟨k, hk.trans h, hbk⟩
  have le (s) : q s ≤ y := by
    intro n
    simp only [q, y, Bool.le_iff_imp, ans_eq_true, hb]
    exact fun ⟨k, _, hbk⟩ => ⟨k, hbk⟩
  have sup {x : Tape} (hx : ∀ s, q s ≤ x) : y ≤ x := by
    intro n
    simp only [y, Bool.le_iff_imp, ans_eq_true, hb]
    rintro ⟨k, hk⟩
    exact Bool.le_iff_imp.mp (hx k n) ((ans_eq_true _).mpr ⟨k, le_rfl, hk⟩)
  -- Lock when the tape interval from current approximation to limit
  -- gives the correct answer throughout.
  let U i s (x : Tape) := q s ≤ x → x ≤ y → D x i (g i)
  have cq : Comp B q := by unfold q; effective
  have cu : Comp (ojoin B C) U := by
    have : Comp (ojoin B C) q := cq.mono Comp.ojoin_left
    have : Comp (ojoin B C) D := cd.mono Comp.ojoin_left
    have : Comp (ojoin B C) y := Comp.bits_iff.mp h₂
    change Comp _ (fun i s (x : Tape) =>
      (∀ n, q s n ≤ x n) → (∀ n, x n ≤ y n) → D x i (g i))
    simp only [imp_iff_not_or, not_forall, Bool.le_iff_imp]
    effective
  refine ⟨fun p => D (q p.2.1) p.1 p.2.2, fun p => ∀ x, U p.1 p.2 x,
    by effective, by effective, fun i => ?_, ?_⟩
  · have mo : Monotone (fun s => {x | U i s x}) :=
      fun _ _ h _ hx h' => hx ((qmono h).trans h')
    have cov : univ ⊆ ⋃ s, {x | U i s x} := by
      intro x _
      rw [mem_iUnion]
      by_cases h : ∀ s, q s ≤ x
      · exact ⟨0, fun _ h' => (sup h).antisymm h' ▸ hd i⟩
      obtain ⟨s, hs⟩ := not_forall.mp h
      exact ⟨s, fun h => (hs h).elim⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_directed_cover _
      (fun s => ((cu.app (Disc.comp i)).app (Disc.comp s)).isOpen_pred)
      cov mo.directed_le
    exact ⟨s, fun x => hs (mem_univ x)⟩
  · intro i s hs t ht z
    have ans := hs (q t) (qmono ht) (le t)
    exact ⟨unique _ _ _ _ ans, fun e => e ▸ ans⟩

/-- Approximation with relative modulus for any discrete function
computable in a c.e. degree. -/
public lemma Ce.approx (h : Ce B C) (hg : Comp (ojoin B C) g) :
    ∃ (a : ℕ → ℕ → Y) (m : ℕ → ℕ), Comp B a ∧ Comp (ojoin B C) m ∧
      ∀ i t, m i ≤ t → a i t = g i := by
  obtain ⟨_, _, cv, cl, hs⟩ := votes h hg
  exact hs.approx cv cl

end

lemma Stabilizes.ce {V L} (h : Stabilizes C V L)
    (cv : Comp B V) (cl : Comp (ojoin B C) L) : Ce B C := by
  obtain ⟨_, _, ca, cm, ha⟩ := h.approx cv cl
  exact Ce.of_approx ca cm ha

/-! ### Aggregate over oracles -/

variable [IsProbabilityMeasure μ]

lemma high {ι : Type} [Countable ι] {F : ι → Set Oracle} {S : Set Oracle} {r : ℝ}
    (hd : Directed (· ⊆ ·) F) (hc : S ⊆ ⋃ i, F i) (hr : 0 ≤ r) (hs : r < μ.real S) :
    ∃ i, r < μ.real (F i) := by
  have e (A) : ENNReal.ofReal r < μ A ↔ r < μ.real A :=
    ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)
  have h := ((e S).mpr hs).trans_le <| measure_mono hc
  simpa only [hd.measure_iUnion, lt_iSup_iff, e] using h

/-- Amplify on an effectively open patch, by outer regularity.
All positivity hypotheses work even for outer measure. -/
lemma patch {G : Set Oracle} (h : μ G ≠ 0) :
    ∃ (R : Set Oracle) (q : ℚ), Comp 0 (fun o => o ∈ R) ∧
      0 ≤ 3 * (q : ℝ) ∧ μ.real R < 4 * (q : ℝ) ∧ 3 * (q : ℝ) < μ.real (G ∩ R) := by
  have hpos : 0 < μ.real G := ENNReal.toReal_pos h (measure_ne_top _ _)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show μ.real G / 4 < μ.real G / 3 by
    linarith only [hpos])
  have e (A) : μ A < ENNReal.ofReal (4 * (q : ℝ)) ↔ μ.real A < 4 * q :=
    ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)
  obtain ⟨U, hU, ho, hm⟩ := G.exists_isOpen_lt_of_lt _
    ((e G).mpr ((div_lt_iff₀' (by norm_num)).mp hq))
  have h0 : 0 ≤ 3 * (q : ℝ) := by linarith only [hpos, hq]
  have e' {A} (m : MeasurableSet A) :
      ENNReal.ofReal (3 * (q : ℝ)) < (μ.restrict G) A ↔ 3 * (q : ℝ) < μ.real (G ∩ A) := by
    rw [Measure.restrict_apply m, inter_comm]
    exact ENNReal.ofReal_lt_iff_lt_toReal h0 (measure_ne_top _ _)
  obtain ⟨R, hs, c, hi⟩ := exists_comp_subset ho ((e' ho.measurableSet).mpr (by
    rw [inter_eq_self_of_subset_left hU]
    exact (lt_div_iff₀' (by norm_num)).mp hq'))
  exact ⟨R, q, c, h0, (e _).mp ((measure_mono hs).trans_lt hm),
    (e' c.isOpen.measurableSet).mp hi⟩

/-- If a fixed pair of programs (votes and locks) stabilizes on a
positive-measure set G, find a patch R of measure < 4q yet meeting
G on measure > 3q. Form new votes and locks:
* vote for each value that gets votes on measure > 2q in R;
* lock when tapes in R with a lock by this stage have measure > 3q.

There's such a lock for each query, by continuity of measure (each
tape in G ∩ R eventually locks). After such a lock there's measure
> 2q of tapes in R that are both locked and in G. So the correct
value gets votes on measure > 2q, while no incorrect value can.
The new votes are c.e. in B, locks c.e. in B⊕C. -/
lemma aggregate {V : Oracle → ℕ × ℕ × ℕ → Prop} {L : Oracle → ℕ × ℕ → Prop}
    (cm : Comp B μ) (cv : Comp B V) (cl : Comp (ojoin B C) L)
    (h : ∃ᵐ o ∂μ, Stabilizes C (V o) (L o)) : Ce B C := by
  let G := {o | Stabilizes C (V o) (L o)}
  obtain ⟨R, q, cr, h0, hr, hp⟩ := patch (G := G) (frequently_ae_iff.mp h)
  let voters p o := o ∈ R ∧ V o p
  let locks (p : ℕ × ℕ) o := o ∈ R ∧ ∃ s ≤ p.2, L o (p.1, s)
  have cv' : Comp B voters := by unfold voters; effective
  have cl' : Comp (ojoin B C) locks := by unfold locks; effective
  have : Comp (ojoin B C) μ := cm.mono Comp.ojoin_left
  refine Stabilizes.ce (V := fun p => 2 * (q : ℝ) < μ.real {o | voters p o})
    (L := fun p => 3 * (q : ℝ) < μ.real {o | locks p o})
    ⟨fun i => ?_, ?_⟩ (by effective) (by effective)
  · refine high ?_ ?_ h0 hp
    · refine Monotone.directed_le ?_
      exact fun _ _ h _ ⟨ho, s, hs, hok⟩ => ⟨ho, s, hs.trans h, hok⟩
    · rintro o ⟨hg, ho⟩
      obtain ⟨s, hs⟩ := hg.1 i
      exact mem_iUnion.mpr ⟨s, ho, s, le_rfl, hs⟩
  · intro i s hs t ht y
    let K := {o | locks (i, s) o}
    let M := (G ∩ R) ∩ K
    let A := {o | voters (i, t, y) o}
    change 3 * (q : ℝ) < μ.real K at hs
    change 2 * (q : ℝ) < μ.real A ↔ _
    -- Once locked, enough successful oracles are locked.
    have hM : 2 * (q : ℝ) < μ.real M := by
      have km : MeasurableSet K := (cl'.app (Disc.comp _)).isOpen.measurableSet
      have e : μ.real M + μ.real ((G ∩ R) \ K) = μ.real (G ∩ R) :=
        measureReal_inter_add_sdiff km
      have a : μ.real ((G ∩ R) \ K) ≤ μ.real (R \ K) :=
        measureReal_mono (sdiff_subset_sdiff_left inter_subset_right)
      rw [measureReal_sdiff (fun _ h => h.1) km] at a
      linarith only [hp, e, a, hr, hs]
    have vote {o} (ho : o ∈ M) : o ∈ A ↔ C i = y := by
      obtain ⟨⟨hg, ho⟩, -, j, hj, hj'⟩ := ho
      exact (and_iff_right ho).trans (hg.2 i j hj' t (hj.trans ht) y)
    refine ⟨fun ha => ?_, fun hy => hM.trans_le (measureReal_mono fun _ ho => (vote ho).mpr hy)⟩
    by_contra hn
    have am : MeasurableSet A := (cv'.app (Disc.comp _)).isOpen.measurableSet
    have sub : M ⊆ R \ A := fun _ ho => ⟨ho.1.2, fun h => hn ((vote ho).mp h)⟩
    have h' := hM.trans_le (measureReal_mono sub)
    rw [measureReal_sdiff (fun _ h => h.1) am] at h'
    linarith only [ha, hr, h']

/-- Extraction of a fixed c.e. degree (relative to `B`) from relative
c.e.-ness of degree on positive measure. -/
public lemma Ce.majority (cm : Comp B μ) (h : ∃ᵐ o ∂μ, Ce o C) : Ce B C := by
  obtain ⟨v, cv, hv⟩ := Comp.universal (ℕ × ℕ × ℕ)
  obtain ⟨l, cl, hl⟩ := Comp.universal (ℕ × ℕ)
  have many : ∃ᵐ o ∂μ, ∃ p : ℕ × ℕ, Stabilizes C (v o p.1) (l (ojoin o C) p.2) := by
    refine h.mono fun o ho => ?_
    obtain ⟨V, L, cV, cL, hs⟩ := votes ho Comp.ojoin_right
    obtain ⟨i, rfl⟩ := hv _ _ cV
    obtain ⟨j, rfl⟩ := hl _ _ cL
    exact ⟨(i, j), hs⟩
  obtain ⟨p, hp⟩ := fix_program many
  have : Comp (ojoin B C) C := Comp.ojoin_right
  exact aggregate (V := fun o => v o p.1) (L := fun o => l (ojoin o C) p.2)
    cm (by effective) (by effective) hp

end

/-! ## A.e. conclusions about launch oracles

For states sampled from a computable probability, consider drawing
an extra uniform `t` in (0, 1), and emitting binary codes of `t` and of
state coordinates each increased by `t` (and the base oracle `B`).
This has computable law and computes the launch oracle (no uniformity
of reduction required). It lets us pull back certain a.e. conclusions
to the launch space without a chart-by-chart tape argument. -/

variable {N d : ℕ}

local notation "Z" => Phase (Fin N) d

def diagonal (t : ℝ) : Z :=
  let q := fun _ => WithLp.toLp 2 (fun _ => t)
  (q, q)

@[local effective] lemma comp_diagonal : Comp B (@diagonal N d) := by
  unfold diagonal; effective

attribute [local effective] comp_flatten

@[local effective] lemma comp_tupleOracle {α : Type} [Rep α] {f : α → Fin N → ℝ}
    (cf : Comp B f) (h : ∀ x k, ¬ Dyadic (f x k)) :
    Comp B (fun x => massOracle (f x)) := by
  unfold massOracle
  effective
  exact fun _ => h _ _

variable {P : Oracle → Prop}

lemma ae_larger {ν : Measure Z} [IsProbabilityMeasure ν] (cν : Comp B ν)
    (h : ∀ μ : Measure Oracle, [IsProbabilityMeasure μ] → Comp B μ → ∀ᵐ o ∂μ, P o) :
    ∀ᵐ z ∂ν, ∃ o, P o ∧ Comp o B ∧ Comp o z := by
  let U := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have cu : Comp B U := by
    have : Comp B (volume : Measure ℝ) := Comp.volume_real
    have : Comp B (Ioo (0 : ℝ) 1) := show Comp _ (fun x : ℝ => 0 < x ∧ x < 1) by effective
    unfold U
    effective
  have safe {f : Z → ℝ} (cf : Comp B f) :
      ∀ᵐ x ∂ν.prod U, ¬ Dyadic (f x.1 + x.2) := by
    have mf := (cf.continuous.measurable.comp measurable_fst).add measurable_snd
    have hd : ∀ᵐ t, ¬ Dyadic t := by
      simpa only [ae_iff, not_not] using countable_dyadic.measure_zero volume
    exact (Measure.ae_prod_iff_ae_ae (mf countable_dyadic.measurableSet.compl)).mpr
      (Eventually.of_forall fun z => ae_restrict_of_ae
        ((quasiMeasurePreserving_add_left volume (f z)).ae hd))
  let E := {x : Z × ℝ | ¬ Dyadic x.2 ∧
    (∀ k, ¬ Dyadic (flattenConfig x.1.1 k + x.2)) ∧
    (∀ k, ¬ Dyadic (flattenConfig x.1.2 k + x.2))}
  have he : ∀ᵐ x ∂ν.prod U, x ∈ E := by
    refine Eventually.and ?_ (Eventually.and
      (ae_all_iff.mpr fun k => safe (f := fun z => flattenConfig z.1 k) (by effective))
      (ae_all_iff.mpr fun k => safe (f := fun z => flattenConfig z.2 k) (by effective)))
    simpa only [zero_add] using safe (f := fun _ => 0) (by effective)
  let Y (x : Z × ℝ) := ojoin (realCode x.2) (launchOracle B (x.1 + diagonal x.2))
  have cy : CompOn B Y E := by
    unfold CompOn Y launchOracle
    effective
    · exact fun x => x.2.1
    · exact fun x => x.2.2.1
    · exact fun x => x.2.2.2
  have ym := Comp.aemeasurable_of_compOn cy he
  have hy := h _ ((cν.measure_prod cu).measure_map_of_ae cy he)
  refine (Measure.ae_ae_of_ae_prod (ae_of_ae_map ym hy)).mono fun z hz => ?_
  obtain ⟨t, ht⟩ := hz.exists
  have ct : Comp (Y (z, t)) t := Comp.realCode_iff'.mp Comp.ojoin_left
  have ⟨cb, cz⟩ : Comp (Y (z, t)) B ∧ Comp (Y (z, t)) (z + diagonal t) :=
    Comp.launchOracle_iff.mp Comp.ojoin_right
  have : Comp (Y (z, t)) ((z + diagonal t) - diagonal t) := by effective
  rw [add_sub_cancel_right] at this
  exact ⟨_, ht, cb, this⟩

variable {m : Mass (Fin N)} {l : Level d}

lemma ae_volume (hm : Setup m d)
    (hv : Comp (volumeOracle m l) l.value) (hb : Comp B (volumeOracle m l))
    (h : ∀ μ : Measure Oracle, [IsProbabilityMeasure μ] → Comp B μ → ∀ᵐ o ∂μ, P o) :
    ∀ᵐ z ∂m.vol l, ∃ o, P o ∧ Comp o B ∧ Comp o z := by
  by_cases h0 : m.vol l = 0
  · simp [h0]
  obtain ⟨ν, hν⟩ := LevelExperiment.exists hm hv h0
  rw [← hν.density.ae_eq (m.ae_mem_locus l)]
  have := hν.prob
  exact ae_larger (hν.comp.mono hb) h

/-- If a property is a.s. for every computable law on oracles (computation
relative to `B` at least as strong as intrinsic data), then for almost every
launch, the property holds for some oracle as strong as `B` and the launch. -/
public lemma ae_extension (hm : Setup m d) (A : Normalization l)
    (hb : Comp B (volumeOracle m l))
    (h : ∀ μ : Measure Oracle, [IsProbabilityMeasure μ] → Comp B μ → ∀ᵐ o ∂μ, P o) :
    ∀ᵐ z ∂m.vol l, ∃ o, P o ∧ Comp o B ∧ Comp o (A.X m z) := by
  have cb : Comp B (volumeOracle m l.normal) := by
    rwa [volumeOracle_normal m hm.dim]
  have cv : Comp (volumeOracle m l.normal) l.normal.value := by
    rw [volumeOracle_normal m hm.dim]
    exact comp_normal_value ..
  have hs := (A.map_state_ac hm).ae_le (ae_volume hm cv cb h)
  exact (ae_of_ae_map (A.measurable_state m).aemeasurable hs).mono
    fun _ ⟨o, ho, co, cs⟩ => ⟨o, ho, co, Comp.launchOracle_iff.mpr ⟨hb.mono co, cs⟩⟩

/-- Variant with full lab observers in unrestricted laboratory volume. -/
lemma ae_extension_lab (hm : Setup m d)
    (h : ∀ μ : Measure Oracle, [IsProbabilityMeasure μ] →
      Comp (massOracle m) μ → ∀ᵐ o ∂μ, P o) :
    ∀ᵐ z : Z ∂m.vol .lab, ∃ o, P o ∧ Comp o (launchOracle (massOracle m) z) :=
  (ae_volume (l := .lab) hm (comp_alt_value m .lab) Comp.orcl h).mono
    fun _ ⟨o, ho, co, cs⟩ => ⟨o, ho, Comp.launchOracle_iff.mpr ⟨co, cs⟩⟩

/-! ### Majority for launches -/

/-- "Removing the launch from the oracle" for predicates, also allowing
an extra fixed oracle. Take `B` the intrinsic oracle or a join with it. -/
public lemma Comp.remove_launch (hm : Setup m d) (A : Normalization l)
    (hb : Comp B (volumeOracle m l))
    (n : ℕ) {α : Type} [Rep α] [Disc α] {p : α → Prop}
    (h : ∃ᵐ z ∂m.vol l, Comp (iterJump (ojoin (A.X m z) B) n) p) :
    Comp (iterJump B n) p := by
  by_contra hn
  obtain ⟨z, hz, o, ho, cb, cx⟩ := (h.and_eventually
    (ae_extension (P := fun o => ¬ Comp (iterJump o n) p) hm A hb fun _ _ cm =>
      not_frequently.mp (fun hh => hn (Comp.majority_jump n cm hh)))).exists
  exact ho (hz.mono ((cx.join cb).iterJump_mono n))

variable {A : Normalization l}
local notation "X" => A.X m
local notation "B₀" => volumeOracle m l

lemma strip (hm : Setup m d) (n : ℕ) {α : Type} [Rep α] [Disc α] {p : α → Prop}
    (h : ∃ᵐ z ∂m.vol l, Comp (iterJump (X z) n) p) :
    Comp (iterJump B₀ n) p :=
  Comp.remove_launch hm A Comp.orcl n
    (h.mono fun _ hz => hz.mono (Comp.ojoin_left.iterJump_mono n))

lemma strip_oracle (hm : Setup m d)
    (h : ∃ᵐ z ∂m.vol l, Comp (X z) C) : Comp B₀ C :=
  Comp.nat_of_graph <| Comp.curry <|
    strip (A := A) hm 0 (h.mono fun z hz =>
      show Comp (X z) (fun p : ℕ × ℕ => C p.1 = p.2) by effective)

lemma strip_ce (hm : Setup m d)
    (h : ∃ᵐ z ∂m.vol l, Ce (X z) C) : Ce B₀ C := by
  by_contra hn
  obtain ⟨z, hz, o, ho, -, cx⟩ := (h.and_eventually
    (ae_extension (P := fun o => ¬ Ce o C) hm A Comp.orcl fun _ _ cm =>
      not_frequently.mp (fun hh => hn (Ce.majority cm hh)))).exists
  exact ho (hz.mono cx)

/-! ## Reading the end -/

variable {s : Side} {k : Kind} {u v : EReal} {z : Phase (Fin N) d} {o : Oracle}

lemma masses : Comp (X z) m := (Comp.volumeOracle_masses m l).mono Comp.launch_base

lemma lower_life (s : Side) (cm : Comp o m) (cz : Comp o z) :
    Comp o (lower ((m.vf d).life s z)) :=
  (Mechanics.lower_life s cm.const cz.const).app (Comp.nat_val 0)

public lemma Comp.lower_life_real (cm : Comp o m) (cz : Comp o z)
    (h : (m.vf d).life s z ≠ ⊤) :
    Comp o (lower ((m.vf d).life s z).toReal) :=
  (EffENNReal.lower_toReal (lower_life s cm cz).const (fun _ => h)).app (Comp.nat_val 0)

public lemma Comp.life_real_of_finite_upper (cm : Comp o m) (cz : Comp o z)
    (h : m.Explosive s z) (hv : m.upperPower s z < ⊤) :
    Comp o ((m.vf d).life s z).toReal :=
  (EffENNReal.comp_toReal (Comp.life_of_finite_upper h hv cm cz).const
    (fun _ => h.2.1)).app (Comp.nat_val 0)

lemma lowerT (he : m.Explosive s z) : Comp (X z) (lower (A.T m s z)) :=
  Comp.lower_life_real masses Comp.launch_state
    ((A.explosive_state m s z).mpr he).2.1

lemma power_cuts (cm : Comp o m) (cz : Comp o z)
    (h : k.Powers u v m s z) (ht : Comp o ((m.vf d).life s z)) :
    Comp (jump o) (lower u) ∧ Comp (jump o) (upper v) := by
  rw [← h.2.1, ← h.2.2]
  exact Comp.cuts cm cz ht (Or.symm h.1.anomalous)

lemma early_cuts (cm : Comp o m) (cz : Comp o z)
    (h : k.Powers u v m s z) (he : ¬(k = .expl ∧ v = ⊤)) :
    Comp (jump o) (lower u) ∧ Comp (jump o) (upper v) := by
  apply power_cuts cm cz h
  cases k with
  | expl =>
    have hv : m.upperPower s z < ⊤ := by
      rw [h.2.2]
      exact lt_top_iff_ne_top.mpr fun e => he ⟨rfl, e⟩
    exact Comp.life_of_finite_upper h.1 hv cm cz
  | super =>
    have ht : m.Super s z := h.1
    rw [ht.2.1]
    effective

lemma late_cuts (cm : Comp o m) (cz : Comp o z)
    (h : k.Powers u v m s z) : Comp (jump (jump o)) (lower u) :=
  (power_cuts cm.toJump cz.toJump h (lower_life s cm cz).of_lower_jump').1

lemma powers_necessary (hm : Setup m d) (A : Normalization l)
    (h : ∃ᵐ z ∂m.vol l, k.Powers u v m s z) : k.PowerCuts B₀ u v := by
  constructor
  · intro _
    split
    · exact strip (A := A) hm 2 (h.mono fun _ hz =>
        late_cuts masses Comp.launch_state ((A.powers_state ..).mpr hz))
    · next he =>
      exact strip (A := A) hm 1 (h.mono fun _ hz =>
        (early_cuts masses Comp.launch_state ((A.powers_state ..).mpr hz) he).1)
  · exact fun hv => strip (A := A) hm 1 (h.mono fun _ hz =>
      (early_cuts masses Comp.launch_state ((A.powers_state ..).mpr hz) (fun h => hv h.2)).2)

lemma degree_computes (h : Kind.expl.Powers u v m s z) (hv : v ≠ ⊤)
    (hg : Deg (X z) (A.T m s z) C) : Comp (X z) C := by
  have h' := (A.powers_state ..).mpr h
  have ct : Comp (X z) (A.T m s z) :=
    Comp.life_real_of_finite_upper masses Comp.launch_state h'.1
      (by rw [h'.2.2]; exact lt_top_iff_ne_top.mpr hv)
  exact hg.1.mono (Comp.orcl.join ct.realCode_of_real)

lemma degree_lower (h : Kind.expl.Powers u v m s z)
    (hg : Deg (X z) (A.T m s z) C) :
    Comp (jump (ojoin (X z) C)) (lower u) := by
  have he : m.Explosive s (A.state m z) := ((A.powers_state ..).mpr h).1
  have ct : Comp (ojoin (X z) C) ((m.vf d).life s (A.state m z)) := by
    rw [← ENNReal.ofReal_toReal he.2.1]
    exact EffENNReal.comp_ofReal.app (Comp.realCode_iff'.mp hg.2)
  exact (power_cuts (masses.mono Comp.ojoin_left)
    (Comp.launch_state.mono Comp.ojoin_left) ((A.powers_state ..).mpr h) ct).1

/-- In every case the lifetime is left-c.e. in X, so degree extraction
applies. With C it is computable, giving the lower cut in (X⊕C)'.
For finite upper power, C must itself be computable in X since it's
recoverable using the lifetime. Use majority for each conclusion. -/
lemma degree_necessary (hm : Setup m d)
    (h : ∃ᵐ z ∂m.vol l, (GoalLaw.degree u v C).Holds m A s z) :
    DegreeCuts B₀ C u v := by
  change ∃ᵐ z ∂m.vol l, Kind.expl.Powers u v m s z ∧ Deg (X z) (A.T m s z) C at h
  unfold DegreeCuts
  split
  · refine ⟨strip_ce (A := A) hm (h.mono fun _ hz => hz.2.ce (lowerT hz.1.1)), fun _ => ?_⟩
    apply Comp.remove_launch hm A Comp.ojoin_left 1
    exact h.mono fun _ hz => (degree_lower hz.1 hz.2).mono
      (Comp.ojoin_left.join (Comp.ojoin_right.mono Comp.ojoin_right)).jump_mono
  · next hv =>
    exact ⟨strip_oracle (A := A) hm (h.mono fun _ hz => degree_computes hz.1 hv hz.2),
      powers_necessary hm A (h.mono fun _ hz => hz.1)⟩

/-- The necessity parts of the end-law characterizations (no need for
the body-count hypotheses used for realization). -/
public theorem necessity (h : Setup m d) (l : Level d) (A : Normalization l) :
    Necessity m l A where
  powers hp := powers_necessary h A (frequently_ae_iff.mpr hp.ne')
  degree hp := degree_necessary h (frequently_ae_iff.mpr hp.ne')
  sol hp := strip (A := A) h 0 ((frequently_ae_iff.mpr hp.ne').mono
    fun _ hz => hz.2.2.left (lowerT hz.1))

end
end OAI.MathematicalPhysics.NewtonianGravity.Four

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory

variable {N d : ℕ}

/-- Pointwise results, for either end. -/
structure PointwiseInformation (O : Oracle) (m : Mass (Fin N)) (z : Phase (Fin N) d) : Prop where
  computable (s : Side) :
    m.Explosive s z → m.upperPower s z < ⊤ →
      Comp O ((m.vf d).life s z).toReal
  complete (s : Side) :
    (m.vf d).life s z < ⊤ →
      let t := ((m.vf d).life s z).toReal
      MLRandom O volume t →
        (∀ b : ℝ, Comp O (lower b) → SolLE O b t) ∧
        Comp (jump O) (ojoin O (realCode t)) ∧
        Comp (ojoin O (realCode t)) (jump O)
  not_joint :
    (m.vf d).life .past z < ⊤ → (m.vf d).life .future z < ⊤ →
      ¬ MLRandom O volume (((m.vf d).life .past z).toReal, ((m.vf d).life .future z).toReal)

/-- In unrestricted lab coordinates with full launch oracle. -/
def randomEnd (m : Mass (Fin N)) (s : Side) (z : Phase (Fin N) d) : Prop :=
  m.Explosive s z ∧
    MLRandom (launchOracle (massOracle m) z) volume ((m.vf d).life s z).toReal

def randomLifetimes (m : Mass (Fin N)) (d : ℕ) : Set (Phase (Fin N) d) :=
  {z | ∀ s, randomEnd m s z}

/-- Random explosion in the normalization's coordinates and units.
Additionally in unrestricted lab volume, randomness even for full observers. -/
def Normalization.RandomEnd {l : Level d} (A : Normalization l)
    (m : Mass (Fin N)) (s : Side) (z : Phase (Fin N) d) : Prop :=
  m.Explosive s z ∧
    MLRandom (A.X m z) volume (A.T m s z) ∧
    (l = .lab → randomEnd m s z)

/-- Joint sufficiency additionally requesting randomness at whichever
end(s) use a designated prescription `p`. -/
def RandomGoal (m : Mass (Fin N)) {l : Level d} (A : Normalization l) : Prop :=
  ∃ p : GoalLaw, p.Feasible m l ∧
    ∀ (q : Side → GoalLaw) (W : Side → Set ℝ),
      (∀ s, (q s).Feasible m l) →
      (∀ s, W s ⊆ Set.Ioi 0 ∧ MeasurableSet (W s) ∧ 0 < volume (W s)) →
      m.vol l {z | ∀ s, Attains (q s) (W s) m A s z ∧
        (q s = p → A.RandomEnd m s z)} = ⊤

structure TrajectoryInformation (m : Mass (Fin N)) (d : ℕ) : Prop where
  pointwise {O : Oracle} {z : Phase (Fin N) d} :
    Comp O m → Comp O z → PointwiseInformation O m z
  /-- For launches normalized by `A`, take `z := A.state m x`. For
  full lab launches take `l := .lab` with `z` unmodified. -/
  pointwise_launch (l : Level d) (z : Phase (Fin N) d) :
    PointwiseInformation (launchOracle (volumeOracle m l) z) m z
  measurable {l : Level d} (A : Normalization l) (s : Side) :
    MeasurableSet {z | A.RandomEnd m s z}
  random_goal {l : Level d} (A : Normalization l) :
    6 ≤ N → RandomGoal m A
  lab_measurable : MeasurableSet (randomLifetimes m d)
  infinite : 6 ≤ N → m.vol .lab (randomLifetimes m d) = ⊤
  positive {μ : Measure (Phase (Fin N) d)} :
    Experiment m μ → 6 ≤ N → 0 < μ (randomLifetimes m d)

def OneTrajectory : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)}, Setup m d → TrajectoryInformation m d

end OAI.MathematicalPhysics.NewtonianGravity.Four

end

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

noncomputable section

open MeasureTheory Set Filter Topology

/-! ### Pointwise results

"Randomness given the launch". Use Kučera–Slaman intervals for
completeness. Direct test for non-jointness rather than via pairing.
-/

variable {o : Oracle} {x y : ℝ}

/-- A pair of left-c.e. reals is not jointly random.
On each line of constant sum, being close above some stage of the
approximation confines us to a small interval. -/
lemma not_joint (hx : Comp o (lower x)) (hy : Comp o (lower y)) :
    ¬ MLRandom o volume (x, y) := by
  obtain ⟨a, ca, ma, ha, ta⟩ := hx.approx_lower'
  obtain ⟨b, cb, mb, hb, tb⟩ := hy.approx_lower'
  -- Test in coordinates (first, sum).
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_self (x + y) one_pos)
  let W := Ioo (q : ℝ) (q + 1)
  let narrow (n : ℕ) (s : ℝ) i := s - b i - a i < 2⁻¹ ^ n
  let G n := {p : ℝ × ℝ | p.2 ∈ W ∧ ∃ i, narrow n p.2 i ∧ a i < p.1 ∧ p.1 < p.2 - b i}
  have cg : Comp o G := by
    simp only [G, narrow, W, mem_Ioo]
    effective
    intro; exact two_ne_zero
  have bound (n) : volume.prod volume (G n) ≤ 2⁻¹ ^ n := by
    rw [Measure.prod_apply_symm (cg.app (Disc.comp n)).isOpen.measurableSet]
    refine (lintegral_mono (g := W.indicator fun _ => 2⁻¹ ^ n) ?_).trans ?_
    · intro s
      let S := (fun x => (x, s)) ⁻¹' G n
      change volume S ≤ _
      rcases S.eq_empty_or_nonempty with h | ⟨_, hw, i, hi, -⟩
      · rw [h, measure_empty]
        exact zero_le
      classical
      have ex : ∃ i, narrow n s i := ⟨i, hi⟩
      let k := Nat.find ex
      have hsub : S ⊆ Ioo (a k : ℝ) (s - b k) := by
        rintro u ⟨-, j, hj, hl, hr⟩
        have hk : k ≤ j := Nat.find_min' ex hj
        exact ⟨(Rat.cast_le.mpr (ma hk)).trans_lt hl,
          hr.trans_le (sub_le_sub_left (Rat.cast_le.mpr (mb hk)) _)⟩
      apply (measure_mono hsub).trans
      rw [Real.volume_Ioo, indicator_of_mem hw]
      refine (ENNReal.ofReal_le_ofReal (Nat.find_spec ex).le).trans ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
      simp
  intro hr
  obtain ⟨n, hn⟩ := hr.map (by effective) (measurePreserving_prod_add volume volume)
    G cg bound
  have ht := (tb.const_sub (x + y)).sub ta
  rw [add_sub_cancel_right, sub_self] at ht
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds (Codes.dyadic_pos n))).exists
  exact hn ⟨⟨hq', sub_lt_iff_lt_add.mp hq⟩, i, hi, ha i,
    lt_sub_iff_add_lt.mpr (by simpa using hb i)⟩

variable {N d : ℕ} {m : Mass (Fin N)} {l : Level d}

/-- The interval argument for Solovay completeness, converted from
errors to a reduction by searching the approximation. -/
lemma complete (hx : MLRandom o volume x) (cx : Comp o (lower x))
    (cy : Comp o (lower y)) : SolLE o y x := by
  obtain ⟨a, ca, ma, ha, ta⟩ := cx.approx_lower'
  obtain ⟨b, cb, mb, hb, tb⟩ := cy.approx_lower'
  obtain ⟨K, hK, he⟩ := hx.remainder_dom (fun i => a i) (fun i => b i)
    (by effective) (by effective)
    (fun _ _ h => Rat.cast_le.mpr (ma h)) (fun _ _ h => Rat.cast_le.mpr (mb h)) ta tb
  have ct : Comp o (fun (q : {q : ℚ // q < x}) i => (q.val : ℝ) < a i) := by effective
  obtain ⟨t, ct, ht⟩ := ct.search fun q => (ta.eventually (lt_mem_nhds q.2)).exists
  obtain ⟨k, hk⟩ := exists_nat_gt K
  exact ⟨k, _, cb.comp ct, fun q => ⟨hb _, (he _).trans
    (mul_le_mul hk.le (sub_le_sub_left (ht q).le _)
      (sub_nonneg.mpr (ha _).le) (hK.trans hk).le)⟩⟩

lemma jump_of_random (hx : MLRandom o volume x) (cx : Comp o (lower x)) :
    Comp (ojoin o (realCode x)) (jump o) := by
  obtain ⟨y, hy⟩ := exists_isOmega o
  exact hy.jump_comp Comp.ojoin_left
    (((complete hx cx hy.comp_lower).mono Comp.ojoin_left).comp
      (Comp.realCode_iff'.mp Comp.ojoin_right))

lemma pointwise {z : Phase (Fin N) d} (cm : Comp o m) (cz : Comp o z) :
    PointwiseInformation o m z where
  computable _ := Comp.life_real_of_finite_upper cm cz
  complete s h := by
    have c := Comp.lower_life_real cm cz h.ne
    exact fun hr => ⟨fun _ => complete hr c,
      Comp.orcl.toJump.join c.of_lower_jump'.realCode_of_real, jump_of_random hr c⟩
  not_joint h h' := not_joint (Comp.lower_life_real cm cz h.ne)
    (Comp.lower_life_real cm cz h'.ne)

/-! ### Prescribing randomness

Use a feasibility goal prescribing the Solovay class of Ω. As in
the paper, Ω remains random for almost every launch oracle; then
the Solovay reduction transfers randomness to the lifetime.
Here we use prefix reservation and Kučera–Slaman intervals
(see also `IsOmega.ae`) rather than pairing or incompressibility.
-/

/-- Transfer randomness from Ω along a Solovay reduction. The errors
condition suffices for the prefix reservation criterion (after an
integer shift to fit the target in the unit interval). -/
lemma random_of_omega (hx : IsOmega o x) (h : SolLE o x y) (hy : Comp o (lower y)) :
    MLRandom o volume y := by
  obtain ⟨a, b, k, ca, cb, ta, tb, hk, ha, he⟩ := h.approx hy
  let t := (⌊y⌋ : ℝ)
  have ct : Comp o t := by unfold t; effective
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have omega : IsOmega o (y - t) := by
    refine hx.of_remainder a (fun i => b i - t) ca (by effective) ta (tb.sub_const _)
      (fun i => (ha i).le) ⟨_, inv_pos.mpr hk', Eventually.of_forall (fun i => ?_)⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [sub_sub_sub_cancel_right]
    exact (inv_mul_le_iff₀ hk').mpr (he i)
  simpa only [one_mul, sub_add_cancel] using omega.random.affine
    (a := 1) (by effective) ct one_ne_zero

lemma random_class (hx : IsOmega o x) (h : Sol o y x) : MLRandom o volume y :=
  random_of_omega hx h.2 (h.1.left hx.comp_lower)

lemma lab_stronger (h : Setup m d) (A : Normalization (d := d) .lab)
    (z : Phase (Fin N) d) :
    Comp (launchOracle (massOracle m) z) (A.X m z) := by
  refine Comp.launchOracle_iff.mpr ⟨Comp.launch_base, ?_⟩
  rw [A.state_lab m rfl]
  have cm : Comp (launchOracle (massOracle m) z) m :=
    Comp.massOracle_iff.mp Comp.launch_base
  exact ((Mechanics.comp_centralPhase cm.const (fun _ => h.total.symm ▸ one_ne_zero)).app
    (Comp.nat_val 0)).app Comp.launch_state

lemma lab_life (A : Normalization (d := d) .lab) (z : Phase (Fin N) d) (s) :
    A.T m s z = ((m.vf d).life s z).toReal := by
  rw [Normalization.T, A.life_state, show Level.factor (d := d) .lab = 1 from rfl,
    one_pow, ENNReal.ofReal_one, one_mul]

lemma recognize (h : Setup m d) (A : Normalization l)
    (hx : IsOmega (volumeOracle m l) x) :
    ∀ᵐ z ∂m.vol l, ∀ s, (GoalLaw.sol x).Holds m A s z → A.RandomEnd m s z := by
  -- The larger oracle in `ae_extension` can include the lab data too,
  -- when requested.
  have larger : ∀ᵐ z ∂m.vol l, ∃ o, IsOmega o x ∧ Comp o (A.X m z) ∧
      (l = .lab → Comp o (launchOracle (massOracle m) z)) := by
    by_cases hl : l = .lab
    · subst l
      refine (ae_extension_lab h (@hx.ae)).mono ?_
      rintro z ⟨o, ho, co⟩
      exact ⟨o, ho (Comp.launch_base.mono co), (lab_stronger h A z).mono co, fun _ => co⟩
    · refine (ae_extension h A Comp.orcl (@hx.ae)).mono ?_
      rintro z ⟨o, ho, cb, co⟩
      exact ⟨o, ho cb, co, fun e => (hl e).elim⟩
  refine larger.mono ?_
  rintro z ⟨o, ho, co, cl⟩ s ⟨hp, hs⟩
  have hr := random_class ho (hs.mono co)
  refine ⟨hp.1, hr.mono co, ?_⟩
  rintro rfl
  rw [lab_life] at hr
  exact ⟨hp.1, hr.mono (cl rfl)⟩

lemma random_goal (f : Feasibility) (h : Setup m d) (A : Normalization l) (hn : 6 ≤ N) :
    RandomGoal m A := by
  obtain ⟨x, hx⟩ := exists_isOmega (volumeOracle m l)
  refine ⟨.sol x, ⟨hn, hx.comp_lower⟩, ?_⟩
  intro q W hq hw
  have hv := (f h (Nat.le_trans (by decide) hn) _ A).sufficient q W hq hw
  exact top_unique (hv.ge.trans (measure_mono_ae ((recognize h A hx).mono
    fun _ hz ha s => ⟨ha s, fun hs => hz s (hs ▸ (ha s).1)⟩)))

lemma lab_infinite (f : Feasibility) (h : Setup m d) (hn : 6 ≤ N) :
    m.vol .lab (randomLifetimes m d) = ⊤ := by
  obtain ⟨A⟩ := Normalization.nonempty h.dim .lab
  obtain ⟨p, hp, hr⟩ := random_goal f h A hn
  have hv := hr (fun _ => p) (fun _ => Ioi 0) (fun _ => hp)
    (fun _ => ⟨Subset.rfl, measurableSet_Ioi, by simp⟩)
  exact top_unique (hv.ge.trans (measure_mono fun _ hz s =>
    ((hz s).2 rfl).2.2 rfl))

lemma measurable_lab (s : Side) :
    MeasurableSet {z : Phase (Fin N) d | randomEnd m s z} :=
  (m.measurableSet_explosive s).inter
    (((measurable_launchOracle _).prodMk ((m.vf d).measurable_life s).ennreal_toReal)
      measurableSet_mlRandom)

lemma measurable_random (A : Normalization l) (s : Side) :
    MeasurableSet {z | A.RandomEnd m s z} := by
  have mx : Measurable (A.X m) := (measurable_launchOracle _).comp (A.measurable_state m)
  have mt : Measurable (A.T m s) :=
    ((m.vf d).measurable_life s).ennreal_toReal.comp (A.measurable_state m)
  have ml : MeasurableSet {z : Phase (Fin N) d | l = .lab → randomEnd m s z} :=
    measurableSet_setOfPred.mpr (measurable_const.imp (measurableSet_setOfPred.mp (measurable_lab s)))
  exact (m.measurableSet_explosive s).inter (((mx.prodMk mt) measurableSet_mlRandom).inter ml)

/-- One-trajectory results, from effective flow and feasibility theorem. -/
public theorem oneTrajectory (h : Feasibility) : OneTrajectory := by
  intro N d m hm
  exact {
    pointwise := pointwise
    pointwise_launch := fun l _ =>
      pointwise ((Comp.volumeOracle_masses m l).mono Comp.launch_base) Comp.launch_state
    measurable := measurable_random
    random_goal := random_goal h hm
    lab_measurable := by
      rw [randomLifetimes, ofPred_forall]
      exact MeasurableSet.iInter measurable_lab
    infinite := lab_infinite h hm
    positive := fun he hn =>
      pos_iff_ne_zero.mpr fun h0 => top_ne_bot ((lab_infinite h hm hn).symm.trans
        (he.vol_ac h0))
  }

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
