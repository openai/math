module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Prelude
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Powers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Lane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Steps, click test and translation algebra
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

/-! ## Gluing strips and narrow tests -/

namespace Geometry
variable {D : Geometry I X}

-- Laurent property by displacement bound.
private lemma proper_sliding {S : I → ℝ} (M : Cell I → LM I (End X))
    (h : ∀ n i, D.Slides (M n) (ax i) (S i)) :
    Proper (fun m n => (M n).entry m n ≠ 0) := by
  let d := fun i => ⌊(D.c i - S i) / D.c i⌋
  have k m n (hne : (M n).entry m n ≠ 0) : n - m ≤ d := by
    intro i
    change n i - m i ≤ _
    apply Int.le_floor.mpr
    rw [le_div_iff₀ (D.pos i), Int.cast_sub]
    linarith [(h n i).raises.cell_shift hne]
  exact {
    row m b := (Set.finite_Icc b (d + m)).subset fun n hn =>
      ⟨hn.1, sub_le_iff_le_add.mp (k m n hn.2)⟩
    orthant b := ⟨b - d, fun m n hn hne =>
      sub_le_iff_le_add'.mpr (hn.trans (sub_le_iff_le_add.mp (k m n hne)))⟩
  }

lemma ext_columns (D : Geometry I X) {M M' : LM I (End X)}
    (he : ∀ n, M * D.cut (cell D.c n) = M' * D.cut (cell D.c n)) :
    M = M' := by
  ext m n
  simpa [D.cut_cell, LM.entry_mul_delta]
    using congrArg (fun P => P.entry m n) (he n)

private lemma glue_cells {S : I → ℝ} {R : LM I (End X)}
    (h : ∀ n, ∃ M : LM I (End X),
      (∀ i, D.Slides M (ax i) (S i)) ∧ R*M = R*D.cut (cell D.c n)) :
    ∃ M : LM I (End X), (∀ i, D.Slides M (ax i) (S i)) ∧ R*M = R := by
  choose M hm hr using h
  let U := (proper_sliding M hm).matrix
  have e n : U * D.cut (cell D.c n) = M n * D.cut (cell D.c n) := by
    ext m k
    by_cases hk : k = n <;> simp [D.cut_cell, LM.entry_mul_delta, hk, U]
  refine ⟨U, ?_, ?_⟩
  · intro i t
    apply D.ext_columns
    intro n
    rw [mul_assoc, (D.commute ..).eq, ← mul_assoc, e, mul_assoc (M n), (D.commute ..).eq,
      ← mul_assoc, hm, mul_assoc, ← e, mul_assoc]
  · apply D.ext_columns
    intro n
    rw [mul_assoc, e, ← mul_assoc, hr, mul_assoc, D.cut_idem]

private lemma split_slab (D : Geometry I X) {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (f : Form I) :
    D.cut (slab f a c) = D.cut (slab f a b) + D.cut (slab f b c) := by
  rw [D.slab_sub _ (ab.trans bc), D.slab_sub _ ab, D.slab_sub _ bc, sub_add_sub_cancel]

/-- Subdivision of a matrix by narrow output strips. -/
lemma narrow_op {f : Form I} {a c : ℝ} {A : LM I (End X)}
    (ha : D.cut (slab f a c) * A = A)
    {d : ℝ} (hd : 0 < d) {P : LM I (End X) → Prop}
    (add : ∀ B C, P B → P C → P (B+C))
    (h : ∀ b, P (D.cut (slab f b (b+d)) * A)) : P A := by
  have k (n : ℕ) : P (D.cut (slab f a (a+(n+1:ℝ)*d)) * A) := by
    induction n with
    | zero => simpa using h a
    | succ n ih =>
      let b := a + (n+1:ℝ)*d
      have ab : a ≤ b := le_add_of_nonneg_right (by positivity)
      have e : a + ((n.succ : ℝ) + 1)*d = b+d := by
        simp only [b, Nat.cast_succ]
        ring
      rw [e, D.split_slab ab (by linarith), add_mul]
      exact add _ _ ih (h b)
  obtain ⟨n, hn⟩ := exists_nat_gt ((c-a)/d)
  rw [div_lt_iff₀ hd] at hn
  have le : slab f a c ≤ slab f a (a+(n+1:ℝ)*d) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_slab.mp hx
    exact mem_slab.mpr ⟨h₁, by linarith⟩
  have eq : D.cut (slab f a (a+(n+1:ℝ)*d)) * A = A := by
    rw [← ha, ← mul_assoc, D.mul_cut_of_le le]
  rw [← eq]
  exact k n

/-- To build an operator U sliding with prescribed displacement vector S and
satisfying R*U=R, it's enough to solve the corresponding problem with
right-hand side restricted to any narrow strip in one coordinate. -/
lemma glue_strips {S : I → ℝ} {R : LM I (End X)} (j : I) {d : ℝ} (hd : 0 < d)
    (h : ∀ a, ∃ M : LM I (End X),
      (∀ i, D.Slides M (ax i) (S i)) ∧ R*M = R*D.cut (slab (ax j) a (a+d))) :
    ∃ M : LM I (End X), (∀ i, D.Slides M (ax i) (S i)) ∧ R*M = R := by
  apply glue_cells
  intro m
  have le : cell D.c m ≤ slab (ax j) (m j * D.c j) (((m j : ℝ) + 1) * D.c j) :=
    fun x hx => mem_slab.mpr (mem_cell.mp hx j)
  apply narrow_op (D.mul_cut_of_le le) hd
    (P := fun A => ∃ M, (∀ i, D.Slides M (ax i) (S i)) ∧ R*M = R*A)
  · rintro _ _ ⟨M, hm, he⟩ ⟨M', hm', he'⟩
    refine ⟨M + M', ?_, ?_⟩
    · intro i t
      rw [add_mul, hm, hm', mul_add]
    · rw [mul_add, mul_add, he, he']
  · intro b
    obtain ⟨M, hm, he⟩ := h b
    refine ⟨M * D.cut (cell D.c m), ?_, ?_⟩
    · intro i t
      rw [mul_assoc, (D.commute ..).eq, ← mul_assoc, hm, mul_assoc]
    · rw [← mul_assoc, he, mul_assoc]

variable (D) {M N : LM I (End X)} {d : ℝ}

/-- Test on bounded inputs. -/
lemma ext_on_bounded (h : ∀ x, D.Bdd x → M.act x = N.act x) : M = N := by
  apply D.ext_columns
  intro n
  apply LM.act_ext
  intro x
  rw [LM.act_mul, LM.act_mul]
  exact h _ (D.bdd_cut (bdd_cell _ _) x)

/-- Test on inputs in a narrow strip. -/
lemma ext_ribbon (f : Form I) (hd : 0 < d)
    (h : ∀ a x, D.Ribbon f a d x → M.act x = N.act x) :
    M = N := by
  apply D.ext_on_bounded
  intro x hx
  apply D.narrow (hx.tight f) hd (q := fun x => M.act x = N.act x)
  · simp
  · intro y z hy hz; rw [map_add, map_add, hy, hz]
  · rintro ⟨a, w, _⟩ (rfl : w = d)
    exact h _ _ (D.ribbon_cut ..)

lemma ext_ribbons (f g : Form I) (hd : 0 < d)
    (h : ∀ a b x, D.Ribbon f a d x → D.Ribbon g b d x → M.act x = N.act x) :
    M = N := by
  apply D.ext_ribbon f hd
  intro a x hx
  rw [← hx.proj, ← LM.act_mul, ← LM.act_mul]
  apply LM.act_congr _ x
  apply D.ext_ribbon g hd
  intro b y hy
  rw [LM.act_mul, LM.act_mul]
  exact h a b _ (D.ribbon_cut ..) (hy.cut _)

/-- Test vanishing by subdividing. -/
lemma zero_of_ribbon (f : Form I) (hd : 0 < d) {x : Series I X}
    (h : ∀ a, (D.cut (slab f a (a+d))).act x = 0) : x = 0 := by
  ext m
  let y := (D.cut (cell D.c m)).act x
  have hy : y = 0 := by
    apply D.narrow_zero ((D.bdd_cut (bdd_cell _ _) x).tight f) hd
    rintro ⟨a, w, _⟩ (rfl : w = d)
    simp only [Band.cut, Band.hi]
    rw [D.act_comm, h, map_zero]
  exact (D.outside_cell m).mp (D.outside.mpr hy)

lemma exists_ribbon (hX : 0 < len X) (f : Form I) (hd : 0 < d) :
    ∃ a x, D.Ribbon f a d x ∧ x ≠ 0 := by
  by_contra! h
  have e : (1 : LM I (End X)) = 0 :=
    D.ext_ribbon f hd fun a x hx => by rw [LM.act_one, LM.act_zero, h a x hx]
  apply hX.ne'
  rw [len_eq_zero, Limits.IsZero.iff_id_eq_zero]
  change (1 : End X) = 0
  simpa using congrArg (fun x => x.entry 0 0) e

variable {D} {f : Form I} {s : ℝ} {x : Series I X}

lemma inhabited (hx : x ≠ 0) {p : (I → ℝ) → Prop} (h : ∀ᶠ t in D.supp x, p t) :
    ∃ t, p t := letI := D.neBot hx; h.exists

lemma raises_test (f g : Form I) (hd : 0 < d)
    (h : ∀ a x, x ≠ 0 → D.Ribbon f a d x →
      ∀ t, (∀ᶠ y in D.supp x, t ≤ g y) →
      ∀ᶠ y in D.supp (M.act x), t+s ≤ g y) :
    D.Raises M g s := by
  intro t
  apply D.ext_ribbon f hd
  intro a x hx
  rw [LM.act_mul, LM.act_mul]
  by_cases k : (D.cut (high g t)).act x = 0
  · rw [k, map_zero, map_zero]
  exact D.high_iff.mp (h a _ k (hx.cut _) t (D.cut_high ..))

/-- To test a slide, slack vanishing with strip width is harmless. -/
lemma slides_test (hd : 0 < d)
    (h : ∀ e : ℝ, 0 < e → e ≤ d →
      ∀ a x, D.Ribbon f a e x → D.Ribbon f (a+s-e) (3*e) (M.act x)) :
    D.Slides M f s := by
  apply slides_of_both
  · apply raises_of_lt
    intro b hb
    let e := min d ((s-b)/2)
    have he : 0 < e := lt_min hd (by linarith)
    apply raises_test f _ he
    intro a x hx hr t ht
    obtain ⟨y, ty, _, hy⟩ := inhabited hx (ht.and hr)
    exact (h e he (min_le_left ..) a x hr).mono fun z hz => by
      have : e ≤ (s-b)/2 := min_le_right ..
      linarith [hz.1]
  · apply raises_of_lt
    intro b hb
    let e := min d ((-s-b)/2)
    have he : 0 < e := lt_min hd (by linarith)
    apply raises_test f _ he
    intro a x hx hr t ht
    simp only [LinearMap.neg_apply] at ht ⊢
    obtain ⟨y, ty, hy, _⟩ := inhabited hx (ht.and hr)
    exact (h e he (min_le_left ..) a x hr).mono fun z hz => by
      have : e ≤ (-s-b)/2 := min_le_right ..
      linarith [hz.2]

end Geometry

/-! ## Steps -/

omit [Fintype I] in
lemma Spans.stride_add {e f g : Edge I} (h : Spans e f g) (s : ℝ) (k : I) :
    stride e s k + stride f s k = stride g s k := by
  unfold stride
  rw [h.start, h.middle, h.stop, sub_add_sub_cancel]

namespace Net

variable {N : Net I X} {e f g : Edge I} {r s : ℝ} {A B U V : LM I (End X)}

/-- Leaf support after rewrite. -/
lemma ribbon_wr (N : Net I X) (e r a x) :
    N.Ribbon (ax e.i) a r ((N.wr e r a).act x) :=
  N.out ..

lemma Graded.pair (h : N.Graded) (e r a) :
    N.Level (N.wr e r a) e.pair :=
  (h e r a).of_diff (N.pair_diff e (fun _ k => N.spec k r a))

/-- Eliminate slot tests when the quantities being compared have
the same leaf displacement. -/
lemma cancel_inside (hr : 0 < r) (hU : N.Slides U (ax e.i) s) (hV : N.Slides V (ax e.i) s)
    (h : ∀ a, A * N.wr e r a * U = A * N.wr e r a * V) :
    A * U = A * V := by
  apply N.ext_ribbon (ax e.i) hr
  intro a x hx
  have k := LM.act_congr (h (a+s)) x
  simp only [LM.act_mul, fix_wr (hU.ribbon hx), fix_wr (hV.ribbon hx)] at k ⊢
  exact k

lemma cancel_slot (hr : 0 < r) (hU : N.Slides U (ax e.i) s) (hV : N.Slides V (ax e.i) s)
    (h : ∀ a, N.wr e r a * U = N.wr e r a * V) :
    U = V :=
  by simpa using cancel_inside (A := 1) hr hU hV (fun a => by rw [one_mul, h])

structure Shift (N : Net I X) (e : Edge I) (r s : ℝ) (U : LM I (End X)) : Prop where
  moves : N.Moves U e s
  fixed : N.wr e r 0 * U = N.wr e r 0

/-- Step s works on e at width r. Invertibility is not required here;
it will follow in our graded setting. -/
def Step (N : Net I X) (e : Edge I) (r s : ℝ) : Prop :=
  ∃ U, N.Shift e r s U

lemma Shift.down (h : N.Shift e r s U) {d} (le : d ≤ r) : N.Shift e d s U :=
  ⟨h.moves, absorb (N.shrink le ..) h.fixed⟩

lemma Step.down (h : N.Step e r s) {d} (le : d ≤ r) : N.Step e d s :=
  let ⟨_, k⟩ := h; ⟨_, k.down le⟩

lemma Shift.fix (h : N.Shift e r s U) (a) : N.wr e r a * U = N.wr e r a :=
  absorb (N.common ..) h.fixed

lemma Shift.same (h : N.Shift e r s U) (x) : N.Same e r x (U.act x) := by
  rw [Same, ← LM.act_mul, h.fixed]

lemma Shift.unique (hr : 0 < r) (h : N.Shift e r s U) (k : N.Shift e r s V) : U = V :=
  cancel_slot hr h.moves.slides_i k.moves.slides_i (fun _ => by rw [h.fix, k.fix])

/-! ## Testing a step -/

def test (N : Net I X) (e : Edge I) (r s a d : ℝ) : LM I (End X) :=
  (1 - N.cut (slab (ax e.i) (a+s-d) (a+s+2*d))) * N.wr e r (a+s-d) *
    N.cut (slab (ax e.i) a (a+d))

lemma test_zero {a d : ℝ} (hd : 3*d ≤ r) (x) :
    (N.test e r s a d).act x = 0 ↔
      ∃ y, N.Same e r ((N.cut (slab (ax e.i) a (a+d))).act x) y ∧
        N.Ribbon (ax e.i) (a+s-d) (3*d) y := by
  rw [test, LM.act_mul, LM.act_mul, LM.act_sub, LM.act_one, sub_eq_zero, eq_comm,
    show a+s+2*d = a+s-d+3*d by ring, ← Geometry.ribbon_iff]
  constructor
  · exact fun h => ⟨_, (N.same_wr ..).symm, h⟩
  · rintro ⟨y, hy, k⟩
    rw [hy.rewrite (k.widen hd)]
    exact k

lemma Click.window (h : N.Click e r s) {a d} (hd : 0 < d) (le : 8*d ≤ r)
    {x} (hx : N.Ribbon (ax e.i) a d x) :
    ∃ y, N.Same e r x y ∧ N.Ribbon (ax e.i) (a+s-d) (3*d) y := by
  rw [← hx.proj, ← test_zero (by linarith), test, h a d hd le, LM.act_zero]

lemma Step.click (h : N.Step e r s) : N.Click e r s := by
  obtain ⟨U, k⟩ := h
  intro a d hd le
  apply LM.act_ext
  intro x
  rw [LM.act_zero]
  refine (test_zero (by linarith) x).mpr ⟨_, k.same _, ?_⟩
  exact (k.moves.slides_i.ribbon (N.ribbon_cut ..)).enlarge (by linarith) (by linarith)

/-- Glue a step from the tests. -/
lemma Click.step (h : N.Click e r s) (hG : N.Graded) (hr : 0 < r) :
    N.Step e r s := by
  let d := r/8
  have hd : 0 < d := by unfold d; positivity
  have hd' : 8*d ≤ r := by unfold d; linarith
  suffices ∃ U, N.Moves U e s ∧ N.wr e r 0 * U = N.wr e r 0 from
    let ⟨_, h1, h2⟩ := this; ⟨_, h1, h2⟩
  apply Geometry.glue_strips e.i hd
  intro a
  let P := N.cut (slab (ax e.i) a (a+d))
  let w := N.wr e r (a+s-2*d)
  refine ⟨w * P, Geometry.moves_iff.mpr ?_, ?_⟩
  · have hi : N.Slides (w * P) (ax e.i) s := by
      apply Geometry.slides_test hd
      intro v hv hv' b x hx
      rw [LM.act_mul]
      by_cases hz : P.act x = 0
      · rw [hz, map_zero]; exact .zero
      obtain ⟨y, hy, k⟩ := h.window hv (by linarith) (hx.cut (slab (ax e.i) a (a+d)))
      -- Narrow input strip meets [a,a+d); y fits in our representative interval.
      obtain ⟨t, ⟨at₁, at₂⟩, bt₁, bt₂⟩ :=
        Geometry.inhabited hz ((N.ribbon_cut ..).and (hx.cut _))
      have l : N.Ribbon (ax e.i) (a+s-2*d) r y :=
        k.enlarge (by linarith) (by linarith)
      have eq : w.act (P.act x) = y := hy.rewrite l
      rw [eq]; exact k
    have hp := (hG.pair e r (a+s-2*d)).mul (N.level_cut (slab (ax e.i) a (a+d)) _)
    exact ⟨hi, by simpa [Edge.pair] using hp.slides.sub_form hi,
      fun _ k => (N.spec k _ _).mul (N.level_cut _ _)⟩
  · rw [← mul_assoc, N.common]

/-! ## Spare axes -/

lemma spare (hc : 6 ≤ Fintype.card I) (e f : Edge I) :
    ∃ g, e.Apart g ∧ f.Apart g := by
  let s : Finset I := {e.i, e.j, f.i, f.j}
  have hs : s.card ≤ 4 := Finset.card_le_four
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < Finset.univ.card by rw [Finset.card_univ]; omega)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_insert_le i s).trans_lt
      (show _ < Finset.univ.card by rw [Finset.card_univ]; omega))
  simp [s] at hi hj
  obtain ⟨ji, hj⟩ := hj
  exact ⟨⟨i, j, Ne.symm ji⟩, ⟨⟨hi.1, hi.2.1⟩, hj.1, hj.2.1⟩, hi.2.2, hj.2.2⟩

lemma propagate (hc : 6 ≤ Fintype.card I) {P : Edge I → Prop}
    (h : ∀ e f, e.Apart f → P e → P f) (he : P e) (f) : P f :=
  let ⟨_, eg, fg⟩ := spare hc e f
  h _ _ fg.symm (h _ _ eg he)

lemma split_edge (hc : 6 ≤ Fintype.card I) (g d : Edge I) :
    ∃ e f, Spans e f g ∧ d.Away e.j ∧ d.Away f.i :=
  let ⟨_, ⟨hx, _⟩, hy, _⟩ := spare hc g d
  ⟨⟨_, _, hx.1.symm⟩, ⟨_, _, hx.2⟩, ⟨rfl, rfl, rfl⟩, hy, hy⟩

/-! ## Translation algebra -/

lemma Shift.flip (hr : 0 < r) (h : N.Shift e r s U) (k : N.Shift e.rev r s V) :
    U * V = 1 := by
  refine cancel_slot hr (e := e) ?_ N.slides_one ?_
  · simpa using h.moves.slides_i.mul k.moves.slides_j
  · intro a
    rw [mul_one, ← mul_assoc, h.fix]
    exact absorb (N.rev ..) k.fixed

lemma Shift.chain (hr : 0 < r) {W}
    (h : N.Shift e r s U) (k : N.Shift f r s V) (l : N.Shift g r s W)
    (p : Spans e f g) : U * V = W := by
  have move : N.Moves (U * V) g s := by
    intro i
    rw [← p.stride_add]
    exact (h.moves i).mul (k.moves i)
  -- It's enough to compare on the two-edge path with widths r/2.
  apply cancel_slot (e := f) (half_pos hr) (move f.i) (l.moves _)
  intro b
  apply cancel_inside (e := e) (half_pos hr) (move e.i) (l.moves _)
  intro a
  have h' := (h.down (half_le_self hr.le)).fix a
  have k' := (k.down (half_le_self hr.le)).fix b
  have eq := absorb (N.triangle p (add_halves r).le a b 0) l.fixed
  rw [eq, ← mul_assoc, mul_assoc _ _ U, h']
  exact absorb (N.leaf p.away ..) k'

/-- Kernel preservation for edges avoiding the leaf. -/
private lemma pres_leaf (hr : 0 < r) (slide : N.Slides U (ax e.i) s)
    (fix : ∀ a, N.wr e r a * U = N.wr e r a)
    {d x y} (away : f.Away e.i) (h : N.Same f d x y) :
    N.Same f d (U.act x) (U.act y) := by
  rw [Same, ← LM.act_mul, ← LM.act_mul]
  refine eq_of_absorb ?_ h
  rw [mul_assoc]
  apply cancel_inside hr (slide.mul_zero (N.spec away d 0).slides) slide
  intro a
  rw [← mul_assoc, mul_assoc _ _ U, fix, N.leaf away]

private lemma pres_all (hc : 6 ≤ Fintype.card I) (hr : 0 < r)
    {w : Edge I → LM I (End X)} (h : ∀ g, N.Shift g r s (w g))
    (g) : N.Preserves (w g) := by
  intro d _ _ _ k
  obtain ⟨e, f, span, away, away'⟩ := split_edge hc g d
  rw [← Shift.chain hr (h e) (h f) (h g) span, LM.act_mul, LM.act_mul]
  apply pres_leaf (e := e.rev) hr (h e).moves.slides_j
    (fun _ => absorb (N.rev ..) (h e).fixed) away
  exact pres_leaf hr (h f).moves.slides_i (h f).fix away' k

lemma Shift.commute (hr : 0 < r) (h : N.Shift e r s U) {t}
    (slide : N.Slides V (ax e.i) t) (pres : N.Preserves V) :
    Commute U V := by
  apply cancel_slot hr (h.moves.slides_i.mul slide)
  · rw [add_comm]; exact slide.mul h.moves.slides_i
  · intro a
    rw [← mul_assoc, h.fix, ← mul_assoc]
    exact (absorb (pres.eq ..) h.fixed).symm

/-- From simultaneous steps to the full algebra package. -/
lemma translation (hc : 6 ≤ Fintype.card I) (hr : 0 < r)
    (steps : ∀ e, N.Step e r s) : Nonempty (Translation N r s) := by
  choose w h using steps
  exact ⟨{
    U := w
    slides_i e := (h e).moves.slides_i
    slides_j e := (h e).moves.slides_j
    level e _ := (h e).moves.level
    fixed e := (h e).fixed
    flip e := Shift.flip hr (h _) (h _)
    chain := Shift.chain hr (h _) (h _) (h _)
    preserves := pres_all hc hr h
    commute e f := Shift.commute hr (h _) ((h _).moves _) (pres_all hc hr h _)
  }⟩

end Net

lemma Translation.shift {N : Net I X} {r s} (t : Translation N r s) (e) :
    N.Shift e r s (t.U e) := ⟨t.moves e, t.fixed e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
