module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Phase

/-!
# Sources of steps; scaling the peak

Transitivity via comparison on a two-edge path.
Propagation along a three-edge path.
Limit step, largest width, and rescaling by powers of p.
Nilpotence on slots.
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

/-! ## Pair-total strip arithmetic -/

namespace Geometry.Ribbon

variable {D : Geometry I X} {e : Edge I} {x : Series I X} {a b d w : ℝ}

lemma pair (h : D.Ribbon (ax e.i) a d x) (k : D.Ribbon (ax e.j) b w x) :
    D.Ribbon e.pair (a+b) (d+w) x :=
  (h.and k).mono fun _ t =>
    ⟨add_le_add t.1.1 t.2.1, (add_lt_add t.1.2 t.2.2).trans_eq (add_add_add_comm ..)⟩

lemma root (h : D.Ribbon e.pair a d x) (k : D.Ribbon (ax e.i) b w x) :
    D.Ribbon (ax e.j) (a-(b+w)) (d+w) x := by
  unfold Geometry.Ribbon
  filter_upwards [h, k] with t ht kt
  simp only [Edge.pair_apply, ax_apply, Set.mem_Ico] at *
  constructor <;> linarith

end Geometry.Ribbon

namespace Net

variable {N : Net I X} {e f g : Edge I} {r s : ℝ}

/-! ## Comparing two rewrites -/

/-- Two outputs at the same leaf. If the net is transitive at width r,
they agree on the remaining edge. -/
lemma Transitive.compare (tr : N.Transitive r) (p : Spans e f g) (a x) :
    N.Same f r ((N.wr g r a).act x) ((N.wr e r a).act x) := by
  have k := (tr p).pivot (N.same_wr g r a x) a
  rwa [fix_wr (by rw [p.start]; exact N.out ..)] at k

private lemma compare_window (hG : N.Graded) (tr : N.Transitive r) (p : Spans e f g)
    {a b d : ℝ} (hd : 0 < d) (le : 8*d ≤ r)
    {x} (hi : N.Ribbon (ax g.i) a d x) (hj : N.Ribbon (ax g.j) b d x) :
    ∃ y, N.Same g r x y ∧ N.Ribbon (ax g.i) (a+r-d) (3*d) y := by
  let c := a+2*d
  let y := (N.wr g r c).act x
  let z := (N.wr e r c).act x
  have hy := N.ribbon_wr g r c x
  let P := N.cut (high (ax g.i) (a+r-d))ᶜ
  refine ⟨y, (N.same_wr ..).symm, ?_⟩
  suffices h : P.act y = 0 by
    have lo := N.outside.mpr h
    simp only [Zone.mem_compl, mem_high, not_not] at lo
    exact (lo.and hy).mono fun _ v =>
      ⟨v.1, v.2.2.trans_eq (by unfold c; ring)⟩
  have away : f.Away g.i := p.start ▸ p.away
  have k : N.Same f.rev r (P.act y) (P.act z) :=
    ((tr.compare p c x).map ((N.spec away r 0).cut_low _)).rev
  -- y, after projecting to the bad region, has moved left in g.j by pair total.
  have bad : N.Ribbon (ax g.i) c (r-3*d) (P.act y) :=
    ((hy.cut _).and (N.cut_low ..)).mono fun _ v =>
      ⟨v.1.1, v.2.trans_eq (by unfold c; ring)⟩
  have yj : N.Ribbon (ax g.j) (b+d-r) (r-d) (P.act y) := by
    have hyj := (((hG.pair g r c).ribbon (hi.pair hj)).cut _).root bad
    rwa [show a+b-(c+(r-3*d)) = b+d-r by unfold c; ring,
      show d+d+(r-3*d) = r-d by ring] at hyj
  -- z stays put in that coordinate.
  have ag : e.Away g.j := p.stop ▸ p.away'
  have zj : N.Ribbon (ax g.j) b d (P.act z) :=
    ((N.spec ag r c).ribbon hj).cut _
  rw [← p.stop] at yj zj
  have eq : P.act y = P.act z :=
    k.eq (yj.widen (by linarith)) (zj.enlarge (by linarith) (by linarith))
  rw [← eq] at zj
  exact N.eq_zero ((yj.and zj).mono fun _ h => by linarith [h.1.2, h.2.1])

lemma Transitive.step (tr : N.Transitive r) (hc : 6 ≤ Fintype.card I)
    (hG : N.Graded) (hr : 0 < r) (g) : N.Step g r r := by
  apply Click.step _ hG hr
  intro a d hd le
  obtain ⟨_, _, p, _⟩ := split_edge hc g g
  apply N.ext_ribbon (ax g.j) hd
  intro b x hx
  rw [LM.act_zero]
  exact (test_zero (by linarith) x).mpr
    (compare_window hG tr p hd le (N.ribbon_cut ..) (hx.cut _))

/-! ## Crossing to a disjoint edge -/

namespace Cross

/- Think of e = A→B and f = i→j. Pivot twice: rewrite first on the right
(B→j), then on the left (A→i). -/

variable (p : e.Apart f)

section
omit [Fintype I]

def right (p : e.Apart f) : Edge I := ⟨e.j, f.j, p.2.2.symm⟩

def left (p : e.Apart f) : Edge I := ⟨e.i, f.i, p.1.1.symm⟩

def mid (p : e.Apart f) : Edge I := ⟨e.i, f.j, p.2.1.symm⟩

lemma one : Spans (right p) (mid p).rev e.rev := ⟨rfl, rfl, rfl⟩

lemma two : Spans (left p) f (mid p) := ⟨rfl, rfl, rfl⟩

end

variable {a b u v q d t : ℝ} {x y : Series I X}

def move (p : e.Apart f) (N : Net I X) (a u b v : ℝ) : LM I (End X) :=
  N.wr (left p) u a * N.wr (right p) v b

lemma fix (hi : N.Ribbon (ax e.i) a u x) (hj : N.Ribbon (ax e.j) b v x) :
    (move p N a u b v).act x = x := by
  rw [move, LM.act_mul, fix_wr (e := right p) hj, fix_wr (e := left p) hi]

lemma carry (le : q+u+v ≤ r) (h : N.Same e r x y) (a b) :
    N.Same f q ((move p N a u b v).act x) ((move p N a u b v).act y) := by
  have k := ((N.transport (one p) (show v+(u+q) ≤ r by linarith)).pivot h.rev b).rev
  rw [move, LM.act_mul, LM.act_mul]
  exact (N.transport (two p) le_rfl).pivot k a

lemma intertwine (m : Translation N r s) (hu : u ≤ r) (hv : v ≤ r) (a b) :
    SemiconjBy (move p N a u b v) (m.diff e) (m.diff f) :=
  (m.diff_intertwine (two p) hu a).mul_left
    (m.diff_intertwine_rev (one p) hv b)

/-- Returning the witness: target coordinate i ends up in the strip
translated by s, up to the cost u on the left edge. -/
lemma ribbon (hG : N.Graded) (ha : N.Ribbon (ax e.i) (a+s) u y)
    (ht : N.Ribbon (ax f.i) t d y) (b v) :
    N.Ribbon (ax f.i) (t+s-u) (d+2*u) ((move p N a u b v).act y) := by
  have ra : (right p).Away e.i := ⟨e.ne, p.2.1.symm⟩
  have rt : (right p).Away f.i := ⟨p.1.2, f.ne⟩
  have k := ((N.spec ra v b).ribbon ha).pair (e := left p) ((N.spec rt v b).ribbon ht)
  have l := ((hG.pair _ u a).ribbon k).root (N.ribbon_wr ..)
  rw [show a+s+t-(a+u)=t+s-u by ring, show u+d+u=d+2*u by ring] at l
  rw [move, LM.act_mul]
  exact l

end Cross

/-! ## Local tests -/

lemma region_wr (N : Net I X) (e r a) : N.wr e r a ∈ N.region e :=
  ⟨.wr duet r a, by rw [RingHom.comp_apply, Term.onAxes_wr, eval_wr]; rfl⟩

lemma region_leaf (N : Net I X) (e : Edge I) (a b) :
    N.cut (slab (ax e.i) a b) ∈ N.region e :=
  ⟨.cut (slab (ax false) a b), by rw [RingHom.comp_apply, Term.onAxes_cut, eval_cut]; rfl⟩

lemma region_root (N : Net I X) (e : Edge I) (a b) :
    N.cut (slab (ax e.j) a b) ∈ N.region e :=
  ⟨.cut (slab (ax true) a b), by rw [RingHom.comp_apply, Term.onAxes_cut, eval_cut]; rfl⟩

lemma region_test (N : Net I X) (e r s a d) : N.test e r s a d ∈ N.region e :=
  (N.region e).mul_mem ((N.region e).mul_mem
    ((N.region e).sub_mem (N.region e).one_mem (N.region_leaf ..)) (N.region_wr ..))
    (N.region_leaf ..)

/-- Test for containment in a rectangle. -/
def outsideBox (N : Net I X) (e : Edge I) (a u b v : ℝ) : LM I (End X) :=
  1 - N.cut (slab (ax e.i) a (a+u) ⊓ slab (ax e.j) b (b+v))

lemma region_outsideBox (N : Net I X) (e a u b v) :
    N.outsideBox e a u b v ∈ N.region e := by
  rw [outsideBox, N.cut_inf]
  exact (N.region e).sub_mem (N.region e).one_mem
    ((N.region e).mul_mem (N.region_leaf ..) (N.region_root ..))

variable {a b u v q d t : ℝ} {x y : Series I X}

lemma box_iff : (N.outsideBox e a u b v).act x = 0 ↔
    N.Ribbon (ax e.i) a u x ∧ N.Ribbon (ax e.j) b v x := by
  rw [outsideBox, LM.act_sub, LM.act_one, sub_eq_zero, eq_comm, ← N.zone]
  simp [Geometry.Ribbon, eventually_and]

/-! ## Propagation to slightly smaller widths -/

/-- A tiny-square match forces a click test to vanish on the input. -/
lemma sends_match (hG : N.Graded) (p : e.Apart f) (h : N.Same e r x y)
    (ha : N.Ribbon (ax e.i) a u x) (hb : N.Ribbon (ax e.j) b u x)
    (hy : N.Ribbon (ax e.i) (a+s) u y)
    (le : q+u+u ≤ r) (t) (ud : u ≤ d) (dq : 3*d ≤ q) :
    (N.test f q s t d).act x = 0 := by
  rw [test_zero dq]
  have k := Cross.carry p le
    (h.map ((N.spec p.1 _ 0).cut_slab t (t+d))) a b
  rw [Cross.fix p (ha.cut _) (hb.cut _)] at k
  exact ⟨_, k, (Cross.ribbon p hG (hy.cut _) (N.ribbon_cut ..) b u).enlarge
    (by linarith) (by linarith)⟩

private lemma tiny (qr : q < r) (hd : 0 < d) :
    ∃ u : ℝ, 0 < u ∧ u ≤ d ∧ q+u+u ≤ r := by
  refine ⟨min ((r-q)/2) d, lt_min (by linarith) hd, min_le_right .., ?_⟩
  linarith [min_le_left ((r-q)/2) d]

lemma Step.spread_below (h : N.Step e r s) (hG : N.Graded)
    (p : e.Apart f) (hq : 0 < q) (qr : q < r) :
    N.Step f q s := by
  obtain ⟨_, k⟩ := h
  apply Click.step _ hG hq
  intro t d hd dq
  obtain ⟨u, hu, ud, le⟩ := tiny qr hd
  apply N.ext_ribbons (ax e.i) (ax e.j) hu
  intro a b x ha hb
  rw [LM.act_zero]
  exact sends_match hG p (k.same x) ha hb (k.moves.slides_i.ribbon ha) le t ud (by linarith)

omit [Fintype I] in
lemma early_late (e : Edge I) : (early e).Apart late :=
  ⟨⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩, Sum.inr_ne_inl, Sum.inr_ne_inl⟩

lemma Coincidence.late_below {E : Type} [Fintype E]
    {W : Net (E ⊕ Bool) X} {g : Edge E}
    (h : W.Coincidence (early g) r s) (hG : W.Graded) (hP : W.Passage)
    (hq : 0 < q) (qr : q < r) :
    W.Step late q s := by
  apply Click.step _ hG hq
  intro t d hd dq
  obtain ⟨u, hu, ud, le⟩ := tiny qr hd
  obtain ⟨a, b, x, y, hx, same, src, tgt⟩ := h.2.2 u hu
  refine hP g _ (W.region_wr _ r 0) _ (W.region_wr _ r 0)
    _ (W.region_outsideBox _ a u b u) _ (W.region_outsideBox _ (a+s) u (b-s) u)
    _ (W.region_test late q s t d) ?_ ?_
  · exact ⟨x, y, hx, same,
      box_iff.mpr (eventually_and.mp src), box_iff.mpr (eventually_and.mp tgt)⟩
  · intro z w eq low high
    exact sends_match hG (early_late g) eq
      (box_iff.mp low).1 (box_iff.mp low).2 (box_iff.mp high).1 le t ud (by linarith)

end Net

/-! ## Limit and scaling -/

namespace Net

variable {N : Net I X} {e : Edge I} {r s : ℝ}

/-- Continuity at a limiting width. -/
lemma limit_step (hG : N.Graded) (hr : 0 < r)
    (h : ∀ v, 0 < v → v < r → N.Step e v s) :
    N.Step e r s := by
  obtain ⟨U, hU⟩ := h (r/2) (half_pos hr) (half_lt_self hr)
  refine ⟨U, hU.moves, ?_⟩
  -- At smaller widths U fixes classes: the other steps have to use the same operator.
  have hu (v) (hv : 0 < v) (vr : v < r) : N.wr e v 0 * U = N.wr e v 0 := by
    obtain ⟨V, hV⟩ := h v hv vr
    exact (Shift.unique (lt_min hv (half_pos hr)) (hV.down (min_le_left ..))
      (hU.down (min_le_right ..))) ▸ hV.fixed
  -- The discrepancy from identity on the slot has to vanish by length.
  suffices k : Slice.Fills N e 0 r 1 (U-1) by
    simpa [mul_sub, sub_eq_zero] using k.van
  apply Slice.saturate hG hr
  · exact Slice.respects_of_level N.level_one (fun _ _ => N.level_one)
  · exact Slice.respects_of_level (hU.moves.level_total.sub N.level_one)
      (fun _ hk => (hU.moves.level hk).sub N.level_one)
  · rw [N.wr_nonpos _ _ le_rfl, zero_mul]
  · rw [N.wr_nonpos _ _ le_rfl, zero_mul]
  intro v hv vr x y hx he
  have k := he.down (show v ≤ 0+r by linarith)
  rwa [Same, LM.act_one, fix_wr hx,
    ← LM.act_mul, mul_sub, hu v hv vr, mul_one, sub_self, LM.act_zero] at k

lemma Step.spread (he : N.Step e r s) (hG : N.Graded)
    (hc : 6 ≤ Fintype.card I) (hr : 0 < r) (f) :
    N.Step f r s :=
  propagate (P := fun g => N.Step g r s) hc
    (fun _ _ p h => limit_step hG hr fun _ => h.spread_below hG p) he f

lemma click_iff (hG : N.Graded) (hc : 6 ≤ Fintype.card I) (hr : 0 < r) :
    N.Click e r s ↔ ∀ f, N.Step f r s :=
  ⟨fun h => (h.step hG hr).spread hG hc hr, fun h => (h e).click⟩

lemma Step.le (he : N.Step e r s) (hX : 0 < len X) (hs : 0 < s) : r ≤ s := by
  by_contra! lt
  let d := min s (r-s)
  have ds : d ≤ s := min_le_left ..
  have dr : d ≤ r-s := min_le_right ..
  obtain ⟨U, hU⟩ := he
  obtain ⟨a, x, hx, hn⟩ := N.exists_ribbon hX (ax e.i) (show 0 < d from lt_min hs (by linarith))
  have hy := hU.moves.slides_i.ribbon hx
  have eq := (hU.same x).eq (hx.widen (by linarith)) (hy.enlarge (by linarith) (by linarith))
  rw [← eq] at hy
  obtain ⟨_, t, u⟩ := Geometry.inhabited hn (hx.and hy)
  exact t.2.not_ge ((by gcongr : a+d ≤ a+s).trans u.1)

/-- Largest working width. -/
structure Peak (N : Net I X) (r s : ℝ) : Prop where
  pos : 0 < r
  step (e : Edge I) : N.Step e r s
  max (e : Edge I) (d) : N.Step e d s → d ≤ r

lemma Step.exists_peak (he : N.Step e r s) (hG : N.Graded) (hc : 6 ≤ Fintype.card I)
    (hX : 0 < len X) (hr : 0 < r) (hs : 0 < s) :
    ∃ w, N.Peak w s := by
  let W := {v | ∃ f, N.Step f v s}
  have ne : W.Nonempty := ⟨_, e, he⟩
  have bd : BddAbove W := ⟨s, fun _ ⟨_, h⟩ => h.le hX hs⟩
  have hw : 0 < sSup W := hr.trans_le (le_csSup bd ⟨_, he⟩)
  refine ⟨sSup W, hw, ?_, fun _ _ h => le_csSup bd ⟨_, h⟩⟩
  intro f
  apply limit_step hG hw
  intro v hv lt
  obtain ⟨_, ⟨_, h⟩, l⟩ := exists_lt_of_lt_csSup ne lt
  exact (h.down l.le).spread hG hc hv f

lemma Peak.scale (peak : N.Peak r s) (hG : N.Graded) (hc : 6 ≤ Fintype.card I)
    {c : ℝ} (hc' : 0 < c) (e f : Edge I) (W : Net I X) (hW : W.Graded)
    (same : ∀ v d, N.Click e v d ↔ W.Click e v d)
    (scale : ∀ v d, N.Click f v d ↔ W.Click f (c*v) (c*d)) :
    N.Peak (c*r) (c*s) := by
  have sc (v) (hv : 0 < v) :
      (∀ g, N.Step g v s) ↔ ∀ g, N.Step g (c*v) (c*s) := by
    have pos := mul_pos hc' hv
    rw [← click_iff (e := f) hG hc hv, scale, click_iff hW hc pos,
      ← click_iff (e := e) hW hc pos, ← same, click_iff hG hc pos]
  refine ⟨mul_pos hc' peak.pos, (sc r peak.pos).mp peak.step, ?_⟩
  intro g v h
  by_contra! l
  have vr : r < v / c := (lt_div_iff₀' hc').mpr l
  have hp := peak.pos.trans vr
  have k : N.Step g (c*(v/c)) (c*s) := by rwa [mul_div_cancel₀ _ hc'.ne']
  exact vr.not_ge (peak.max g _ ((sc _ hp).mpr (k.spread hG hc (mul_pos hc' hp)) g))

end Net

namespace Translation

variable {N : Net I X} {r s : ℝ} (m : Translation N r s)

/-- A power of the difference vanishes on a slot. -/
def Van (e : Edge I) (t : ℝ) (k : ℕ) : Prop :=
  N.wr e t 0 * m.diff e ^ k = 0

/-- Nilpotence on every slot. -/
def Nil : Prop :=
  ∀ e t, ∃ k, m.Van e t k

lemma van_one (e) : m.Van e r 1 := by rw [Van, pow_one]; exact m.diff_zero e le_rfl _

lemma not_van_one (peak : N.Peak r s) {t} (lt : r < t) (e) :
    ¬ m.Van e t 1 := by
  intro h
  rw [Van, pow_one, diff, mul_sub, mul_one, sub_eq_zero] at h
  exact lt.not_ge (peak.max e t ⟨m.U e, m.moves e, h⟩)

variable {m} {e : Edge I} {t : ℝ} {k : ℕ}

lemma Van.mono (h : m.Van e t k) {l} (hl : k ≤ l) : m.Van e t l :=
  vanish_power h hl

lemma van_iff : m.Van e t k ↔ ∀ x, N.Same e t ((m.diff e ^ k).act x) 0 := by
  simp only [Net.Same, map_zero, ← LM.act_mul]
  constructor
  · intro h x; rw [h, LM.act_zero]
  · intro h; exact LM.act_ext fun _ => by rw [LM.act_zero, h]

lemma Van.down (h : m.Van e t k) {b} (hb : b ≤ t) : m.Van e b k :=
  van_iff.mpr fun x => (van_iff.mp h x).down hb

lemma Nil.top (nil : m.Nil) (hk : ¬ m.Van e t k) :
    ∃ l ≥ k, ¬ m.Van e t l ∧ m.Van e t (l+1) := by
  let n := Nat.find (nil e t)
  have hv : m.Van e t n := Nat.find_spec (nil e t)
  have lt : k < n := lt_of_not_ge fun le => hk (hv.mono le)
  exact ⟨n-1, by omega, Nat.find_min (nil e t) (show n-1 < n by omega),
    (show n = n-1+1 by omega) ▸ hv⟩

/-- The scaled step and the power use the same translation. -/
lemma nilpotent (m : Translation N r s) {p : Nat.Primes}
    (hk : ((p : ℕ) : End X) = 0) (hr : 0 < r)
    (steps : ∀ (j : ℕ) e, N.Step e ((p:ℝ)^j*r) ((p:ℝ)^j*s)) :
    m.Nil := by
  intro e t
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (t/r) (prime_gt_one p)
  obtain ⟨U, hU⟩ := steps j e
  let n : ℕ := (p:ℕ)^j
  have hs : N.Shift e r ((p:ℝ)^j*s) (m.U e ^ n) := by
    simpa [n] using (m.multiple n).shift e
  have eq := Net.Shift.unique hr hs (hU.down
    (le_mul_of_one_le_left hr.le (one_le_pow₀ (prime_gt_one p).le)))
  refine ⟨n, Van.down ?_ ((div_lt_iff₀ hr).mp hj).le⟩
  rw [Van, diff, difference_frobenius p (LM.natCast_eq_zero _ hk),
    eq, mul_sub, hU.fixed, mul_one, sub_self]

/-- Disjoint translates of a tiny strip fit at width bigger than k steps. -/
lemma not_van (hX : 0 < len X) (hs : 0 < s) (ht : k*s < t) :
    ¬ m.Van e t k := by
  intro h
  let d := min s (t-k*s)
  have ds : d ≤ s := min_le_left ..
  have dt : d ≤ t-k*s := min_le_right ..
  obtain ⟨a, x, hx, hn⟩ :=
    N.exists_ribbon hX (ax e.i) (show 0 < d from lt_min hs (by linarith))
  have zero : ((m.U e - 1)^k).act x = 0 := (van_iff.mp h x).eq_zero
    (((m.slides_i e).ribbon_diff hs.le hx k).widen (by linarith))
  apply hn
  rw [← (m.multiple k).invert e x, multiple_U _ _ e,
    ← (m.slides_i e).recover hs.le (hx.widen ds), zero, map_zero, map_zero]

end Translation

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
