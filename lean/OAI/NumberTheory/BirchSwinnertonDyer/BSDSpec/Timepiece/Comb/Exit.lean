module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Peak

/-!
# The next restriction kernel, producing motions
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

namespace Translation

open Net

variable {N : Net I X} {e f g : Edge I} {t w s : ℝ}
variable {u v a b d : ℝ} {x y : Series I X}
variable (m : Translation N w s) {k : ℕ}

/-- On the slot, does the k-th power send x into the image of the next power? -/
def Test (e : Edge I) (k : ℕ) (b : ℝ) (x : Series I X) : Prop :=
  ∃ y, N.Same e b ((m.diff e ^ k).act x) ((m.diff e ^ (k+1)).act y)

variable {m}

namespace Test

lemma mono (h : m.Test e k b x) {l} (hl : k ≤ l) : m.Test e l b x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨y, hy⟩ := h
  refine ⟨y, ?_⟩
  rw [add_comm k n, add_assoc, pow_add, pow_add _ n, LM.act_mul, LM.act_mul]
  exact (m.diff_preserves e).pow n hy

/-- In particular, a vanishing at the top. -/
lemma zero (h : m.Test e k b x) {l} (hl : k ≤ l) (hv : m.Van e b (l+1)) :
    N.Same e b ((m.diff e ^ l).act x) 0 :=
  let ⟨_, k⟩ := h.mono hl
  k.trans (van_iff.mp hv _)

/-- Carry the test by a slot intertwiner, including a change of width. -/
lemma map (h : m.Test e k b x) {M : LM I (End X)}
    (hs : SemiconjBy M (m.diff e) (m.diff f))
    (hm : ∀ ⦃x y⦄, N.Same e b x y → N.Same f a (M.act x) (M.act y)) :
    m.Test f k a (M.act x) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨M.act y, ?_⟩
  rw [← LM.act_mul, ← LM.act_mul _ _ y,
    ← (hs.pow_right _).eq, ← (hs.pow_right _).eq, LM.act_mul, LM.act_mul]
  exact hm hy

lemma spectator (h : m.Test e k b x) {i} (hi : e.Away i) (y z) :
    m.Test e k b ((N.cut (slab (ax i) y z)).act x) :=
  h.map ((m.diff_level hi).cut_slab ..).symm fun _ _ hx =>
    hx.map ((N.spec hi _ 0).cut_slab ..)

lemma pair (h : m.Test e k b x) (hG : N.Graded) (y z) :
    m.Test e k b ((N.cut (slab e.pair y z)).act x) :=
  h.map ((m.diff_level_pair e).cut_slab ..).symm fun _ _ hx =>
    hx.map ((hG.pair _ _ 0).cut_slab ..)

lemma pivot (h : m.Test g k b x) (p : Spans e f g)
    (hu : u ≤ w) (le : u+a ≤ b)
    (hi : N.Ribbon (ax g.i) d u x) :
    m.Test f k a x := by
  have fix : (N.wr e u d).act x = x := Net.fix_wr (by rw [p.start]; exact hi)
  rw [← fix]
  exact h.map (m.diff_intertwine p hu d) fun _ _ hx =>
    (N.transport p le).pivot hx d

lemma across (h : m.Test e k b x) (p : e.Apart f)
    (hu : u ≤ w) (hv : v ≤ w) (le : a+u+v ≤ b)
    {c} (hi : N.Ribbon (ax e.i) c u x) (hj : N.Ribbon (ax e.j) d v x) :
    m.Test f k a x := by
  rw [← Cross.fix p hi hj]
  exact h.map (Cross.intertwine p m hu hv c d) fun _ _ hx =>
    Cross.carry p le hx c d

end Test

/-! ## Locality of the test -/

variable (m)

/-- On a leaf strip the translation is a rewrite. -/
lemma formula (e a) :
    m.U e * N.cut (slab (ax e.i) a (a+w)) =
      N.wr e w (a+s) * N.cut (slab (ax e.i) a (a+w)) := by
  apply LM.act_ext
  intro x
  rw [LM.act_mul, LM.act_mul]
  exact ((m.same _ le_rfl _).symm.rewrite ((m.slides_i _).ribbon (N.ribbon_cut ..))).symm

lemma region_diff_wr (hw : 0 < w) (e b) :
    m.diff e * N.wr e b 0 ∈ N.region e := by
  rw [diff, sub_mul, one_mul]
  refine (N.region e).sub_mem ?_ (N.region_wr ..)
  refine Geometry.narrow_op (N.range e b 0) hw (P := fun B => m.U e * B ∈ N.region e) ?_ ?_
  · intro _ _ h k; rw [mul_add]; exact (N.region e).add_mem h k
  · intro a
    rw [← mul_assoc, m.formula]
    exact (N.region e).mul_mem ((N.region e).mul_mem (N.region_wr ..) (N.region_leaf ..))
      (N.region_wr ..)

/-- Any power followed by slot is a local test. -/
lemma region_power (hw : 0 < w) (e b) (k : ℕ) :
    N.wr e b 0 * m.diff e ^ k ∈ N.region e := by
  induction k with
  | zero => simpa using N.region_wr e b 0
  | succ k ih =>
    rw [← ((m.diff_preserves e).pow _).eq e b 0 0, pow_succ, ← mul_assoc,
      mul_assoc _ (m.diff e)]
    exact (N.region e).mul_mem ih (m.region_diff_wr hw e b)

lemma test_iff :
    m.Test e k b x ↔
      ∃ y, (N.wr e b 0 * m.diff e ^ k).act x = (N.wr e b 0 * m.diff e ^ (k+1)).act y := by
  simp only [Test, Same, LM.act_mul]

/-! ## First test, two strips -/

/-- Above the threshold width t, injectivity modulo next image,
on any pair of strips of widths summing to less than the excess,
each at most w. -/
def Clear (e : Edge I) (k : ℕ) (t : ℝ) : Prop :=
  ∀ ⦃u v b : ℝ⦄, u ≤ w → v ≤ w → t+u+v < b →
    ∀ ⦃c d x⦄, m.Test e k b x →
      N.Ribbon (ax e.i) c u x → N.Ribbon (ax e.j) d v x → x = 0

/-- The key passage argument: the test, on the pair of strips, would
force a nontrivial equation on the late edge. -/
lemma clear_early {E : Type} [Fintype E]
    {N : Net (E ⊕ Bool) X} {m : Translation N w s}
    (hP : N.Passage) (hw : 0 < w) (nil : m.Nil)
    (hk : ∀ a, t < a → ¬ m.Van late a k) (e : Edge E) :
    m.Clear (early e) k t := by
  intro u v b hu hv lt c d x test hi hj
  let a := b-(u+v)
  obtain ⟨l, kl, non, van⟩ := nil.top (hk a (by unfold a; linarith))
  by_contra ne
  apply non
  refine hP e _ (m.region_power hw _ b k) _ (m.region_power hw _ b (k+1))
    _ (N.region_outsideBox _ c u d v) _ (N.region _).zero_mem
    _ (m.region_power hw late a l) ?_ ?_
  · obtain ⟨y, eq⟩ := m.test_iff.mp test
    exact ⟨x, y, ne, eq, box_iff.mpr ⟨hi, hj⟩, LM.act_zero _⟩
  · intro y z eq box _
    obtain ⟨hi, hj⟩ := box_iff.mp box
    have ht := (m.test_iff.mpr ⟨z, eq⟩).across (early_late e) hu hv
      (show a+u+v ≤ b by unfold a; linarith) hi hj
    rw [LM.act_mul]
    exact (ht.zero kl van).eq_wr_zero _

variable {m}

/-! ## Single strips -/

namespace Clear

/-- First injectivity test on a single strip. -/
lemma first (h : m.Clear e k t) (hG : N.Graded)
    (hu : u < w) (hb : t+2*u < b)
    (test : m.Test e k b x) (hi : N.Ribbon (ax e.i) d u x) :
    x = 0 := by
  obtain ⟨v, uv, hv⟩ := exists_between (lt_min hu (show u < b-t-u by linarith))
  obtain ⟨vw, vb⟩ := lt_min_iff.mp hv
  apply N.zero_of_ribbon e.pair (sub_pos.mpr uv)
  intro c
  refine h (d := c-(d+u)) hu.le vw.le ?_ (test.pair hG _ _) (hi.cut _) ?_
  · linarith
  · simpa using (N.ribbon_cut e.pair c (v-u) x).root (hi.cut _)

lemma thin (hw : 0 < w) (ht : t < a) :
    ∃ d, 0 < d ∧ d < w ∧ t+2*d < a := by
  obtain ⟨d, hd, du⟩ := exists_between (lt_min hw (show 0 < (a-t)/2 by linarith))
  obtain ⟨dw, da⟩ := lt_min_iff.mp du
  exact ⟨d, hd, dw, by linarith⟩

lemma apart (h : m.Clear f k t) (hG : N.Graded) (hw : 0 < w)
    (p : e.Apart f) : m.Clear e k t := by
  intro u v b hu hv lt c d x test hi hj
  obtain ⟨_, hz, zw, zb⟩ := thin hw (show t < b-(u+v) by linarith)
  apply N.zero_of_ribbon (ax f.i) hz
  intro r
  refine h.first hG zw zb ?_ (N.ribbon_cut ..)
  exact (test.spectator p.1 _ _).across p hu hv (by linarith) (hi.cut _) (hj.cut _)

lemma spread (h : m.Clear e k t) (hc : 6 ≤ Fintype.card I)
    (hG : N.Graded) (hw : 0 < w) (f) : m.Clear f k t :=
  propagate (P := fun g => m.Clear g k t) hc
    (fun _ _ p k => k.apart hG hw p.symm) h f

/-- Second test: just one strip of any width below the excess and ≤ w. -/
lemma second (h : m.Clear e k t) (hc : 6 ≤ Fintype.card I)
    (hG : N.Graded) (hw : 0 < w)
    (hu : u ≤ w) (hb : t+u < b)
    (test : m.Test g k b x) (hi : N.Ribbon (ax g.i) d u x) :
    x = 0 := by
  obtain ⟨_, f, p, _, away⟩ := split_edge hc g g
  obtain ⟨_, hz, zw, zb⟩ := thin hw (show t < b-u by linarith)
  apply N.zero_of_ribbon (ax f.i) hz
  intro r
  refine (h.spread hc hG hw f).first hG zw zb ?_ (N.ribbon_cut ..)
  exact (test.spectator away _ _).pivot p hu (by linarith) (hi.cut _)

end Clear

/-! ## The next restriction kernel, producing motions -/

lemma respects_diff_pow (m : Translation N w s) (e k) :
    Slice.Respects N e (m.diff e ^ k) :=
  Slice.respects_of_level ((m.diff_level_total e).pow k)
    (fun _ h => (m.diff_level h).pow k)

variable {E : Type} [Fintype E]

lemma card_sum (hc : 4 ≤ Fintype.card E) : 6 ≤ Fintype.card (E ⊕ Bool) := by
  rw [Fintype.card_sum, Fintype.card_bool]
  omega

/-- Next restriction kernel on slices, and vanishing at the next power. -/
lemma exit {N : Net (E ⊕ Bool) X} {m : Translation N w s}
    (hc : 4 ≤ Fintype.card E) (hG : N.Graded) (hP : N.Passage) (hw : 0 < w)
    (nil : m.Nil) (hk : ∀ a, t < a → ¬ m.Van late a k)
    (e) (van : m.Van e t k) :
    Slice.Fills N e t w (m.diff e ^ k) (m.diff e ^ (k+1)) := by
  apply Slice.saturate hG hw (m.respects_diff_pow ..) (m.respects_diff_pow ..)
    van (van.mono (by omega))
  have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, ne⟩ := exists_pair_ne E
  intro v _ lt x y hi h
  exact (clear_early hP hw nil hk ⟨i, j, ne⟩).second (card_sum hc) hG hw
    lt.le (by linarith) ⟨y, h⟩ hi

end Translation

/-! ## Producing motions -/

namespace Net
open Translation

variable {E : Type} [Fintype E]
variable {N : Net (E ⊕ Bool) X} {w s : ℝ}
variable {p : Nat.Primes}

/-- At a peak, exit at power 1 gives transitivity. -/
lemma Peak.transitive (peak : N.Peak w s)
    (m : Translation N w s) (nil : m.Nil)
    (hc : 4 ≤ Fintype.card E) (hG : N.Graded) (hP : N.Passage) :
    N.Transitive w := by
  intro e f g span a b c
  have h := exit hc hG hP peak.pos nil (fun _ lt => m.not_van_one peak lt late) g (m.van_one g)
  rw [pow_one] at h
  let P := N.wr f w b * N.wr e w a
  have zero : P * m.diff g = 0 := by
    rw [diff, mul_sub, mul_one, m.path span le_rfl le_rfl, sub_self]
  apply N.ext_on_bounded
  intro x hx
  obtain ⟨y, -, hy⟩ := h.onto_bdd (((hG g w c).bdd hx).sub hx) (same_iff_sub.mp (N.same_wr ..))
  have k := eq_of_absorb (N.triangle span le_rfl a b _) hy
  rw [← LM.act_mul, zero, LM.act_zero, map_sub] at k
  rw [LM.act_mul]
  exact sub_eq_zero.mp k.symm

lemma transitive_of_scaled
    (hk : ((p : ℕ) : End X) = 0)
    (hc : 4 ≤ Fintype.card E) (hG : N.Graded) (hP : N.Passage)
    (hw : 0 < w) (scale : ∀ j : ℤ, N.Peak ((p:ℝ)^j*w) ((p:ℝ)^j*s)) :
    ∀ r > 0, phase p r = phase p w → N.Transitive r := by
  intro r hr h
  obtain ⟨j, rfl⟩ := (phase_eq_iff p hr hw).mp h
  obtain ⟨m⟩ := translation (card_sum hc) hr (scale j).step
  apply (scale j).transitive m _ hc hG hP
  apply m.nilpotent hk hr
  intro i e
  simpa [zpow_add₀ (prime_pos p).ne', mul_assoc] using (scale ((i:ℤ)+j)).step e

/-- Transitivity from coincidence. -/
lemma transitive_of_coin
    (hX : 0 < len X) (hk : ((p : ℕ) : End X) = 0) (hc : 4 ≤ Fintype.card E)
    (hG : N.Graded) (hP : N.Passage)
    (h : ∃ e r s, N.Coincidence (early e) r s)
    (scale : ∀ j : ℤ, ∃ N' : Net (E ⊕ Bool) X, N'.Graded ∧
      (∀ e r s, N.Click (early e) r s ↔ N'.Click (early e) r s) ∧
      (∀ r s, N.Click late r s ↔ N'.Click late ((p : ℝ)^j * r) ((p : ℝ)^j * s))) :
    ∃ q : Phase p, ∀ r > 0, phase p r = q → N.Transitive r := by
  obtain ⟨e, r, s, coin⟩ := h
  have step := limit_step hG coin.1 fun _ => coin.late_below hG hP
  obtain ⟨w, peak⟩ := step.exists_peak hG (card_sum hc) hX coin.1 coin.2.1
  refine ⟨_, transitive_of_scaled (s := s) hk hc hG hP peak.pos ?_⟩
  intro j
  obtain ⟨N', hG', same, sc⟩ := scale j
  exact peak.scale hG (card_sum hc) (zpow_pos (prime_pos p) j) _ _ N' hG' (same e) sc

/-- Motions from transitivity. -/
lemma motions
    (hX : 0 < len X) (hk : ((p : ℕ) : End X) = 0) (hc : 4 ≤ Fintype.card E)
    (hG : N.Graded) (hP : N.Passage)
    (q : Phase p) (h : ∀ r > 0, phase p r = q → N.Transitive r) :
    ThinAt p N q := by
  intro w hw wq
  obtain ⟨m⟩ := translation (card_sum hc) hw ((h w hw wq).step (card_sum hc) hG hw)
  have nil : m.Nil := by
    apply m.nilpotent hk hw
    intro j
    have pos := mul_pos (pow_pos (prime_pos p) j) hw
    have ph : phase p ((p:ℝ)^j*w) = q := by
      simpa using (phase_zpow_mul p (j:ℤ) hw).trans wq
    exact (h _ pos ph).step (card_sum hc) hG pos
  refine ⟨m, fun e k => ?_⟩
  change m.Van e (k*w) k
  cases k with
  | zero => simp [Van, N.wr_nonpos e 0 le_rfl]
  | succ k =>
    induction k with
    | zero => simpa using m.van_one e
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (exit hc hG hP hw nil (fun _ lt => not_van hX hw lt) e ih).van

end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
