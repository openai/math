module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Same
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mix

/-!
# Working with translations

Polyhedral support transport, multiples of a translation and intertwining.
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

variable {N : Net I X} {r s : ℝ}

section
omit [Fintype I]

/-- Step vector: s at the leaf, −s at the root. -/
def stride (e : Edge I) (s : ℝ) (k : I) : ℝ :=
  (if k = e.i then s else 0) - (if k = e.j then s else 0)

@[simp] lemma stride_i (e : Edge I) (s : ℝ) : stride e s e.i = s := by
  simp [stride, e.ne]

@[simp] lemma stride_j (e : Edge I) (s : ℝ) : stride e s e.j = -s := by
  simp [stride, e.ne.symm]

lemma stride_away {e : Edge I} {k : I} (h : e.Away k) (s : ℝ) :
    stride e s k = 0 := by
  simp [stride, h.1, h.2]

@[simp] lemma stride_rev (e : Edge I) (s : ℝ) : stride e.rev s = -stride e s := by
  ext k
  exact (neg_sub (if k=e.i then s else 0) (if k=e.j then s else 0)).symm

end

lemma total_stride (e : Edge I) (s : ℝ) : total (stride e s) = 0 := by
  simp [total_apply, stride, Finset.sum_sub_distrib]

namespace Geometry

/-- Transport in all axes by a stride vector. -/
def Moves (D : Geometry I X) (M : LM I (End X)) (e : Edge I) (s : ℝ) : Prop :=
  ∀ k, D.Slides M (ax k) (stride e s k)

variable {D : Geometry I X} {M : LM I (End X)} {e : Edge I}

lemma moves_iff : D.Moves M e s ↔
    D.Slides M (ax e.i) s ∧ D.Slides M (ax e.j) (-s) ∧
      ∀ k, e.Away k → D.Level M (ax k) := by
  constructor
  · intro h
    exact ⟨by simpa using h e.i, by simpa using h e.j,
      fun k hk => by simpa [stride_away hk, slides_zero_iff] using h k⟩
  · rintro ⟨hi, hj, h⟩ k
    rcases e.trichotomy k with rfl|rfl|hk
    · simpa
    · simpa
    · rw [stride_away hk]; exact (h k hk).slides

namespace Moves

lemma slides_i (h : D.Moves M e s) : D.Slides M (ax e.i) s := (moves_iff.mp h).1

lemma slides_j (h : D.Moves M e s) : D.Slides M (ax e.j) (-s) := (moves_iff.mp h).2.1

lemma level (h : D.Moves M e s) {k} (hk : e.Away k) :
    D.Level M (ax k) := (moves_iff.mp h).2.2 k hk

lemma slides (h : D.Moves M e s) (f : Form I) : D.Slides M f (f (stride e s)) := by
  apply D.slides_contact.mpr
  intro x y c
  rw [← map_add]
  congr 1
  exact funext fun k => (h k).contact c

lemma level_total (h : D.Moves M e s) : D.Level M total := by
  simpa [total_stride, slides_zero_iff] using h.slides total

lemma level_pair (h : D.Moves M e s) : D.Level M e.pair := by
  simpa [Edge.pair_apply, slides_zero_iff] using h.slides e.pair

/-- Translate each polyhedral zone, intertwining projections. -/
lemma translate (h : D.Moves M e s) (z : Zone I) :
    ∃ z' : Zone I, (∀ x, x ∈ z ↔ x + stride e s ∈ z') ∧
      SemiconjBy M (D.cut z) (D.cut z') := by
  have compl {a b} (k : SemiconjBy M (D.cut a) (D.cut b)) :
      SemiconjBy M (D.cut aᶜ) (D.cut bᶜ) := by
    rw [D.cut_compl, D.cut_compl]
    exact SemiconjBy.sub_right (.one_right _) k
  obtain ⟨z, hz⟩ := z
  induction hz with
  | empty =>
    exact ⟨⊥, fun _ => Iff.rfl, show SemiconjBy M (D.cut ⊥) (D.cut ⊥) by simp⟩
  | high f a =>
    exact ⟨high f _, fun _ =>
      show _ ∈ high f a ↔ _ by simp, h.slides f a⟩
  | compl _ ih =>
    obtain ⟨z, hz, k⟩ := ih
    exact ⟨zᶜ, fun x => not_congr (hz x), compl k⟩
  | @union a b ha hb ih ih' =>
    obtain ⟨z, hz, k⟩ := ih
    obtain ⟨w, hw, l⟩ := ih'
    refine ⟨z ⊔ w, fun x => or_congr (hz x) (hw x), ?_⟩
    have aux (a b : Zone I) : a ⊔ b = (aᶜ ⊓ bᶜ)ᶜ := by simp
    change SemiconjBy M (D.cut (⟨_, ha⟩ ⊔ ⟨_, hb⟩)) _
    rw [aux, aux]
    apply compl
    rw [D.cut_inf, D.cut_inf]
    exact (compl k).mul_right (compl l)

lemma transport (h : D.Moves M e s) (x : Series I X) :
    D.supp (M.act x) ≤ (D.supp x).map (· + stride e s) := by
  rintro p ⟨z, hx, hp⟩
  obtain ⟨w, hw, k⟩ := h.translate z
  refine ⟨w, ?_, ?_⟩
  · rw [← LM.act_mul, ← k.eq, LM.act_mul, hx]
  · intro y hy
    rw [← sub_add_cancel y (stride e s)]
    exact hp ((hw _).mpr (by simpa))

end Moves
end Geometry

namespace Translation

variable (t : Translation N r s) {e f g : Edge I} {d : ℝ}

lemma moves (e) : N.Moves (t.U e) e s :=
  Geometry.moves_iff.mpr ⟨t.slides_i e, t.slides_j e, t.level e⟩

lemma level_total (e) : N.Level (t.U e) total :=
  (t.moves e).level_total

lemma flip' (e) : t.U e.rev * t.U e = 1 := t.flip e.rev

lemma invert (e x) : (t.U e.rev).act ((t.U e).act x) = x := by
  rw [← LM.act_mul, t.flip', LM.act_one]

/-- Exact transport of supports. -/
lemma transport (e x) :
    N.supp ((t.U e).act x) = (N.supp x).map (· + stride e s) := by
  apply le_antisymm ((t.moves e).transport x)
  have k := (t.moves e.rev).transport ((t.U e).act x)
  rw [t.invert, stride_rev] at k
  apply (map_mono k).trans
  rw [map_map]
  have h : (· + stride e s) ∘ (· + -stride e s) = id := by funext; simp
  rw [h, map_id]

lemma fixed_down (e) (hd : d ≤ r) (a) : N.wr e d a * t.U e = N.wr e d a :=
  absorb (N.shrink hd ..) (t.fixed e)

lemma same (e) (hd : d ≤ r) (x) : N.Same e d ((t.U e).act x) x := by
  rw [Net.Same, ← LM.act_mul, t.fixed_down _ hd]

/-- Reversed translation. -/
def opposite : Translation N r (-s) where
  U e := t.U e.rev
  slides_i e := t.slides_j e.rev
  slides_j e := by rw [neg_neg]; exact t.slides_i e.rev
  level e k hk := t.level _ _ (Edge.rev_away.mpr hk)
  fixed e := absorb (N.rev ..) (t.fixed _)
  flip e := t.flip e.rev
  chain h := (t.commute ..).eq.trans (t.chain h.rev)
  commute _ _ := t.commute ..
  preserves _ := t.preserves _

lemma opposite_U (e) : t.opposite.U e = t.U e.rev := rfl

def multiple (n : ℕ) : Translation N r (n * s) where
  U e := t.U e ^ n
  slides_i e := (t.slides_i e).pow n
  slides_j e := by rw [← mul_neg]; exact (t.slides_j e).pow n
  level e k hk := (t.level _ _ hk).pow n
  fixed e := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, t.fixed]
  flip e := by rw [← (t.commute ..).mul_pow, t.flip, one_pow]
  chain h := by rw [← (t.commute ..).mul_pow, t.chain h]
  commute _ _ := (t.commute ..).pow_pow ..
  preserves _ := (t.preserves _).pow n

@[simp] lemma multiple_U (n e) : (t.multiple n).U e = t.U e ^ n := rfl

/-- Relabel a step (without a cast on the operators). -/
def relabel (h : s = d) : Translation N r d :=
  { t with
    slides_i := h ▸ t.slides_i
    slides_j := h ▸ t.slides_j }

/-- Integer powers. -/
def power (k : ℤ) : Translation N r (k * s) :=
  match k with
  | .ofNat n => (t.multiple n).relabel (by simp)
  | .negSucc n => (t.opposite.multiple (n+1)).relabel (by simp; ring)

lemma power_nat (n : ℕ) (e) : (t.power n).U e = t.U e ^ n := rfl

lemma power_negSucc (n : ℕ) (e) :
    (t.power (.negSucc n)).U e = t.U e.rev ^ (n+1) := rfl

lemma commute_wr (h : f.Away e.i) (w a : ℝ) :
    Commute (t.U f) (N.wr e w a) :=
  (t.preserves _).commute_wr (t.level _ _ h) ..

/-- Rewrite out of the first edge intertwines the translation on
the long edge with that on the remaining edge. -/
lemma intertwine (h : Spans e f g) (hd : d ≤ r) (a) :
    SemiconjBy (N.wr e d a) (t.U g) (t.U f) := by
  unfold SemiconjBy
  rw [← t.chain h, ← mul_assoc, t.fixed_down e hd, (t.commute_wr h.away ..).eq]

lemma intertwine_rev (h : Spans e f g) (hd : d ≤ r) (a) :
    SemiconjBy (N.wr e d a) (t.U g.rev) (t.U f.rev) :=
  t.opposite.intertwine h hd a

/-- Translation on long edge invisible on a two-edge path slot when
both widths ≤ r. -/
lemma path (h : Spans e f g) {w} (hd : d ≤ r) (hw : w ≤ r) (a b) :
    N.wr f w b * N.wr e d a * t.U g = N.wr f w b * N.wr e d a := by
  rw [mul_assoc, (t.intertwine h hd a).eq, ← mul_assoc, t.fixed_down _ hw]

/-- Difference operator. -/
abbrev diff (e) := t.U e - 1

lemma diff_preserves (e) : N.Preserves (t.diff e) :=
  (t.preserves _).sub .one

lemma diff_commute (e f) : Commute (t.diff e) (t.diff f) :=
  ((t.commute ..).sub_left (.one_left _)).sub_right (.one_right _)

lemma diff_level {k} (hk : e.Away k) : N.Level (t.diff e) (ax k) :=
  (t.level _ _ hk).sub N.level_one

lemma diff_level_pair (e) : N.Level (t.diff e) e.pair :=
  (t.moves e).level_pair.sub N.level_one

lemma diff_level_total (e) : N.Level (t.diff e) total :=
  (t.level_total e).sub N.level_one

lemma diff_intertwine (h : Spans e f g) (hd : d ≤ r) (a) :
    SemiconjBy (N.wr e d a) (t.diff g) (t.diff f) :=
  (t.intertwine h hd a).sub_right (.one_right _)

lemma diff_intertwine_rev (h : Spans e f g) (hd : d ≤ r) (a) :
    SemiconjBy (N.wr e d a) (t.diff g.rev) (t.diff f.rev) :=
  (t.intertwine_rev h hd a).sub_right (.one_right _)

lemma diff_zero (e) (hd : d ≤ r) (a) :
    N.wr e d a * t.diff e = 0 := by
  rw [diff, mul_sub, mul_one, t.fixed_down _ hd, sub_self]

lemma diff_chain (h : Spans e f g) :
    1 + t.diff g = (1 + t.diff e)*(1 + t.diff f) := by
  simp [diff, t.chain h]

end Translation

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
