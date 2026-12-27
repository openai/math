module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Rate.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Estimate for pairing with a row, and uniqueness

If a column (weight-zero) vanishes through a given moderate depth,
pairing it with a decaying row yields decay at that depth.

This entails uniqueness: a row decaying even just on nonnegative
depths is determined by its readings on a detecting system
(`Detects.ext`). Namely, by definition, each basis column can be
approximated through arbitrary depth by columns coming from sections;
pairing approaches the desired entry by the estimate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound CategoryTheory

namespace BSD.Depth.Read

universe w v u₀

variable {C : Type u₀} [Category.{v} C]
    [Preadditive C] [∀ U V : C, TopologicalSpace (U ⟶ V)]
    {S : WSys.{w} C Unit} [S.Law]

open Filter Topology

/-- If `d ≥ a`, we have decay up to `a` plus extra decay
measured in `|d|`. -/
theorem decay_le_with_abs {r K d a : ℝ} (hK : 0 < K) (ha : a ≤ d) :
    decay r K d ≤ decay r K a + decay (max r |a|) K |d| := by
  rw [decay_step _ _ ha]
  apply add_le_add le_rfl
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]
    exact decay_mono hK le_rfl (max_le_max le_rfl (le_abs_self _))
  · rw [abs_of_nonpos hd, decay_of_le ((neg_le_neg ha).trans
      ((neg_le_abs a).trans (le_max_right r |a|)))]
    exact decay_nonpos hK.le

section Family
variable {A : Type w} {u r K : A → ℝ}
    {X : A → DSeq C} {Y Z : A → C} {f : ∀ a, Row (X a) (Y a)}
    {x y : ∀ a, Col (Z a) (X a)}
    {m : A → ℤ}

theorem RowWt.pair (hf : RowWt S u r K f)
    (hX : Format u (fun a => (X a).toShape)) (hr : Rate u r K)
    (hx : ColWt S u x) (hm : Moderate u (fun a => m a))
    (h0 : ∀ a, Through (m a) (x a) 0) :
    (∀ a, Summable (fun i => x a i ≫ f a i)) ∧
    S.Good u (fun _ => ()) (fun a => decay (r a) (K a) (m a))
      (fun a => ∑' i, x a i ≫ f a i) := by
  let G : Grading u (fun a => (X a).ι) :=
    ⟨fun a i => ((X a).d i).natAbs, fun a => (X a).finite, hX⟩
  apply (hr.shift_max hm.abs).graded G
  unfold Grading.param
  simp only [G, Nat.cast_natAbs, Int.cast_abs, ell_abs]
  refine WSys.Good.glue (fun p => (X p.1).d p.2 < m p.1) ?_ ?_
  · refine WSys.Good.zero.congr (fun p => ?_)
    simp [h0 _ _ p.property]
  · refine ((WSys.Good.comp hx hf).reindex Subtype.val).of_le (fun p => ?_)
    rw [zero_add]
    exact decay_le_with_abs (hr.pos _) (Int.cast_le.mpr (le_of_not_gt p.property))

variable [IsTopCat C]
variable {p q : ∀ a, Z a ⟶ Y a}

theorem RowWt.pairing (hf : RowWt S u r K f)
    (hX : Format u (fun a => (X a).toShape)) (hr : Rate u r K)
    (hx : ColWt S u x) (hm : Moderate u (fun a => m a))
    (h0 : ∀ a, Through (m a) (x a) 0)
    (hp : ∀ a, Pairing (x a) (f a) (p a)) :
    S.Good u (fun _ => ()) (fun a => decay (r a) (K a) (m a)) p :=
  (hf.pair hX hr hx hm h0).2.congr (fun a => (hp a).tsum_eq)

theorem RowWt.difference (hf : RowWt S u r K f)
    (hX : Format u (fun a => (X a).toShape)) (hr : Rate u r K)
    (hx : ColWt S u x) (hy : ColWt S u y)
    (hm : Moderate u (fun a => m a))
    (h : ∀ a, Through (m a) (x a) (y a))
    (hp : ∀ a, Pairing (x a) (f a) (p a))
    (hq : ∀ a, Pairing (y a) (f a) (q a)) :
    S.Good u (fun _ => ()) (fun a => decay (r a) (K a) (m a))
      (fun a => p a - q a) :=
  hf.pairing hX hr (hx.sub hy) hm (fun a => (h a).sub_zero)
    (fun a => (hp a).sub_col (hq a))

variable {B : ∀ a, Book (X a)} {F : ∀ a, Reading (B a) (Y a)}

/-- In particular readings coming from a row are coherent.
(Only `Rich.format` and `Rich.col` are used.) -/
theorem RowWt.coherent (hf : RowWt S u r K f) (hr : Rate u r K)
    (h : Rich S u B) (hF : ∀ a, Reads (B a) (f a) (F a)) :
    Coherent S u r K B F := by
  intro I v e he n hn s t hs ht Z g g' hg hg' h0
  exact (hf.reindex e he).difference (h.format.reindex e he) (hr.reindex e he)
    ((h.col e he s hs).pre hg) ((h.col e he t ht).pre hg') hn h0
    (fun i => (hF _ _).pre (g i)) (fun i => (hF _ _).pre (g' i))

/-- Estimate error in approximating a row entry by a reading. -/
theorem RowWt.approx (hf : RowWt S u r K f)
    (hX : Format u (fun a => (X a).toShape)) (hr : Rate u r K)
    (hF : ∀ a, Reads (B a) (f a) (F a))
    {i : ∀ a, (X a).ι} {s : ∀ a, (B a).Sec}
    (g : ∀ a, (X a).obj (i a) ⟶ (B a).dom (s a))
    (hx : ColWt S u (fun a => pre (g a) ((B a).col (s a))))
    (hm : Moderate u (fun a => m a))
    (h : ∀ a, Through (m a) (pre (g a) ((B a).col (s a))) (basis (X a) (i a))) :
    S.Good u (fun _ => ()) (fun a => decay (r a) (K a) (m a))
      (fun a => f a (i a) - (g a ≫ F a (s a))) :=
  hf.difference hX hr (.basis i) hx hm (fun a => (h a).symm)
    (fun _ => pairing_basis _ _) (fun a => (hF _ _).pre (g a))

end Family

variable [IsTopCat C]

/-- Convenient special case, with a dummy factor to put the family
in the universe of `S`. -/
theorem tendsto_decay {Y Z : C} {K r : ℝ} {f : ℕ → (Z ⟶ Y)} (hK : 0 < K)
    (hf : S.Good (fun p : PUnit × ℕ => ell p.2) (fun _ => ())
      (fun p => decay r K p.2) (fun p => f p.2)) :
    Tendsto f atTop (𝓝 0) :=
  (Rate.const (fun _ : PUnit => 0) r hK).tendsto_zero
    (S := S) (t := fun _ => ()) (f := fun _ => f) (by simpa) ⟨⟩

variable {X : DSeq C} {Y Z : C} {f f' : Row X Y}

/-- If a weight-zero sequence of columns of vanishing prefixes
is paired with a decaying row, the result tends to zero. -/
theorem Decays.tendsto {x : ℕ → Col Z X} {p : ℕ → (Z ⟶ Y)}
    (hf : Decays S f)
    (hx : ColWt S (fun u : PUnit × ℕ => ell u.2) (fun u => x u.2))
    (h0 : ∀ n : ℕ, Through n (x n) 0)
    (hp : ∀ n, Pairing (x n) f (p n)) :
    Tendsto p atTop (𝓝 0) := by
  obtain ⟨r,K,hK,hf⟩ := hf
  apply tendsto_decay (S := S) (r := r) hK
  have hm : Moderate (fun u : PUnit.{w+1} × ℕ => ell u.2)
      (fun u => ((u.2 : ℤ) : ℝ)) := by push_cast; growth_bound
  simpa only [Int.cast_natCast] using
    (hf.reindex Prod.fst (Poly.const ..)).pairing (Format.const ..)
      (Rate.const _ _ hK) hx hm (fun _ => h0 _)
      (p := fun u => p u.2)
      (fun u => (hp _).positive ((h0 u.2).mono (by positivity)))

variable {B : Book X} {F : Reading B Y}

/-- Approximate a row entry as a limit using through-depth lifts. -/
theorem Decays.approx (hf : Decays S f) (hF : Reads B f F)
    {i : X.ι} {s : ℕ → B.Sec} {g : ∀ n, X.obj i ⟶ B.dom (s n)}
    (h : ∀ n : ℕ, Through n (pre (g n) (B.col (s n))) (basis X i))
    (hx : ColWt S (fun p : PUnit × ℕ => ell p.2)
      (fun p => pre (g p.2) (B.col (s p.2)))) :
    Tendsto (fun n => g n ≫ F (s n)) atTop (𝓝 (f i)) := by
  have lim : Tendsto (fun n => (g n ≫ F (s n)) - f i) atTop (𝓝 0) :=
    hf.tendsto (x := fun n => pre (g n) (B.col (s n)) - basis X i)
      (hx.sub (.basis _)) (fun n => (h n).sub_zero)
      (fun n => ((hF _).pre (g n)).sub_col (pairing_basis _ _))
  simpa only [sub_add_cancel, zero_add] using lim.add_const (f i)

/-- Decaying rows reading the same data agree. -/
theorem Detects.ext (h : Detects S B)
    (hf : Decays S f) (hf' : Decays S f')
    (hF : Reads B f F) (hF' : Reads B f' F) :
    f = f' := by
  funext i
  obtain ⟨s,g,hl,hx⟩ := h i
  exact tendsto_nhds_unique (hf.approx hF hl hx) (hf'.approx hF' hl hx)

end BSD.Depth.Read

end OAI.NumberTheory.BirchSwinnertonDyer
