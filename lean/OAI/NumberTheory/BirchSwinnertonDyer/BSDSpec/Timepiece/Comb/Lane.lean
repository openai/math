module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Shape

/-!
A uniform support lane for an operator rewriting into a strip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I]

/-- Output point obeying the strip condition, and input cell lower bounds
for total, the pair, and spectators (with a translation for total and pair). -/
def lane (c : I → ℝ) (e : Edge I) (a b d : ℝ) (m n : Cell I) : Prop :=
  ∃ x ∈ cell c m, x e.i ∈ Set.Ico a b ∧
    total (start c n) + d ≤ total x ∧
    e.pair (start c n) + d ≤ e.pair x ∧
    ∀ k, e.Away k → start c n k ≤ x k

omit [Fintype I] in
lemma pair_mono (e : Edge I) : Monotone e.pair :=
  fun _ _ h => add_le_add (h e.i) (h e.j)

lemma proper_lane {c : I → ℝ} (hc : ∀ i, 0 < c i) (e : Edge I) (a b d) :
    Proper (lane c e a b d) where
  row m l := by
    obtain ⟨_, T, hT⟩ := (bdd_cell c m).form total
    apply (finite_bottom hc l (T-d)).subset
    rintro n ⟨hn, x, hx, -, ht, -⟩
    exact ⟨hn, by linarith [(hT x hx).2]⟩

  orthant l := by
    let y k := if k = e.i then a else if k = e.j then
      e.pair (start c l) + d - b else start c l k
    use address c y
    rintro m n hln ⟨x, hx, ⟨ha,hb⟩, -, hp, hs⟩
    have h := start_mono hc hln
    rw [← (mem_cell_iff_address hc).mp hx]
    apply address_mono hc
    intro k
    dsimp only [y]
    split
    · subst k; exact ha
    split
    · subst k
      rw [e.pair_apply x] at hp
      linarith [pair_mono e h]
    · exact (h k).trans (hs k ⟨‹_›,‹_›⟩)

namespace Geometry

variable (D : Geometry I X)
variable {a b d : ℝ} {M : LM I (End X)} {m n : Cell I}

omit [Length C] [Fintype I] in
private lemma witness (hne : M.entry m n ≠ 0) :
    ∃ z : El X, M.act (Series.single n z) m ≠ 0 := by
  by_contra! k
  apply hne
  change End.coeHom (M.entry m n) = (0 : X ⟶ X)
  exact ap_ext (fun z => by simpa using k z)

lemma pair_diff (e : Edge I) (hs : ∀ k, e.Away k → D.Level M (ax k)) :
    D.Level M (e.pair - total) := by
  apply level_diff
  intro k hk
  apply hs
  exact ⟨by rintro rfl; simp at hk, by rintro rfl; simp at hk⟩

lemma lane_of_ne_zero (e : Edge I)
    (ho : D.cut (slab (ax e.i) a b) * M = M)
    (hs : ∀ k, e.Away k → D.Level M (ax k))
    (hf : D.Raises M total d) (hne : M.entry m n ≠ 0) :
    lane D.c e a b d m n := by
  obtain ⟨z, hz⟩ := witness hne
  refine D.point hz ?_
  have h : ∀ᶠ x in D.supp (Series.single n z), start D.c n ≤ x :=
    (D.supp_single n z).mono (fun _ hx => start_le hx)
  refine Eventually.and ?_ ((hf.high (h.mono (fun _ hx => total_mono hx))).and
    (((hf.of_diff (D.pair_diff e hs)).high (h.mono (fun _ hx => pair_mono e hx))).and ?_))
  · exact (D.slab_iff (f := ax e.i)).mpr (by rw [← LM.act_mul, ho])
  · exact eventually_all.mpr (fun k => eventually_all.mpr (fun hk =>
      (hs k hk).high (h.mono (fun _ hx => hx k))))

lemma shape_lane (e : Edge I)
    (ho : D.cut (slab (ax e.i) a b) * M = M)
    (hs : ∀ k, e.Away k → D.Level M (ax k))
    (hf : D.Raises M total d) :
    M.Shape (lane D.c e a b d) := fun _ _ => D.lane_of_ne_zero e ho hs hf

variable {D} {i : I}

lemma Raises.cell_shift (h : D.Raises M (ax i) d) (hne : M.entry m n ≠ 0) :
    n i * D.c i + d < ((m i : ℝ) + 1) * D.c i := by
  obtain ⟨z, hz⟩ := witness hne
  obtain ⟨x, hx, hx'⟩ := D.point hz
    (h.high ((D.supp_single n z).mono (fun _ hx => start_le hx i)))
  exact lt_of_le_of_lt hx' (mem_cell.mp hx i).2

lemma Raises.cell_le (h : D.Raises M (ax i) 0) (hne : M.entry m n ≠ 0) : n i ≤ m i := by
  have := h.cell_shift hne
  rw [add_zero, mul_lt_mul_iff_left₀ (D.pos i)] at this
  have : n i < m i + 1 := by exact_mod_cast this
  omega

lemma Slides.cell_shift (h : D.Slides M (ax i) d) (hne : M.entry m n ≠ 0) :
    ∃ x ∈ cell D.c m,
      x i ∈ Set.Ico (n i * D.c i + d) ((((n i : ℝ)+1) * D.c i) + d) :=
  let ⟨z, hz⟩ := witness hne
  D.point hz (h.slab ((D.supp_single n z).mono (fun _ hx => mem_cell.mp hx i)))

lemma Level.cell_eq (h : D.Level M (ax i)) (hne : M.entry m n ≠ 0) : m i = n i := by
  obtain ⟨x, hx, hx'⟩ := h.slides.cell_shift hne
  rw [← (mem_cell_iff_address D.pos).mp hx]
  simpa [address, Int.floor_eq_iff, le_div_iff₀ (D.pos i), div_lt_iff₀ (D.pos i)] using
    (Set.mem_Ico.mp hx')

lemma shape_off {e : J ↪ I}
    (h : ∀ i ∉ Set.range e, D.Level M (ax i)) :
    M.Shape (Off e) := fun _ _ hne i hi => (h i hi).cell_eq hne

lemma Slides.finite_col (h : D.Slides M total d) (n) :
    Set.Finite {m | M.entry m n ≠ 0} := by
  obtain ⟨b, hb⟩ := M.col n
  obtain ⟨_, t, ht⟩ := (bdd_cell D.c n).form total
  apply (finite_bottom D.pos b (t+d)).subset
  intro m hm
  obtain ⟨z, hz⟩ := witness hm
  obtain ⟨x, hx, hx'⟩ := D.point hz
    (h.low ((D.supp_single n z).mono (fun _ h => (ht _ h).2)))
  exact ⟨hb _ hm, (total_mono (start_le hx)).trans hx'.le⟩

lemma Level.finite_col (h : D.Level M total) (n) :
    Set.Finite {m | M.entry m n ≠ 0} :=
  h.slides.finite_col n

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
