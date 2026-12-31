module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ReelTape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ReelMore

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type} {A X B Y J : Type} [Reel X I A] [Reel Y I B]

section
variable [AddCommGroup X] [AddCommGroup A] [ReelAdd X I A]
  [AddCommGroup Y] [AddCommGroup B] [ReelAdd Y I B]

/-- An additive map respects row coordinates if it does so on singletons. -/
lemma Draw.transfer (v : (J →₀ X) →+ Y) (u : (J →₀ A) →+ B)
    (hsing : ∀ j, ∀ x f, Draw x f →
      Draw (v (Finsupp.single j x)) (fun n i => u (Finsupp.single j (f n i))))
    {x f} (h : Draw x f) :
    Draw (v x) (fun n i => u (f n i)) := by
  have s := Draw.sum x.support (fun j => hsing j _ _ (h.get j))
  have e : ∑ j ∈ x.support, Finsupp.single j (x j) = x := Finsupp.sum_single x
  simp only [← map_sum, e] at s
  refine s.iff.mpr ?_
  filter_upwards [h.support] with n hn i
  congr 1
  calc
    _ = ∑ j ∈ (f n i).support, Finsupp.single j (f n i j) :=
      (Finset.sum_subset (hn i) (by
        intro j _ hj
        rw [Finsupp.notMem_support_iff.mp hj, Finsupp.single_zero])).symm
    _ = _ := Finsupp.sum_single _

/-- To construct a row object it suffices to construct coordinates and have uniform support. -/
lemma exists_draw_fin {f : RowSeq I (J →₀ A)}
    (s : Finset J) (hs : ∀ᶠ n in uf.f, ∀ i, (f n i).support ⊆ s)
    (h : ∀ j, ∃ x : X, Draw x (fun n i => f n i j)) :
    ∃ x : J →₀ X, Draw x f := by
  choose x hx using h
  refine ⟨Finsupp.onFinset s x ?_, draw_fin s hs (by intro j; rw [Finsupp.onFinset_apply]; exact hx _)⟩
  intro j hj
  by_contra hjs
  apply hj ((hx j).eq draw_zero |>.mpr ?_)
  filter_upwards [hs] with n hn i
  exact Finsupp.notMem_support_iff.mp (fun hh => hjs (hn i hh))

lemma draw_fin_const (v : B →+ X) (u : B →+ A)
    (h : ∀ b, Draw (v b) (fun _ _ => u b)) (x : J →₀ B) :
    Draw (Finsupp.mapRange.addMonoidHom v x)
      (fun _ _ => Finsupp.mapRange.addMonoidHom u x) :=
  draw_fin _ (Eventually.of_forall fun _ _ => Finset.Subset.refl _) (fun _ => h _)

end

instance [SMul (HB I) X] [SMul ℝ A] [ReelAct X I A]
    [SMul (HB I) Y] [SMul ℝ B] [ReelAct Y I B] :
    ReelAct (X × Y) I (A × B) where
  rows_smul a x := by
    rw [((draw x.1).pair (draw x.2)).rows_eq, (draw a).rows_eq]
    exact ((draw a).smul (draw x.1)).pair ((draw a).smul (draw x.2))

instance [AddCommGroup X] [AddCommGroup A] [ReelAdd X I A]
    [Module (HB I) X] [Module ℝ A] [ReelAct X I A] :
    ReelAct (J →₀ X) I (J →₀ A) where
  rows_smul a x := by
    rw [(draw x).rows_eq, (draw a).rows_eq]
    change Draw (a • x) (fun n i => reps a n i • reps x n i)
    refine draw_fin x.support ?_ fun j => (draw a).smul ((draw x).get j)
    filter_upwards [(draw x).support] with n hn i
    exact Finsupp.support_smul.trans (hn i)

/-- Swap coordinatewise and a.e. quantifiers if, outside a fixed finite set, the predicate
is uniformly equivalent to a fixed one. -/
lemma uniform_ae {p : J → ∀ n, I n → Prop} (s : Finset J) (q : J → Prop)
    (he : ∀ᶠ n in uf.f, ∀ i, ∀ j ∉ s, (p j n i ↔ q j)) :
    (∀ j, ∀ᶠ n in uf.f, ∀ i, p j n i) ↔ ∀ᶠ n in uf.f, ∀ i, ∀ j, p j n i := by
  refine ⟨fun h => ?_, fun h j => h.mono fun n hn i => hn i j⟩
  by_cases hq : ∀ j ∉ s, q j
  · have hs : ∀ᶠ n in uf.f, ∀ j ∈ s, ∀ i, p j n i := by
      rw [eventually_all_finset]; exact fun j _ => h j
    filter_upwards [he,hs] with n he hs i j
    by_cases e : j ∈ s
    · exact hs j e i
    · exact (he i j e).mpr (hq j e)
  · push Not at hq
    obtain ⟨j,hj,hq⟩ := hq
    filter_upwards [he,h j] with n he hn i
    exact (hq ((he i j hj).mp (hn i))).elim

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
