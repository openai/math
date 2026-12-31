module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.SmallKernel
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Screen ledger

Extracting a small kernel simultaneously across cells. Masks in one
finite family will be queried; signed versions follow by linearity.
Each definite coordinate of a reading is dominated by the cash reading
of some window. Requested masks decide the window. Thus one gets linear
factors for that coordinate simultaneously for all requested masks.
To estimate the joint kernel of these factors we do not need their
coherence. It suffices that in each of some fixed static cells the
definite coordinates strictly inside already have high rank.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C]
    {M : Type}

private lemma cod_gap {X Y : C} (f : Mor X Y) (U : Sb Y) :
    len C (f.pull U).quot = gap f.range U := by
  rw [← f.push_top, Mor.gap_gc, gap, top_inf_eq, Sb.rk_top, Sb.rk_eq]
  exact eq_sub_of_add_eq' ((len C).sb_add_quot _)

private lemma growth {X Y : C} (s : Finset M) (b : M → Mor X Y)
    (μ : M → ℝ) (U : Sb Y)
    (h : ∀ a ∈ s, ∀ t : Finset M, t ⊆ s → a ∉ t →
      μ a ≤ len C ((b a).pull (U ⊔ t.sup (fun i => (b i).range))).quot) :
    (∑ a ∈ s, μ a) + rk U ≤ len C Y := by
  classical
  let r i := (b i).range
  have g (t : Finset M) (ht : t ⊆ s) :
      (∑ a ∈ t, μ a) + rk U ≤ rk (U ⊔ t.sup r) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      obtain ⟨m,sub⟩ := Finset.insert_subset_iff.mp ht
      have cost := h a m t sub ha
      rw [cod_gap, gap] at cost
      change μ a ≤ rk (r a) - rk (r a ⊓ (U ⊔ t.sup r)) at cost
      rw [Finset.sum_insert ha, Finset.sup_insert, sup_left_comm]
      linarith [ih sub, rk_sup_add_rk_inf (r a) (U ⊔ t.sup r)]
  exact (g _ le_rfl).trans ((rk_mono le_top).trans_eq (Sb.rk_top Y))

variable [Lattice M] [OrderBot M]

def Decided (window : Option M) (m : M) (yes : Bool) : Prop :=
  match window with
  | none => yes = false
  | some w => if yes then w ≤ m else Disjoint w m

variable {X Y Z : C}

def Dominates (b : M → Mor X Y) (window : Option M) (f : Mor X Z) : Prop :=
  ∀ w, window = some w → (b w).ker ≤ f.ker

omit [Measured C] in
private lemma factor (hs : Splits C) (b : M → Mor X Y)
    (bot : b ⊥ = 0)
    (res : ∀ w, ∃ t, ∀ m, b m ≫ₐ t = b (m ⊓ w))
    (win : Option M) (f : Mor X Z) (dom : Dominates b win f) :
    ∃ u, ∀ m p, Decided win m p → b m ≫ₐ u = if p then f else 0 := by
  cases win with
  | none =>
    exact ⟨0,fun m p h => by change p = false at h; simp [h]⟩
  | some w =>
    obtain ⟨g,e⟩ := hs.desc (dom w rfl)
    obtain ⟨t,h⟩ := res w
    refine ⟨t ≫ₐ g, fun m p hp => ?_⟩
    rw [← Mor.seq_assoc, h]
    cases p with
    | true => rw [inf_of_le_right (show w ≤ m from hp), e]; rfl
    | false => rw [(show Disjoint w m from hp).symm.eq_bot, bot, Mor.zero_seq]; rfl

theorem screen {J : Type} {N : J → C}
    (hs : Splits C) (b : M → Mor X Y)
    (bot : b ⊥ = 0)
    (res : ∀ w, ∃ t, ∀ m, b m ≫ₐ t = b (m ⊓ w))
    (win : J → Option M) (f : ∀ j, Mor X (N j))
    (dom : ∀ j, Dominates b (win j) (f j))
    (s : Finset M) (disj : (s : Set M).Pairwise Disjoint)
    (μ : M → ℝ) (ε : ℝ) (budget : len C Y ≤ ∑ a ∈ s, μ a + ε)
    (row : ∀ a ∈ s, ∀ k : Sb X,
      (∀ j w, win j = some w → w ≤ a → k ≤ (f j).ker) → μ a ≤ len C k.quot) :
    ∃ u : ∀ j, Mor Y (N j),
      (∀ U : Sb Y, (∀ j, U ≤ (u j).ker) → len C U.obj ≤ ε) ∧
      ∀ m j p, Decided (win j) m p → b m ≫ₐ u j = if p then f j else 0 := by
  choose u h using fun j => factor hs b bot res (win j) _ (dom j)
  refine ⟨u,fun U hU => ?_,fun m j p => h j m p⟩
  change rk U ≤ ε
  suffices (∑ a ∈ s, μ a) + rk U ≤ len C Y from by linarith
  refine growth s b μ U fun a ma t sub miss => row a ma _ fun j w e wa => ?_
  have here : b a ≫ₐ u j = f j := h j a true (by rw [e]; exact wa)
  rw [← here, Mor.ker_seq]
  refine Mor.pull_mono _ (sup_le (hU j) (Finset.sup_le fun a' ha' => ?_))
  have ne : a ≠ a' := fun e => miss (e.symm ▸ ha')
  have hd := disj ma (sub ha') ne
  apply Mor.range_le_ker_iff.mpr
  exact h j a' false (by rw [e]; exact hd.mono_left wa)

/-- Static preparation against collar error. Each static cell comes with
a glb test and enough combined codimension. Choose finitely many tests.
Any lower bound for these tests (modulo an object of small codimension)
has enough codimension still. -/
private theorem glb_test [LengthComplete C] {I : Type}
    (k : Sb X) (F : I → Sb X)
    (glb : ∀ t, (∀ i, t ≤ F i) → t ≤ k)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ s : Finset I, ∀ t w : Sb X, len C w.quot ≤ δ →
      (∀ i ∈ s, t ⊓ w ≤ F i) → len C k.quot - 2*δ ≤ len C t.quot := by
  classical
  let a (s : Finset I) := s.inf F
  let : InfConvergenceClass (Sb X) := RankMetric.infConvergenceClass _
  have g := (continuous_rk.tendsto _).comp
    (tendsto_atTop_iInf (show Antitone a from fun _ _ h => Finset.inf_mono h))
  have le : (⨅ s, a s) ≤ k := glb _ fun i => iInf_le_of_le ({i} : Finset I) (by simp [a])
  obtain ⟨s,h⟩ := (g.eventually_lt_const ((rk_mono le).trans_lt
    (lt_add_of_pos_right (rk k) pos))).exists
  change rk (a s) < rk k + δ at h
  refine ⟨s,fun t w hw lower => ?_⟩
  have m := rk_mono (show t ⊓ w ≤ a s from Finset.le_inf lower)
  have c (t : Sb X) : rk t + len C t.quot = len C X := (len C).sb_add_quot t
  have mx := (rk_mono (le_top (a := t ⊔ w))).trans_eq (Sb.rk_top X)
  linarith [c k, c w, c t, rk_sup_add_rk_inf t w]

omit [Lattice M] [OrderBot M] in
theorem prepare [LengthComplete C] (s : Finset M) {I : M → Type}
    (k : M → Sb X) (F : ∀ a, I a → Sb X)
    (glb : ∀ a ∈ s, ∀ t, (∀ i, t ≤ F a i) → t ≤ k a)
    (lenY ε : ℝ) (εpos : 0 < ε)
    (budget : lenY ≤ (∑ a ∈ s, len C (k a).quot) + ε/2) :
    ∃ (δ : ℝ) (μ : M → ℝ) (l : ∀ a, Finset (I a)),
      0 < δ ∧ lenY ≤ (∑ a ∈ s, μ a) + ε ∧
      ∀ a ∈ s, ∀ t w : Sb X, len C w.quot ≤ δ →
        (∀ i ∈ l a, t ⊓ w ≤ F a i) → μ a ≤ len C t.quot := by
  let δ := (ε / 4) / (s.card + 1)
  have pos : 0 < δ := by unfold δ; positivity
  have e : δ * (s.card + 1) = ε/4 := div_mul_cancel₀ _ (by positivity)
  choose! l h using fun a ha => glb_test (k a) (F a) (glb a ha) pos
  refine ⟨δ,fun a => len C (k a).quot - 2*δ,l,pos,?_,h⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
