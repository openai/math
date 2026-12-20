module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Test

/-!
# Partial matching comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

section
variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y : Type} [Finite X] [Finite Y]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {U : Y → K}

lemma sc_submatch (hv : V.Separates) (hw : W.Separates) (hs : V.Score s) (ht : W.Score t)
    {Z : Type} (x : Z → X) (y : Z → Y)
    (rel : ∀ a i j, V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
    (cost : ∀ i, T (x i) ≠ 0 → s (x i) ≤ t (y i))
    (get : ∀ i, T (x i) = U (y i))
    (cover : ∀ i, T i ≠ 0 → i ∈ Set.range x)
    (box : ∀ j, U j ≠ 0 → (∀ a, ∃ z, W.rel a j (y z)) → j ∈ Set.range y) :
    P.score V s T ≤ P.score W t U := by
  let B := {j | ∀ a, ∃ z, W.rel a j (y z)}
  have hB : Box W B := by
    intro j h a
    obtain ⟨k, hk, r⟩ := h a
    obtain ⟨z, hz⟩ := hk a
    exact ⟨z, W.trans r hz⟩
  have rel' : V.comap x ≤ W.comap y := fun _ _ _ r => (rel ..).mpr r
  obtain ⟨w, hw', e⟩ := (hs.comap x le_rfl).extend y rel'
  have cover' (j) (hj : B.indicator U j ≠ 0) : j ∈ Set.range y := by
    by_cases h : j ∈ B
    · rw [Set.indicator_of_mem h] at hj
      exact box _ hj h
    · exact (hj (Set.indicator_of_notMem h U)).elim
  have get' (i) : T (x i) = B.indicator U (y i) :=
    (get i).trans (Set.indicator_of_mem (show y i ∈ B from fun _ => ⟨i, W.refl ..⟩) U).symm
  rw [P.sc_match_sep hv hw x y rel cover cover' (fun i => (congrFun e i).symm) get']
  refine (P.sc_order hw' ht _ ?_).trans (P.sc_box hB _ _)
  intro j hj
  obtain ⟨i, rfl⟩ := cover' _ hj
  exact (congrFun e i).trans_le (cost i ((get' i).trans_ne hj))

end Price
end

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

open Ctx

namespace Gets

lemma k_piece1 (hg : g.In s) (hh : h.In s)
    {Z : Type} (x : Z → g.X) (y : Z → h.X)
    (rel : ∀ t i j, g.view.rel t (x i) (x j) ↔ h.view.rel t (y i) (y j))
    (cost : ∀ j i, g.T j (x i) ≠ 0 → g.s (x i) ≤ h.s (y i) + c)
    (get : ∀ j i, g.T j (x i) = h.T j (y i))
    (cover : ∀ j i, g.T j i ≠ 0 → i ∈ Set.range x)
    (box : ∀ j i, h.T j i ≠ 0 → (∀ t, ∃ z, h.view.rel t i (y z)) → i ∈ Set.range y) :
    Gets C r s c g h := by
  refine ⟨hg, hh, ?_⟩
  intro P X _ V u hv hu A B t ht a
  replace hg := hg.mono ht
  replace hh := hh.mono ht
  rw [test_eq, test_eq]
  refine P.sc_submatch (Ctx.sep hv hg _) (Ctx.sep hv hh _)
    (hwgt hu hg ..) (hwgt hu hh ..)
    (fun i : X × Option Z => (i.1, i.2.map x)) (fun i => (i.1, i.2.map y)) ?_ ?_ ?_ ?_ ?_
  · rintro b ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;> simp [vw, opt_rel, opRel, rel]
  · rintro ⟨_, _ | z⟩ ne
    · exact le_refl _
    obtain ⟨j, hj⟩ := arr_some_ne ne
    simp [wgt]
    linarith [cost j z hj]
  · rintro ⟨_, _ | _⟩
    · rfl
    · simp [arr, get]
  · rintro ⟨_, _ | i⟩ ne
    · exact ⟨(_, none), rfl⟩
    obtain ⟨j, hj⟩ := arr_some_ne ne
    obtain ⟨z, rfl⟩ := cover j i hj
    exact ⟨(_, some z), rfl⟩
  · rintro ⟨_, _ | i⟩ ne k
    · exact ⟨(_, none), rfl⟩
    obtain ⟨j, hj⟩ := arr_some_ne ne
    have coord (b) (hb : b ∈ live t) : ∃ z, h.view.rel b i (y z) := by
      obtain ⟨⟨_, _ | z⟩, -, e⟩ := k (cloud r b)
      · exact False.elim (opt_rel.mp (e b rfl) hb)
      · exact ⟨z, opt_rel.mp (e b rfl) hb⟩
    have hull (b) : ∃ z, h.view.rel b i (y z) := by
      by_cases hb : b ∈ live t
      · exact coord _ hb
      obtain ⟨z, -⟩ := coord _ (zero_live _)
      exact ⟨z, by_contra fun he => hb (hh ⟨_, _, he⟩)⟩
    obtain ⟨z, rfl⟩ := box j i hj hull
    exact ⟨(_, some z), rfl⟩

lemma k_zero (hg : g.In s) (hh : h.In s) (he : g.T = 0) (c) :
    Gets C r s c g h :=
  k_piece1 hg hh Empty.elim Empty.elim (by simp) (by simp) (by simp)
    (by simp [he]) (by simp)

lemma k_iso (hg : g.In s) {e} (he : Iso g h e) : Gets C r s 0 g h :=
  k_piece1 hg (hg.iso he) id e he.rel (by simp [he.s]) he.tensor
    (fun _ i _ => ⟨i, rfl⟩) (fun _ i _ _ => e.surjective i)

lemma k_restrict (hg : g.In s) {Z : Type} [Finite Z] (f : Z ↪ g.X)
    (hf : Box g.view (Set.range f)) :
    Gets C r s 0 (g.restrict f) g := by
  have j : (g.restrict f).In s := by rintro a ⟨x, y, k⟩; exact hg ⟨f x, f y, k⟩
  refine k_piece1 j hg id f (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => le_of_eq (add_zero _).symm) (fun _ _ => rfl)
    (fun _ i _ => ⟨i, rfl⟩) (fun _ i _ b => hf i fun a => ?_)
  obtain ⟨z, hz⟩ := b a
  exact ⟨_, ⟨z, rfl⟩, hz⟩

lemma k_rescore (hg : g.In s) {w} (hw : g.view.Score w)
    (hc : ∀ i x, g.T i x ≠ 0 → w x ≤ g.s x + c) :
    Gets C r s c (g.rescore w hw) g :=
  k_piece1 (g := g.rescore w hw) hg hg id id (fun _ _ _ => Iff.rfl) hc (fun _ _ => rfl)
    (fun _ i _ => ⟨i, rfl⟩) (fun _ i _ _ => ⟨i, rfl⟩)

lemma k_face (hg : g.In s) {w} (hw : g.view.Score w)
    (hn : ∀ i x, g.T i x ≠ 0 → 0 ≤ w x)
    {U : Matrix R g.X K} (ht : ∀ i x, U i x = if w x = 0 then g.T i x else 0) :
    Gets C r s 0 (g.set U) g := by
  refine ⟨hg, hg, ?_⟩
  intro P X _ V u hv hu A B t hst a
  replace hg := hg.mono hst
  rw [test_eq, test_eq, sub_zero]
  have k : (vw r t V g).Score (fun i => i.2.elim 0 w) :=
    ((opt_score hg hw).map _).comap Prod.snd fun _ _ _ e => e.2
  refine P.sc_face (U := arr A B (g.set U)) (T := arr A B g) (hwgt hu hg ..) k ?_ ?_
  · rintro ⟨_, _ | x⟩ ne
    · exact le_refl _
    obtain ⟨j, hj⟩ := arr_some_ne ne
    exact hn j x hj
  · rintro ⟨_, _ | x⟩
    · exact (ite_eq_left rfl).symm
    · by_cases hx : w x = 0 <;> simp [arr, set, ht, hx]

lemma k_fwd (hg : g.In s) (hh : h.In s) (e : g.X → h.X)
    (rel : ∀ a i j, g.view.rel a i j ↔ h.view.rel a (e i) (e j))
    (eqw : ∀ i, g.s i = h.s (e i))
    (get : ∀ j i, g.T j i = h.T j (e i))
    (cover : ∀ j i, h.T j i ≠ 0 → ∃ x, e x = i) :
    Gets C r s 0 g h :=
  k_piece1 hg hh id e rel (by simp [eqw]) get
    (fun _ i _ => ⟨i, rfl⟩) (fun j i h _ => cover j i h)

lemma k_rev (hg : g.In s) (hh : h.In s) (e : h.X → g.X)
    (rel : ∀ a i j, g.view.rel a (e i) (e j) ↔ h.view.rel a i j)
    (eqw : ∀ i, g.s (e i) = h.s i)
    (get : ∀ j i, g.T j (e i) = h.T j i)
    (cover : ∀ j i, g.T j i ≠ 0 → ∃ x, e x = i) :
    Gets C r s 0 g h :=
  k_piece1 hg hh e id rel (by simp [eqw]) get cover (fun _ i _ _ => ⟨i, rfl⟩)

lemma k_recog (p : Gets C r s c g h) {g' h' : Gen K R}
    (e : g'.X ≃ g.X) (f : h'.X ≃ h.X) (he : Iso g' g e) (hf : Iso h' h f) :
    Gets C r s c g' h' :=
  ((k_iso (p.outIn.iso he.symm) he).k_then p).k_through (k_iso p.inIn hf.symm)

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
