module

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Net.ChimeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Net.SpringAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Printing
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Crop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.MotionAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Build

/-!
# Bringing into focus
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
open scoped Classical

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

open Net BSD.P3.Radial Function.Embedding

universe u v

section

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} [Length.Complete C]
variable {D : Type*} [Category* D] [Abelian D] [Length D] {Y : D}
variable {B : Type*} [Category* B] [Abelian B] [Length B] {Z : B}

variable {G : Grid (End X)} {W : Weft G} {p : Nat.Primes} {mode : Option (Phase p)}
variable {E : Type} [Fintype E] {L : Layout G E} {k : G.Kind}
variable {ρ : L.palette →+* End Y} {N : Net (E ⊕ Bool) Y}

/-- Choice of default chart type, with mode data. -/
def Good (W : Weft G) (k : G.Kind) (p : Nat.Primes) : Option (Phase p) → Prop
  | none => ∃ tune : Tuning p W, tune.chart 0 = k
  | some q => W.TransitiveAt p q

omit [Length C] [Length.Complete C] in
lemma exists_good (ne : Nonempty G.Kind) (h : W.Seek p mode) : ∃ k, Good W k p mode := by
  cases mode with
  | none =>
    obtain ⟨t⟩ := h
    exact ⟨_, t, rfl⟩
  | some _ => exact ⟨ne.some, h⟩

lemma Print.compat
    {k' : G.Kind} {N' : Net (E ⊕ Bool) Y}
    (h : Print W L ρ k N) (h' : Print W L ρ k' N')
    (a : Edge (E ⊕ Bool)) (d : ℝ)
    (hm : ∀ n, Matched W ((L.frame k n).along a.emb) ((L.frame k' n).along a.emb) d) :
    Mesh.Compatible a N N' d := by
  obtain ⟨pos, wr, cut⟩ := h.matching h' a d hm
  exact ⟨pos, cut (ax false), cut total, wr⟩

lemma Print.chimes
    (tune : Tuning p W) (h : Print W L ρ (tune.chart 0) N)
    (f : Fin 4 ↪ E) (hf : ∀ i, L.kind (f i) = tune.chart 0) :
    N.Chimes (f.trans inl) := by
  let f' := f.trans L.early.axis
  have along (n) : (L.frame (tune.chart 0) n).along (f.trans inl) = uniform f' (tune.chart 0) := by
    exact congrArg (fun k => Grid.Frame.mk f' k) (funext hf)
  exact Net.chimes_of_calibration (tune.calibration f') _ along _ h.wr h.cut
    (L.extra_spread ρ _ _ _ along)

/-- In the mesh, see all motions. -/
lemma Print.thin [Length.Complete D]
    (M : Mesh Y Z E) (h : Print W L ρ k N)
    (ind : Mesh.Independent (L.base.map ρ) (L.rear.map ρ))
    (f : Fin 4 ↪ E) (hf : ∀ i, L.kind (f i) = k)
    (hy : 0 < len Y) (hk : ((p : ℕ) : End Z) = 0)
    (good : Good W k p mode) :
    ∃ q : Phase p, (M.gr N).ThinAt p q ∧ (mode ≠ none → mode = some q) := by
  have card : 4 ≤ Fintype.card E := by simpa using Fintype.card_le_of_injective f f.injective
  have hz : 0 < len Z := M.len_eq.symm ▸ hy
  have pass := M.passage N ⟨_, _, ind, fun t => (h.left t).imp (fun _ => And.symm),
    fun t => (h.right t).imp (fun _ => And.symm)⟩
  cases mode with
  | some q =>
    refine ⟨q, Net.viaTrans hz hk card (M.graded N) pass q ?_, fun _ => rfl⟩
    exact fun r hr hq => M.transitive _ _ (h.transitive (good _ hr hq))
  | none =>
    suffices ∃ q : Phase p, (M.gr N).ThinAt p q from
      this.imp fun _ ht => ⟨ht, fun he => (he rfl).elim⟩
    obtain ⟨tune, rfl⟩ := good
    refine Net.viaCoin hz hk card (M.graded N) pass ?_ ?_
    · -- calibration forces coincidence
      obtain ⟨e, r, s, coin⟩ := Net.coin_of_chimes (h.chimes tune f hf)
        hy M.len_eq (M.c_eq N) (M.graded N) (fun t s => M.box N t s s)
      exact ⟨e.map f, r, s, coin⟩

    · -- variants for rescaling ticks
      intro j
      obtain ⟨N', h'⟩ := L.exists_print W ρ (tune.chart j)
      refine ⟨M.gr N', M.graded _, fun e r s => ?_, fun r s => ?_⟩
      · have compat := h.compat h' (early e) 1 (fun _ => by
          rw [early, Edge.emb_map]
          exact Matched.refl W (L.early.along e.emb))
        simpa only [one_mul] using M.click _ _ _ _ compat r s
      · refine M.click _ _ _ _ (h.compat h' late _ (fun n => ?_)) r s
        rw [show (late (E := E)).emb = inr by ext (_|_) <;> rfl]
        exact Matched.tuned tune j (L.extra n)

/-! ## The objective -/

def Layout.challenge (L : Layout G E) (W : Weft G) (k : G.Kind) :
    Aim (E ⊕ Bool) → Mesh.Challenge L.palette
  | .low t s => .low (Matrix.of (fun i j : s => L.ink W k t i j))
  | .high t m => .high (L.ink W k t m m)

variable {I : Type} [Fintype I]

lemma Layout.challenge_in (L : Layout G E) (W : Weft G) (k : G.Kind)
    (e : I ↪ E) (a : Aim I) :
    (L.challenge W k (expand (e.trans inl) a)).In L.base := by
  cases a <;> simp only [expand, ← Term.onAxes_onAxes]
  · exact fun _ _ => L.ink_base ..
  · exact L.ink_base ..

lemma score_eq
    (h : ∀ t i j, ρ (L.ink W k t i j) = (N.eval t).entry i j)
    (a : Aim (E ⊕ Bool)) :
    Mesh.score (L.challenge W k a) ρ = a.score N := by
  cases a with
  | low t s =>
    have e : (Matrix.of (fun i j : s => L.ink W k t i j)).map ρ = (N.eval t).box s s :=
      Matrix.ext fun _ _ => h ..
    simp only [Layout.challenge, Mesh.score, Mesh.raw, Aim.score, e, LM.boxRank, neg_div]
  | high t m =>
    simp only [Layout.challenge, Mesh.score, Mesh.raw, Aim.score, h]

lemma improve (M : Mesh Y Z E) (hy : 0 < len Y) (N : Net (E ⊕ Bool) Y)
    (a : Aim (E ⊕ Bool)) :
    a.score N ≤ a.score (M.gr N) := by
  cases a <;> simp only [Aim.score, M.len_eq]
  · exact neg_le_neg (div_le_div_of_nonneg_right (M.box ..) hy.le)
  · exact div_le_div_of_nonneg_right (M.stable ..) hy.le

lemma keep (M : Mesh Y Z E) (N : Net (E ⊕ Bool) Y)
    (t : Term (E ⊕ Bool)) (m) (h : IsUnit ((N.eval t).entry m m)) :
    IsUnit (((M.gr N).eval t).entry m m) := by
  rw [← stableRank_eq_len_iff] at h ⊢
  refine le_antisymm (stableRank_le_len _) ?_
  rw [M.len_eq, ← h]
  exact M.stable ..

/-! ## Conclusion -/

lemma actual (F : G.Frame I)
    (e : I ↪ E ⊕ Bool) (F' : G.Frame (E ⊕ Bool)) (along : F'.along e = F) :
    Observes e (W.net F) (W.net F') := by
  intro t
  rw [W.eval_onAxes, along]
  exact (LM.block_onAxes_same ..).symm

omit [Length C] [Length.Complete C] [Length D] [Fintype E] in
lemma print_killed (ρ : L.palette →+* End Y) (hk : ((p : ℕ) : End X) = 0) :
    ((p : ℕ) : End Y) = 0 := by
  have h : ((p : ℕ) : L.palette) = 0 :=
    L.read_inj fun n => by rw [map_natCast, map_zero, hk]
  rw [← map_natCast ρ, h, map_zero]

end

public theorem focus
    {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
    {X : C} {G : Grid (End X)} (W : Weft G) {p : Nat.Primes} {mode : Option (Phase p)}
    (hX : 0 < len X) (hk : ((p : ℕ) : End X) = 0) (ne : Nonempty G.Kind)
    (hs : W.Seek p mode) {I : Type} [Fintype I] (F : G.Frame I) (a : Aim I) :
    ∃ (D : Type (max u v 1)) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D)
      (Y : D) (N : Net I Y) (q : Phase p),
      Focus p (W.net F) N q ∧ (mode ≠ none → mode = some q) ∧
        a.score (W.net F) ≤ a.score N := by
  obtain ⟨k, good⟩ := exists_good ne hs
  let E := I ⊕ Fin 4
  obtain ⟨L, along, cal⟩ := Layout.exists_extend F (fun _ : Fin 4 => k)
  let e : I ↪ E ⊕ Bool := inl.trans inl
  let F' := L.frame k 0
  have obs : Observes e (W.net F) (W.net F') := actual F e F' along
  let b := expand e a

  -- Optimize.
  obtain ⟨D, _, _, _, _, Y, ρ, hy, score, units, ind⟩ :=
    Mesh.optimize (L.read 0) hX L.base L.rear L.shift (fun _ h => h)
      (fun _ _ h => h _ ⟨_, rfl⟩)
      (L.challenge W k b) (L.challenge_in W k inl a)
  obtain ⟨N, h⟩ := L.exists_print W ρ k
  rw [score_eq (L.read_ink W k 0), score_eq h.ink] at score

  -- Grade.
  obtain ⟨B, _, _, _, _, Z, ⟨M⟩⟩ := Mesh.exists Y E
  have hk' := M.killed _ (print_killed ρ hk)

  obtain ⟨q, thin, phase⟩ := h.thin M ind inr cal hy hk' good

  -- Crop.
  let N' := crop e (M.gr N)
  have obs' := observes_crop e (M.gr N)
  have better : a.score (W.net F) ≤ a.score N' := by
    rw [obs.score, obs'.score]
    exact score.trans (improve M hy N b)

  refine ⟨B, _, _, _, Z, N', q,
    ⟨?_, ?_, by rwa [M.len_eq], hk', crop_graded _ _ (M.graded N), ?_⟩, phase, better⟩
  · rw [crop_c, M.c_eq, h.c_eq, ← along]
    rfl
  · intro t m
    rw [obs.entry, obs'.entry, ← L.read_ink]
    intro u
    apply keep
    rw [← h.ink]
    refine units _ ?_ u
    rw [show e = inl.trans inl from rfl, ← Term.onAxes_onAxes]
    exact L.ink_base ..
  · intro r hr hq
    obtain ⟨tr, ht⟩ := thin r hr hq
    exact ⟨cropTr e _ tr, fun a => cropTr_thin _ _ tr a (ht _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus
