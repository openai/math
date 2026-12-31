module

public import OAI.Geometry.PlaneColoring.Pipes.Frame.Cover

/-! # Transforming sectors and samples -/

@[expose] public section

noncomputable section

open Filter _root_.Topology
open scoped Classical

namespace OAI.Geometry.PlaneColoring.Pipes

variable {H : Cover}

namespace Frame

lemma exists_consecutive (f : Frame) (P : ℤ → ℤ → Prop) :
    (∃ i, P (f.sgn i) (f.sgn (i+1))) ↔
      if f.rev then (∃ i, P (i+1) i) else (∃ i, P i (i+1)) := by
  cases h : f.rev
  · simp [sgn,h]
  simp only [sgn,h,↓reduceIte]
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨-(i+1), ?_⟩
  · rwa [show -(i+1)+1 = -i by omega]
  · rwa [neg_neg, show -(-(i+1)+1) = i by omega]

/-- Transform sectors, with either traversal starting at the same color (index zero). -/
def sectors (f : Frame) {x y : ℂ} (S : H.Sectors x) (e : f.pt x = y) :
    (f.cover H).Sectors y where
  n := S.n
  n_eq := by simpa [← e] using S.n_eq
  crown := by simpa [← e] using S.crown
  color i := f.perm (S.color (f.sgn i))
  eq_iff := by
    cases h : f.rev <;> simp [S.eq_iff, sgn, h, Int.neg_modEq_neg]

  mem_iff := by
    intro a
    obtain ⟨a,rfl⟩ := f.perm.surjective a
    rw [f.sgn_surj.exists]
    simp [← e, S.mem_iff]
  edge_iff := by
    intro a b
    obtain ⟨a,rfl⟩ := f.perm.surjective a
    obtain ⟨b,rfl⟩ := f.perm.surjective b
    simp only [← e, cover_Edge, ← pal_pair_colors, pal_inj]
    rw [exists_consecutive f (fun i j => ({a,b} : Palette) = {S.color i, S.color j})]
    split
    · simpa [Finset.pair_comm] using (S.edge_iff (a := a) (b := b))
    · exact S.edge_iff
  angle i := if f.rev then -S.angle (-i+1) else S.angle i
  ang_mono := by
    cases f.rev
    · exact S.ang_mono
    · intro i j ij
      exact neg_lt_neg (S.ang_mono (show -j+1 < -i+1 by omega))
  short i := by
    split
    · rw [show -(i+1)+1 = -i by omega]; linarith [S.short (-i)]
    · exact S.short i
  per i := by
    split
    · have h := S.per (-(i+S.n)+1)
      rw [show -(i+S.n)+1+S.n = -i+1 by omega] at h
      linarith
    · exact S.per i
  inHull i t ht := by
    obtain ⟨t,rfl⟩ := f.sgn_surj t
    subst y
    apply f.to_cover_ThroughHull
    apply S.inHull
    cases h : f.rev
    · simpa [sgn,h] using ht
    · simp only [sgn,h,↓reduceIte, show -(i+1)+1 = -i by omega, Set.mem_Icc,neg_le_neg_iff] at *
      exact ht.symm

end Frame

open Pipes.Frame

private lemma reading_back (f : Frame) (H : Cover) (x : ℂ) (t : ℝ) (p : Palette) :
    (f.cover H).Reading x t (f.pal p) ↔ H.Reading (f.pt x) (f.sgn t) p := by
  rw [← f.cover_Reading H, pt_pt, sgn_sgn]

def Sample.turn (f : Frame) (s : Sample H) : Sample (f.cover H) where
  letter x a b := f.pal (s.letter (f.pt x) (f.sgn a) (f.side b))
  sync a b X := by
    let X' := X.image fun xk => (f.pt xk.1, f.sgn xk.2)
    refine (s.sync (f.sgn a) (f.side b) X').mono ?_
    intro e he x k hx
    rw [reading_back, sgn_add, sgn_add, sgn_add]
    have he' := he (f.pt x) (f.sgn k) (Finset.mem_image_of_mem _ hx)
    cases b <;> cases h : f.rev <;> simpa [sgn,side,h] using he'
  interp X a b ab := by
    let X' := X.image f.pt
    cases h : f.rev
    · refine Relation.TransGen.mono ?_ _ _ (s.interp X' ab)
      intro u v huv
      refine ⟨huv.1, fun x hx k => ?_⟩
      simpa [sgn,side,h] using huv.2 (f.pt x) (Finset.mem_image_of_mem _ hx) k

    · rw [← neg_neg a, ← neg_neg b]
      refine Relation.TransGen.lift Neg.neg ?_ _ _
        (Relation.transGen_swap.mpr (s.interp X' (neg_lt_neg ab)))
      intro u v huv
      refine ⟨neg_lt_neg huv.1, fun x hx k => ?_⟩
      simpa [sgn,side,h,add_comm] using
        (huv.2 (f.pt x) (Finset.mem_image_of_mem _ hx) (-k)).symm

namespace Score

variable (f : Frame) (s : Score H)

lemma crown_back {f : Frame} {x : ℂ} (h : (f.cover H).Crown x) : H.Crown (f.pt x) := by
  rwa [← f.cover_Crown, pt_pt]

def turn : Score (f.cover H) where
  toSample := s.toSample.turn f
  sectors x hx := f.sectors (s.sectors _ (crown_back hx)) (f.pt_pt x)

@[simp] lemma turn_letter (x : ℂ) (a : Ang) (b : Bool) :
    (s.turn f).letter (f.pt x) (f.sgn a) (f.side b) = f.pal (s.letter x a b) := by
  simp [turn,Sample.turn]

lemma turn_color {x : ℂ} (hx : (f.cover H).Crown (f.pt x)) (i : ℤ) :
    ((s.turn f).sectors _ hx).color i =
      f.perm ((s.sectors x ((f.cover_Crown ..).mp hx)).color (f.sgn i)) := by
  change f.perm ((s.sectors _ (crown_back hx)).color (f.sgn i)) = _
  have he {x y : ℂ} (hx : H.Crown x) (hy : H.Crown y) (e : x = y) :
      (s.sectors x hx).color = (s.sectors y hy).color := by cases e; rfl
  rw [he _ ((f.cover_Crown ..).mp hx) (pt_pt ..)]

end Score

end OAI.Geometry.PlaneColoring.Pipes
