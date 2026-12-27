module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSize

/-!
# Cutoff comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P3.Odd SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

lemma chordX_writes {x y : Wrd Unit} {M} (h : S.Rings x y M) :
    S.Writes (WKey.InArch ∅) (ps := []) (S.chord x y M [])
      (fun _ => M.castInt ℤ_[p]) := by
  have ha : (WAtom.coeff x y M).op.Heard S [] := ⟨h, by simp⟩
  exact ha.writes _ (by simp)

variable (P : Primary)

variable {a a' : ℝ}

lemma rings_cutoff (ha : 0 < a) (h : a ≤ a') :
    S.Rings (singleW P a) (singleW P a') (Coeff.Hom.matrix (𝟙 P.obj)) :=
  (WOp.cutoff_avail (a := .plus P) (c := Real.log a) (d := Real.log a') ()
    (Real.log_le_log ha h)).ready S

end BSD.P4.Sense

namespace BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P3 P3.Odd P4

variable (R : Realization) [R.World]
    (x : ℝ) (P : Primary) {b : Backdrop} {a a' s t : ℝ}
    (p : Nat.Primes) (n : ℕ) (Q : Primary)

abbrev thread (f : P.obj ⟶ Q.obj) (b : Backdrop) (a a' s : ℝ) :=
  ((R.booth x p n).screenF (b.atDepth s)).map
    ((R.booth x p n).chordX (Sense.singleW P a) (Sense.singleW Q a') f.matrix)

abbrev strand (f : P.obj ⟶ Q.obj) (s t : ℝ) :=
  (R.eye p n).map (R.archInt x s t (m := P.obj.ι) (n := Q.obj.ι) f.matrix)

lemma write_thread (f : P.obj ⟶ Q.obj)
    (h : (R.booth x p n).Rings (Sense.singleW P a) (Sense.singleW Q a') f.matrix) :
    R.thread x P p n Q f b a a' s ≫ R.write x Q p n b a' s t =
      R.write x P p n b a s t ≫ R.strand x P p n Q f s t :=
  ((R.booth x p n).slide_chord (w := Sense.singleW P a) (x := Sense.singleW Q a')
    f h ((b.loads s).files t)).symm

lemma sheet_cutoff_core (ha : 0 < a) (h : a ≤ a') :
    R.sheet x P b a s t p n ≤ R.sheet x P b a' s t p n := by
  have e := R.write_thread (b := b) (s := s) (t := t) x P p n P (𝟙 P.obj)
    ((R.booth x p n).rings_cutoff P ha h)
  have id : R.strand x P p n P (𝟙 P.obj) s t = 𝟙 _ := by simp [strand]
  rw [id,Category.comp_id] at e
  rw [R.sheet_post,R.sheet_post,← e,Subobject.image_comp]
  exact Subobject.push_le_image ..

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
