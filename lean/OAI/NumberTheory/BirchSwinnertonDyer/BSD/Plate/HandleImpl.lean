module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Head
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair

/-!
# The handle projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory


open Common TruncPath Sing
open scoped Common.Analytic

namespace Bar.Reader

lemma Ends.head_eval {A X : TopCat.{0}} {S : Reader A X} {x : X}
    (s : S.Ends x x) {d : ℕ} (h : 1 ≤ d) (p) (u : Betti X ℚ) :
    s.pair 1 ℚ ((S.chord s.eq).B ℚ u) (trunc h p - aug p • 1) =
      note x h u p := by
  induction p with
  | cls q =>
    rw [trunc_cls, aug_cls, one_smul, map_sub, pair_cls, pair_one,
      evArc_chord, note_cls]
  | zero => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_smul, add_sub_add_comm, map_add, hp, hq, map_add]
  | smul r p hp =>
    rw [map_smul, map_smul, smul_assoc, ← smul_sub, map_smul, hp, map_smul]

end Bar.Reader

namespace QP
open Bar.Reader

variable {k V : Type} [Field k]
variable (X : QP k) [X.Linked]

theorem impl_path_head (b : V → k →+* Qbar) {d : ℕ} (x : X.Seat) (h : 1 ≤ d) :
    (X.path b d x x).Pair (X.cordN b 1) (Cord.unit _)
      (fun v => head (x.tip (arch (b v))) h) := by
  have dec := (X.path_trunc b d x x h).sub
    ((X.path_one b 1 x).hom.comp (X.path_aug b d x x))
  let S := std x x
  have inc := ((S.chord rfl).cord_B b).comp ((Dia.of X).cord_incl b 1)
  apply ((X.path_std b 1 x x).flip.compl₁₂ dec inc).congr_apply
  intro v p u
  let e := arch (b v)
  change (S.ends e).pair 1 ℚ (((S.chord rfl).pt e).B ℚ u.val)
    (trunc h p - aug p • 1) = _
  have he : (S.chord rfl).pt e = (S.pt e).chord rfl :=
    S.map_chord rfl _ (preserves_ptFunctor e)
  rw [he]
  exact (S.ends e).head_eval h p u.val

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
