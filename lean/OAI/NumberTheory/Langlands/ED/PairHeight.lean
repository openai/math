module

public import OAI.NumberTheory.Langlands.ED.PairPencil
public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # The vector of an equal-rank direct sum is the average -/

public section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac

section Box

variable {C G F : Ac} {P : BiAF C G F}

private lemma dist (P : BiAF C G F) {X Y X' Y' : C} {Z Z' : G}
    (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    Fits ((P.right Z).bipIso _ _) ((P.right Z').bipIso _ _)
      (P.map (bip.map f g) h) (bip.map (P.map f h) (P.map g h)) := by
  apply bip.ext_in <;> simp <;> simp [BiAF.right,← P.map_seq]

private lemma pair_fit {X X' Y Y' U U' V V' : F}
    {i : IsoA X X'} {j : IsoA Y Y'} {k : IsoA U U'} {l : IsoA V V'}
    {f : Mor X Y} {f' : Mor X' Y'} {g : Mor U V} {g' : Mor U' V'}
    (a : Fits i j f f') (b : Fits k l g g') :
    Fits (bip.iso i k) (bip.iso j l) (bip.map f g) (bip.map f' g') := by
  simp only [Fits,bip.iso,bip.map_seq_map,a.eq,b.eq]

lemma IsBox.direct [Division] {d e : Type} [Fintype d] [Fintype e]
    {T : Target F} {D : Set (Width d)} {E : Set (Width e)}
    {A B : Diagram d C} {H : Diagram e G} {X Y : Diagram (d ⊕ e) F}
    (x : IsBox T P D E A H X) (y : IsBox T P D E B H Y) (h : T.Effective) :
    IsBox T P D E (A.direct B) H (X.direct Y) := by
  let a := x.splitting
  let b := y.splitting
  refine ⟨x.pencil.direct y.pencil h, Splitting.build (fun W hw V hv =>
    (bip.iso (a.iso hw hv) (b.iso hw hv)).trans ((P.right (H V)).bipIso _ _).symm) ?_⟩
  intro W W' V V' u u' v v' f g
  exact (pair_fit (a.fits u u' v v' f g) (b.fits u u' v v' f g)).trans (dist _ _ _ _).symm

end Box

namespace Scalar.Horizontal
open ArithmeticIntersections

variable [Division] {d e : Type} [Fintype d] [Fintype e]
variable {R : Arith} {s : Scalar R}
variable {A B : Diagram d R.B} {C : Diagram e R.B}
variable (a : s.Horizontal A) (b : s.Horizontal B)
variable (hs : s.Valid)

private lemma rank_add (A B : Diagram d R.B) :
    brank (A.direct B 0) = brank (A 0) + brank (B 0) :=
  R.rank_bip (R.gen (A 0)) (R.gen (B 0))

include a b hs

lemma direct : s.Horizontal (A.direct B) :=
  ⟨a.pencil.direct b.pencil hs.effective, by rw [rank_add]; exact add_pos a.pos b.pos⟩

variable [PencilExtension.{0}]

lemma gram_direct (h : brank (A 0) = brank (B 0)) (x y : d → ℂ) :
    gram (A.direct B) x y = (gram A x y + gram B x y) / 2 := by
  have e : euler bdeg Set.univ (A.direct B) =
      euler bdeg Set.univ A + euler bdeg Set.univ B := by
    have u := a.family hs
    have v := b.family hs
    apply ((a.direct b hs).family hs).isDegree.eq_of_eval u.upper
      (.add u.isDegree.poly v.isDegree.poly)
    intro W hw
    rw [u.isDegree.eval hw,v.isDegree.eval hw,← Complex.ofReal_add]
    exact congrArg Complex.ofReal (R.deg_bip (R.obj (A W)) (R.obj (B W))).symm
  unfold gram
  rw [e,dxy_add,Pi.add_apply,rank_add,h, Complex.ofReal_add,← add_div,
    div_div, mul_two]

variable [Division.Laws]

lemma pair_direct (h : brank (A 0) = brank (B 0)) (c : s.Horizontal C)
    (x : d → ℂ) (y : e → ℂ) :
    s.pair (A.direct B) C x y = (s.pair A C x y + s.pair B C x y) / 2 := by
  have u := a.product_cross hs c
  have v := b.product_cross hs c
  rw [(a.direct b hs).pair_eq hs c (ED.IsBox.direct u v hs.effective),
    a.pair_eq hs c u, b.pair_eq hs c v]
  apply (a.product c u).gram_direct (b.product c v) hs
  rw [u.rank_zero,v.rank_zero,h]

variable [R.Coherent]

lemma vec_direct (h : brank (A 0) = brank (B 0)) (x : d → ℂ) :
    (2 : ℂ) • s.vec (A.direct B) x = s.vec A x + s.vec B x := by
  apply hs.ext_vec
  intro D d
  rw [inner_smul_right, inner_add_right,
    hs.inner_vec (a.direct b hs) d, hs.inner_vec a d, hs.inner_vec b d,
    a.pair_direct b hs h d]
  ring

end Scalar.Horizontal
end OAI.NumberTheory.Langlands.ED
