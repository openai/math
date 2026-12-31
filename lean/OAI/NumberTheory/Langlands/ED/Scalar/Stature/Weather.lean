module

public import OAI.NumberTheory.Langlands.ED.Scalar.Stature
public import OAI.NumberTheory.Langlands.Motif
public import OAI.NumberTheory.Langlands.ED.VH.RenewalVH
public import OAI.NumberTheory.Langlands.Similarity
public import OAI.NumberTheory.Langlands.StageStrip
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Box accounting at mixed widths
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith
open scoped InnerProductSpace

variable {d e ι : Type}
variable [Division] [Fintype d] [Fintype e] [Fintype ι]
variable {R : Arith} {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}
variable {D E : Set (Width d)}
variable (x : ι → d → GaussRat) (y : ι → e → GaussRat)

namespace Scalar

namespace Stature

public lemma mono (hd : IsDomain E) (sub : E ⊆ D) {W a b}
    (h : s.Stature D A B W a b) : s.Stature E A B W a b :=
  let ⟨_,k,r⟩ := h; ⟨_,k.mono hd .univ sub le_rfl,r⟩

variable [Division.Laws] [PencilExtension.{0}]

public lemma reflect {S : Arith} {t : Scalar S} {F : TFun R.B S.B} (g : s.Similarity t F 1)
    (ha : s.Family D A) (hb : s.Horizontal B) (hz : 0 ∈ D) {a b}
    (h : t.Stature D (A.post F.toAF) (B.post F.toAF) (mixedWidth x y) a b) :
    s.Stature D A B (mixedWidth x y) a b := by
  have k := ha.isBox (hb.family g.src)
  obtain ⟨r,c⟩ := h.equal g.tgt ha.upper.domain
    (by rw [ha.upper.joint_right_univ];simpa [mixedWidth])
    (k.post_tensor g.tgt.effective F g.preserves)
  rw [Diagram.post_obj,g.rank] at r
  rw [Diagram.post_obj,g.degree,one_mul] at c
  exact ⟨_,k,r,c⟩

variable [VH] [R.Compatible] (hs : s.Valid)
include hs

public lemma vertical (ha : s.Vertical D A) (hp : 0 < brank (A 0))
    (hb : s.Horizontal B) (r : brank (B 0) = 1) :
    s.Stature D A B (mixedWidth x y) (brank (A 0))
      (brank (A 0) * bdeg (B 0) - s.stripDrop A B D x y) := by
  refine ⟨_,(ha.family hs).isBox (hb.family hs),?_,?_⟩
  · simpa [mixedWidth,r] using VH.rank hs ha hb (mixedWidth x y)
      (by simpa [mixedWidth] using ha.zero)
  · simpa [mixedWidth,r,stripDrop] using VH.degree hs ha hb hp x y

public lemma horizontal (ha : s.Family Set.univ A) (hb : s.Horizontal B)
    (r : brank (B 0) = 1) :
    s.Stature Set.univ A B (mixedWidth x y) (brank (A 0))
      (brank (A 0) * bdeg (B 0) + bdeg (A 0) + s.stripCross A B x y) := by
  have k : s.Product A B (s.cross A B) := ha.isBox (hb.family hs)
  have j := ha.box (hb.family hs) k
  rw [joint_univ] at j
  have m : brank (s.cross A B (mixedWidth x y)) = brank (A 0) := by
    rw [j.brank_apply, Product.rank_zero k,r,mul_one]
  refine ⟨_,k,m,?_⟩
  rcases (brank_nonneg (A 0)).eq_or_lt with e|p
  · have deg {X : R.B} (z : brank X = 0) : bdeg X = 0 :=
      letI : IsBundle (R.obj X) := Bundle.isBundle X
      R.deg_eq_zero_of (R.rk_eq_zero_bundle.mp ((rk_obj X).trans z))
    rw [deg (m.trans e.symm),deg e.symm]
    simp [stripCross,e.symm]
  · exact (VH.cross_degree hs ⟨ha.pencil,p⟩ hb x y).trans (by rw [r]; unfold stripCross nc; ring)

end Stature
end Scalar
end OAI.NumberTheory.Langlands.ED
