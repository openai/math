module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.PairRates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed

/-!
## Absolute-width sharpness on signed-null twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open Rectangular
namespace Signed

variable {c : Catalog (Profile K) (Pole K)} {P : Packets K} {E : Point} {S : Signed P E}
  {i j : ℕ} {d : Paint K}

theorem slice_weight_zero (S : Signed P E) (d) :
    (S.slice d).weight 0 = S.weight d := (S.slice d).weight_zero

theorem slice_J_zero (S : Signed P E) (d i j te) :
    (S.slice d).J i j te 0 = S.J i j te d := by rw [slice_J,map_zero,add_zero]

namespace OK

theorem pull_duet (h : S.OK c) (hd : P.Null d) (ne : i ≠ j)
    {F} (g : c.Good F) {q} (nn : 0 ≤ q) :
    S.W d ⊓ S.J i j (c.Test F) (d + rect (duet i j q)) = S.J i j (c.Test F) d := by
  have m := (h.slice hd).pull_duet (d := 0) ne g nn
  rw [zero_add,slice_J_zero,slice_J] at m
  simpa only [Signed.slice,map_zero,add_zero] using! m

theorem lower (h : S.OK c) (hd : P.Null d) (ne : i ≠ j)
    {F μ ν z r} (g : c.Good F) (rate : c.Rate F μ ν z r)
    (wi : μ < (S.weight d).w i) (wj : ν < (S.weight d).w j) :
    (((S.weight d).w i - μ) * ((S.weight d).w j - ν) - z) *
        (S.weight d).coeff {i,j} ≤
      (E.length (S.J i j (c.Test F) d)).toReal := by
  have m := (h.slice hd).lower (d := 0) ne g rate
  rw [slice_weight_zero,slice_J_zero] at m
  exact m wi wj

theorem upper (h : S.OK c) (hd : P.Null d) (ne : i ≠ j)
    {F μ ν z r} (g : c.Good F) (rate : c.Rate F μ ν z r) :
    (E.length (S.J i j (c.Test F) d)).toReal ≤
      max ((S.weight d).w i - μ) 0 * max ((S.weight d).w j - ν) 0 *
        (S.weight d).coeff {i,j} := by
  have m := (h.slice hd).upper (d := 0) ne g rate
  rw [slice_weight_zero,slice_J_zero] at m
  exact m

theorem high (h : S.OK c) (hd : P.Null d) (ne : i ≠ j)
    {F μ ν z r} (g : c.Good F) (rate : c.Rate F μ ν z r)
    (wi : r < (S.weight d).w i) (wj : r < (S.weight d).w j) :
    (E.length (S.J i j (c.Test F) d)).toReal =
      (((S.weight d).w i - μ) * ((S.weight d).w j - ν) - z) *
        (S.weight d).coeff {i,j} := by
  have m := (h.slice hd).high (d := 0) ne g rate
  rw [slice_weight_zero,slice_J_zero] at m
  exact m wi wj

theorem guard (h : S.OK c) (hd : P.Null d) (ne : i ≠ j)
    {A B C r} (g : c.Guard A B C r) (ga : c.Good A.1) (gb : c.Good B.1) (gc : c.Good C.1)
    (wi : r < (S.weight d).w i) (wj : r < (S.weight d).w j) :
    S.J i j (c.Test C.1) (d - rect (duet i j C.2)) ≤
      S.J i j (c.Test A.1) (d - rect (duet i j A.2)) ⊔
      S.J i j (c.Test B.1) (d - rect (duet i j B.2)) := by
  have m := (h.slice hd).guard (d := 0) ne g ga gb gc
  rw [slice_weight_zero] at m
  simpa only [slice_J,map_sub,map_zero,← add_sub_assoc,add_zero] using! m wi wj

end OK
end Signed

theorem rect_duet (i j : ℕ) (p : Bool → Pole K) :
    (rect (duet i j p) : Paint K) = mark i (p false) + mark j (p true) := by
  rw [duet_def,map_add]; rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
