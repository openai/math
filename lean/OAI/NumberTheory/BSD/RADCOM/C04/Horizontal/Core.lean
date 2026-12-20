module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Unary
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open LitMult Sheet Filter

section
variable (W : Coh) [W.Coords] (E : Curve) (p : Nat.Primes) (h : ℝ)

def actAt (A B : HMat ℕ) (m : LitMult E) : W.C.Arr :=
  (W.place p).shadow h (W.horiz E A) (W.horiz E B) (W.act E A B m)

lemma actAt_on (A B m) :
    W.actAt E p h A B m :ₒ
      (W.place p).red h (W.horiz E A) ⟶ (W.place p).red h (W.horiz E B) :=
  (W.place p).shadow_on ..

@[simp, wt] lemma src_actAt (A B m) :
    (W.actAt E p h A B m).src = (W.place p).red h (W.horiz E A) := (W.actAt_on ..).src

@[simp, wt] lemma tgt_actAt (A B m) :
    (W.actAt E p h A B m).tgt = (W.place p).red h (W.horiz E B) := (W.actAt_on ..).tgt
end

class HorizontalAPI : Prop where
  -- Objects
  neutral_horiz (W : Coh) [W.Coords] (E : Curve) {s A} : HMat.PD A s → W.Neutral (W.horiz E A)
  r_horiz (W : Coh) [W.Coords] (E : Curve) {s A} : HMat.PD A s → W.r (W.horiz E A) = (A.restr s).det
  colors_horiz (W : Coh) [W.Coords] (E : Curve) {s A} : HMat.PD A s →
    (W.horiz E A).Colors ((↑) '' (s : Set ℕ))
  horiz_zero (W : Coh) [W.Coords] (E : Curve) : W.horiz E 0 = 1
  horiz_axis (W : Coh) [W.Coords] (E : Curve) (i : ℕ) {q : ℚ} : 0 < q →
    W.horiz E (q • HMat.diagId {i}) = W.unary i q
  horiz_add (W : Coh) [W.Coords] (E : Curve) {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t →
    W.horiz E (A + B) = W.horiz E A * W.horiz E B
  -- Multiplication
  act_congr (W : Coh) [W.Coords] {E : Curve} {s A B} {m n : LitMult E} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m →
    m =ᶠ[divFilter] n → W.act E A B m = W.act E A B n
  act_one (W : Coh) [W.Coords] (E : Curve) {s A} :
    HMat.PD A s → W.act E A A 1 = (W.η.ob (W.horiz E A)).id
  act_add (W : Coh) [W.Coords] {E : Curve} {s A B} {m n : LitMult E} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m → Adm (B-A) n →
    W.act E A B (m + n) = W.act E A B m + W.act E A B n
  act_smul (W : Coh) [W.Coords] {E : Curve} (x : KB) {s A B} {m : LitMult E} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m →
    W.act E A B (x • m) = x • W.act E A B m
  act_comp (W : Coh) [W.Coords] {E : Curve} {s A B C} {m n : LitMult E} :
    HMat.PD A s → HMat.PD B s → HMat.PD C s → Adm (B-A) m → Adm (C-B) n →
    W.act E B C n ⊚ W.act E A B m = W.act E A C (n * m)
  act_tensor (W : Coh) [W.Coords] {E : Curve} {s t A B C D} {m n : LitMult E} :
    HMat.PD A s → HMat.PD B s → HMat.PD C t → HMat.PD D t → Disjoint s t →
    Adm (B-A) m → Adm (D-C) n →
    W.act E (A+C) (B+D) (m * n) = W.act E A B m * W.act E C D n
  integral_act (W : Coh) [W.Coords] {E : Curve} {s A B c} {m : LitMult E} :
    HMat.PD A s → HMat.PD B s → Good (B-A) m c →
    W.Integral (W.horiz E A) ((W.place none).shift c (W.horiz E B)) (W.act E A B m)
  spec_act (W : Coh) [W.Coords] {E : Curve} (p : Nat.Primes) {h s A B} {m : LitMult E} :
    0 ≤ h → HMat.PD A s → HMat.PD B s → Adm (B-A) m →
    (W.place p).Specializes h (W.horiz E A) (W.horiz E B)
      (W.act E A B m) (W.actAt E p h A B m)
  -- Image transfer
  act_image_le (W : Coh) [W.Coords] {E : Curve} {ι : Type} [Fintype ι]
      {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E} :
    A.PD s → (A-d).PD s → (∀ i, (A - e i).PD s) →
    Adm d m → (∀ i, Adm (e i) (t i)) → ImgLE A d m e t →
    (W.act E (A-d) A m).im ≤ Finset.univ.sup fun i => (W.act E (A - e i) A (t i)).im
  actAt_image_le (W : Coh) [W.Coords] {E : Curve} {ι : Type} [Fintype ι]
      {p : Nat.Primes} {h} {S : Zone p}
      {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E} :
    E.Good p → 0 ≤ h →
    A.PD s → (A-d).PD s → (∀ i, (A - e i).PD s) →
    Adm d m → (∀ i, Adm (e i) (t i)) → (∀ v ∈ S, ImgLEAt v h A d m e t) →
    W.part S ((W.place p).red h (W.horiz E A)) (W.actAt E p h (A-d) A m).im ≤
      Finset.univ.sup fun i => (W.actAt E p h (A - e i) A (t i)).im
  -- Compatibility with maps
  ob_horiz {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
      (E : Curve) {s A} :
    HMat.PD A s → F.c.ob (W.horiz E A) = V.horiz E A
  arr_act {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
      {E : Curve} {s A B} {m : LitMult E} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m →
    F.g.arr (W.act E A B m) = V.act E A B m

export HorizontalAPI (neutral_horiz r_horiz colors_horiz horiz_zero horiz_axis horiz_add
  act_congr act_one act_add act_smul act_comp act_tensor integral_act spec_act
  act_image_le actAt_image_le)

namespace Map
export HorizontalAPI (ob_horiz arr_act)
end Map

end OAI.NumberTheory.BSD.RADCOM.Coh
