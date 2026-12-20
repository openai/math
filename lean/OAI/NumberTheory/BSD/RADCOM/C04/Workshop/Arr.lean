module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Matrix
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Reduction
public import OAI.NumberTheory.BSD.RADCOM.C02.Enhanced
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Kernel
import OAI.NumberTheory.BSD.RADCOM.C02.Tape.CarryPull
import OAI.NumberTheory.BSD.RADCOM.C02.Tape.CRT

/-!
# Factory: operators on cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.First.Workshop

open OAI.NumberTheory.BSD.RADCOM Tape First OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits NumberField Filter
open scoped Classical

variable [IntegralAPI] [RecognitionAPI.{1}] [Enhanced]
variable {F K L : NF} {M : WeightPlan} {d e f : Dim M}
variable (S : Sys M.scale (weight F)) [S.FullEA]
variable {N N' N'' : Modulus}

abbrev ar (K : NF) (d : Dim M) (N : Modulus) := S.arith (label K d N)

variable {J : NF}

def arr (A : Op L e K d) (N N' : Modulus) :
    Arrow (ar S K d N) (ar S L e N') :=
  S.quasiArrow (A.quasi _ _)

lemma arr_map (A : Op L e K d) (N N' : Modulus) (x) :
    (arr S A N N').map x = pullObj (A.eval N' N) x := rfl

lemma arr_loc (A : Op L e K d) (N N' : Modulus) (v t x) :
    (((arr S A N N').loc v t).map x).val = pull 0 (A.eval N' N) x.val := rfl

lemma arr_congr_eval {A B : Op L e K d}
    (h : ∀ᶠ i in limFilter, A.eval N' N i = B.eval N' N i) :
    arr S A N N' = arr S B N N' := by
  have ht : Tiny (A.eval N' N - B.eval N' N) :=
    Tiny.of_ae_zero (h.mono fun _ h => sub_eq_zero.mpr h)
  apply Arrow.ext
  · exact (A.quasi ..).pullObj_tiny ht
  · exact fun _ _ _ => Win.ext ((A.quasi ..).pull_tiny ht _ _)

lemma arr_congr {A B : Op L e K d} (h : ∀ᶠ i in limFilter, A i = B i) (N N') :
    arr S A N N' = arr S B N N' := by
  apply arr_congr_eval
  filter_upwards [h] with i hi
  unfold Op.eval
  rw [hi]

lemma arr_id (N : Modulus) (x) : (arr S (Op.id K d) N N).map x = x := by
  rw [arr_map, Op.eval_id, pullObj_id]

omit [IntegralAPI] [RecognitionAPI.{1}] [Enhanced] in
private lemma eval_zero : (0 : Op L e K d).eval N N' = 0 :=
  add_eq_left.mp ((Op.eval_add 0 0 _ _).symm.trans (by rw [add_zero]))

lemma arr_zero (N N' : Modulus) (x) :
    (arr S (0 : Op L e K d) N N').map x = ⊥ := by
  rw [arr_map, eval_zero, pullObj_zero]

lemma arr_zero_loc (N N' : Modulus) (v t x) :
    ((arr S (0 : Op L e K d) N N').loc v t).map x = ⊥ := by
  apply Win.ext
  rw [arr_loc, eval_zero, pull_zero]
  simp

lemma arr_add (A B : Op L e K d) (N N' : Modulus) (x) :
    (arr S (A+B) N N').map x ≤ (arr S A N N').map x ⊔ (arr S B N N').map x := by
  rw [arr_map, arr_map, arr_map, Op.eval_add]
  exact (A.quasi ..).pullObj_add (B.quasi ..) _

lemma arr_add_loc (A B : Op L e K d) (N N' : Modulus) (v t x) :
    ((arr S (A+B) N N').loc v t).map x ≤
      ((arr S A N N').loc v t).map x ⊔ ((arr S B N N').loc v t).map x := by
  change pull 0 _ _ ≤ pull 0 _ _ ⊔ pull 0 _ _
  rw [Op.eval_add]
  exact (A.quasi ..).pull_add (B.quasi ..) _ _

lemma arr_id_loc (N : Modulus) (v t x) : ((arr S (Op.id K d) N N).loc v t).map x = x := by
  apply Win.ext
  rw [arr_loc, Op.eval_id, pull_id, sup_eq_left.mpr x.cap.1]

lemma arr_neg (A : Op L e K d) (N N' : Modulus) : arr S (-A) N N' = arr S A N N' := by
  have he : Op.eval (-A) N' N = -(A.eval N' N) := by
    rw [eq_neg_iff_add_eq_zero, ← Op.eval_add, neg_add_cancel, eval_zero]
  apply Arrow.ext
  · intro x
    rw [arr_map, arr_map, pullObj, pullObj, he, (A.quasi ..).pull_neg]
  · intro v t x
    apply Win.ext
    rw [arr_loc, arr_loc, he, (A.quasi ..).pull_neg]

lemma arr_comp {A : Op J f L e} {a} (h : A.Bound a)
    (hw : N''.width + a ≤ N'.width) (B : Op L e K d) (N : Modulus) (x) :
    (arr S A N' N'').map ((arr S B N N').map x) =
      (arr S (B.comp A) N N'').map x :=
  ((B.quasi ..).pullObj_comp (A.quasi ..) x).symm.trans
    (((B.quasi ..).comp (A.quasi ..)).pullObj_tiny (h.tiny_comp B hw N) x)

lemma arr_comp_loc {A : Op J f L e} {a} (h : A.Bound a)
    (hw : N''.width + a ≤ N'.width) (B : Op L e K d) (N : Modulus) (v t x) :
    ((arr S A N' N'').loc v t).map (((arr S B N N').loc v t).map x) =
      ((arr S (B.comp A) N N'').loc v t).map x :=
  Win.ext (h.pull_eval hw B 0 _)

lemma arr_reduce_loc (A : Op J f L e) (B : Op L e K d) (N N' : Modulus) (v t x) :
    ((arr S A N N').loc v t).map (((arr S B N N).loc v t).map x) =
      ((arr S (B.comp A) N N').loc v t).map x := by
  apply Win.ext
  rw [arr_loc, arr_loc, arr_loc, ← B.endHom_val]
  exact A.pull_reduce B (.of_forall fun _ => dvd_refl _) _ _ _

abbrev hop (K : NF) (d : Dim M) (N N' : Modulus) (v t) :=
  (arr S (Op.id K d) N N').loc v t

lemma hop_hop (h : N.width = N'.width) (v t x) :
    (hop S K d N' N v t).map ((hop S K d N N' v t).map x) = x :=
  (arr_comp_loc S Op.id_bound ((add_zero _).trans h).le _ _ _ _ _).trans (arr_id_loc S N v t x)

lemma len_hop (h : N.width = N'.width) (v t x) :
    len ((hop S K d N N' v t).map x) = len x := by
  apply le_antisymm (Pull.len_map_le ..)
  exact (congrArg len (hop_hop S h v t x)).ge.trans (Pull.len_map_le ..)

variable [CutAPI.{1}]

omit [Enhanced] [S.FullEA] in
lemma total_ar (K : NF) (d : Dim M) (N : Modulus) :
    total (ar S K d N).L = d.ratio * absDeg K * N.width := by
  change total (Obj (Em S.G _)) = _
  rw [total_obj, Em.rate_eq, rate_label]

lemma mono_arr {A : Op L e K d}
    (h : A.Bound 0) (hi : ∀ᶠ i in limFilter, Function.Injective (A i))
    (he : d.ratio * absDeg K = e.ratio * absDeg L)
    (N : Modulus) : (arr S A N N).Mono := by
  have hk := (arr S A N N).len_map_top
  have hl : len ((arr S A N N).map ⊤) = (imageReg (A.endHom N)).rate := by
    rw [arr_map, ← len_ind, (A.quasi ..).ind_pullObj, ind_top, ← A.endHom_val,
      len_pull_anchor _ zero_le_one, mul_one]
  rw [hl, total_ar, he] at hk
  have hd := h.defect_le hi N
  rw [mul_zero, Op.defect, rate_label, hk, sub_sub_cancel] at hd
  exact len_eq_zero.mp (le_antisymm hd (len_nonneg _))

omit [CutAPI.{1}] in
private lemma digit_le {R : Modulus} (hw : N'.width + R.width ≤ N.width) :
    (arr S (Op.id K d) R N).map ⊤ ≤ (arr S (Op.scalar K d R.val) N N').ker := by
  rw [← Pull.map_eq_bot_iff, arr_comp S (Op.scalar_bound R.growth) hw, arr_map]
  have he : (Op.scalar K d R.val).eval N' R = 0 := by
    funext i x
    change encode _ _ _ _ (R.val i • Tape.read x) = 0
    rw [map_nsmul, cell_smul_eq_zero (dvd_refl _)]
  exact (congrArg (fun f => pullObj f _) he).trans (pullObj_zero _)

lemma arr_crt {p q : Nat.Primes} (hpq : p ≠ q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : N.width ≤ s+t) (hp : N'.width + s ≤ N.width) (hq : N''.width + t ≤ N.width) :
    (arr S (Op.scalar K d (radix p s).val) N N').ker ⊔
      (arr S (Op.scalar K d (radix q t).val) N N'').ker = ⊤ := by
  rw [← width_radix p hs] at hp
  rw [← width_radix q ht] at hq
  refine top_unique (le_trans ?_ (sup_le_sup (digit_le S hp) (digit_le S hq)))
  apply le_of_eq
  rw [arr_map, arr_map, ← ind_inj, ind_sup, (Op.quasi ..).ind_pullObj,
    (Op.quasi ..).ind_pullObj, ind_top, ind_top, ind_top]
  exact (sup_digit hpq hs ht h zero_le_one).symm

end OAI.NumberTheory.BSD.RADCOM.First.Workshop
