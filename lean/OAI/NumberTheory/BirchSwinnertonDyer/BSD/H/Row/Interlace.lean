module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Column

/-!
# Interchanging sums and products of columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Mat
open scoped Classical ENNReal

variable {J K I : Type} [Field K] {m : Hub J K}
  {A B C D A' B' C' D' : Shape J}

namespace Mat

def inter (A B C D : Shape J) (K : Type) [Field K] :
    Mat ((A+C)+(B+D)) ((A+B)+(C+D)) K :=
  rows (bidi (fst A B K) (fst C D K)) (bidi (snd A B K) (snd C D K))

theorem inter_alt :
    inter A B C D K = cols (bidi (inl A C K) (inl B D K)) (bidi (inr A C K) (inr B D K)) := by
  apply ext_rows <;> apply ext_cols <;> simp [inter]

@[simp] theorem bidi_zero :
    bidi (0 : Mat A B K) (0 : Mat C D K) = 0 := by apply ext_rows <;> simp

theorem inter_inter : inter A C B D K ◆ inter A B C D K = 1 := by
  rw [inter,inter_alt]
  apply ext_rows <;> apply ext_cols <;> simp [bidi_mm]

variable (x : Mat A B K) (y : Mat A D K) (z : Mat C B K) (w : Mat C D K)

theorem inter_block (x' : Mat A' B' K) (y' : Mat A' D' K) (z' : Mat C' B' K) (w' : Mat C' D' K) :
    inter _ _ _ _ K ◆ bidi (block x y z w) (block x' y' z' w') ◆ inter _ _ _ _ K =
      block (bidi x x') (bidi y y') (bidi z z') (bidi w w') := by
  rw [inter,inter_alt]
  apply ext_rows <;> apply ext_cols <;> simp [bidi_mm]

theorem inter_bidi (x' : Mat A' B' K) (w' : Mat C' D' K) :
    inter _ _ _ _ K ◆ bidi (bidi x w) (bidi x' w') ◆ inter _ _ _ _ K =
      bidi (bidi x x') (bidi w w') := by
  simpa only [bidi_zero] using! inter_block x 0 0 w x' 0 0 w'


def splitR (A C E : Shape J) (K : Type) [Field K] :
    Mat (A*E+C*E) ((A+C)*E) K :=
  rows (fst A C K ⍟ 1) (snd A C K ⍟ 1)

theorem splitR_cancel (A C E : Shape J) :
    (splitR A C E K).tr ◆ splitR A C E K = 1 := by
  rw [splitR,tr_rows,cols_rows,tr_kron,tr_kron,kron_mm,kron_mm,
    tr_fst,tr_snd,tr_one,one_mm,← add_kron,sum_proj,kron_one]

theorem splitR_block (t : Mat A' B' K) :
    splitR _ _ _ K ◆ block x y z w ⍟ t ◆ (splitR _ _ _ K).tr =
      block (x ⍟ t) (y ⍟ t) (z ⍟ t) (w ⍟ t) := by
  apply ext_rows <;> apply ext_cols <;> simp [splitR,kron_mm]

theorem splitR_bidi (t : Mat A' B' K) :
    splitR _ _ _ K ◆ bidi x w ⍟ t ◆ (splitR _ _ _ K).tr =
      bidi (x ⍟ t) (w ⍟ t) := by
  rw [bidi,splitR_block,zero_kron,zero_kron]; rfl


def splitL (A C E : Shape J) (K : Type) [Field K] :
    Mat (E*A+E*C) (E*(A+C)) K :=
  rows (1 ⍟ fst A C K) (1 ⍟ snd A C K)

theorem splitL_cancel (A C E : Shape J) :
    (splitL A C E K).tr ◆ splitL A C E K = 1 := by
  rw [splitL,tr_rows,cols_rows,tr_kron,tr_kron,kron_mm,kron_mm,
    tr_fst,tr_snd,tr_one,one_mm,← kron_add,sum_proj,kron_one]

theorem splitL_block (t : Mat A' B' K) :
    splitL _ _ _ K ◆ t ⍟ block x y z w ◆ (splitL _ _ _ K).tr =
      block (t ⍟ x) (t ⍟ y) (t ⍟ z) (t ⍟ w) := by
  apply ext_rows <;> apply ext_cols <;> simp [splitL,kron_mm]

theorem splitL_bidi (t : Mat A' B' K) :
    splitL _ _ _ K ◆ t ⍟ bidi x w ◆ (splitL _ _ _ K).tr =
      bidi (t ⍟ x) (t ⍟ w) := by
  rw [bidi,splitL_block,kron_zero,kron_zero]; rfl


theorem sandwichBack (t : Mat C D K)
    {a : Mat C A K} {b : Mat A C K}
    {c : Mat B D K} {d : Mat D B K}
    (hab : b ◆ a = 1) (hcd : c ◆ d = 1)
    (h : a ◆ x ◆ c = t) :
    b ◆ t ◆ d = x := by
  rw [← h,mm_assoc,mm_assoc,hcd,mm_one,← mm_assoc,hab,one_mm]

theorem bidi_add (x' : Mat A B K) (w' : Mat C D K) :
    bidi x w + bidi x' w' = bidi (x+x') (w+w') := by
  apply ext_rows <;> simp

end Mat

namespace Col
variable (F : Col m A) (G : Col m B) (H : Col m C) (L : Col m D)

theorem free_inter :
    ((F.sum H).sum (G.sum L)).Free ((F.sum G).sum (H.sum L)) (inter A B C D K) :=
  ((F.free_fst G).bidi (H.free_fst L)).rows ((F.free_snd G).bidi (H.free_snd L))

theorem free_splitR :
    ((F.prod H).sum (G.prod H)).Free ((F.sum G).prod H) (splitR A B C K) :=
  ((F.free_fst G).kron H.free_one).rows ((F.free_snd G).kron H.free_one)

theorem free_splitL :
    ((H.prod F).sum (H.prod G)).Free (H.prod (F.sum G)) (splitL A B C K) :=
  (H.free_one.kron (F.free_fst G)).rows (H.free_one.kron (F.free_snd G))

end Col
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
