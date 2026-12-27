module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Reed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Elementary

/-!
# Paired tapes and relay lemma

A graph transposition lemma (`relay`) and elementary tools when using a
sum tape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2
open scoped Classical

variable {e : Env} {A P Q R S : Slot}

@[simp] theorem play_rows_l (f : Op P R) (g : Op Q R) (n v i) :
    play (rows f g) n v (.inl i) = play f n v i := rfl

@[simp] theorem play_rows_r (f : Op P R) (g : Op Q R) (n v i) :
    play (rows f g) n v (.inr i) = play g n v i := rfl

@[simp] theorem play_fst (n v i) : play (fst P Q ℂ) n v i = v (.inl i) := by
  rw [← play_rows_l _ (snd P Q ℂ),rows_fst_snd,play_one]

@[simp] theorem play_snd (n v i) : play (snd P Q ℂ) n v i = v (.inr i) := by
  rw [← play_rows_r (fst P Q ℂ), rows_fst_snd,play_one]

theorem play_cols (f : Op R P) (g : Op R Q) (n v) :
    play (cols f g) n v =
      play f n (play (fst _ _ _) n v) + play g n (play (snd _ _ _) n v) := by
  simp [cols_eq]

variable [Live A] [Live P] [Span e P] [Live Q] [Span e Q] [Live R] [Span e R] [Live S] [Span e S]
variable {X : Cell e A P} {Y : Cell e A Q} {Z : Cell e A R} {W : Cell e A S}
variable {T : Cell e A (P+Q)}


structure Duo (X : Cell e A P) (Y : Cell e A Q) (T : Cell e A (P+Q)) : Prop where
  left : Send X (inl _ _ _) T
  right : Send Y (inr _ _ _) T
  first : Send T (fst _ _ _) X
  second : Send T (snd _ _ _) Y

theorem duo (X : Cell e A P) (Y : Cell e A Q) :
    ∃ T, Duo X Y T := by
  let U := Y.extend (air (inr P Q ℂ)) (X.extend (air (inl P Q ℂ)) 0)
  let V := U.cut (air (fst P Q ℂ)) X
  refine ⟨V.cut (air (snd P Q ℂ)) Y, ?_, ?_, ?_, Send.cut .snd ..⟩
  · rw [send_cut .snd, snd_inl]
    unfold V
    rw [send_cut .fst, fst_inl]
    exact ⟨⟨(Send.extend .inl ..).weaken (le_extend (admits .inr) ..),.one⟩,.zero⟩
  · unfold V
    rw [send_cut .snd, snd_inr, send_cut .fst, fst_inr]
    exact ⟨⟨Send.extend .inr ..,.zero⟩,.one⟩
  · exact (Send.cut .fst ..).narrow (cut_le (admits .snd) ..)

theorem duo_batch (x : Cloud e A) :
    Duo (batch P x) (batch Q x) (batch _ x) :=
  ⟨.batchFree .inl _,.batchFree .inr _,.batchFree .fst _,.batchFree .snd _⟩


namespace Duo
variable (d : Duo X Y T)
include d

section
omit [Span e P] [Span e Q] [Span e R]

theorem feed {f} {g} :
    Send Z (rows f g) T ↔ Send Z f X ∧ Send Z g Y := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => ?_⟩
  · simpa using h.mm d.first
  · simpa using h.mm d.second
  rw [rows_eq]
  exact (h.1.mm d.left).add (h.2.mm d.right)

theorem read {f} {g} :
    Send T (cols f g) Z ↔ Send X f Z ∧ Send Y g Z := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => ?_⟩
  · simpa using d.left.mm h
  · simpa using d.right.mm h
  rw [cols_eq]
  exact (d.first.mm h.1).add (d.second.mm h.2)

theorem feed_all {f} :
    Send Z f T ↔ Send Z (fst _ _ _ ◆ f) X ∧ Send Z (snd _ _ _ ◆ f) Y := by
  rw [← d.feed, ← rows_mm, rows_fst_snd, one_mm]

theorem read_all {f} :
    Send T f Z ↔ Send X (f ◆ inl _ _ _) Z ∧ Send Y (f ◆ inr _ _ _) Z := by
  rw [← d.read, ← mm_cols, cols_inl_inr, mm_one]

end

variable {f : Op R P} {g : Op R Q}


theorem bill_cols (hf : e.Tame f) (hg : e.Tame g) :
    bill T (air (cols f g)) Z =
      bill X (air f) Z + bill Y (air g) (X.extend (air f) Z) := by
  have k : T.extend (air (cols f g)) Z =
      Y.extend (air g) (X.extend (air f) Z) := by
    apply eq_of_forall_ge_iff; intro
    rw [extend_le (admits (hf.cols hg)),extend_le (admits hg),extend_le (admits hf),
      ← Send, d.read]
    unfold Send
    tauto
  simp only [bill_extend,k]
  abel

theorem bill_rows {f : Op P R} {g : Op Q R} (hf : e.Tame f) (hg : e.Tame g) :
    bill Z (air (rows f g)) T =
      bill Z (air f) X + bill (Z.cut (air f) X) (air g) Y := by
  have k : Z.cut (air (rows f g)) T = (Z.cut (air f) X).cut (air g) Y := by
    apply eq_of_forall_le_iff; intro
    rw [le_cut (admits (hf.rows hg)),le_cut (admits hg),le_cut (admits hf),
      ← Send, d.feed]
    unfold Send
    tauto
  rw [bill_cut (admits (hf.rows hg)),bill_cut (admits hf),bill_cut (admits hg),k]
  abel

end Duo


variable {f : Op R P} {g : Op R Q} {h : Op S Q}

/-- Price comparison by joint constraints. Suppose always that sending

* to X and Y via the two projections, say giving x and y,
* and to Z via f x + g y,

implies sending via h y to W. The extra price of g on top of f then
dominates the price of h. This provides a clean rule to prove lower bounds
using probes and a transposition. -/
theorem relay (hf : e.Tame f) (hg : e.Tame g) (hh : e.Tame h)
    (hp : ∀ C : Cell e A (P+Q), Send C (fst _ _ _) X → Send C (snd _ _ _) Y →
      Send C (cols f g) Z → Send C (h ◆ snd _ _ _) W) :
    bill Y (air h) W ≤ bill Y (air g) (X.extend (air f) Z) := by
  obtain ⟨T,d⟩ := duo X Y
  let c := cols f g
  have hc : e.Tame c := hf.cols hg
  let p := h ◆ snd P Q ℂ
  have hm : e.Tame p := hh.mm .snd
  let C := T.cut (air c) Z
  have c_le : C ≤ T := cut_le (admits hc) ..
  have cs : Send C c Z := .cut hc ..
  let D := T.cut (air p) W
  have cd : C ≤ D :=
    (le_cut (admits hm)).mpr ⟨c_le,hp C (d.first.narrow c_le) (d.second.narrow c_le) cs⟩
  have xd : Send X (inl _ _ _) D := (send_cut hm).mpr
    ⟨d.left, by unfold p; rw [mm_assoc,snd_inl,mm_zero]; exact .zero⟩

  apply le_of_add_le_add_left (a:=bill X (air f) Z)
  rw [← d.bill_cols hf hg,bill_cut (admits hc), ← sub_add_sub_cancel _ (cash D), add_comm]
  refine add_le_add ?_ ?_
  · rw [← bill_cut (admits hm)]
    simpa [p] using (bill_before (Y:=W) hm d.right)
  · have l := bill_before (Y:=Z) hc xd
    rw [cols_inl] at l
    exact l.trans (bill_shrink cd cs.carry)

/-- Carry version. -/
theorem relay_send (hf : e.Tame f) (hg : Send Y g (X.extend (air f) Z))
    (hg' : e.Tame g) (hh : e.Tame h)
    (hp : ∀ C : Cell e A (P+Q), Send C (fst _ _ _) X → Send C (snd _ _ _) Y →
      Send C (cols f g) Z → Send C (h ◆ snd _ _ _) W) :
    Send Y h W := by
  have e0 := relay hf hg' hh hp
  rw [bill_free hg.carry] at e0
  have e1 := le_antisymm e0 (bill_nonneg (admits hh))
  rw [bill,mul_eq_zero] at e1
  exact (leak_eq_zero (admits hh)).mp (e1.resolve_left Span.pos.ne')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
