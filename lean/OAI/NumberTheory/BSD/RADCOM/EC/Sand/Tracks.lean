module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Maps
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pull
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta

/-!
# Widths on boxes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open AG AG.Space QMat CategoryTheory Curve

variable {E : Curve} {ι κ : Type}
variable {L M : Line (Box E ι)} {w u : HMat ι}

def model (E : Curve) (w : HMat ι) : Line (Box E ι) :=
  E.width .none pureE w

/-- Line of doubled width, defined over Q. -/
structure Tracks (L : Line (Box E ι)) (w : HMat ι) : Prop where
  field {F : NF} : L.Over F
  canonical : L.Canonical
  even : w.Doubled (OptI.none (A := KB)).isSome pureE
  toModel : (model E w - L).Ready 0

namespace Tracks

lemma ready (h : Tracks L w) (k : Tracks M w) : (M - L).Ready 0 :=
  h.toModel.trans k.toModel.symm

lemma zero : Tracks (0 : Line (Box E ι)) 0 where
  field := .zero
  canonical := .zero
  even := .zero
  toModel := by
    rw [sub_zero, show model E (0 : HMat ι) = 0 from E.width_zero ..]
    exact .zero

lemma add (h : Tracks L w) (k : Tracks M u) : Tracks (L+M) (w+u) where
  field := h.field.add k.field
  canonical := h.canonical.add k.canonical
  even := h.even.add k.even
  toModel := by
    have e : model E (w+u) = model E w + model E u :=
      E.width_add .none k.even.standard
    rw [e, add_sub_add_comm]
    exact h.toModel.add k.toModel

lemma sum {I : Type*} {s : Finset I} {L : I → Line (Box E ι)} {w : I → HMat ι}
    (h : ∀ i ∈ s, Tracks (L i) (w i)) :
    Tracks (∑ i ∈ s, L i) (∑ i ∈ s, w i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons]
    exact h.1.add (ih h.2)

lemma nsmul (h : Tracks L w) (n : ℕ) : Tracks (n • L) (n • w) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

lemma pull [Fintype κ] [CubeLaw] (h : Tracks L w) {A : QMat ι κ} (ha : A.EntriesIn qInt) :
    Tracks (L.pull (beam E A)) (w.pull A) where
  field := h.field.pull (over_beam E A)
  canonical := h.canonical.pull (beam_add E A)
  even := h.even.pull (int_mat ha)
  toModel := by
    have ht := h.toModel.pull (beam E A) (beam_add E A).zero_comp
    rw [Line.pull_sub] at ht
    exact ht.trans (E.ready_lin .none h.even (int_mat ha))

end Tracks

variable [Fintype ι] {n : ℕ}

lemma tracks_scan [CubeLaw] {v : QRow ι} (hv : v.EntriesIn qInt) (hn : Even n) :
    Tracks ((n • E.theta KB).pull (scan E v)) (n • v.sq) where
  field := (E.over_theta.nsmul n).pull (over_scan E v)
  canonical := (E.theta_canonical.nsmul n).pull (scan_add E v)
  even := by
    obtain ⟨m,rfl⟩ := hn
    rw [←two_mul, SemigroupAction.mul_smul]
    exact ((int_mat hv).sq.nsmul m).doubled
  toModel := E.ready_row .none (int_mat hv) hn

def board (d : ι → ℕ) : HMat ι := HMat.diag fun i => d i

variable (E) (d : ι → ℕ)

lemma sheet_line (I : OptI KB) :
    E.width I pureE (board d) = sheet E d := by
  rw [board, width_diag]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Int.floor_natCast, natCast_zsmul]
    exact (Line.pull_nsmul ..).symm

lemma sheet_over {F : NF} : (sheet E d).Over F :=
  .sum fun _ _ => (E.over_theta.nsmul _).pull (.proj _)

lemma sheet_canon : (sheet E d).Canonical :=
  .sum fun _ _ => (E.theta_canonical.nsmul _).pull .proj

lemma board_std {g : Prop} : (board d).Standard g pureE := by
  simpa [board] using (HMat.Standard.diag (g := g) (c := pureE) (fun i => d i))

lemma board_add (e : ι → ℕ) : board d + board e = board (d + e) := by
  rw [board, board, board, ←HMat.diag_add]
  congr 1
  ext i; simp

lemma tracks_sheet (h : ∀ i, Even (d i)) :
    Tracks (sheet E d) (board d) where
  field := sheet_over E d
  canonical := sheet_canon ..
  even := by
    choose e he using h
    rw [show d = e+e from funext he, ←board_add, ←two_nsmul]
    exact (board_std e).integral.doubled
  toModel := by rw [model, sheet_line, sub_self]; exact .zero

lemma board_const (n : ℕ) : board (fun _ : ι => n) = n • 1 := by
  rw [board, HMat.diag_const, Nat.cast_smul_eq_nsmul]

lemma tracks_flat (h : Even n) :
    Tracks (sheet E (fun _ : ι => n)) (n • 1) := by
  rw [←board_const]
  exact tracks_sheet E _ (fun _ => h)

lemma tracks_flat_pull [CubeLaw] [Fintype κ] (h : Even n) {A : QMat ι κ}
    (ha : A.EntriesIn qInt) :
    Tracks ((sheet E (fun _ => n)).pull (beam E A)) (n • A.sq) := by
  simpa only [width_nsmul_pull, HMat.one_pull] using (tracks_flat E h).pull ha

end OAI.NumberTheory.BSD.RADCOM.Sand
