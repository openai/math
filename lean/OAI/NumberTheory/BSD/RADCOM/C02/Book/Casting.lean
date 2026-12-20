module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Cast
public import OAI.NumberTheory.HeckeWeil.AR.Present
import OAI.NumberTheory.BSD.RADCOM.C02.StageCuts
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Transport
import OAI.NumberTheory.BSD.RADCOM.C02.Book.StageOps
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Casting books
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil AR G Sheet OAI.NumberTheory.ShaFiniteness C03.Casting

variable [RecognitionAPI.{1}]

variable {P : Type} {ν : P → ℝ} {S : Stage ν}
variable {W : Coh} [W.Core] {sh : P → ℝ → W.C.Ob → W.C.Ob}

section
variable {A : S.F} {B : W.C.Ob} (T : Item S sh A B)

def label (u : Obj (S.X A)) : Set.Iic (W.η.ob B).full :=
  ⟨T.cut (ind u), (T.host (isInd_ind _)).le⟩

lemma embed (r : W.r B = 1) : Embed 1 (label T) := by
  have e (u v) : label T (u ⊓ v) = label T u ⊓ label T v := by
    apply Subtype.ext
    change T.cut (ind (_ ⊓ _)) = _
    rw [ind_inf, T.cut_inf (isInd_ind _) (isInd_ind _)]
    rfl
  exact {
    nonneg := zero_le_one
    top := by
      apply Subtype.ext
      change T.cut (ind _) = _
      rw [ind_top, T.cut_one]
      rfl
    mono := fun _ _ h => inf_eq_left.mp (by rw [← e, inf_eq_left.mpr h])
    len_eq u := by
      change len (T.cut (ind _)) = _
      rw [T.len_cut (isInd_ind _), len_ind, r]
    inf := e
  }

variable (r : W.r B = 1)

include r in
lemma read_cut (x : S.X A) (t : ℝ) :
    (push (label T) x : (W.η.ob B).Flag).atCut t = T.cut (ind (cut x t)) := by
  rw [F.atCut, (embed T r).toPush.cut_push]
  rfl

include r in
lemma ok (x : S.X A) (h : S.h x = 0) : W.BookClear B (push (label T) x) := by
  intro t
  rw [read_cut T r]
  have z := S.h_ind_cut_zero h t
  have fin := z.trans_ne WithTop.zero_ne_top
  have reg := T.reg (isInd_ind _) fin
  refine ⟨reg, le_antisymm (T.nonpos reg) ?_⟩
  simpa only [z, WithTop.untopD_zero, mul_zero, neg_zero] using T.le_deg (isInd_ind _) fin

def realize (r : W.r B = 1) {I : Type} (p : Page I (S.X A) (fun x => S.h x = 0)) :
    Page I (W.η.ob B).Flag (W.BookClear B) :=
  p.map (push (label T)) ((embed T r).toPush.push_zero)
    (fun x y => by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [(embed T r).dist_push_sq, one_mul])
    (fun x y v h => by rw [(embed T r).displ_push, ENNReal.ofReal_one, one_smul, h])
    (ok T r)

end

-- As in Sep.Chart.neutral
omit [RecognitionAPI] [W.Core] in
lemma neutral {A : S.F} {B : W.C.Ob} (T : Item S sh A B) : W.Neutral B :=
  ⟨T.bundle, by rw [zero_mul, T.total], fun h => by rw [zero_mul]; exact T.nonpos h⟩

lemma castPages [W.G.Linear ℚ] (h : S.Paged) (supply : Supply S sh) : W.Bookable := by
  obtain ⟨b⟩ := h
  obtain ⟨B,⟨p⟩⟩ := supply.power b.bit
  have rank (n : ℕ) : W.r (B ^ n) = 1 := by
    induction n with
    | zero => rw [pow_zero, Coh.r_one]
    | succ n ih => rw [pow_succ, Coh.r_mul, ih, p.rank, mul_one]
  refine ⟨{
    bit := B
    neutral := by simpa only [pow_one] using neutral (p.pow 1).raw
    rank := p.rank
    perm g := (p.pow _).act (b.perm g)
    perm_on g := (p.pow _).act_on _
    perm_iso g := (p.pow _).act_iso _
    perm_refl n := by rw [b.perm_refl, Deck.act_id]
    perm_trans g f := by rw [b.perm_trans, Deck.act_seq]
    perm_par h g f := by rw [b.perm_par, p.act_par]
    perm_swap h h' := by rw [b.perm_swap, p.act_swap]
    page n := realize (p.pow n).raw (rank n) (b.page n)
    perm_read := ?_
    read_pad := ?_
  }⟩
  · intro n α g f hf t
    simp only [realize, Page.map, read_cut _ (rank _)]
    rw [← Deck.raw_act _ _ (isInd_ind _), ← ind_cut_act, b.perm_read g hf]
  · intro n m k α h f hf t
    simp only [realize, Page.map, read_cut _ (rank _)]
    rw [b.read_pad h hf, ind_cut_act, ind_cut_ten_zero]
    exact p.raw_right _ _ _ _ (isInd_ind _)

public theorem casting [StrikeAPI] : Casting where
  rev := rev
  scaled h c := scaled c h
  cast h _ _ _ _ supply := castPages h supply

end OAI.NumberTheory.BSD.RADCOM.BookData
