module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# The marker pencil
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

variable {T : Tower} {C : Sheet} {J : Type}
variable {W : WallRep C J} {m : MarkMap T C}
variable {D : WallDom} {P : HMat ℕ → Prop}
variable {s : Finset ℕ} {U : Set (HMat ℕ)} {b : HMat ℕ}
variable {A B d : HMat ℕ} {x y : T.A}

theorem WallDom.MarkSlice.step (h : D.MarkSlice P s U b)
    (ha : A ∈ U) (hb : A+d ∈ U) : P d := by
  simpa only [add_sub_cancel_left] using h.sub hb ha

namespace WallRep.MarkLaws

variable (hm : W.MarkLaws D P m) (hs : D.MarkSlice P s U b)

include hm hs

lemma markPen_map (ha : A ∈ U) (hb : B ∈ U) (hx : x ∈ T.H (B-A)) :
    (W.markPen m s U b).map A B x = m (B-A) (b+A) x := by
  apply Pen.of_map
  simpa only [add_assoc, add_sub_cancel] using hm.on (hs.valid ha) (hs.sub hb ha) hx

lemma markPen_step (ha : A ∈ U) (hb : A+d ∈ U) (hx : x ∈ T.H d) :
    (W.markPen m s U b).map A (A+d) x = m d (b+A) x := by
  rw [hm.markPen_map hs ha hb (by rwa [add_sub_cancel_left]), add_sub_cancel_left]

lemma markPen_act [T.BasicLaws] : (W.markPen m s U b).Act where
  width ha := hs.width ha
  map_one {A} ha := by
    rw [hm.markPen_map hs ha ha (by rw [sub_self]; exact Tower.one_mem), sub_self]
    exact hm.one (hs.valid ha)
  map_add ha hb hx hy := by
    rw [hm.markPen_map hs ha hb (add_mem hx hy), hm.markPen_map hs ha hb hx,
      hm.markPen_map hs ha hb hy]
    exact hm.add (hs.valid ha) (hs.sub hb ha) hx hy
  map_comp {A B E _ _} ha hb hc hx hy := by
    rw [hm.markPen_map hs ha hb hx, hm.markPen_map hs hb hc hy,
      hm.markPen_map hs ha hc (by rw [← sub_add_sub_cancel E B A]; exact T.mul_mem hy hx)]
    have he : E - A = B - A + (E - B) := by abel
    rw [he, hm.mul (hs.valid ha) (hs.sub hb ha) (hs.sub hc hb) hx hy, add_assoc, add_sub_cancel]

lemma markPen_linear [T.BasicLaws] [C.Linear KB] (hl : W.MarkLinear D m) :
    (W.markPen m s U b).Linear where
  map_sca ha t := by
    rw [hm.markPen_map hs ha ha (by rw [sub_self]; exact Tower.scalar_mem _), sub_self]
    exact hl (hs.valid ha) t

lemma markPen_lexAt (hl : m.Lex D P) (ha : A ∈ U) (hb : A+d ∈ U)
    (hc : A+d+d ∈ U) (hd : d.Step) (hp : T.Pencil d x y) :
    (W.markPen m s U b).LexAt A d x y := by
  have h := hl (hs.valid ha) (hs.step ha hb) hd hp
  constructor
  · rw [Pen.col, hm.markPen_step hs ha hb hp.left, hm.markPen_step hs ha hb hp.right]
    exact h.mono
  · rw [Pen.col, Pen.row, hm.markPen_step hs ha hb hp.left,
      hm.markPen_step hs ha hb hp.right, hm.markPen_step hs hb hc hp.right,
      hm.markPen_step hs hb hc hp.left, ← add_assoc]
    exact h.exact

lemma markPen_exAt (hl : m.Lex D P) (hcvr : W.MarkCover D P m)
    (ha : A ∈ U) (hb : A+d ∈ U) (hc : A+d+d ∈ U)
    (hd : d.Step) (hp : T.Pencil d x y)
    (hne : (W.X (b+A)).full = ⊥ → (W.X (b+(A+d+d))).full = ⊥) :
    (W.markPen m s U b).ExAt A d x y := by
  refine (hm.markPen_lexAt hs hl ha hb hc hd hp).exAt ?_
  unfold Arr.Epi
  by_cases h : (W.X (b+A)).full = ⊥
  · refine le_antisymm (Arr.im_le_full _) ?_
    rw [Pen.tgt_row, markPen_obj, hne h]
    exact bot_le
  rw [Pen.tgt_row, markPen_obj, Pen.row, Arr.im_copair (by wt), Arr.im_neg,
    hm.markPen_step hs hb hc hp.right, hm.markPen_step hs hb hc hp.left,
    ← add_assoc b A d, ← add_assoc b, ← add_assoc b]
  exact hcvr (hs.valid ha) (hs.step ha hb) hd hp h

lemma markPen_rawLex [T.Laws] (hg : Pen.Grid s U) (hl : m.Lex D P) :
    (W.markPen m s U b).RawLex where
  toAct := hm.markPen_act hs
  lower h := hg.lower h
  step h hi := hg.step h hi
  exists_lex {i} hi := by
    have hd := (HMat.Step.axis i).rat_smul (show 0 ≤ (1:ℚ) from zero_le_one)
    obtain ⟨_, _, hp⟩ := T.exists_pencil hd
    refine ⟨_, _, _, one_pos, hp, fun A ha => ?_⟩
    have hb := hg.step ha hi zero_le_one
    exact hm.markPen_lexAt hs hl ha hb (hg.step hb hi zero_le_one) hd hp

lemma markPen_rawEx [T.Laws] (hg : Pen.Grid s U) (hl : m.Lex D P)
    (hcvr : W.MarkCover D P m)
    (hne : ∀ A ∈ U, ∀ B ∈ U, (W.X (b+A)).full = ⊥ → (W.X (b+B)).full = ⊥) :
    (W.markPen m s U b).RawEx where
  toAct := hm.markPen_act hs
  lower h := hg.lower h
  step h hi := hg.step h hi
  exists_ex {i} hi := by
    have hd := (HMat.Step.axis i).rat_smul (show 0 ≤ (1:ℚ) from zero_le_one)
    obtain ⟨_, _, hp⟩ := T.exists_pencil hd
    refine ⟨_, _, _, one_pos, hp, fun A ha => ?_⟩
    have hb := hg.step ha hi zero_le_one
    have hc := hg.step hb hi zero_le_one
    exact hm.markPen_exAt hs hl hcvr ha hb hc hd hp (hne A ha _ hc)

end WallRep.MarkLaws

section Intertwine

variable {W' : WallRep C J} {m' : MarkMap T C}
variable {f : HMat ℕ → C.Arr}

theorem MarkMap.Intertwine.markPen_homOn (h : m.Intertwine D P m' f)
    (hm : W.MarkLaws D P m) (hm' : W'.MarkLaws D P m')
    (hf : ∀ ⦃A⦄, D.Valid A → f A :ₒ W.X A ⟶ W'.X A)
    (hs : D.MarkSlice P s U b) :
    (W.markPen m s U b).HomOn (W'.markPen m' s U b) (fun A => f (b+A)) U where
  on ha := hf (hs.valid ha)
  natural ha hb hx := by
    rw [hm.markPen_map hs ha hb hx, hm'.markPen_map hs ha hb hx,
      ← h (hs.valid ha) (hs.sub hb ha) hx, add_assoc, add_sub_cancel]

end Intertwine

end OAI.NumberTheory.BSD.RADCOM
