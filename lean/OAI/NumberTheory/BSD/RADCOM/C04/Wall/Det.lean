module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Word
public import OAI.NumberTheory.BSD.RADCOM.HMat.Span
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
/-- A closed domain supported on given axes, rays nonzero. -/
structure WallDom.On (D : WallDom) (s : Finset ℕ) : Prop extends D.Closed where
  valid {A} : D.Valid A → A.On s
  cols {v} : D.Ray v → v.Cols s
  ne {v} : D.Ray v → v ≠ 0

theorem WallDom.axes_on (s : Finset ℕ) (rw : Bool) : (axes s rw).On s :=
  ⟨axes_closed .., fun h => h.on, fun h => h.cols, fun h => h.ne⟩

namespace Wall

variable {J : Type} {p q : Wall J}

/-- Distinct walls: alternate labels, or independent rows
(given nonzero rows). -/
def Apart (p q : Wall J) : Prop := p.Alt q ∨ ¬ p.v.RowLE q.v

theorem Alt.apart (h : p.Alt q) : p.Apart q := Or.inl h

theorem apart_of_column {x : QCol ℕ} (hp : p.v * x ≠ 0) (hq : q.v * x = 0) :
    p.Apart q := by
  right
  rintro ⟨B,hB⟩
  exact hp (by rw [hB, QMat.mul_assoc, hq, QMat.mul_zero])

end Wall

class WallDetTheory : Prop extends WallFreezeTheory where
  grows {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ} {v : QRow ℕ}
      (h : W.IsDet D ℓ s c) (d : D.On s) (hv : D.Ray v) :
      W.Grows D ℓ v
  profile {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ} {v : QRow ℕ} {A : HMat ℕ}
      (h : W.IsDet D ℓ s c) (d : D.On s) (hv : D.Ray v)
      (hA : D.Valid A) (pd : A.PosDefOn s) :
      W.Profile D ℓ A v (A.span s v) (c * (A.restr s).detP / A.span s v)
  freeze_shape {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ}
      [ℓ.Strict] [Nontrivial J]
      {W' : WallRep C J} {p : Wall J} {f : HMat ℕ → C.Arr}
      (h : W.IsDet D ℓ s c) (d : D.On s)
      (hp : D.Step p) (fz : W.Freeze D p W' f) (t' : W'.Typed D) :
      W'.Regular D ℓ ∧ ∀ ⦃v⦄, D.Ray v → ¬ v.RowLE p.v → W'.Grows D ℓ v

namespace WallRep

alias IsDet.grows := WallDetTheory.grows
alias IsDet.profile := WallDetTheory.profile
alias IsDet.freeze_shape := WallDetTheory.freeze_shape

variable {J : Type} {C : Sheet} {W W' : WallRep C J} {D : WallDom}
  {ℓ : C.LocLen} {s : Finset ℕ} {c : ℝ} {f : HMat ℕ → C.Arr}
  {A H : HMat ℕ} {v : QRow ℕ} {p q : Wall J} {l : List (Wall J)} {U : C.Cut}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} {x y : T.A}

namespace IsDet

variable (h : W.IsDet D ℓ s c)
include h

theorem typed : W.Typed D := h.laws.typed

theorem nonzero [ℓ.Strict] (hA : D.Valid A) :
    (W.X A).full ≠ ⊥ ↔ c ≠ 0 ∧ A.PosDefOn s := by
  rw [Ne, ← ℓ.eq_zero_iff (h.isLocal hA), ← LocLen.obj, h.len hA, mul_eq_zero,
    HMat.detP_eq_zero, HMat.posDef_restr_iff]
  simp

theorem zero_of_not_posDef [ℓ.Strict] (hA : D.Valid A)
    (hn : ¬A.PosDefOn s) : (W.X A).full = ⊥ := by
  by_contra nz
  exact hn ((h.nonzero hA).mp nz).2

variable [WallDetTheory] (d : D.On s)
include d

theorem regular : W.Regular D ℓ where
  isLocal := h.isLocal
  shape hA hv := Or.inl (h.grows d hv hA)

variable [ℓ.Strict] [Nontrivial J]

theorem lex : W.Lex D :=
  (h.regular d).lex d.toClosed h.laws h.cover

theorem markLex [T.BasicLaws]
    (pc : D.MarkClosed P) (ps : D.MarkSteps P)
    (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m) :
    m.Lex D P :=
  (h.regular d).markLex d.toClosed h.laws h.cover pc ps ml mc

theorem mark_mono [T.BasicLaws]
    (pc : D.MarkClosed P) (ps : D.MarkSteps P)
    (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m)
    (hA : D.Valid A) (hH : P H) (hS : H.Step) (hne : H ≠ 0) (hp : T.Pencil H x y) :
    (m H A x).Mono := by
  obtain ⟨_,_,hv,ht,pos,e⟩ := ps hH hS hne
  exact (h.grows d hv hA).mark_mono d.toClosed h.isLocal h.laws h.cover pc ml mc
    hv ht pos e hA hH hS hp

theorem split
    (hA : D.Valid A) (pd : A.PosDefOn s)
    (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q)
    (e : p.t + q.t = A.span s p.v) :
    ((W.into p A).copair (W.into q A)).Iso := by
  have pr := h.profile d hp.ray hA pd
  rw [← e] at pr
  exact pr.split d.toClosed h.isLocal h.laws h.cover hA hp hq ha

theorem mono (hA : D.Valid A) (hp : D.Step p) : (W.d p A).Mono :=
  (h.grows d hp.ray).mono d.toClosed h.isLocal h.laws h.cover hA hp

theorem into_mono (hA : D.Valid A) (hp : D.Step p) : (W.into p A).Mono :=
  h.mono d (d.back hA hp) hp

theorem act_mono (hA : D.Valid A) (hl : D.Steps l) : (W.act l A).Mono := by
  induction l generalizing A with
  | nil => rw [act_nil]; wt
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := WallDom.steps_cons.mp hl
    have a := d.step hA hp
    rw [act_cons]
    exact (ih a hl).comp (h.mono d hA hp)
      ((h.typed.on hA hp).tgt.trans (h.typed.act d.toClosed a hl).src.symm)

theorem actInto_mono (hA : D.Valid A) (hl : D.Steps l) : (W.actInto l A).Mono :=
  h.act_mono d (d.backs hA hl) hl

theorem im_len (hA : D.Valid A) (hp : D.Step p) :
    ℓ (W.im p A) = c * ((A - p.wt).restr s).detP := by
  have a := d.back hA hp
  have e := (h.typed.into d.toClosed hA hp).src
  rw [im, ← h.len a, ← e]
  exact ℓ.arr_of_mono (h.into_mono d hA hp) (e.symm ▸ h.isLocal a)

theorem actInto_len (hA : D.Valid A) (hl : D.Steps l) :
    ℓ (W.actInto l A).im = c * ((A - Wall.weight l).restr s).detP := by
  have a := d.backs hA hl
  have e := (h.typed.actInto d.toClosed hA hl).src
  rw [← h.len a, ← e]
  exact ℓ.arr_of_mono (h.actInto_mono d hA hl) (e.symm ▸ h.isLocal a)

theorem freeze_lex (hp : D.Step p)
    (fz : W.Freeze D p W' f) (l' : W'.Laws D) : W'.Lex D :=
  (h.freeze_shape d hp fz l'.typed).1.lex d.toClosed l' (fz.cover d.toClosed hp h.laws l' h.cover)

theorem freeze_mono (hp : D.Step p)
    (fz : W.Freeze D p W' f) (l' : W'.Laws D)
    (hA : D.Valid A) (hq : D.Step q) (ha : q.Apart p) :
    (W'.d q A).Mono := by
  rcases ha with alt | ind
  · exact (fz.kills.alt hq alt.symm hA).mono
  · obtain ⟨r,g⟩ := h.freeze_shape d hp fz l'.typed
    exact (g hq.ray ind).mono d.toClosed r.isLocal l'
      (fz.cover d.toClosed hp h.laws l' h.cover) hA hq

variable [C.Coker]

theorem exists_freeze (hp : D.Step p) :
    ∃ W' f, W.Freeze D p W' f ∧ W'.Laws D :=
  (h.grows d hp.ray).exists_freeze d.toClosed h.isLocal h.laws h.cover hp

theorem cleans (hp : D.Step p) (hq : D.Step q) (ha : p.Apart q) :
    W.Cleans D p q := by
  intro A hA
  have b := d.back hA hp
  obtain ⟨V,g,fz,lv⟩ := h.exists_freeze d hq
  have m : (V.into p A).Mono := h.freeze_mono d hq fz lv b hp ha
  rw [← fz.ker hA, ← ker_comp ((h.laws.into d.toClosed hA hp).tgt.trans (fz.on hA).src.symm),
    fz.toHom.into_comm d.toClosed hA hp,
    m.ker_comp ((fz.on b).tgt.trans (lv.into d.toClosed hA hp).src.symm), fz.ker b]

theorem inf_im (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Apart q) :
    W.im p A ⊓ W.im q A = (W.into p A).map (W.im q (A - p.wt)) := by
  rw [← h.cleans d hp hq ha hA, map_comap]; rfl

theorem inf_len (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Apart q) :
    ℓ (W.im p A ⊓ W.im q A) = c * ((A - p.wt - q.wt).restr s).detP := by
  have b := d.back hA hp
  have u := h.laws.im_le d.toClosed b hq
  rw [h.inf_im d hA hp hq ha,
    ℓ.map_eq (h.into_mono d hA hp) ((h.isLocal b).of_le u)
      (by rw [(h.laws.into d.toClosed hA hp).src]; exact u),
    h.im_len d b hq]

theorem pairwise_cleans (hl : D.Steps l) (ha : l.Pairwise Wall.Apart) :
    l.Pairwise (W.Cleans D) :=
  ha.imp_of_mem fun hp hq => h.cleans d (hl _ hp) (hl _ hq)

theorem le_actInto_im (hA : D.Valid A) (hl : D.Steps l) (ha : l.Pairwise Wall.Apart) :
    U ≤ (W.actInto l A).im ↔ U ≤ (W.X A).full ∧ ∀ p ∈ l, U ≤ W.im p A :=
  h.laws.le_actInto_im d.toClosed hA hl (h.pairwise_cleans d hl ha) _

theorem meet_zero (hA : D.Valid A) (hl : D.Steps l) (ha : l.Pairwise Wall.Apart)
    (hn : ¬(A - Wall.weight l).PosDefOn s)
    (hu : U ≤ (W.X A).full) (hm : ∀ p ∈ l, U ≤ W.im p A) :
    U = ⊥ :=
  h.laws.meet_zero d.toClosed hA hl (h.pairwise_cleans d hl ha)
    (h.zero_of_not_posDef (d.backs hA hl) hn) hu hm

end IsDet

namespace IsStd

variable [WallDetTheory] [C.Length] {rw : Bool}
variable (h : W.IsStd s rw c)
include h

local notation "Da" => WallDom.axes s rw
local notation "ell" => Length.loc C
open OAI.NumberTheory.HeckeWeil.AR

theorem grows (hv : (Da).Ray v) : W.Grows Da ell v :=
  h.toDet.grows (WallDom.axes_on ..) hv

theorem profile (hv : (Da).Ray v) (hA : (Da).Valid A) (pd : A.PosDefOn s) :
    W.Profile Da ell A v (A.span s v) (c * (A.restr s).detP / A.span s v) :=
  h.toDet.profile (WallDom.axes_on ..) hv hA pd

theorem regular : W.Regular Da ell :=
  h.toDet.regular (WallDom.axes_on ..)

variable [C.Ranked] [Nontrivial J]

theorem lex : W.Lex Da :=
  h.toDet.lex (WallDom.axes_on ..)

theorem markLex [T.BasicLaws]
    (pc : (Da).MarkClosed P) (ps : (Da).MarkSteps P)
    (ml : W.MarkLaws Da P m) (mc : W.MarkCover Da P m) :
    m.Lex Da P :=
  h.toDet.markLex (WallDom.axes_on ..) pc ps ml mc

theorem mark_mono [T.BasicLaws]
    (pc : (Da).MarkClosed P) (ps : (Da).MarkSteps P)
    (ml : W.MarkLaws Da P m) (mc : W.MarkCover Da P m)
    (hA : (Da).Valid A) (hH : P H) (hS : H.Step) (hne : H ≠ 0) (hp : T.Pencil H x y) :
    (m H A x).Mono :=
  h.toDet.mark_mono (WallDom.axes_on ..) pc ps ml mc hA hH hS hne hp

theorem split
    (hA : (Da).Valid A) (pd : A.PosDefOn s)
    (hp : (Da).Step p) (hq : (Da).Step q) (ha : p.Alt q)
    (e : p.t + q.t = A.span s p.v) :
    ((W.into p A).copair (W.into q A)).Iso :=
  h.toDet.split (WallDom.axes_on ..) hA pd hp hq ha e

theorem mono (hA : (Da).Valid A) (hp : (Da).Step p) : (W.d p A).Mono :=
  h.toDet.mono (WallDom.axes_on ..) hA hp

theorem into_mono (hA : (Da).Valid A) (hp : (Da).Step p) : (W.into p A).Mono :=
  h.toDet.into_mono (WallDom.axes_on ..) hA hp

theorem act_mono (hA : (Da).Valid A) (hl : (Da).Steps l) : (W.act l A).Mono :=
  h.toDet.act_mono (WallDom.axes_on ..) hA hl

theorem actInto_mono (hA : (Da).Valid A) (hl : (Da).Steps l) : (W.actInto l A).Mono :=
  h.toDet.actInto_mono (WallDom.axes_on ..) hA hl

theorem im_len (hA : (Da).Valid A) (hp : (Da).Step p) :
    len (W.im p A) = c * ((A - p.wt).restr s).detP :=
  h.toDet.im_len (WallDom.axes_on ..) hA hp

theorem actInto_len (hA : (Da).Valid A) (hl : (Da).Steps l) :
    len (W.actInto l A).im = c * ((A - Wall.weight l).restr s).detP :=
  h.toDet.actInto_len (WallDom.axes_on ..) hA hl

theorem freeze_lex (hp : (Da).Step p)
    (fz : W.Freeze Da p W' f) (l' : W'.Laws Da) : W'.Lex Da :=
  h.toDet.freeze_lex (WallDom.axes_on ..) hp fz l'

theorem freeze_mono (hp : (Da).Step p)
    (fz : W.Freeze Da p W' f) (l' : W'.Laws Da)
    (hA : (Da).Valid A) (hq : (Da).Step q) (ha : q.Apart p) :
    (W'.d q A).Mono :=
  h.toDet.freeze_mono (WallDom.axes_on ..) hp fz l' hA hq ha

variable [C.Coker]

theorem exists_freeze (hp : (Da).Step p) :
    ∃ W' f, W.Freeze Da p W' f ∧ W'.Laws Da :=
  h.toDet.exists_freeze (WallDom.axes_on ..) hp

theorem cleans (hp : (Da).Step p) (hq : (Da).Step q) (ha : p.Apart q) :
    W.Cleans Da p q :=
  h.toDet.cleans (WallDom.axes_on ..) hp hq ha

theorem inf_im (hA : (Da).Valid A) (hp : (Da).Step p) (hq : (Da).Step q) (ha : p.Apart q) :
    W.im p A ⊓ W.im q A = (W.into p A).map (W.im q (A - p.wt)) :=
  h.toDet.inf_im (WallDom.axes_on ..) hA hp hq ha

theorem inf_len (hA : (Da).Valid A) (hp : (Da).Step p) (hq : (Da).Step q) (ha : p.Apart q) :
    len (W.im p A ⊓ W.im q A) = c * ((A - p.wt - q.wt).restr s).detP :=
  h.toDet.inf_len (WallDom.axes_on ..) hA hp hq ha

theorem pairwise_cleans (hl : (Da).Steps l) (ha : l.Pairwise Wall.Apart) :
    l.Pairwise (W.Cleans Da) :=
  h.toDet.pairwise_cleans (WallDom.axes_on ..) hl ha

theorem le_actInto_im (hA : (Da).Valid A) (hl : (Da).Steps l) (ha : l.Pairwise Wall.Apart) :
    U ≤ (W.actInto l A).im ↔ U ≤ (W.X A).full ∧ ∀ p ∈ l, U ≤ W.im p A :=
  h.toDet.le_actInto_im (WallDom.axes_on ..) hA hl ha

theorem meet_zero (hA : (Da).Valid A) (hl : (Da).Steps l) (ha : l.Pairwise Wall.Apart)
    (hn : ¬(A - Wall.weight l).PosDefOn s)
    (hu : U ≤ (W.X A).full) (hm : ∀ p ∈ l, U ≤ W.im p A) :
    U = ⊥ :=
  h.toDet.meet_zero (WallDom.axes_on ..) hA hl ha hn hu hm

end IsStd
end WallRep
end OAI.NumberTheory.BSD.RADCOM
