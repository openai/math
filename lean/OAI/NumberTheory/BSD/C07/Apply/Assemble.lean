module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.LineFit
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceValid
public import OAI.NumberTheory.BSD.C04.Packet.Mode
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Assembling axial actions from Voices

On a family supported on positive diagonal widths, we assemble marker
actions from valid voices on positive lines (given Keys). Furthermore, the
conditions of commuting with the other axes and with the walls admit
plane-wise and shift-wise checks, respectively. Cover additionally needs
a pencil hypothesis.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Apply

open PktMode (axial)
open Set
open Herm (diag)

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

/-- Change of alphabet: each marker label becomes a mark section. -/
public structure Keys (E : Geo) (x : Axis) (M : MarkAlg) where
  read : M.Lbl Unit → MarkVal
  mem (a : M.Lbl Unit) : read a ∈ marks E (x.w a.qwt)
  one : read 1 = 1
  add {a b c : M.Lbl Unit} : a.AddRel b c → read c = read a + read b
  mul (a b : M.Lbl Unit) : read (a*b) = read a * read b
  scalar (r : Kalg) : read (M.scalar Unit r) = r • 1
  coprime {a b : M.Lbl Unit} : a.Pencil b → IsCoprime (read a) (read b)
  onto {q : ℚ} {s : MarkVal} : s ∈ marks E (x.w q) → ∃ a, a.qwt = q ∧ read a = s

variable {κ : Type} {i j : κ} {C : Stage}
variable {M : MarkAlg} {E : Geo} {x : Axis}

variable {X : Herm κ ℚ → C.Obj} {K : C.Scalars Kalg}

@[expose] public def Axial (X : Herm κ ℚ → C.Obj) : Prop :=
  ∀ ⦃A⦄, ¬ axial.PD A → Subsingleton (X A)

public theorem axial_of_wall [Finite κ] [C.Strict] {D : WallAct WallPos.weight X} {r}
    (h : PktMode.axial.WallOK D r) : Axial X :=
  fun _ ha => vol_eq_zero.mp (h.vol_zero ha)

private lemma eq_axial (hX : Axial X) {A B}
    {f g : X A ⟶ₒ X B} (step : PktMode.axial.PD A → PktMode.axial.PD B → f = g) :
    f = g := by
  by_cases hA : PktMode.axial.PD A
  · by_cases hB : PktMode.axial.PD B
    · exact step hA hB
    · have := hX hB; exact Subsingleton.elim ..
  · have := hX hA; exact Subsingleton.elim ..

/-- Line actions (raw data). -/
public abbrev Lines (X : Herm κ ℚ → C.Obj) :=
  ∀ (_ : κ) (f : ℚ → κ → ℚ), Voice (fun d => X (diag (f d)))

namespace Lines

variable (v : Lines X)

/-- Duet obtained on a plane. -/
@[expose] public def duet (i j : κ) (g : ℚ → ℚ → κ → ℚ) :
    Duet (fun d e => X (diag (g d e))) where
  a e := v i (g · e)
  b d := v j (g d)

@[expose] public def Valid (E : Geo) (K : C.Scalars Kalg) (x : Axis) : Prop :=
  ∀ {i f}, LineFit i f → (v i f).Valid E K x (Ioi 0)

@[expose] public def Concurrent (E : Geo) (K : C.Scalars Kalg) (x : Axis) : Prop :=
  ∀ {i j}, i ≠ j → ∀ g,
    (∀ ⦃e⦄, 0 < e → LineFit i (g · e)) →
    (∀ ⦃d⦄, 0 < d → LineFit j (g d)) →
    (v.duet i j g).Valid E K x x (Ioi 0) (Ioi 0)

@[expose] public def Shifts (E : Geo) (x : Axis) (S : GOp X X) : Prop :=
  ∀ {i f g r}, LineFit i f → LineFit i g → 0 ≤ r →
    (∀ d, diag (f d) + S.deg = diag (g (d+r))) →
    (v i f).Intertwines ((v i g).shift r) E x (Ioi 0)
      (fun _ => S.run _ _)

@[expose] public def Plays (k : Keys E x M) (m : AxisActions M X) : Prop :=
  ∀ {i f}, LineFit i f → ∀ {d d'}, 0 < d → 0 < d' →
    ∀ {a : M.Lbl Unit}, a.qwt = d'-d →
      (m i a).run (diag (f d)) (diag (f d')) = (v i f).op d d' (k.read a)

end Lines

variable {d d' : ℚ} {f : ℚ → κ → ℚ} {A B : Herm κ ℚ}
variable {v : Lines X} {m : AxisActions M X} {k : Keys E x M}

public theorem step (hf : LineFit i f) {a : M.Lbl Unit} (ha : a.qwt = d'-d) :
    diag (f d) + axisInc i a.wt = diag (f d') := by
  rw [a.wt_unit_eq, ha, ← hf.diag_sub, add_sub_cancel]

public theorem run_step (m : AxisActions M X) (hf : LineFit i f) {a : M.Lbl Unit} (ha : a.qwt = d'-d) :
    diag (f d) + (m i a).deg = diag (f d') := by rw [(m i).deg, step hf ha]

private lemma diagonal (hA : axial.PD A) :
    ∃ u : κ → ℚ, A = diag u ∧ ∀ i, 0 < u i := by
  refine ⟨_, (Herm.IsDiag.diag hA.width).symm, ?_⟩
  rw [← Herm.pd_diag_iff, Herm.IsDiag.diag hA.width]
  exact hA.pd

public theorem path (hA : axial.PD A) (i : κ) :
    ∃ f d, LineFit i f ∧ 0 < d ∧ A = diag (f d) := by
  classical
  obtain ⟨u,rfl,h⟩ := diagonal hA
  refine ⟨_,_, LineFit.update (fun j _ => h j), h i, ?_⟩
  rw [Function.update_eq_self]

public theorem path₂ (hA : axial.PD A) (hB : axial.PD B)
    {a : M.Lbl Unit} (h : A + axisInc i a.wt = B) :
    ∃ f d d', LineFit i f ∧ 0 < d ∧ 0 < d' ∧ a.qwt = d'-d ∧
      A = diag (f d) ∧ B = diag (f d') := by
  obtain ⟨f,d,hf,hd,rfl⟩ := path hA i
  let d' := d + a.qwt
  have ha : a.qwt = d'-d := (add_sub_cancel_left ..).symm
  rw [step hf ha] at h
  subst B
  exact ⟨_,_,_,hf,hd,hf.pd_iff.mp hB.pd,ha,rfl,rfl⟩

namespace Lines

/-! ## Construction -/

section

private lemma extend {α β : Type*} {g : α → β} (hg : Function.Injective g)
    {γ : β → Type*} [∀ b, Zero (γ b)] (s : ∀ a, γ (g a)) :
    ∃ t : ∀ b, γ b, ∀ a, t (g a) = s a := by
  have : ∀ b, ∃ t : γ b, ∀ a (e : g a = b), t = e ▸ s a := by
    intro b
    by_cases h : b ∈ range g
    · obtain ⟨a,rfl⟩ := h
      exact ⟨s a, fun a' e => by cases hg e; rfl⟩
    exact ⟨0, fun a e => False.elim (h ⟨a,e⟩)⟩
  choose t ht using this
  exact ⟨t,fun a => ht _ a rfl⟩

private structure Raw (v : Lines X) (k : Keys E x M) (i : κ) where
  op : M.Lbl Unit → GOp X X
  deg (a) : (op a).deg = axisInc i a.wt
  run {f : _} {d d' : _} (hf : LineFit i f) {a : M.Lbl Unit} (ha : a.qwt = d'-d) :
    (op a).run (diag (f d)) (diag (f d')) = (v i f).op d d' (k.read a)

private lemma raw (v : Lines X) (k : Keys E x M) (i : κ) : Nonempty (Raw v k i) := by
  classical
  let idx : {f // LineFit i f} × ℚ × ℚ → Herm κ ℚ × Herm κ ℚ :=
    fun (f,d,d') => (diag (f.val d), diag (f.val d'))
  have hi : Function.Injective idx := by
    rintro ⟨⟨f,hf⟩,d,d'⟩ ⟨⟨g,hg⟩,e,e'⟩ h
    have h₁ : f d = g e := Herm.diag_injective (Prod.mk.inj h).1
    have h₂ : f d' = g e' := Herm.diag_injective (Prod.mk.inj h).2
    have : d = e := by rw [← hf.live d, h₁, hg.live]
    have : d' = e' := by rw [← hf.live d', h₂, hg.live]
    have : f = g := funext fun x => by rw [hf.eq_update d x, hg.eq_update e x, h₁]
    subst_vars
    rfl
  choose t ht using fun a => extend hi (γ := fun p => (X p.1 ⟶ₒ X p.2))
    (fun (f,d,d') => (v i f.val).op d d' (k.read a))
  refine ⟨⟨fun a => GOp.create (axisInc i a.wt) (fun A B _ => t a (A,B)), fun a => rfl, ?_⟩⟩
  intro f d d' hf a ha
  rw [GOp.run_create _ _ (step hf ha)]
  exact ht a (⟨f,hf⟩,d,d')

namespace Raw

variable (r : Raw v k i) (hv : v.Valid E K x) (hX : Axial X)

private lemma inc (hf : LineFit i f) {a : M.Lbl Unit} (ha : a.qwt = d'-d) :
    diag (f d) + (r.op a).deg = diag (f d') := by rw [r.deg, step hf ha]

include hv hX

private lemma one : r.op 1 = 1 := by
  refine GOp.ext_on (by rw [r.deg]; simp) ?_
  intro A B h
  rw [r.deg] at h
  simp at h
  subst B
  refine eq_axial hX fun hA _ => ?_
  obtain ⟨f,d,hf,hd,rfl⟩ := path hA i
  have ha : (1 : M.Lbl Unit).qwt = d-d := by simp
  rw [r.run hf ha, k.one, (hv hf).one hd, GOp.run_one]

private lemma add {a b c : M.Lbl Unit} (s : a.AddRel b c) (A B) :
    (r.op c).run A B = (r.op a).run A B + (r.op b).run A B := by
  refine eq_axial hX fun hA hB => ?_
  by_cases h : A + axisInc i a.wt = B
  · obtain ⟨f,d,d',hf,hd,hd',ha,rfl,rfl⟩ := path₂ hA hB h
    have hb := (MarkAlg.Lbl.qwt_eq s.1).symm.trans ha
    have hc := (MarkAlg.Lbl.qwt_eq s.2.1).symm.trans ha
    rw [r.run hf ha, r.run hf hb, r.run hf hc, k.add s]
    exact (hv hf).add hd hd' (by rw [← ha]; exact k.mem _) (by rw [← hb]; exact k.mem _)
  · rw [GOp.off, GOp.off, GOp.off, add_zero]
    · rwa [r.deg, ← s.1]
    · rwa [r.deg]
    · rwa [r.deg, ← s.2.1]

private lemma zero {a : M.Lbl Unit} (h : a.val = 0) (A B) :
    (r.op a).run A B = 0 :=
  left_eq_add.mp (r.add hv hX (a := a) (b := a) (c := a) ⟨rfl,rfl,by simp [h]⟩ A B)

private lemma mul (a b : M.Lbl Unit) : r.op (a*b) = r.op a * r.op b := by
  apply GOp.ext_on (by rw [GOp.deg_mul, r.deg, r.deg, r.deg, MarkAlg.Lbl.wt_mul, map_add, add_comm])
  intro A B h
  by_cases hb : b.val = 0
  · rw [GOp.run_mul_right _ _ rfl, r.zero hv hX (by simp [hb]), r.zero hv hX hb, Hom.comp_zero]
  rw [r.deg] at h
  refine eq_axial hX fun hA hB => ?_
  obtain ⟨f,d,d',hf,hd,hd',hab,rfl,rfl⟩ := path₂ hA hB h
  let e := d + b.qwt
  have he : 0 < e := add_pos_of_pos_of_nonneg hd (MarkAlg.Lbl.qwt_nonneg hb)
  have hb' : b.qwt = e-d := (add_sub_cancel_left ..).symm
  have ha : a.qwt = d'-e := by
    rw [MarkAlg.Lbl.qwt_mul, hb'] at hab
    exact add_right_cancel (hab.trans (sub_add_sub_cancel d' e d).symm)
  rw [GOp.run_mul_right _ _ (r.inc hf hb'), r.run hf hab, r.run hf ha, r.run hf hb', k.mul]
  exact (hv hf).mul hd he hd' (by rw [← ha]; exact k.mem _) (by rw [← hb']; exact k.mem _)

end Raw
end

public theorem exists_plays (k : Keys E x M) (hX : Axial X) (hv : v.Valid E K x) :
    ∃ m : AxisActions M X, v.Plays k m := by
  let r i := Classical.choice (raw v k i)
  exact ⟨fun i => {
    op := (r i).op
    deg := (r i).deg
    one := (r i).one hv hX
    add := (r i).add hv hX
    mul := (r i).mul hv hX
  }, fun {i} _ hf _ _ _ _ _ ha => (r i).run hf ha⟩

/-! ## Linearity and covering -/

namespace Plays

variable (p : v.Plays k m) (hX : Axial X)
include p hX

public theorem linear (hv : v.Valid E K x) (i : κ) : (m i).Linear K := by
  intro r A
  refine eq_axial hX fun hA _ => ?_
  obtain ⟨f,d,hf,hd,rfl⟩ := path hA i
  have hs : (M.scalar Unit r).qwt = d-d := by simp
  have h1 : (1 : MarkVal) ∈ marks E (x.w (d-d)) := by
    simpa only [k.one, MarkAlg.Lbl.qwt_one, sub_self] using k.mem 1
  rw [p hf hd hd hs, k.scalar, (hv hf).smul hd hd r h1, (hv hf).one hd]
  rfl

public theorem cover (i : κ)
    (pen : ∀ {f}, LineFit i f →
      ∀ d, 0 < d → ∀ q, 0 < q →
      ∀ s ∈ marks E (x.w q), ∀ t ∈ marks E (x.w q), IsCoprime s t →
        ((v i f).op (d+q) (d+q+q) s).range ⊔ ((v i f).op (d+q) (d+q+q) t).range = ⊤) :
    (m i).Cover := by
  intro a b h A hpd
  unfold GOp.Cover
  by_cases hA : axial.PD A
  swap; · have := hX hA; exact Subsingleton.elim ..
  obtain ⟨f,c,hf,hc,rfl⟩ := path hA i
  let q := a.qwt
  have hq : 0 < q := h.qwt_pos
  obtain ⟨e,rfl⟩ : ∃ e, c = e+q := ⟨_,(sub_add_cancel ..).symm⟩
  obtain ⟨d,rfl⟩ : ∃ d, e = d+q := ⟨_,(sub_add_cancel ..).symm⟩
  have ha : a.qwt = d+q+q-(d+q) := (add_sub_cancel_left ..).symm
  have hb : b.qwt = d+q+q-(d+q) := h.qwt_eq.symm.trans ha
  have hb' : b.qwt = d+q-d := h.qwt_eq.symm.trans (add_sub_cancel_left ..).symm
  rw [← step hf ha, add_sub_cancel_right, ← step hf hb', add_sub_cancel_right,
    hf.pd_iff] at hpd
  have he := add_pos hpd hq
  rw [GOp.range_eq _ (run_step m hf ha), GOp.range_eq _ (run_step m hf hb),
    p hf he hc ha, p hf he hc hb]
  exact pen hf _ hpd _ hq _ (k.mem a) _ (show _ ∈ marks E (x.w a.qwt) by
    rw [h.qwt_eq]; exact k.mem _) (k.coprime h)

omit p in
public theorem of_run_ne {a : M.Lbl Unit} (hne : (m i a).run A B ≠ 0) :
    ∃ f d d', LineFit i f ∧ 0 < d ∧ 0 < d' ∧ a.qwt = d'-d ∧
      A = diag (f d) ∧ B = diag (f d') := by
  have h : A + (m i a).deg = B := of_not_not fun h => hne ((m i a).off h)
  rw [(m i).deg] at h
  apply path₂ _ _ h <;> exact of_not_not fun e => hne (by have := hX e; exact Subsingleton.elim ..)

/-! ## Concurrence -/

omit hX in
public theorem concurrent (hv : v.Valid E K x) (hm : m.Commuting) : v.Concurrent E K x := by
  intro i j _ g h₁ h₂
  refine ⟨nonempty_Ioi, nonempty_Ioi, fun he => hv (h₁ he), fun hd => hv (h₂ hd), ?_⟩
  intro d d' e e' s t hd hd' he he' hs ht
  obtain ⟨a,ha,rfl⟩ := k.onto hs
  obtain ⟨b,hb,rfl⟩ := k.onto ht
  have h := congrArg (fun u => u.run (diag (g d e)) (diag (g d' e'))) (hm i j a b).eq
  rwa [GOp.run_mul_right _ _ (run_step m (h₂ hd) hb),
    GOp.run_mul_right _ _ (run_step m (h₁ he) ha),
    p (h₁ he') hd hd' ha, p (h₂ hd) he he' hb,
    p (h₂ hd') he he' hb, p (h₁ he) hd hd' ha] at h

end Plays

private lemma plane (hA : axial.PD A) (hne : i ≠ j) :
    ∃ (g : ℚ → ℚ → κ → ℚ), ∃ d e,
      (∀ ⦃e⦄, 0 < e → LineFit i (g · e)) ∧
      (∀ ⦃d⦄, 0 < d → LineFit j (g d)) ∧
      0 < d ∧ 0 < e ∧ A = diag (g d e) := by
  classical
  obtain ⟨u,rfl,h⟩ := diagonal hA
  refine ⟨fun d e => Function.update (Function.update u i d) j e,
    u i, u j, ?_, ?_, h _, h _, by simp⟩
  · intro e he
    simp only [Function.update_comm hne]
    apply LineFit.update
    intro k _
    rw [Function.update_apply]
    split
    · exact he
    · exact h _
  · intro d hd
    apply LineFit.update
    intro k _
    rw [Function.update_apply]
    split
    · exact hd
    · exact h _

private lemma mute {a : M.Lbl Unit} (h : a.val = 0) (S : GOp X X) :
    Commute (m i a) S := by
  refine GOp.ext_on (by simp [add_comm]) fun _ _ _ => ?_
  rw [GOp.run_mul_right _ _ rfl, GOp.run_mul_right _ _ rfl,
    (m i).zero_val h, (m i).zero_val h, Hom.zero_comp, Hom.comp_zero]

public theorem Plays.commuting (p : v.Plays k m) (hX : Axial X) (hc : v.Concurrent E K x) :
    m.Commuting := by
  intro i j a b
  by_cases hij : i = j
  · subst j; exact (m i).commute ..
  by_cases za : a.val = 0
  · exact mute za _
  by_cases zb : b.val = 0
  · exact (mute zb _).symm
  refine GOp.ext_on (by simp [add_comm]) fun A B h => eq_axial hX fun hA _ => ?_
  obtain ⟨g,d,e,h₁,h₂,hd,he,rfl⟩ := plane hA hij
  let d' := d + a.qwt
  let e' := e + b.qwt
  have ha : a.qwt = d'-d := (add_sub_cancel_left ..).symm
  have hb : b.qwt = e'-e := (add_sub_cancel_left ..).symm
  have hd' : 0 < d' := add_pos_of_pos_of_nonneg hd (MarkAlg.Lbl.qwt_nonneg za)
  have he' : 0 < e' := add_pos_of_pos_of_nonneg he (MarkAlg.Lbl.qwt_nonneg zb)
  rw [GOp.deg_mul, ← add_assoc, run_step m (h₂ hd) hb, run_step m (h₁ he') ha] at h
  subst B
  rw [GOp.run_mul_right _ _ (run_step m (h₂ hd) hb),
    GOp.run_mul_right _ _ (run_step m (h₁ he) ha),
    p (h₁ he') hd hd' ha, p (h₂ hd) he he' hb, p (h₂ hd') he he' hb, p (h₁ he) hd hd' ha]
  exact (hc hij g h₁ h₂).comm hd hd' he he' (by rw [← ha]; exact k.mem _) (by rw [← hb]; exact k.mem _)

/-! ## Commutation with walls -/

public theorem Plays.shifts (p : v.Plays k m) {S : GOp X X}
    (h : ∀ i a, Commute (m i a) S) : v.Shifts E x S := by
  intro i f g r hf hg hr hfg d hd d' hd' s hs
  obtain ⟨a,ha,rfl⟩ := k.onto hs
  have ha' : a.qwt = d'+r-(d+r) := by rwa [add_sub_add_right_eq_sub]
  rw [Voice.shift_op, ← p hf hd hd' ha, ← p hg
    (add_pos_of_pos_of_nonneg hd hr) (add_pos_of_pos_of_nonneg hd' hr) ha',
    ← GOp.run_mul_right _ _ (run_step m hf ha), ← GOp.run_mul_right _ _ (hfg d), (h i a).eq]

private lemma shift_path {g : ℚ → κ → ℚ} (hf : LineFit i f) (hg : LineFit i g)
    (h : diag (f d) + A = diag (g d')) :
    ∃ r, r = A i i ∧ d' = d+r ∧ ∀ c, diag (f c) + A = diag (g (c+r)) := by
  have e := congrArg (fun M : Herm κ ℚ => M i i) h
  rw [Herm.add_apply, Herm.diag_diag, Herm.diag_diag, hf.live, hg.live] at e
  subst d'
  refine ⟨_,rfl,rfl, fun c => ?_⟩
  apply sub_left_injective (b := diag (g (d + A i i)))
  dsimp only
  rw [hg.diag_sub, ← h, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, hf.diag_sub]

public theorem Plays.comm (p : v.Plays k m) (hX : Axial X) {S : GOp X X}
    (h : v.Shifts E x S) (hn : 0 ≤ S.deg) (i a) : Commute (m i a) S := by
  by_cases z : a.val = 0
  · exact mute z _
  symm
  refine GOp.ext_on (by simp [add_comm]) fun A B ht => eq_axial hX fun hA hB => ?_
  obtain ⟨f,d,hf,hd,rfl⟩ := path hA i
  obtain ⟨g,e,hg,he,rfl⟩ := path hB i
  let d' := d + a.qwt
  have ha : a.qwt = d'-d := (add_sub_cancel_left ..).symm
  have hd' : 0 < d' := add_pos_of_pos_of_nonneg hd (MarkAlg.Lbl.qwt_nonneg z)
  rw [GOp.deg_mul, ← add_assoc, run_step m hf ha] at ht
  obtain ⟨r, hr, rfl, hfg⟩ := shift_path hf hg ht
  have hr' : 0 ≤ r := hr.symm ▸ Herm.diag_nonneg hn _
  have ha' : a.qwt = d'+r-(d+r) := by rwa [add_sub_add_right_eq_sub]
  rw [GOp.run_mul_right _ _ (run_step m hf ha), GOp.run_mul_right _ _ (hfg d),
    p hf hd hd' ha, p hg (add_pos_of_pos_of_nonneg hd hr') he ha']
  exact h hf hg hr' hfg hd hd' (by rw [← ha]; exact k.mem _)

end Lines
end OAI.NumberTheory.BSD.C07.Apply
