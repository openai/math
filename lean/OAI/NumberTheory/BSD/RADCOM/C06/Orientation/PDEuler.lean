module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Peer
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Product
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth

import OAI.NumberTheory.BSD.RADCOM.HMat.MaskAnalysis
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-! Euler polynomial under isomorphism and renaming. Positive definite domains. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

variable {s t : Finset ℕ} {σ : Equiv.Perm ℕ}

private lemma ren_onSet (h : AxisBij σ s t) (W : HMat ℕ) :
    (W.onSet s).ren σ = (W.ren σ).onSet t := by
  have e (i) : σ.symm i ∈ (s : Set ℕ) ↔ i ∈ (t : Set ℕ) :=
    ⟨fun hi => σ.apply_symm_apply i ▸ h.maps hi,fun hi => h.symm.maps hi⟩
  apply HMat.ext_apply
  intro i j
  classical
  rw [HMat.ren_equiv_apply,HMat.onSet_apply,HMat.onSet_apply,HMat.ren_equiv_apply]
  simp only [e]

namespace Eul
variable {p q : Poly (HMat ℕ)}

private lemma Pins_clip (hp : p.Pins s) (W : HMat ℕ) : p (W.onSet s) = p W :=
  hp.same fun _ _ ho => by rw [HMat.inner_onSet,(HMat.onSet_eq_self_coe ..).mpr ho]

lemma IsCone.ren_ext {D} (hd : IsCone s D)
    (hp : p.Pins s) (hq : q.Pins t) (h : AxisBij σ s t)
    (eq : ∀ W ∈ D, p W = q (W.ren σ)) (W : HMat ℕ) :
    p W = q (W.ren σ) := by
  rw [← Pins_clip hp, ← Pins_clip hq, ← ren_onSet h,
      (HMat.on_onSet_coe ..).ren_eq]
  refine hd.eq_on hp.ink (hq.ink.pull (.selectOn h.clr)) ?_ _ (HMat.on_onSet_coe ..)
  exact fun w hw => by rw [eq w hw, (hd.on hw).ren_eq]

end Eul

open Eul Sheet
namespace Pen

variable {T : Tower} {C : Sheet} [C.Linear KB] {F G : Pen T C}

lemma PD.fine (h : F.PD s) : F.Fine := ⟨h.ex,h.linear, h.nonempty⟩

variable [C.Length] [T.Laws]

lemma Peer.ep_rank (h : F.Peer G) : F.ep Ob.rk = G.ep Ob.rk := by
  obtain ⟨_,i⟩ := h.iso
  exact h.left.sound_true.iso_ep additiveOn_rank h.right.sound_true h.supp i

lemma Peer.rk (h : F.Peer G) {W} (hf : W ∈ F.dom) (hg : W ∈ G.dom) :
    (F.obj W).rk = (G.obj W).rk := by
  rw [← h.left.ex.ep_rank hf, ← h.right.ex.ep_rank hg,h.ep_rank]


lemma Fine.ep_rank_perm (f : F.Fine) (h : AxisBij σ s F.supp) (W : HMat ℕ) :
    (F.ren s σ).ep Ob.rk W = F.ep Ob.rk (W.ren σ) := by
  have g := f.rename h
  refine g.cone.ren_ext g.ex.shell_rank.pins f.ex.shell_rank.pins h (fun w hw => ?_) W
  rw [g.ex.ep_rank hw, f.ex.ep_rank hw.2,ren_obj]

lemma Peer.ep_rank_perm (f : F.Fine) (h : AxisBij σ s F.supp)
    (p : (F.ren s σ).Peer G) (W : HMat ℕ) :
    F.ep Ob.rk (W.ren σ) = G.ep Ob.rk W := by
  rw [← f.ep_rank_perm h, p.ep_rank]

lemma PD.ep (h : F.PD s) {W} (hw : W.PD s) :
    F.ep Ob.rk W = (F.obj W).rk :=
  h.ex.ep_rank (h.mem hw)

lemma PD.shell (h : F.PD s) : (F.ep Ob.rk).Shell s :=
  h.supp ▸ h.ex.shell_rank

lemma PD.sunny (h : F.PD s) : (F.ep Ob.rk).Sunny 0 := by
  apply Poly.Sunny.of_eps (HMat.diagId s)
  intro ε hε
  rw [zero_add]
  exact h.ex.sunny_rank (h.mem ((HMat.PD.diagId s).rat_smul hε))

lemma pd_cone (s) : IsCone s (pdDom s) :=
  (pd_domain _).cone ⟨_,.diagId _⟩

end Pen
end OAI.NumberTheory.BSD.RADCOM
