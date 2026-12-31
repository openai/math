module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.Dense

/-!
# Vertical stamps

Off the special parameter, a vertical stamp is trivial. Its dual carries
a vertical-divisor class: use the dual section as framing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.EStamp

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  (s : EStamp G)

def Vertical (t : Parameter G) : Prop :=
  ∀ ⦃A⦄ (x : X A), IsUnit (t.val x) → s.ideal.val x = ⊤

def sec : s.L.dual.sheaf.val.Sec := s.stamp.sec

lemma sec_inv : s.L.dual.sheaf.Inv s.sec := by
  intro A x y a h
  refine QC.happ_ext fun v => ?_
  obtain ⟨w, rfl⟩ := (s.L.sheaf.act_bij h).2 v
  exact (EQC.happ_act s.L.bund (EQC.unit G) h (s.sec.eval x) w).trans (s.e.app_act h w).symm

lemma sec_nonvanishing : s.sec.nonvanishing = s.ideal.good :=
  s.stamp.nonvanishing_sec

variable {s} {t : Parameter G} {u : Parameter H} {f : Y ⟶ X} (m : H.Map G f)

namespace Vertical

lemma pull (h : s.Vertical t) (a : u.Away t f) : (s.pull m).Vertical u :=
  fun _ x hx => h _ (a x hx)

lemma frame (h : s.Vertical t) ⦃A⦄ (x : X A) (hx : IsUnit (t.val x)) :
    s.L.dual.val.IsFrame (s.sec.eval x) := by
  have hm : (1 : A) ∈ s.ideal.val x := by rw [h x hx]; trivial
  obtain ⟨v, hv⟩ := hm

  exact .of_pair (LinearMap.flip LinearMap.id v) hv

variable (h : s.Vertical t)

def toVLine : VLine t := VLine.ofSec s.sec_inv h.frame

lemma extends_sec : h.toVLine.Extends s.sec := VLine.extends_ofSec ..

def toVDiv : VDiv t := h.toVLine.div

lemma effective : h.toVDiv.Effective := VDiv.effective_div.mpr ⟨_, h.extends_sec⟩

lemma toVDiv_pull (a : u.Away t f) :
    (h.pull m a).toVDiv = VDiv.pull m a h.toVDiv := by
  refine (VLine.div_eq_iff (h.pull m a).toVLine (h.toVLine.pull m a)).mpr
    ⟨Iso.refl _, fun _ x hx => ?_⟩
  exact ((h.pull m a).extends_sec x hx).symm.trans (h.extends_sec (f.app x) (a x hx))

lemma supp (ht : t.Regular) : h.toVDiv.supp = s.supp := by
  rw [toVDiv, h.extends_sec.supp ht]
  change s.sec.zeroSet = _
  rw [s.sec.zeroSet_eq, s.sec_nonvanishing]
  rfl

end Vertical
end OAI.NumberTheory.Langlands.AG.EStamp
