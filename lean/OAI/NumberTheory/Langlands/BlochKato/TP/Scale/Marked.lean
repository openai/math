module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Drift

/-!
# Marks on homogeneous cycles via vanishing of low-ball obstruction
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function
open scoped DC

variable {R : Type} [Ring R]
variable {V X : DC R}
variable {B : Ball R V}

variable {W : Window B X}

namespace Ball.Drift

theorem cycle_correct (p : B.Drift V) {i : ℤ}
    (h : (p.dot 1).cx.Van (i+1)) {v} (hv : V.d v ∈ B.b 1) :
    ∃ y ∈ V.cycles i, V.p i v - y ∈ B.b 1 := by
  let S := p.dot 1
  let x : S.cx := ⟨V.d v,hv⟩
  have hx : S.cx.d x = 0 := Subtype.ext (V.dd v)
  obtain ⟨z,hz,k⟩ := S.cx.exists_primitive i rfl
    (S.cx.pp_self (i+1) x) (S.cx.p_cycle _ hx) (h.elim _ _)
  refine ⟨V.p i v - z.val,DC.mem_cycles.mpr ⟨?_,?_⟩,?_⟩
  · have : V.p i z.val = z.val := congrArg Subtype.val hz
    rw [map_sub,V.pp_self,this]
  · have : V.d z.val = V.p (i+1) (V.d v) := congrArg Subtype.val k
    rw [map_sub,V.dp,this,sub_self]
  · rw [sub_sub_cancel]
    exact z.property

theorem pure_cycles (p : B.Drift V) {i : ℤ} (h : (p.dot 1).cx.Van (i+1)) :
    B.Pure (V.cycles i) where
  hz_mem a v hv :=
    ⟨(p.z a).homog hv.1,(p.z a).cycle hv.2⟩
  cover {d} hd {v} hv := by
    obtain ⟨w,k⟩ := B.cover hd v
    have dx := p.d_mem k
    rw [map_sub,hv.2,zero_sub,Submodule.neg_mem_iff,p.d_hz,B.hz_min_iff hd] at dx
    obtain ⟨y,hy,e⟩ := p.cycle_correct h dx
    exact ⟨y,hy,by
      have k' := p.p_mem i k
      rw [map_sub,hv.1,p.p_hz] at k'
      simpa only [map_sub,sub_add_sub_cancel] using Submodule.add_mem _ k' ((B.hz_min_iff hd).mpr e)⟩

end Ball.Drift

namespace Window.Walk

variable (p : W.Walk V X) {i : ℤ}
include p

theorem pigment_cycles (h : (p.drift.dot 1).cx.Van (i+1)) :
    W.pigment (V.cycles i) = X.cycles i := by
  apply le_antisymm
  · rintro _ ⟨v,⟨hv,dv⟩,rfl⟩
    exact ⟨p.tip.homog (Subtype.ext hv),p.tip.cycle (Subtype.ext dv)⟩
  · intro x hx
    obtain ⟨v,rfl⟩ := W.surj x
    have : V.d v ∈ B.b 1 := (W.eq_zero _).mp ((p.d_π v).symm.trans hx.2)
    obtain ⟨y,hy,k⟩ := p.drift.cycle_correct h this
    have r := p.rep_p i (W.rep_one v)
    rw [hx.1] at r
    exact (r.change (w := y) (by simpa [intReal_one] using Submodule.neg_mem _ k)).pigment
      (p.drift.pure_cycles h) Den.one hy

end Window.Walk
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
