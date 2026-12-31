module

public import OAI.NumberTheory.Langlands.BlochKato.TP.IPCStir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway

/-!
# Promoting light representatives by wands and mixing
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
open Studio

variable {R : Type} [Ring R]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D] {F : Fabric R D}
variable {a : Dust F} {f : F.A.End} {c t u : D}

theorem Wand.rep_light (w : a.Wand f) (l : a.Lit t) (l' : a.Lit u)
    (k : F.Carries F f c) (e : t + c ≤ u)
    {d v x} (hd : Den d) (hv : l.lightWin.Rep d v x) :
    l'.lightWin.Rep d (k.Wmap e v) ((w.carriesX k).Wmap e x) := by
  rw [l'.light_rep hd]
  rw [l.light_rep hd] at hv
  exact w.rep_w (k.w e) hv

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric R (HD I K)}
variable {a : Dust F} {s : F.Spin} {t : HD I K}

theorem Stir.fixed_light (h : a.Stir s) (l : a.Lit t) {d v x} (hd : Den d)
    (hv : l.lightWin.Rep d v x) (e : (s.mix I.e).f v.val = v.val) :
    (h.spinX.mix I.e).f x.val = x.val := by
  have k := s.acts_all I.e (fun _ => .e)
  have r := (h.wand I.e).rep_light l l k (add_zero t).le hd hv
  rw [show k.Wmap (add_zero t).le v = v from Subtype.ext e] at r
  exact congrArg Subtype.val (r.unique hv hd)

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
