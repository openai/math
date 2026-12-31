module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic

/-!
# Preservation of the horizontal symbol conditions

The pointwise estimate over a fiber lets us commute through the phase
modulation and then preserve the rates of envelopes. It also gives
propagation of costs over time and over horizontal patches.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet Set HarmonicTransfer.Frame
open scoped FastPack

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y}

/-! ## Cost bounds -/

section

variable {A : Cost} {z₀ : 𝓡}

namespace Vert

variable {u : Packet a → Packet b} {f : Packet a}

theorem wAt (h : Vert u) {y} (hy : y ∈ b.dom) {w : Wt}
    (hf : ∀ x ∈ a.dom, t x = t y → z x = z y → WAt f w x A) :
    WAt (u f) w y A :=
  fun l => h.point f hy fun x hx ht hz => hf x hx ht hz l

theorem wOver_local (h : Vert u) {R : Set X} {S : Set Y}
    (hf : WOver f tWeight R A)
    (hr : ∀ x y, t x = t y → z x = z y → y ∈ S → x ∈ R) :
    WOver (u f) tWeight S A := by
  intro y hy hs
  refine h.wAt hy fun x hx ht hz => ?_
  rw [tWeight, ← ht]
  exact hf x hx (hr x y ht hz hs)

theorem wOver (h : Vert u) (hf : WOver f tWeight univ A) :
    WOver (u f) tWeight univ A :=
  h.wOver_local hf fun _ _ _ _ _ => trivial

theorem wPatch (h : Vert u) (hf : WOver f tWeight (ZPatch z₀) A) :
    WOver (u f) tWeight (ZPatch z₀) A :=
  h.wOver_local hf fun x y _ hz hy => by
    change ZNear _ _ _
    rw [hz]
    exact hy

end Vert

namespace VertVia

variable {ι L : Type} [Fintype ι] [Nonempty ι] {site : L → ι → Packet a}
    {act : (Packet a → Packet a) → L → L} {u : L → Packet b} {r : L}

theorem wOver (h : VertVia site act u) (hr : ∀ i, WOver (site r i) tWeight univ A) :
    WOver (u r) tWeight univ A := by
  intro y hy _ l
  refine h.point r hy fun i x hx ht _ => ?_
  rw [tWeight, ← ht]
  exact hr i x hx trivial l

theorem wPatch (h : VertVia site act u)
    (hr : ∀ i, WOver (site r i) tWeight (ZPatch z₀) A) :
    WOver (u r) tWeight (ZPatch z₀) A := by
  intro y hy hyz l
  refine h.point r hy fun i x hx ht hz => ?_
  rw [tWeight, ← ht]
  refine hr i x hx ?_ l
  change ZNear _ _ _
  rw [hz]
  exact hyz

end VertVia

end

/-! ## Macroscopic packets -/

variable {width : Width}

namespace FVert

open TrigonometricField
variable {l : TrigonometricField a →L[𝓒] TrigonometricField b}

variable [Panel a] [Panel b]

theorem tenv_eq (h : FVert l) (f : TrigonometricField a) (i) :
    l (tenv i f) = tenv i (l f) := by
  refine TrigonometricField.ext (fun y hy => ?_)
  rw [tenv_apply _ _ hy]
  exact h.congr_mul _ _ hy _ fun x hx ht hz => by rw [tenv_apply _ _ hx, ht]

theorem zenv_eq (h : FVert l) (f : TrigonometricField a) (i) :
    l (zenv width i f) = zenv width i (l f) := by
  refine TrigonometricField.ext (fun y hy => ?_)
  rw [zenv_apply _ _ _ hy]
  exact h.congr_mul _ _ hy _ fun x hx ht hz => by rw [zenv_apply _ _ _ hx, hz]

end FVert

namespace Vert

variable {u : Packet a → Packet b} {f : Packet a}

theorem core (h : Vert u) (hf : Core width f) : Core width (u f) := by
  intro i y hy hn
  by_contra k
  apply hn
  rw [← norm_le_zero_iff]
  refine h.point f hy fun x hx _ hz => norm_le_zero_iff.mpr ?_
  by_contra hx'
  exact k (hz ▸ hf i x hx hx')

theorem silent (h : Vert u) (hf : Silent f) : Silent (u f) := by
  intro i y hy he
  exact norm_le_zero_iff.mp (h.point _ hy fun x hx ht _ =>
    norm_le_zero_iff.mpr (hf i x hx (ht.symm ▸ he)))

variable [Panel a] [Panel b]

theorem tSlow (h : Vert u) (hf : TSlow width f) : TSlow width (u f) := by
  obtain ⟨l, hl, he⟩ := h
  intro i
  rw [he, TrigonometricField.TSlow, ← hl.tenv_eq]
  exact hl.rate (fun _ _ => width.tRate) hl.dt (hf i)

theorem zSlow (h : Vert u) (hf : ZSlow width f) : ZSlow width (u f) := by
  obtain ⟨l, hl, he⟩ := h
  intro i
  rw [he, TrigonometricField.ZSlow, ← hl.zenv_eq]
  exact hl.rate (eRate width) hl.dz (hf i)

theorem isMacro (h : Vert u) (hf : Macro width f) : Macro width (u f) :=
  ⟨h.tSlow hf.t, h.zSlow hf.z, h.core hf.core⟩

theorem good (h : Vert u) (hf : Good width f) : Good width (u f) :=
  ⟨h.isMacro hf.macro, h.silent hf.silent, by rw [← h.star, hf.real]⟩

end Vert

namespace VertVia

variable {ι R : Type} [Fintype ι]
variable {site : R → ι → Packet a} {act : (Packet a → Packet a) → R → R}
variable {u : R → Packet b} {r : R}

theorem core (h : VertVia site act u) (hr : ∀ i, Core width (site r i)) :
    Core width (u r) :=
  h.via_sum (fun _ p => .sum fun i _ => p i) fun i _ hm => hm.core (hr i)

theorem silent (h : VertVia site act u) (hr : ∀ i, Silent (site r i)) :
    Silent (u r) :=
  h.via_sum (fun _ p => .sum fun i _ => p i) fun i _ hm => hm.silent (hr i)

variable [Panel a] [Panel b]

theorem tSlow (h : VertVia site act u) (hr : ∀ i, TSlow width (site r i)) :
    TSlow width (u r) :=
  h.via_sum (fun _ p => .sum fun i _ => p i) fun i _ hm => hm.tSlow (hr i)

theorem zSlow (h : VertVia site act u) (hr : ∀ i, ZSlow width (site r i)) :
    ZSlow width (u r) :=
  h.via_sum (fun _ p => .sum fun i _ => p i) fun i _ hm => hm.zSlow (hr i)

theorem isMacro (h : VertVia site act u) (hr : ∀ i, Macro width (site r i)) :
    Macro width (u r) :=
  h.via_sum (fun _ p => .sum fun i _ => p i) fun i _ hm => hm.isMacro (hr i)

theorem good (h : VertVia site act u) (hr : ∀ i, Good width (site r i)) :
    Good width (u r) :=
  h.via_sum (fun _ p => .sum fun i _ => p i) fun i _ hm => hm.good (hr i)

end VertVia
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
