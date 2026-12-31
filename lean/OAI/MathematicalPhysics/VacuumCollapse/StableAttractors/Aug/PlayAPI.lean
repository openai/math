module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Plays on subintervals

Basic API of `Play.Same` (agreement, on the play's domain in
a time slab) and `Play.Reg` (regularity there); restricting
a solution to a smaller set of times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
public section
noncomputable section

open Set
open Source (Config)

variable {c : Config}

namespace Play

variable {p : Play c} {I J : Set ℝ} {E F : Type}

theorem lab_restrict (hs : J ⊆ I) : p.lab J ⊆ p.lab I :=
  image_mono fun _ h => ⟨h.1, hs h.2⟩

namespace Same

variable {x y u v : Run c E} (h : p.Same I x y)

theorem refl (x : Run c E) : p.Same I x x := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

section
include h

theorem symm : p.Same I y x := ⟨h.slots.symm, h.g.symm⟩

theorem trans (h' : p.Same I y u) : p.Same I x u :=
  ⟨h.slots.trans h'.slots, h.g.trans h'.g⟩

theorem mono (hs : J ⊆ I) : p.Same J x y :=
  ⟨h.slots.mono hs, h.g.mono (lab_restrict hs)⟩

theorem map (f : E → F) : p.Same I (x.map f) (y.map f) :=
  ⟨fun _ ht => congrArg (Desk.map f) (h.slots ht), fun _ ht => congrArg (f ∘ ·) (h.g ht)⟩

theorem add [Add E] (h' : p.Same I u v) : p.Same I (x+u) (y+v) :=
  ⟨fun _ t => congrArg₂ (·+·) (h.slots t) (h'.slots t),
    fun _ t => congrArg₂ (·+·) (h.g t) (h'.g t)⟩

theorem sub [Sub E] (h' : p.Same I u v) : p.Same I (x-u) (y-v) :=
  ⟨fun _ t => congrArg₂ (·-·) (h.slots t) (h'.slots t),
    fun _ t => congrArg₂ (·-·) (h.g t) (h'.g t)⟩

theorem neg [Neg E] : p.Same I (-x) (-y) := h.map (- ·)

theorem smul {R : Type} [SMul R E] (a : R) : p.Same I (a • x) (a • y) := h.map (a • ·)

end

end Same

end Play

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def Desk.piMap {ι : Type} (f : E →L[ℝ] F) :
    (ι → E) →L[ℝ] (ι → F) := .pi fun i => f.comp (.proj i)

@[expose] def Desk.mapL (f : E →L[ℝ] F) :
    Desk c E →L[ℝ] Desk c F := ((piMap f).prodMap f).prodMap (piMap f)

namespace Play.Reg

variable {p : Play c} {I J : Set ℝ} {k : ℕ} {x y : Run c E} (h : p.Reg I k x)

theorem zero : p.Reg I k (0 : Run c E) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => contDiffAt_const⟩

section
include h

theorem mono (hs : J ⊆ I) : p.Reg J k x :=
  ⟨fun _ ht => h.slots _ (hs ht), fun _ ht => h.g _ (lab_restrict hs ht)⟩

theorem lower {l : ℕ} (hl : l ≤ k) : p.Reg I l x :=
  ⟨h.slots.lower (by exact_mod_cast hl), h.g.lower (by exact_mod_cast hl)⟩

theorem map (f : E →L[ℝ] F) : p.Reg I k (x.map f) :=
  ⟨fun t ht => (h.slots t ht).clm (Desk.mapL f),
    fun t ht => (h.g t ht).clm (Desk.piMap f)⟩

theorem add (h' : p.Reg I k y) : p.Reg I k (x+y) :=
  ⟨fun t ht => (h.slots t ht).add (h'.slots t ht), fun t ht => (h.g t ht).add (h'.g t ht)⟩

theorem neg : p.Reg I k (-x) :=
  ⟨fun t ht => (h.slots t ht).neg, fun t ht => (h.g t ht).neg⟩

theorem sub (h' : p.Reg I k y) : p.Reg I k (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem smul {R : Type} [Monoid R] [DistribMulAction R E] [ContinuousConstSMul R E]
    [SMulCommClass ℝ R E] (a : R) : p.Reg I k (a • x) :=
  h.map (a • ContinuousLinearMap.id ℝ E)

end

end Play.Reg

namespace Play

variable {p : Play c} {I J : Set ℝ}

theorem Ok.mono (h : p.Ok I) (hs : J ⊆ I) : p.Ok J :=
  ⟨fun _ ht => h.pose _ (hs ht), fun _ hx => h.temporal _ (lab_restrict hs hx)⟩

theorem Sol.mono (h : p.Sol I) (hs : J ⊆ I) : p.Sol J :=
  ⟨h.reg.mono hs, h.ok.mono hs, h.wave.mono (lab_restrict hs), fun _ ht => h.slots _ (hs ht)⟩

end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
