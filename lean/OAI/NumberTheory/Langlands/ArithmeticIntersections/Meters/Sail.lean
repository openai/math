module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Bills
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TokenFuse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Wave pricing of bills
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Patchwork
open scoped Ac
open Directed

namespace Sail

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {N : Type}
variable (p : Scene C (RayStar N) good)
variable {U V : C} {X Y : Type} [Finite X] [Finite Y]

/-- Matrix probe across a duration ending at zero time. -/
def wave (H : ℝ) (m : X → Y → Mor U V) (b : Probe p.data X) (t : Probe p.data Y) :=
  p.arrow (.leaf U (-H) 0) (.leaf V 0 0) (fun xy => m xy.1 xy.2) *
    b.pull Prod.fst * t.pull Prod.snd

lemma labels {X' Y' : Type} [Finite X'] [Finite Y']
    (u : good U) (v : good V) {H} (hH : 0 ≤ H)
    (m : X → Y → Mor U V) (e : X' ≃ X) (d : Y' ≃ Y)
    (b : Probe p.data X) (t : Probe p.data Y) :
    (wave p H (fun x y => m (e x) (d y)) (b.pull e) (t.pull d)).price =
      (wave p H m b t).price := by
  rw [← Probe.price_pull_equiv (e.prodCongr d) (wave p H m b t)]
  unfold wave
  rw [Probe.pull_mul,Probe.pull_mul, p.pull_arrow (Scene.runs_leaf u v (by simpa) _),
    ← Probe.pull_comp, ← Probe.pull_comp, ← Probe.pull_comp, ← Probe.pull_comp]
  rfl

lemma vert_end (u : good U) (v : good V) {H} (hH : 0 ≤ H) (g : X → Mor U V) :
    p.vert (-H) (p.arrow (.leaf U 0 0) (.leaf V H 0) g) =
      p.arrow (.leaf U (-H) 0) (.leaf V 0 0) g := by
  rw [p.vert_arrow (-H) (Scene.runs_leaf u v hH g)]
  change p.arrow (.leaf U (0 + -H) 0) (.leaf V (H + -H) 0) g = _
  rw [zero_add,add_neg_cancel]

lemma priced {w} (A : Block (p.canvas w)) (u : good A.lower.space.port)
    (v : good A.upper.space.port) {H} (hH : 0 ≤ H)
    (b : Probe p.data A.lower.space.abc) (t : Probe p.data A.upper.space.abc)
    (c d : ℝ)
    (hb : p.vert (-H) (p.window A.lower) = b.shift c)
    (ht : p.window' A.upper = t.shift d) :
    (p.tariff w).p H A =
      (wave p H (fun x y => A.matrix x y) b t).price + ↑(c+d) := by
  change (p.bill H A).price = _
  rw [← p.price_vert (-H), Scene.bill, p.vert_mul,p.vert_mul,
    vert_end p u v hH, p.vert_pull,p.vert_pull,
    hb,p.vert_vert]

  rw [add_neg_cancel,p.vert_zero, ht, Probe.pull_shift, Probe.pull_shift,
    Probe.mul_shift,Probe.mul_shift, Probe.shift_mul, Probe.price_shift, Probe.price_shift,
    EReal.coe_add]
  rw [add_assoc]
  rfl

lemma runic (u : good U) (v : good V) {H} (hH : 0 ≤ H)
    (m : X → Y → Mor U V) (b : Probe p.data X) (t : Probe p.data Y) :
    wave p H (fun x y => (tRUnit U).hom ≫ₐ m x y ≫ₐ (tRUnit V).inv) b t =
      wave p H m b t := by
  let A := Ports.leaf U (-H) 0 ⊗ₚ Ports.one
  let B := Ports.leaf V 0 0 ⊗ₚ Ports.one
  let g : X × Y → Mor A.obj B.obj :=
    fun z => (tRUnit U).hom ≫ₐ m z.1 z.2 ≫ₐ (tRUnit V).inv
  have a : A.At (-H) 0 := .pair .leaf .one
  have a' : B.At 0 0 := .pair .leaf .one
  have non := neg_nonpos.mpr hH
  have run : Runnable good A B g := by
    refine ⟨.pair (.leaf u) .one,.pair (.leaf v) .one, fun _ => .forward fun i j => ?_⟩
    rwa [(a i).1,(a' j).1]
  refine congrArg (fun z => z * b.pull Prod.fst * t.pull Prod.snd) ?_
  exact (p.arrow_fuse run a a').trans (p.arrow_rewire
    (Scene.runs_leaf u v non _) (.runit _) (.symm (.runit _)))

open Classical in
lemma diag (u : good U) (v : good V) {H} (hH : 0 ≤ H)
    (f : Mor U V) (b t : Probe p.data X) :
    (wave p H (fun x y => if x = y then f else 0) b t).price =
      (b*t).price + p.through H f := by
  let j : X → X × X := fun x => (x,x)
  let g : X → Mor U V := fun _ => f
  have mat : (fun z : X × X => if z.1 = z.2 then f else 0) = gather j g := by
    funext z
    rcases z with ⟨x,y⟩
    dsimp only
    symm
    split
    · rename_i eq
      subst y
      exact gather_single x rfl (fun _ hk ne => (ne (congrArg Prod.fst hk)).elim)
    · rename_i ne
      apply gather_zero
      exact fun _ h => (ne ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))).elim

  unfold wave
  rw [mat, ← p.push_arrow (Scene.runs_leaf u v (neg_nonpos.mpr hH) g),
    ← Probe.projection, ← Probe.projection, Probe.price_push,
    ← Probe.pull_comp, ← Probe.pull_comp,
    ← vert_end p u v hH g,
    p.arrow_through H hH u v f,p.vert_scalar,
    show Prod.fst ∘ j = id from rfl, show Prod.snd ∘ j = id from rfl,
    Probe.pull_id,Probe.pull_id,mul_assoc, Probe.price_scalar_mul,add_comm]

end Sail
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
