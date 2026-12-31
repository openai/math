module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Beam
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Append
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate

/-!
# The two-price coupon on all sections at once

A single fresh pad works across all scenes. The slow choice of test-step index
can also be made uniform. Apply `Cloth.refund` already proved routewise;
the lower bound then meets the uniform upper bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World

open Oscillator Literal Assembly Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable [Engine] [Nontrivial N] {x : Raw p Ls} {a : Apt N} {h : Price}

section
open Vertical.World

variable {D : Stage p N κ} {w : Vertical.World D} {f : Loom Unit}
variable (C : Cloth w f) {m : Ω → ℕ}
local notation "d" => f.d ()
local notation "l" => f.lo ()
local notation "u" => f.hi ()
local notation "R" => toll l u h + toll l u (-h)
local notation "S" => C.pair a x h m 0

private lemma section_cost (hx : w.Rails x l u d)
    (hm : Tendsto m D.U atTop)
    (pay : (C.over 0).Afford S R)
    (fee : Ω → ℝ) (hf : ∀ᶠ n in D.U, fee n = C.fee n) :
    let v := (C.over 0).add _ pay.legal
    v.Fork a x l u d h (C.x ()) ∧
    (∀ z : ℝ, 0 < z → ∀ᶠ n in D.U,
      Append (D.c n) (w.k n) (v.k n) ∧
      Bounded (D.c n) (D.bg n) (w.k n) (v.k n)
        (fee n + (R-z/2)) (fee n + (R-z/2) + z)) := by
  intro v
  have := plus_law D
  have hv := le_add pay.legal
  have k : (C.over 0).Rails (C.x ()) l u d := by simpa using C.rails 0 ()
  obtain ⟨p₁,p₂⟩ := C.prices a h hx hm _ hv (has_add _)
  rw [add_zero] at p₁ p₂
  refine ⟨⟨(C.sight 0 ()).extend hv,k.extend hv,p₁,p₂⟩,fun z hz => ?_⟩
  have o := (k.live 0).isOpen
  have o' := (((hx.extend (C.le_over _)).sub k).live 0).isOpen
  filter_upwards [o,o',hf,C.bounded 0,pay (R+z/2) (by linarith),
    C.refund a h hx hm (R-z/2) (by linarith)] with n op op' he base cost lower
  have ap : Append (D.c n) (w.k n) ((C.over 0).k n) := by
    refine ⟨_, ?_, rfl⟩
    exact .iUnion fun | () => .span _ op _
  rw [he]
  refine ⟨ap.trans (.add ?_) Kit.sub_add cost.good cost.target,
    (lower.bounded (base.trans cost.bounded)).mono le_rfl (by linarith)⟩
  exact .union (.step _ op _ _) (.step _ op' _ _)

end

variable {A : Family p N κ} {l u d : ℝ}

lemma CanFork.side (hlt : l < u) (hout : 0 < l ∨ u < 0) :
    CanFork A a l u d h 0 := by
  intro w x hx
  let R := toll l u h + toll l u (-h)
  let f : Loom Unit := ⟨fun _ => l,fun _ => u,fun _ => d⟩
  obtain ⟨b⟩ := (inferInstance : Nonempty A.Route)
  obtain ⟨C⟩ := Cloth.nonempty (f := f) (w.via b) ⟨fun _ => hlt,fun _ => hout⟩
  -- The same pad in all sections.
  let P (r) : Cloth (w.via r) f := ⟨C.span,C.name,C.good,C.grows,C.fresh⟩
  let g : A.World :=
    ⟨(C.over 0).k,(C.over 0).good,by
      filter_upwards [Vertical.World.sub (C.le_over 0),w.safe] with _ k h _ hz
      exact k.osc.dom (h hz)⟩
  obtain ⟨m,hm,pay⟩ : ∃ m, Tendsto m A.U atTop ∧ g.Room (C.pair a x h m 0) R :=
    splice_room (S := fun i => C.pair a x h (fun _ => i) 0)
      (fun i r => (P r).pay_const a h (hx r) i)
  let v : A.World :=
    ⟨_, ((g.via b).add _ (pay b).legal).good, g.safe⟩
  have hf (r) : ∀ᶠ n in A.U, C.fee n = (P r).fee n := by
    filter_upwards [C.pad_good] with n hp
    change (C.pad n).cost _ = (C.pad n).cost _
    rw [hp.cost_eq,hp.cost_eq]
    rfl
  have k (r) := section_cost (a := a) (h := h) (P r) (hx r) hm (pay r) _ (hf r)
  refine ⟨v,fun z hz => ?_,C.x (),fun r => (k r).1⟩
  let lo n := C.fee n + (R-z/2)
  have t : ∀ᶠ n in A.U, ∀ i,
      Append (A.scene n i) (w.k n) (v.k n) ∧
      Bounded (A.scene n i) 1 (w.k n) (v.k n) (lo n) (lo n + z) :=
    uniform fun r => (k r).2 z hz
  exact t.mono fun _ h => ⟨_,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World
