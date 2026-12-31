module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tailor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Wheel

/-!
# Token wires at a drawer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

namespace Crown

lemma gate_show (c : Crown U o) {A B : Lab o.kit} (e : Gate A B)
    {g} (hg : A.Reps B e g) :
    ∀ᶠ n in U.f, ∀ f : Gate (A.seq n) (B.seq n), (∀ x, g n x = f x) →
      Shows n (c.gate e) ((c.belt n).gate f) := by
  have h := c.home
  subst U
  exact Cabinet.show_for _ (fun n => (c.belt n).functor) (o.enlarge.gate e) hg

lemma lace_show {K : LabelKit} {l : Loom K} (c : Crown U l.proto)
    {A B C : Lab l.proto.kit} (e : Gate (A.prod B) C) {g} (hg : (A.prod B).Reps C e g) :
    ∀ᶠ n in U.f, ∀ f : Gate ((A.seq n).prod (B.seq n)) (C.seq n), (∀ x, g n x = f x) →
      Shows n (lace l c e) ((c.belt n).mul _ _ ≫₉ (c.belt n).gate f) := by
  filter_upwards [showseq (c.mul A B) (c.gate e), c.shows_mul A B,c.gate_show e hg] with n k w v f eq
  exact k _ _ w (v f eq)

end Crown

abbrev Rollup (t : PosReal) (n : ℕ) := Wheel.mono (Slot t n)


namespace Crown
variable (c : Crown U o.proto) (t : PosReal)

lemma turn_show {A B : Lab o.kit} (g : Gate A B) {f} (h : A.Reps B g f) :
    ∀ᶠ n in U.f, ∀ e : Gate (A.seq n) (B.seq n), (∀ x, f n x = e x) →
      Shows n (turn o.loom c t g) ((c.belt n).gate ((Rollup t n).gate e)) := by
  filter_upwards [c.gate_show _ (o.reps_part_gate t g h)] with n k e eq
  exact k _ (fun x => funext fun _ => eq _)

lemma mix_show (A B : Lab o.kit) :
    ∀ᶠ n in U.f, Shows n (mix o.loom c t A B)
      ((c.belt n).mul _ _ ≫₉ (c.belt n).gate ((Rollup t n).join (A.seq n) (B.seq n))) :=
  (c.lace_show (l := o.loom) _ (o.reps_part_mul t A B)).mono fun _ h => h _ (fun _ => rfl)
end Crown

def splice (s : Slice) {n : ℕ} (h : s.OK n) (X : Lab finiteKit) :
    Gate (((Rollup s.lhs n).page X).prod ((Rollup s.rhs n).page X)) ((Rollup s.total n).page X) :=
  ⟨Slot.joinEquiv s h,trivial⟩

lemma Crown.tie_show (c : Crown U o.proto) (s : Slice) (A : Lab o.kit) :
    ∀ᶠ n in U.f, ∃ h : s.OK n,
      Shows n (tie o.loom c s A) ((c.belt n).mul _ _ ≫₉ (c.belt n).gate (splice s h (A.seq n))) := by
  have free : U.f ≤ atTop := c.home ▸ o.proto.free

  filter_upwards [s.eventually_OK.filter_mono free,c.lace_show (l := o.loom) _
    (o.reps_slotCombine s A)] with n ok h
  exact ⟨ok,h _ (fun _ => rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
