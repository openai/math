module

public import OAI.Geometry.Langlands.EF.Assembly.Outer.Fabric
import OAI.Geometry.Langlands.EF.DSLClosure
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Router semantics

Enumerate bus assignments and spills; each resulting consistency condition
is axis-local. This gives the price-test decomposition.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

abbrev Shape.Guess (d : Shape) := Workers d.s → d.Axis → d.Spill
abbrev Shape.Seed (d : Shape) := (d.s.Lane → d.Cable) × d.Guess

structure Fits (d : Shape) : Prop where
  bins : d.count * (src d.s * d.s.Q) ≤ (d.k * 2 + 2) * d.s.e
  aux : width d.Aux ≤ d.s.r * d.s.t
  seed : width d.Seed ≤ d.s.e / 2^d.m

namespace Fabric

variable {d : Shape} {α : Type} [Bits α]
  {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s}
variable (F : Fabric d p e)

def rail (c : d.Cmd) (a : d.Axis) (r : d.s.Lane → d.AxisWord)
    (w : Workers d.s) : BitVec d.s.r × d.Spill :=
  F.bundle (fun i => F.deliver ((c w).2 (d.num (.inl (a,i)))) (fun l => F.stripe i (r l)))

def tests (c : d.Cmd) (t : d.s.Lane → α) (u : d.Seed) :
    Test d.s d.k d.Aux where
  rail a r w := (F.rail c a r w).1
  side w := ((c w).1, fun i => F.deliver ((c w).2 (d.num (.inr i)))
    (fun l => F.sideways i (t l) (u.1 l)), u.2 w)
  mask a r := ∀ w, u.2 w a = (F.rail c a r w).2

theorem tests_eq (c : d.Cmd) (r : d.s.Lane → Rail d.s d.k) (t : d.s.Lane → α) (y) :
    ∑ᶠ b, iv (y = F.target c (fun l => (r l, t l)) b) =
    ∑ᶠ u, iv ((F.tests c t u).active r ∧ y = (F.tests c t u).args r) := by
  classical
  let := Fintype.ofFinite (d.s.Lane → d.Cable)
  let := Fintype.ofFinite d.Guess
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  let g : d.Guess := fun w a => (F.rail c a (fun l => r l a) w).2
  have active (x) : (F.tests c t (b,x)).active r ↔ x = g := by
    constructor
    · exact fun h => funext fun w => funext fun a => h a w
    · rintro rfl
      exact fun _ _ => rfl
  have args : (F.tests c t (b,g)).args r = F.target c (fun l => (r l, t l)) b := by
    funext w
    simp [Test.args, tests, target, store, rail, replies, F.axis, F.side, g]
  rw [Finset.sum_eq_single g]
  · simp [active, args]
  · intro x _ h
    simp [active, h]
  · simp

end Fabric

namespace Harness

variable {d : Shape} {α : Type} [Bits α]
  {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s} {F : Fabric d p e}

theorem router (H : Harness F) (h : Fits d)
    {run : File d.s × Prog d.s → ℤ}
    (ht : HasTag d.s.h d.s.h (d.s.r * d.s.t^4) (d.s.r * d.s.t^4) run) :
    Nonempty (Router d.s d.m d.k α p e run) := by
  let kit : Kit d.s d.k α d.Aux := {
    small := h.aux
    R := run ∘ F.decode
    tags := by
      obtain ⟨m, f, hm, hf, hrun⟩ := ht
      exact ⟨m, _, hm, hf.rewire ((F.decode_wire.comp .fst).pair .snd), fun _ => hrun _⟩
    link := H.link
    xv := H.xv
  }
  refine ⟨{
    layout := F.buckets
    small := h.bins
    β := d.Aux
    kit := kit
    enc := H.enc
    rewire := H.rewire
    legal := ?_
    eval := ?_
  }⟩
  · intro c t
    refine ⟨d.Seed, inferInstance, ?_, F.tests c t, fun r y => ?_⟩
    · rw [Bits.card]
      exact Nat.pow_le_pow_right (by decide) h.seed
    · refine ((H.spec c _ y).trans (F.tests_eq c r t y)).trans ?_
      congr 1
      funext i
      unfold iv
      split_ifs <;> rfl
  · intro c z
    unfold Kit.eval
    change (∑ᶠ y, H.link (H.enc c) z y * ∏ᶠ w, run (F.decode (y w))) = _
    simp_rw [H.spec]
    rw [← finsum_comp_equiv F.tie]
    classical
    let := Fintype.ofFinite (Workers d.s → d.Arg)
    let := Fintype.ofFinite (d.s.Lane → d.Cable)
    simp only [finsum_eq_sum_of_fintype, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [iv, F.decode_target]

end Harness

end OAI.Geometry.Langlands.EF.Assembly.Outer
