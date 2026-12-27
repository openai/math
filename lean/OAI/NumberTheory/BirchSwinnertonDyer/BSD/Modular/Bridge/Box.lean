module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Hecke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Shallow

/-!
# Boxes: tame-level and optional new condition

Fix a finite set `S` of primes; the box conditions are at `q ∈ S`, `q ≠ p`.
There may also be **one** new sign condition. These are precisely the
conditions for which we will have the cofreedom needed in patching.
We also set up the ball action at `p` used for measuring depth.

## Contents

* `LocalComm`: local equivariance; respects level conditions
* `Box`, `Box.Valid`, `Box.Has`
* `ballAct`: action of the principal congruence subgroup
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge

open Auto
open Nat (Primes)

variable {V : Type*} [AddCommGroup V] [DistribMulAction G V]
  {p q : Primes} {S : Finset Primes}

/-- Action as additive endomorphism. -/
def shift : G →* AddMonoid.End V := DistribMulAction.toAddMonoidEnd G V

@[simp] lemma shift_apply (g) (x : V) : shift g x = g • x := rfl

/-- Intertwining the local action at a place. -/
def LocalComm (q : Primes) (f : AddMonoid.End V) : Prop :=
  ∀ g x, f (here q g • x) = here q g • f x

namespace LocalComm

variable {f : AddMonoid.End V}

lemma map_hereK (h : LocalComm q f) (g) (x : V) :
    f (hereK q g • x) = hereK q g • f x := h (includeK q g) x

lemma map_weyl (h : LocalComm q f) (x : V) :
    f (weyl q • x) = weyl q • f x := by
  rw [weyl, mul_smul, h.map_hereK, diagL, h, mul_smul]

lemma map_trK (h : LocalComm q f) (x : V) :
    f (trK q x) = trK q (f x) := by
  simp only [trK_apply, map_add, map_sum, mul_smul, unip, h.map_hereK]

lemma fixed (h : LocalComm q f) {L} {x : V} (hx : FixedAt q L x) :
    FixedAt q L (f x) := by
  intro g hg
  rw [← h.map_hereK, hx g hg]

lemma new (h : LocalComm q f) {x : V} (hx : NewAt q x) :
    NewAt q (f x) :=
  ⟨h.fixed hx.fixed, by rw [← h.map_trK, hx.tr, map_zero],
    by rw [← h.map_weyl, ← h.map_trK, hx.trW, map_zero]⟩

lemma of_shift (g : G) (hg : g q = 1) : LocalComm q (shift (V := V) g) := by
  intro k x
  simp only [shift_apply, ← mul_smul]
  have : Commute (here q k) g := here_commute (by simp [hg])
  rw [this.eq]

end LocalComm

/-- Tame-level conditions, with at most one new sign condition.
The `K q` outside the scope (inside primes of a given `p`, `S`)
are irrelevant. -/
structure Box where
  K (q : Primes) : LocalLevel q
  fresh : Option (Primes × ℤ)

namespace Box

variable {b : Box} {x y : V}

/-- Conditions on the level at 3 and on the prime with new condition.
For use when `p,3 ∈ S`. -/
structure Valid (b : Box) (p : Primes) (S : Finset Primes) : Prop where
  marker : prime3 ≠ p → b.K prime3 ≤ neat prime3
  fresh (q : Primes) (σ : ℤ) : b.fresh = some (q, σ) →
    q ∈ S ∧ q ≠ p ∧ q ≠ prime3 ∧ b.K q = iw q ∧ (σ = 1 ∨ σ = -1)

/-- Vector satisfies the level and new conditions. -/
structure Has (b : Box) (p : Primes) (S : Finset Primes) (x : V) : Prop where
  fixed (q : Primes) : q ∈ S → q ≠ p → FixedAt q (b.K q) x
  fresh (q : Primes) (σ : ℤ) : b.fresh = some (q, σ) → NewAt q x ∧ weyl q • x = σ • x

namespace Has

@[simp] lemma zero : b.Has p S (0 : V) where
  fixed := by simp
  fresh := by simp

lemma add (hx : b.Has p S x) (hy : b.Has p S y) :
    b.Has p S (x+y) where
  fixed q h e := (hx.fixed q h e).add (hy.fixed q h e)
  fresh q σ t :=
    ⟨(hx.fresh q σ t).1.add (hy.fresh q σ t).1,
      by rw [smul_add, smul_add, (hx.fresh q σ t).2, (hy.fresh q σ t).2]⟩

lemma neg (hx : b.Has p S x) : b.Has p S (-x) where
  fixed q h e := (hx.fixed q h e).neg
  fresh q σ t := ⟨(hx.fresh q σ t).1.neg, by rw [smul_neg, smul_neg, (hx.fresh q σ t).2]⟩

lemma smul {R : Type*} [DistribSMul R V] [SMulCommClass G R V] (hx : b.Has p S x)
    (r : R) : b.Has p S (r • x) where
  fixed q h e := (hx.fixed q h e).smul r
  fresh q σ t :=
    ⟨(hx.fresh q σ t).1.smul r, by rw [smul_comm _ r, (hx.fresh q σ t).2, smul_comm σ r]⟩

lemma map_on (hx : b.Has p S x) (hb : b.Valid p S) (f : AddMonoid.End V)
    (hf : ∀ q ∈ S, q ≠ p → LocalComm q f) :
    b.Has p S (f x) where
  fixed q h e := (hf q h e).fixed (hx.fixed q h e)
  fresh q σ t := by
    obtain ⟨h,e,_⟩ := hb.fresh q σ t
    exact ⟨(hf q h e).new (hx.fresh q σ t).1,
      by rw [← (hf q h e).map_weyl, (hx.fresh q σ t).2, map_zsmul]⟩

lemma map (hx : b.Has p S x) (f : AddMonoid.End V)
    (hf : ∀ g : G, ∀ y, f (g • y) = g • f y) : b.Has p S (f x) :=
  let h (q) : LocalComm q f := fun _ _ => hf _ _
  { fixed := fun q a e => (h q).fixed (hx.fixed q a e)
    fresh := fun q σ t => ⟨(h q).new (hx.fresh q σ t).1,
      by rw [← hf, (hx.fresh q σ t).2, map_zsmul]⟩ }

lemma translate (hx : b.Has p S x) (hb : b.Valid p S) (g : G)
    (hg : ∀ q ∈ S, q ≠ p → g q = 1) : b.Has p S (g • x) :=
  hx.map_on hb (shift g) fun q a e => LocalComm.of_shift g (hg q a e)

end Has

/-- Subgroup of vectors satisfying the conditions. -/
def vectors (b : Box) (p : Primes) (S : Finset Primes) : AddSubgroup V where
  carrier := {x | b.Has p S x}
  zero_mem' := Has.zero
  add_mem' := Has.add
  neg_mem' := Has.neg

@[simp] lemma mem_vectors : x ∈ b.vectors p S ↔ b.Has p S x := Iff.rfl

end Box

/-- Action of the group at `p` used to measure depth
(via `B.Shallow`). -/
def ballAct (p : Primes) :
    (LocalLevel.ball p 2).sub →* AddMonoid.End V :=
  (shift.comp (hereK p)).comp (LocalLevel.ball p 2).sub.subtype

lemma ballAct_apply (g) (x : V) :
    ballAct p g x = hereK p g • x := rfl

lemma shallow_ball_map {n} {x : V} (hx : B.Shallow p (ballAct p) n x)
    (f : AddMonoid.End V) (hf : LocalComm p f) :
    B.Shallow p (ballAct p) n (f x) :=
  hx.map f fun g _ => ⟨g, (hf.map_hereK _ _).symm⟩

lemma shallow_ball_translate {n} {x : V} (hx : B.Shallow p (ballAct p) n x)
    (g : G) (hg : g p = 1) :
    B.Shallow p (ballAct p) n (g • x) :=
  shallow_ball_map hx _ (LocalComm.of_shift g hg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge
