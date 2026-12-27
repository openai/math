module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Settings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Recombine

/-!
# Bicommutant corollary for band maps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open BSDSpec.Timepiece.Comb Trio Ramp

namespace Drama

variable [R.World] {A : Drama R z c p n} {K K' : Type}
variable {charts : K → Fob p} {charts' : K' → Fob p}

/-- A direction at a root, including labeling for the pair.
Lock the root cell subdivision but allow arbitrary leaf charts. -/
structure Ray (A : Drama R z c p n) where
  root : Axis z
  unit : Wet R p
  tip : Axis z
  leaf : Bool
  separate : root ≠ tip

def Needle.ray (u : A.Needle charts) (i : Bool) : A.Ray :=
  ⟨u.a (!i), (charts (u.k (!i))).wet R, u.a i, i, u.a.injective.ne (by cases i <;> decide)⟩

namespace Ray

/-- Basic operations: rewrites to the leaf, interval projections on the leaf. -/
inductive Basic : A.Ray → LM Bool (End (W R c n)) → Prop where
  | write {K : Type} {charts : K → Fob p} (u : A.Needle charts) (i a) :
      Basic (u.ray i) (u.slot.write i a)
  | strip {K : Type} {charts : K → Fob p} (u : A.Needle charts) (i a b) :
      Basic (u.ray i) ((A.frame charts u.a u.k).strip i a b)

variable (r s : A.Ray)

/-- Inspection principle for operations forced by commutation.
Demand it after adding spectators. -/
def Halo (x : LM Bool (End (W R c n))) : Prop :=
  ∀ {I : Type} (e : Bool ↪ I) (z : LM I (End (W R c n))),
    (∀ y, r.Basic y → Commute z (onAxes e y)) →
    Commute z (onAxes e x)

variable {r s}
variable {x y : LM Bool (End (W R c n))}

theorem Basic.halo (h : r.Basic x) : r.Halo x := fun _ _ k => k _ h

theorem Halo.mul (hx : r.Halo x) (hy : r.Halo y) : r.Halo (x*y) := by
  intro I e z h
  rw [map_mul]
  exact (hx e z h).mul_right (hy e z h)

/-- Recombination to the specified output band stays within Halo. -/
theorem recombine
    {G : Grid (End (W R c n))} {P : G.Pair} {u : ℝ} [Fintype J] {v : J → ℝ}
    {U : Slot P u} {V : ∀ j, Slot P (v j)}
    (D : Split U V) {i a}
    (h : r.Halo (U.write i a)) (k : ∀ j, r.Halo ((V j).write i a)) (j) :
    r.Halo (U.write i a * D.put j) :=
  fun e z t => D.commute_recombine (onAxes e) _ _ _ (h e z t) (fun l => k l e z t) j

private theorem setup (u : A.Needle charts) (v : A.Needle charts') {i j : Bool}
    (root : (u.ray i).root = (v.ray j).root) (wet : (u.ray i).unit = (v.ray j).unit)
    (ne : (u.ray i).tip ≠ (v.ray j).tip) :
    ∃ D w, ∃ (s : u.Setting D w (port i)) (t : v.Setting D w (star j)),
      (s.ride i).root = (t.ride j).root ∧ (s.ride i).tip ≠ (t.ride j).tip := by
  obtain ⟨D, w, s, t⟩ := u.settings v (i := i) (j := j) root wet ne
  refine ⟨D, w, s, t, (port_root i).trans (star_root j).symm, ?_⟩
  change port i i ≠ star j j
  rw [port_leaf, star_leaf]
  decide

variable (root : r.root = s.root) (wet : r.unit = s.unit) (ne : r.tip ≠ s.tip)
include root wet ne

theorem basic_commute (hx : r.Basic x) (hy : s.Basic y) :
    Commute (onAxes (port r.leaf) x) (onAxes (star s.leaf) y) := by
  rcases hx with ⟨u,i,a⟩ | ⟨u,i,a,b⟩ <;> rcases hy with ⟨v,j,c⟩ | ⟨v,j,c,d⟩
  · exact u.commute v root wet ne a c
  · obtain ⟨_, _, g, h, p, q⟩ := setup u v root wet ne
    exact (g.ride i).run_strip (h.ride j) p q a c d
  · obtain ⟨_, _, g, h, p, q⟩ := setup u v root wet ne
    exact ((h.ride j).run_strip (g.ride i) p.symm q.symm c a b).symm
  · obtain ⟨_, _, g, h, _, q⟩ := setup u v root wet ne
    exact (g.ride i).strip_strip (h.ride j) q a b c d

theorem halo_commute (hx : r.Halo x) (hy : s.Halo y) :
    Commute (onAxes (port r.leaf) x) (onAxes (star s.leaf) y) := by
  apply hy
  intro _ hy'
  exact (hx _ _ fun _ hx' => (basic_commute root wet ne hx' hy').symm).symm

/-- Unary commutation after fixing leaf indices. -/
theorem halo_blocks (hx : r.Halo x) (hy : s.Halo y) (a b c d) :
    Commute (x.block (twig (!r.leaf)) a b) (y.block (twig (!s.leaf)) c d) :=
  ((bridge r.leaf s.leaf).comm x y).mp (halo_commute root wet ne hx hy) a b c d

end Ray
end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
