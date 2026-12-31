module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tab.ShelfSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tab.VolumeSize
public import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Small and unrestricted venues
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [VerticalSystem] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

open Cardinal

variable {κ : Cardinal.{0}}

omit [VerticalSystem] [HaveSun] in
lemma bits_small (h : LargeCard κ) (n) : bits n < κ := by
  induction n with
  | zero =>
    exact aleph0_lt_continuum.trans (h.cof_gt.trans_le (Ordinal.cof_ord_le κ))
  | succ n ih => exact h.strongLimit.2 ih

omit [VerticalSystem] [HaveSun] in
lemma stocked {U : UFrame ℕ} : Tab 0 (Stack.sg U Bank) := Tab.stack _ (fun _ => Tab.shelf)

omit [VerticalSystem] [HaveSun] in
lemma stock_size {U : UFrame ℕ} (h : LargeCard κ) : (Stack.sg U Bank).SizeLE κ where
  obj := le_trans stocked (bits_small h _).le
  arr s t := le_trans (Tab.tickets _ (fun _ => Tab.gates) s t) (bits_small h _).le

namespace Booth

variable {b : Booth d E} {S : Story.Schedule}
variable [Trimmed B.R] [QAPI]

theorem Valid.spacious (h : b.Valid S) (hr : B.R.Abounds) :
    ∃ v : Venue b, v.Valid S ∧ v.Spacious := by
  have : Nonempty E := h.press.nonempty.to_subtype
  obtain ⟨R,f,t,m,s,w,c,r⟩ := QAPI.all hr h.problem
  exact ⟨⟨R,m,w⟩, ⟨h,s,t,(fun p _ _ => c p _ _),(fun s _ _ _ => r s _ _)⟩,
    ⟨c,fun a => r _ _ _ a⟩⟩


theorem Valid.small (h : b.Valid S) (hr : B.R.Abounds)
    (hk : LargeCard κ) (hR : B.R.SizeLE κ) :
    ∃ v : Venue b, v.Valid S ∧ v.R.SizeLE κ := by
  classical
  have : Nonempty E := h.press.nonempty.to_subtype
  let sites (p : E) (A) (x : Σ s : (d.raw E).stack, Scripts p s) : b.W.T p A :=
    if eqn : b.L.sensorRow x.1 = A then
      eqn ▸ b.take p (Scripts.project x.2)
    else 0
  let rays (s : (d.raw E).stack) (x : Catalog s × ℝ) :=
    b.ray s (d.path E (Catalog.act x.1)) x.2
  have hs (p A) : #(Set.range (sites p A)) ≤ κ :=
    mk_range_le.trans <| le_trans
      (stocked.next.next.sigma fun _ =>
        Tab.many fun _ => Tab.many fun _ => Tab.volume _ _)
      (bits_small hk 3).le
  have hq (s) : #(Set.range (rays s)) ≤ κ :=
    mk_range_le.trans <| le_trans
      ((Tab.catalog _).prod Tab.real.next.next)
      (bits_small hk 3).le
  obtain ⟨R,f,t,k,m,hstr,w,c,r⟩ := QAPI.small hr h.problem hk hR (stock_size hk)
    (fun p A => Set.range (sites p A)) (fun s => Set.range (rays s)) hs hq
  refine ⟨⟨R,m,w⟩, ⟨h,hstr,t,fun p s x => c p _ _ ⟨⟨s,x⟩, ?_⟩, ?_⟩, k⟩
  · unfold sites
    rw [dite_eq_left rfl]
  intro s g hl cost cap
  obtain ⟨z,rfl⟩ := hl.named
  exact r _ _ _ ⟨(z,cost),rfl⟩ cap

end Booth

omit [VerticalSystem] [HaveSun] in
lemma ample {A : Base} [A.Regular] : A.R.Abounds := by
  let e := Infinite.natEmbedding Nat.Primes
  exact ⟨_,fun i j h => A.coprime_prime (e.injective.ne h)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
