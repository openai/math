module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Settlement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Tall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sailcloth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Coast

/-!
# The shallow input and the fee, at any prime
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Canister.Crown
open Probe P3 Vol Paired Local Parity _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Canister Filling Strict Renewal

variable {P : Probe.{0}} {p : Nat.Primes}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {r : Radius p} {j : ℕ} {S : ℤ → ℝ}

variable [P.Saturated] (b : Crown r j A S)
local notation "σ" => std b.V.R
local notation "d" => b.V.blocks.d σ

lemma due_zero (mild : ∀ i, IsNilpotent (show End _ from b.V.blocks.p i - 𝟙 _)) :
    b.Due 0 := by
  have nil i : IsNilpotent (pivotMap σ d i - 1) := by
    change IsNilpotent (show End _ from (Blocks.ofD σ d).p i - 𝟙 _)
    rw [Blocks.ofD_d]
    exact mild i
  have c : Clay p _ b.toll :=
    b.woven.clay (b.V.isDiff.d_sq _) nil b.zero b.fits p.prop
  exact ⟨c.kill, fun x => (x.unique c).trans (sub_zero _).symm⟩

lemma due_at {x} (v : Windmill.Vary p σ d (split σ b.ref) (-x)) : b.Due x :=
  let a := variation p.prop b.rapid b.zero v (b.V.isDiff.d_sq _) b.woven.near.close.symm b.fits
  ⟨a.1, a.2 _⟩

end BSD.P4.Canister.Crown

namespace BSD.P4.Tilt
open Common Graph Strict Landing Parity Filling Basin Soundings

variable {Y : Primary} {ι : Type} [Fintype ι] {B : Basin}
  {Q : Quorum B Y ι} {p : Nat.Primes}
  {b : (p : Nat.Primes) → Module.Basis ι ℚ_[p] (Y.tangent p)}
  {g : B.Gravel} {s : Soundings} {r : Radius p} {S : Finset Nat.Primes}
  {ice : Iceberg Y p (b p)}

/-- Correction, paid only at primes outside S. -/
def credit (Y : Primary) (S : Finset Nat.Primes) (p : Nat.Primes) : ℝ :=
  ((if p ∈ S then 0 else (Y.obj.crys p).valuation : ℤ) : ℝ) * Real.log p

variable {Ω : Finset Nat.Primes} {d : ℤ → ℝ}
  {H : B.Harbor Y s S Ω r d}

lemma price (H : B.Harbor Y s S Ω r d) (flow : Y.obj.Flow)
    (t : Canister.Plan r (jump p) (g.raft Y p d).slot)
    (mem : p ∈ S → t.e = 1) :
    DepthPrice t (credit Y S p) := by
  by_cases hp : p ∈ S
  · rw [credit, ite_eq_left hp, Int.cast_zero, zero_mul]
    intro u hu
    obtain ⟨t', hi⟩ := (Soundings.eventually_ge (fun _ => u) (fun _ => hu)).exists
    exact ⟨_, hi p, t'.poly p, t'.slow p,
      fun b m => b.due_zero fun i => m i (congrFun (mem hp) i)⟩
  · rw [credit, ite_eq_right hp]
    obtain rfl : d = 0 := funext fun i => (H.l i).trans (s.depth_nonmem hp)
    intro u hu
    obtain ⟨S', h₁, h₂, h₃, price⟩ := Windmill.sail
      ⟨B, S, H.guard, p, hp, Y, H.entry, _, B.spare_live, B.spare_fresh⟩ flow (g.lane Y p)
      (h:=Y.height) (fun _ => rfl) _ _ (H.broad.shift B Y 0) u hu
    exact ⟨_, h₁, h₂, h₃, fun b _ => b.due_at (price b).some⟩

lemma High.pays (hi : High ice g r s) (flow : Y.obj.Flow)
    (t : Q.Tuned b) (M : Maritime H g)
    {δ} (sprays : Sprays B H.sup_guard H.hp H.sup_entry ice δ) :
    ∃ f, Floatage M.bench.mooring ice.n δ (fare M Q + credit Y S p) f := by
  obtain ⟨T, good, mem⟩ := hi.recipe M Q
  exact settlement (treasury M Q) (hi.knows t M sprays) good (price H flow T mem)

lemma transfer (Q : Quorum B Y ι) :
    -(Y.obj.thawIx (insert p S) p (fun i => (Q.ms i).z p) (b p) : ℝ) * Real.log p +
      credit Y S p =
    -(Y.obj.thawIx S p (fun i => (Q.ms i).z p) (b p) : ℝ) * Real.log p := by
  rw [Coeff.thawIx, Coeff.thawIx, ite_eq_left (Finset.mem_insert_self ..), sub_zero,
    Finset.erase_insert_eq_erase, credit, Int.cast_sub]
  ring

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
