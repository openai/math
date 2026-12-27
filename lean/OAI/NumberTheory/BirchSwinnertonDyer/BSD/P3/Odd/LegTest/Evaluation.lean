module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest.Fractions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest.Label

/-!
# Divisibility by a leg

Abstract form of the ring calculation. A meter evaluates sat operations in
a ring, charging shifts; it also evaluates phase coefficients. Suppose that

* shifts divide powers of `Mist.z`;
* the meter has marker operations agreeing with the global ones on the
  integral range;
* the integral jump discrepancies vanish modulo `ξ_j` on events where j
  is in range with the prescribed label.

Then any playing operation agrees with its scalar on a whole leg: the
discrepancy vanishes modulo the corresponding `ξ`, up to a power of p.
This follows after testing at primes of the central coefficient ring:
each selects one j and an ultrafilter of phases, allowing us to reduce
the rule on motions to integral jumps on selected events.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest

open CategoryTheory Filter _root_.MeasureTheory MeasureTheory
open SharedCat P2 P4 Common.Hodge Marker

variable {p : Nat.Primes}

universe u
variable {D T : Type*} [Category* D] [Preadditive D]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [IsDirectedOrder T]
variable {X : T ⥤ D} {O : Ops Qbar (Motion X X)} {C : Type u} [Ring C]

structure Meter (p : Nat.Primes) (O : Ops Qbar (Motion X X)) (C : Type*) [Ring C]
    extends Charge X C where
  mist : Mist p →+* C
  commute (e c) : Commute (mist e) c
  marks : Ops Qbar C

namespace Meter

variable (M : Meter p O C)

def Reads (x : Motion X X) (c : C) : Prop :=
  ∃ (d : T) (h : 0 ≤ d) (f : Sat X X d), f.motion = x ∧
    M.pay f = M.shift d h * c

structure Correct : Prop where
  shift (d h) : ∃ n : ℕ, M.shift d h ∣ M.mist (Mist.z p) ^ n
  proj (u I) : M.Reads (O.proj u I) (M.marks.proj u I)
  repl (u : Ori) (J) (h : J ≤ u.span) : M.Reads (O.repl u 1 J) (M.marks.repl u 1 J)
  tay (u x r) (hx : PInt p x) : M.Reads (O.tay u x r) (M.marks.tay u x r)

def forward (u x I J r j z s) :=
  M.marks.tay u x r * (M.marks.repl u 1 J - M.mist (wave j z)) *
    M.marks.proj u I * M.mist (event s)

def backwardJump (u : Ori) (x I J r j z s) :=
  M.marks.tay u.flip x r * (M.mist (wave j z) * M.marks.repl u 1 J - 1) *
    M.marks.proj u I * M.mist (event s)

def Jumps : Prop :=
  ∀ {u : Ori} {I J B x j s z}, I ≤ u.span → J ≤ u.span → I + B ≤ J →
    J.length ≤ B.fst → PInt p x → MeasurableSet s →
    (∀ q ∈ s, Real.exp (freqVal q j) ∈ B ∧ q.readRep x = (TiltInt.sharp z : Cp p)) →
    let gap := M.mist (wave j (pFlat p)) - p
    gap ∣ M.forward u x I J B.fst j z s ∧ gap ∣ M.backwardJump u x I J B.fst j z s

variable (correct : M.Correct) (jump : M.Jumps)
variable {S : Type*} [Ring S] (φ : C →+* S)
variable (H : O.Laws (· ≠ 0)) {a b : ℝ} {B : NonemptyInterval ℝ}

private theorem rule_of_pair (P : Ops Qbar S) (h : P.Laws (· ≠ 0)) (L : Qbar →+* S)
    (hc : ∀ a u z I, Commute (L a) (P.repl u z I))
    (hr : ∀ {u : Ori} {I J x}, I ≤ u.span → J ≤ u.span → I + B ≤ J →
      J.length ≤ B.fst → PInt p x →
      P.tay u x B.fst * (P.repl u 1 J - L x) * P.proj u I = 0 ∧
      P.tay u.flip x B.fst * (L x * P.repl u 1 J - 1) * P.proj u I = 0) :
    JumpRule P L (PGood p) B := by
  refine ⟨fun _ => pgood_natCast _, hc, ?_⟩
  intro u I J hi hj hij len _ _ x nz hx
  rw [← mul_assoc]
  rcases hx with hx | hx
  · exact (hr hi hj hij len hx).1
  have eq : P.repl u 1 J - L x = L x * (L x⁻¹ * P.repl u 1 J - 1) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ nz, map_one, one_mul, mul_one]
  have c : Commute (L x) (P.tay u x B.fst) := hc ..
  rw [eq, c.symm.left_comm, mul_assoc, ← h.tay_tay_flip u nz,
    mul_assoc, mul_assoc, ← mul_assoc _ _ (P.proj u I),
    (hr hi hj hij len hx).2, mul_zero, mul_zero]

include correct jump H

private lemma rule {j L} (lab : Label a b (φ.comp M.mist) B j L)
    (unit : ∀ d h, IsUnit (φ (M.shift d h)))
    {ψ} (settled : M.Settled φ ψ) :
    JumpRule (O.map ψ) L (PGood p) B := by
  have read (x : Motion X X) (c : C) (r : M.Reads x c) : ψ x = φ c := by
    obtain ⟨d,h,f,eq,r⟩ := r
    apply (unit d h).mul_left_cancel
    rw [← eq, ← settled, r, map_mul]
  apply rule_of_pair _ (H.map _)
  · intro y u z I
    refine M.settled_commute φ unit settled (L y) ?_ (O.repl u z I)
    exact fun c => lab.comm _ (fun x => ((M.commute x c).symm.map φ)) y
  intro u I J x hi hj hij len hx
  obtain ⟨s,z,ms,hr,hx',he⟩ := lab.tune hx
  have vanish {c} (h : M.mist (wave j (pFlat p)) - p ∣ c) : φ c = 0 := by
    obtain ⟨c, rfl⟩ := h
    have hp : φ (M.mist (wave j (pFlat p))) = p := lab.price
    rw [map_mul, map_sub, map_natCast, hp, sub_self, zero_mul]
  have tp (v) : (O.map ψ).tay v x B.fst = φ (M.marks.tay v x B.fst) :=
    read (O.tay v x B.fst) _ (correct.tay v x B.fst hx)
  have pp : (O.map ψ).proj u I = φ (M.marks.proj u I) :=
    read (O.proj u I) _ (correct.proj u I)
  have rp : (O.map ψ).repl u 1 J = φ (M.marks.repl u 1 J) :=
    read (O.repl u 1 J) _ (correct.repl u J hj)
  rw [tp, tp, rp, pp, ← hx', RingHom.comp_apply]
  rw [RingHom.comp_apply] at he
  obtain ⟨fwd,bwd⟩ := jump hi hj hij len hx ms hr
  simpa only [forward, backwardJump, map_mul, map_sub, map_one, he, mul_one]
    using And.intro (vanish fwd) (vanish bwd)

/-- Conclusion: an integral discrepancy vanishes on the leg up to p power.
We include the case β=0 with no sign constraint on the fee. -/
theorem pays (h : a ≤ b) {d} {f : Sat X X d} {z}
    (hf : O.Plays (PGood p) f.motion (band h) z)
    (g : Sat X X d) (e β : Mist p)
    (hz : ∀ q j, freqVal q j ∈ Set.Ico a b →
      (AInf.leg j (β q) : Cp p) = (AInf.leg j (e q) : Cp p) * q.readRep z)
    (hg : (β = 0 ∧ z = 0) ∨ (0 ≤ d ∧ g.motion = 1)) :
    ∃ n : ℕ, M.mist (Leg.xi p (Leg.band a b)) ∣
      p^n * (M.mist e * M.pay f - M.mist β * M.pay g) := by
  obtain ⟨ε,pos,test⟩ := hf.test
  let c := M.mist e * M.pay f - M.mist β * M.pay g
  suffices ∃ n : ℕ, M.mist (Leg.xi p (Leg.band a b)) ∣ M.mist (p^n) * c by
    simpa only [map_pow, map_natCast] using this
  apply detect _ M.commute
  intro Q hQ hx hp U _ φ φx ok
  obtain ⟨B,hB,len,j,L,lab⟩ :=
    exists_label Q (φ.comp M.mist) ok h hp hx φx pos
  have unit d h : IsUnit (φ (M.shift d h)) := by
    obtain ⟨n,c,hc⟩ := correct.shift d h
    refine (((M.central d h c).map φ).isUnit_mul_iff.mp ?_).1
    rw [← map_mul, ← hc, map_pow]
    exact lab.unit.pow n
  obtain ⟨ψ,settled⟩ := M.exists_map φ unit
  have eq := test B hB len ψ L (M.rule correct jump φ H lab unit settled)
  rw [show φ c = _ from map_sub φ _ _, map_mul, map_mul]
  rcases hg with ⟨zero, rfl⟩ | ⟨hd,one⟩
  · rw [map_zero] at eq
    rw [M.settled_zero φ unit settled _ eq, zero, map_zero, map_zero,
      mul_zero, zero_mul, sub_self]
  · rw [settled hd, settled hd, eq, one, map_one, mul_one,
      ((M.commute β _).map φ).eq, ((M.commute e _).map φ).left_comm]
    exact sub_eq_zero.mpr (congrArg _ (lab.read hz).symm)


end Meter

namespace Meter
variable {ι : Type*} {K : ι → Type u} [∀ i, Ring (K i)]
variable (m : ∀ i, Meter p O (K i))

def pi : Meter p O (∀ i, K i) where
  shift d h i := (m i).shift d h
  shift_zero := funext fun i => (m i).shift_zero
  shift_add h k := funext fun i => (m i).shift_add h k
  central d h x := funext fun i => ((m i).central d h (x i)).eq
  pay f i := (m i).pay f
  pay_id := funext fun i => (m i).pay_id
  pay_add f g := funext fun i => (m i).pay_add f g
  pay_comp f g := funext fun i => (m i).pay_comp f g
  pay_relax p f := funext fun i => (m i).pay_relax p f
  mist := RingHom.pi fun i => (m i).mist
  commute e x := funext fun i => ((m i).commute e (x i)).eq
  marks := {
    proj := fun u I i => (m i).marks.proj u I
    repl := fun u x I i => (m i).marks.repl u x I }

theorem pi_dvd {x y : ∀ i, K i} (h : ∀ i, x i ∣ y i) : x ∣ y := by
  choose c hc using h
  exact ⟨c, funext hc⟩

theorem pi_jumps (h : ∀ i, (m i).Jumps) : (pi m).Jumps := by
  intro u I J B x j s z hi hj hij len hx ms hr
  constructor
  · exact pi_dvd fun i => (h i hi hj hij len hx ms hr).1
  · exact pi_dvd fun i => (h i hi hj hij len hx ms hr).2

end Meter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest
