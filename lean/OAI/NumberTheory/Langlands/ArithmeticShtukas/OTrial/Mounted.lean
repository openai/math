module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Road
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Mounted assays
Identify excursion probes as chamber specializations, absolute to folded.
Any eligible excursion, even at a non-split prime. Terrain tags record applied turns.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

section Ray
omit [Arith.HaveSun] [GenericKit] [Wires.ExtensionKit]

def upward (s : Stage g.d.N) (I : Type) (m : ℕ) : Sweep I s.Packet :=
  ⟨ℕ, fun _ => UFrame.omega, fun _ n a => ↑((a.val * m + (m - 1) + 1) * n)⟩

lemma upward_escapes {m : ℕ} (hm : 0 < m) (L : Loupe I) : (upward s I m).Escapes L.frame :=
  .of_forall fun _ => Lags.ray (fun a : s.Packet => a.val * m + (m - 1)) fun _ _ h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h))

lemma upward_turns (m : ℕ) (i j) :
    Monotone ((upward s I m).turns i j ∘ s.pack) ∧
    ∀ a, 0 ≤ (upward s I m).turns i j (s.pack a) := by
  have h : Monotone ((upward s I m).turns i j) := by
    intro _ _ e
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right m e) (m - 1)) 1))
  exact ⟨h.comp s.pack_mono, fun _ => Int.natCast_nonneg _⟩

lemma upward_dvd {m : ℕ} (hm : 0 < m) (i j a) :
    (m : ℤ) ∣ (upward s I m).turns i j a := by
  apply Int.ofNat_dvd.mpr
  rw [add_assoc, Nat.sub_add_cancel hm, ← Nat.succ_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end Ray

variable (W : Pallas g) (S : Finset Nat.Primes)
    (τ : Hall.Fold W.T s.Axis)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (r : Excursion g W.T.K s I)
    (hd : r.d.p ∉ g.S₀)
    (k : Sweep I s.Packet)


variable (i : I) (n : s.Packet → ℤ)

def displacement :=
  g.lag s (r.roll i n)

def absoluteColor (a) :=
  g.clock.shift (displacement W r i n) (x.colors i a)

/-- Node chamber prescription.
Clock orders, species and tags at displacement by the pre-offset
then turns n. Absolute regularity when turns grow in order. -/
structure Mounted (t : Terrain (W.scope r.d hd) (fun _ => g.slot (W.scope r.d hd))) : Prop where
  species (a : g.d.High) :
    ((W.scope r.d hd).perm ^ n (s.pack a))
      ((g.perm (r.roll i n (s.pack a)))⁻¹ (g.d.highLetter a).factor) =
        (g.d.highLetter a).factor
  kernel (a) : g.frob (r.curr i a) = 1
  chamber (a) : a ∈ x.shape →
    g.clock.Chamber r.d.p (g.d.highFold (n ∘ s.pack)) (absoluteColor W x r i n a)
  regular :
    Monotone (n ∘ s.pack) → (∀ a, 0 ≤ n (s.pack a)) →
    ∀ a ∈ x.shape, g.d.Regular g.clock (absoluteColor W x r i n a)
  folded (a) :
    g.clock.fold r.d.p (g.d.highFold (n ∘ s.pack)) (absoluteColor W x r i n a) = t.colors a
  refold :
    displacement W r i n - (g.d.highFold (n ∘ s.pack)).lag r.d.p = g.lag s (r.pre i)
  mounts : Mounts t (g.lag s (r.pre i)) (x.colors i)
  slot (z b) : (t.venue.quake z).shape.order b = g.d.order
  step (z a) : (t.venue.quake z).shape.step a = (g.d.letter a).toStep g.n
  tag (z a) :
    t.venue.tag z (.inl a) =
      Tag.F ((g.d.highFold (n ∘ s.pack)).turn a) (FieldSetup.Coil.beta r.d.p)

variable [ScopeAPI W.T]

omit [ScopeAPI W.T] in
/-- E.g., for an upward sweep with step size equal to
the order of donor Frobenius. -/
lemma roll_kernel (offset : ∀ a, g.frob (r.pre i a) = 1)
    (mult : ∀ a, (orderOf (g.frob r.d.F) : ℤ) ∣ n a) (a) :
    g.frob (r.roll i n a) = 1 := by
  rw [Excursion.roll, Pi.mul_apply, Donor.frobs_apply, map_mul, offset, one_mul, map_zpow]
  exact orderOf_dvd_iff_zpow_eq_one.mp (mult a)

theorem mounted {U : UFrame I}
    (e : r.Eligible S U x) :
    ∀ᶠ i in U.f, ∀ j,
      Mounted W x r hd i (k.turns i j)
        ((direct W S τ x r hd k).site ⟨i,j⟩) := by
  have bounds : ∀ᶠ i in U.f, ∀ a ∈ x.shape,
      g.d.Range g.clock r.d.P (g.clock.shift (g.lag s (r.pre i)) (x.colors i a)) := by
    refine (eventually_all_finset x.shape).mpr fun a ha => ?_
    obtain ⟨t, lim, range⟩ := e.all a ha
    exact lim.eventually range.eventually
  filter_upwards [bounds, e.ok.kernel, e.ok.weave.stabilizes] with i hi ker stab
  intro j
  let n := k.turns i j
  have disp : displacement W r i n =
      g.lag s (r.pre i) + g.d.highLag r.d.p (n ∘ s.pack) := by
    rw [displacement, Excursion.roll, Config.lag_mul, Config.lag_frobs]
  have move (a) : absoluteColor W x r i n a =
      g.clock.shift (g.d.highLag r.d.p (n ∘ s.pack)) (g.clock.shift (g.lag s (r.pre i))
        (x.colors i a)) := by
    rw [absoluteColor, ClockData.shift_shift, disp]
  refine ⟨?_, ker, ?_, ?_, ?_, ?_, mounts _ _ _, fun _ => g.slot_order _, ?_, fun _ _ => rfl⟩
  · intro a
    show ((g.scope ..).perm ^ _) _ = _
    rw [Config.scope_perm, Excursion.roll, Pi.mul_apply, map_mul, Donor.frobs_apply, map_zpow,
      mul_inv_rev, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply _ (_⁻¹), mul_inv_cancel,
      Equiv.Perm.one_apply, Equiv.Perm.inv_eq_iff_eq]
    exact (stab a).symm
  · intro a ha
    rw [move]
    exact (hi a ha).chamber_shift le_rfl _

  · intro hm pos a ha
    rw [move]
    exact (hi a ha).regular.shift_highLag pos hm _
  · intro a
    exact r.fold_hue i n (x.colors i a)
  · rw [disp, Lists.lag_highFold, add_sub_cancel_right]
  · intro z a
    change (((g.d.letter _).map
      ((((W.scope r.d hd).perm ^ (g.d.highFold 0).turn a) : Equiv.Perm _) : _ → _)).toStep _) = _
    rw [show (g.d.highFold 0).turn a = 0 by cases a <;> rfl, zpow_zero]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
