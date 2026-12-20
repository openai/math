module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total

/-!
# Period epimorphism criterion via intersection codimension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh}


local notation "R" p:arg d:arg => Ob.tensorLeft (Coh.Place.tape (Coh.place W p) d)

theorem charge_im_codim {A} {f : W.C.Arr} (hs : f.src = A) :
    W.charge f.im = W.charge.codim A f.ker :=
  hs ▸ eq_sub_of_add_eq (W.charge.arr_add_ker f)

theorem epi_iff_charge {B} {f : W.C.Arr} (ht : f.tgt = B) (tor : W.Tor B) :
    f.Epi ↔ W.d B ≤ W.charge f.im := by
  rw [Arr.Epi, ht, ← W.charge_full]
  constructor
  · intro e; rw [e]
  · intro le
    exact W.eq_of_charge_le (by wt) le_rfl (by rw [tor.cut (by wt),tor.cut le_rfl]) le

variable [W.Here] {F : W.C.RF} {ι : Type} {A : ι → Box} {w : ℝ}
  (ok : F.Valid) {p : Nat.Primes}

include ok

theorem red_joint_ker [Fintype ι] [Nonempty ι] (d : ℝ) :
    ((W.place p).redArr d (F.joint A w)).ker =
    Finset.univ.inf' Finset.univ_nonempty fun i ↦
      ((W.place p).redArr d (F.eval (A i) w)).ker := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ (fun i _ ↦ ?_)
    exact ((ok.ker_arr_joint_iff (R p d) A w _).mp le_rfl).2 i
  · apply (ok.ker_arr_joint_iff (R p d) A w _).mpr
    have l (i : ι) :=
      Finset.inf'_le (fun i ↦ ((W.place p).redArr d (F.eval (A i) w)).ker) (Finset.mem_univ i)
    exact ⟨(l (Classical.arbitrary ι)).trans (by
      change _ ≤ ((W.place p).red d (F.T w)).full
      wt), l⟩

theorem localEpi_period_iff [Fintype ι] [Nonempty ι] {h : ℝ} (part : Box.Period p h A)
    (bun : ∀ i, W.Bundle (F.S (A i) w))
    (rk : ∀ i, W.r (F.S (A i) w) = F.ρ * (A i).mass) :
    (W.place p).LocalEpi (F.joint A w) ↔
    F.ρ * (h * logPrime p) ≤ W.charge.codim ((W.place p).red 1 (F.T w))
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        ((W.place p).redArr 1 (F.eval (A i) w)).ker) := by
  have b := (W.bundle_stack_iff (F.slots A w)).mpr bun
  have t := (W.place p).redArr_on 1 (F.joint_on A w)
  rw [show (W.place p).LocalEpi (F.joint A w) ↔
      ((W.place p).redArr 1 (F.joint A w)).Epi from
        ⟨fun h ↦ h 1 zero_le_one, Place.localEpi_of_red zero_lt_one⟩,
    epi_iff_charge t.tgt ((W.place p).tor_red zero_le_one _),
    charge_im_codim t.src, red_joint_ker ok, Place.d_red _ zero_le_one b,
    place_weight, mul_one, one_mul, W.r_stack]
  simp only [Table.slots_part,rk,← Finset.mul_sum,part.sum_mass]

theorem eventually_localEpi_period {P c K} (late : F.tape.LateKernels P c K) (hp : p ∈ P)
    (data : ∀ B, ∀ᶠ w in atTop, W.Bundle (F.S B w) ∧
      W.r (F.S B w) = F.ρ * B.mass ∧
      ((W.place p).redArr 1 (F.eval B w)).ker = (W.place p).spec 1 (F.T w) (K B w))
    [Finite ι] {h : ℝ} (part : Box.Period p h A) :
    ∀ᶠ w in atTop, (W.place p).LocalEpi (F.joint A w) := by
  let := Fintype.ofFinite ι
  have := part.nonempty
  filter_upwards [late.period hp part,eventually_all.mpr (fun i ↦ data (A i))] with w hit d
  apply (localEpi_period_iff ok part (fun i ↦ (d i).1) (fun i ↦ (d i).2.1)).mpr
  simp only [fun i ↦ (d i).2.2]
  exact hit

end OAI.NumberTheory.BSD.RADCOM.Completion
