module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPrint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPay.Stairs

/-!
# Extending the local caps to a payroll

At a slot, pull stamps to the plain campaign by travel. For donors lying
over the clearing prime but *not* the actual clearing donor no stamps
are needed: we read the clearing stamp after a linear substitution sending
the creator to the creator. `Fair`, `Filled`, and agreement with
stamp readings on safe visits. The construction needs no cross-prime
agreement.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPay

open LatticeModifications Supply Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]
variable {R : RGov g K L} {D : Depot L}

variable {Ξ : Galaxy g K} {t : CapPrint D R Ξ}
variable {v : Vista g K} {p : AbsPlan g K} {d : Donor K} {f : Fold g.d.Leg}

local notation "root" => g.d.highFold 0

/-- One plan-slot-donor register on the plain campaign. -/
structure Meter (t : CapPrint D R Ξ) (v : Vista g K) (hv : v.OK)
    (n : ℕ) (c : Multiplier) (d : Donor K) (hd : d.p ∉ g.S₀) where
  fee {x i} (e : R.PaidAt v n x i) :
    (Ξ.orbit d hd).V →ₗ[ℂ] ((Hall R D x i).Obj → ℂ)
  charge {x i} (e : R.PaidAt v n x i) (A) :
    IsCharge (C := (Hall R D x i).triCat) (fee e A)
  inc {x i y j} (e : R.PaidAt v n x i) (f : R.PaidAt v n y j) (h : x ≤ y) (A) :
    (R.absInc D v.plain x y i j).pull (fee f A) = fee e A
  same {x i} (e : R.PaidAt v n x i) (h : d.p = v.clear.p) :
    fee e (Ξ.orbit d hd).z =
      t.stamp v v.clear hv.good root c x i (Ξ.orbit v.clear hv.good).z
  clear {x i} (e : R.PaidAt v n x i) (h : d = v.clear) (A) :
    fee e A = t.stamp v d hd root c x i A
  fresh {x i} (e : R.PaidAt v n x i) (h : v.Fresh d) {l} (hl : v.Safe d l)
      (a : R.Salaried (v.cut d l) n x i) (A) :
    fee e A = t.stamp v d hd l c x i A

namespace Meter

variable (firm : t.Firm) (hv : v.OK) (n : ℕ) (c : Multiplier) (hd : d.p ∉ g.S₀)

/- Remote donors over the clearing prime can shadow its readings. -/
omit [Serre.Available] in
lemma normalized (Ξ : Galaxy g K) : (Ξ.orbit d hd).row (Ξ.orbit d hd).z = 1 := by
  have h := (Ξ.orbit d hd).row_move 0
  rw [(Ξ.orbit d hd).move_zero] at h
  change (Ξ.orbit d hd).row (Ξ.orbit d hd).z = _ at h
  rw [h]
  simp [Lists.average]

include firm

lemma of_same (h : d.p = v.clear.p) : Nonempty (Meter t v hv n c d hd) := by
  obtain ⟨F, eq, refl⟩ :
      ∃ F : (Ξ.orbit d hd).V →ₗ[ℂ] (Ξ.orbit v.clear hv.good).V,
        F (Ξ.orbit d hd).z = (Ξ.orbit v.clear hv.good).z ∧
        (d = v.clear → ∀ x i A,
          t.stamp v v.clear hv.good root c x i (F A) = t.stamp v d hd root c x i A) := by
    by_cases e : d = v.clear
    · subst d
      exact ⟨LinearMap.id, rfl, fun _ _ _ _ => rfl⟩
    · refine ⟨(Ξ.orbit d hd).row.smulRight (Ξ.orbit v.clear hv.good).z, ?_, fun g => (e g).elim⟩
      rw [LinearMap.smulRight_apply, normalized, one_smul]
  have visit : Visit.one v.clear root ∈ v.plain.visits := List.mem_cons_self
  exact ⟨{
    fee := fun {x i} _ => (t.stamp v v.clear hv.good root c x i).comp F
    charge := fun e A => firm.charge visit e hv.good c (F A)
    inc := fun e f h A => firm.inc visit e f h hv.good c (F A)
    same := fun {x i} _ _ => congrArg (t.stamp v v.clear hv.good root c x i) eq
    clear := fun _ g A => refl g _ _ A
    fresh := fun _ g => (g.distinct h.symm).elim
  }⟩

lemma «exists» (s : Stairs D R) : Nonempty (Meter t v hv n c d hd) := by
  by_cases eq : d.p = v.clear.p
  · exact of_same firm hv n c hd eq
  have fr : v.Fresh d := ⟨hv, hd, Ne.symm eq⟩
  obtain ⟨z, k, a⟩ := s.at_cut fr Vista.Safe.zero n
  have mem (l) : Visit.one d l ∈ (v.cut d l).visits :=
    List.mem_cons_of_mem _ List.mem_cons_self
  let q := t.stamp v d hd root c z k
  have ch (A) : IsCharge (C := (Hall R D z k).triCat) (q A) :=
    firm.charge (mem _) a hd c A
  have b : R.PaidAt v n z k := s.down a
  refine ⟨{
    fee := fun {x i} e => {
      toFun := fun A => (s.ride e b).pull (q A)
      map_add' := fun A B => by rw [map_add]; rfl
      map_smul' := fun r A => by rw [map_smul]; rfl
    }
    charge := fun e A => (ch A).pull (s.ride e b)
    same := fun _ h => (eq h).elim
    clear := fun _ h => (eq (congrArg Donor.p h)).elim
    inc := ?_
    fresh := ?_
  }⟩
  · intro x i y j e f h A
    change (R.absInc D v.plain x y i j).pull ((s.ride f b).pull (q A)) =
      (s.ride e b).pull (q A)
    rw [← s.comp e f, (ch A).pull_comp]
    congr 1
    exact (s.inc e f h).symm
  · intro x i e _ l hl f A
    have h : (s.ride e b).pull (q A) =
        (s.ride e e).pull (t.stamp v d hd l c x i A) :=
      s.recut fr (fun l x i => t.stamp v d hd l c x i A)
        (fun _ g => firm.charge (mem _) g hd c A)
        (fun _ g g' le => firm.inc (mem _) g g' le hd c A)
        (fun _ _ u g g' => firm.rotate u g g' hd c A)
        (fun _ _ u g g' ex ey ez hx hy => firm.wall u g g' ex ey ez hx hy hd c A)
        e Vista.Safe.zero hl a f
    rw [s.refl] at h
    exact h.trans (firm.charge (mem _) f hd c A).pull_id

end Meter

/-- Transfer fees onto payroll, including the clearing prime.
On any appointment with a safe fold, pay is exactly the local stamp. -/
public theorem disburse (s : Stairs D R) (firm : t.Firm) :
    ∃ o : Payroll D R Ξ, o.Fair ∧ o.Filled ∧
      ∀ {p n x i}, R.Salaried p n x i →
        ∀ {d f}, Visit.one d f ∈ p.visits → p.vista.Safe d f →
        ∀ c hd A, o.pay p.vista c x i d hd A = t.stamp p.vista d hd f c x i A := by
  classical
  let m (v hv n c d hd) : Meter t v hv n c d hd :=
    (Meter.exists firm hv n c hd s).some
  let o : Payroll D R Ξ := {
    pay v c x i d hd := if h : ∃ n, R.PaidAt v n x i then
        (m v h.choose_spec.ok.vista h.choose c d hd).fee h.choose_spec
      else 0
  }
  have pay {v n x i} (e : R.PaidAt v n x i) (c d hd) :
      o.pay v c x i d hd = (m v e.ok.vista n c d hd).fee e := by
    have h : ∃ n, R.PaidAt v n x i := ⟨n, e⟩
    simp only [o, dite_eq_left h]
    have eq : n = h.choose :=
      Finset.singleton_injective (e.pal.slots.symm.trans h.choose_spec.pal.slots)
    subst n
    rfl
  refine ⟨o, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v n x i e c d hd A
    rw [pay e]
    exact (m v _ n c d hd).charge e A
  · intro v n x y i j e f h c d hd A
    rw [pay e, pay f]
    exact (m v _ n c d hd).inc e f h A
  · intro v n x i e c d hd h
    erw [pay e, pay e, Meter.same _ e h, Meter.clear _ e rfl]
  · intro p n x i e d f vis safe c hd A
    rw [pay (s.down e)]
    rcases List.mem_cons.mp vis with h | h
    · have h' : d = p.vista.clear := congrArg Visit.d h
      have h'' : f = root := congrArg Visit.l h
      subst f
      exact (m p.vista _ n c d hd).clear _ h' A
    · exact (m p.vista _ n c d hd).fresh _ (e.ok.fresh h) safe (s.trim e h) A

end OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPay
