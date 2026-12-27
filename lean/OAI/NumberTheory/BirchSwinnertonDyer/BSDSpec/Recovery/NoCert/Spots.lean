module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Parade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Prescribe

/-!
# Preservation of local factors at observed primes
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
open BSD.Common Set Filter
open scoped Topology

open BSD.P6.TwistMoment

variable {E T : EC ℚ} {M : ℕ+} {d : ℤ}

private lemma P_at (A : EC ℚ) (q : Nat.Primes) : (read A).P q.val = A.eulerPoly q := by
  apply toC_inj
  rw [(read A).toC_eq, read_av]
  exact (A.map_eulerPoly q).symm

private lemma spot (h : E.DiscTwist T d) (hd : Squarefree d.natAbs)
    (he : 8 ∣ M.val) (hc : (d : ZMod M) = 1)
    (q : Nat.Primes) (hq : q.val ∣ M.val) :
    (read E).P q.val = (read T).P q.val := by
  let n : ℕ+ := ⟨d.natAbs,Nat.pos_of_ne_zero hd.ne_zero⟩
  have hs : d.sign = 1 ∨ d.sign = -1 := by
    have := hd.ne_zero
    rcases lt_or_gt_of_ne (by omega : d ≠ 0) with neg|pos
    · exact .inr (Int.sign_eq_neg_one_of_neg neg)
    · exact .inl (Int.sign_eq_one_of_pos pos)
  have sp : Split M d.sign n := by
    apply split_eq
    rw [← Int.cast_natCast, show n.val = d.natAbs from rfl,
      ← Int.sign_mul_self, Int.cast_mul, hc, mul_one]
  have odd := cp_odd he (sp.cp hs)
  have eq : disc n = d := by
    rw [disc,sp.shade_eq hs he]
    simpa [n] using Int.sign_mul_abs d
  rw [← eq] at h
  have tg := (EC.discTwist_iff odd hd E T).mp h
  have cp : q.val.Coprime n.val :=
    ((PNat.coprime_coe ..).mpr (sp.cp hs).symm).of_dvd_left hq
  obtain ⟨a,b⟩ := tg.away (q.prop.coprime_iff_not_dvd.mp cp)
  have ch : nchi n q.val = 1 := by
    have hc : chi n q.val = 1 :=
      sp.chi_eq (c := ⟨q.val,q.prop.pos⟩) hs he (soft_dvd (PNat.dvd_iff.mpr hq))
    rw [← zchi_nat,zchi_apply] at hc
    exact_mod_cast hc
  rw [ch,one_mul] at b
  simp [P_at, EC.eulerPoly,EC.detCoeff,a,b]

theorem spots (h : E.DiscTwist T d) (hd : Squarefree d.natAbs)
    (he : 8 ∣ M.val) (hc : (d : ZMod M) = 1)
    (B : ℕ) (hB : B.factorial ∣ M.val) :
    Through (read E) (read T) B := by
  intro p hp
  by_cases q : p.Prime
  · exact spot h hd he hc ⟨p,q⟩ ((Nat.dvd_factorial q.pos hp).trans hB)
  · rw [(read E).outside p q,(read T).outside p q]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
