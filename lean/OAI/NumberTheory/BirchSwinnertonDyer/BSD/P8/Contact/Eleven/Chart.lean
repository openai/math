module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Eleven.Eleven


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Eleven

open BSD.Common Cubic CategoryTheory AlgebraicGeometry P6.Three89

private theorem proper (q : Nat.Primes) (hq : 5 ∣ q.val - 1) :
    IsProper ((sm V).bc (algebraMap ℤ (LocalInt ℚ_[q]))).scheme.hom := by
  let V' := V.map (algebraMap ℤ ℤ_[q])
  have : V'.IsElliptic := by
    constructor
    rw [WeierstrassCurve.map_Δ]
    have : IsLocalHom (PadicInt.toZMod (p := q.val)) := by
      rw [PadicInt.toZMod_eq_residueField_comp_residue]
      infer_instance
    rw [← isUnit_map_iff (PadicInt.toZMod (p := q.val))]
    simpa using good q hq
  change IsProper (sm V').scheme.hom
  rw [← Over.w (upgrade V').hom.scheme]
  have := (GS.isIso_scheme_iff (upgrade V').hom).mpr inferInstance
  infer_instance

public theorem lift {P : Biext F1.toGS F1.toGS} (h : EC.Seal F1 P) :
    ∃ C : LiftFile F1.toGS 1, C.Covers P (fun _ => R) 1 ∧
      ∀ q : Nat.Primes, 5 ∣ q.val - 1 → C.Good q := by
  obtain ⟨Q,⟨F⟩⟩ := exists_scroll h up
  obtain ⟨C,a,b⟩ := LiftFile.from_int h.symmetric F R y generic _
    (Q.fst (.diag aff)) (Q.snd (.diag aff))
  exact ⟨C,a,fun q hq => b q (proper q hq)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Eleven
