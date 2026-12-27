module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WInt

/-! Maps between scalar period rings. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer
open P3 Common.Hodge

variable (p : Nat.Primes) (n : ℕ)

lemma red_d_ne (j : ℤ) : AInf.red (AInf.d p j) ≠ 0 := by
  rw [AInf.d, map_sub, AInf.red_phi_zpow, AInf.u, AInf.red_teich, map_one, sub_ne_zero]
  let φ := (TiltInt.phi (p := p) ^ (j-1))
  rw [← map_one φ]
  apply φ.injective.ne
  intro he
  have h := epsilon_coord p 1
  simp [he] at h
  exact (zeta_primitive p 1).ne_one (by simpa using p.2.one_lt)
    (by simpa using h.symm)

def toWLoc : Mer p →+* WLoc p n :=
  Mer.lift (WLoc.map p n) fun j ↦ WLoc.isUnit_map (red_d_ne p j)

@[simp] lemma toWLoc_of (a : AInf p) : toWLoc p n (of p a) = WLoc.map p n a :=
  Mer.lift_of ..

@[simp] lemma reduce_toWLoc {m : ℕ} (h : m ≤ n) (x : Mer p) :
    WLoc.reduce h (toWLoc p n x) = toWLoc p m x := by
  have h' : (WLoc.reduce h).comp (toWLoc p n) = toWLoc p m :=
    Mer.ringHom_ext (by simp)
  exact RingHom.congr_fun h' x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer
