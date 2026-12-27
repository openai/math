module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Sieve

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing

/-!
# Single-tile input and smoothing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate Sing CategoryTheory Spray Garden Polar

namespace Edge.Family
variable {D t : ℕ} [NeZero D] {X : QP ℚ} {A : Scene (X.pt here)}
    {b : Book D t A} {fam : Family X b}
    {row : Tile D → ℚ} {x y : X.B here ℚ}

lemma Ray.unique (hx : fam.Ray row x) (hy : fam.Ray row y) : x = y := by
  obtain ⟨α,_,_,hf,e⟩ := hx.fits
  obtain ⟨β,_,_,hg,e'⟩ := hy.fits
  obtain rfl : α = β := Subtype.ext (hf.unique hg)
  apply ExtQ.emb_injective ℂ
  apply inflate_injective _ ℂ
  rw [inflate_emb, inflate_emb, ← e, ← e']

lemma Ray.smul (hx : fam.Ray row x) (q : ℚ) :
    fam.Ray (q • row) (q • x) where
  deg := hx.deg.smul _
  signed g := by rw [map_rat_smul, hx.signed, smul_comm]
  fits := by
    obtain ⟨α,ha,da,hf,e⟩ := hx.fits
    refine ⟨q • α, ha.smul _, da.smul _, ?_, ?_⟩
    · exact hf.smul q
    · rw [DG.cl_smul ha, map_rat_smul, e, map_rat_smul]
  gal p g := by rw [map_rat_smul, map_rat_smul, smul_comm, hx.gal]

lemma Ray.sieve {P : Tile D} {c} (hx : fam.Ray (dot P) x)
    (hc : c ≡ 1 [MOD D]) :
    fam.Ray (bean (t+1) c P) (sieve t c • x) := by
  have h : (c : ZMod D) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hc
  have e : c • P = P := by
    ext
    rw [Pi.smul_apply, nsmul_eq_mul, h, one_mul]
  rw [bean_succ, e, ← sub_smul, Spray.sieve, inv_pow]
  exact hx.smul _

end Edge.Family

namespace Octave

variable {D : ℕ} [Tall D]

/-- Single-tile class (used for nonzero tiles). -/
def raw (t : ℕ) (P : Tile D) : (vine D t).B here ℚ :=
  Classical.epsilon ((family D t).Ray (dot P))

lemma raw_eq {t} {P : Tile D} {x}
    (hx : (family D t).Ray (dot P) x) : raw t P = x :=
  (hx.unique (Classical.epsilon_spec ⟨_,hx⟩)).symm

end Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
