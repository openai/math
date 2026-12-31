module

public import OAI.NumberTheory.Langlands.WireLens

/-! # Pivoting a near-isomorphism onto a pair with padding -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open EN ALab
open scoped Ac

variable {K : LabelKit} {P : Plan K} {A B : ALab K}
   (w : P.Wire A) (v : P.Wire B)

def ratchet (f : Approx P.N B A) : ApproxGate P.N (B.prod A) (A.prod B) :=
  let p := Approx.exact P.N (.fst B A)
  let q := Approx.exact P.N (.snd B A)
  ⟨(.trans (shear A f.toMap) (.swap ..)), ((q + f.comp p).pair p).err⟩

open bip in
lemma dual_ratchet (f : Approx P.N B A) :
    (v.prod w).dual (w.prod v) (ratchet f).fwd =
      desc (inr + v.dual w f ≫ₐ inl) inl := by
  let p := Approx.exact P.N (.fst B A)
  let q := Approx.exact P.N (.snd B A)
  have hp : (v.prod w).dual v p = inl := v.exact_fst w
  have hq : (v.prod w).dual w q = inr := v.exact_snd w
  rw [show (ratchet f).fwd = (q + f.comp p).pair p from rfl, Plan.Wire.dual_pair,
    map_add, Plan.Wire.dual_comp _ v, hp, hq]

/-- Pad from A to B. The gate here points backwards. -/
structure Pivot where
  k : Mor w.row v.row
  l : Mor v.row w.row
  σ : ApproxGate P.N (B.prod A) (A.prod B)
  dual : (v.prod w).dual (w.prod v) σ.fwd = bip.map k l

def pivot (f : Approx P.N B A) (g : Approx P.N A B)
    (h : v.dual w f ≫ₐ w.dual v g = aid _) (h' : w.dual v g ≫ₐ v.dual w f = aid _) :
    Pivot w v where
  k := v.dual w f
  l := -w.dual v g
  σ := (ratchet f).trans ((ratchet (-g)).trans (ratchet f))
  dual := by
    change (v.prod w).dual (w.prod v)
      (((ratchet f).fwd.comp (ratchet (-g)).fwd).comp (ratchet f).fwd) = _
    rw [Plan.Wire.dual_comp _ (w.prod v), Plan.Wire.dual_comp _ (v.prod w),
      dual_ratchet, dual_ratchet, map_neg]
    apply bip.ext_out <;> simp [Mor.add_seq,Mor.seq_add] <;>
      simp only [← Mor.seq_assoc,h,h',Mor.aid_seq] <;> abel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
