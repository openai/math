module
public import OAI.NumberTheory.BSD.C11.C.Gauge.Basic
public import OAI.NumberTheory.BSD.C11.C.Ratio
public import OAI.NumberTheory.BSD.AG.Rel.Forms
public import OAI.NumberTheory.BSD.AG.Rel.Chart
public import OAI.NumberTheory.BSD.C11.C.Lift.Shear
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep

import OAI.NumberTheory.BSD.Cat.Form.ChartOps

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.RegularUnit

open ShaFiniteness ShaFiniteness.Stage AG

variable {S : LexChart} {G : Stage} [G.Full] {P : Palette G} {R : P.Domain}
  {F : LexMod S G} {D : Chart R.palette} {A : F.Rep R}
  {H : Line S.X} {d n : Val S.X} (h : F.RegularUnit H d) (ha : A.Valid D)
include h ha

lemma twist_le (U : VB S.X) :
    (D.d (A.on U).expr).d ⊤ ≤ (D.d (A.on (U.twist H)).expr).d ⊤ :=
  (ha.integral_hom (h.isSection.act U)).top_le (e := h.actIso U)

lemma sec_le (L : Line S.X) :
    (D.d (A.sec L).expr).d ⊤ ≤ (D.d (A.sec (L + H)).expr).d ⊤ :=
  (h.twist_le ha L.vb).trans_eq (ha.isom_homIso (VB.isoLineTwist L H)).d_top

lemma isom {U : VB S.X}
    (he : (D.d (A.on (U.twist H)).expr).d ⊤ ≤ (D.d (A.on U).expr).d ⊤) :
    D.Isom (A.on U).expr (A.on (U.twist H)).expr (h.actIso U) :=
  (ha.integral_hom (h.isSection.act U)).isom_of_le he

lemma integral_ratio {L : Line S.X}
    (he : (D.d (A.sec (L + H)).expr).d ⊤ ≤ (D.d (A.sec L).expr).d ⊤)
    (hn : H.Section n) :
    D.Integral (A.sec L).expr (A.sec L).expr (F.ratio n d L.vb) := by
  rw [h.ratio_def hn]
  exact (h.isom ha
    ((ha.isom_homIso (VB.isoLineTwist L H)).d_top.trans_le he)).symm_hom.comp
    (ha.integral_hom _)

end OAI.NumberTheory.BSD.LexMod.RegularUnit

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage AG AuxGeom
open scoped Matrix AuxFast RealInnerProductSpace

variable {ι : Type} [Fintype ι] {G : Stage}

def PreservesDir (F : LexMod (powChart ι) G)
    (L : Line (pow ι).sp) (X : (F.sec L).Cut) (v : ι → ℤ) : Prop :=
  ∀ (m : ℕ) {s}, (m • θ (Map.row v)).Section s →
    (F.ratio s (zetaVal (Map.row v) ^ m) L.vb).map X ≤ X

variable [G.Full] {P : Palette G} {R : P.Domain}
  {F : LexMod (powChart (ι × Fin 2)) G}


structure TransverseRep (D : QChart (ι × Fin 2) R.palette) (A : F.Rep R) : Prop where
  valid : A.QValid D
  regularUnit (i w) (hw : Prim w) :
    F.RegularUnit (θ (Map.row (oneRow i w))) (zetaVal (Map.row (oneRow i w)))
  transverse (i w) (hw : Prim w) (z : QCol (ι × Fin 2))
      (hz : zᴴ * QCol.ofInt (oneRow i w) = 0) (L) :
    ((D.probe z).d (A.sec (L + θ (Map.row (oneRow i w)))).expr).d ⊤ =
    ((D.probe z).d (A.sec L).expr).d ⊤

namespace TransverseRep

variable {D : QChart (ι × Fin 2) R.palette} {A : F.Rep R} (h : TransverseRep D A)
include h

lemma exact : F.Exact := h.valid.exact

variable (i : ι) (w : Fin 2 → ℤ) (hw : Prim w)
include hw


lemma d_le (L) :
    (D.d (A.sec L).expr).d ⊤ ≤
    (D.d (A.sec (L + θ (Map.row (oneRow i w)))).expr).d ⊤ := by
  rw [QHerm.le_iff]
  intro z
  rw [← QDegree.d_probe, ← QDegree.d_probe]
  exact (h.regularUnit i w hw).sec_le (h.valid z) L

/-- PSD rank-one increment identity. -/
lemma d_theta (L) :
    ∃ c : ℝ, 0 ≤ c ∧
      (D.d (A.sec (L + θ (Map.row (oneRow i w)))).expr).d ⊤ =
      (D.d (A.sec L).expr).d ⊤ + c • QHerm.rankOne (QCol.ofInt (oneRow i w)) := by
  obtain ⟨c,hc,e⟩ := QHerm.eq_nonneg_smul_rankOne
    (sub_nonneg.mpr (h.d_le i w hw L)) (QCol.ofInt (oneRow i w)) (by
      intro z hz
      rw [QHerm.eval_sub, sub_eq_zero, ← QDegree.d_probe, ← QDegree.d_probe]
      exact h.transverse i w hw z hz L)
  exact ⟨c,hc,by rw [e, add_sub_cancel]⟩

lemma transverse_scalar (t ht) (hz : Transverse (oneRow i w) t) (L) :
    ((D.scalar t ht).d (A.sec (L + θ (Map.row (oneRow i w)))).expr).d ⊤ =
    ((D.scalar t ht).d (A.sec L).expr).d ⊤ := by
  obtain ⟨c,_,e⟩ := h.d_theta i w hw L
  simp only [QChart.d_scalar, QDegree.d_scalar]
  rw [e, inner_add_left, real_inner_smul_left,
    real_inner_comm t (.rankOne _), QHerm.inner_rankOne,
    (QHerm.eval_eq_zero_iff ht).mpr hz, mul_zero, add_zero]

lemma transverse_nsmul (m : ℕ) (z : QCol (ι × Fin 2))
    (hz : zᴴ * QCol.ofInt (oneRow i w) = 0) (L) :
    ((D.probe z).d (A.sec (L + m • θ (Map.row (oneRow i w)))).expr).d ⊤ =
    ((D.probe z).d (A.sec L).expr).d ⊤ := by
  induction m with
  | zero => rw [zero_smul,add_zero]
  | succ m ih => rw [succ_nsmul, ← add_assoc, h.transverse i w hw z hz, ih]

lemma ratio (m : ℕ) {s} (hs : (m • θ (Map.row (oneRow i w))).Section s) (L) :
    D.TransIntegral (A.sec L).expr (A.sec L).expr
      (F.ratio s (zetaVal (Map.row (oneRow i w)) ^ m) L.vb) (oneRow i w) :=
  fun z hz => ((h.regularUnit i w hw).pow m).integral_ratio (h.valid z)
    (h.transverse_nsmul i w hw m z hz L).le hs

end TransverseRep

/-- Transverse lifting hypothesis at a line. -/
structure LiftsAt (D : QChart (ι × Fin 2) R.palette) (F : LexMod (powChart (ι × Fin 2)) G)
    (L : Line (pow (ι × Fin 2)).sp) (b : R.Win (F.sec L)) : Prop where
  regularUnit (i w) (hw : Prim w) :
    F.RegularUnit (θ (Map.row (oneRow i w))) (zetaVal (Map.row (oneRow i w)))
  ratio (i w) (hw : Prim w) (m : ℕ) {s} (hs : (m • θ (Map.row (oneRow i w))).Section s) :
    D.TransIntegral b.expr b.expr
      (F.ratio s (zetaVal (Map.row (oneRow i w)) ^ m) L.vb) (oneRow i w)

lemma TransverseRep.liftsAt {D : QChart (ι × Fin 2) R.palette} {A : F.Rep R}
    (h : TransverseRep D A) (L) : LiftsAt D F L (A.sec L) :=
  ⟨h.regularUnit,fun i w hw m _ hs => h.ratio i w hw m hs L⟩

end OAI.NumberTheory.BSD.C11
