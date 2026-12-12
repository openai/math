module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeightData

/-!
# Regularity of the heightData
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}
variable {P : FormEmbedding V}

namespace HeightData
variable (E : HeightData C P)

def scale (i : C.ι) (x) := (C.projModel.v x i ^ E.M)⁻¹

lemma scale_ne (hi : C.projModel.v x i ≠ 0) : E.scale i x ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ hi)

/-- A block of the front, in local frames. -/
def block (i : C.ι) (e : C.T → Mat s.n) (j : E.ι) (x) :=
  P.L.R (((E.f j).roll i x)ᵀ * C.Q x * e x)

lemma reg_block (hi : C.projModel.v x i ≠ 0) (he : C.QF e x) (j) :
    QMorphAt (E.block i e j) x := by
  apply (P.L.qmorph.qmorphAt _).comp
  apply E.gold.descend ((E.gold.ev_v hi).and he.eventually)
  · intro y hy
    simp only [mul_assoc]
    exact morphAt_matrix_iff.mpr fun a b =>
      (av_strip (E.f j a).property hy.1).bil (hy.2.af.av b)
  · intro d hd hy
    refine E.gold.lightM (fun δ W => ?_)
    have eq : ((E.f j).roll i (C.p d))ᵀ * C.Q (C.p d) * e (C.p d) = ((E.f j).markedFrame i d)ᵀ * s.B.Q * C.mark e d := by
      rw [TwistedFrame.markedFrame,mark,mark,transpose_mul]
      simp only [C.Q_interior,mul_assoc]
    rw [eq,W.act_B, (E.constantFrame j).cm W hd hy.1,hy.2.cm hd W,
      transpose_zero,zero_mul,mul_zero,zero_mul,add_zero]

lemma front_eq (u : ℂ) (k) (i : C.ι) (he : IsUnit (e x)) :
    (E.t x).front u (E.scale i x) k =
      (E.block i e k.1 x *ᵥ (u • P.L.ray (e x))) k.2 := by
  rw [block,FlagLine.ray,mulVec_smul,mulVec_mulVec,← map_mul,
    mul_assoc,mat_mul_inv he,mul_one]
  rw [TwistedFrame.roll,stripM,transpose_smul,Matrix.smul_mul,E.hom,smul_mulVec,inv_pow,← pow_mul]
  rw [smul_comm u]
  rfl

lemma word_reg (he : C.QF e x) (j) :
    QMorphAt (fun y => E.word y j • P.L.ray (e y)) x :=
  E.song.2 j x e he

lemma front_reg (hi : C.projModel.v x i ≠ 0) (j) :
    QMorphAt (fun y => (E.t y).front (E.word y j) (E.scale i y)) x := by
  obtain ⟨e,he⟩ := E.gold.qf x
  refine QMorphAt.pi fun k =>
    (((E.reg_block hi he k.1).matrix_mulVec (E.word_reg he j)).apply k.2).congr ?_
  filter_upwards [he.eventually] with y hy using (E.front_eq _ k _ hy.unit).symm

lemma back_reg (hi : C.projModel.v x i ≠ 0) :
    QMorphAt (fun y => (E.t y).back (E.scale i y)) x := by
  refine QMorphAt.pi ?_
  rintro (k|⟨j,k⟩)
  · have q := (qmorphAt_normVec (C.projModel.chart.mpr hi)).comp (E.gold.j.qmorphAt x)
    apply ((q.apply k).pow E.M).congr
    filter_upwards [E.gold.ev_v hi] with y hy
    change normVec i (C.projModel.j y) k ^ E.M = _ * C.projModel.v y k ^ E.M
    rw [rep_normVec (C.projModel.rep y) (C.projModel.chart.mpr hy),div_pow,div_eq_inv_mul]
    rfl
  · exact (E.front_reg hi j).apply k

lemma clear {j} (hd : QPt (V.p d)) (n : P.f j d ≠ 0) :
    (E.t (C.p d)).Clear (E.word (C.p d) j) :=
  let q := E.gold.u.map_qpt hd
  let ⟨_,hi⟩ := C.projModel.some (C.p d)
  ⟨E.word_ne n,_,E.scale_ne hi,(E.front_reg hi j).map_qpt q,(E.back_reg hi).map_qpt q⟩

lemma lower (m : QMorph P.φ) (hd : QPt (V.p d)) :
    elev (P.φ (V.p d)) ≤ E.cost d :=
  let ⟨_,n⟩ := P.nonvanishing d
  HeightDifference.floor (E.clear hd n) (m.map_qpt hd) (E.rep d) Sum.inr rfl

end HeightData
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
