module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellEnergy
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL

/-! Vertical optimizer bound and probe energy estimate in a successful cell. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

namespace Cell


variable {ι : Type} [Fintype ι]

/-- Tilted vertical degree with indicator charges. -/
abbrev tilt (c : Cell L D) (p : Pens ι L) (Y : HMat D) :=
  (c.test Y).charges (fun i => indic (p.tgt i)) p.w

abbrev peak (c : Cell L D) (p : Pens ι L) (Y : HMat D) :=
  (c.tilt p Y).opt

structure Safe (c : Cell L D) (p : Pens ι L) : Prop where
  nonneg : p.Nonneg
  reg : ∀ i, c.d.Reg (p.tgt i)

variable {c : Cell L D} {β : Beta} {e : QEuler D} {p : Pens ι L} {Y : HMat D}

omit [RankLat L] in
lemma safe_empty (c : Cell L D) : c.Safe .empty :=
  ⟨fun i => i.elim, fun i => i.elim⟩

lemma tilt_empty (c : Cell L D) (Y) : c.tilt .empty Y = c.test Y :=
  Deg.charges_empty _ _ _

lemma tilt_call (c : Cell L D) (p : Pens ι L) (Y k) :
    (c.tilt p Y).H k = (c.test Y).P p (p.mass - k) := by
  have eq : (c.tilt p Y).score k =
      ((c.test Y).penalize p).score (-(p.mass-k)) := by
    ext U
    simp only [Deg.score, tilt, Deg.deg_charges, smul_eq_mul, pair_indic,
      Deg.penalize, Pens.loss, Pens.mass, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    simp_rw [inf_comm U, mul_comm _ (p.w _)]
    ring
  rw [Deg.P, Deg.H, Deg.H, eq]; rfl

section
variable [Finite D]

omit [Finite D] in
lemma adm_tilt {T} (ht : c.d.Adm T) (p : Pens ι L) (Y) :
    (c.tilt p Y).Adm T :=
  (adm_test ht Y).charges _ _

lemma obj_tilt {T} (ht : c.d.Adm T) (p : Pens ι L) (Y) :
    (c.tilt p Y).obj T =
      ⟪c.d.fd T, Y⟫ + ∑ i, pair (indic (p.tgt i)) T * p.w i - size T ^ 2 / 2 := by
  rw [Deg.obj, tilt, (adm_test ht _).fd_charges, fd_test ht]
  rfl

def tiltBound (β : Beta) (p : Pens ι L) (t : ℝ) :=
    β.val⁻¹ * √(total L) * t + ∑ i, p.w i * size (indic (p.tgt i))

lemma Base.tilt_bound (h : c.Base) (hf : c.Fit β) (hp : c.Safe p) (hy : 0 ≤ Y) :
    (c.tilt p Y).EBound (tiltBound β p Y.tr) :=
  (h.test_bound hf hy).charges_real _ hp.nonneg

end
/-- Success at the raw Euler form for a centered cell, restricted to
the optimizer properties we'll need. Avoids DecidableEq parameters. -/
structure Strong (c : Cell L D) (β : Beta) (e : QEuler D) : Prop where
  base : c.Base
  fit : c.Fit β
  symm : e.IsSymm
  spec {ι : Type} [Fintype ι] {p : Pens ι L} {Y : HMat D} : c.Safe p → 0 ≤ Y →
    c.d.Adm (c.peak p Y) ∧ (c.tilt p Y).IsOpt (c.peak p Y) ∧
      ∀ {Z}, 0 ≤ Z →
        e Y Z + ∑ i, p.w i * ⟪c.d.deg (p.tgt i), Z⟫ ≤ ⟪c.d.fd (c.peak p Y), Z⟫

section
variable [Fintype D] [DecidableEq D]

lemma exists_ease (β : Beta) (hy : 0 ≤ Y) : ∃ X, 0 ≤ X ∧ β.ease X = Y := by
  obtain ⟨x,rfl⟩ := HMat.exists_sum_cov_fintype hy
  refine ⟨∑ i, β.sq (QMat.coord (x i)), Finset.sum_nonneg (fun _ _ => β.sq_nonneg _), ?_⟩
  simp

lemma Success.strong (h : c.Success β e) (hb : c.Base) (hf : c.Fit β) (hs : e.IsSymm) :
    c.Strong β e := by
  refine ⟨hb,hf,hs,?_⟩
  intro ι _ p Y hp hy
  obtain ⟨X,hx,rfl⟩ := exists_ease β hy
  let f := fun i => indic (p.tgt i)
  let a : Energy.Side (β.dims (D × Fin 4)) ι := (X,p.w)
  have ha : 0 ≤ a := ⟨hx,hp.nonneg⟩
  have hi (i) : (c.realify β).Adm (f i) := h.ei.adm_indic (hp.reg i)
  have eq : c.tilt p (β.ease X) = (c.realify β).side f a := by
    rw [tilt, ← realify_test]; rfl
  unfold peak; rw [eq]
  have adm := (adm_realify β).mp (h.ei.adm_opt hi ha)
  refine ⟨adm,h.ei.isOpt hi ha,fun {Z} hz => ?_⟩
  obtain ⟨V,hv,rfl⟩ := exists_ease β hz
  simp_rw [← β.dot_realify, ← fd_realify β adm]
  simpa only [f, h.ei.fd_indic, a, β.qe_apply] using! h.ei.fd_lower hi ha hv

end

namespace Strong
variable (h : c.Strong β e)
include h

lemma adm (hp : c.Safe p) (hy : 0 ≤ Y) : c.d.Adm (c.peak p Y) :=
  (h.spec hp hy).1

lemma opt (hp : c.Safe p) (hy : 0 ≤ Y) : (c.tilt p Y).IsOpt (c.peak p Y) :=
  (h.spec hp hy).2.1

lemma lower (hp : c.Safe p) (hy : 0 ≤ Y) {Z} (hz : 0 ≤ Z) :
    e Y Z + ∑ i, p.w i * ⟪c.d.deg (p.tgt i), Z⟫ ≤ ⟪c.d.fd (c.peak p Y), Z⟫ :=
  (h.spec hp hy).2.2 hz

lemma euler (x y : QCol D) :
    e x.cov y.cov ≤ (c.d.fd (c.peak .empty y.cov)).quad x := by
  simpa only [HMat.inner_cov, Fintype.sum_empty, add_zero, h.symm y.cov x.cov] using
    h.lower c.safe_empty y.cov_nonneg x.cov_nonneg

variable [Finite D]

lemma bound (hp : c.Safe p) (hy : 0 ≤ Y) :
    (c.tilt p Y).EBound (tiltBound β p Y.tr) :=
  h.base.tilt_bound h.fit hp hy

lemma fin (hp : c.Safe p) (hy : 0 ≤ Y) : (c.tilt p Y).EFin :=
  (h.bound hp hy).eFin

lemma size_peak (y : QCol D) :
    size (c.peak .empty y.cov) ≤ (c.h y).sigma := by
  have g := h.fin c.safe_empty y.cov_nonneg
  rw [peak, g.size_opt]
  rw [tilt_empty, test_cov] at g ⊢
  apply (g.sigma_le_iff (Deg.sigma_nonneg _)).mpr
  intro T ht
  have s := h.base.subdegree y
  rw [s.fd g.top (g.adm ht)]
  exact (h.base.good_h h.fit y).fd_le (s.adm g.top (g.adm ht))

lemma upper (x y : QCol D) :
    (c.d.fd (c.peak .empty y.cov)).quad x ≤ (c.h x).sigma * (c.h y).sigma := by
  have adm := h.adm c.safe_empty y.cov_nonneg
  rw [← h.base.fd_h adm]
  exact ((h.base.good_h h.fit x).fd_le (h.base.adm_h adm x)).trans
    (mul_le_mul_of_nonneg_left (h.size_peak y) (Deg.sigma_nonneg _))

end Strong
end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
