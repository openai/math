module
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Pairs
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic

/-!
# Endpoint rectangle service

Use the paired kernel lemma, with x and y coordinate pencils of
degrees 2 and 3 respectively, each to the 2D² power.
-/

namespace OAI.NumberTheory.BSD.RADCOM.LitKernel.Endpoint
open Curve Curve.Kernel AG AG.Space AG.Kernel Filter LitMult C15.Endpoint

variable {E : Curve} {a : ℕ} {z m : Fin a → ℕ}

private noncomputable def axes (z : Fin a → ℕ) := Finset.univ.image z

private theorem mem_axes (z : Fin a → ℕ) (i) : z i ∈ axes z :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem diag_eq (D : ℕ) :
    D^2 • diagonal z m = ∑ i, (D^2 * m i) • (QMat.unitRow (z i)).sq := by
  simp only [diagonal, Finset.smul_sum, Nat.cast_smul_eq_nsmul, mul_smul]

private theorem standard (i : ℕ) : (QMat.unitRow i).sq.Standard True color := by
  rw [QMat.sq_unitRow]
  exact .diagId _

private theorem diag_support [CubeLaw] (D : ℕ) :
    Supported kbI (axes z) (E.dLine D (diagonal z m)) (D^2 • diagonal z m) := by
  apply Supported.standard
  · rw [diag_eq]
    exact .sum fun i _ => (standard _).nsmul _
  · rw [diag_eq]
    refine HMat.on_sum fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (QMat.cols_unitRow (mem_axes z i)).sq.smul _

private theorem diag_pd (hz : Function.Injective z) (hm : ∀ i, 10 < m i)
    {D : ℕ} (hD : 0 < D) :
    (D^2 • diagonal z m -
      ∑ i, (4*D^2 + 6*D^2) • (QMat.unitRow (z i)).sq).PosDefOn (axes z) := by
  refine (HMat.posDefOn_diagId (axes z)).of_le ?_
  rw [diag_eq, ← Finset.sum_sub_distrib, HMat.diagId_eq_sum, axes, Finset.sum_image hz.injOn]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [QMat.cov_unitCol, ← QMat.sq_unitRow, le_sub_iff_add_le, ← succ_nsmul']
  refine nsmul_le_nsmul_left (QMat.sq_nonneg _) ?_
  have := Nat.mul_le_mul_left (D^2) (hm i)
  have := pow_pos hD 2
  omega

private theorem axis_eq (i : ℕ) (hi : color i = .E) :
    E.wLine (QMat.unitRow i).sq = (E.theta KB).pull (E.projE i) := by
  rw [QMat.sq_unitRow, wLine, width_diagId_singleton, axisLine, projE]
  simp only [← axisAt_self]
  rw [hi]
  rfl

private theorem dec_eq (i : Fin a) (hi : color (z i) = .E) (D) (d : Coord) :
    E.dLine D (diagonal z m - dec z (i,d)) =
      E.dLine D (diagonal z m) -
        (((2*d.deg*D^2) • E.theta KB).pull (E.projE (z i))) := by
  have he : D^2 • dec z (i,d) = (2*d.deg*D^2) • (QMat.unitRow (z i)).sq := by
    unfold dec Coord.width
    rw [mul_comm _ (2:ℚ), show (2:ℚ) = ((2:ℕ):ℚ) by norm_num, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul,
        smul_smul, mul_comm (D^2)]
  rw [dLine, smul_sub, he, wLine,
    E.width_sub kbI ((standard _).nsmul _), E.width_nsmul kbI (standard _),
    Line.pull_nsmul, ← axis_eq _ hi]

private noncomputable def u (E : Curve) (D : ℕ) (d : Coord) (x) :=
  (d.un E x) ^ (2 * D^2)

private theorem u_mem (D : ℕ) (d : Coord) (x) :
    u E D d x ∈ ((2*d.deg*D^2) • E.theta KB).sects := by
  rw [mul_right_comm, mul_smul]
  rw [u, Coord.un]
  exact Line.pow_mem (((d.deg • E.theta KB).sects.restrictScalars KB).smul_mem (d.factor E x) (d.lin_mem E x)) (2*D^2)

private theorem u_zero {D : ℕ} {d : Coord} {x} {Q : E.Point KB}
    (h : u E D d x (R := .self KB) Q.toProj = 0) :
    d.label Q = x := by
  rw [u,Fn.pow_apply,Coord.un,Fn.smul_apply] at h
  exact (d.label_iff ..).mpr ((smul_eq_zero.mp (eq_zero_of_pow_eq_zero h)).resolve_left
    (d.factor_ne E x))

private theorem u_ne (D : ℕ) (d : Coord) (x) : u E D d x ≠ 0 := by
  obtain ⟨Q,hQ⟩ := d.exists_lin_ne E x
  exact fun h => hQ ((d.label_iff ..).mp (u_zero (D := D) (by rw [h]; rfl)))

private theorem u_site (D : ℕ) {x : Coord → Option KB} {P : E.Point KB}
    (hs : Site x P) (Q : E.X KB (.self KB))
    (h : u E D .X (x .X) Q = 0) (k : u E D .Y (x .Y) Q = 0) :
    Q = P.toProj := by
  obtain ⟨Q,rfl⟩ := Point.toProj_bijective.2 Q
  exact congrArg _ (hs Q (by rintro (_|_); exact u_zero h; exact u_zero k))

private theorem sh_eq {D : ℕ} (hk : k 2 D = 2*D^2) (x) (i : Fin a) (d) :
    sh E z x (i,d) D = (E.projE (z i)).comap (u E D d (x i d)) := by
  rw [u,map_pow,← hk]
  rfl

private theorem sum_coord {M : Type*} [AddCommMonoid M] (f : Coord → M) :
    ∑ d, f d = f .X + f .Y := by
  rw [show Finset.univ = ({.X,.Y} : Finset Coord) from rfl,
    Finset.sum_insert (by simp), Finset.sum_singleton]

private def duo {M : Type*} (x y : M) : Coord → M
  | .X => x
  | .Y => y

public theorem rectangle [RR] [DivLES] [CubeLaw] [Unary] [JetDivision] :
    Rectangle where
  decompose := by
    intro a E z m x P hz he hm hs
    have hk : ∀ᶠ D in divFilter, k 2 D = 2*D^2 := by simpa using eventually_k_nat 2
    filter_upwards [hk, divFilter.eventually_pos] with D hk hD f hf h
    obtain ⟨g,t,hg,ht,eq⟩ := paired_rectangle
      (a := fun _ => 4*D^2) (b := fun _ => 6*D^2)
      (diag_support (E := E) (m := m) D)
      hz (mem_axes z) he (diag_pd hz hm hD)
      (u := fun i => u E D .X (x i .X)) (v := fun i => u E D .Y (x i .Y))
      (P := fun i => (P i).toProj)
      (fun i => u_mem D .X _) (fun i => u_mem D .Y _) (fun i => u_ne D .X _)
      (fun i => u_site D (hs i)) hf (fun _ => h)
    refine ⟨fun p => duo (g p.1) (t p.1) p.2, ?_, ?_⟩
    · rintro ⟨i,d⟩
      rw [dec_eq i (he i)]
      cases d
      · exact hg i
      · exact ht i
    · rw [Fintype.sum_prod_type]
      refine eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [sum_coord, sh_eq hk, sh_eq hk]
      rfl

end OAI.NumberTheory.BSD.RADCOM.LitKernel.Endpoint
