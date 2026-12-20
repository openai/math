module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.ACM
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Pigeon
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SurjSections
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Torsion from restriction to a positive cut

On a CM integral projective surface over a field algebraic over a finite field,
there is a very ample class D such that restriction to any effective
Cartier representative detects lines of nonnegative self-intersection
up to torsion.

Proof: for R trivial on D with nonnegative self-intersection, obtain
generation of all R^n ⊗ H for some fixed H. This implies torsion by
finite-field pigeonhole. Generation follows from regularity, in turn
from cohomological comparison to a template and an Euler calculation:
χ(NR)+χ(N/R) = 2χ(N)+(R,R) ≥ 2χ(N).
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {k : Type} [Field k] {X Y : Scheme.{0}}
  (f : X ⟶ Sp k)

public lemma euler_pair [IsProper f] (hd : Order.krullDim X ≤ 2) (N R : X.Line) :
    (N * R).euler f + (N * R⁻¹).euler f = 2 * N.euler f + R.inter f R := by
  have h := mul_inter f hd N R R⁻¹
  rw [inter_inv f hd R] at h
  unfold inter degree at h ⊢
  rw [mul_assoc, mul_inv_cancel, mul_one] at h
  omega

variable (hd : X.CMPure 2)
include hd

private lemma template [IsProjective f] :
    ∃ D N : X.Line, D.IsVeryAmple f ∧
      (∀ t : ℤ, (D^t * N).toMod.h f 1 = 0) := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple f
  have := IsProjective.isProper f
  have := f.noetherian_dom
  obtain ⟨c,hc,neg,pos⟩ := eventual_vanish f hd ha.isAmple 1
  simp only [mul_one] at neg pos
  refine ⟨A ^ (c+c), A ^ c, ?_, fun t => ?_⟩
  · simpa only [← zpow_natCast, Int.toNat_of_nonneg (show 0 ≤ c+c by omega)] using
      ha.pow (show 0 < (c+c).toNat by omega)
  · rw [← zpow_mul, ← zpow_add]
    rcases le_or_gt 0 t with ht|ht
    · exact pos _ (le_add_of_nonneg_left (mul_nonneg (by omega) ht)) _ (by decide)
    · apply neg _ _ _ (by decide)
      have h := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show 0 ≤ c+c by omega)
      rw [mul_neg_one] at h
      omega

private lemma transfer [IsProper f]
    {D N R : X.Line} (ha : D.IsAmple)
    {s : X.Raw} (hs : D.Reg s) (hr : ∀ x, IsRegular (s x))
    {i : Y ⟶ X} (hi : i.IsHypersurface s)
    (hac : ∀ t : ℤ, (D^t * N).toMod.h f 1 = 0)
    (hR : Y.pic (i.lineMap R) = 0) (nn : 0 ≤ R.inter f R)
    {b : ℤ} (hb : N.toMod.Regular D b) :
    (N * R).toMod.Regular D b := by
  have := f.noetherian_dom
  have d : Order.krullDim X ≤ 2 := by simpa using hd.dim_le
  intro t ht
  have iso (L) (h : Y.pic (i.lineMap L) = 0) :
      (i.lineMap (N * L)).Isomorphic (i.lineMap N) := by
    rw [map_mul]
    simpa only [mul_one] using (Isomorphic.refl (i.lineMap N)).mul (Y.pic_eq_zero.mp h)
  obtain ⟨a,c⟩ := h_le_of_acm f hd hs hr hi ha (iso R hR) hac t
  obtain ⟨a',c'⟩ := h_le_of_acm f hd hs hr hi ha (iso R⁻¹ (by simp [Y.pic_inv, hR])) hac t
  have e := euler_pair f d (D^t * N) R
  rw [mul_assoc, mul_assoc] at e
  simp only [euler, fun M => ModSh.euler_dim_two f M d, hac] at e
  rw [← toMod_mul]
  intro j hj
  apply ((D^t * (N * R)).fp.h_eq_zero_iff f j).mp
  rcases show j = 1 ∨ j = 2 ∨ 2 < j by omega with rfl | rfl | hj
  · omega
  · have van := hb t ht
    rw [← toMod_mul] at van
    rw [ModSh.h_eq_zero f (van 2 (by decide))] at c
    exact Nat.eq_zero_of_le_zero c
  · exact ModSh.h_vanish f _ hd.dim_le (by simpa using hj)

public theorem detect_torsion [IsProjective f] [IsIntegral X] [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k] :
    ∃ D : X.Line, D.IsVeryAmple f ∧
      ∀ (L : X.Line), 0 ≤ L.inter f L →
      ∀ {s : X.Raw}, D.Reg s → (∀ x, IsRegular (s x)) →
      ∀ {Y : Scheme.{0}} {i : Y ⟶ X}, i.IsHypersurface s →
      IsOfFinAddOrder (Y.pic (i.lineMap L)) → IsOfFinAddOrder (X.pic L) := by
  have := IsProjective.isProper f
  have := f.noetherian_dom
  have d : Order.krullDim X ≤ 2 := by simpa using hd.dim_le
  obtain ⟨D,N,hD,hac⟩ := template f hd
  have pol := hD.isAmple.polarized f
  obtain ⟨b, _, hb⟩ := N.fp.exists_regular pol
  obtain ⟨c, _, hc⟩ := pol.regular_generated
  refine ⟨D, hD, fun L hL s hs hr Z i hi h => ?_⟩
  obtain ⟨n, pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  apply IsOfFinAddOrder.of_nsmul _ pos.ne'
  rw [← X.pic_pow]
  apply torsion_of_generated f (H := D^(b+c) * N)
  intro t
  rw [mul_comm, mul_assoc]
  apply ModSh.Generated.globallyGenerated
  rw [toMod_mul]
  refine hc (N * (L^n)^t).fp (transfer f hd hD.isAmple hs hr hi hac ?_ ?_ hb) _ le_rfl
  · rw [map_zpow, map_pow, Z.pic_zpow, Z.pic_pow, hn, smul_zero]
  · rw [← zpow_natCast, ← zpow_mul, zpow_inter f d, inter_zpow f d, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) hL

end OAI.NumberTheory.Transcendence.LineBundle
