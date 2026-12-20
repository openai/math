module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Rich
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Rational
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top

import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.High
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Cup
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.End
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Pic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.TameExact
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Kummer
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Standard

/-!
# Trace

Use the degree map on geometric compact H¹ of Gm (sum of
valuations) to make a degree map on Weil compact H², then
`trace_of_degree`. Descent of the former to the latter uses
vanishing of geometric compact H². This file assumes only the
characteristic-primary part of vanishing of geometric global H²,
proved separately via the Cartier sequence.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cx Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
open La Sel Elle

/-- On Spec of a PID, étale H¹ of Gm vanishes. -/
public theorem gm_vanish {k R : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (s : Sp R ⟶ Sp k) : Subsingleton (((AGp.GmGroup k).et s).H 1) := by
  have := pic_sp_pid R
  have := (Mu.lineEquiv (Sp R)).surjective.subsingleton

  exact ((AGp.gmEt s).bijective_H (AGp.gmEt_bijective s) 1).1.subsingleton

public lemma H_nsmul {S : Site} (A : AbSh S) (n : ℕ) (i : ℤ) :
    (n • AbSh.Hom.id A).H i = nsmulAddMonoidHom n := by
  have e : (n • AbSh.Hom.id A).H i = n • (AbSh.Hom.id A).H i :=
    map_nsmul (AbSh.Hom.HAdd i) _ _
  rw [e,AbSh.Hom.id_H]
  rfl

variable {p : ℕ} [Fact p.Prime]

@[expose] public def WildBr (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ x : (GM p).pocketG.U.H 2, p • x = 0 → x = 0

section

variable [RationalEt.{0}] [TopTheory] [TameTheory]

private lemma geometric_vanish (br : WildBr p) :
    Subsingleton ((GM p).pocketG.U.H 2) := by
  apply vanish_torsion (laurent_torsion _ _ (by decide))
  intro n hn
  obtain rfl | e := eq_or_ne n p
  · exact br
  have : Fact (Nat.Prime n) := ⟨hn⟩
  have t := TameTheory.gm ((Nat.coprime_primes Fact.out hn).mpr e.symm)
  have := (TopTheory.top e).vanish_two
  intro x hx
  obtain ⟨y,rfl⟩ := (t.exact_et (Sp.map (cG p))).les.mid 2 x |>.mp (by rw [H_nsmul]; exact hx)
  rw [Subsingleton.elim y 0,map_zero]

private lemma compact_vanish (br : WildBr p) :
    Subsingleton ((GM p).pocketG.C.H 2) := by
  let A := (GM p).pocketG.bank
  have hf (v) : Subsingleton ((A.L v).H 1) := gm_vanish (tipg p v).hom
  have : Subsingleton (A.allL.H 1) := (pi.HEquiv _ _).injective.subsingleton
  exact zero_of_exact_zero ((fiber.les A.diff).left (show (1 : ℤ) + 1 = 2 from rfl))
    inferInstance (geometric_vanish br)

end

private lemma ord_le {k : Type} [Field k] {x : LaurentPolynomial k} (h : x ≠ 0) :
    (ι true x).order + (ι false x).order ≤ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x.coeff i ≠ 0 := by
    by_contra! e
    apply h
    ext i; exact e i
  have hh v : (ι v x).order ≤ sgn v * i :=
    HahnSeries.order_le_of_coeff_ne_zero (by rwa [coeff_ι,sgntwist])
  simpa [sgn] using add_le_add (hh true) (hh false)

private lemma degree_zero (y : (GM p).pt (Sp.pt (cG p))) :
    ∑ v, ordG p v ((GM p).map _ (AGp.tipg_global v) y) = 0 := by
  let d : (GM p).pt (Sp.pt (cG p)) →+ ℤ :=
    ∑ v, (ordG p v).comp ((GM p).map _ (AGp.tipg_global v))
  have h z : d z ≤ 0 := by
    simp only [d,Fintype.sum_bool,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
      ordG_apply,AGp.gmPt_map]
    exact ord_le (AGp.gmPt _ z).toMul.ne_zero
  have : d y = 0 := le_antisymm (h y) (by simpa using h (-y))
  simpa [d] using this

private lemma degree_geo (p : ℕ) [Fact p.Prime] :
    ∃ d : (GM p).compactFrame.geo.H 1 →+ ℤ,
      (∀ x, d ((GM p).endPairG x) = ∑ v, ordG p v (x v)) ∧
      (∀ x, d ((Hom.id _ - (GM p).compactFrame.Φ).H 1 x) = 0) := by
  let s : (∀ v, (GM p).pt (tipg p v)) →+ ℤ := .mk' (fun x => ∑ v, ordG p v (x v))
    (fun x y => by simp [Finset.sum_add_distrib])
  have := laurent_pid (k p)
  have surj := (GM p).surjective_endPairG (gm_vanish _)
  obtain ⟨d,hd⟩ := factor _ s surj (by
    intro x hx
    obtain ⟨y,hy⟩ := ((GM p).exact_endPairG _).mp hx
    rw [← funext hy]
    exact degree_zero y)
  change ∀ x, d ((GM p).endPairG x) = ∑ v, ordG p v (x v) at hd
  refine ⟨d,hd,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := surj x
  rw [Hom.sub_H, Hom.id_H, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    AGp.Φ_endPairG,map_sub,hd,hd]
  simp only [ordG_frob,sub_self]

private lemma from_geo {X Y : Cx} {φ : Y ⟶ₖ Y} {r : X ⟶ₖ Y} {e}
    (h : (Frame.mk X Y φ r e).Good)
    [Subsingleton (Y.H 2)] (t : IsAddTorsion (X.H 2))
    (d : Y.H 1 →+ ℤ) (h₂ : ∀ x, d ((Hom.id _ - φ).H 1 x) = 0) :
    ∃ tr : X.H 3 →+ Circ, ∀ (n : ℕ) [NeZero n] (x : X.H 1),
      tr (Frame.cup h n rfl x) = Circ.frac n (d (r.H 1 x)) := by
  let F := Frame.mk X Y φ r e
  have eq : (1 : ℤ)+1=2 := rfl
  have l := fiber.les (Hom.id _ - F.Φ)
  obtain ⟨deg,hd⟩ := factor _ d (surj_of_exact_zero (l.left eq) inferInstance) (by
    intro x hx
    obtain ⟨x,rfl⟩ := (l.right eq x).mp hx
    exact h₂ x)
  obtain ⟨tr,ht⟩ := trace_of_degree h deg (by
    intro x
    have := (deg.comp (F.hs.H 2)).isOfFinAddOrder
      (t x)
    obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp this
    rw [nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity))
  exact ⟨tr, fun n _ x => (ht n x).trans (by rw [hd])⟩

public lemma trace_exists [RationalEt.{0}] [TopTheory] [TameTheory]
    (br : WildBr p) (h : (GM p).compactFrame.Good) :
    ∃ tr, Calibrated h tr := by
  let F := (GM p).compactFrame
  have : Subsingleton (F.geo.H 2) := compact_vanish br
  obtain ⟨d,h₁,h₂⟩ := degree_geo p
  obtain ⟨tr,ht⟩ := from_geo h (compact_torsion (GM p).pocket (by decide)) d h₂
  refine ⟨tr,fun n _ u => (ht n ((GM p).endPair u)).trans ?_⟩
  rw [AGp.res_endPair,h₁]
  simp only [ordG_base]

public lemma Calibrated.rich {tr : Trace p} {h : (GM p).compactFrame.Good}
    (c : Calibrated h tr) : Rich tr := by
  have : ∃ x : ∀ v, (GM p).pt (tip p v), ∑ v, ord p v (x v) = 1 := by
    obtain ⟨x,hx⟩ := surjective_ord p false 1
    exact ⟨Pi.single false x,by simpa using hx⟩
  obtain ⟨x,hx⟩ := this
  intro n hn
  have := NeZero.mk hn
  exact ⟨_,cup_killed h n rfl ((GM p).endPair x),(c n x).trans (by rw [hx,Int.cast_one])⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
