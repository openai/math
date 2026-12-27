module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Leg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Bank.Spectrum

/-!
# Simultaneous leg tests and the agreement on algebraic constants

`h.LegTest i j f x y`: testing an edge-profile ring simultaneously at
X-leg i and Y-leg j, with nilpotent thickenings.

`LegTest.constants`: the test identifies an algebraic constant on the Y
side with its Galois image on the X side, if this image is fixed across
the label support on the corresponding degree.

`LegTest.mismatch`: we get zero when that degree isn't present.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile

open Common.Hodge P4.Disk

variable {p : Nat.Primes} {S T : Type} [CommRing S] [CommRing T]
  (h : EdgeProfile p)

section Roots
open Polynomial

private lemma eq_of_near {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]
    [Algebra K L] [IsAlgClosed L] [Algebra.IsIntegral K L] (x y : L →+* S)
    (base : x.comp (algebraMap K L) = y.comp (algebraMap K L))
    (α : L) (close : ∀ z, IsUnit (x z * (y α - x α) + 1)) :
    y α = x α := by
  let f := (minpoly K α).map (algebraMap K L)
  have ai : IsIntegral K α := Algebra.IsIntegral.isIntegral _
  have fm : f.Monic := (minpoly.monic ai).map _
  have fr : f.IsRoot α := (eval_map_algebraMap ..).trans (minpoly.aeval ..)
  obtain ⟨rs, hrs⟩ := Multiset.exists_cons_of_mem ((mem_roots fm.ne_zero).mpr fr)
  have nd : f.roots.Nodup := nodup_roots (minpoly.irreducible ai).separable.map
  rw [hrs, Multiset.nodup_cons] at nd
  have yr : f.eval₂ x (y α) = 0 := by
    rw [eval₂_map, base, ← eval₂_map, eval₂_at_apply, eval_map_algebraMap, minpoly.aeval,
      _root_.map_zero]
  rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic fm, hrs, eval₂_multiset_prod] at yr
  simp only [Multiset.map_map, Function.comp_def, eval₂_sub, eval₂_X, eval₂_C,
    Multiset.map_cons, Multiset.prod_cons] at yr
  have u : ∀ ms : Multiset L, α ∉ ms → IsUnit (ms.map (fun b => y α - x b)).prod := by
    intro ms
    induction ms using Multiset.induction with
    | empty => simp
    | cons b ms ih =>
      intro h
      rw [Multiset.mem_cons, not_or] at h
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine IsUnit.mul ?_ (ih h.2)
      have ne := sub_ne_zero.mpr h.1
      have u := (isUnit_iff_ne_zero.mpr ne).map x |>.mul (close (α-b)⁻¹)
      rwa [mul_add, ← mul_assoc, ← _root_.map_mul, mul_inv_cancel₀ ne, _root_.map_one,
        one_mul, mul_one, _root_.map_sub, sub_add_sub_cancel] at u
  exact sub_eq_zero.mp ((u rs nd.1).mul_left_eq_zero.mp yr)

end Roots

/-- Simultaneous jet test. -/
structure LegTest (i j : ℤ) (f : h.R →+* S) (x y : BDRPlus p →+* S) : Prop where
  x_leg (a : AInf p) : x (legPlus p i a) = f (h.x a)
  y_leg (a : AInf p) : y (legPlus p j a) = f (h.y a)
  x_nil : IsNilpotent (x (BDRPlus.t p))
  y_nil : IsNilpotent (y (BDRPlus.t p))

private lemma nil_dvd {a b : S} (h : IsNilpotent a) (d : a ∣ b) : IsNilpotent b :=
  (nilradical S).mem_of_dvd d h

private lemma nil_t (i : ℤ) (f : AInf p →+* S)
    (hp : IsUnit (p : S)) (hn : IsNilpotent (f (AInf.xi p i))) :
    IsNilpotent (jetEval i f hp hn (BDRPlus.t p)) :=
  nil_dvd (by rw [jetEval_legPlus]; exact hn) (map_dvd _ (legPlus_xi_assoc p i).dvd)

/-- Simultaneous tests from nilpotence. -/
lemma legTest (i j : ℤ) (f : h.R →+* S)
    (hp : IsUnit (p : S))
    (hx : IsNilpotent (f (h.x (AInf.xi p i))))
    (hy : IsNilpotent (f (h.y (AInf.xi p j)))) :
    h.LegTest i j f
      (jetEval i (f.comp h.x.toRingHom) hp hx)
      (jetEval j (f.comp h.y.toRingHom) hp hy) :=
  ⟨jetEval_legPlus _ _ _ _, jetEval_legPlus _ _ _ _, nil_t .., nil_t ..⟩

namespace LegTest

variable {h} {i j : ℤ} {f : h.R →+* S} {x y : BDRPlus p →+* S}
  (ht : h.LegTest i j f x y)
include ht

-- for convenience: ht.unit
lemma unit : IsUnit (p : S) := by
  rw [← map_natCast f, ← map_natCast h.x, ← ht.x_leg, map_natCast (legPlus p i)]
  exact (bdrUnit p).map x

lemma unit_X : IsUnit (f h.X) := by
  rw [X, ← ht.x_leg]
  exact (legPlus_z_unit p i).map x

lemma nil_x : IsNilpotent (f (h.x (AInf.xi p i))) := by
  rw [← ht.x_leg]
  exact nil_dvd ht.x_nil (map_dvd _ (legPlus_xi_assoc p i).symm.dvd)

lemma nil_y : IsNilpotent (f (h.y (AInf.xi p j))) := by
  rw [← ht.y_leg]
  exact nil_dvd ht.y_nil (map_dvd _ (legPlus_xi_assoc p j).symm.dvd)

lemma comp (u : S →+* T) : h.LegTest i j (u.comp f) (u.comp x) (u.comp y) :=
  ⟨fun _ => congrArg u (ht.x_leg _), fun _ => congrArg u (ht.y_leg _),
    ht.x_nil.map u, ht.y_nil.map u⟩

lemma factor {k : EdgeProfile p} (le : k ≤ h) (u : S →+* T) (f' : k.R →+* T)
    (e : ∀ b, f' (h.res k le b) = u (f b)) :
    k.LegTest i j f' (u.comp x) (u.comp y) :=
  ⟨fun _ => by rw [RingHom.comp_apply, ht.x_leg, ← e, res_x],
   fun _ => by rw [RingHom.comp_apply, ht.y_leg, ← e, res_y],
   ht.x_nil.map u, ht.y_nil.map u⟩

omit ht in
private lemma t_dvd (b : BDRPlus p) (hb : BDRPlus.θ b = 0) : BDRPlus.t p ∣ b := by
  rwa [← Ideal.mem_span_singleton, BDRPlus.span_t, BDRPlus.mem_maximalIdeal_iff]

lemma align (σ : WeilGroup p) :
    (h.align σ).LegTest i (j + σ.deg)
      (f.comp (h.alignEquiv σ).symm.toAlgHom.toRingHom) x
      (y.comp (MulSemiringAction.toRingHom _ _ (WeilGroup.gal σ))) := by
  refine ⟨fun a => ?_, fun a => ?_, ht.x_nil, ?_⟩
  · change _ = f ((h.alignEquiv σ).symm _)
    rw [ht.x_leg, ← alignEquiv_x, AlgEquiv.symm_apply_apply]
  · change y (WeilGroup.gal σ • _) = f ((h.alignEquiv σ).symm _)
    have e : (h.alignEquiv σ).symm ((h.align σ).y a) = h.y (σ.hat a) := by
      rw [AlgEquiv.symm_apply_eq, alignEquiv_y, RingEquiv.symm_apply_apply]
    rw [e, ← ht.y_leg, WeilGroup.hat_apply, legPlus_smul, legPlus_phi, sub_neg_eq_add]
  · refine nil_dvd ht.y_nil (map_dvd y (t_dvd (WeilGroup.gal σ • _) ?_))
    rw [BDRPlus.θ_smul, BDRPlus.θ_t, smul_zero]

lemma rat (a : ℚ_[p]) : x (algebraMap _ _ a) = y (algebraMap _ _ a) := by
  suffices x.comp (algebraMap ℚ_[p] _) = y.comp (algebraMap ℚ_[p] _) from RingHom.congr_fun this _
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  conv_lhs => rw [← legPlus_algebraMap p i, ht.x_leg, AlgHom.commutes]
  conv_rhs => rw [← legPlus_algebraMap p j, ht.y_leg, AlgHom.commutes]

omit ht in
private lemma smul_alg (g : Gp p) (a : PadicAlgCl p) :
    g • algebraMap _ (BDRPlus p) a = algebraMap _ (BDRPlus p) (g a) := by
  apply BDRPlus.inj p
  rw [BDRPlus.algebraMap_smul, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, BDR.smul_algebraMap]

omit ht in
private lemma nil_z (i : ℤ) (f : AInf p →+* S)
    (hn : IsNilpotent (f (AInf.xi p i))) :
    IsNilpotent (f (AInf.zPow p ((p : ℚ≥0)^i)) - p) := by
  rw [← map_natCast f, ← map_sub]
  exact nil_dvd hn (map_dvd _ (AInf.associated_xi p i).dvd)

lemma mismatch_zero (hd : h.OnDegree 0) (hne : i ≠ j) : Subsingleton S :=
  by
    obtain ⟨l⟩ := bank_exists hd
    have hx := nil_z i (f.comp h.x.toRingHom) ht.nil_x
    have hy := nil_z j (f.comp h.y.toRingHom) ht.nil_y
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact l.mismatch .toX lt f ht.unit_X hx hy
    · exact l.mismatch .toY gt f ht.unit_X hy hx

private lemma eq_focused (hd : h.OnDegree 0) (e : i = j)
    {F : h.Punct →+* S} (hF : ∀ b, F (h.toPunct b) = f b)
    {g : WeilGroup p} (hg : h.Focused F g) (a : PadicAlgCl p) :
    y (algebraMap _ _ a) = x (algebraMap _ _ (WeilGroup.gal g a)) := by
  subst j
  let G := WeilGroup.gal g
  let xg := x.comp (MulSemiringAction.toRingHom _ _ G)
  rw [← smul_alg]
  refine eq_of_near (xg.comp (algebraMap (PadicAlgCl p) _))
    (y.comp (algebraMap (PadicAlgCl p) _)) (K:=ℚ_[p]) ?_ a ?_
  · refine RingHom.ext fun b => ?_
    change x (G • _) = y (algebraMap _ _ (algebraMap _ (PadicAlgCl p) b))
    rw [smul_alg, G.commutes, ← IsScalarTower.algebraMap_apply]
    exact ht.rat b
  obtain ⟨l⟩ := bank_exists hd
  intro z
  refine l.unit_jet i F hg ht.unit ?_ xg y ?_ ?_ ?_ ?_ _ _
  · rw [hF, map_sub, map_natCast]
    exact nil_z i (f.comp h.x.toRingHom) ht.nil_x
  · intro r
    rw [hF]
    change f (h.x (G • r)) = _
    rw [← ht.x_leg, legPlus_smul]
    rfl
  · intro r
    rw [hF, ht.y_leg]
    rfl
  · refine nil_dvd ht.x_nil (map_dvd x (t_dvd (G • _) ?_))
    rw [BDRPlus.θ_smul]
    obtain ⟨r, e⟩ := (legPlus_xi_assoc p i).symm.dvd
    rw [e, map_mul, BDRPlus.θ_t, zero_mul, smul_zero]
  · rw [ht.y_leg]
    exact ht.nil_y

private lemma eq_zero_deg (hd : h.OnDegree 0) (a b : PadicAlgCl p)
    (hab : ∀ g ∈ h.support, g.deg = j-i → WeilGroup.gal g a = b) :
    y (algebraMap _ _ a) = x (algebraMap _ _ b) := by
  by_cases e : i = j
  · rw [← sub_eq_zero]
    apply h.zero_of_focused (IsLocalization.Away.lift h.X ht.unit_X)
    intro T _ u g hg
    rw [map_sub, ← hab g hg.1 (by rw [e, sub_self, hd g hg.1]), sub_eq_zero]
    exact (ht.comp u).eq_focused hd e (fun _ => congrArg u (IsLocalization.Away.lift_eq ..)) hg a
  have := ht.mismatch_zero hd e
  exact Subsingleton.elim ..

private lemma eq_on_degree {d : ℤ} (hd : h.OnDegree d) (a b : PadicAlgCl p)
    (hab : ∀ g ∈ h.support, g.deg = j-i → WeilGroup.gal g a = b) :
    y (algebraMap _ _ a) = x (algebraMap _ _ b) := by
  obtain ⟨σ, e⟩ := WeilGroup.deg_surjective (p := p) (-d)
  let c := WeilGroup.gal σ⁻¹ a
  have hc : WeilGroup.gal σ c = a := by
    unfold c
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← hc, ← smul_alg]
  refine (ht.align σ).eq_zero_deg (hd.align e) c b ?_
  intro g hg dg
  change WeilGroup.gal g (WeilGroup.gal σ⁻¹ a) = b
  rw [← AlgEquiv.mul_apply, ← map_mul]
  exact hab _ hg (by rw [WeilGroup.deg_mul, WeilGroup.deg_inv]; omega)

/-- Agreement on algebraic constants, for a fixed specialization on
the relevant branch labels. -/
lemma constants (a b : PadicAlgCl p)
    (hab : ∀ g ∈ h.support, g.deg = j-i → WeilGroup.gal g a = b) :
    y (algebraMap _ _ a) = x (algebraMap _ _ b) := by
  rw [← sub_eq_zero]
  refine h.zero_of_restrict f ht.unit_X _ (fun g _ => ⟨fiber p g.deg, rfl, ?_⟩)
  intro T _ u f' e
  rw [map_sub, sub_eq_zero]
  have le := h.piece_le g.deg
  exact (ht.factor le u f' e).eq_on_degree (h.piece_onDegree _) a b
    (fun g m => hab g (support_mono le m))

lemma mismatch (ne : j - i ∉ h.degrees) : Subsingleton S := by
  apply subsingleton_of_zero_eq_one
  simpa using ht.constants 0 1 (fun g m d => (ne (h.mem_degrees.mpr ⟨g, m, d⟩)).elim)

end LegTest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
