module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Ratio


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
section

variable {W : WeierstrassCurve R} {a : R →+* S} {b : R →+* T} {k : R →+* K}

open WeierstrassCurve.Affine

lemma XY.chord {p q : (sm W).pt k} {x₁ x₂ y₁ y₂ s : K}
    (a : XY p x₁ y₁) (b : XY q x₂ y₂) (ne : x₁ ≠ x₂) (hs : s * (x₁-x₂) = y₁-y₂) :
    XY (p+q) ((W.map k).toAffine.addX x₁ x₂ s) ((W.map k).toAffine.addY x₁ x₂ y₁ s) := by
  classical
  have e : s = (W.map k).toAffine.slope x₁ x₂ y₁ y₂ := by
    rw [slope_of_X_ne ne]
    exact (eq_div_iff (sub_ne_zero.mpr ne)).mpr hs
  rw [e, ← a.toSm_eq, ← b.toSm_eq, ← map_add, WeierstrassCurve.Affine.Point.add_of_X_ne ne]
  exact xy_toSm _

structure Root (p : (sm W).pt a) (c : S) : Prop where
  one : a W.a₁ = 0
  three : a W.a₃ = 0
  xy : XY p c 0

def slopeNum (W : WeierstrassCurve R) (c : R) :=
  3*c^2 + 2*W.a₂*c + W.a₄

lemma map_slopeNum (a : R →+* S) (c : R) :
    a (slopeNum W c) = slopeNum (W.map a) (a c) := by simp [slopeNum,map_ofNat]

lemma Root.map {p : (sm W).pt a} {c} (h : Root p c) (i : S →+* T) (e : i.comp a = b) :
    Root ((sm W).map i e p) (i c) where
  one := by rw [← e,RingHom.comp_apply,h.one,map_zero]
  three := by rw [← e,RingHom.comp_apply,h.three,map_zero]
  xy := by simpa using h.xy.map i e

lemma Root.neg [IsDomain S] {p : (sm W).pt a} {c} (h : Root p c) : -p = p :=
  (show XY (-p) c 0 by simpa [negY,h.one,h.three] using h.xy.neg).unique h.xy

variable {p v : (sm W).pt k} {c : K} (h : Root p c)
include h

lemma Root.d_ne : slopeNum (W.map k) c ≠ 0 := by
  simpa [slopeNum,h.one,h.three] using
    ((((nonsingular_iff ..).mp h.xy.ns).2).resolve_right (not_not.mpr (by simp [h.one,h.three]))).symm

lemma Root.eqn {x y : K} (a : XY v x y) :
    y^2 = x^3 + k W.a₂ * x^2 + k W.a₄ * x + k W.a₆ := by
  simpa [h.one,h.three] using (equation_iff ..).mp a.equation

lemma Root.x_ne (a : Aff v) (hv : v ≠ p) : xc v ≠ c := by
  rintro rfl
  have e : yc v ^2 = (0 : K)^2 := (h.eqn a.xy).trans (h.eqn h.xy).symm
  simp at e
  exact hv ((e ▸ a.xy : XY v (xc v) 0).unique h.xy)

lemma Root.chord (a : Aff v) (hv : v ≠ p) :
    (xc v - c) * (xc (v-p) - c) = slopeNum (W.map k) c := by
  let s := yc v / (xc v - c)
  have ne := h.x_ne a hv
  have d := sub_ne_zero.mpr ne
  have hs : s * (xc v-c) = yc v := div_mul_cancel₀ _ d
  rw [sub_eq_add_neg v p,h.neg,(a.xy.chord h.xy ne (hs.trans (sub_zero _).symm)).x_eq]
  simp [addX,h.one,slopeNum]
  apply mul_right_cancel₀ d
  linear_combination h.eqn a.xy - h.eqn h.xy + (s * (xc v-c) + yc v) * hs

end

namespace Root

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag Ratio
attribute [local instance] Ratio.integral

variable {W : WeierstrassCurve K} {p : (sm W).pts K} {c : K}

lemma extend (h : Root p c) (S : Type) [CommRing S] [Algebra K S] :
    Root ((sm W).extend K S p) (algebraMap K S c) :=
  h.map _ _

lemma slope_ne (h : Root p c) : slopeNum W c ≠ 0 := h.d_ne

variable [IsLocalRing S] [Algebra K S] {F H : Type} [Field F] [Algebra K F] [Field H] [Algebra K H]

lemma clear (v : (sm W).pts S)
    (i : S →ₐ[K] H) (z : (sm W).pts H) (e : (sm W).mapPts i v = z) (hv : Aff z)
    (j : S →ₐ[K] F) [IsLocalHom j.toRingHom] (r : (sm W).mapPts j v = 0) (c : K) :
    t z ≠ 0 ∧ ∃ u : Sˣ, j u = 1 ∧ (xc z - algebraMap K H c) * t z^2 = i u := by
  subst z
  have g : Near v := near_of_residue j.toRingHom _ (show Near ((sm W).mapPts j v) by simp [r])
  refine ⟨((g.map _ _).unit hv).ne_zero, ?_⟩
  let a := factor v - algebraMap K S c * t v^2
  have h : j a = 1 := by
    unfold a
    rw [map_sub,map_mul,map_pow,show j (t v) = t ((sm W).mapPts j v) from g.map_t _ _,
      show j (factor v) = factor ((sm W).mapPts j v) from g.map_factor _ _, r]
    simp
  have u : IsUnit a := (isUnit_map_iff j.toRingHom _).mp (show IsUnit (j a) by simp [h])
  refine ⟨u.unit,h,?_⟩
  change _ = i (factor v - _)
  rw [map_sub,map_mul,map_pow,i.commutes,sub_mul,
    show i (t v) = t ((sm W).mapPts i v) from g.map_t _ _,
    show i (factor v) = factor ((sm W).mapPts i v) from g.map_factor _ _,
    GS.mapPts,(g.map _ _).overlap hv]

lemma test_x (h : Root p c) (v : (sm W).pts S)
    (i : S →ₐ[K] (sm W).space.ff) (gen : (sm W).mapPts i v = η W)
    (j : S →ₐ[K] F) [IsLocalHom j.toRingHom]
    (w : (sm W).pts F) (e : (sm W).mapPts j v = w) :
    part p w ≠ 0 ∧ ∃ u : Sˣ,
      xc (η W) - algebraMap K _ c = i u * (part p w)^2 ∧
      (w = 0 → j u = 1) ∧
      (w = (sm W).extend K F p → j u = algebraMap K F (slopeNum W c)) := by
  have pne := h.xy.aff.ne
  have fne := (h.extend F).xy.aff.ne
  unfold part
  by_cases zw : w = 0
  · obtain ⟨tn,u,r,m⟩ := clear v i _ gen (eta_aff pne) j (e.trans zw) c
    rw [zw,zero_sub,spot_off (neg_ne_zero.mpr fne),spot_zero]
    simp only [factorAt]
    refine ⟨one_div_ne_zero tn,u,?_,fun _ => r, fun e => (fne e.symm).elim⟩
    rw [← m]
    field_simp
  rw [spot_off zw,factorAt,div_one]
  by_cases wp : w = (sm W).extend K F p
  · obtain ⟨tn,u,r,m⟩ := clear (v - (sm W).extend K S p) i _ (by simp [gen])
      (eta_sub pne) j (by simp [e,wp]) c
    rw [wp,sub_self,spot_zero,factorAt]
    let b := slopeNum W c
    have ub : IsUnit (algebraMap K S b) := (isUnit_iff_ne_zero.mpr h.slope_ne).map _
    let s := ub.unit / u
    have su : s.val * u.val = algebraMap K S b :=
      congrArg Units.val (div_mul_cancel ub.unit u)
    refine ⟨tn,s,?_, fun e => (fne e).elim, fun _ => ?_⟩
    · have choc := (h.extend _).chord (eta_aff pne) (eta_ne pne _)
      apply mul_right_cancel₀ ((u.isUnit.map i).ne_zero)
      rw [mul_right_comm (i s), ← map_mul,su,i.commutes]
      unfold b
      rw [← m, ← mul_assoc,choc,map_slopeNum]
    · rw [← mul_one (j _), ← r, ← map_mul,su,j.commutes]
  rw [spot_off (sub_ne_zero.mpr wp),factorAt]
  have aw := aff_iff.mpr zw
  have av : Aff v := aff_of_residue j.toRingHom _ (e.symm ▸ aw : Aff ((sm W).mapPts j v))
  have us : IsUnit (xc v - algebraMap K S c) := (isUnit_map_iff j.toRingHom _).mp (by
    change IsUnit (j _)
    rw [map_sub,j.commutes, show j (xc v) = xc ((sm W).mapPts j v) from av.map_x _ _,e]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((h.extend F).x_ne aw wp)))
  refine ⟨one_ne_zero,us.unit,?_, fun e => (zw e).elim, fun e => (wp e).elim⟩
  rw [one_pow,mul_one, us.unit_spec,map_sub,i.commutes,← gen]
  exact congrArg (· - _) (av.map_x _ _).symm

theorem normalized (h : Root p c) (m : ℕ) :
    Normalized (fun _ : ZMod (2*m+1) => p) p p (slopeNum W c ^ m)
      ((xc (η W) - algebraMap K _ c)^m) where
  ne := by
    have pn := h.xy.aff.ne
    exact pow_ne_zero _ (sub_ne_zero.mpr ((h.extend _).x_ne (eta_aff pn) (eta_ne pn _)))
  test v i gen j _ w e := by
    obtain ⟨ne,u,a,b,d⟩ := h.test_x v i gen j w e
    refine ⟨u^m, ?_⟩
    rw [Units.val_pow_eq_pow_val, map_pow,map_pow,map_pow]
    refine ⟨?_, fun e => by rw [b e,one_pow], fun e => by rw [d e]⟩
    rw [a,mul_pow,Finset.prod_const, Finset.card_univ, ZMod.card,
        pow_succ _ (2*m),mul_div_cancel_right₀ _ ne,pow_mul]

theorem ratio (h : Root p c) (m : ℕ) :
    ContactRatio (2*m+1) p p (slopeNum W c ^ m) :=
  ⟨_,h.normalized m⟩

end Root

lemma odd_fixed {A : Type*} [AddCommGroup A] {x : A} (h : -x = x) (m : ℕ) :
    (2*m+1) • x = x := by
  have t : (2:ℕ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h
  rw [add_smul,mul_comm,mul_smul,t,smul_zero,zero_add,one_smul]

namespace Root

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

theorem stampAt {W : WeierstrassCurve K} [W.IsElliptic] {p : (sm W).pts K} {c}
    (h : Root p c) (Q : Scroll W) (m : ℕ) :
    (Q.stampAt (2*m+1) p p p here : K) = slopeNum W c ^ m := by
  simpa using Ratio.unique (Q.contactRatio (odd_fixed h.neg m) h.xy.aff) (h.ratio m)

end Root
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
