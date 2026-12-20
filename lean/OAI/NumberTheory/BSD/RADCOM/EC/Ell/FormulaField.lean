module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Formula

/-!
# Verification of the addition relation on fields

For affine points, compare the columns with the chord/tangent law by
polynomial identities using the three intersection abscissae.
Primitivity is the familiar nonvanishing of the biquadratic matrix.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {E : Curve} {F : Type} [Field F]

section Chord

open WeierstrassCurve

private theorem negY_short (x y : F) : (E.weier F).toAffine.negY x y = -y := by
  simp [Affine.negY, weier, integral, toAffine]

private theorem slope_rel [DecidableEq F] {p y q z : F}
    (hp : E.On p y) (hq : E.On q z)
    (hne : ¬(p = q ∧ y = (E.weier F).toAffine.negY q z)) :
    let m := (E.weier F).toAffine.slope p q y z
    m * (p-q) = y-z ∧
    m * (y+z) = p^2 + p*q + q^2 + E.a := by
  unfold On at hp hq
  by_cases h : p = q
  · subst q
    have hy : y ≠ (E.weier F).toAffine.negY p z := fun he => hne ⟨rfl,he⟩
    rw [Affine.slope_of_Y_ne rfl hy, negY_short]
    rw [negY_short] at hy
    have he : y = z := (sq_eq_sq_iff_eq_or_eq_neg.mp (hp.trans hq.symm)).resolve_right hy
    subst z
    have hn : y + y ≠ 0 := by simpa using sub_ne_zero.mpr hy
    simp [weier, integral, toAffine, hn]
    ring
  · intro m
    have he : m * (p-q) = y-z := by
      rw [show m = _ from Affine.slope_of_X_ne h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    refine ⟨he, mul_left_cancel₀ (sub_ne_zero.mpr h) ?_⟩
    linear_combination (y+z) * he + hp - hq

private theorem chord_poly {p q r y z m n a b : F}
    (hp : y^2 = p^3 + a*p + b)
    (hd : m * (p-q) = y-z)
    (hs : m * (y+z) = p^2 + p*q + q^2 + a)
    (hm : m^2 = p + q + r) (hy : y = m*p+n) :
    z = m*q+n ∧ a = p*q + (p+q)*r + 2*m*n ∧ b = n^2 - p*q*r := by
  subst y
  have hz : z = m*q+n := by linear_combination hd
  subst z
  have ha : a = p*q + (p+q)*r + 2*m*n := by
    linear_combination (p+q)*hm - hs
  subst a
  refine ⟨rfl, rfl, ?_⟩
  linear_combination p^2 * hm - hp

/-- Chord/tangent parameters (slope, intercept, third abscissa). -/
public theorem chord_exists [E.Smooth F] {p y q z : F}
    (hp : E.On p y) (hq : E.On q z) (hne : ¬(p = q ∧ y = -z)) :
    ∃ (m n r w : F) (hr : E.On r w),
      E.affine p y hp + E.affine q z hq = E.affine r w hr ∧
      m^2 = p + q + r ∧ y = m*p+n ∧ w = -(m*r+n) ∧
      z = m*q+n ∧ (E.a : F) = p*q + (p+q)*r + 2*m*n ∧
      (E.b : F) = n^2 - p*q*r := by
  classical
  let W := (E.weier F).toAffine
  have hne' : ¬(p = q ∧ y = W.negY q z) := by rwa [negY_short]
  let m := W.slope p q y z
  let n := y - m*p
  let r := W.addX p q m
  let w := W.addY p q y m
  have hr : E.On r w := (E.equation_iff ..).mp
    (Affine.equation_add ((E.equation_iff ..).mpr hp) ((E.equation_iff ..).mpr hq) hne')
  obtain ⟨hd,hs⟩ := slope_rel hp hq hne'
  have hm : m^2 = p + q + r := by
    simp [r, W, Affine.addX, weier, integral]
  have hy : y = m*p+n := by unfold n; ring
  refine ⟨m,n,r,w,hr,?_,hm,hy,?_, chord_poly hp hd hs hm hy⟩
  · exact Affine.Point.add_some hne'
  · unfold w
    rw [Affine.addY, negY_short, Affine.negAddY]
    change -(m * (r - p) + y) = _
    unfold n; ring

end Chord

namespace Kum

variable {R : Type} [CommRing R]

-- Largest polynomial check.
private theorem chord_v₁ (p q m n t : R) (hm : m^2 = p+q+t) :
    let a := p*q + (p+q)*t + 2*m*n
    let b := n^2 - p*q*t
    let T := col a b ⟨p,1,m*p+n⟩ ⟨q,1,m*q+n⟩ false
    T.v = -(m*t+n) * T.u ^ 2 := by
  dsimp [col, h, w₁]
  grind only

private theorem chord_rep (p q m n t : R) (hm : m^2 = p+q+t) (i) :
    let a := p*q + (p+q)*t + 2*m*n
    let b := n^2 - p*q*t
    let T := col a b ⟨p,1,m*p+n⟩ ⟨q,1,m*q+n⟩ i
    T.Rep ⟨t,1,-(m*t+n)⟩ := by
  dsimp only
  refine ⟨(col _ _ _ _ i).u, Kum.ext ?_ (one_mul _).symm ?_⟩
  · cases i
    · dsimp [col, g, h, scale]
      grind only
    · dsimp [col, h, r, scale]
      grind only
  · cases i
    · exact chord_v₁ p q m n t hm
    · dsimp [col, w₂, r, scale]
      grind only

private theorem vertical_rep {p y a b : R} (hp : y^2 = p^3+a*p+b) (i) :
    (col a b ⟨p,1,-y⟩ ⟨p,1,y⟩ i).Rep ⟨1,0,0⟩ := by
  refine ⟨(col _ _ _ _ i).x, Kum.ext (one_mul _).symm ?_ ?_⟩
  · cases i
    · dsimp [col, h, scale]; grind only
    · simp [col, r]
  · cases i
    · simp [col, w₁]
    · simp [col, w₂]

end Kum

public theorem Point.addRel_toProj [E.Smooth F] (P Q : E.Point F) :
    P.toProj.AddRel Q.toProj (P+Q).toProj := by
  induction P using E.cases (F := F) with
  | zero =>
    rw [zero_add, toProj_zero]
    exact Q.toProj.addRel_zero.comm
  | affine p y hp =>
    induction Q using E.cases (F := F) with
    | zero =>
      rw [add_zero, toProj_zero]
      apply Proj.addRel_zero
    | affine q z hq =>
      by_cases he : p = q ∧ y = -z
      · obtain ⟨rfl,rfl⟩ := he
        have hs : E.affine p (-z) hp + E.affine p z hq = 0 := by
          rw [← neg_affine_eq p z hq, neg_add_cancel]
        intro i
        rw [hs, toProj_zero, toProj_affine, toProj_affine,
          Proj.col, Proj.kum_affine, Proj.kum_affine, Proj.kum_zero]
        exact Kum.vertical_rep hq i
      · obtain ⟨m,n,r,w,hr,hs,hm,hy,hw,hz,ha,hb⟩ := chord_exists hp hq he
        intro i
        rw [hs, toProj_affine, toProj_affine, toProj_affine,
          Proj.col, Proj.kum_affine, Proj.kum_affine, Proj.kum_affine, colK,
          hy, hz, hw, ha, hb]
        exact Kum.chord_rep p q m n r hm i

namespace Kum

private theorem prim_affine (p q y z a b : F) (htwo : (2 : F) ≠ 0)
    (hdisc : 4*a^3 + 27*b^2 ≠ 0) :
    ∃ i, (col a b ⟨p,1,y⟩ ⟨q,1,z⟩ i).Prim := by
  by_contra hn
  simp only [prim_iff, isUnit_iff_ne_zero, not_exists, not_or, not_ne_iff] at hn
  obtain ⟨hg,hplus⟩ := hn false
  obtain ⟨hminus,hr⟩ := hn true
  simp [col, r, sub_eq_zero] at hr
  subst q
  have hf : p^3 + a*p + b = 0 := by
    apply (mul_eq_zero.mp (show (2:F)^2 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ htwo)
    dsimp [col, h] at hplus hminus
    linear_combination hplus + hminus
  have hd : (3*p^2+a)^2 = 0 := by
    dsimp [col, g] at hg
    linear_combination hg + 8*p*hf
  have ha : a = -(3*p^2) := by
    have := sq_eq_zero_iff.mp hd
    linear_combination this
  subst a
  have hb : b = 2*p^3 := by linear_combination hf
  subst b
  exact hdisc (by ring)

end Kum

public theorem Proj.col_prim_field [hs : E.Smooth F] (P Q : E.Proj F) :
    ∃ i, (P.col Q i).Prim := by
  induction P using Proj.cases with
  | zero =>
    obtain ⟨i, hi⟩ := Q.col_prim_zero
    exact ⟨i, by rw [col_comm]; exact hi⟩
  | affine p y hp =>
    induction Q using Proj.cases with
    | zero => apply col_prim_zero
    | affine q z hq =>
      simp only [col, kum_affine, colK]
      apply Kum.prim_affine _ _ _ _ _ _ hs.two.ne_zero
      simpa using hs.discr.ne_zero

end OAI.NumberTheory.BSD.RADCOM.Curve
