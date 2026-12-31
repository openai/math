module

public import OAI.NumberTheory.Langlands.FiniteRS.Interim
public import OAI.NumberTheory.Langlands.FiniteRS.EqualScale
import OAI.NumberTheory.Langlands.FiniteRS.Entries
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.ContinuousMonoidHomApply

/-! # Properties by padding -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter _root_.MeasureTheory BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma correction_dual (x y : Irr K) [BasicTheory K] :
    correction x.dual y.dual = (correction x y)⁻¹ := by
  rw [correction,correction,Irr.rank_dual,Irr.central_dual,
    ContinuousMonoidHom.inv_apply,inv_pow,map_inv]

omit [IsUltrametricDist K] in
lemma correction_conjugate (x y : Irr K) :
    correction x.conjugate y.conjugate = (correction x y).conjugate := by
  rw [correction,correction,Irr.rank_conjugate,MerUnits.conjugate_const,map_pow (Units.map _)]
  congr 2
  exact Units.ext (Irr.coe_central_conjugate ..)

lemma correction_twist (χ δ : LocalChar K) {x y : Irr K} (h : x.rank = y.rank) :
    correction (x.twist χ) (y.twist δ) = correction x y := by
  have sq : δ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  have even : Even (y.rank * (y.rank-1)) := by
    rw [Nat.even_mul]
    simp only [Nat.even_iff]
    omega
  rw [correction, correction,Irr.rank_twist,h,Irr.central_twist]

  obtain ⟨n,e⟩ := even
  rw [ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.pow_apply,mul_pow, ← pow_mul,e,
    ← two_mul,pow_mul,sq,one_pow,mul_one]

variable [CrossingInput] [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K}
  (hc : ψ ≠ 1)

include hc

private lemma applyPad {F G : Irr K → Irr K → MerUnits} (f : Bichar F) (g : Bichar G)
    (h : ∀ ⦃m⦄ ⦃π τ : SmRep (MGL m K)⦄ ⦃μ⦄, Good (d:=0) ψ π τ μ →
      F (Irr.ofRep π) (Irr.ofRep τ) = G (Irr.ofRep π) (Irr.ofRep τ)) (x y) :
    F x y = G x y := by
  refine f.unique g (fun x y gx gy px hr => ?_) x y
  have e : Good (d:=0) ψ (x.repAt rfl) (y.repAt hr.symm) (dQ ψ) :=
    ⟨px,generic_rep gx hc _,generic_rep gy (inv_ne_one.mpr hc) _,dQ_measure ψ⟩
  simpa only [Irr.ofRep_repAt] using h e

omit hc in
private lemma Good.corrected {m} {π τ : SmRep (MGL m K)} {μ}
    (g : Good (d:=0) ψ π τ μ) :
    eqRatio ψ π τ =
      (correction (Irr.ofRep π) (Irr.ofRep τ) * interim ψ (Irr.ofRep π) (Irr.ofRep τ)).val :=
  ratio_interim g.pos g.left g.right


lemma interim_conjugate (x y : Irr K) :
    (interim ψ x y).conjugate = interim ψ⁻¹ x.conjugate y.conjugate := by
  refine applyPad hc ((interim_bichar hc).map MerUnits.conjugate)
    (((interim_bichar (inv_ne_one.mpr hc)).comp_left Joined.conjugate).comp_right
      Joined.conjugate) ?_ x y
  intro _ _ _ _ g
  have e := g.ratio_conj
  rw [g.corrected,g.conjugate_pair.corrected,← MerUnits.val_conjugate,map_mul MerUnits.conjugate,
    ← Irr.conjugate_ofRep g.left.irred, ← Irr.conjugate_ofRep g.right.irred,
    correction_conjugate] at e
  exact mul_left_cancel (MerUnits.val_injective e.symm)

lemma interim_reflect (x y : Irr K) :
    (interim ψ⁻¹ x.dual y.dual).reflect 1 = (interim ψ x y)⁻¹ := by
  refine applyPad hc ((((interim_bichar (inv_ne_one.mpr hc)).comp_left Joined.dual).comp_right
      Joined.dual).map (MerUnits.reflect 1)) (interim_bichar hc).inv ?_ x y
  intro _ _ _ _ g
  have e := g.ratio_reflect
  rw [g.corrected,g.dual_pair.corrected,← MerUnits.val_reflect,map_mul (MerUnits.reflect _),
    ← Irr.dual_ofRep g.left.irred, ← Irr.dual_ofRep g.right.irred, correction_dual,map_inv,
    correction,MerUnits.reflect_const,← map_mul, mul_mul_mul_comm,inv_mul_cancel,one_mul,
    ← map_one MerUnits.val] at e
  exact eq_inv_of_mul_eq_one_left (MerUnits.val_injective e)


lemma interim_twists {χ δ : LocalChar K} {z : ℂ} (h : χ * δ = LocalChar.normPow K z)
    (x y : Irr K) :
    interim ψ (x.twist χ) (y.twist δ) = (interim ψ x y).translate z := by
  refine applyPad hc (((interim_bichar hc).comp_left (Joined.twist χ)).comp_right
      (Joined.twist δ)) ((interim_bichar hc).map (MerUnits.translate z)) ?_ x y
  intro _ π τ μ g
  have g' : Good (d:=0) ψ (π.detTwist χ) (τ.detTwist δ) μ :=
    ⟨g.pos,g.left.twist _,g.right.twist _,g.measure⟩
  have e := g.ratio_twist h
  rw [g.corrected,g'.corrected, ← MerUnits.val_translate,map_mul (MerUnits.translate z),
    ← Irr.twist_ofRep g.left.irred, ← Irr.twist_ofRep g.right.irred,correction_twist χ δ
      (by rw [Irr.rank_ofRep,Irr.rank_ofRep]),
    correction,MerUnits.translate_const] at e
  exact mul_left_cancel (MerUnits.val_injective e)

omit hc [MeasurableSpace K] [BorelSpace K] in
lemma rank_bichar (b : MerUnits) : Bichar (fun x y : Irr K => b ^ (x.rank * y.rank)) where
  left _ _ _ h t := by rw [h.rank,add_mul,pow_add]
  right _ _ _ h t := by rw [h.rank,mul_add,pow_add]

variable [FourierScale K]

lemma interim_scale (a : Kˣ) (x y : Irr K) :
    interim (ψ.scale a) x y =
      centralPower a y x * centralPower a x y *
        scaleFactor a ^ (x.rank * y.rank) * interim ψ x y := by
  have hi := mt (AddCharacter.scale_unit_eq_one a).mp hc
  refine applyPad hc (interim_bichar hi)
    ((((power_bichar a).swap.mul (power_bichar a)).mul (rank_bichar (scaleFactor a))).mul
      (interim_bichar hc)) ?_ x y
  intro _ π τ μ g
  have g' : Good (d:=0) (ψ.scale a) π τ μ :=
    ⟨g.pos,g.left.change hi,g.right.change (inv_ne_one.mpr hi),g.measure⟩
  apply mul_left_cancel (a := correction (Irr.ofRep π) (Irr.ofRep τ))
  rw [mul_left_comm (correction _ _) (_ * scaleFactor _ ^ _)]
  apply MerUnits.val_injective
  rw [← g'.corrected,map_mul, ← g.corrected,
    g.ratio_scale a (Irr.hasCentral_ofRep g.left.irred) (Irr.hasCentral_ofRep g.right.irred),
    map_mul MerUnits.val,centralPower,centralPower,Irr.rank_ofRep,Irr.rank_ofRep,
    ← map_mul (MerUnits.const),MerUnits.val_const,Units.val_mul,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]


lemma interim_symm (x y : Irr K) : interim ψ x y = interim ψ y x := by
  have e := interim_scale hc (-1) y x
  have one : scaleFactor (-1 : Kˣ) = 1 := by simp [scaleFactor,coe_modulus]
  rw [one,one_pow,mul_one,Units.val_neg,Units.val_one,
    AddCharacter.scale_neg,AddCharacter.scale_one,interim,← cross_flip hc x y,
    mul_comm (centralPower _ x y),mul_assoc] at e
  rw [interim,mul_left_cancel e, ← mul_assoc,power_minus, ← mul_pow,minus_sq,one_pow,one_mul]

end OAI.NumberTheory.Langlands.FiniteRS
