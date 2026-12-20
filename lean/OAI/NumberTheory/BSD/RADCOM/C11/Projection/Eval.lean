module
public import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Service
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Gauged
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Read
import OAI.NumberTheory.BSD.RADCOM.MatrixUnits.Op

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Projection
open Sheet C11EC AG Matrix

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {Ω : Type}

section Unit

variable {I Λ : Type} {g : Grid W I Λ} {act : (Ω → KB) →ₐ[KB] W.End}
variable {n : ℕ} (s : Slots g act n)


private def shift (p : Fin n → I → Γ) : W.End :=
  ∑ i, s.μ.e i i * g.σ (p i)

private lemma e_shift (p : Fin n → I → Γ) (l k : Fin n) :
    s.μ.e l k * shift s p = g.σ (p k) * s.μ.e l k := by
  simp [shift, Finset.mul_sum, ← mul_assoc, s.μ.mul, ite_mul,
    ((s.commutes l k).σ (p k)).eq]

private lemma shift_inv (p q : Fin n → I → Γ) (h : ∀ i, p i + q i = 0) :
    shift s p * shift s q = 1 := by
  rw [shift, Finset.sum_mul]
  apply Eq.trans _ s.μ.sum
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [((s.commutes i i).σ _).eq, mul_assoc, e_shift, ← mul_assoc,
    ← g.σ_add, h, g.σ_zero, one_mul]

private def shiftUnit (p : Fin n → I → Γ) : W.Endˣ :=
  ⟨shift s p, shift s (fun i => -p i),
    shift_inv s _ _ (fun _ => add_neg_cancel _),
    shift_inv s _ _ (fun _ => neg_add_cancel _)⟩

private def actorMat :
    Matrix (Fin n) (Fin n) (GridBase I Λ → KB) →ₐ[KB] W.End :=
  s.μ.act g.B (fun i j => (s.commutes i j).B)

variable (p : Fin n → I → Γ) (F : GridBase I Λ → Matrix (Fin n) (Fin n) KB)
variable (hF : ∀ u, IsUnit (F u))

private def packMat (hF : ∀ u, IsUnit (F u)) :
    (Matrix (Fin n) (Fin n) (GridBase I Λ → KB))ˣ :=
  Units.map Matrix.piRingEquiv.symm.toRingHom.toMonoidHom
    ⟨F, fun u => ((hF u).unit⁻¹).val,
      funext (fun u => (hF u).unit.val_inv), funext (fun u => (hF u).unit.inv_val)⟩

/-- Apply a matrix of grid functions and then shift each slot. -/
public def unit (hF : ∀ u, IsUnit (F u)) : W.Endˣ :=
  shiftUnit s p * Units.map (actorMat s).toMonoidHom (packMat F hF)

public lemma unit_mem
    (R : Subring W.End) (hB : ∀ f, g.B f ∈ R) (hσ : ∀ t, g.σ t ∈ R)
    (hμ : ∀ i j, s.μ.e i j ∈ R) :
    (unit s p F hF).val ∈ R ∧ ((unit s p F hF)⁻¹).val ∈ R := by
  have h₁ (p) : shift s p ∈ R :=
    R.sum_mem (fun i _ => R.mul_mem (hμ ..) (hσ _))
  have h₂ (Z) : actorMat s Z ∈ R := by
    rw [actorMat, MatrixUnits.act_apply]
    exact R.sum_mem (fun i _ => R.sum_mem (fun j _ => R.mul_mem (hB _) (hμ ..)))
  exact ⟨R.mul_mem (h₁ p) (h₂ (packMat F hF).val),
    R.mul_mem (h₂ ((packMat F hF)⁻¹).val) (h₁ (fun i => -p i))⟩

private lemma diagonal_act (f : Fin n → GridBase I Λ → KB) :
    act (fun ω => f (s.slot ω) (s.loc ω)) = actorMat s (diagonal f) := by
  rw [actorMat, MatrixUnits.act_diagonal]
  simp only [← s.projector, ← s.actor, ← map_mul, ← map_sum]
  apply congrArg act
  funext ω
  simp [Finset.sum_apply]

public lemma unit_slot (f : Fin n → GridBase I Λ → KB) (l k : Fin n) :
    s.μ.e l k * ((unit s p F hF).val * act (fun ω => f (s.slot ω) (s.loc ω))) =
      ∑ j, g.σ (p k) * g.B (fun u => F u k j * f j u) * s.μ.e l j := by
  rw [diagonal_act s]
  change _ * ((shift s p * actorMat s (packMat F hF).val) * _) = _
  rw [mul_assoc (shift s p), ← map_mul, ← mul_assoc, e_shift, mul_assoc,
    actorMat, MatrixUnits.e_mul_act, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal, ← mul_assoc]
  rfl

end Unit

section Pi

variable (y : Ω → Tor2) (act : (Ω → KB) →ₐ[KB] W.End)
variable (gauge : Tor2 → W.Endˣ)

variable (a : Tor2) (w : BVec) (H : Line M) (d : ℤ)

/-- Entries of the row evaluating sections at one point. -/
@[expose] public def row (r : Γ) (i : Fin d.toNat) : W.End :=
  (gauge (pathT a w r)).val * act (fun ω => pathRow a w H d r () i (torspt (y ω)))

/-- Evaluation code, using scalar frames. -/
@[expose] public def evalCode : SectCode W Γ where
  obj := W.cols (Fin d.toNat)
  ev r := W.opRow (row y act gauge a w H d r)
  on_ev _ := W.opRow_on _

variable {H d}

public lemma sec_eq [PathFacts] (h : IsTwist H d) (hd : 0 < d) (S : Finset Γ) :
    (piGaugeOp y act gauge).sec a w H d S =
      ((evalCode y act gauge a w H d).evs (fun i : S => i.val)).im := by
  classical
  let P := piGaugeOp y act gauge
  let x := fun ω => torspt (y ω)
  let e := piFrame x (pathVB a w H d)
  let t := fun r : S => pathT a w r.val
  let m := fun r : S => pathRow a w H d r.val
  let Q := Matrix.of (fun r : S => row y act gauge a w H d r.val)
  have he : P.Frame (pathVB a w H d) e := piFrame_spec x _
  have hm (r : S) := PathFacts.pathRow_mem h hd a w r.val
  have hm' : Mat.rows m ∈ (pathVB a w H d).hom (Bundle.lines fun r => torLine (t r)) :=
    Bundle.mem_lines_right.mpr hm
  have hQ : P.gaugedMat t e m = Q :=
    Matrix.ext (fun r i => congrArg ((gauge (t r)).val * ·)
      (congrArg act (funext (pi_readMat x (hm r) () i))))
  exact (P.im_gaugedArr_congr (P.frame_spec _) he hm').trans
    (congrArg (fun B => (W.opMat B).im) hQ)

end Pi
end OAI.NumberTheory.BSD.RADCOM.C11.Projection
