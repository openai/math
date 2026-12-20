module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Framed
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.KbI
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral

/-!
# Rational substitutions on Compatible points

From level D' to level D using integral matrix B = D'/D • P.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space

public abbrev Ax (E : Curve) := E.powX KB color

variable {E : Curve} {D D' : ℕ} {P Q B : QMat ℕ ℕ}

private def shift (p : Compatible (Ax E)) {n : ℕ} (hn : 0 < n)
    {f : Ax E ⟶ Ax E} (hf : f.Additive) : Compatible (Ax E) where
  get D hD := (p.get (D*n) (Nat.mul_pos hD hn)).map hf
  compatible := by
    intro D m hD hm
    rw [p.compatible (Nat.mul_pos hD hn) hm, Framed.map_map, Framed.map_map]
    have e : D * n * m = D * m * n := mul_right_comm ..
    have e' : p.get _ (Nat.mul_pos (Nat.mul_pos hD hn) hm) =
        p.get _ (Nat.mul_pos (Nat.mul_pos hD hm) hn) := by congr 1
    rw [e']
    apply Framed.map_congr
    rw [hf.nsmul_comp, Hom.comp_nsmul, Category.id_comp, Category.comp_id]

public lemma clears (hP : P.Allowed) : ∃ n : ℕ, 0 < n ∧ (n • P).Integral True color color :=
  (divFilter.eventually_pos.and hP.eventually_integral).exists

public def subPoint (hP : P.Allowed) (p : Compatible (Ax E)) : Compatible (Ax E) :=
  shift p (clears hP).choose_spec.1 (E.lin_additive kbI color color ((clears hP).choose • P))

public lemma subPoint_get (hP : P.Allowed) (p : Compatible (Ax E)) (hD : 0 < D) (hD' : 0 < D')
    (hB : B.Integral True color color) (e : D' • P = D • B) :
    (subPoint hP p).get D hD = (p.get D' hD').map (E.lin_additive kbI color color B) := by
  let n := (clears hP).choose
  have hn : 0 < n := (clears hP).choose_spec.1
  have hA : (n • P).Integral True color color := (clears hP).choose_spec.2
  change (p.get (D*n) (Nat.mul_pos hD hn)).map (E.lin_additive kbI color color (n • P)) = _
  have e' : p.get _ (Nat.mul_pos hD' (Nat.mul_pos hD hn)) =
      p.get _ (Nat.mul_pos (Nat.mul_pos hD hn) hD') := by congr 1; exact mul_comm ..
  rw [p.compatible (Nat.mul_pos hD hn) hD', p.compatible hD' (Nat.mul_pos hD hn), e',
    Framed.map_map, Framed.map_map]
  apply Framed.map_congr
  rw [(E.lin_additive ..).nsmul_comp, (E.lin_additive ..).nsmul_comp,
    Category.id_comp, Category.id_comp, ← E.lin_nsmul kbI hA, ← E.lin_nsmul kbI hB,
    smul_comm D' n, e, mul_comm D n, mul_smul]

public lemma subPoint_comp (hP : P.Allowed) (hQ : Q.Allowed) (p : Compatible (Ax E)) :
    subPoint hP (subPoint hQ p) = subPoint (hP.mul hQ) p := by
  obtain ⟨n,hn,hA⟩ := clears hP
  obtain ⟨m,hm,hB⟩ := clears hQ
  apply Compatible.ext
  intro D hD
  have h := Nat.mul_pos (Nat.mul_pos hD hn) hm
  have e : (D * n * m) • (P * Q) = D • ((n • P) * (m • Q)) := by
    rw [mul_smul, mul_smul, smul_mul_assoc, mul_smul_comm]
  rw [subPoint_get hP _ _ (Nat.mul_pos hD hn) hA (mul_smul ..),
    subPoint_get hQ _ _ h hB (mul_smul ..), Framed.map_map,
    subPoint_get (hP.mul hQ) _ _ h (hA.mul hB) e]
  exact Framed.map_congr _ (E.lin_mul kbI hA hB).symm

public def pre (hP : P.Allowed) : Large (Ax E) →ₐ[KB] Large (Ax E) :=
  AlgHom.pi fun p => Pi.evalAlgHom _ _ (subPoint hP p)

public lemma pre_apply (hP : P.Allowed) (s : Large (Ax E)) (p : Compatible (Ax E)) :
    pre hP s p = s (subPoint hP p) := by rfl

public lemma pre_comp (hP : P.Allowed) (hQ : Q.Allowed) (s : Large (Ax E)) :
    pre hQ (pre hP s) = pre (hP.mul hQ) s := by
  funext p
  rw [pre_apply, pre_apply, pre_apply, subPoint_comp]

public lemma pre_emb (hP : P.Allowed) (hD : 0 < D) (hD' : 0 < D')
    (hB : B.Integral True color color) (e : D' • P = D • B)
    (L : Line (Ax E)) (s : (Ax E).Fn) :
    pre hP (emb D L s) = emb D' (L.pull (E.lin kbI color color B))
      ((E.lin kbI color color B).comap s) := by
  funext p
  rw [pre_apply, emb_apply hD, emb_apply hD', subPoint_get _ _ _ hD' hB e, Framed.eval_map]

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
