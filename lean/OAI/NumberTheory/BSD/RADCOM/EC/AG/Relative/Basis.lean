module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Faithful

/-! Bases of sections obtained from relative rows at a local-ring fiber. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]

def FiberPt.evalAt [IsLocalRing R] (q : FiberPt Y R) (x : T.base q.φ (LR.self R)) :
    (T.prod Y).Fn →+* R :=
  (Fn.eval (show T.prod Y _ from (x, q.test (LR.self R)))).toRingHom

namespace RelRow

variable {L : Line (T.prod Y)} {V : Bundle Y m} {e : Matrix Unit m (T.prod Y).Fn}
variable (h : RelRow L V e) [IsLocalRing R] (q : FiberPt Y R)

/-- Fiber coefficients to sections. -/
def fiberEquiv (h : RelRow L V e) (q : FiberPt Y R) :
    Matrix m Unit R ≃ₗ[R] (q.fiber L).sects :=
  (V.coords q).symm.trans (.ofBijective _ (h.bijective q))

lemma fiberEquiv_eval (c : Matrix m Unit R)
    (x : T.base q.φ (LR.self R)) :
    (h.fiberEquiv q c).val x =
      (e.map (q.evalAt x) * c) () () := by
  obtain ⟨s,rfl⟩ := (V.coords q).surjective c
  unfold fiberEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change (q.pushEval h.mem s).val x = _
  rw [FiberPt.pushEval_val]
  change ((e.map (q.spec T) * s.val.map (T.base q.φ).toPt.comap).map (Fn.eval x)) () () = _
  rw [Matrix.map_mul]
  rfl

/-- A version with target line specified (via equality). -/
def fiberEquivOf (h : RelRow L V e) (q : FiberPt Y R) {L' : Line (T.base q.φ)}
    (hL : q.fiber L = L') : Matrix m Unit R ≃ₗ[R] L'.sects :=
  hL ▸ h.fiberEquiv q

lemma fiberEquivOf_eval {L' : Line (T.base q.φ)} (hL : q.fiber L = L')
    (c : Matrix m Unit R) (x : T.base q.φ (LR.self R)) :
    (h.fiberEquivOf q hL c).val x = (e.map (q.evalAt x) * c) () () := by
  subst L'
  exact h.fiberEquiv_eval q c x

lemma fiberEquivOf_eval_at {L' : Line (T.base q.φ)} (hL : q.fiber L = L')
    (c : Matrix m Unit R) (x : Y ⟶ T) :
    (h.fiberEquivOf q hL c).val (show T.base q.φ (LR.self R) from x (q.test _)) =
      ((e.map (x.pair (𝟙 _)).comap).map q.now * c) () () :=
  h.fiberEquivOf_eval q hL c _

section

variable [IsLocalRing A] (y : pt A ⟶ Y)
variable {L' : Line T}

/-- Ground-ring specialization. -/
def pointEquiv (h : RelRow L V e) (y : pt A ⟶ Y)
    (hL : L.pull (Hom.pair (𝟙 T) (T.toPt ≫ y)) = L') :
    Matrix m Unit A ≃ₗ[A] L'.sects :=
  h.fiberEquivOf ⟨RingHom.id A,y⟩ hL

lemma pointEquiv_eval (hL : L.pull (Hom.pair (𝟙 T) (T.toPt ≫ y)) = L')
    (c : Matrix m Unit A) (x : T (LR.self A)) :
    (h.pointEquiv y hL c).val x =
      (e.map (Fn.eval (show T.prod Y _ from (x, value y))) * c) () () :=
  h.fiberEquivOf_eval ⟨RingHom.id A,y⟩ hL c x

lemma pointEquiv_vecOne (hL : L.pull (Hom.pair (𝟙 T) (T.toPt ≫ y)) = L')
    (i : m) (x : T (LR.self A)) :
    (h.pointEquiv y hL (Mat.vecOne A i)).val x = e () i (x, value y) := by
  rw [pointEquiv_eval, Mat.mul_vecOne]; rfl

end

end RelRow
end OAI.NumberTheory.BSD.RADCOM.AG
