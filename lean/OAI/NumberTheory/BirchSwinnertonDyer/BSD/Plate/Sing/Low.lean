module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.PathValue
public import OAI.NumberTheory.BirchSwinnertonDyer.Covers

/-!
Degree-one classes: evaluation on loops identifies with characters
(on a path-connected space). Also finite covers killing a class with
finite coefficients.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}
  {M N : Type} [AddCommGroup M] [AddCommGroup N]

private def fromCycles (p : PathQ x x) : (Co X M).cycles.dg →+ M where
  toFun z := evalPath p z z.2
  map_zero' := evalPath_zero p
  map_add' _ _ := evalPath_add ..

/-- Evaluation of a class on a loop (travel orientation). -/
def evalLoop (p : PathQ x x) : Betti X M →+ M :=
  descend (Co X M).classMap.toAddMonoidHom (fromCycles p)
    (Co X M).surjective_classMap fun z h ↦ by
      obtain ⟨b,e⟩ := (DG.classMap_eq_zero z).mp h
      change evalPath p (z:Co X M) z.2 = 0
      exact (evalPath_congr (hc' := (Co X M).cycle_d b) p e.symm).trans (by simp)

@[simp] theorem evalLoop_cl (p : PathQ x x) (c : Co X M) (hc : (Co X M).Cycle c) :
    evalLoop p ((Co X M).cl c hc) = evalPath p c hc :=
  descend_apply _ _ _ _ (⟨c,hc⟩ : (Co X M).cycles.dg)

@[simp] theorem evalLoop_refl (x : X) (a : Betti X M) : evalLoop (.refl x) a = 0 := by
  induction a using DG.H_induction; simp

@[simp] theorem evalLoop_trans (p q : PathQ x x) (a : Betti X M) :
    evalLoop (p.trans q) a = evalLoop p a + evalLoop q a := by
  induction a using DG.H_induction; simp

@[simp] theorem evalLoop_symm (p : PathQ x x) (a : Betti X M) :
    evalLoop p.symm a = - evalLoop p a := by
  induction a using DG.H_induction; simp

@[simp] theorem evalLoop_cast (p : PathQ x x) (a : Betti X M) (hx : y = x) :
    evalLoop (p.cast hx hx) a = evalLoop p a := by
  induction a using DG.H_induction; simp

theorem evalLoop_conjugate (p : PathQ x y) (q : PathQ y y) (a : Betti X M) :
    evalLoop ((p.trans q).trans p.symm) a = evalLoop q a := by
  induction a using DG.H_induction
  rw [evalLoop_cl, evalLoop_cl, evalPath_trans, evalPath_trans, evalPath_symm]
  abel

@[simp] theorem evalLoop_bPull (p : PathQ x x) {f : X → Y} (hf : Continuous f)
    (a : Betti Y M) :
    evalLoop p (bPull hf M a) = evalLoop (p.push hf) a := by
  induction a using DG.H_induction
  rw [DG.Hom.H_cl, evalLoop_cl, evalLoop_cl]
  exact evalPath_pull ..

@[simp] theorem evalLoop_bCoeff (p : PathQ x x) (u : M →+ N) (a : Betti X M) :
    evalLoop p (bCoeff X u a) = u (evalLoop p a) := by
  induction a using DG.H_induction
  rw [DG.Hom.H_cl, evalLoop_cl, evalLoop_cl]
  exact evalPath_coeff ..

@[simp] theorem evalLoop_smul (p : PathQ x x) {R : Type} [CommRing R] [Module R M]
    (r : R) (a : Betti X M) :
    evalLoop p (r • a) = r • evalLoop p a := by
  rw [← bCoeff_scale, evalLoop_bCoeff]
  rfl

@[simp] theorem evalLoop_part (p : PathQ x x) (i) (a : Betti X M) :
    evalLoop p ((Betti X M).part i a) = if i = 1 then evalLoop p a else 0 := by
  induction a using DG.H_induction
  rw [DG.part_cl, evalLoop_cl, evalLoop_cl]
  exact evalPath_part ..

theorem evalLoop_zero_of_ne (p : PathQ x x) {i} {a : Betti X M}
    (ha : (Betti X M).Deg i a) (hne : i ≠ 1) : evalLoop p a = 0 := by
  rw [← ha.eq, evalLoop_part, _root_.ite_eq_right hne]

@[simp] theorem evalLoop_bCnst (p : PathQ x x) (m : M) : evalLoop p (bCnst X M m) = 0 :=
  evalLoop_zero_of_ne _ (deg_bCnst ..) (by decide)

@[simp] theorem evalLoop_bOne (p : PathQ x x) (R : Type) [CommRing R] :
    evalLoop p (bOne X R) = 0 :=
  evalLoop_bCnst _ 1

/-- Loop character of a Betti class. -/
@[expose] def loopHom (x : X) (a : Betti X M) :
    FundamentalGroup X x →* Multiplicative M where
  toFun p := .ofAdd (evalLoop p a)
  map_one' := congrArg Multiplicative.ofAdd (evalLoop_refl ..)
  map_mul' _ _ := congrArg Multiplicative.ofAdd ((evalLoop_trans ..).trans (add_comm ..))

@[simp] theorem toAdd_loopHom (p : FundamentalGroup X x) (a : Betti X M) :
    (loopHom x a p).toAdd = evalLoop p a := rfl

theorem evalLoop_zpow (p : FundamentalGroup X x) (n : ℤ) (a : Betti X M) :
    evalLoop (p ^ n : FundamentalGroup X x) a = n • evalLoop p a := by
  exact congrArg Multiplicative.toAdd (map_zpow (loopHom x a) p n)

theorem evalLoop_pow (p : FundamentalGroup X x) (n : ℕ) (a : Betti X M) :
    evalLoop (p ^ n : FundamentalGroup X x) a = n • evalLoop p a := by
  exact congrArg Multiplicative.toAdd (map_pow (loopHom x a) p n)

theorem part_one_eq_zero (a : Betti X M)
    (h : ∀ x (p : PathQ x x), evalLoop p a = 0) :
    (Betti X M).part 1 a = 0 := by
  obtain ⟨c,hc,rfl⟩ := DG.exists_cl _ a
  rw [DG.part_cl, DG.cl_eq_zero]
  exact part_one_boundary hc (fun x p ↦ by simpa using h x p)

theorem evalLoop_ext_all {a b : Betti X M} (ha : (Betti X M).Deg 1 a)
    (hb : (Betti X M).Deg 1 b) (h : ∀ x (p : PathQ x x), evalLoop p a = evalLoop p b) :
    a = b := by
  rw [← sub_eq_zero, ← (ha.sub hb).eq]
  exact part_one_eq_zero _ (fun x p ↦ by rw [map_sub, h, sub_self])

section Connected
variable [PathConnectedSpace X]

theorem evalLoop_ext (x : X) {a b : Betti X M} (ha : (Betti X M).Deg 1 a)
    (hb : (Betti X M).Deg 1 b) (h : ∀ p : PathQ x x, evalLoop p a = evalLoop p b) :
    a = b := by
  apply evalLoop_ext_all ha hb
  intro y p
  rw [← evalLoop_conjugate (PathQ.some x y), h, evalLoop_conjugate]

theorem loopHom_inj {a b : Betti X M} (ha : (Betti X M).Deg 1 a)
    (hb : (Betti X M).Deg 1 b) (h : loopHom x a = loopHom x b) :
    a = b :=
  evalLoop_ext x ha hb (fun p ↦ congrArg Multiplicative.toAdd (DFunLike.congr_fun h p))

/-- Characters are represented uniquely by degree-one classes. -/
theorem existsUnique_loopHom (u : FundamentalGroup X x →* Multiplicative M) :
    ∃! a, (Betti X M).Deg 1 a ∧ loopHom x a = u := by
  let v : PathValue X M := {
    on p := (u (PathSys.radial x p)).toAdd
    on_trans _ _ := by rw [PathSys.radial_trans, map_mul]; exact add_comm .. }
  let a := (Co X M).cl v.co v.cycle_co
  have ha : (Betti X M).Deg 1 a := v.deg_co.cl _
  have e : loopHom x a = u := by
    ext p
    change evalLoop p ((Co X M).cl _ _) = (u p).toAdd
    rw [evalLoop_cl, PathValue.evalPath_co]
    exact congrArg (fun q ↦ (u q).toAdd) (PathSys.radial_self _ _)
  exact ⟨a, ⟨ha,e⟩, fun b hb ↦ loopHom_inj hb.1 ha (hb.2.trans e.symm)⟩

end Connected

/-- Criterion for vanishing pullback to a path-connected cover. -/
theorem cover_killing_iff [PathConnectedSpace Y] {f : Y → X}
    (hf : IsCoveringMap f) (e : f ⁻¹' {x})
    {a : Betti X M} (ha : (Betti X M).Deg 1 a) :
    bPull hf.continuous M a = 0 ↔
      ∀ p : PathQ x x, hf.monodromy p e = e → evalLoop p a = 0 := by
  rcases e with ⟨e,he⟩
  change f e = x at he
  subst x
  constructor
  · intro h p hp
    obtain ⟨q,hq⟩ := (hf.monodromy_eq_iff ..).mp hp
    rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hq
    rw [← hq, ← evalLoop_bPull, h, map_zero]
  · intro h
    apply evalLoop_ext e ((bPull hf.continuous M).deg₀ ha) (DG.deg_zero ..)
    intro p
    rw [evalLoop_bPull, map_zero]
    exact h _ (hf.monodromy_map p)

/-- Given a degree one class with finite coefficients, we can kill it by
pullback to a finite cover. -/
theorem exists_cover_killing [OpenLC X] [PathConnectedSpace X] [Finite M]
    {a : Betti X M} (ha : (Betti X M).Deg 1 a) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsFiniteCover p), Function.Surjective p ∧
        bPull hp.continuous M a = 0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : Finite (Multiplicative M) := Finite.of_equiv M Multiplicative.ofAdd
  obtain ⟨E,t,c,p,hp,e,h⟩ := exists_finiteCover_of_subgroup (loopHom x a).ker
  exact ⟨E,t,c,p,hp,hp.isCoveringMap.surjective_of_pathConnected,
    (cover_killing_iff hp.isCoveringMap e ha).mpr (fun q hq ↦ (h q).mp hq)⟩

/-- Read a loop evaluation from a primitive upstairs. -/
theorem evalLoop_of_pull {f : Y → X} (hf : Continuous f)
    {u v : Y} (hu : f u = x) (hv : f v = x) (p : PathQ u v)
    {c : Co X M} (hc : (Co X M).Cycle c)
    {b : Co Y M} (hb : (Co Y M).d b = pull hf M c) :
    evalLoop ((p.push hf).cast hu.symm hv.symm) ((Co X M).cl c hc) =
      atPt v b - atPt u b := by
  rw [evalLoop_cl, evalPath_cast, ← evalPath_pull]
  exact (evalPath_congr (hc' := (Co Y M).cycle_d b) p hb.symm).trans (evalPath_d ..)

theorem evalLoop_cl_q (p : Path x x) (a : Raw X M) (ha : (Raw X M).Cycle a) :
    evalLoop (.mk p) ((Co X M).cl (q X M a) ((q X M).cycle ha)) = a (edge p.continuous) := by
  rw [evalLoop_cl, evalPath_q p ha]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
