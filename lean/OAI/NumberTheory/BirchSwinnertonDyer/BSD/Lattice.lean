module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
public import Mathlib.Topology.Covering.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import Mathlib.Topology.Covering.Quotient

/-!
Pairing H¹ against the lattice in a connected algebraic group.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing
open scoped BSD.Common.Analytic

public noncomputable section

namespace BSD.Plate.Arc

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup X] [TopologicalSpace X]
  {e : V →+ X} (h : IsCoveringMap e)

/-- Loop via a straight segment upstairs. -/
@[expose] def run (v : V) (hv : e v = 0) : PathQ (0:X) 0 :=
  ((PathQ.mk (Path.segment 0 v)).push
    h.continuous).cast (map_zero _).symm hv.symm


lemma mono_add (x y z : V) (hx : e x = 0) (hy : e y = 0) (hz : e z = 0)
    (hz' : z = x + y) :
    h.monodromy (run h y hy) ⟨x,hx⟩ = ⟨z,hz⟩ := by
  apply (IsCoveringMap.monodromy_eq_iff ..).mpr
  let q := Path.segment 0 y
  let q' := (q.map (continuous_const (y := x) |>.add continuous_id)).cast
    (add_zero _).symm hz'
  refine ⟨PathQ.mk q',?_⟩
  rw [run,Path.Homotopic.Quotient.cast_cast]
  apply congrArg PathQ.mk
  ext t
  change e (x + q t) = e (q t)
  rw [map_add,hx,zero_add]

lemma eq_run_iff (p) (x) (hx : e x = 0) :
    p = run h x hx ↔ h.monodromy p ⟨0,map_zero _⟩ = ⟨x,hx⟩ := by
  rw [IsCoveringMap.monodromy_eq_iff]
  change _ ↔ ∃ q : PathQ 0 x, _
  constructor
  · rintro rfl
    rw [run, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    exact ⟨_, rfl⟩
  · rintro ⟨q,hq⟩
    rw [run, Subsingleton.elim (PathQ.mk _) q, hq,
      Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]


lemma evalLoop_bPull {V' X' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [AddCommGroup X'] [TopologicalSpace X']
    {e' : V' →+ X'} (h' : IsCoveringMap e')
    {M : Type} [AddCommGroup M] {f : X → X'} (hf : Continuous f)
    {x : V} {y : V'} (hx : e x = 0) (hy : e' y = 0)
    (hh : ∀ t : ℝ, f (e (t • x)) = e' (t • y))
    (a : Betti X' M) :
    evalLoop (run h x hx) (bPull hf M a) = evalLoop (run h' y hy) a := by
  have he : f 0 = 0 := by simpa using hh 0
  have g : (run h x hx).push hf = (run h' y hy).cast he he := by
    rw [run,run,PathQ.push_cast]
    apply congrArg PathQ.mk
    ext t
    change f (e (Path.segment _ _ t)) = e' (Path.segment _ _ t)
    rw [Path.segment_apply,Path.segment_apply]
    simp [AffineMap.lineMap_apply, hh]
  rw [Sing.evalLoop_bPull,g,evalLoop_cast]

end BSD.Plate.Arc

namespace BSD.Common.GS

open Function CategoryTheory

variable (G : GS ℂ) [G.IsSmooth] [G.GeomConnected]

theorem isCoveringMap_exp : IsCoveringMap G.exp := by
  have hq := G.isOpenMap_exp.isQuotientMap G.continuous_exp G.surjective_exp_complex
  have hd : IsDiscrete (G.lattice : Set G.Lie) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology G.lattice))
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hd).isCoveringMap


/-- Loop for a lattice element. -/
@[expose] def loopLattice (x : G.lattice) : PathQ (0 : G.pt (.id ℂ)) 0 :=
  Arc.run G.isCoveringMap_exp x x.prop

lemma eq_loopLattice_iff (p) (x : G.lattice) :
    p = G.loopLattice x ↔ G.isCoveringMap_exp.monodromy p ⟨0,map_zero _⟩ = x :=
  Arc.eq_run_iff ..

lemma loopLattice_bijective : Bijective G.loopLattice := by
  constructor
  · intro x y e
    exact ((G.eq_loopLattice_iff _ x).mp rfl).symm.trans ((G.eq_loopLattice_iff ..).mp e)
  · intro p
    exact ⟨_, ((G.eq_loopLattice_iff ..).mpr rfl).symm⟩

lemma loopLattice_add (x y) :
    G.loopLattice (x+y) = (G.loopLattice x).trans (G.loopLattice y) := by
  rw [eq_comm, eq_loopLattice_iff, IsCoveringMap.monodromy_trans_apply,
    (G.eq_loopLattice_iff ..).mp rfl]
  exact Arc.mono_add _ _ _ _ _ _ _ rfl

def fundLattice :
    Multiplicative G.lattice ≃* FundamentalGroup (G.pt (.id ℂ)) 0 where
  __ := Equiv.ofBijective
    (fun x : Multiplicative G.lattice ↦ (G.loopLattice x.toAdd : FundamentalGroup (G.pt (.id ℂ)) 0))
    (by exact G.loopLattice_bijective)
  map_mul' x y := by
    change G.loopLattice (_ + _) = _
    rw [add_comm, loopLattice_add]
    rfl


variable {M N R : Type} [AddCommGroup M] [AddCommGroup N] [CommRing R]

variable (M) in
/-- Evaluations of any Betti class on periods. -/
def evalLattice : Betti (G.pt (.id ℂ)) M →+ (G.lattice →ₗ[ℤ] M) :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.toIntLinearMap <|
      AddMonoidHom.mk' (fun x ↦ evalLoop (G.loopLattice x) a)
        (fun x y ↦ by rw [loopLattice_add,evalLoop_trans]))
    fun a b ↦ LinearMap.ext fun _ ↦ map_add (evalLoop _) a b

lemma evalLattice_apply (a) (x) :
    G.evalLattice M a x = evalLoop (G.loopLattice x) a := by rfl

lemma evalLattice_smul [Module R M] (r : R) (a) :
    G.evalLattice M (r • a) = r • G.evalLattice M a := by
  ext; simp [evalLattice_apply]

lemma evalLattice_bCoeff (f : M →+ N) (a) (x) :
    G.evalLattice N (bCoeff _ f a) x = f (G.evalLattice M a x) := by
  simp [evalLattice_apply]

lemma evalLattice_part (j) (a) :
    G.evalLattice M ((Betti _ M).part j a) =
      if j = 1 then G.evalLattice M a else 0 := by
  ext; rw [evalLattice_apply,evalLoop_part]; split <;> rfl


private lemma pathConn : PathConnectedSpace (G.pt (.id ℂ)) :=
  G.surjective_exp_complex.pathConnectedSpace G.continuous_exp

lemma evalLattice_ext {a b} (ha : (Betti _ M).Deg 1 a) (hb : (Betti _ M).Deg 1 b)
    (h : G.evalLattice M a = G.evalLattice M b) : a = b := by
  have := G.pathConn
  apply evalLoop_ext 0 ha hb
  intro p
  obtain ⟨x,rfl⟩ := G.loopLattice_bijective.surjective p
  rw [← evalLattice_apply, ← evalLattice_apply, h]

lemma exists_evalLattice (f : G.lattice →ₗ[ℤ] M) :
    ∃ a, (Betti _ M).Deg 1 a ∧ G.evalLattice M a = f := by
  have := G.pathConn
  obtain ⟨a,ha,e⟩ := (existsUnique_loopHom ((AddMonoidHom.toMultiplicative
    f.toAddMonoidHom).comp G.fundLattice.symm.toMonoidHom)).exists
  refine ⟨a,ha,LinearMap.ext fun x ↦ ?_⟩
  change (loopHom 0 a (G.fundLattice (.ofAdd x))).toAdd = _
  rw [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl

variable (R) in
/-- Linear equivalence identifying H¹. -/
def evalLatticeEquiv :
    (Betti (G.pt (.id ℂ)) R).slice 1 ≃ₗ[R] (G.lattice →ₗ[ℤ] R) :=
  .ofBijective
    { toFun := fun a : (Betti _ R).slice 1 ↦ G.evalLattice R a.val
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ G.evalLattice_smul .. }
    (by
      constructor
      · intro a b h
        exact Subtype.ext (G.evalLattice_ext a.prop b.prop h)
      intro f
      obtain ⟨a,ha,h⟩ := G.exists_evalLattice f
      exact ⟨⟨a,ha⟩,h⟩)


lemma evalLatticeEquiv_apply (a) :
    G.evalLatticeEquiv R a = G.evalLattice R a.val := by rfl

lemma evalLattice_bPull {H : GS ℂ} [H.IsSmooth] [H.GeomConnected]
    (x : G.lattice) (y : H.lattice)
    {f : G.pt (.id ℂ) → H.pt (.id ℂ)} (hf : Continuous f)
    (h : ∀ t : ℝ, f (G.exp (t • (x:G.Lie))) = H.exp (t • (y:H.Lie))) (a) :
    G.evalLattice M (bPull hf M a) x = H.evalLattice M a y := by
  rw [evalLattice_apply, evalLattice_apply]
  exact Arc.evalLoop_bPull _ _ _ _ _ h _

lemma evalLattice_app {H : GS ℂ} [H.IsSmooth] [H.GeomConnected]
    (u : G ⟶ H) (a) (x) :
    G.evalLattice M (bPull (u.continuous_app (.id ℂ)) M a) x =
      H.evalLattice M a (u.onLattice x) := by
  apply evalLattice_bPull
  intro t
  rw [u.app_exp]
  exact congrArg _ ((u.lie.restrictScalars ℝ).map_smul t _)


variable (R)

lemma finrank_slice_one [Nontrivial R] :
    Module.finrank R ((Betti (G.pt (.id ℂ)) R).slice 1) = Module.finrank ℤ G.lattice := by
  let b := Module.Free.chooseBasis ℤ G.lattice
  rw [((G.evalLatticeEquiv R).trans (b.constr R).symm).finrank_eq, Module.finrank_pi,
    Module.finrank_eq_card_basis b]

lemma ext_evalLattice [CharZero R] {x y}
    (h : ∀ a, (Betti _ R).Deg 1 a → G.evalLattice R a x = G.evalLattice R a y) :
    x = y := by
  let b := Module.Free.chooseBasis ℤ G.lattice
  apply b.repr.injective
  ext i
  apply Int.cast_injective (α := R)
  obtain ⟨a,ha,e⟩ := G.exists_evalLattice ((Algebra.linearMap ℤ R).comp (b.coord i))
  have hh := h a ha
  rw [e] at hh
  exact hh

end BSD.Common.GS

end
end OAI.NumberTheory.BirchSwinnertonDyer
