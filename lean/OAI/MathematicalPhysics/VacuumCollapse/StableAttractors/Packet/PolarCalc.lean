module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Action -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing

-- internal

/-!
# Calculations on polarization at subprincipal order

`sub_pol`: The Weyl order-zero term `Glass.sub` for a change
is always scalar plus infinitesimal rotation.

Proof: Break up the formula in BranchDefs, using `polar` (linear space
of such matrices). Already known or immediate for `turnLeft` on the
TT block (uses `Glass.Reg.turn_yy`) and the cross correction to Weyl.
For the rest, it suffices to test on leading TT input (Y columns of
`topLift`, which at the point are pure TT up to scaling).

Key observation `variation_pol`: work at the two screen axes;
give each an *arbitrary* variation. Then the variation of the TT
readout, on the TT input, is polar. Indeed one inserts one varied
axis while **keeping the TT input fixed**. That just amounts to
the action on trace-free symmetric 2-by-2 matrices

    H ↦ trace_free(A H + H Aᵀ)

where row i of A gives the screen components of the axis-i variation.
This action is polar (in plus and cross coordinates).

So:

* The TT readout variation in *any* parameter, on that input, is
  polar (variation of the flux factor merely adds a scalar).
  This covers all the `varTT`, `commTT` terms.
* Applying `action0` on input followed by TT readout: infinitesimal
  change of tensor components, which transfers to insertion on axes;
  also a scaling. So polar too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PolarCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Entries Est

open ER PS Glass
open scoped Matrix Matrix.Norms.Elementwise

abbrev TwoMat := Matrix (Fin 2) (Fin 2) ℝ

lemma pol_form (a ω : ℝ) : pol a ω = !![a, -2*ω; 2*ω, a] := /-impl-/ by
  rw [pol, Matrix.one_fin_two]
  entries (defs := [columns, Raw.ttDrift])

lemma pol_mulVec (a ω : ℝ) (v : Two ℝ) :
    pol a ω *ᵥ v = ![a * v 0 - 2 * ω * v 1, a * v 1 + 2 * ω * v 0] := /-impl-/ by
  rw [pol_form]
  entries (defs := [Matrix.mulVec])

lemma pol_add (a ω b u : ℝ) : pol (a+b) (ω+u) = pol a ω + pol b u := /-impl-/ by
  simp only [pol_form]
  entries

lemma pol_smul (r a ω : ℝ) : pol (r*a) (r*ω) = r • pol a ω := /-impl-/ by
  simp only [pol_form]
  entries

lemma pol_scalar (r : ℝ) : pol r 0 = r • (1 : TwoMat) := /-impl-/ by
  rw [pol_form, Matrix.one_fin_two]
  entries

/-- Scalar plus rotation generator (acting on physical polarizations). -/
def polar : Submodule ℝ TwoMat where
  carrier := {A | ∃ a ω, A = pol a ω}
  add_mem' := by
    rintro _ _ ⟨a, ω, rfl⟩ ⟨b, u, rfl⟩
    exact ⟨_, _, (pol_add ..).symm⟩
  zero_mem' := ⟨0, 0, by rw [pol_scalar, zero_smul]⟩
  smul_mem' := by
    rintro r _ ⟨a, ω, rfl⟩
    exact ⟨_, _, (pol_smul ..).symm⟩

lemma pol_mem (a ω : ℝ) : pol a ω ∈ polar := ⟨a, ω, rfl⟩

lemma scalar_mem (a : ℝ) : a • (1 : TwoMat) ∈ polar := ⟨a, 0, (pol_scalar _).symm⟩

/-- Projection of a matrix by restriction of indices. -/
def slice {ι κ I J : Type} [Fintype ι] [Fintype κ] [Fintype I] [Fintype J]
    (r : ι → I) (c : κ → J) :
    Matrix I J ℝ →L[ℝ] Matrix ι κ ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A => A.submatrix r c, by intros; rfl⟩, by intros; rfl⟩

lemma tt_ofPoint : OfPoint (1/2) tt := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} h _ ht => ?_⟩
  · exact (slice BIndex.y id).contDiff.contDiffAt.comp s (topB_ofPoint.reg hs)
  · unfold tt
    rw [topB_ofPoint.dil h ht]
    rfl

variable {G : Glass} {z : Z4}

/-! ## Skew plus scalar -/

-- begin internal

private lemma half_real : (half : ℝ) = 1/2 := by norm_num [half]

private lemma bil_lift (g : Ten ℝ) (e : Basis2 ℝ) (v : Two ℝ) (x y : X 4) :
    Raw.bil (Raw.liftTT g e v) x y =
      v 0 * (Raw.bil g (e 0) x * Raw.bil g (e 0) y - Raw.bil g (e 1) x * Raw.bil g (e 1) y) +
      v 1 * (Raw.bil g (e 0) x * Raw.bil g (e 1) y + Raw.bil g (e 1) x * Raw.bil g (e 0) y) := by
  entries (defs := [Raw.bil, Raw.liftTT, Raw.symMul, unpack, pack, Raw.mv]) (rw := [half_real])

/-- Vary the axes in `Raw.readTT` (see `moveRead`). -/
private def variationTT (e d : Basis2 ℝ) (h : Ten ℝ) : Two ℝ :=
  ![Raw.bil h (d 0) (e 0) - Raw.bil h (d 1) (e 1),
    Raw.bil h (d 0) (e 1) + Raw.bil h (d 1) (e 0)]

private lemma variation_pol {g : Ten ℝ} {ξ : X 4} {e : Basis2 ℝ}
    (he : Raw.Screen g ξ e) (d : Basis2 ℝ) :
    ∃ M ∈ polar, ∀ v, variationTT e d (Raw.liftTT g e v) = M *ᵥ v := by
  refine ⟨_, pol_mem (Raw.bil g (e 0) (d 0) + Raw.bil g (e 1) (d 1))
    ((Raw.bil g (e 0) (d 1) - Raw.bil g (e 1) (d 0))/2), ?_⟩
  intro v
  simp only [pol_mulVec, variationTT, bil_lift, he.ortho]
  entries

private lemma read_lift {g : Ten ℝ} {ξ : X 4} {e : Basis2 ℝ}
    (he : Raw.Screen g ξ e) (v : Two ℝ) :
    Raw.readTT e (Raw.liftTT g e v) = v := by
  simp only [Raw.readTT, bil_lift, he.ortho]
  entries (rw := [half_real])

private lemma action_read (h : Ten ℝ) (e : Basis2 ℝ) (z v : X 4) (dv : Mat 4) (l : ℝ) :
    Raw.readTT e (Raw.J h 0 z v dv + l • h) =
      variationTT e (fun i => dv.tp.mv (e i)) h + (2 * (v ⬝ᵥ z) + l) • Raw.readTT e h := by
  entries (defs := [Raw.readTT, Raw.bil, Raw.J, Raw.physD, unpack, Raw.mv, pack, variationTT])
    (rw := [half_real])

private lemma moveRead {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → Basis2 ℝ} {x u : E} {e d : Basis2 ℝ}
    (hb : Moves b x u e d) (h : Ten ℝ) :
    Moves (fun y => Raw.readTT (b y) h) x u (Raw.readTT e h) (variationTT e d h) := by
  apply Moves.pi
  intro i
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
    simp only [Raw.readTT, Matrix.cons_val_zero, Matrix.cons_val_one, Raw.bil]
    <;> est_core
    <;> entries (defs := [variationTT, Raw.bil, unpack]) (rw := [half_real])

private lemma tt_mul (G : Glass) (z : Z4) (h : Ten ℝ) :
    G.tt z *ᵥ h = G.flux z • Raw.readTT (G.axes z) h := by
  change (G.topB z *ᵥ h) ∘ BIndex.y = _
  rw [topB, Matrix.smul_mulVec, split_mulVec]
  rfl

private lemma col_lift (G : Glass) (z : Z4) (k : Fin 2) :
    (G.topLift z).submatrix id BIndex.y *ᵥ Pi.single k 1 =
      (G.flux z)⁻¹ • Raw.liftTT (G.g z.1) (G.axes z) (Pi.single k 1) := by
  rw [Matrix.mulVec_single_one]
  let u : BIndex → ℝ := Pi.single (BIndex.y k) 1
  change (G.flux z)⁻¹ • G.lift z u = _
  have hc : u ∘ BIndex.c = 0 := by funext i; simp [u, BIndex.c, BIndex.y]
  have hx : u ∘ BIndex.x = 0 := by funext i; simp [u, BIndex.x, BIndex.y]
  have hy : u ∘ BIndex.y = Pi.single k 1 := by
    funext i; simp [u, BIndex.y, Pi.single_apply]
  rw [lift, hc, hx, hy, (Raw.liftC_linear ..).map_zero, (Raw.symJ_linear ..).map_zero,
    smul_zero, smul_zero, zero_add, add_zero]

private lemma polar_of (h : G.Good z) (a r : ℝ) (d : Basis2 ℝ)
    {L : Matrix (Fin 2) IdS ℝ}
    (hl : ∀ u, L *ᵥ u = a • variationTT (G.axes z) d u + r • Raw.readTT (G.axes z) u) :
    L * (G.topLift z).submatrix id BIndex.y ∈ polar := by
  obtain ⟨M, hm, hv⟩ := variation_pol h.screen d
  have he : L * (G.topLift z).submatrix id BIndex.y =
      (G.flux z)⁻¹ • (a • M + r • 1) := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec, col_lift, Matrix.mulVec_smul, hl,
      hv, read_lift h.screen, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [he]
  exact polar.smul_mem _ (polar.add_mem (polar.smul_mem _ hm) (scalar_mem _))

private lemma action_pol (h : G.Good z) (W : Change) :
    G.tt z * G.action0 W z.1 * (G.topLift z).submatrix id BIndex.y ∈ polar := by
  apply polar_of h (G.flux z) (G.flux z * (2 * (W.v z.1 ⬝ᵥ Raw.z (G.fr.a z.1)) + W.l z.1))
    (fun i => Mat.mv (Mat.tp (grad4 W.v z.1)) (G.axes z i))
  intro u
  rw [← Matrix.mulVec_mulVec, tt_mul, action0_mulVec, action_read, smul_add, smul_smul]

private lemma dtt_pol (h : G.Good z) (v : View) :
    fderiv ℝ (pointFn tt) (G.view z) v *
      (G.topLift z).submatrix id BIndex.y ∈ polar := by
  have hg := good_view.mpr h
  have hf := Moves.of_diff (v := v) ((flux_ofPoint.reg hg).diff le_top)
  have ha := Moves.of_diff (v := v) ((axes_ofPoint.reg hg).diff le_top)
  have ht := Moves.of_diff (v := v) ((tt_ofPoint.reg hg).diff le_top)
  apply polar_of h (G.flux z) (fderiv ℝ (pointFn flux) (G.view z) v)
    (fderiv ℝ (pointFn axes) (G.view z) v)
  intro u
  let L : Matrix (Fin 2) IdS ℝ →L[ℝ] Two ℝ :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip u)
  exact (ht.map L).eq (hf.smul (moveRead ha u)) (Filter.Eventually.of_forall fun s =>
    tt_mul (blank s.1) (0, s.2) u)

private lemma pd_pol (h : G.Reg z) (i : Fin 4 ⊕ Fin 3) :
    pd i G.tt z * (G.topLift z).submatrix id BIndex.y ∈ polar := by
  have hr : DifferentiableAt ℝ G.view z :=
    ((h.reg.diff le_rfl).comp z differentiableAt_fst).prodMk differentiableAt_snd
  have hd := (tt_ofPoint.reg (good_view.mpr h.toGood)).diff le_top
  rw [pd, show G.tt = pointFn tt ∘ G.view from rfl, fderiv_comp z hd hr]
  exact dtt_pol h.toGood _

-- end internal

/-- Weyl order-zero term of the branch back symbol. -/
lemma sub_pol (h : G.Reg z) (W : Change) : G.sub W z ∈ polar := /-impl-/ by
  unfold Glass.sub subLeft
  refine polar.add_mem (polar.neg_mem (polar.add_mem (polar.smul_mem _ ?_) ?_)) (scalar_mem _)
  · have hi : Function.Injective BIndex.y := by intro i j h; simpa [BIndex.y] using h
    change (G.turn z).submatrix BIndex.y BIndex.y -
      (G.div z / 2) • (1 : Matrix BIndex BIndex ℝ).submatrix BIndex.y BIndex.y ∈ _
    rw [h.turn_yy, Matrix.submatrix_one _ hi]
    exact polar.sub_mem (pol_mem ..) (scalar_mem _)
  · rw [Matrix.add_mul, Matrix.add_mul]
    refine polar.add_mem (polar.add_mem (dtt_pol h.toGood _) (action_pol h.toGood W)) ?_
    rw [commTT, Matrix.sub_mul, Matrix.sum_mul, Matrix.sum_mul]
    simp only [Matrix.smul_mul]
    exact polar.sub_mem (polar.sum_mem fun _ _ => polar.smul_mem _ (pd_pol h _))
      (polar.sum_mem fun _ _ => polar.smul_mem _ (pd_pol h _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PolarCalc
