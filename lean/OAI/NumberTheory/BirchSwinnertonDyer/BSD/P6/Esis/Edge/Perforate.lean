module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Coin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Ribs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms

/-!
# Evaluating a coin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real
open Polar Filter _root_.Topology Topology
open Complex (I)

variable {D t : ℕ} [NeZero D]

theorem dzw_chirp (z) : dzw t z = Blade.wedge (t+1) (chirp z) := by
  rw [dzw_wedge]
  congr 1
  funext j
  refine LinearMap.ext fun d => ?_
  rw [chirp_apply]
  induction j using Fin.cases
  · simp
  · simp [coord_apply, mul_comm]

lemma dzw_stops (x : Plane t) :
    Blade.eval (List.ofFn (stops x)) (dzw t x.1) = 1 := by
  rw [dzw_chirp, Blade.eval_wedge]
  exact stops_det x

lemma wedge_matrix {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → Cov E) (c : ℂ) :
    Blade.wedge n (fun j => c • ∑ k, L j k • p k) =
      (c ^ n * L.det) • Blade.wedge n p := by
  rw [← (Blade.deg_wedge _).eq, ← ((Blade.deg_wedge p).smul (c^n * L.det)).eq,
      Blade.part_eq_iff]
  intro v
  rw [Blade.alt_wedge, Blade.alt_apply, map_smul, Blade.eval_wedge,
      smul_eq_mul, mul_assoc, ←Matrix.det_mul]
  conv_rhs => lhs; rhs; rw [← Fintype.card_fin n]
  rw [← Matrix.det_smul]
  congr 1
  ext j i : 1
  simp [Matrix.mul_apply, LinearMap.sum_apply]

namespace Family

variable {X : QP ℚ} {b : Book D t (X.scene here)}
variable (fam : Family X b) (a : Token D t)
variable {M : Label D} {x : Plane t}

/-- Value of the unit acted on. -/
lemma ufn_twirl (g : Swirl D t) (j) {y} (hx : 0 < x.1.im)
    (hy : fam.enter.pt here y = b.ch M x) :
    ufn ((fam.twirl g).hom ≫ fam.unit a j) y =
      a.pitch M (fam.W a.k M) g j x := by
  obtain ⟨w,hw⟩ := positions_surjective (g.apply M (positions x.2))
  have e : fam.enter.pt here ((fam.twirl g).pt here y) = b.ch M (x.1,w) :=
    (congrArg (fun z => (fam.spin g).pt here z) hy).trans (fam.spin_ch g M hx hw)
  unfold Token.pitch Token.cord
  rw [←hw]
  exact fam.unit_ch a j (x := (x.1,w)) hx e

/-- Chart locally lifts to the mint. -/
lemma lift_ch (hx : 0 < x.1.im) (hb : Bright M (positions x.2)) (hD : 4 ≤ D) :
    ∃ f, (flat t).SmoothAt (fam.mint.scene here).toStage f x ∧
      fam.enter.pt here ∘ f =ᶠ[𝓝 x] b.ch M := by
  obtain ⟨y,hy⟩ := (fam.enter_ch hD M hx).mpr hb
  obtain ⟨g,hg⟩ := fam.enter.hom.localIso_app y
  refine ⟨g ∘ b.ch M, (b.smoothAt M hx).trans ?_, (b.smoothAt M hx).continuousAt.eventually (p := fun z => fam.enter.pt here (g z) = z) ?_⟩
  · rw [← hy]; exact hg.smooth_inv
  · rw [← hy]; exact hg.right

/-- Pull along a plane parametrization; evaluation homomorphism. -/
def hear (f : Plane t → fam.mint.pt here) (x : Plane t) :
    (fam.mint.scene here).Form →ₐ[ℂ] Blade (Plane t) :=
  (Pi.evalAlgHom ℂ (fun _ => Blade (Plane t)) x).comp
    ((flat t).pull (fam.mint.scene here).toStage f)

variable (G : Gradient a.h M (fam.W a.k M) x.1)
variable {f : Plane t → fam.mint.pt here}
variable (hx : 0 < x.1.im) (hf : (flat t).SmoothAt (fam.mint.scene here).toStage f x)
variable (he : fam.enter.pt here ∘ f =ᶠ[𝓝 x] b.ch M)
include hx hf he

lemma hear_dlog (g : Swirl D t) (j) :
    fam.hear f x (aPull (fam.twirl g) (dlog _ (fam.unit a j))) =
      Blade.of ((2*π*I)⁻¹ • ∑ k,
        a.dial G g (positions x.2) j k • chirp x.1 k) := by
  let u := (fam.twirl g).hom ≫ fam.unit a j
  have eq : (fun y => ufn u (f y)) =ᶠ[𝓝 x] a.pitch M (fam.W a.k M) g j := by
    filter_upwards [near_high hx, he] with y hy hey using fam.ufn_twirl a g j hy hey
  have hu := (hol_ufn (X := fam.mint) u).smooth (f x)
  rw [aPull_dlog, dlog, map_smul, map_smul]
  congr 1
  change (flat t).pull _ f ((fam.mint.scene here).dLog (ufn u)) x = _
  refine (hf.pull_dLog hu).trans ?_
  rw [Stage.dLog_apply, (hf.trans hu).df_apply, ←map_smul]
  congr 1
  rw [Stage.dv_room, eq.fderiv_eq]
  have bright := fam.enter_bright a.big hx he.eq_of_nhds
  refine LinearMap.ext (M := Plane t) fun d => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe,
    a.fderiv_pitch g j x G bright, ←eq.eq_of_nhds,
    inv_mul_cancel_left₀ (ufn_ne _ _)]
  simp [LinearMap.sum_apply, chirp_apply]

lemma hear_stripe (g : Swirl D t) :
    fam.hear f x (aPull (fam.twirl g) (fam.stripe a)) =
      ((2*π*I)⁻¹ ^ (t+1) * (a.dial G g (positions x.2)).det) • dzw t x.1 := by
  rw [stripe, map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn,
      dzw_chirp, ← wedge_matrix, Blade.wedge_apply]
  simp only [Function.comp_def, fam.hear_dlog a G hx hf he]

lemma hear_coin :
    fam.hear f x (fam.coin a) = a.signal G (positions x.2) • dzw t x.1 := by
  rw [coin, map_tilt, tilt, Token.signal, avg]
  rw [Finset.smul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [fam.hear_stripe a G hx hf he, ←Rat.cast_smul_eq_qsmul ℂ, smul_smul]
  simp [tiltCoeff, Complex.real_smul, div_eq_inv_mul, mul_assoc]

omit hf he in
theorem pull_coin (hb : Bright M (positions x.2))
    {α} (ha : aPull fam.enter α = fam.coin a) :
    b.pull M α x = a.signal G (positions x.2) • dzw t x.1 := by
  obtain ⟨f,hf,he⟩ := fam.lift_ch hx hb a.big
  rw [← fam.hear_coin a G hx hf he, ← ha]
  change _ = (flat t).pull (fam.mint.scene here).toStage f
    ((fam.mint.scene here).pull _ _ α) x
  rw [hf.pull_pull ((fam.enter.hol_pt here).smooth _)]
  exact ((flat t).pull_congr _ he α).symm

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
