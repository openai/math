module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair

/-!
Ray constructors in bed coordinates.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Tangent
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open scoped unitInterval

lemma continuous_splice {S ι : Type} [TopologicalSpace S]
    {b : S → ι → ℂ} {w : S → ℂ} (hb : Continuous b) (hw : Continuous w) :
    Continuous (fun s => splice (b s) (w s)) := by
  apply continuous_pi; rintro (_|j)
  · exact hw
  · exact continuous_pi_iff.mp hb j

open scoped Real

def rayLog (τ : ℂ) (i : I) : ℂ :=
  τ + Real.log i / (2 * π * Complex.I)

lemma q_rayLog (τ : ℂ) (i : I) (hi : 0 < (i : ℝ)) :
    Puiseux.q (rayLog τ i) = (i : ℝ) * Puiseux.q τ := by
  have ne : (2 * π * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [rayLog,Puiseux.q_add,mul_comm, Puiseux.q,
    mul_div_cancel₀ _ ne, ← Complex.ofReal_exp, Real.exp_log hi]

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]

namespace BoundaryPair
variable (B : BoundaryPair E ι)

def Clear (b : I → ι → ℂ) (τ : ℂ) : Prop :=
  ∀ i : I, splice (b i) ((i : ℝ) * Puiseux.q τ) ∈ B.good

def ray (b : I → ι → ℂ) (τ : ℂ) (h : B.Clear b τ) : Ray B.A where
  point i := (B.point _ (h i)).toRingHom
  z := rayLog τ

lemma ray_X (b τ h i j) : (B.ray b τ h).point i (B.X j) =
    splice (b i) ((i : ℝ) * Puiseux.q τ) j :=
  congrFun (B.coord_point _ (h i)) j

section
variable {S : Type} [TopologicalSpace S] (b : S → I → ι → ℂ) (τ : S → ℂ)
  (h : ∀ s, B.Clear (b s) (τ s)) {k : S → I}

lemma continuous_ray_point (hb : Continuous fun s => b s (k s)) (ht : Continuous τ)
    (hk : Continuous k) :
    Continuous fun s => (B.ray (b s) (τ s) (h s)).point (k s) := by
  refine (forget B.H).continuous.comp (show Continuous (fun s => B.point _ (h s (k s))) from ?_)
  apply B.continuous_of_coord
  simp_rw [B.coord_point]
  exact continuous_splice hb ((Complex.continuous_ofReal.comp hk.subtype_val).mul (Puiseux.continuous_q.comp ht))

lemma continuousOn_ray_z (ht : Continuous τ) (hk : Continuous k) :
    ContinuousOn (fun s => (B.ray (b s) (τ s) (h s)).z (k s))
      {s | (B.ray (b s) (τ s) (h s)).point (k s) (B.X none) ≠ 0} := by
  refine ht.continuousOn.add (ContinuousOn.div_const (Complex.continuous_ofReal.comp_continuousOn
    (f := fun s => Real.log (k s)) ?_) _)
  apply hk.subtype_val.continuousOn.log
  intro s hs hz
  apply hs
  rw [ray_X,splice,hz,Complex.ofReal_zero,zero_mul]

lemma family_ray (hb : Continuous fun p : S × I => b p.1 p.2) (ht : Continuous τ) :
    B.edge.Family (fun s => B.ray (b s) (τ s) (h s)) :=
  ⟨B.continuous_ray_point (k := Prod.snd) (fun p : S × I => b p.1) (fun p => τ p.1) (fun p => h p.1)
      hb (ht.comp continuous_fst) continuous_snd,
   B.continuousOn_ray_z (k := Prod.snd) (fun p : S × I => b p.1) (fun p => τ p.1) (fun p => h p.1)
      (ht.comp continuous_fst) continuous_snd⟩
end

lemma runs_ray (b : I → ι → ℂ) (τ : ℂ) (h : B.Clear b τ)
    (hb : Continuous b) (x : B.D.Pt) (u : B.U.Pt)
    (hx : B.face.coord x = b 0)
    (hu : B.open.coord u = splice (b 1) (Puiseux.q τ)) :
    B.edge.Runs (B.ray b τ h) x.toRingHom u.toRingHom where
  start := by
    have he : B.point _ (h 0) = B.base.pt x := by
      apply B.injective_coord
      rw [B.coord_point,B.coord_base,hx]; simp
    exact congrArg (forget B.H) he
  finish := by
    have he : B.point _ (h 1) = B.loc.pt u := by
      apply B.injective_coord
      rw [B.coord_point,B.coord_loc,hu]; simp
    exact congrArg (forget B.H) he
  cont := B.continuous_ray_point (k := id) (fun _ => b) (fun _ => τ) (fun _ => h)
    hb continuous_const continuous_id
  arg := B.continuousOn_ray_z (k := id) (fun _ => b) (fun _ => τ) (fun _ => h)
    continuous_const continuous_id
  exp i hi := by
    have he : (B.ray b τ h).point i B.edge.t = (i : ℝ) * Puiseux.q τ := B.ray_X b τ h i none
    rw [he] at hi ⊢
    apply q_rayLog τ i
    exact lt_of_le_of_ne i.prop.1 (Ne.symm (fun e => hi (by rw [e]; simp)))

lemma ray_turn (b : I → ι → ℂ) (τ : ℂ) (k : ℤ)
    (h : B.Clear b τ) (g : B.Clear b (τ + k)) :
    (B.ray b τ h).turn k = B.ray b (τ + k) g := by
  apply Ray.ext
  · funext i
    have he : B.point _ (h i) = B.point _ (g i) := by
      apply B.injective_coord
      rw [B.coord_point,B.coord_point,Puiseux.q_add,q_int,mul_one]
    exact congrArg (forget B.H) he
  · funext i
    change rayLog τ i + k = rayLog (τ + k) i
    exact add_right_comm ..

end BoundaryPair

/-- Arc data in a garden. -/
structure Arc (B : BoundaryPair E ι) where
  base : B.D.Pt
  slope : ι → ℂ
  home : B.U.Mark
  ray : Ray B.A
  runs : B.edge.Runs ray base.toRingHom (B.U.loc home).toRingHom

namespace Arc
variable {B : BoundaryPair E ι} (a : Arc B)

def b := B.face.coord a.base

/-- Straight movement of the z-coordinates. -/
def line (φ : ℂ →+* ℂ) (s : ℂ) (i : I) : ι → ℂ :=
  (φ ∘ a.b) + ((i : ℝ) * s : ℂ) • (φ ∘ a.slope)

structure RayLift (φ : ℂ →+* ℂ) (s τ : ℂ) where
  x : B.D.Pt
  via : φ.comp a.base.toRingHom = x.toRingHom
  clear : B.Clear (a.line φ s) τ
  mark : B.U.Mark
  coord : B.open.coord (B.U.loc mark) = splice (a.line φ s 1) (Puiseux.q τ)

lemma line_cont (φ : ℂ →+* ℂ) (s : ℂ) :
    Continuous (a.line φ s) :=
  continuous_const.add (((Complex.continuous_ofReal.comp continuous_subtype_val).mul
    continuous_const).smul continuous_const)

variable {a} {φ : ℂ →+* ℂ} {s τ : ℂ} (f : a.RayLift φ s τ)

def RayLift.ray : Ray B.A := B.ray (a.line φ s) τ f.clear

lemma RayLift.runs :
    B.edge.Runs f.ray f.x.toRingHom (B.U.loc f.mark).toRingHom := by
  apply B.runs_ray (a.line φ s) τ f.clear (a.line_cont ..) _ _ _ f.coord
  simp [line]
  funext i
  exact DFunLike.congr_fun f.via.symm (B.face.X i)

def RayLift.route [Current] : B.U.Route (B.U.loc a.home) (B.U.loc f.mark) :=
  B.edge.up a.runs f.runs (Tangent.via φ f.via)

end Arc

end OAI.AlgebraicGeometry.ZilberPink.Transport
