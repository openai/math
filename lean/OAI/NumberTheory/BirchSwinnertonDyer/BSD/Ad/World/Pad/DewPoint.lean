module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.HeatAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.SkyGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ScenePair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.SceneVHS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Fire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.Lip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Action

/-!
# Reading energy

On a local tuple of nodes with controlled shear speeds we have a
seminorm reading the charge. On each pair of distinct slots it
computes `H` as the squared value on a bloom divided by four.

* Pair case: homogeneous sky on ℍ, read at `I`.
  Also gives shear-plane mass estimates needed in transversality.
* Tuple case: insert the pair, using tensor compatibility.
* VHS case: combine with `Scene.disk` which uses Hodge-adjacent
  blooms by normal form at the base point.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

open Twin _root_.Matrix Matrix Boost RS MeasureTheory Modular
open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Operator ComplexConjugate

variable {S : World} {I : Span}

section

variable {x y : S.Pad I (Fin 2)} {K : ℝ}

lemma scene_pair (hx : x.Node) (hy : y.Node) (lx : x.Local) (ly : y.Local) (h : x.PairSPD y K) :
    Scene (prim _ _ _).toCharge (x.ten y).whirl (32*(K+1)) where
  nonneg := (whirlCost hx hy lx ly h).nonneg
  step i j z hz := by
    rw [whirl_one]
    exact (whirlCost hx hy lx ly h).single i j z hz
  shift g hg :=
    ⟨act (lab g), isometry_act _, mass_act _, fun _ hh => (whirl_mul _ hg hh).symm⟩

lemma read_pair (h : Easy (x,y)) {s} (hs : Reads (prim _ _ _).toCharge (x.ten y).whirl s) :
    s (bloom 0 1 1)^2 = 4 * H (x,y) := by
  let := Reads.local_finite (prim _ _ _) (show ∀ z, NiceAt (sky x y) z from h.valid.nice)
  have inv (g : SL(2,ℝ)) (d) (m : MeasurableSet d) :
      (prim _ _ _).mass (sky x y) ((g • ·) '' d) = (prim _ _ _).mass (sky x y) d := by
    rw [(prim _ _ _).ét (fun z _ => étAt_SL g z) (isometry_SL g).injective.injOn _ m,
      show sky x y ∘ (g • ·) = act (lab (rep g)) ∘ sky x y from
        funext (sky_smul h.fst h.snd g), mass_act]
  have mass := hs.boost_mass (sky x y) (fun _ => rfl) inv
  rw [H_eq, h.valid.mon.J_eq, mass, measureReal_def, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def, ← skyArea_eq, mul_div_cancel_right₀ _ skyArea_pos.ne']
  ring

/-- Shear masses. Bounds for the upper field need only the lower
speed and pair energy; dually for lower. -/
public theorem pair_bounds (hx : x.Node) (hy : y.Node) (lx : x.Local) (ly : y.Local)
    {a b : ℝ} (u : x.SPD y a) (l : y.SPD x b) (D : Set ℂ) :
    ((prim _ _ _).mass (fun z => (x.ten y).whirl (U z))).real D ≤
      (8*H (x,y) + 4*b^2) * volume.real D ∧
    ((prim _ _ _).mass (fun z => (x.ten y).whirl (L (1-conj z)))).real D ≤
      (8*H (x,y) + 4*a^2) * volume.real D := by
  have h : x.PairSPD y (max a b) := ⟨u.mono (le_max_left ..), l.mono (le_max_right ..)⟩
  have c := scene_pair hx hy lx ly h
  obtain ⟨s,hs⟩ := c.reads
  have e : 8*H (x,y) = 2*s (bloom 0 1 1)^2 := by
    rw [read_pair (Fire.easy hx hy lx ly h) hs]
    ring
  rw [e]
  exact hs.bounds c u.lip_U l.lip_L_shift D

end

section

variable {α : Type} [Fintype α] [DecidableEq α] {K : ℝ}
variable (X : α → S.Pad I (Fin 2))

omit [DecidableEq α] in
lemma slot_mass {β : Type} [Fintype β] (e : Fin 2 ⊕ β ≃ α)
    (f : ℂ → S.Pad I P) (D : Set ℂ) (m : MeasurableSet D) (h : ∀ z ∈ D, NiceAt f z) :
    (prim _ _ _).mass (slot X e ∘ f) D = (prim _ _ _).mass f D := by
  let g : ℂ → _ := fun _ => multi (fun i => X (e (.inr i)))
  change (prim _ _ _).mass (perm _ ∘ (fun z => (f z).ten (g z))) _ = _
  rw [mass_perm, mass_ten (g:=g) m h (fun _ _ => niceAt_const), Primitive.mass_const]
  simp

variable (n : ∀ i, (X i).Node) (l : ∀ i, (X i).Local)
variable (spd : ∀ i j, (X i).SPD (X j) K)

include n l spd

lemma scene_tuple (k : 0 ≤ K) :
    Scene (prim _ _ _).toCharge (multi X).turn (32*(K+1)) where
  nonneg := by positivity
  step i j z hz := by
    rw [turn_one]
    exact turn_step X n l k (fun i j _ => spd i j) i j z hz
  shift g hg :=
    ⟨act (labels g), isometry_act _, mass_act _, fun _ hh => (turn_mul _ hg hh).symm⟩

lemma read_tuple {s} (hs : Reads (prim _ _ _).toCharge (multi X).turn s)
    {i j} (hij : i ≠ j) :
    s (bloom i j 1)^2 = 4 * H (X i, X j) := by
  classical
  have h : (X i).PairSPD (X j) K := ⟨spd i j, spd j i⟩
  have c := scene_pair (n _) (n _) (l _) (l _) h
  obtain ⟨t,ht⟩ := c.reads
  rw [← read_pair (Fire.easy (n _) (n _) (l _) (l _) h) ht]
  obtain ⟨β,inst,e,rfl,rfl⟩ := pick hij
  rw [hs.bloom_map ht (c.lipAt isUnit_one) e _ (slot_mass X e)
    (fun _ hg => (turn_place X e hg).symm)]

end

namespace Dew

open VHS Metric

variable {α : Type} [Fintype α] [DecidableEq α]
variable {x : α → S.Pad I (Fin 2)}
variable {w : α → ℤ} {B g h : Matrix α α ℂ} {F : Fil α}

public theorem turn_eq (hx : ∀ i, (x i).Node)
    (same : ∀ i j, w i = w j → x i = x j)
    (hg : Ortho w B F g) (hh : Ortho w B F h) :
    (multi x).turn g = (multi x).turn h := by
  rw [← mat_mul_cancel hg.isUnit h, turn_mul _ hg.isUnit ((SqMat.inv hg.isUnit).mul hh.isUnit),
    turn_unitary _ hx (hg.transition_unitary hh)
      (fun i j ne => hg.transition_zero hh _ _ (fun eq => ne (same i j eq)))]

public theorem point_disk (w : α → ℤ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : World} {I : Span} (x : α → S.Pad I (Fin 2)),
      (∀ i, (x i).Node) → (∀ i, (x i).Local) →
      ∀ {K E : ℝ}, 0 ≤ K → 0 ≤ E →
      (∀ i j, (x i).SPD (x j) K) →
      (∀ i j, w i = w j - 1 → H (x i, x j) ≤ E) →
      ∀ {B : Matrix α α ℂ} {V : ℂ → Fil α} (f : ℂ → S.Pad I (α × Fin 2)),
      ∀ {z : ℂ} {r : ℝ},
      (∀ t ∈ ball z r, ∀ g, Ortho w B (V t) g → f t = (multi x).turn g) →
      0 < r → (∀ t ∈ ball z r, GoodAt w B V t) →
      NiceAt f z ∧
      (∃ a ≤ (C / r)^2 * E, HasDensityAt ((prim S I _).mass f) z a) ∧
      LipschitzOnWith (C*(K+1)/r).toNNReal f (closedBall z (r/2)) := by
  obtain ⟨C,c,disk⟩ := Scene.disk.{1} w
  refine ⟨C,c,?_⟩
  intro S I x n l K E k e spd bound B V f z r hf hr good
  have scene := scene_tuple x n l spd k
  obtain ⟨s,hs⟩ := scene.reads
  refine disk scene hs e (fun i j adj => ?_) hf hr good
  apply le_of_sq_le_sq _ (by positivity)
  rw [read_tuple x n l spd hs (by rintro rfl; omega), mul_pow, Real.sq_sqrt e]
  linarith [bound i j adj]

end Dew

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
