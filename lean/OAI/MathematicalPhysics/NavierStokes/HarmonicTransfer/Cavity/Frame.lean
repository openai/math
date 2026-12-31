module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Periodic
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates

/-!
# The meridian frame, and preparation for the layer estimate

Cartesian geometry of angle revolution `MovingLoop.rev`, also used outside the
cavity. We use the orthonormal radial-azimuthal-axial basis and meridian
coordinates. In particular: change of frame including dot and cross;
differentiating the revolution with composite inputs; unit cost on jets
for angle variation at unit scale. For norms see Gap (`spin`, `rev_norm`,
`radial_rev`, chord estimates).

Then along-surface frames, setting up the layer estimate. See below.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop
open scoped Matrix FastCol

variable [Scale]

/-! ## Algebra -/

/-- Axial pole. -/
def pole : AsymptoticVector3 := ![0, 0, 1]
/-- Radial unit. -/
def spoke (θ : 𝓡) : AsymptoticVector3 := ![ccos θ, csin θ, 0]
/-- Azimuthal unit. -/
def az (θ : 𝓡) : AsymptoticVector3 := ![-csin θ, ccos θ, 0]

theorem rev_eq (θ) (v : 𝓡 × 𝓡) : rev θ v = v.1 • spoke θ + v.2 • pole := by
  ext i
  fin_cases i <;> simp [rev, spoke, pole]

theorem rev_dot_az (θ) (v) : rev θ v ⬝ᵥ az θ = 0 := by
  simp [rev, dotProduct, az, Fin.sum_univ_succ]
  ring

theorem rev_dot (θ) (v w) : rev θ v ⬝ᵥ rev θ w = Meridian.dot v w := by
  simp [rev, dotProduct, Fin.sum_univ_succ, Meridian.dot]
  linear_combination v.1 * w.1 * (csin_sq_add_ccos_sq θ)

theorem rev_smul (θ) (c : 𝓡) (v) : rev θ (c • v) = c • rev θ v := map_smul (Gap.spin θ) c v

theorem rev_zero (θ) : rev θ 0 = 0 := map_zero (Gap.spin θ)

theorem spoke_proj (θ x) : rev θ x ⬝ᵥ spoke θ = x.1 := by
  simpa [rev_eq, Meridian.dot] using rev_dot θ x (1, 0)

theorem spoke_dot (θ) : spoke θ ⬝ᵥ spoke θ = 1 := by
  simpa [rev_eq] using spoke_proj θ (1, 0)

theorem az_dot (θ) : az θ ⬝ᵥ az θ = 1 := by
  simpa [az, dotProduct, Fin.sum_univ_succ, sq] using csin_sq_add_ccos_sq θ

theorem dot_pole (v : AsymptoticVector3) : v ⬝ᵥ pole = v 2 := by
  simp [dotProduct, pole, Fin.sum_univ_succ]

theorem spoke_az (θ) : spoke θ ⬝ᵥ az θ = 0 := by
  simpa [rev_eq] using rev_dot_az θ (1, 0)

theorem az_cross_spoke (θ) : az θ ⨯₃ spoke θ = -pole := by
  rw [cross_apply]
  simp [az, spoke, pole]
  linear_combination -(csin_sq_add_ccos_sq θ)

theorem az_cross_pole (θ) : az θ ⨯₃ pole = spoke θ := by
  rw [cross_apply]
  simp [az, spoke, pole]

theorem spoke_cross (θ) : spoke θ ⨯₃ az θ = pole := by
  rw [← cross_anticomm, az_cross_spoke, neg_neg]

theorem pole_cross (θ) : pole ⨯₃ spoke θ = az θ := by
  simp [spoke, az, pole, cross_apply]

theorem az_cross_rev (θ) (v) :
    az θ ⨯₃ rev θ v = rev θ (v.2, -v.1) := by
  rw [rev_eq, rev_eq, map_add, map_smul, map_smul, az_cross_spoke, az_cross_pole]
  dsimp; rw [smul_neg, neg_smul, add_comm]

theorem norm_pole : ‖pole‖ = 1 := by
  simpa [rev_eq] using Gap.rev_norm 0 (0, 1)

theorem norm_spoke (θ) : ‖spoke θ‖ = 1 := by
  simpa [rev_eq] using Gap.rev_norm θ (1, 0)

theorem az_norm (θ) : ‖az θ‖ ≤ 1 := by
  simpa [pole_cross, norm_pole, norm_spoke] using norm_crossProduct_le pole (spoke θ)

theorem orthogonal_decomp (x : AsymptoticVector3) {a b : AsymptoticVector3} (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (h : b ⬝ᵥ a = 0) :
    x = (x ⬝ᵥ a) • a + (x ⬝ᵥ b) • b + (x ⬝ᵥ a ⨯₃ b) • (a ⨯₃ b) := by
  simpa [cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul,
    ha, hb, h, (dotProduct_comm _ _).trans h] using CrossMatrix.frame x a b (a ⨯₃ b)

/-- Bound in cylindrical coordinates. -/
theorem frame_bound (θ) {x : AsymptoticVector3} {A}
    (hx : ‖x ⬝ᵥ spoke θ‖ ≤ A) (hy : ‖x ⬝ᵥ az θ‖ ≤ A) (hz : ‖x ⬝ᵥ pole‖ ≤ A) :
    ‖x‖ ≤ A := by
  rw [orthogonal_decomp x (spoke_dot θ) (az_dot _)
    ((dotProduct_comm ..).trans (spoke_az θ)), spoke_cross]
  trop [hx, hy, hz, az_norm θ, norm_pole, norm_spoke θ]

/-! ## Calculus -/

section
variable {E Y : Type} {E₀ Y₀ : ℕ → Type} [Model E E₀] [Model Y Y₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {S : Set E} {U : Set Y} {x : E} {f : E → Y}

/-- Mapping lemma for affine maps constructed using CDAt (e.g. projections). -/
theorem affJet (D : E → Y) (hd : ∀ y d, HasRegularDerivAlongAt y d f (D d))
    (hz : 0 ∈ S ∨ 0 ∈ U) (hm : MapsTo D S U) : PositiveOrderJetBound S f x U :=
  .of_dirDerivWithin_const (hd x 0).reg hz fun v hv => ⟨D v, hm hv, funext fun y => (hd y v).eqn⟩
end

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {S : Set E} {x d : E} {θ : E → 𝓡} {v : E → 𝓡 × 𝓡} {A : ℝ}

theorem reg_az (h : RegularOn θ S) : RegularOn (fun x => az (θ x)) S := by
  unfold az
  apply RegularOn.pi; intro i; fin_cases i <;> dsimp <;> fun_prop

theorem reg_rev (h : RegularOn θ S) (hv : RegularOn v S) :
    RegularOn (fun x => rev (θ x) (v x)) S := by
  unfold rev
  apply RegularOn.pi; intro i; fin_cases i <;> dsimp <;> fun_prop

theorem cd_spoke {a} (h : HasRegularDerivAlongAt x d θ a) :
    HasRegularDerivAlongAt x d (fun y => spoke (θ y)) (a • az (θ x)) := by
  unfold spoke
  jets
  ext i; fin_cases i <;> simp [az, mul_comm]

theorem jet_spoke (h : PositiveOrderJetBound S θ x {d | ‖d‖ ≤ 1}) :
    JetBound S (fun y => spoke (θ y)) x 1 := by
  have := (cjet_ccos _).comp h
  have := (cjet_csin _).comp h
  unfold spoke
  jets
  simp

theorem jet_az (h : PositiveOrderJetBound S θ x {d | ‖d‖ ≤ 1}) :
    JetBound S (fun y => az (θ y)) x 1 := by
  simp only [← pole_cross]
  exact ((JetBound.const _).cross (jet_spoke h)).mono (by rw [norm_pole, mul_one])

/-- Chain rule for a revolved vector. -/
theorem cd_rev {a w} (h : HasRegularDerivAlongAt x d θ a) (hv : HasRegularDerivAlongAt x d v w) :
    HasRegularDerivAlongAt x d (fun y => rev (θ y) (v y))
      (rev (θ x) w + ((v x).1 * a) • az (θ x)) := by
  simp only [rev_eq]
  exact ((hv.fst.smul (cd_spoke h)).add (hv.snd.smul (.const _))).of_eq (by
    rw [smul_zero, smul_smul, add_zero, add_right_comm])

/-- Unit jet cost for revolution (angle at unit rate). -/
theorem jet_rev (h : PositiveOrderJetBound S θ x {d | ‖d‖ ≤ 1}) (hv : JetBound S v x A) :
    JetBound S (fun y => rev (θ y) (v y)) x A := by
  simp only [rev_eq]
  exact ((hv.fst.smul (jet_spoke h)).add (hv.snd.smul (.const _))).mono (by simp [norm_pole])

end

theorem cd_revolve (θ x) :
    HasRegularDerivAlongAt θ 1 (fun α => rev α x) (x.1 • az θ) := by
  simpa [rev_zero] using (cd_rev (show HasRegularDerivAlongAt θ 1 id 1 from .id)
    (HasRegularDerivAlongAt.const x))

end HarmonicTransfer.Cavity


namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix

variable [Scale]

section Setup

/-- Fixed periods used by the charging jump solver. -/
def periods : Coord := (1, 2 * cpi)

/-- Source-target pair. Auxiliary coordinate (parameter)
in `Spot` is passive. -/
abbrev Link := Spot × Coord

/-- Source coordinates (meridional). -/
def loc (w : Link) : 𝓡 × 𝓡 := (w.1.1.1, w.2.1)

/-- Total layer coefficient pair. -/
abbrev Coeff := (Link → 𝓡) × (Link → AsymptoticVector3)

variable [MovingLoop]

/-- Two-periodic source surface with the indicated meridian and angle coordinates. -/
def surface (t : 𝓡) (z : Coord) : AsymptoticVector3 :=
  rev z.2 (MovingLoop.Y (t, z.1))

/-- Relative position: target minus source. -/
def rel (w : Link) : AsymptoticVector3 :=
  w.1.2 - surface w.1.1.1 w.2

/-- Monopole kernel and three dipole kernels, with coefficients. -/
def integrand (a : Coeff) (w : Link) : 𝓡 :=
  a.1 w * LayerPotential.P (rel w) + colForce (rel w) ⬝ᵥ a.2 w

/-- Layer: integral over the source rectangle. -/
def layer (a : Coeff) (s : Spot) : 𝓡 :=
  tor periods (fun z => integrand a (s, z))

/-- Source-coordinate jet directions: arclength normalized, unit angle. -/
def sourceCap (p : 𝓡 × 𝓡) : Set Coord :=
  {z | ‖z.1‖ ≤ ‖g p‖⁻¹ ∧ ‖z.2‖ ≤ 1}

/-- Total direction set: target variables and then source coordinates. -/
def jointCap (C : Set Spot) (w : Link) : Set Link :=
  C ×ˢ sourceCap (loc w)

/-- Size convention both near and far. `d` is one except that
for the far-target estimate we use distance so that amplitudes
include proper decay. -/
structure Packed (C : Set Spot) (a : Coeff) (w : Link) (d A : ℝ) : Prop where
  mono : JetBound (jointCap C w) a.1 w (A * d / ‖r (loc w)‖ ^ 2)
  dip : JetBound (jointCap C w) a.2 w (A * d ^ 2 / ‖r (loc w)‖)

/-- Regular and periodic in source coordinates (regularity joint with target). -/
structure Looping {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] (S : Set Spot) (f : Link → E) : Prop where
  reg : RegularOn f (S ×ˢ univ)
  per {s} : s ∈ S → Per periods (fun z => f (s, z))

/-- Off-surface open set of targets. -/
structure ClearWater (S : Set Spot) : Prop where
  isOpen : IsOpen S
  rel {w} : w.1 ∈ S → Cavity.rel w ≠ 0

/-- Weight encoding also far-field decay. -/
def rangeFee (s : Spot) : ℝ := max 1 ‖s.2‖

/-- Permitted target and spacetime caps. The transverse motion
is globally cheap, or locally cheap at the detecting pass in
the neck. -/
structure Focus (C : Set Spot) (s : Spot) (R : ℝ) : Prop where
  zero : 0 ∈ C
  time {d} : d ∈ C → ‖d.1.1‖ ≤ 1
  space {d} : d ∈ C → ‖d.2‖ ≤ 1
  perp {d} : d ∈ C → max ‖d.2 0‖ ‖d.2 1‖ ≤ R
  small : (∀ x, R ≤ ‖r (s.1.1, x)‖) ∨
    -- collar-sized transverse step
    (ChargingGeometry.join ≤ s.1.1 ∧ ∃ z, ‖rel (s, z)‖ < 1 ∧ R ≤ ‖r (s.1.1, z.1)‖)

end Setup

open scoped FastCol

/-! ## Surface frame -/

section

variable [MovingLoop]

/-- Unit tangent along meridian. -/
def along (p) (θ) := rev θ (tangent p)
/-- Reference normal. -/
def face (p) (θ) := az θ ⨯₃ along p θ

theorem face_eq (p) (θ) :
    face p θ = rev θ ((tangent p).2, -(tangent p).1) :=
  az_cross_rev _ _

theorem along_dot_az (p) (θ) : along p θ ⬝ᵥ az θ = 0 := rev_dot_az _ _

theorem along_dot [Params] [Wind] [Room] (p) (θ) : along p θ ⬝ᵥ along p θ = 1 :=
  (rev_dot ..).trans (Room.tangent_unit p)

section Surface
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {S : Set E} {x d : E} {t : E → 𝓡} {z : E → Coord}

theorem reg_surface (ht : RegularOn t S) (hz : RegularOn z S) :
    RegularOn (fun x => surface (t x) (z x)) S :=
  reg_rev hz.snd (regular_Y.after (ht.prod hz.fst))

theorem dirDerivWithin_surface {a b} (ht : HasRegularDerivAlongAt x d t a)
    (hz : HasRegularDerivAlongAt x d z b) :
    HasRegularDerivAlongAt x d (fun y => surface (t y) (z y))
      (rev (z x).2 (dirDerivWithin univ (a, b.1) MovingLoop.Y (t x, (z x).1)) +
       (r (t x, (z x).1) * b.2) • az (z x).2) :=
  cd_rev hz.snd (((regular_Y.regAt Filter.univ_mem).cdat _).comp (ht.prod hz.fst))

end Surface

theorem surface_x (t z) :
    dirDerivWithin univ Xdir (surface t) z = g (t, z.1) • along (t, z.1) z.2 := by
  have h := (dirDerivWithin_surface (.const t) (.id (x := z) (v := Xdir))).eqn
  simpa [Xdir, deriv_Y, rev_smul, along] using h

theorem surface_angle (t z) :
    dirDerivWithin univ Adir (surface t) z = r (t, z.1) • az z.2 := by
  have h := (dirDerivWithin_surface (.const t) (.id (x := z) (v := Adir))).eqn
  simpa [Adir, dirDerivWithin, show ((0, 0) : Coord) = 0 from rfl, rev_zero] using h

theorem surface_per (t) : Per periods (surface t) := by
  rintro _ (rfl | rfl) z
  · simpa [surface, periods] using congrArg (rev z.2) (period_Y (t, z.1))
  · simp [surface, rev, periods, ccos_periodic _, csin_periodic _]

theorem surface_normal (t z) :
    normal (surface t) z = (g (t, z.1) * r (t, z.1)) • face (t, z.1) z.2 := by
  rw [normal, surface_x, surface_angle, map_smul]
  simp [face, smul_smul]

theorem surface_bound [Params] [Wind] [Room] (t z) : ‖surface t z‖ ≤ 1 := by
  let p := (t, z.1)
  exact (jet_rev (PositiveOrderJetBound.const z.2 (by simp)) (Room.jet_Y p)).norm

end

/-! ### Regularity on the joint product, with double periodicity -/

namespace Looping

open Topology Filter

variable {S : Set Spot}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {f g : Link → E}

theorem slice (h : Looping S f) {s} (hs : s ∈ S) : Regular (fun z => f (s, z)) :=
  h.reg.comp (f := fun z => (s, z)) (by fun_prop) fun _ _ => ⟨hs, trivial⟩

theorem regAt (h : Looping S f) (hs : IsOpen S) {w : Link} (hw : w.1 ∈ S) : RegularAt f w :=
  h.reg.regAt ((hs.prod isOpen_univ).mem_nhds ⟨hw, trivial⟩)

theorem cd (h : Looping S f) (hs : IsOpen S) (d : Link) : Looping S (dirDerivWithin univ d f) where
  reg := h.reg.cds_univ (hs.prod isOpen_univ) [d]
  per {s} hm v hv z := by
    have hg : (fun w => f (w + (0, v))) =ᶠ[𝓝 (s, z)] f := by
      filter_upwards [(hs.prod isOpen_univ).mem_nhds ⟨hm, trivial⟩] with ⟨p, x⟩ hw
      simpa only [Prod.mk_add_mk, add_zero] using h.per hw.1 v hv x
    dsimp only
    rw [dirDerivWithin_univ, dirDerivWithin_univ, ← hg.fderiv_eq, fderiv_comp_add_right]
    simp only [Prod.mk_add_mk, add_zero]

theorem const (e : E) : Looping S (fun _ => e) :=
  ⟨by fun_prop, fun _ _ _ _ => rfl⟩

variable {a b : Link → 𝓡} {u v : Link → AsymptoticVector3}

private theorem combine {X Y Z : Type} {f : Coord → X} {g : Coord → Y}
    (hf : Per periods f) (hg : Per periods g) (op : X → Y → Z) :
    Per periods (fun z => op (f z) (g z)) :=
  fun d hd z => congrArg₂ op (hf d hd z) (hg d hd z)

theorem add [ModelVectorSpace E E₀] (h : Looping S f) (k : Looping S g) :
    Looping S (fun w => f w + g w) where
  reg := h.reg.add k.reg
  per hs := combine (h.per hs) (k.per hs) (· + ·)

theorem sub [ModelVectorSpace E E₀] (h : Looping S f) (k : Looping S g) :
    Looping S (fun w => f w - g w) where
  reg := h.reg.sub k.reg
  per hs := combine (h.per hs) (k.per hs) (· - ·)

theorem smul [ModelVectorSpace E E₀] (h : Looping S a) (k : Looping S f) :
    Looping S (fun w => a w • f w) where
  reg := h.reg.smul k.reg
  per hs := combine (h.per hs) (k.per hs) (· • ·)

theorem mul (h : Looping S a) (k : Looping S b) :
    Looping S (fun w => a w * b w) := h.smul k

theorem cross (h : Looping S u) (k : Looping S v) :
    Looping S (fun w => u w ⨯₃ v w) where
  reg := h.reg.cross k.reg
  per hs := combine (h.per hs) (k.per hs) (· ⨯₃ ·)

theorem dot (h : Looping S u) (k : Looping S v) :
    Looping S (fun w => u w ⬝ᵥ v w) where
  reg := h.reg.dot k.reg
  per hs := combine (h.per hs) (k.per hs) (· ⬝ᵥ ·)

theorem inv (h : Looping S a) (hne : ∀ w, a w ≠ 0) : Looping S (fun w => (a w)⁻¹) where
  reg := h.reg.inv fun w _ => hne w
  per hs d hd z := by simp only [h.per hs d hd z]

end Looping

/-! ## Geometric data as functions on the joint product

The `Source` abbreviations: metric and radius at the source, the three
frame vectors and surface point. Now prove looping, then jet estimates.
-/

namespace Source

variable [MovingLoop]

abbrev scaleG (w : Link) := g (loc w)
abbrev scaleR (w : Link) := r (loc w)
abbrev tVec (w : Link) := along (loc w) w.2.2
abbrev aVec (w : Link) := az w.2.2
abbrev nVec (w : Link) := face (loc w) w.2.2
abbrev point (w : Link) := surface w.1.1.1 w.2

theorem scaleG_ne (w) : scaleG w ≠ 0 := (g_pos _).ne'

section
variable {S : Set Spot}

omit [MovingLoop] in
private theorem loop_loc {f : 𝓡 × 𝓡 → 𝓡} (hf : Regular f) (hp : Function.Periodic f (0, 1)) :
    Looping S (fun w => f (loc w)) where
  reg := hf.after (by unfold loc; fun_prop)
  per {s} _ := by
    rintro _ (rfl | rfl) z
    · simpa [loc, periods] using hp (s.1.1, z.1)
    · simp [loc]

theorem loop_g : Looping S scaleG := loop_loc regular_g period_g

theorem loop_r : Looping S scaleR := loop_loc regular_r period_r

omit [MovingLoop] in
theorem loop_az : Looping S aVec where
  reg := reg_az (by fun_prop)
  per _ := by
    rintro _ (rfl|rfl) z
    · simp [aVec]
    · simp [aVec, az, periods, ccos_periodic _, csin_periodic _]

theorem loop_point : Looping S point where
  reg := reg_surface (by fun_prop) (by fun_prop)
  per {s} _ := surface_per s.1.1

theorem loop_rel : Looping S rel :=
  .sub (f := fun w => w.1.2) ⟨by fun_prop, fun _ _ _ _ => rfl⟩ loop_point

theorem loop_along (hs : IsOpen S) : Looping S tVec := by
  have he : tVec = fun w => (scaleG w)⁻¹ • dirDerivWithin univ (0, Xdir) point w := by
    ext1 ⟨s, z⟩
    rw [← (loop_point.regAt isOpen_univ trivial).dirDerivWithin_right]
    change _ = (g (s.1.1, z.1))⁻¹ • dirDerivWithin univ Xdir (surface s.1.1) z
    rw [surface_x, inv_smul_smul₀ (g_pos _).ne']
    rfl
  rw [he]
  exact (loop_g.inv scaleG_ne).smul (loop_point.cd hs _)

theorem loop_face (hs : IsOpen S) : Looping S nVec := loop_az.cross (loop_along hs)

end
end Source

open Source

variable [MovingLoop]

theorem sourceCap_zero (p) : 0 ∈ sourceCap p := by
  constructor <;> simp

namespace Focus

variable {w : Link} {C : Set Spot} {R : ℝ}

theorem zero' (h : Focus C w.1 R) : 0 ∈ jointCap C w := ⟨h.zero, sourceCap_zero _⟩

theorem map_loc (h : Focus C w.1 R) :
    PositiveOrderJetBound (jointCap C w) loc w (cap (loc w)) :=
  affJet loc (fun _ _ => HasRegularDerivAlongAt.id.fst.fst.fst.prod HasRegularDerivAlongAt.id.snd.fst)
    (.inl h.zero') (fun _ hd => ⟨h.time hd.1, hd.2.1⟩)

theorem map_angle (h : Focus C w.1 R) :
    PositiveOrderJetBound (jointCap C w) (fun w => w.2.2) w {d | ‖d‖ ≤ 1} :=
  affJet (fun w => w.2.2) (fun _ _ => HasRegularDerivAlongAt.id.snd.snd)
    (.inl h.zero') fun _ hd => hd.2.2

theorem scale_g (h : Focus C w.1 R) :
    JetBound (jointCap C w) scaleG w ‖scaleG w‖ :=
  (MovingLoop.jet_g _).comp h.map_loc

theorem angle (h : Focus C w.1 R) : JetBound (jointCap C w) aVec w 1 :=
  jet_az h.map_angle

variable [Params] [Wind] [Room]

theorem scale_r (h : Focus C w.1 R) :
    JetBound (jointCap C w) scaleR w ‖scaleR w‖ :=
  (Room.jet_r _).comp h.map_loc

theorem point (h : Focus C w.1 R) : JetBound (jointCap C w) point w 1 :=
  jet_rev h.map_angle ((Room.jet_Y _).comp h.map_loc)

theorem along (h : Focus C w.1 R) : JetBound (jointCap C w) tVec w 1 :=
  jet_rev h.map_angle ((jet_tangent _).comp h.map_loc)

theorem face (h : Focus C w.1 R) : JetBound (jointCap C w) nVec w 1 :=
  (h.angle.cross h.along).mono (by simp)

/-- Axial component of normal small (cost of source radius). -/
theorem face_axial (h : Focus C w.1 R) :
    JetBound (jointCap C w) (fun w => nVec w 2) w ‖scaleR w‖ := by
  simp_rw [nVec, face_eq]
  exact ((jet_tangent_r _).comp h.map_loc).neg

theorem rel (h : Focus C w.1 R) :
    JetBound (jointCap C w) rel w (rangeFee w.1) := by
  have hm : PositiveOrderJetBound (jointCap C w) (fun w => w.1.2) w {d | ‖d‖ ≤ rangeFee w.1} :=
    affJet (fun w => w.1.2) (fun _ _ => HasRegularDerivAlongAt.id.fst.snd) (.inl h.zero')
      (fun _ hd => (h.space hd.1).trans (le_max_left ..))
  exact ((hm.cjet (le_max_right ..)).sub h.point).mono (max_le le_rfl (le_max_left ..))

end Focus

/-- D, derivative of relative position in target direction `d`. -/
def move (d : Spot) : Link → AsymptoticVector3 :=
  dirDerivWithin univ (d, 0) rel

theorem move_eq (d) : move d = fun w => d.2 - dirDerivWithin univ (d, 0) point w := by
  funext w
  exact (HasRegularDerivAlongAt.id.fst.snd.sub
    (((loop_point (S := univ)).regAt isOpen_univ (w := w) trivial).cdat (d, 0))).eqn

section

variable [Params] [Wind] [Room] {w : Link} {C : Set Spot} {R U : ℝ} {d : Spot}

theorem Focus.move_jet (h : Focus C w.1 R) (hd : d ∈ C) :
    JetBound (jointCap C w) (move d) w 1 := by
  rw [move_eq]
  exact ((JetBound.const _).sub (h.point.cd ⟨hd, sourceCap_zero _⟩)).mono
    (max_le (h.space hd) le_rfl)

/-- The normal and azimuthal components of D are small through the bore,
provided target transverse motion is cheap compared to the source radius.
`U` may be one on sites not of interest. -/
theorem Focus.move_dot (h : Focus C w.1 R) (hd : d ∈ C)
    (hu : ‖scaleR w‖ ≤ U) (hr : R ≤ U) {e : Link → AsymptoticVector3}
    (he : JetBound (jointCap C w) e w 1)
    (hz : JetBound (jointCap C w) (fun w => e w 2) w ‖scaleR w‖) :
    JetBound (jointCap C w) (fun w => move d w ⬝ᵥ e w) w U := by
  -- First, transverse components of move cost U.
  have hp (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      JetBound (jointCap C w) (fun w => move d w i) w U := by
    have hp : JetBound (jointCap C w) (fun w => Source.point w i) w ‖scaleR w‖ := by
      rcases hi with rfl | rfl
      · exact (h.scale_r.mul ((cjet_ccos _).comp h.map_angle)).mono (by simp)
      · exact (h.scale_r.mul ((cjet_csin _).comp h.map_angle)).mono (by simp)
    have hh := (h.perp hd).trans hr

    have heq : (fun w => move d w i) =
        fun w => d.2 i - dirDerivWithin univ (d, 0) (fun w => Source.point w i) w := by
      funext w
      have hr := (loop_point (S := univ)).regAt isOpen_univ (w := w) trivial
      rw [move_eq, ((hr.cdat (d, 0)).apply i).eqn]
      rfl
    rw [heq]
    refine ((JetBound.const _).sub (hp.cd ⟨hd, sourceCap_zero _⟩)).mono (max_le ?_ hu)
    rcases hi with rfl | rfl
    · exact (max_le_iff.mp hh).1
    · exact (max_le_iff.mp hh).2
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((((hp 0 (.inl rfl)).mul (he.apply _)).add ((hp 1 (.inr rfl)).mul (he.apply _))).add
    (((h.move_jet hd).apply _).mul hz)).mono (by simpa using hu)

end

variable [Params] [Wind] [Room]

/-- In neck, if two meridian positions are less than one apart, can
rewrite the latter at a nearby label. Used to compare radii and local
geometry of close interactions. -/
theorem same_pass {t x y} (ht : ChargingGeometry.join ≤ t)
    (h : ‖MovingLoop.Y (t, x) - MovingLoop.Y (t, y)‖ < 1) :
    ∃ x', ‖x - x'‖ < ‖g (t, x)‖⁻¹ ∧ MovingLoop.Y (t, y) = MovingLoop.Y (t, x') := by
  obtain ⟨k, hk, d⟩ := Room.neck_iso ht h
  refine ⟨y + k, by rwa [← sub_sub], ?_⟩
  simpa using (periodic_cInt_smul regular_Y.ni period_Y hk (t, y)).symm

end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
