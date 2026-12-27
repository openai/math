module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.ReadingLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.WindLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Pencil

/-! # Pencil interpolation of augmentation -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Function Drop Modular.Geo Sing

variable {p : Nat.Primes}
local notation "K" => PadicAlgCl p
local notation "C" => Cp p
local notation "ι" => algebraMap K C

variable {B : Vista ℚ} {Y : QP ℚ}

private lemma tangent_span (dy : Y.Dim 1) (x : Y.space.pt (iceK p))
    (t : Y.space.Tangent (Y.space.map ι rfl x)) :
    ∃ (c : C) (u : Y.space.Tangent x), c • Y.space.tangentMap ι rfl rfl u = t := by
  have inj : Injective (DualNum.map ι) := by
    intro u v e
    exact TrivSqZeroExt.ext ((ι).injective (congrArg TrivSqZeroExt.fst e))
      ((ι).injective (congrArg TrivSqZeroExt.snd e))
  have : Nontrivial (Y.space.Tangent x) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [Y.space.finrank_tangent 1]; decide)
  obtain ⟨u,nu⟩ := exists_ne (0 : Y.space.Tangent x)
  have ny : Y.space.tangentMap ι rfl rfl u ≠ 0 := by
    intro h
    replace h := congrArg Sch.Split.val (h.trans (map_zero (Y.space.tangentMap (x := x) ι rfl rfl)).symm)
    exact nu (Sch.Split.ext (Y.space.map_injective_sep inj _ h))
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_nonzero' _ ny).mp
    (Y.space.finrank_tangent 1 _) t
  exact ⟨c,u,h⟩

/-- Sampling frame for a curve over ℚ. Interpolates taps of any
degree-one Betti class, on K. -/
structure Frame (s : Intake B (noK p)) (j : Y ⟶ QP.ga ℚ) where
  I : Type
  [finite : Fintype I]
  den : InkRing p Y
  num : I → InkRing p Y
  point : I → Y.space.pt (iceK p)
  vector : ∀ i, Y.space.Tangent (point i)
  interp {a : Stack p B.emb Y} (h : Flows a) (l : Level a 1) (y t) :
    ι (applies (.id K) y den) * s.drip a y t = ι (dval j y t) *
      ∑ i, ι (applies (.id K) y (num i)) * s.drip a (point i) (vector i)

attribute [instance] Frame.finite

variable {s : Intake B (noK p)} {j : Y ⟶ QP.ga ℚ}

lemma exists_frame (s : Intake B (noK p))
    (dy : Y.Dim 1) (fin : IsFinite j.hom.scheme.left)
    (y : Y.space.pt (iceK p)) (good : Bijective (j.hom.tangent y)) :
    ∃ F : Frame s j, applies (.id K) y F.den ≠ 0 := by
  obtain ⟨S⟩ := exists_stencil s.snow (j.bc (iceK p)) (dy.bc _)
    (MorphismProperty.of_isPullback (Sch.isPullback_bcProj _ _).flip fin) y good
  refine ⟨⟨S.I,ink S.r,fun i => ink (S.g i),S.z,S.t,?_⟩, (applies_ink _ _ _).trans_ne S.ne⟩
  intro a h l x t
  simp_rw [applies_ink]
  have z := S.interpolate (s.spills dy h l) x t
  simp only [Algebra.smul_def] at z
  exact z

namespace Frame
variable (F : Frame s j) {a : Stack p B.emb Y}

abbrev sample (a : Stack p B.emb Y) (i : F.I) : C := s.drip a (F.point i) (F.vector i)

/-- It interpolates tap even on Cp-vectors (at fixed points). -/
lemma interp_tap [Y.space.Aff] (dy : Y.Dim 1)
    (h : Flows a) (l : Level a 1) (x : Y.space.pt (noK p))
    (hx : ∀ᶠ g : Gp p in 𝓝 1, Y.space.map (wind g) (Subsingleton.elim ..) x = x)
    (t) :
    applies ι x F.den * s.tap a x t =
      dval j x t * ∑ i, applies ι x (F.num i) * F.sample a i := by
  obtain ⟨y,rfl⟩ := desc x hx (iceK p)
  obtain ⟨c,u,rfl⟩ := tangent_span dy y t
  simp_rw [applies_map (.id K) y _ ι rfl]
  rw [dval_scale,dval_map,map_smul,← Intake.drip_def,smul_eq_mul,mul_left_comm,F.interp h l,mul_assoc]

/-- The resulting global numerator for given samples. -/
def sheet (d : F.I → K) : InkRing p Y :=
  ∑ i, F.num i * algebraMap K _ (d i)

lemma sheet_applies {R : Type} [CommRing R] (v : K →+* R) (x) (d : F.I → K) :
    applies v x (F.sheet d) = ∑ i, applies v x (F.num i) * v (d i) := by
  simp only [sheet, map_sum,map_mul, applies_cst]

lemma strain {z : Gp p → Stack p B.emb Y}
    (h : ∀ g, Flows (z g)) (l : ∀ g, Level (z g) 1)
    {d : F.I → K} (samples : ∀ i, Strain (fun g => F.sample (z g) i) (d i))
    (x : Y.space.pt (iceK p)) (ne : applies (.id K) x F.den ≠ 0) (t) :
    Strain (fun g => s.drip (z g) x t)
      ((applies (.id K) x (F.sheet d)) / applies (.id K) x F.den * dval j x t) := by
  rw [F.sheet_applies, mul_comm, mul_div_assoc', div_eq_inv_mul]
  refine (((Strain.sum fun i => (samples i).mul _).mul _).mul _).congr (.of_forall fun g => ?_)
  dsimp only [sample]
  rw [← F.interp (h g) (l g),map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero ι).mpr ne)]

end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
