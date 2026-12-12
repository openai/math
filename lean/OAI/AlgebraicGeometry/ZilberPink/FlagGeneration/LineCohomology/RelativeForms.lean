module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LocalSheets

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# A family of sections and forms

Air = value of a function (in Betti coordinates).
Surf = value as relative form.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ
variable {y : ℂ → B.U.Mark} {t z : ℂ}

omit h in abbrev wash (b : B.U.Mark) := lmap (place B b).toRingHom

omit h in abbrev specializeColumn (b : B.U.Mark) : Col n B.A →+* Col n ℂ := carry (wash b)

abbrev skin (u : M.Fiber b) : LP B.A →+* ℂ :=
  (laurentEval ((h.lens b).z u)).toRingHom.comp (wash b)

lemma skin_g (u : M.Fiber b) :
    h.skin u L.laurentComplex.g = (G.eval (place B b)).eval ((h.lens _).z u) := by
  change laurentEval _ (lmap _ G.poly.toLaurent) = _
  rw [lmap_toLaurent,laurentEval_poly ((h.lens _).nz u)]; rfl

lemma dry (u : M.Fiber b) : h.skin u L.laurentComplex.g ≠ 0 := by
  rw [skin_g]; exact (h.lens _).mem u

def air (u : M.Fiber b) : Col n B.A →+ n → ℂ :=
  (L.bell (h.lens _) u).toAddMonoidHom.comp (specializeColumn b).toAddMonoidHom

def surf (u : M.Fiber b) : Col n B.A →+ n → ℂ :=
  (L.note (h.lens _) u).toAddMonoidHom.comp (specializeColumn b).toAddMonoidHom

lemma air_eq (u : M.Fiber b) (x) :
    h.air u x = (L.split.P ((h.lens _).see u)).val *ᵥ carry (h.skin u) x := rfl

lemma surf_eq (u : M.Fiber b) (x) :
    h.surf u x = (h.skin u L.laurentComplex.g)⁻¹ • h.air u x := by rw [skin_g]; rfl

lemma surf_smul (u : M.Fiber b) (f x) :
    h.surf u (f • x) = h.skin u f • h.surf u x := by
  rw [surf_eq,surf_eq,air_eq,air_eq,carry_smul,mulVec_smul,smul_comm]

lemma skin_C (u : M.Fiber b) (x) :
    h.skin u (C x) = place B b x := by
  change laurentEval _ (lmap _ _) = _
  rw [lmap_C,laurentEval_C]; rfl

lemma skin_T (u : M.Fiber b) (k) :
    h.skin u (T k) = ((h.lens _).z u)^k := by
  change laurentEval _ (lmap _ _) = _
  rw [lmap_T,laurentEval_T ((h.lens _).nz u)]

namespace LocalSheet
variable {h} {σ : Sheet M y}

lemma hol_skin (s : h.LocalSheet σ t z) (f) :
    AnalyticAt ℂ (fun p => h.skin (σ p) f) (t,z) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g ih jh => simp_rw [map_add]; exact ih.add jh
  | C_mul_T k x =>
    simp_rw [map_mul,skin_C,skin_T]
    exact ((s.base.hol (B.loc.ψ x)).comp (analyticAt_fst (p := (t,z)))).mul
      ((analyticAt_snd.congr (EventuallyEq.symm s.coord)).zpow ((h.lens _).nz (σ (t,z))))

lemma hol_air (s : h.LocalSheet σ t z) (x) :
    AnalyticAt ℂ (fun p => h.air (σ p) x) (t,z) := by
  have a := h.split_sound.aux_fits.analyticAt s.glass
  simp_rw [air_eq]
  exact analyticAt_pi_iff.mpr fun i => Finset.analyticAt_fun_sum _ fun j _ =>
    (a.op_apply i j).fun_mul (s.hol_skin (x j))

lemma hol_surf (s : h.LocalSheet σ t z) (x) :
    AnalyticAt ℂ (fun p => h.surf (σ p) x) (t,z) := by
  simp_rw [surf_eq]
  exact ((s.hol_skin _).inv (h.dry _)).smul (s.hol_air _)
