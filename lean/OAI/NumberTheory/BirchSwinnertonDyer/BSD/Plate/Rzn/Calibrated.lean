module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Calibrate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.GaloisZip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CupDia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.DLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Enroll

/-!
# Realization transports are calibrated
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn

open TensorProduct ExtQ Function Filter

variable {R : Type} [CommRing R] (b : R →+* Qbar)

def gCal : Calibration b (seat b) Tester.gal where
  z := QP.gactZip b ℚ_[2]
  auto _ := rfl
  good := by
    have e : (fun g => (Tester.gal g).m) = fun g => ((cycl ℚ_[2] g)⁻¹).val := by
      funext g
      rw [Units.val_inv_eq_inv_val]
      rfl
    rw [e]; exact QP.gactGood ..
  cmp D := .of_forall (D.inflate_realize_ρ b)

def hCal (c : Bool) : Calibration b (pure ()) (fun _ => Tester.hodge c) where
  z := QP.hodgeZip (arch b) c
  auto _ := rfl
  good := QP.hodgeGood _ _
  cmp D := by
    have h : (D.realize b).H.Filtered (D.MHS (arch b)) ((D.pt (arch b)).inflate ℂ) := by
      rw [D.realize_H_eq]
      exact ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩
    have e := (Hodge.filtered_iff_dial (D.realize b).good (D.MH_good _)).mp h c
    exact fun x => (e x).symm

/-! de Rham tester -/

variable (σ : AlgAut) (D E : Dia (QP R))

def pushEquiv :
    (ℂ ⊗[ℚ] (D.pt (arch b)).B ℚ) ≃ₗ[ℂ] (D.pt (arch b)).B ℂ :=
  LinearEquiv.ofBijective _ (D.inflate_bijective ℂ (arch b))

def turn : (D.pt (arch b)).B ℂ →+ (D.pt (arch b)).B ℂ :=
  (pushEquiv b D).toLinearMap.toAddMonoidHom.comp
    ((D.realize b).form.act σ).toAddMonoidHom |>.comp
      (pushEquiv b D).symm.toLinearMap.toAddMonoidHom

theorem turn_inflate (x) :
    turn b σ D ((D.pt (arch b)).inflate ℂ x) =
      (D.pt (arch b)).inflate ℂ ((D.realize b).form.act σ x) := by
  change (pushEquiv b D) ((D.realize b).form.act σ ((pushEquiv b D).symm (pushEquiv b D x))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

theorem turn_smul (a : ℂ) (x) :
    turn b σ D (a • x) = σ a • turn b σ D x := by
  obtain ⟨x,rfl⟩ := (D.inflate_bijective ℂ _).2 x
  rw [← map_smul, turn_inflate, turn_inflate, map_smulₛₗ, map_smul]
  rfl

theorem turn_left : LeftInverse (turn b σ⁻¹ D) (turn b σ D) := by
  intro x
  obtain ⟨x,rfl⟩ := (D.inflate_bijective ℂ _).2 x
  rw [turn_inflate, turn_inflate, ← IsAlgForm.act_mul, inv_mul_cancel, IsAlgForm.act_one]

theorem turn_part (i : ℤ) (x) :
    turn b σ D (((D.pt (arch b)).B ℂ).part i x) =
      ((D.pt (arch b)).B ℂ).part i (turn b σ D x) := by
  obtain ⟨x,rfl⟩ := (D.inflate_bijective ℂ _).2 x
  rw [← Dia.inflate_part, turn_inflate, turn_inflate, ← Dia.inflate_part,
    ((D.graded_realize b).part i).act]

theorem turn_pull {n} (f : D.Hom E n) (x) :
    turn b σ D ((f.pt (arch b)).B ℂ x) = (f.pt (arch b)).B ℂ (turn b σ E x) := by
  obtain ⟨x,rfl⟩ := (E.inflate_bijective ℂ _).2 x
  rw [← Dia.inflate_B, turn_inflate, turn_inflate, ← Dia.inflate_B, (f.hom_seat b).act]

theorem inflate_cup (x y) :
    ((D.tensor E).pt (arch b)).inflate ℂ (ext₂ ℂ (D.ptCup E (arch b) ℚ).overQ x y) =
      D.ptCup E (arch b) ℂ ((D.pt (arch b)).inflate ℂ x) ((E.pt (arch b)).inflate ℂ y) :=
  Dia.inflate_bilinear ℂ _ (D.ptCup_bilinear E (arch b) ℂ).map
    (D.extB_ptCup E (arch b) _) x y

theorem turn_cup (x y) :
    turn b σ (D.tensor E) (D.ptCup E (arch b) ℂ x y) =
      D.ptCup E (arch b) ℂ (turn b σ D x) (turn b σ E y) := by
  obtain ⟨x,rfl⟩ := (D.inflate_bijective ℂ _).2 x
  obtain ⟨y,rfl⟩ := (E.inflate_bijective ℂ _).2 y
  rw [← inflate_cup, turn_inflate, turn_inflate, turn_inflate,
    ← inflate_cup, (D.pair_seat_ptCup E b).act]

theorem turn_bc (x) :
    turn (.id Qbar) σ (D.bc b) x = turn b σ D x := by
  obtain ⟨x,rfl⟩ := (D.inflate_bijective ℂ (arch b)).2 x
  rw [turn_inflate b]
  refine (turn_inflate (.id Qbar) σ (D.bc b) x).trans ?_
  have e := (D.hom_bc_seat b (.id Qbar)).act σ x
  rw [LinearMap.baseChange_id] at e
  exact congrArg ((D.pt (arch b)).inflate ℂ) e.symm

def dZip : QP.Zip (arch b) (arch b) ℂ (pure ()) where
  move D _ := .mkZero (turn b σ D)
    (.of_part (fun i x => (turn_part b σ D i x).symm)) (by simp)
  auto _ := σ.toRingEquiv
  semi D := turn_smul b σ D
  bij D := show Bijective (turn b σ D) from
    ⟨(turn_left b σ D).injective, by simpa using (turn_left b σ⁻¹ D).surjective⟩
  natural f := turn_pull b σ _ _ f
  cupping D E := turn_cup b σ D E

open scoped Common.Analytic

/-- Algebraic unit gives an algebraic period, compatible with the
smooth period of its logarithmic differential. -/
theorem algebraic_period (X : QP R) (s : R →+* ℂ) {f} (hf : X.AlgUnit f) :
    ∃ x, X.per s x = (X.scene s).per (hf.smooth s).cl := by
  have h : X.Valid (X.dLog f) :=
    fun x => .dLog (.of_ne (hf.alg x) (hf.nz x))
  have d : X.d (X.dLog f) = 0 :=
    funext fun x => (QP.FiberReg.of_algAt (hf.alg x)).d_dLog (hf.nz x)
  refine ⟨_, X.per_glob s (X.cycle_enroll h d) (hf.smooth s).cycle ?_⟩
  rw [QP.toSmooth_enroll]
  apply congrArg (((X.bc s).scene (.id ℂ)).dRToRΓ)
  exact ((X.bc s).scene (.id ℂ)).dR_ext (X.slice_dLog s f)

theorem tpi_range (s : R →+* ℂ) :
    ∃ y, (QP.gm R).per s y = tpi • (QP.gmMark s).winding ℂ := by
  obtain ⟨y,e⟩ := algebraic_period _ s (QP.gm_algUnit R)
  exact ⟨y, e.trans (QP.gm_dLog_per s)⟩

/-- The one period calculation needed for de Rham compatibility. -/
theorem tpi_mem :
    ∃ x ∈ ((QP.gm Qbar).realize (.id Qbar)).D,
      Sing.inflate _ ℂ x = tpi • (QP.gmMark (arch (.id Qbar))).winding ℂ := by
  let e := RingHom.id Qbar
  obtain ⟨y,hy⟩ := tpi_range (arch e)
  obtain ⟨x,hx⟩ := ((QP.gm Qbar).inflate_bijective ℂ (arch e)).2 ((QP.gm Qbar).per (arch e) y)
  exact ⟨x, (QP.gm Qbar).mem_realize_D_of e ⟨y,hx.symm⟩, hx.trans hy⟩

theorem good_dZip : (dZip b σ).Good (fun _ => (Tester.deRham σ).m) := by
  refine (dZip (.id Qbar) σ).good_desc b (dZip b σ)
    (fun D => DG.Hom.ext (turn_bc b σ D)) rfl ?_
  apply QP.Zip.good_of_marked
  let e := RingHom.id Qbar
  let G := Dia.of (QP.gm Qbar)
  let w : (G.pt (arch e)).B ℂ := (QP.gmMark (arch e)).winding ℂ
  obtain ⟨x,hx,h⟩ := tpi_mem
  change (G.pt (arch e)).inflate ℂ x = tpi • w at h
  change turn e σ G w = (tpi / σ tpi) • w
  rw [div_eq_inv_mul, mul_smul, ← h, eq_inv_smul_iff₀ ((map_ne_zero σ).mpr tpi_ne_zero),
    ← turn_smul, ← h, turn_inflate, (G.realize e).form.act_of_mem σ hx]

def dCal : Calibration b (pure ()) (fun _ => Tester.deRham σ) where
  z := dZip b σ
  auto _ := rfl
  good := good_dZip b σ
  cmp D := fun x => (turn_inflate b σ D x).symm

public theorem calibrated : Calibrated b where
  g := ⟨gCal b⟩
  h c := ⟨hCal b c⟩
  d σ := ⟨dCal b σ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn
