module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

/-! ## Character evaluation -/

namespace Pack

variable {E : Type} [NormedCommRing E] [NormedAlgebra 𝓒 E] [IsUltrametricDist E] [CompleteSpace E]

def sectorL (χ : Label →+ 𝓡) : Pack Label E →L[𝓒] E :=
  (totalL 𝓒).comp (scale (fun i => wave (χ i)) (fun _ => (norm_wave _).le))

theorem sectorL_single (χ : Label →+ 𝓡) (i) (x : E) :
    sectorL χ (single i x) = wave (χ i) • x :=
  (congrArg total (scale_single ..)).trans (total_single ..)

theorem sectorL_mul (χ : Label →+ 𝓡) (f g : Pack Label E) :
    sectorL χ (f * g) = sectorL χ f * sectorL χ g := by
  induction f using induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add => simp [add_mul, *]
  | single =>
    induction g using induction with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add => simp [mul_add, *]
    | single =>
      simp only [single_mul_single, sectorL_single, map_add, wave_add]
      rw [mul_smul, smul_mul_assoc, mul_smul_comm]

/-- Sum over the characters of a carrier expansion, specializing
to the sector with angles `χ`. -/
def sector (χ : Label →+ 𝓡) : Pack Label E →ₐ[𝓒] E :=
  AlgHom.ofLinearMap (sectorL χ).toLinearMap
    (by simp [← single_zero_one, sectorL_single]) (sectorL_mul χ)

@[simp]
theorem sectorL_apply (χ : Label →+ 𝓡) (f : Pack Label E) :
    sectorL χ f = sector χ f := rfl

@[fun_prop]
theorem continuous_sector (χ : Label →+ 𝓡) :
    Continuous (sector χ : Pack Label E → E) := (sectorL χ).continuous

@[simp]
theorem sector_single (χ : Label →+ 𝓡) (i) (x : E) :
    sector χ (single i x) = wave (χ i) • x := sectorL_single ..

theorem sector_embed (χ : Label →+ 𝓡) (x : E) : sector χ (embed x) = x := by
  simp [embed_eq]

theorem hasSum_sector (χ : Label →+ 𝓡) (f : Pack Label E) :
    HasSum (fun i => wave (χ i) • f i) (sector χ f) := by
  simpa only [Function.comp_def, sector_single] using f.hasSum.map _ (continuous_sector χ)

theorem norm_sector_le (χ : Label →+ 𝓡) (f : Pack Label E) : ‖sector χ f‖ ≤ ‖f‖ := by
  rw [← (hasSum_sector ..).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun i => by
    simpa [norm_smul] using f.norm_apply_le i

@[simp]
theorem sector_zero (f : Pack Label E) : sector 0 f = f.total := by
  rw [← (hasSum_sector ..).tsum_eq]
  simp [total]

theorem sector_map {F : Type} [NormedCommRing F] [NormedAlgebra 𝓒 F] [IsUltrametricDist F]
    [CompleteSpace F] (χ : Label →+ 𝓡) (L : E →L[𝓒] F) (f : Pack Label E) :
    sector χ (map L f) = L (sector χ f) := by
  refine (hasSum_sector ..).unique ?_
  simpa only [map_apply, Function.comp_def, map_smul] using (hasSum_sector χ f).map L L.continuous

@[simp]
theorem sector_star [StarRing E] [NormedStarGroup E] [StarModule 𝓒 E]
    (χ : Label →+ 𝓡) (f : Pack Label E) :
    sector χ (star f) = star (sector χ f) := by
  induction f using induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add => simp only [map_add, star_add, *]
  | single => simp only [star_single, sector_single, map_neg, star_smul, star_wave]

end Pack

/-! ## Angles -/

namespace Label

/-- Phase assignment for the true angle and the dummy angle. -/
def angles (θ ψ : 𝓡) : Label →+ 𝓡 where
  toFun i := m i * θ + i.2 * ψ
  map_zero' := by simp
  map_add' := by intro i j; simp [add_mul]; exact add_add_add_comm ..

theorem angles_apply (θ ψ : 𝓡) (i : Label) :
    angles θ ψ i = m i * θ + i.2 * ψ := rfl

theorem angles_zero : angles 0 0 = 0 := AddMonoidHom.ext fun _ => by simp [angles_apply]

end Label

open Pack

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

namespace Packet

theorem sector_apply (χ : Label →+ 𝓡) (f : Packet b) (x : X) :
    sector χ f x = sector χ (ev x f) :=
  (sector_map χ (TrigonometricField.evL x) f).symm

theorem sector_pd (χ : Label →+ 𝓡) (v : X) (f : Packet b) :
    sector χ (pd v f) = TrigonometricField.pd v (sector χ f) :=
  sector_map χ (TrigonometricField.pd v) f

/-- Sum after angular modulation, as an algebra map back to the
same-tile coefficient field. -/
def angle (a : 𝓡) : Packet b →ₐ[𝓒] TrigonometricField b :=
  sector (Label.angles a 0)

@[fun_prop]
theorem continuous_angle (a : 𝓡) : Continuous (angle a : Packet b → TrigonometricField b) :=
  continuous_sector _

theorem norm_angle_le (a : 𝓡) (f : Packet b) : ‖angle a f‖ ≤ ‖f‖ :=
  norm_sector_le _ _

@[simp]
theorem angle_zero (f : Packet b) : angle 0 f = f.total := by
  rw [angle, Label.angles_zero, sector_zero]

theorem hasSum_angle (a : 𝓡) (f : Packet b) :
    HasSum (fun l => wave (Label.m l * a) • f l) (angle a f) := by
  simpa only [Label.angles_apply, mul_zero, add_zero] using! hasSum_sector (Label.angles a 0) f

/-- Evaluation of a packet as a complex scalar at the given coordinates.
Uses clipped field values off-domain. -/
def eval (x : X) (a : 𝓡) : Packet b →ₐ[𝓒] 𝓒 :=
  (AlgHom.ofLinearMap (TrigonometricField.evL x).toLinearMap rfl (fun _ _ => rfl)).comp (angle a)

theorem angle_apply (a : 𝓡) (f : Packet b) (x : X) : angle a f x = eval x a f := rfl

theorem eval_sector (x : X) (a : 𝓡) (f : Packet b) :
    eval x a f = sector (Label.angles a 0) (ev x f) := sector_apply ..

@[fun_prop]
theorem continuous_eval (x : X) (a : 𝓡) : Continuous (eval x a : Packet b → 𝓒) :=
  (TrigonometricField.continuous_apply _).comp (continuous_angle _)

theorem norm_eval_le (x : X) (a : 𝓡) (f : Packet b) : ‖eval x a f‖ ≤ ‖f‖ :=
  ((angle a f).norm_apply_le _).trans (norm_angle_le _ _)

@[simp]
theorem eval_star (x : X) (a : 𝓡) (f : Packet b) :
    eval x a (star f) = star (eval x a f) := by
  rw [eval_sector, eval_sector, ev_star, sector_star]

@[simp]
theorem eval_single (x : X) (a : 𝓡) (l) (g : TrigonometricField b) :
    eval x a (Pack.single l g) = wave (Label.m l * a) * g x := by
  rw [eval_sector, ev_single, sector_single, Label.angles_apply, mul_zero, add_zero, smul_eq_mul]

@[simp]
theorem eval_clip (x : X) (a : 𝓡) (f : Packet b) :
    eval (b.clip x) a f = eval x a f :=
  TrigonometricField.clip_apply (angle a f) x

theorem hasSum_eval (x : X) (a : 𝓡) (f : Packet b) :
    HasSum (fun l => wave (Label.m l * a) * f l x) (eval x a f) :=
  (hasSum_angle _ _).map (TrigonometricField.ev x) (TrigonometricField.continuous_apply _)

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] {b' : Tile Y}

theorem angle_map (a : 𝓡) (L : TrigonometricField b →L[𝓒] TrigonometricField b') (f : Packet b) :
    angle a (Pack.map L f) = L (angle a f) :=
  sector_map _ L f

theorem eval_congr {x : X} {y : Y} {a : 𝓡} {f : Packet b} {g : Packet b'}
    (h : ∀ l, f l x = g l y) : eval x a f = eval y a g := by
  rw [eval_sector, eval_sector, show ev x f = ev y g from Pack.ext h]

end

theorem eval_bound {x : X} {a : 𝓡} {f : Packet b} {A : ℝ} (h : ∀ l, ‖f l x‖ ≤ A) :
    ‖eval x a f‖ ≤ A := by
  rw [eval_sector]
  exact (norm_sector_le ..).trans (Pack.norm_le h)

end Packet

/-- Tile for use in restoring the angular dependence. -/
def Tile.angular : Tile 𝓡 := Tile.full 1 zero_lt_one

@[simp]
theorem Tile.dom_angular : Tile.angular.dom = (univ : Set 𝓡) := rfl

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
