module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API

/-!
# Rotating energy graphs

Translation between conventions in plates (`rigid`) and those in
the wave solver, also giving equivariance of graph readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Plate Rotate
open scoped Matrix

variable [Zoom]

/-- Axial push on the metric. -/
def Pushes (t θ : K) (g g' : Prize.BedFn K) : Prop :=
  ∀ x, g' ((Iso.az t θ).pos x) = Iso.azMat θ * g x * (Iso.azMat θ)ᵀ

def rigid4 (t θ : K) (z : Full K) : Full K :=
  ((Iso.az t θ).pos z.1, Iso.azMat θ *ᵥ z.2)

def Like4 (t θ : K) (f g : FullFn K) : Prop :=
  ∀ z ∈ fullBand, g (rigid4 t θ z) = f z

theorem rigid_fst (t θ : K) (z : Pt K) :
    (rigid t θ z).1 = (Iso.az t θ).pos z.1 := by
  change AxK.rot _ _ + _ = _
  rw [Iso.pos, Iso.m_az, Iso.azMat_mulVec_eq_rot, Iso.a_az]
  congr 1
  funext i; fin_cases i <;> rfl

theorem az_spatial (t θ : K) (z : Pt K) (τ) :
    Iso.azMat θ *ᵥ ktx τ z.2 = ktx τ (rigid t θ z).2 := by
  change _ = ktx _ (ksp (AxK.rot θ _))
  rw [← Iso.azMat_mulVec_eq_rot, Iso.azMat_mulVec, Iso.azMat_mulVec]
  funext i; fin_cases i <;> rfl

theorem hang_rigid (t θ : K) (z : Pt K) (τ) :
    hang (rigid t θ z) τ = rigid4 t θ (hang z τ) :=
  Prod.ext (rigid_fst ..) (az_spatial t θ z τ).symm

theorem rigid_zoom (t θ : K) (z : Pt K) (r) :
    rigid t θ (zoom r z) = zoom r (rigid t θ z) := by
  refine Prod.ext rfl ?_
  change ksp (AxK.rot θ (ktx _ _)) = r • ksp (AxK.rot θ _)
  have e : ktx 0 (r • z.2) = r • ktx 0 z.2 := by rw [← ktx_smul, mul_zero]
  rw [show (zoom r z).2 = r • z.2 from rfl, e, ← Iso.azMat_mulVec_eq_rot,
      ← Iso.azMat_mulVec_eq_rot, Matrix.mulVec_smul]
  rfl

private theorem exact_push (i : Iso) {p : Fin 4 → K} (hp : ExactPrice 0 p) :
    ExactPrice 0 (i.m *ᵥ p) := by
  have h : Price 0 i.m := by
    intro j k
    have hcol : ∑ l, i.m l k * i.m l k = 1 := by
      change (i.mᵀ * i.m) k k = 1
      rw [i.orth, Matrix.one_apply_eq]
    have hle : i.m j k * i.m j k ≤ 1 := hcol ▸
      Finset.single_le_sum (fun l _ => mul_self_nonneg (i.m l k)) (Finset.mem_univ j)
    exact Price.one.of_abs_le (by rw [← sq_le_sq, one_pow, sq]; exact hle)
  have ht : Price 0 i.mᵀ := fun j k => h k j
  refine ⟨zero_add (0 : ℝ) ▸ h.mulVec hp.price, ?_⟩
  rintro ⟨q, hq, h'⟩
  have he := ht.mulVec h'
  rw [Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec, zero_add] at he
  exact hp.low (he.high hq)

theorem rigid_band {z} (hz : z ∈ band) (t θ) : rigid t θ z ∈ band := by
  have h : ExactPrice 0 (rigid4 t θ (hang z 0)).2 :=
    exact_push (Iso.az t θ) (Prize.hang_band hz Price.zero)
  rw [← hang_rigid] at h
  exact ⟨(price_ktx.mp h.price).2, fun he => h.low (high_ktx.mpr ⟨.zero, he⟩)⟩

private theorem entry00 (M : Matrix (Fin 4) (Fin 4) K) :
    M 0 0 = (M *ᵥ Pi.single 0 (1:K)) 0 := by rw [Matrix.mulVec_single]; simp

private theorem fixed_axis (θ : K) :
    Iso.azMat θ *ᵥ Pi.single 0 (1:K) = Pi.single 0 1 := by
  rw [Iso.azMat_mulVec]; simp
  funext i; fin_cases i <;> rfl

variable {t θ : K} {g g' : Prize.BedFn K}

theorem N_rigid {z : Pt K}
    (h : g' ((Iso.az t θ).pos z.1) = Iso.azMat θ * g z.1 * (Iso.azMat θ)ᵀ) :
    Prize.N g' (rigid t θ z) = Prize.N g z := by
  unfold Prize.N OpticK.root
  rw [rigid_fst, ← az_spatial]
  dsimp only
  let M := (g z.1)⁻¹
  let M' := (g' ((Iso.az t θ).pos z.1))⁻¹
  let x := ktx 0 z.2
  let R := Iso.azMat θ
  have hr : Rᵀ * R = 1 := (Iso.az t θ).orth
  have hr₀ (y) : (R *ᵥ y) 0 = y 0 := by dsimp only [R]; rw [Iso.azMat_mulVec]; rfl
  have hdot (y) : (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hr, Matrix.one_mulVec]
  have eq : M' * R = R * M := by
    dsimp only [M', M, R]
    rw [h, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hr,
      Matrix.inv_eq_left_inv hr, mul_assoc, mul_assoc, hr, mul_one]

  have eqv (y) : M' *ᵥ (R *ᵥ y) = R *ᵥ (M *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eq]
  have eq00 : M' 0 0 = M 0 0 := by
    rw [entry00 M', ← fixed_axis θ, eqv, hr₀, ← entry00]
  let W (a b c : K) := (b - K.sqrt (b^2-a*c))/a
  change W (M' 0 0) ((M' *ᵥ R *ᵥ x) 0) (R *ᵥ x ⬝ᵥ M' *ᵥ R *ᵥ x) =
    W (M 0 0) ((M *ᵥ x) 0) (x ⬝ᵥ M *ᵥ x)
  rw [eq00, eqv, hdot, hr₀]

theorem Pushes.N (h : Pushes t θ g g') (z) :
    Prize.N g' (rigid t θ z) = Prize.N g z :=
  N_rigid (h z.1)

theorem read_rigid {H H' : FullFn K} {z : Pt K}
    (h : g' ((Iso.az t θ).pos z.1) = Iso.azMat θ * g z.1 * (Iso.azMat θ)ᵀ)
    (hH : ∀ p, ExactPrice 0 p → H' (rigid4 t θ (z.1,p)) = H (z.1,p))
    (hz : z ∈ band) :
    Prize.read g' H' (rigid t θ z) = Prize.read g H z :=
  top_congr (rigid_band hz t θ) hz (N_rigid h) (fun _ hτ => by
    rw [hang_rigid]; exact hH _ (Prize.hang_band hz hτ))

theorem Like4.read_band {H H'} (h : Like4 t θ H H') (hg : Pushes t θ g g')
    {z} (hz : z ∈ band) :
    Prize.read g' H' (rigid t θ z) = Prize.read g H z :=
  read_rigid (hg z.1) (fun _ hp => h _ hp) hz

theorem like_of_band {f f'} (hf : Conic f) (hf' : Conic f')
    (he : ∀ z ∈ band, f' (rigid t θ z) = f z) : Like t θ f f' := by
  intro z hz
  refine cone_induction he ?_ hz
  intro x hx r hr hx'
  rw [rigid_zoom, hf' (band_subset_slit (rigid_band hx t θ)) hr, hf (band_subset_slit hx) hr, hx']

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel
