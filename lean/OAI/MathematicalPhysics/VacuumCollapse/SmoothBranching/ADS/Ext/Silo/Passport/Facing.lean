module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreezeAction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Symmetry verification for exterior geometry

A convenience criterion for invoking the symmetry principle for the WKB pens,
including both metric and optical solvers. See `Rotate.Inputs`. The base
metric symmetry (`NomMatch`) is still needed separately; here we collect
the other geometric inputs of the rule, specific to one pen.

In particular the optical cutoff will rely on matching geometry **beyond**
the aperture of active ink. This criterion takes the inputs before
assembling that cutoff: we compare the momentum band parameter (`band`)
and the velocities (`light`, and the corresponding condition in
`StaveMatch.freq`).

We include a specialization to periodicity. And the criterion is compatible
with `Breeze`: we can compare pens after changing observers.
Finally we include some definitions for the actual observer family
and check preservation of metric coercivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Rotate ZoomCalc DSL Stave
open scoped Matrix

variable [Zoom]

structure Facing (pitch : ℝ) (ratio : K) (U : Set K4) (i : Iso) (flip full : Bool)
    (s t : Stave K) (b c : K4 → K) : Prop where
  stave : StaveMatch pitch ratio U i flip full s t
  light (e) : LightMatch i U (s.wing e).chart (t.wing (xor e flip)).chart
  band {x} : x ∈ U → Bright (s.sail.flag x) ∨ (∃ e, Bright ((s.wing e).chart.pad x)) →
    c (i.pos x) = b x

/-- The period group: time / spectator screw lattice with fast and slow
frequencies `f`, `μ`, and axial symmetry to order `mz`. -/
def FacingAz (pitch : ℝ) (ratio μ mz f : K) (s : K → Stave K) (b : K → K4 → K) : Prop :=
  ∀ v v' t z, Round f μ (v'-v) t → IntK (mz*z/(2*K.pi)) →
    Facing pitch ratio Set.univ (Iso.az t z) false true (s v) (s v') (b v) (b v')

variable {pitch : ℝ} {ratio : K} {U : Set K4} {i : Iso} {flip full : Bool}
  {s t : Stave K} {b c : K4 → K}

theorem Facing.refl (pitch : ℝ) (ratio : K) (full : Bool) (s : Stave K) (b : K4 → K) :
    Facing pitch ratio Set.univ .ident false full s s b b where
  stave := .refl ..
  light e := by rw [Bool.xor_false]; exact .refl ..
  band _ _ := by rw [Iso.pos_ident]

theorem Facing.weak (h : Facing pitch ratio U i flip full s t b c) :
    Facing pitch ratio U i flip false s t b c := { h with stave := h.stave.weak }

theorem FacingAz.refine {μ mz f g : K} {s b} (h : FacingAz pitch ratio μ mz f s b)
    (hg : 0 < g) (href : IntK (f / g)) :
    FacingAz pitch ratio μ mz g s b :=
  fun _ _ _ _ hr => h _ _ _ _ (hr.coarsen hg href)

/-! ## Change of observer -/

/-- Minimal regularity for changing observers in this symmetry rule. -/
def Mobile (s : Stave K) : Prop := ∀ e a, HolAt (s.wing e).chart.pos a

theorem mobile [ArcTheory] {ρ : Type} [Finite ρ] {s : (ρ → K) → Stave K}
    {g r} (h : Stave.Quality r g s) (v : ρ → K) : Mobile (s v) := by
  intro e a
  have hpos : HolAt (fun z : (ρ → K) × Coord K => ((s z.1).wing e).chart.pos z.2) (v,a) :=
    ⟨_, (h.wing e).chart.pos.hol _⟩
  exact HolAt.comp (f := fun a => (v,a)) hpos (HolAt.pair (.const v) .id)

theorem Mobile.breeze (h : Mobile s) (p : Iso) : Mobile (Breeze.stave p s) :=
  fun e a => ((h e a).linear p.symm.m.mulVecLin).add (.const p.symm.a)

theorem mobile_breeze (p : Iso) : Mobile (Breeze.stave p s) ↔ Mobile s :=
  ⟨fun h => by simpa using h.breeze p.symm, fun h => h.breeze p⟩

section
variable [ArcTheory] (p q : Iso)

theorem Facing.breeze (h : Facing pitch ratio U i flip full s t b c)
    (hs : Mobile s) (ht : Mobile t) :
    Facing pitch ratio (p.pos ⁻¹' U) ((p.trans i).trans q.symm) flip full
      (Breeze.stave p s) (Breeze.stave q t) (b ∘ p.pos) (c ∘ q.pos) where
  stave := h.stave.breeze p q
  light e := (h.light e).breeze p q (hs _) (ht _)
  band hx hb := by
    rw [Function.comp_apply, Iso.pos_trans, Iso.pos_pos_symm, Iso.pos_trans]
    exact h.band hx hb

/-- Translate the two observers and the two snapshots, using periodicity to
recover matching when the net movement respects the period group. -/
theorem FacingAz.breeze {μ mz f : K} {s b} (h : FacingAz pitch ratio μ mz f s b)
    (hs : ∀ v, Mobile (s v)) {v v' tp zp tq zq t z : K}
    (ht : Round f μ (v'-v) (tq + t - tp)) (hz : IntK (mz*(zq+z-zp)/(2*K.pi))) :
    Facing pitch ratio Set.univ (Iso.az t z) false true
      (Breeze.stave (.az tp zp) (s v)) (Breeze.stave (.az tq zq) (s v'))
      (b v ∘ (Iso.az tp zp).pos) (b v' ∘ (Iso.az tq zq).pos) := by
  have h' := (h v v' _ _ ht hz).breeze (.az tp zp) (.az tq zq) (hs _) (hs _)
  have e (a b c : K) : a + (b+c-a) + -b = c := by abel
  rwa [Set.preimage_univ, Iso.symm_az, ← Iso.az_add, ← Iso.az_add, e, e] at h'

end

/-! ## Health between observers -/

variable (i)

private theorem price_matrix : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  calc
    i.m j k ^ 2 ≤ ∑ a, i.m a k ^ 2 :=
      Finset.single_le_sum (f := fun a => i.m a k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = (i.mᵀ * i.m) k k := by simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply]
    _ = 1^2 := by rw [i.orth, Matrix.one_apply_eq, one_pow]

private theorem price_rot {A : RM} (h : Price 0 A) : Price 0 (i.mᵀ * A * i.m) := by
  have : Price 0 i.mᵀ := price_matrix i.symm
  simpa only [add_zero] using (this.mul h).mul (price_matrix i)

private theorem rate_rot {x} (hx : High 0 x) : High 0 (i.m *ᵥ x) := by
  obtain ⟨_,h,hx⟩ := hx
  exact ((price_matrix i).mulVec hx).high (by rwa [zero_add])

private theorem det_rot (A : RM) : (i.mᵀ * A * i.m).det = A.det := by
  rw [Matrix.det_mul_comm, ← mul_assoc, i.orth', one_mul]

private theorem inv_rot (A : RM) : (i.mᵀ * A * i.m)⁻¹ = i.mᵀ * A⁻¹ * i.m := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv i.orth, Matrix.inv_eq_left_inv i.orth', mul_assoc]

private theorem quad_rot (A : RM) (x) :
    quadForm (i.mᵀ * A * i.m) x = quadForm A (i.m *ᵥ x) := by
  unfold quadForm
  rw [inv_rot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

variable {i} (hi : ∀ x, (i.m *ᵥ x) 0 = x 0)
include hi

private theorem time_rot (A : RM) : (i.mᵀ * A * i.m)⁻¹ 0 0 = A⁻¹ 0 0 := by
  let u : K4 := Pi.single 0 1
  have ht : i.mᵀ *ᵥ u = u := by
    rw [Matrix.mulVec_single_one]
    funext j
    have h := hi (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at h
    change i.m 0 j = _ at h ⊢
    simpa only [u, Pi.single_apply, eq_comm (a := (0 : Fin 4))] using h
  have he : i.m *ᵥ u = u := calc
    _ = i.m *ᵥ i.mᵀ *ᵥ u := by rw [ht]
    _ = u := by rw [Matrix.mulVec_mulVec, i.orth', Matrix.one_mulVec]
  have hs (g : RM) : g⁻¹ 0 0 = quadForm g u := by
    rw [quadForm, single_dotProduct, Matrix.mulVec_single_one, one_mul]; rfl
  rw [hs, hs A, quad_rot, he]

private theorem spatial_rot (x : Fin 3 → K) :
    ∃ y : Fin 3 → K, i.m *ᵥ Fin.cons 0 x = Fin.cons 0 y ∧
      (x ≠ 0 → y ≠ 0) ∧ (Low 0 x → Low 0 y) := by
  let y := Fin.tail (i.m *ᵥ Fin.cons 0 x)
  have h := (Fin.cons_self_tail (i.m *ᵥ Fin.cons 0 x)).symm
  rw [hi, Fin.cons_zero] at h
  have h' : i.mᵀ *ᵥ Fin.cons 0 y = Fin.cons 0 x := by
    change i.m *ᵥ _ = Fin.cons 0 y at h
    rw [← h, Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec]
  refine ⟨y, h, ?_, ?_⟩
  · intro hx hy
    have hz : (Fin.cons 0 y : K4) = 0 := by
      funext j
      cases j using Fin.cases
      · rfl
      · rw [Fin.cons_succ, hy]; rfl
    rw [hz, Matrix.mulVec_zero] at h'
    apply hx
    funext j
    rw [← Fin.cons_succ (α := fun _ => K) 0 x j, ← h']; rfl
  · intro hx hy
    have h0 : High 0 (Fin.cons 0 y : K4) := by
      refine high_pi_iff.mpr (Fin.cases ?_ ?_)
      · rw [Fin.cons_zero]; exact .zero
      · intro j; rw [Fin.cons_succ]; exact hy.apply j
    have h1 := rate_rot i.symm h0
    rw [Iso.m_symm, h'] at h1
    apply hx
    exact high_pi_iff.mpr fun j => by
      simpa only [Fin.cons_succ] using h1.apply j.succ

theorem healthy_rot {g : RM} (h : Healthy g) : Healthy (i.mᵀ * g * i.m) where
  symm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      h.symm.eq, mul_assoc]
  price := price_rot i h.price
  inv_price := by rw [inv_rot]; exact price_rot i h.inv_price
  det_neg := by rw [det_rot]; exact h.det_neg
  det_low := by rw [det_rot]; exact h.det_low
  time_neg := by rw [time_rot hi]; exact h.time_neg
  time_low := by rw [time_rot hi]; exact h.time_low
  spatial_pos x hx := by
    obtain ⟨y,he,hne,_⟩ := spatial_rot hi x
    rw [quad_rot, he]
    exact h.spatial_pos y (hne hx)
  spatial_low x hx := by
    obtain ⟨y,he,_,hl⟩ := spatial_rot hi x
    rw [quad_rot, he]
    exact h.spatial_low y (hl hx)

omit hi

theorem nominal_of_healthy {r : Gear} {g : K4 → RM}
    (hb : 0 ≤ r.b) (hg : ∀ x, Healthy (g x)) : Nominal r g where
  symm x := (hg x).symm
  det_neg x := (hg x).det_neg
  det_low x := (hg x).det_low.mono hb
  price x := (hg x).price.mono (neg_nonpos.mpr hb)
  inv_price x := (hg x).inv_price.mono (neg_nonpos.mpr hb)

/-! ## Observer family -/

/-- Family parameters: (time translation, rotation, spectator). -/
abbrev Sky := Fin 3 → K

abbrev wind (z : Sky) := Iso.az (z 0) (z 1)

/-- Slice in parameter space for the original observer. -/
def calm (v : K) : Sky := ![0,0,v]

def base (f : K → K4 → RM) (z : Sky) : K4 → RM := Breeze.base (wind z) (f (z 2))

def stave (f : K → Stave K) (z : Sky) : Stave K := Breeze.stave (wind z) (f (z 2))

def band (f : K → K4 → K) (z : Sky) : K4 → K := f (z 2) ∘ (wind z).pos

def mast (f : K → Mast) (z : Sky) : Mast := Breeze.mast (wind z) (f (z 2))

variable (v : K)

theorem calm_zero : calm v 0 = 0 := rfl
theorem calm_one : calm v 1 = 0 := rfl
theorem calm_two : calm v 2 = v := rfl
theorem wind_calm : wind (calm v) = .ident := Iso.az_zero

theorem base_calm (f) : base f (calm v) = f v := by
  rw [base, calm_two, wind_calm, Breeze.base_ident]
theorem stave_calm (f) : stave f (calm v) = f v := by
  rw [stave, calm_two, wind_calm, Breeze.stave_ident]
theorem band_calm (f) : band f (calm v) = f v := by
  funext x
  rw [band, calm_two, wind_calm, Function.comp_apply, Iso.pos_ident]
theorem mast_calm (f) : mast f (calm v) = f v := by
  rw [mast, calm_two, wind_calm, Breeze.mast_ident]

theorem healthy_base {g : K → K4 → RM} (hg : ∀ v x, Healthy (g v x)) (z) (x) :
    Healthy (base g z x) := by
  refine healthy_rot ?_ (hg _ _)
  intro y
  rw [wind, Iso.m_az, Iso.azMat_mulVec]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
