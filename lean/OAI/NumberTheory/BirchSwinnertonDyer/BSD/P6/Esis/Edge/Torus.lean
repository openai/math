module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Core
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The real torus and torsion labels

Also defines `Frame`, analytic local divisor predicate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open Filter Function MeasureTheory Matrix
open scoped Topology

variable {D t : ℕ}

/-- The real two-torus. We use ordinary volume throughout (including for
`UnitAddCircle`, which works out as probability measure). -/
abbrev Tor := Row UnitAddCircle

scoped instance circle_prob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- Projection of a flat coordinate to the torus. -/
def proj : Row ℝ →+ Tor where
  toFun x i := ↑(x i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem proj_apply (x : Row ℝ) (i) : proj x i = ↑(x i) := rfl

@[fun_prop] theorem continuous_proj : Continuous proj :=
  continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)

theorem proj_surjective : Surjective proj := by
  intro a
  choose x hx using fun i => QuotientAddGroup.mk'_surjective _ (a i)
  exact ⟨x, funext hx⟩

theorem isOpenMap_proj : IsOpenMap proj :=
  IsOpenMap.piMap (f := fun _ : Fin 2 => fun x : ℝ => (x : UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk'_surjective _)

@[simp] theorem proj_cast (n : Row ℤ) : proj (rowCast ℝ n) = 0 := by
  ext i
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨n i, by simp⟩

theorem proj_eq_zero (x : Row ℝ) : proj x = 0 ↔ ∃ n, x = rowCast ℝ n := by
  constructor
  · intro h
    choose n hn using fun i => (AddCircle.coe_eq_zero_iff (x := x i) _).mp (congrFun h i)
    exact ⟨n, funext fun i => by simp [← hn i]⟩
  · rintro ⟨n,rfl⟩
    exact proj_cast n

section
variable [NeZero D]

/-- Marking at identity matrix. -/
def mark (D : ℕ) [NeZero D] : Row (ZMod D) →+ Tor where
  toFun x i := ZMod.toAddCircle (x i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem mark_apply (x : Row (ZMod D)) (i) :
    mark D x i = ZMod.toAddCircle (x i) := rfl

theorem mark_cast (D : ℕ) [NeZero D] (a : Row ℤ) :
    mark D (rowCast (ZMod D) a) = proj (fun i => (a i : ℝ) / D) :=
  funext fun _ => ZMod.toAddCircle_intCast _

theorem mark_injective (D : ℕ) [NeZero D] : Injective (mark D) :=
  fun _ _ h => funext fun i => ZMod.toAddCircle_injective D (congrFun h i)

/-- Marked torsion points in the torus. -/
def spot (M : Label D) : Row (ZMod D) →+ Tor where
  toFun x := mark D (x ᵥ* ↑M)
  map_zero' := by simp
  map_add' _ _ := by simp [add_vecMul]

theorem spot_apply (M : Label D) (x : Row (ZMod D)) :
    spot M x = mark D (x ᵥ* ↑M) := rfl

theorem spot_injective (M : Label D) : Injective (spot M) := by
  intro a b h
  rw [spot_apply, spot_apply] at h
  have h' := mark_injective D h
  simpa [vecMul_vecMul] using congrArg (fun x => x ᵥ* (↑M⁻¹ : Mat (ZMod D))) h'

end

def positions : Fiber t →+ (Fin t → Tor) where
  toFun x i := proj (row x i)
  map_zero' := by
    funext i
    have : row (0 : Fiber t) i = 0 := by ext j; fin_cases j <;> rfl
    rw [this, map_zero]
    rfl
  map_add' _ _ := by ext; simp

theorem positions_apply (x : Fiber t) (i) : positions x i = proj (row x i) := rfl

@[simp] theorem positions_latt (n : FCoord t ℤ) : positions (latt n) = 0 :=
  funext fun i => by simp [positions_apply]

theorem positions_eq_zero (x : Fiber t) : positions x = 0 ↔ ∃ n, x = latt n := by
  constructor
  · intro h
    choose n hn using fun i => (proj_eq_zero _).mp (congrFun h i)
    exact ⟨mkF n, row_ext fun i => by rw [row_latt, row_mkF, hn i]⟩
  · rintro ⟨n,rfl⟩
    exact positions_latt n

theorem row_continuous : Continuous (row : Fiber t → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases j
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd

theorem mkF_continuous : Continuous (mkF : _ → Fiber t) := by
  unfold mkF
  fun_prop

@[fun_prop] theorem continuous_positions :
    Continuous (positions : Fiber t →+ _) :=
  continuous_pi fun i => continuous_proj.comp ((continuous_apply i).comp row_continuous)

theorem positions_surjective : Surjective (positions : Fiber t →+ _) := by
  intro a
  choose x hx using fun i => proj_surjective (a i)
  exact ⟨mkF x, funext fun i => by simp [positions_apply, hx]⟩

theorem isOpenMap_positions : IsOpenMap (positions : Fiber t →+ _) := by
  let e : Fiber t ≃ₜ (Fin t → Row ℝ) :=
    { toFun := row
      invFun := mkF
      left_inv := mkF_row
      right_inv := row_mkF
      continuous_toFun := row_continuous
      continuous_invFun := mkF_continuous }
  exact (IsOpenMap.piMap (f := fun _ : Fin t => proj)
    (fun _ => isOpenMap_proj) (Eventually.of_forall fun _ => proj_surjective)).comp e.isOpenMap

/-- Flat row to complex coordinate. -/
def coord (z : ℂ) : Row ℝ →L[ℝ] ℂ where
  toFun x := x 0 * z + x 1
  map_add' x y := by simp; ring
  map_smul' c x := by simp [Complex.real_smul]; ring
  cont := by fun_prop

theorem coord_apply (z : ℂ) (x : Row ℝ) :
    coord z x = x 0 * z + x 1 := rfl

theorem coord_cast (z : ℂ) (n : Row ℤ) :
    coord z (rowCast ℝ n) = vz n z := by
  simp [coord_apply, vz]

theorem coord_row (z : ℂ) (x : Fiber t) (i) :
    coord z (row x i) = (toHol (z,x)).2 i := rfl

open Complex in
/-- Complex coordinate to flat row. -/
def pair (z : ℂ) : ℂ →L[ℝ] Row ℝ where
  toFun w := ![w.im / z.im, w.re - w.im / z.im * z.re]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  cont := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop

theorem pair_apply (z w : ℂ) :
    pair z w = ![w.im / z.im, w.re - w.im / z.im * z.re] := rfl

theorem pair_coord {z : ℂ} (hz : 0 < z.im) (x) : pair z (coord z x) = x := by
  ext i; fin_cases i <;> simp [coord_apply, pair_apply, hz.ne']

theorem coord_pair {z : ℂ} (hz : 0 < z.im) (w) : coord z (pair z w) = w := by
  apply Complex.ext <;> simp [coord_apply, pair_apply, hz.ne']

open scoped Classical in
def ord (p x : Tor) : ℤ :=
  if x = 0 then -2 else if x = p ∨ x = -p then 1 else 0

theorem ord_eq_zero {p x : Tor} : ord p x = 0 ↔ x ≠ 0 ∧ x ≠ p ∧ x ≠ -p := by
  unfold ord
  split_ifs <;> simp_all
  exact fun h => Or.resolve_left ‹_› h

/-- Local divisor property for a function in flat coordinates.
The factorisation holds even at nonzero points of nonzero order,
and away from zero the order is meant to be given by `ord`. -/
def Frame (p : Tor) (W : ℂ → Tor → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ∀ a : Row ℝ, ∃ g : ℂ × ℂ → ℂ,
    AnalyticAt ℂ g (z,0) ∧ g (z,0) ≠ 0 ∧
    ∀ᶠ y in 𝓝 (z,a), proj y.2 ≠ 0 →
      let v := coord y.1 (y.2-a)
      W y.1 (proj y.2) = g (y.1,v) * v ^ ord p (proj a)

theorem Frame.ne_zero {p W} (h : Frame p W) {z : ℂ} (hz : 0 < z.im) {x : Tor}
    (hx : ord p x = 0) : W z x ≠ 0 := by
  obtain ⟨a,rfl⟩ := proj_surjective x
  obtain ⟨g,_,hg,e⟩ := h z hz a
  have e := e.self_of_nhds (ord_eq_zero.mp hx).1
  simp [hx] at e
  rwa [e]

/-- Value of W at flat point minus p, divided by value at the flat point. -/
def ratio (W : ℂ → Tor → ℂ) (p : Tor) (y : ℂ × Row ℝ) :=
  W y.1 (proj y.2 - p) / W y.1 (proj y.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
