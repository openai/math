module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra

/-!
# Linear operations, vacua and integrals for the lab equations

Supplement to `DetuneTheory` (ADS torus equations). See `Detune.API`.

All contracts here are in `LinearTheory`. A typical use is

* `(divB_linear ν g θ hx).add hf hf'`, for `hx : x ∈ U` and `hf : SmoothT f U` etc.
* `(pairW_linear_left hk).smul hf c` for `hk : SmoothW k`.
* `hh.neg`, `hh.smul c`, `hh.sub hj` for `hh : FitH σ R h`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

/-! ## Field arithmetic -/

section

variable [Request] [Design] [Block] [Loom]
variable {A T : Type} {U V : Set (KV 4)}

theorem PerT.mono {f : TField A} (h : PerT f U) (m : V ⊆ U) :
    PerT f V where
  phase x hx := h.phase x (m hx)
  time θ t x hx := h.time θ t x (m hx)

variable [Reps A T] [Arcs A]

theorem SmoothT.mono {f : TField A} (h : SmoothT f U) (m : V ⊆ U) :
    SmoothT f V where
  toPerT := h.toPerT.mono m
  smooth := h.smooth.mono (Set.prod_mono .rfl m)

namespace SmoothT

theorem const (a : A) : SmoothT (fun _ _ => a) U where
  phase _ _ _ _ _ := rfl
  time _ _ _ _ _ _ := rfl
  smooth := .const a

protected theorem zero [Zero A] : SmoothT (0 : TField A) U :=
  const 0

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup T] [Module ℝ T] [RepsCart A T]
variable {f g : TField A}

protected theorem add (h : SmoothT f U) (k : SmoothT g U) :
    SmoothT (f+g) U where
  phase x hx θ j hj := congrArg₂ (· + ·) (h.phase x hx θ j hj) (k.phase x hx θ j hj)
  time θ t x hx j hj := congrArg₂ (· + ·) (h.time θ t x hx j hj) (k.time θ t x hx j hj)
  smooth := h.smooth.add k.smooth

protected theorem smul (h : SmoothT f U) (c : K) :
    SmoothT (c • f) U where
  phase x hx θ j hj := congrArg (c • ·) (h.phase x hx θ j hj)
  time θ t x hx j hj := congrArg (c • ·) (h.time θ t x hx j hj)
  smooth := (SmoothZ.const c).smul h.smooth

protected theorem neg (h : SmoothT f U) : SmoothT (-f) U := by
  simpa only [neg_one_smul] using h.smul (-1)

protected theorem sub (h : SmoothT f U) (k : SmoothT g U) :
    SmoothT (f-g) U := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end SmoothT

namespace SmoothW

theorem const (a : A) : SmoothW (fun _ _ => a) where
  phase _ _ _ _ := rfl
  time _ _ _ _ _ := rfl
  smooth := .const a

protected theorem zero [Zero A] : SmoothW (0 : WField A) :=
  const 0

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup T] [Module ℝ T] [RepsCart A T]
variable {f g : WField A}

protected theorem add (h : SmoothW f) (k : SmoothW g) :
    SmoothW (f+g) where
  phase x θ j hj := congrArg₂ (· + ·) (h.phase x θ j hj) (k.phase x θ j hj)
  time θ t x j hj := congrArg₂ (· + ·) (h.time θ t x j hj) (k.time θ t x j hj)
  smooth := h.smooth.add k.smooth

protected theorem smul (h : SmoothW f) (c : K) :
    SmoothW (c • f) where
  phase x θ j hj := congrArg (c • ·) (h.phase x θ j hj)
  time θ t x j hj := congrArg (c • ·) (h.time θ t x j hj)
  smooth := (SmoothZ.const c).smul h.smooth

protected theorem neg (h : SmoothW f) : SmoothW (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

protected theorem sub (h : SmoothW f) (k : SmoothW g) :
    SmoothW (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end SmoothW

namespace SignalW

variable {f g : WallTen}

protected theorem zero : SignalW 0 where
  toSmoothW := .zero
  atf _ _ := by simp
  odd _ _ _ := by simp
  deck _ _ _ := rfl
  invt _ _ _ := rfl

protected theorem add (h : SignalW f) (k : SignalW g) : SignalW (f+g) where
  toSmoothW := h.toSmoothW.add k.toSmoothW
  atf θ x := by
    simp only [Pi.add_apply]
    obtain ⟨a,b,c⟩ := h.atf θ x
    obtain ⟨e,l,m⟩ := k.atf θ x
    exact ⟨a.add e, by rw [Matrix.add_mulVec, b, l, add_zero],
      by rw [Matrix.trace_add, c, m, add_zero]⟩
  odd θ t v := by simp only [Pi.add_apply, h.odd θ t v, k.odd θ t v, neg_add]
  deck θ t v := congrArg₂ (· + ·) (h.deck θ t v) (k.deck θ t v)
  invt θ t v := congrArg₂ (· + ·) (h.invt θ t v) (k.invt θ t v)

protected theorem smul (h : SignalW f) (c : K) : SignalW (c • f) where
  toSmoothW := h.toSmoothW.smul c
  atf θ x := by
    simp only [Pi.smul_apply]
    obtain ⟨a,b,d⟩ := h.atf θ x
    exact ⟨a.smul c, by rw [Matrix.smul_mulVec, b, smul_zero],
      by rw [Matrix.trace_smul, d, smul_zero]⟩
  odd θ t v := by simp only [Pi.smul_apply, h.odd θ t v, smul_neg]
  deck θ t v := congrArg (c • ·) (h.deck θ t v)
  invt θ t v := congrArg (c • ·) (h.invt θ t v)

protected theorem neg (h : SignalW f) : SignalW (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

protected theorem sub (h : SignalW f) (k : SignalW g) : SignalW (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end SignalW

namespace Output

variable {R : K} {f g : LabTen}

protected theorem zero : Output R 0 where
  toSmoothT := .zero
  symm _ _ _ := by simp
  deck _ _ _ _ := rfl
  invt _ _ _ _ := by simp

protected theorem add (h : Output R f) (k : Output R g) : Output R (f+g) where
  toSmoothT := h.toSmoothT.add k.toSmoothT
  symm θ x hx := (h.symm θ x hx).add (k.symm θ x hx)
  deck θ t x hx := congrArg₂ (· + ·) (h.deck θ t x hx) (k.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.add_apply, h.invt θ t x hx, k.invt θ t x hx, mul_add, add_mul]

protected theorem smul (h : Output R f) (c : K) : Output R (c • f) where
  toSmoothT := h.toSmoothT.smul c
  symm θ x hx := (h.symm θ x hx).smul c
  deck θ t x hx := congrArg (c • ·) (h.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.smul_apply, h.invt θ t x hx, mul_smul_comm, smul_mul_assoc]

protected theorem neg (h : Output R f) : Output R (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

protected theorem sub (h : Output R f) (k : Output R g) : Output R (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end Output
end
/-! ## Linearity on a subspace -/

section
variable [Zoom] {A B : Type}
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

structure LinearHere (P : A → Prop) (L : A → B) : Prop where
  contains_zero : P 0
  contains_neg {x} : P x → P (-x)
  add {x y} : P x → P y → L (x+y) = L x + L y
  smul {x} : P x → ∀ c : K, L (c • x) = c • L x

namespace LinearHere

variable {P : A → Prop} {L : A → B}

theorem zero (h : LinearHere P L) : L 0 = 0 := by
  simpa only [zero_smul] using h.smul h.contains_zero 0

theorem neg (h : LinearHere P L) {x : A} (hx : P x) :
    L (-x) = -L x := by
  simpa only [neg_one_smul] using h.smul hx (-1)

theorem sub (h : LinearHere P L) {x y : A} (hx : P x) (hy : P y) :
    L (x-y) = L x - L y := by
  rw [sub_eq_add_neg, h.add hx (h.contains_neg hy), h.neg hy, sub_eq_add_neg]

end LinearHere
end

section
variable [Request] [Design] [Block] [Loom]

/-- Lab components to inertial coframe. -/
def pushT (σ : Speed) (g : LabTen) : LabTen :=
  fun θ x => ((co σ x)⁻¹)ᵀ * g θ x * (co σ x)⁻¹

end

/-! ## Contracts -/

local macro "∀ˡ" ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ [Request] [Design] [Block] [Loom] $bs:bracketedBinder*, $t)

set_option genSizeOf false in
set_option genInjectivity false in
class LinearTheory : Prop where

  -- Fields

  sub_field : ∀ˡ {σ R g g'}, FitG σ R g → FitG σ R g' → FitH σ R (g-g')

  add_var : ∀ˡ {σ R g h}, FitG σ R g → FitH σ R h →
    (∀ θ x, x ∈ shell R 1 → ((g+h) θ x).det ≠ 0) → timelike R (g+h) →
    FitG σ R (g+h)

  var_add : ∀ˡ {σ R h j}, FitH σ R h → FitH σ R j → FitH σ R (h+j)

  var_smul : ∀ˡ {σ R h}, FitH σ R h → ∀ c : K, FitH σ R (c • h)

  clean_zero : ∀ˡ (ν g), CleanVar ν g 0

  clean_add : ∀ˡ {ν g h j},
    SmoothT h (shell 1 1) → SmoothT j (shell 1 1) →
    CleanVar ν g h → CleanVar ν g j → CleanVar ν g (h+j)

  clean_smul : ∀ˡ {ν g h}, SmoothT h (shell 1 1) →
    CleanVar ν g h → ∀ c : K, CleanVar ν g (c • h)

  -- Operators

  coef_linear : ∀ˡ (n),
    LinearHere (fun h => SmoothT h (shell 1 1)) (coef n)

  dDrive_add : ∀ˡ (σ h j),
    dDrive σ (h+j) = dDrive σ h + dDrive σ j

  dDrive_smul : ∀ˡ (σ h) (c : K), dDrive σ (c • h) = c • dDrive σ h

  dmom_linear : ∀ˡ (σ g),
    LinearHere (fun h => SmoothT h (shell 1 1)) (dmom σ g)

  divB_linear : ∀ˡ (ν g θ) {U x}, x ∈ U →
    LinearHere (fun h => SmoothT h U) (fun h => divB ν g h θ x)

  linMomIn_linear : ∀ˡ (ν g θ) {U x}, x ∈ U → kZ x ≠ 0 →
    LinearHere (fun h => SmoothT h U) (fun h => linMomIn ν g h θ x)

  linRes_linear : ∀ˡ {σ R g}, FitG σ R g →
    ∀ θ, ∀ {x}, x ∈ shell R 1 →
      LinearHere (fun h => SmoothT h (shell R 1)) (fun h => linRes σ.ν g h θ x)

  wAxle_smul : ∀ˡ {h}, SmoothW h → ∀ (c : K) b,
    wAxle b (c • h) = c • wAxle b h

  wAxle_smul_left : ∀ˡ {h}, SmoothW h → ∀ (c : K) b,
    wAxle (c • b) h = c • wAxle b h

  coef_invt : ∀ˡ {R : K} {g}, 0 ≤ R → R < 1 → SmoothT g (shell R 1) →
    InvtT g (shell R 1) → ∀ n, InvtW (coef n g)

  -- Background

  bg_fit : ∀ˡ {σ : Speed} {R : K}, 0 < 1 + σ.d0 → 0 ≤ R → R < 1 →
    FitG σ R (bgT σ)
  bg_clean : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 → Clean σ.ν (bgT σ)
  bg_res : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 → ∀ θ x, x ∈ shell 0 1 →
    res σ.ν (bgT σ) θ x = 0
  bg_drive : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 → drive σ (bgT σ) = 0
  bg_mom : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 → mom σ (bgT σ) = 0

  bg_radial : ∀ˡ (σ : Speed) {u : K}, 0 < u → radial (bgT σ) u

  -- Coframe

  push_pull : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 → ∀ g, pushT σ (pullT σ g) = g
  pull_push : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 → ∀ g, pullT σ (pushT σ g) = g

  pull_var : ∀ˡ {σ : Speed} {R h}, 0 < 1 + σ.d0 →
    FitH 0 R h → FitH σ R (pullT σ h)
  push_var : ∀ˡ {σ : Speed} {R h}, FitH σ R h → FitH 0 R (pushT σ h)

  pull_radial : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 →
    ∀ h u, radialVar (pullT σ h) u ↔ radialVar h u

  pull_dDrive : ∀ˡ {σ : Speed}, 0 < 1 + σ.d0 →
    ∀ h, dDrive σ (pullT σ h) = dDrive 0 h

  pull_dmom : ∀ˡ {σ : Speed} {h}, 0 < 1 + σ.d0 → SmoothT h (shell 1 1) →
    dmom σ (bgT σ) (pullT σ h) = dmom 0 (bgT 0) h

  -- Integrals

  pairW_linear_left : ∀ˡ {k}, SmoothW k → LinearHere SmoothW (pairW · k)
  pairW_comm : ∀ˡ (h k), pairW h k = pairW k h

  pairW_price : ∀ˡ {h k} {a b : ℝ}, SmoothW h → SmoothW k →
    (∀ θ p, Price a (h θ p)) → (∀ θ p, Price b (k θ p)) →
    Price (a+b) (pairW h k)

  bulk_congr : ∀ˡ {R r : K} {f g}, 0 ≤ R → R ≤ r →
    (∀ θ, Set.EqOn (f θ) (g θ) (shell R r)) → bulk R r f = bulk R r g

  bulk_linear : ∀ˡ {R r : K}, 0 ≤ R → R ≤ r →
    LinearHere (fun f => LiftsOn (Function.uncurry f) (Set.univ ×ˢ shell R r)) (bulk R r)

  bulk_split : ∀ˡ {R r s : K} {f}, 0 ≤ R → R ≤ s → s ≤ r →
    LiftsOn (Function.uncurry f) (Set.univ ×ˢ shell R r) →
    bulk R r f = bulk R s f + bulk s r f

  bulk_price : ∀ˡ {R r : K} {f} {a : ℝ}, 0 ≤ R → R ≤ r → r ≤ 1 →
    LiftsOn (Function.uncurry f) (Set.univ ×ˢ shell R r) →
    (∀ θ x, x ∈ shell R r → Price a (f θ x)) → Price a (bulk R r f)

  skin_congr : ∀ˡ {r : K} {f g}, 0 ≤ r →
    (∀ θ, Set.EqOn (f θ) (g θ) (shell r r)) → skin r f = skin r g
  skin_linear : ∀ˡ {r : K}, 0 ≤ r →
    LinearHere (fun f => LiftsOn (Function.uncurry f) (Set.univ ×ˢ shell r r)) (skin r)

  phasePair_linear_left : ∀ˡ {R : K} {f}, 0 ≤ R → R ≤ 1 → SmoothT f (shell R 1) →
    ∀ b, LinearHere (fun g => SmoothT g (shell R 1)) (fun g => phasePair R g f b)
  phasePair_linear_right : ∀ˡ {R : K} {g}, 0 ≤ R → R ≤ 1 → SmoothT g (shell R 1) →
    ∀ b, LinearHere (fun f => SmoothT f (shell R 1)) (fun f => phasePair R g f b)
  phasePair_rim : ∀ˡ {R r s : K} {f f' g : LabTen} {b},
    0 ≤ R → R ≤ r → r ≤ s → s ≤ 1 →
    SmoothT f (shell R 1) → SmoothT f' (shell r 1) → SmoothT g (shell R 1) →
    (∀ θ, Set.EqOn (f θ) (f' θ) (shell s 1)) →
    (∀ θ, Set.EqOn (dPhase b g θ) 0 (shell R s)) →
    phasePair R g f b = phasePair r g f' b

export LinearTheory
  (clean_zero clean_add clean_smul coef_linear dDrive_add dDrive_smul dmom_linear
   divB_linear linMomIn_linear linRes_linear bg_fit bg_clean bg_res bg_drive bg_mom
   bg_radial push_pull pull_push pull_var push_var pull_radial pull_dDrive pull_dmom
   pairW_linear_left pairW_comm pairW_price bulk_congr bulk_linear bulk_split bulk_price
   skin_congr skin_linear phasePair_linear_left phasePair_linear_right phasePair_rim
   wAxle_smul wAxle_smul_left coef_invt)

/-! ## Derived rules -/

variable [Request] [Design] [Block] [Loom] [LinearTheory]

section
variable {σ : Speed} {R : K} {g g' h j : LabTen}

protected theorem FitG.sub (a : FitG σ R g) (b : FitG σ R g') :
    FitH σ R (g-g') :=
  LinearTheory.sub_field a b

theorem FitG.add_var (a : FitG σ R g) (b : FitH σ R h)
    (det : ∀ θ x, x ∈ shell R 1 → ((g+h) θ x).det ≠ 0)
    (time : Lab.timelike R (g+h)) :
    FitG σ R (g+h) :=
  LinearTheory.add_var a b det time

namespace FitH

protected theorem zero (p : 0 < 1 + σ.d0) (l : 0 ≤ R) (u : R < 1) :
    FitH σ R 0 := by
  have h := bg_fit p l u
  simpa only [sub_self] using h.sub h

protected theorem add (a : FitH σ R h) (b : FitH σ R j) :
    FitH σ R (h+j) :=
  LinearTheory.var_add a b

protected theorem smul (a : FitH σ R h) (c : K) :
    FitH σ R (c • h) :=
  LinearTheory.var_smul a c

protected theorem neg (a : FitH σ R h) : FitH σ R (-h) := by
  simpa only [neg_one_smul] using a.smul (-1)

protected theorem sub (a : FitH σ R h) (b : FitH σ R j) :
    FitH σ R (h-j) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

end FitH

omit [LinearTheory] in
theorem FitH.wall_smooth (a : FitH σ R h) : SmoothT h (shell 1 1) :=
  a.toSmoothT.mono fun _ hx => ⟨a.radii.2.le.trans hx.1, hx.2⟩

namespace CleanVar

protected theorem add (a : CleanVar σ.ν g h) (b : CleanVar σ.ν g j)
    (i : FitH σ R h) (k : FitH σ R j) :
    CleanVar σ.ν g (h+j) :=
  clean_add i.wall_smooth k.wall_smooth a b

protected theorem smul (a : CleanVar σ.ν g h) (i : FitH σ R h) (c : K) :
    CleanVar σ.ν g (c • h) :=
  clean_smul i.wall_smooth a c

protected theorem neg (a : CleanVar σ.ν g h) (i : FitH σ R h) :
    CleanVar σ.ν g (-h) := by
  simpa only [neg_one_smul] using a.smul i (-1)

protected theorem sub (a : CleanVar σ.ν g h) (b : CleanVar σ.ν g j)
    (i : FitH σ R h) (k : FitH σ R j) :
    CleanVar σ.ν g (h-j) := by
  rw [sub_eq_add_neg]
  exact a.add (b.neg k) i k.neg

end CleanVar
end

theorem dDrive_zero (σ) : dDrive σ 0 = 0 := by
  simpa only [zero_smul] using dDrive_smul σ 0 0

theorem dDrive_neg (σ h) : dDrive σ (-h) = -dDrive σ h := by
  simpa only [neg_one_smul] using dDrive_smul σ h (-1)

theorem dDrive_sub (σ h j) :
    dDrive σ (h-j) = dDrive σ h - dDrive σ j := by
  rw [sub_eq_add_neg, dDrive_add, dDrive_neg, sub_eq_add_neg]

theorem drive_sub (σ g g') :
    drive σ g - drive σ g' = dDrive σ (g-g') := by
  rw [dDrive_sub]
  funext θ x
  simp only [drive, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem drive_add_var (σ g h) :
    drive σ (g+h) = drive σ g + dDrive σ h := by
  rw [add_comm (drive σ _), ← sub_eq_iff_eq_add, drive_sub, add_sub_cancel_left]

theorem pairW_linear_right {h} (a : SmoothW h) :
    LinearHere SmoothW (pairW h) := by
  rw [show pairW h = (pairW · h) from funext (pairW_comm h)]
  exact pairW_linear_left a

theorem bulk_restrict_left {R r s : K} {f : TField K} (l : 0 ≤ R) (m : R ≤ s) (u : s ≤ r)
    (h : LiftsOn (Function.uncurry f) (Set.univ ×ˢ shell R r))
    (z : ∀ θ, Set.EqOn (f θ) 0 (shell R s)) : bulk R r f = bulk s r f := by
  rw [bulk_split l m u h, bulk_congr (g := 0) l m z, (bulk_linear l m).zero, zero_add]

theorem bulk_restrict_right {R r s : K} {f : TField K} (l : 0 ≤ R) (m : R ≤ s) (u : s ≤ r)
    (h : LiftsOn (Function.uncurry f) (Set.univ ×ˢ shell R r))
    (z : ∀ θ, Set.EqOn (f θ) 0 (shell s r)) : bulk R r f = bulk R s f := by
  have ls := l.trans m
  rw [bulk_split l m u h, bulk_congr (g := 0) ls u z, (bulk_linear ls u).zero, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
