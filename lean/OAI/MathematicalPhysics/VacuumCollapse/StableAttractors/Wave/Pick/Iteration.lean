module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Compare

/-!
# Picard iteration for the quasilinear equation

We use two nested contractions:

* The inner one freezes the principal coefficients and solves
  a semilinear problem, at full regularity.
* The outer one seeks a solution of the quasilinear problem,
  contracting one level lower. It uses the more regular solution
  produced in the inner step.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Set
open scoped Accelerate FastAdditive

variable {ι : Type} [Fintype ι]
variable {m : ℕ} {M r δ H : ℝ} {B : Box ι m M r}

/-- Problem data and external forcing with high bound H. -/
structure Box.Input (B : Box ι m M r) (H : ℝ) (d : Y ι) (f : ℝ → Y ι) : Prop where
  data : YHas (m+1) d
  init : ynorm (m+1) d ≤ H
  force : YBound (m+1) B.I.set f H
  fst : ∀ t, (f t).1 = 0

private lemma compat {p y z f : ℝ → Y ι} (eq : B.PDE p z (B.cut δ y + f))
    (hf : ∀ t, (f t).1 = 0) : Kin B.I z := by
  refine eq.kin (fun t => ?_)
  simp [Box.cut, Box.Ncut, Box.N, lift, hf]

private lemma center_cut (B : Box ι m M r) (hδ : 0 < δ) : B.cut δ B.c = B.low B.c :=
  funext fun _ => cut_eq hδ (by simpa using hδ.le)

variable (ι) (h : Regime m M r)
include h

/-- Semilinear iteration for any given admissible p.
Independent of how well the center solves.
-/
private lemma semi (rad : Radius ι m M r δ) (hH : 0 < H) :
    ∃ R > 0, ∀ {B : Box ι m M r} {d f p}, B.Input H d f → B.Admissible p →
      ∃ y, YBound (m+1) B.I.set y R ∧ B.PDE p y (B.cut δ y + f) ∧ y B.I.t₀ = d := by
  have s := Nat.le_succ m
  have hm := h.level
  have hM := h.pos

  -- First choose an envelope using linear growth.
  obtain ⟨G, g, grow⟩ := cut_growth h rad s le_rfl
  obtain ⟨K, k, C, c, en⟩ := frozen_energy ι h s le_rfl g
  let A := 2 * (C * (H + M*(G+H)))
  let R := A * Real.exp (K*M)
  have a : 0 < A := by unfold A; positivity
  have pos : 0 < R := mul_pos a (Real.exp_pos _)

  -- Now choose a different weight for contraction.
  obtain ⟨L, l, lip⟩ := cut_lip h rad s le_rfl pos.le
  obtain ⟨K', -, C', -, en'⟩ := frozen_energy ι h s le_rfl l

  refine ⟨R, pos, ?_⟩
  intro B d f p inp hp
  let Step (y z) :=
    YBound (m+1) B.I.set y R ∧ YPath (m+1) B.I.set z ∧
    B.PDE p z (B.cut δ y + f) ∧ z B.I.t₀ = d

  refine (fixed (n := m+1) (I := B.I) (K₀ := K)
    (by omega) YPath.zero a.le K' Step ?_ ?_).elim ?_
  · -- Self-map. The nonlinear contribution fits by linear growth.
    intro y py ey _
    rw [sub_zero] at ey
    have cut := cut_path h rad s le_rfl py
    have src := cut.add inp.force.path
    obtain ⟨z, pz, ez, iz⟩ := linear h hp inp.data src
    refine ⟨z, pz, ?_, compat ez inp.fst, ⟨py, ey.uniform k.le B.len⟩, pz, ez, iz⟩
    rw [sub_zero]
    refine (en (D := H) hp pz src ez (by rw [iz]; exact inp.init) (add_nonneg g.le hH.le) a.le
      (fun t ht => ?_)).mono ?_
    · refine ((cut.has _ ht).ynorm_add_le (inp.force.path.has _ ht)).trans ?_
      refine (add_le_add (grow B ht (py.has _ ht)) (inp.force.le t ht)).trans ?_
      rw [mul_add G 1, mul_one, add_right_comm G]
      gcongr
      exact le_add_of_nonneg_of_le (ynorm_nonneg ..) (ey t ht)
    · calc
        _ ≤ C * (H + M*(G+H)) + A/2 := by have := B.len; gcongr
        _ = A := by unfold A; ring
  · -- Contraction. Evolutions at the same p, same data.
    rintro y z y' z' ⟨⟨py, b⟩, pz, ez, iz⟩ ⟨⟨py', b'⟩, pz', ez', iz'⟩ e he
    have eq := Box.PDE.sub (by omega) ez ez' pz pz'
    rw [add_sub_add_right_eq_sub] at eq
    have pf := (cut_path h rad s le_rfl py).sub (cut_path h rad s le_rfl py')
    refine (en' hp (pz.sub pz') pf eq (D := 0) (by simp [iz, iz']) (le_refl 0) he.nonneg
      (fun t ht => ?_)).mono (by simp)
    rw [zero_add]
    exact (lip B ht (py.has _ ht) (py'.has _ ht) (fun _ => b t ht) (fun _ => b' t ht)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (ynorm_nonneg ..) (he t ht)) l.le)
  · -- At the fixed point, the output z solves.
    rintro y ⟨z, eq, bz, -, pz, ez, iz⟩
    rw [sub_zero] at bz
    refine ⟨z, ⟨pz, bz.uniform k.le B.len⟩, ez.congr (fun _ _ => rfl) ?_, iz⟩
    intro t ht
    rw [Pi.add_apply, Pi.add_apply, Box.cut, Box.cut, eq ht]

/-- If center solves, recover the next level with bounds. -/
lemma upgrade :
    ∃ R > 0, ∀ {B : Box ι m M r} {f}, B.Input M (B.c B.I.t₀) f →
      B.PDE B.c B.c (B.low B.c + f) → YBound (m+1) B.I.set B.c R := by
  obtain ⟨δ, rad⟩ := radius ι h
  obtain ⟨R, pos, step⟩ := semi ι h rad h.pos
  obtain ⟨K, -, C, -, cmp⟩ := cut_compare ι h rad pos.le
  refine ⟨R, pos, ?_⟩
  intro B f inp eq

  -- Solve at high regularity, identify with center by the low comparison.
  have hc := center_ok B h
  obtain ⟨z, bz, ez, iz⟩ := step inp hc
  rw [← center_cut B rad.pos] at eq
  have est := cmp hc hc B.center.path bz eq ez (D := 0) (by simp [iz])
    YBound.diff_self (e := 0) (fun _ _ => by simp)
  refine bz.congr ?_
  intro t ht
  have data := (B.center.path.sub (bz.path.lower (Nat.le_succ _))).has t ht
  exact sub_eq_zero.mp (data.ynorm_eq_zero.mp
    (le_antisymm (by simpa using est t ht) (ynorm_nonneg ..)))

/-- Outer iteration. If center is an accurate enough approximate solution,
solve the full equation.

Keep track of dependencies: error tolerance depends only on box parameters,
not the high norm bound H for forcing and data.
-/
lemma solve :
    ∃ ε > 0, ∀ H > (0 : ℝ), ∃ R > 0, ∀ {B : Box ι m M r} {d f g},
      B.Input H d f → YBound (m+1) B.I.set B.c M →
      B.PDE B.c B.c (B.low B.c + g) →
      ∀ {D F : ℝ}, ynorm m (d - B.c B.I.t₀) ≤ D →
      YBound m B.I.set (f-g) F →
      D + B.I.len * F ≤ ε →
      ∃ y, YBound (m+1) B.I.set y R ∧ B.PDE y y (B.low y + f) ∧
        B.Admissible y ∧ y B.I.t₀ = d := by
  obtain ⟨δ, rad⟩ := radius ι h
  -- Choose tolerance using comparison with center (bound M).
  obtain ⟨K, k, C, c, cmp⟩ := cut_compare ι h rad h.pos.le
  let A := δ / Real.exp (K*M)
  have a : 0 < A := div_pos rad.pos (Real.exp_pos _)
  refine ⟨(A/2)/C, by positivity, fun H hH => ?_⟩

  -- Given H, choose contraction weight from semilinear output bound R.
  obtain ⟨R, pos, step⟩ := semi ι h rad hH
  obtain ⟨K', -, C', -, cmp'⟩ := cut_compare ι h rad pos.le
  refine ⟨R, pos, ?_⟩
  intro B d f g inp bc eq D F hd bf small
  have hc := center_ok B h
  rw [← center_cut B rad.pos] at eq

  -- This envelope guarantees staying in the tube.
  have small_env {y : ℝ → Y ι} (b : Env m B.I K A (y-B.c)) t (ht : t ∈ B.I.set) :
      ynorm m (y t - B.c t) ≤ δ := by
    simpa [A, (Real.exp_pos _).ne'] using b.uniform k.le B.len _ ht
  have adm {y} (py : YPath m B.I.set y) (b : Env m B.I K A (y-B.c))
      (kin : Kin B.I y ∨ y = B.c) : B.Admissible y := by
    rcases kin with kin | rfl
    · exact ⟨py, fun t ht => rad.safe _ ht (py.has t ht)
        ((small_env b _ ht).trans (by linarith only [rad.pos])), .inl kin⟩
    · exact hc

  let Step (p y) :=
    B.Admissible p ∧ YBound (m+1) B.I.set y R ∧ B.PDE p y (B.cut δ y + f) ∧ y B.I.t₀ = d
  have s := Nat.le_succ m
  refine (fixed (K₀ := K) (by have := h.level; omega) B.center.path a.le K' Step ?_ ?_).elim ?_
  · -- Self-map: compare with center.
    intro p pp bp kin
    have hp := adm pp bp kin
    obtain ⟨y, b, ey, iy⟩ := step inp hp
    have py := b.path.lower s
    refine ⟨y, py, ?_, compat ey inp.fst, hp, b, ey, iy⟩
    refine (cmp hp hc py bc ey eq (D := D) (by rwa [iy]) bf bp).mono ?_
    have e := (le_div_iff₀' c).mp small
    linarith only [e]
  · -- Contraction: compare solutions with different p but same forcing.
    rintro p y q z ⟨hp, b, ey, iy⟩ ⟨hq, bz, ez, iz⟩ e bp
    simpa using cmp' hp hq (b.path.lower s) bz ey ez (D := 0) (by simp [iy, iz])
      YBound.diff_self bp
  · -- At the fixed point we are free of cutoff.
    rintro p ⟨y, same, e, -, b, ey, iy⟩
    refine ⟨y, b, ey.congr same.symm ?_,
      adm (b.path.lower s) e (.inl (compat ey inp.fst)), iy⟩
    intro t ht
    rw [Pi.add_apply, Pi.add_apply, Box.low, Box.cut, cut_eq rad.pos (small_env e t ht)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
