module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim

/-!
# Algebra for echo solver fields

Arithmetic for `ReadyG`, `Metric`, etc. In particular this gives the affine
structure on metrics near the background (vary them linearly, requiring
only that positivity of price is maintained). We also have a change of
coframe so that our spaces of variations are identified when varying
the speed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

section

variable {s : Strip} {σ : Speed} {g g' h j : LabTen}

theorem ReadyG.smoothTube (hg : ReadyG s σ g) : SmoothT g kTube :=
  Trim.shell_full ▸ hg.toSmoothT

theorem ReadyH.smoothTube (hh : ReadyH s σ h) : SmoothT h kTube :=
  Trim.shell_full ▸ hh.toSmoothT

namespace ReadyF

protected theorem zero : ReadyF 0 where
  symm _ _ _ := by simp
  deck _ _ _ _ := rfl
  invt _ _ _ _ := by simp

protected theorem add (hh : ReadyF h) (hj : ReadyF j) : ReadyF (h+j) where
  symm θ x hx := (hh.symm θ x hx).add (hj.symm θ x hx)
  deck θ t x hx := congrArg₂ (· + ·) (hh.deck θ t x hx) (hj.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.add_apply, hh.invt θ t x hx, hj.invt θ t x hx, mul_add, add_mul]

protected theorem smul (hh : ReadyF h) (a : K) : ReadyF (a • h) where
  symm θ x hx := (hh.symm θ x hx).smul a
  deck θ t x hx := congrArg (a • ·) (hh.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.smul_apply, hh.invt θ t x hx, mul_smul_comm, smul_mul_assoc]

protected theorem neg (hh : ReadyF h) : ReadyF (-h) := by
  simpa only [neg_one_smul] using hh.smul (-1)

protected theorem sub (hh : ReadyF h) (hj : ReadyF j) : ReadyF (h-j) := by
  rw [sub_eq_add_neg]
  exact hh.add hj.neg

theorem of_output (hh : Output 0 h) : ReadyF h where
  symm := Trim.shell_full ▸ hh.symm
  deck := Trim.shell_full ▸ hh.deck
  invt := Trim.shell_full ▸ hh.invt

end ReadyF

variable [LinearTheory]

namespace ReadyH

protected theorem zero (hσ : 0 < 1 + σ.d0) : ReadyH s σ 0 where
  toFitH := .zero hσ le_rfl zero_lt_one
  radialCollar _ _ _ _ := Matrix.zero_mulVec _

protected theorem add (hh : ReadyH s σ h) (hj : ReadyH s σ j) :
    ReadyH s σ (h+j) where
  toFitH := hh.toFitH.add hj.toFitH
  radialCollar θ x hx hc := by
    rw [FG.RadialVar, Pi.add_apply, Pi.add_apply, Matrix.add_mulVec,
        hh.radialCollar θ x hx hc, hj.radialCollar θ x hx hc, add_zero]

protected theorem smul (hh : ReadyH s σ h) (a : K) : ReadyH s σ (a • h) where
  toFitH := hh.toFitH.smul _
  radialCollar θ x hx hc := by
    rw [FG.RadialVar, Pi.smul_apply, Pi.smul_apply, Matrix.smul_mulVec,
        hh.radialCollar θ x hx hc, smul_zero]

protected theorem neg (hh : ReadyH s σ h) : ReadyH s σ (-h) := by
  simpa only [neg_one_smul] using hh.smul (-1)

protected theorem sub (hh : ReadyH s σ h) (hj : ReadyH s σ j) :
    ReadyH s σ (h-j) := by
  rw [sub_eq_add_neg]
  exact hh.add hj.neg

end ReadyH

protected theorem ReadyG.sub (hg : ReadyG s σ g) (hg' : ReadyG s σ g') :
    ReadyH s σ (g-g') where
  toFitH := hg.toFitG.sub hg'.toFitG
  radialCollar θ x hx hc := by
    rw [FG.RadialVar, Pi.sub_apply, ← sub_sub_sub_cancel_right (g θ) (g' θ) (FG.base K),
      Pi.sub_apply, Matrix.sub_mulVec, hg.radialCollar θ x hx hc,
      hg'.radialCollar θ x hx hc, sub_self]

protected theorem ReadyG.add (hg : ReadyG s σ g) (hh : ReadyH s σ h)
    (hd : ∀ θ x, x ∈ kTube → ((g + h) θ x).det ≠ 0) : ReadyG s σ (g+h) where
  toFitG := hg.toFitG.add_var hh.toFitH (Trim.shell_full.symm ▸ hd)
    (fun hr => (lt_irrefl _ hr).elim)
  radialCollar θ x hx hc := by
    rw [FG.Radial, FG.RadialVar, Pi.add_apply, add_sub_right_comm, Pi.add_apply,
        Matrix.add_mulVec, hg.radialCollar θ x hx hc, hh.radialCollar θ x hx hc, add_zero]

theorem ReadyG.bg (hσ : 0 < 1 + σ.d0) : ReadyG s σ (bgT σ) where
  toFitG := bg_fit hσ le_rfl zero_lt_one
  radialCollar θ x hx _ := by
    rw [← Trim.shell_full] at hx
    rcases hx.1.eq_or_lt with h|h
    · have hx0 : space x = 0 := by
        rw [← KSph.krad_smul_toSph (space x), ← h, zero_smul]
      have hv : algebraMap K K ∘ Collar.put 0 (Collar.tail x) = 0 := by
        change Collar.tail x = 0 at hx0
        funext i
        cases i using Fin.cases <;>
          simp only [Function.comp_apply, hx0, Collar.put_zero, Collar.put_succ,
            Pi.zero_apply, map_zero]
      rw [FG.Radial, FG.RadialVar, hv, Matrix.mulVec_zero]
    · exact bg_radial σ h θ x ⟨le_rfl,hx.2⟩

private theorem pull_radial_at (hσ : 0 < 1 + σ.d0) {x} (hx : x ∈ kTube) (θ) :
    FG.RadialVar (pullT σ h θ) x ↔ FG.RadialVar (h θ) x := by
  classical
  rw [← Trim.shell_full] at hx
  let f : LabTen := fun _ y => if y = x then h θ y else 0
  constructor
  · intro hb
    have ha : radialVar (pullT σ f) 0 := by
      intro η y _
      by_cases he : y = x
      · subst y
        simpa only [FG.RadialVar, pullT, f, ite_eq_left rfl] using hb
      · simp only [FG.RadialVar, pullT, f, ite_eq_right he, mul_zero, zero_mul, Matrix.zero_mulVec]
    simpa only [FG.RadialVar, f, ite_eq_left rfl] using (pull_radial hσ f 0).mp ha θ x hx
  · intro hb
    have ha : radialVar f 0 := by
      intro η y _
      by_cases he : y = x
      · subst y
        simpa only [FG.RadialVar, f, ite_eq_left rfl] using hb
      · simp only [FG.RadialVar, f, ite_eq_right he, Matrix.zero_mulVec]
    simpa only [FG.RadialVar, pullT, f, ite_eq_left rfl] using (pull_radial hσ f 0).mpr ha θ x hx

theorem ReadyH.pull (hh : ReadyH s 0 h) (hσ : 0 < 1 + σ.d0) :
    ReadyH s σ (pullT σ h) where
  toFitH := pull_var hσ hh.toFitH
  radialCollar θ x hx hc := (pull_radial_at hσ hx θ).mpr (hh.radialCollar θ x hx hc)

theorem ReadyH.push (hh : ReadyH s σ h) : ReadyH s 0 (pushT σ h) where
  toFitH := push_var hh.toFitH
  radialCollar θ x hx hc := by
    rw [← pull_radial_at hh.pos hx, pull_push hh.pos]
    exact hh.radialCollar θ x hx hc

end

/-! ## Price perturbation -/

omit [Block] [Loom] in
theorem echo_sites : 1 ≤ Jj :=
  Nat.one_le_cast.mpr (c_pos (by decide))

omit [Block] [Loom] in
theorem echo_floor : 10 ≤ 10 * Jj :=
  le_mul_of_one_le_right (by norm_num) echo_sites

omit [Block] [Loom] in
theorem echo_cost {k} (hk : 10 * Jj ≤ k) : 0 < k :=
  lt_of_lt_of_le (by norm_num) (echo_floor.trans hk)

namespace Plan

variable {P : Plan} {k w : ℝ} {σ : Speed} {g h : LabTen}

theorem Valid.toll_pos (hp : P.Valid k) : 0 < toll k :=
  mul_pos (by positivity) (echo_cost hp.lower)

theorem Run.high (hr : P.Run k σ) : High 0 σ :=
  hr.speed.high (mul_pos (by norm_num) hr.valid.toll_pos)

theorem Run.pos (hr : P.Run k σ) : 0 < 1 + σ.d0 :=
  Trim.speed_pos hr.high

theorem Metric.near (hg : P.Metric k σ w g) (hσ : High 0 σ) (hw : 0 < w)
    (θ) {x} (hx : x ∈ kTube) : Trim.Near x (g θ x) :=
  (Trim.bg_near hσ θ (Trim.space_tube hx)).via ((hg.price θ x hx).high hw)

theorem Metric.ready_add [LinearTheory] (hg : P.Metric k σ w g)
    (hh : P.Variation k σ w h) (hσ : High 0 σ) (hw : 0 < w) :
    ReadyG P.s σ (g+h) := by
  apply hg.ready.add hh.ready
  intro θ x hx
  apply ne_of_lt
  apply Trim.Near.det_neg
  apply (hg.near hσ hw θ hx).via
  rw [Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
  exact (hh.price θ x hx).high hw

end Plan

theorem Family.Valid.toll_pos {X R : Type} [Reps X R] {F : Family X}
    (hp : F.Valid) : 0 < toll F.k :=
  mul_pos (by positivity) (echo_cost hp.lower)

/-! ## Arithmetic on solver spaces -/

variable [PhasePaletteTheory] {v w : ℝ}

namespace Family

variable {X R : Type} [Reps X R] {F : Family X} {σ : X → Speed}

namespace Signal

variable {h j : X → WallTen}

protected theorem zero : F.Signal w 0 :=
  ⟨fun _ _ => .zero, .zero⟩

protected theorem add (hh : F.Signal w h) (hj : F.Signal w j) :
    F.Signal w (h + j) :=
  ⟨fun x hx => (hh.signal x hx).add (hj.signal x hx), hh.face.add hj.face⟩

protected theorem sub (hh : F.Signal w h) (hj : F.Signal w j) :
    F.Signal w (h - j) :=
  ⟨fun x hx => (hh.signal x hx).sub (hj.signal x hx), hh.face.sub hj.face⟩

protected theorem neg (hh : F.Signal w h) : F.Signal w (-h) :=
  ⟨fun x hx => (hh.signal x hx).neg, hh.face.neg⟩

theorem const_smul (hh : F.Signal w h) {a : K} (ha : Price v a) :
    F.Signal (v+w) (a • h) :=
  ⟨fun x hx => (hh.signal x hx).smul a, hh.face.const_smul ha⟩

protected theorem smul (hh : F.Signal w h) {a : X → K} (ha : F.Item v a)
    (hp : F.Valid) : F.Signal (v+w) (fun x => a x • h x) :=
  ⟨fun x hx => (hh.signal x hx).smul _, (Face.of_item ha hp).smul hh.face hp⟩

end Signal

namespace Source

variable {h j : X → LabTen}

protected theorem zero : F.Source w 0 :=
  ⟨fun _ _ => .zero, .zero⟩

protected theorem add (hh : F.Source w h) (hj : F.Source w j) :
    F.Source w (h + j) :=
  ⟨fun x hx => (hh.ready x hx).add (hj.ready x hx), hh.bulk.add hj.bulk⟩

protected theorem sub (hh : F.Source w h) (hj : F.Source w j) :
    F.Source w (h - j) :=
  ⟨fun x hx => (hh.ready x hx).sub (hj.ready x hx), hh.bulk.sub hj.bulk⟩

protected theorem neg (hh : F.Source w h) : F.Source w (-h) :=
  ⟨fun x hx => (hh.ready x hx).neg, hh.bulk.neg⟩

theorem const_smul (hh : F.Source w h) {a : K} (ha : Price v a) :
    F.Source (v+w) (a • h) :=
  ⟨fun x hx => (hh.ready x hx).smul a, hh.bulk.const_smul ha⟩

protected theorem smul (hh : F.Source w h) {a : X → K} (ha : F.Item v a)
    (hp : F.Valid) : F.Source (v+w) (fun x => a x • h x) :=
  ⟨fun x hx => (hh.ready x hx).smul _, (Bulk.of_item ha hp).smul hh.bulk hp⟩

end Source

variable [LinearTheory]

namespace Variation

variable {h j : X → LabTen}

protected theorem zero (hσ : ∀ x ∈ F.dom, 0 < 1 + (σ x).d0) : F.Variation σ w 0 :=
  ⟨fun x hx => .zero (hσ x hx), .zero⟩

protected theorem add (hh : F.Variation σ w h) (hj : F.Variation σ w j) :
    F.Variation σ w (h + j) :=
  ⟨fun x hx => (hh.ready x hx).add (hj.ready x hx), hh.bulk.add hj.bulk⟩

protected theorem sub (hh : F.Variation σ w h) (hj : F.Variation σ w j) :
    F.Variation σ w (h - j) :=
  ⟨fun x hx => (hh.ready x hx).sub (hj.ready x hx), hh.bulk.sub hj.bulk⟩

protected theorem neg (hh : F.Variation σ w h) : F.Variation σ w (-h) :=
  ⟨fun x hx => (hh.ready x hx).neg, hh.bulk.neg⟩

theorem const_smul (hh : F.Variation σ w h) {a : K} (ha : Price v a) :
    F.Variation σ (v+w) (a • h) :=
  ⟨fun x hx => (hh.ready x hx).smul a, hh.bulk.const_smul ha⟩

protected theorem smul (hh : F.Variation σ w h) {a : X → K} (ha : F.Item v a)
    (hp : F.Valid) : F.Variation σ (v+w) (fun x => a x • h x) :=
  ⟨fun x hx => (hh.ready x hx).smul _, (Bulk.of_item ha hp).smul hh.bulk hp⟩

end Variation

variable {g h : X → LabTen}

protected theorem Metric.bg (hσ : ∀ x ∈ F.dom, 0 < 1 + (σ x).d0) :
    F.Metric σ w (bg σ) :=
  ⟨fun x hx => ReadyG.bg (hσ x hx), by rw [sub_self]; exact Bulk.zero⟩

protected theorem Metric.sub (hg : F.Metric σ w g) (hh : F.Metric σ w h) :
    F.Variation σ w (g - h) where
  ready x hx := (hg.ready x hx).sub (hh.ready x hx)
  bulk := by
    rw [← sub_sub_sub_cancel_right g h (Family.bg σ)]
    exact hg.bulk.sub hh.bulk

theorem Metric.diff (hg : F.Metric σ w g) :
    F.Variation σ w (g - Family.bg σ) :=
  hg.sub (.bg fun x hx => (hg.ready x hx).pos)

protected theorem Metric.add (hg : F.Metric σ w g) (hh : F.Variation σ w h)
    (hσ : ∀ x ∈ F.dom, High 0 (σ x)) (hw : 0 < w) :
    F.Metric σ w (g + h) where
  ready x hx := (hg.eval x hx).ready_add (hh.eval x hx) (hσ x hx) hw
  bulk := by
    rw [add_sub_right_comm]
    exact hg.bulk.add hh.bulk

end Family

namespace Plan

variable {P : Plan} {k : ℝ} {σ : Speed}

namespace Signal

variable {h j : WallTen}

protected theorem zero : P.Signal k w 0 :=
  ⟨.zero, .zero, fun _ _ => Price.zero⟩

protected theorem add (hh : P.Signal k w h) (hj : P.Signal k w j) :
    P.Signal k w (h + j) :=
  (hh.single.add hj.single).eval () (Set.mem_univ _)

protected theorem sub (hh : P.Signal k w h) (hj : P.Signal k w j) :
    P.Signal k w (h - j) :=
  (hh.single.sub hj.single).eval () (Set.mem_univ _)

protected theorem neg (hh : P.Signal k w h) : P.Signal k w (-h) :=
  hh.single.neg.eval () (Set.mem_univ _)

protected theorem smul (hh : P.Signal k w h) {a : K} (ha : Price v a) :
    P.Signal k (v+w) (a • h) :=
  (hh.single.const_smul ha).eval () (Set.mem_univ _)

end Signal

namespace Source

variable {h j : LabTen}

protected theorem zero : P.Source k w 0 :=
  ⟨.zero, .zero, .zero⟩

protected theorem add (hh : P.Source k w h) (hj : P.Source k w j) :
    P.Source k w (h + j) :=
  (hh.single.add hj.single).eval () (Set.mem_univ _)

protected theorem sub (hh : P.Source k w h) (hj : P.Source k w j) :
    P.Source k w (h - j) :=
  (hh.single.sub hj.single).eval () (Set.mem_univ _)

protected theorem neg (hh : P.Source k w h) : P.Source k w (-h) :=
  hh.single.neg.eval () (Set.mem_univ _)

protected theorem smul (hh : P.Source k w h) {a : K} (ha : Price v a) :
    P.Source k (v+w) (a • h) :=
  (hh.single.const_smul ha).eval () (Set.mem_univ _)

end Source

variable [LinearTheory]

namespace Variation

variable {h j : LabTen}

protected theorem zero (hσ : 0 < 1 + σ.d0) : P.Variation k σ w 0 :=
  ⟨.zero hσ, .zero, .zero⟩

protected theorem add (hh : P.Variation k σ w h) (hj : P.Variation k σ w j) :
    P.Variation k σ w (h + j) :=
  (hh.single.add hj.single).eval () (Set.mem_univ _)

protected theorem sub (hh : P.Variation k σ w h) (hj : P.Variation k σ w j) :
    P.Variation k σ w (h - j) :=
  (hh.single.sub hj.single).eval () (Set.mem_univ _)

protected theorem neg (hh : P.Variation k σ w h) : P.Variation k σ w (-h) :=
  hh.single.neg.eval () (Set.mem_univ _)

protected theorem smul (hh : P.Variation k σ w h) {a : K} (ha : Price v a) :
    P.Variation k σ (v+w) (a • h) :=
  (hh.single.const_smul ha).eval () (Set.mem_univ _)

end Variation

variable {g h : LabTen}

protected theorem Metric.bg (hσ : 0 < 1 + σ.d0) : P.Metric k σ w (bgT σ) where
  ready := .bg hσ
  bulk := by rw [sub_self]; exact Bulk.zero
  price := by rw [sub_self]; exact PriceT.zero

protected theorem Metric.sub (hg : P.Metric k σ w g) (hh : P.Metric k σ w h) :
    P.Variation k σ w (g-h) :=
  (hg.single.sub hh.single).eval () (Set.mem_univ _)

theorem Metric.diff (hg : P.Metric k σ w g) :
    P.Variation k σ w (g - bgT σ) :=
  hg.single.diff.eval () (Set.mem_univ _)

protected theorem Metric.add (hg : P.Metric k σ w g) (hh : P.Variation k σ w h)
    (hσ : High 0 σ) (hw : 0 < w) : P.Metric k σ w (g+h) :=
  (hg.single.add hh.single (fun _ _ => hσ) hw).eval () (Set.mem_univ _)

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
