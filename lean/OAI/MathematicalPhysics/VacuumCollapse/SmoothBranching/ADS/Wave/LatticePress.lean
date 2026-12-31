module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeWhirl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline

/-!
# More single-cell calculus

Reflecting proof. Interface `PressTheory`: differentiation of the stress,
like `HighCellarTheory` for the mass. Also, utilities for rotating buds and for
the tilt price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Request] [Design] [Block] [Loom]

/-! ## Stress variation -/

namespace Mem

variable [Through]
namespace Stem

abbrev dStress (s : Stem) : Bud → K := difZ Bud.stress s.toBud

structure Press (s : Stem) (ext : Bool) (p : ℝ) : Prop where
  dStress_add {y z : Bud} :
    y.Fits s.can ext p → z.Fits s.can ext p → s.dStress (y + z) = s.dStress y + s.dStress z
  dStress_smul {y : Bud} :
    y.Fits s.can ext p → ∀ t : K, s.dStress (t • y) = t • s.dStress y
  dStress_turn {y : Bud} : y.Fits s.can ext p → ∀ wind θ,
    (s.turn wind θ).dStress (y.turn wind θ) = s.dStress y

end Stem

class PressTheory : Prop where
  variations {s : Stem} {primary ext p} :
    s.Ready primary p → ext ≤ primary → s.Press ext p
  joint {P R : Type} [Reps P R] {U : Set P} {s : P → Stem} {y : P → Bud} {q} :
    (∀ a ∈ U, ∃ primary p, (s a).Ready primary p ∧ (y a).Fits (s a).can primary p) →
    Stem.Joint s U → Bud.Joint y U → (∀ a ∈ U, Price q (y a)) →
    LiftsOn (fun a => (s a).dStress (y a)) U
  travel {s : K → Stem} {y : K → Bud} {primary p ext} {r} :
    ext ≤ primary → (∀ z ∈ delta, (s z).Ready primary p) →
    Arc s → (∀ z ∈ delta, Price (c 30) ((s z).chart - (s 0).chart)) →
    (∀ z ∈ delta, (y z).Fits (s z).can ext p) →
    Arc y → (∀ z ∈ delta, Price r (y z)) →
    Arc (fun z => (s z).dStress (y z))

end Mem

end

/-! ## Rotation calculus -/

section

variable [Zoom]
variable {E F : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
variable [AddCommGroup F] [Module K F] [Prices F] [Arcs F]

theorem Eye.tilt (e : Eye E F) {x p s} (hx : PriceTilt p s x) :
    PriceTilt p s (e x) := by
  obtain ⟨_, h, rfl⟩ := hx
  exact ⟨_, e.price h, e.smul ..⟩

theorem Eye.dif_departure [Gauze E] [ArcTheory] (e : Eye E E)
    {f : K → E} {p s} (hf : Arc f)
    (ht : ∀ t ∈ delta, PriceTilt p s (e (f t) - f t)) {t y} (hx : t ∈ delta)
    (hd : HasDifZ f t 1 y) :
    PriceTilt p s (e y - y) := by
  apply tilt_dif _ ht hx ((e.hasDifZ hd).sub hd)
  exact Gauze.arc fun r => by simp only [r.sub]; exact (r.arc (e.arc hf)).sub (r.arc hf)

end

variable [Request] [Design] [Block] [Loom]
variable {w : Word} {p q : ℝ} {s a : K}

namespace Sheaf

def actEye [FitTheory] (r : KS3) (α : Word) : Eye Sheaf Sheaf :=
  ⟨act r α, act_add _ _, fun _ _ => act_smul .., fun h => price_act h _ _, fun h => arc_act h _ _⟩

variable {x y : Sheaf}

theorem Tilt.zero : Tilt p s w 0 := by
  intro θ
  rw [turn, act_zero, sub_zero]
  exact .zero

theorem Tilt.mono (hx : Tilt p s w x) (hle : q ≤ p) : Tilt q s w x :=
  fun θ => (hx θ).mono hle

theorem Tilt.add (hx : Tilt p s w x) (hy : Tilt p s w y) : Tilt p s w (x + y) := by
  intro θ
  rw [turn, act_add, add_sub_add_comm]
  exact (hx θ).add (hy θ)

theorem Tilt.smul (hx : Tilt p s w x) (ha : Price q a) : Tilt (q + p) s w (a • x) := by
  intro θ
  rw [turn, act_smul, ← smul_sub]
  exact PriceTilt.smul ha (hx θ)

theorem Tilt.neg (hx : Tilt p s w x) : Tilt p s w (-x) := by
  simpa only [neg_one_smul, zero_add] using hx.smul Price.one.neg

theorem Tilt.sub (hx : Tilt p s w x) (hy : Tilt p s w y) : Tilt p s w (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

variable [FitTheory]

theorem Tilt.turn (hx : Tilt p s w x) (t : K) : Tilt p s w (turn w t x) := by
  intro θ
  rw [← orbit_add, ← sub_sub_sub_cancel_right _ _ x]
  exact (hx _).sub (hx _)

theorem Tilt.dif [ArcTheory] {f : K → Sheaf} (hf : Arc f)
    (ht : ∀ t ∈ delta, Tilt p s w (f t))
    {t} (hx : t ∈ delta) (hd : HasDifZ f t 1 y) : Tilt p s w y :=
  fun θ => (actEye (KS3.az θ) (θ • w)).dif_departure hf (fun t h => ht t h θ) hx hd

end Sheaf

namespace Bud

theorem act_zero (r α) : act r α 0 = 0 := by
  refine Bud.ext rfl rfl ?_ rfl rfl (Sheaf.act_zero ..)
  simp only [act, zero_w, Matrix.mulVec_zero]

theorem act_add (r α x y) : act r α (x + y) = act r α x + act r α y := by
  refine Bud.ext rfl rfl ?_ rfl rfl (Sheaf.act_add ..)
  simp only [act, add_w, Matrix.mulVec_add]

theorem act_smul (r α x) (u : K) : act r α (u • x) = u • act r α x := by
  refine Bud.ext rfl rfl ?_ rfl rfl (Sheaf.act_smul ..)
  simp only [act, smul_w, Matrix.mulVec_smul]

open scoped Matrix

theorem arc_act [FitTheory] {x : K → Bud} (h : Arc x) (r α) :
    Arc (fun t => act r α (x t)) := by
  obtain ⟨l, b, v, f, n, g⟩ := arc_iff.mp h
  refine arc_iff.mpr ⟨l, b, ?_, fun _ => f _, n, Sheaf.arc_act g _ _⟩
  exact v.linear (KS3.rotate r).mulVecLin

theorem Joint.act [FitTheory] {A R : Type} [Reps A R] {U : Set A} {x : A → Bud} {r α}
    (hx : Joint x U) (hr : LiftsOn r U) (ha : LiftsOn α U) :
    Joint (fun t => act (r t) (α t) (x t)) U where
  lam := hx.lam
  b := hx.b
  w := by
    have h : Lifts (fun z : KS3 × (Fin 3 → K) => KS3.rotate z.1 *ᵥ z.2) :=
      ⟨fun z => S3.rotate z.1 *ᵥ z.2, fun _ _ _ hz => hz.1.rotate_mulVec hz.2⟩
    exact (hr.pair hx.w).post h
  W := by
    have h : Lifts (fun z : KS3 × KS2 => KS2.rotate z.1⁻¹ z.2) :=
      ⟨fun z => S2.rotate z.1⁻¹ z.2, fun _ _ _ hz => hz.1.ks3_inv.ks2_rotate hz.2⟩
    exact hx.W.comp (.pair (.fst .id)
      (((hr.comp (.fst .id) fun _ hz => hz).pair (.snd .id)).post h)) fun _ hz => hz
  nu := hx.nu
  X := hx.X.act hr ha

section
variable [FitTheory]

theorem price_act {x : Bud} (h : Price p x) (r α) : Price p (act r α x) := by
  obtain ⟨l, b, v, f, n, g⟩ := price_iff.mp h
  refine price_iff.mpr ⟨l, b, ?_, fun _ => f _, n, Sheaf.price_act g _ _⟩
  simpa only [zero_add, act] using (KS3.price_rotate r).mulVec v

def actEye (r : KS3) (α : Word) : Eye Bud Bud :=
  ⟨act r α, act_add _ _, fun _ _ => act_smul .., fun h => price_act h _ _, fun h => arc_act h _ _⟩

theorem act_id (x) : act 1 0 x = x := by
  refine Bud.ext rfl rfl ?_ ?_ rfl (Sheaf.act_id _)
  · simp only [act, KS3.rotate_one, Matrix.one_mulVec]
  · funext n
    simp only [act, Function.comp_apply, inv_one, KS2.rotate_one]

theorem act_act (r α t β x) :
    act r α (act t β x) = act (r*t) (α+β) x := by
  refine Bud.ext rfl rfl ?_ ?_ rfl (Sheaf.act_act ..)
  · simp only [act, KS3.rotate_mul, Matrix.mulVec_mulVec]
  · funext n
    simp only [act, Function.comp_apply, mul_inv_rev, KS2.rotate_mul]

theorem orbit_zero (wind x) : turn wind 0 x = x := by
  rw [turn, azimuth_zero, zero_smul, act_id]

theorem orbit_add (wind a b x) : turn wind (a+b) x = turn wind a (turn wind b x) := by
  simp only [turn, act_act, azimuth_add, add_smul]

end

variable {x y : Bud}

theorem Tilt.X (hx : Tilt p s w x) : Sheaf.Tilt p s w x.X :=
  fun θ => eye_X.tilt (hx θ)

/-- Construct a tilt when the finite rows are exactly axial. -/
theorem Tilt.of_X (hx : Sheaf.Tilt p s w x.X) (hw : ∀ θ, (turn w θ x).w = x.w)
    (hW : ∀ θ, (turn w θ x).W = x.W) : Tilt p s w x := by
  intro θ
  obtain ⟨y, hy, e⟩ := hx θ
  refine ⟨{ (0 : Bud) with X := y }, price_iff.mpr ⟨.zero, .zero, .zero, .zero, .zero, hy⟩, ?_⟩
  refine Bud.ext ?_ ?_ ?_ ?_ ?_ e
  · simp [turn, act]
  · simp [turn, act]
  · simp [hw]
  · simp [hW]
  · simp [turn, act]

theorem Tilt.zero : Tilt p s w 0 := by
  intro θ
  rw [turn, act_zero, sub_zero]
  exact .zero

theorem Tilt.mono (hx : Tilt p s w x) (hle : q ≤ p) : Tilt q s w x :=
  fun θ => (hx θ).mono hle

theorem Tilt.add (hx : Tilt p s w x) (hy : Tilt p s w y) : Tilt p s w (x + y) := by
  intro θ
  rw [turn, act_add, add_sub_add_comm]
  exact (hx θ).add (hy θ)

theorem Tilt.smul (hx : Tilt p s w x) (ha : Price q a) : Tilt (q + p) s w (a • x) := by
  intro θ
  rw [turn, act_smul, ← smul_sub]
  exact PriceTilt.smul ha (hx θ)

theorem Tilt.neg (hx : Tilt p s w x) : Tilt p s w (-x) := by
  simpa only [neg_one_smul, zero_add] using hx.smul Price.one.neg

theorem Tilt.sub (hx : Tilt p s w x) (hy : Tilt p s w y) : Tilt p s w (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

variable [FitTheory]

theorem Tilt.turn (hx : Tilt p s w x) (t : K) : Tilt p s w (turn w t x) := by
  intro θ
  rw [← orbit_add, ← sub_sub_sub_cancel_right _ _ x]
  exact (hx _).sub (hx _)

theorem Tilt.dif [ArcTheory] {f : K → Bud} (hf : Arc f)
    (ht : ∀ t ∈ delta, Tilt p s w (f t))
    {t} (hx : t ∈ delta) (hd : HasDifZ f t 1 y) : Tilt p s w y :=
  fun θ => (actEye (KS3.az θ) (θ • w)).dif_departure hf (fun t h => ht t h θ) hx hd

end Bud

namespace Mem.Aux

variable {x z : Aux}

theorem Tilt.zero : Tilt p s w 0 :=
  ⟨.zero, fun _ => .zero, fun _ => .zero⟩

theorem Tilt.mono (hx : Tilt p s w x) (hle : q ≤ p) : Tilt q s w x :=
  ⟨hx.y.mono hle, fun i => (hx.geo2 i).mono hle, fun i => (hx.geo3 i).mono hle⟩

theorem Tilt.add (hx : Tilt p s w x) (hz : Tilt p s w z) : Tilt p s w (x + z) :=
  ⟨hx.y.add hz.y, fun i => (hx.geo2 i).add (hz.geo2 i), fun i => (hx.geo3 i).add (hz.geo3 i)⟩

theorem Tilt.smul (hx : Tilt p s w x) (ha : Price q a) : Tilt (q+p) s w (a • x) :=
  ⟨hx.y.smul ha, fun i => .smul ha (hx.geo2 i), fun i => .smul ha (hx.geo3 i)⟩

theorem Tilt.neg (hx : Tilt p s w x) : Tilt p s w (-x) :=
  ⟨hx.y.neg, fun i => (hx.geo2 i).neg, fun i => (hx.geo3 i).neg⟩

theorem Tilt.sub (hx : Tilt p s w x) (hz : Tilt p s w z) : Tilt p s w (x - z) := by
  rw [sub_eq_add_neg]; exact hx.add hz.neg

variable [FitTheory]

theorem Tilt.turn (hx : Tilt p s w x) (θ : K) : Tilt p s w (turn w θ x) :=
  ⟨hx.y.turn θ, hx.geo2, hx.geo3⟩

theorem price_act (hx : Price p x) (r α) : Price p (act r α x) :=
  ⟨Bud.price_act hx.1 _ _, hx.2⟩

theorem Joint.act {A R : Type} [Reps A R] {U : Set A} {f : A → Aux} {r α}
    (hf : Joint f U) (hr : LiftsOn r U) (ha : LiftsOn α U) :
    Joint (fun t => act (r t) (α t) (f t)) U :=
  ⟨hf.y.act hr ha, hf.geo, hf.phase⟩

end Mem.Aux

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
