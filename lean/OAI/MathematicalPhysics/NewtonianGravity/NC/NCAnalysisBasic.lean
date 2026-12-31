module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bounds

/-!
# Extensional computation and random access
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]

/-- Closure of numerical evaluation under application of a family of functions
on a family of sets. Like `NCOn`, with `Ext` for availability of the operands of
the original context. Typically used for mode `.nc`. -/
def RunsVOn (m : Mode) (C : Ctx α) (f : ∀ a, E a → F a) (s : ∀ a, Set (E a)) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
    ∀ ⦃x⦄, RunsV m D x → (∀ᶠ b in D.l, x b ∈ s (p b)) → RunsV m D (fun b => f (p b) (x b))

/-- Fixed dimensions, as in `RunsVOn`. -/
def RunsROn (m : Mode) (C : Ctx α) (f : α → X → Y) (s : α → Set X) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
    ∀ ⦃x⦄, RunsR m D x → (∀ᶠ b in D.l, x b ∈ s (p b)) → RunsR m D (fun b => f (p b) (x b))

/-! Like `Each` for numerical data. -/

def EachV (m : Mode) (C : Ctx α) (len : α → ℕ) (x : ∀ a, ℕ → E a) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
    ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < len (p b)) →
      RunsV m D (fun b => x (p b) (i b))

def EachR (m : Mode) (C : Ctx α) (len : α → ℕ) (x : α → ℕ → X) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
    ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < len (p b)) →
      RunsR m D (fun b => x (p b) (i b))

def EachFinV (m : Mode) (C : Ctx α) (len : α → ℕ) (x : ∀ a, Fin (len a) → E a) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
    ∀ (i : ∀ b, Fin (len (p b))), Runs .nc D (fun b => (i b).val) →
      RunsV m D (fun b => x (p b) (i b))

def EachFinR (m : Mode) (C : Ctx α) (len : α → ℕ) (x : ∀ a, Fin (len a) → X) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
    ∀ (i : ∀ b, Fin (len (p b))), Runs .nc D (fun b => (i b).val) →
      RunsR m D (fun b => x (p b) (i b))

/-! ### Transport -/

variable {β : Type v} {D : Ctx β} {p : β → α}

theorem RunsR.v {x : α → X} (hx : RunsR m C x) : RunsV m C x := hx

theorem RunsV.r {x : α → X} (hx : RunsV m C x) : RunsR m C x := hx

namespace RunsV

variable {x : ∀ a, E a}

theorem reindex (hx : RunsV m C x) (hp : Tendsto p D.l C.l)
    (hn : ∀ᶠ b in D.l, C.n (p b) = D.n b)
    (hi : ∀ᶠ b in D.l, C.inp (p b) = D.inp b) :
    RunsV m D (fun b => x (p b)) := by
  intro k
  obtain ⟨w, hw, he⟩ := hx k
  refine ⟨fun b => w (p b), hw.reindex hp hn hi (Eventually.of_forall fun _ => rfl), ?_⟩
  exact ((hp.eventually he).and hn).mono fun b h => by
    unfold Ctx.eps Ctx.mag
    rw [← h.2]
    exact h.1

theorem pull (hx : RunsV m C x) (q : β → α) :
    RunsV m (C.pull q) (fun b => x (q b)) :=
  hx.reindex tendsto_comap (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl)

theorem on (hx : RunsV m C x) (s : Set α) : RunsV m (C.on s) x :=
  hx.reindex (tendsto_id.mono_left inf_le_left)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

theorem rate_mono {r s : ℝ} (hx : RunsV (.rate r) C x) (hrs : r ≤ s) :
    RunsV (.rate s) C x := by
  intro k
  obtain ⟨w, hw, he⟩ := hx k
  exact ⟨w, hw.rate_mono hrs, he⟩

end RunsV

namespace RunsR

variable {x : α → X}

theorem reindex (hx : RunsR m C x) (hp : Tendsto p D.l C.l)
    (hn : ∀ᶠ b in D.l, C.n (p b) = D.n b)
    (hi : ∀ᶠ b in D.l, C.inp (p b) = D.inp b) :
    RunsR m D (fun b => x (p b)) :=
  (hx.v.reindex hp hn hi).r

theorem pull (hx : RunsR m C x) (q : β → α) :
    RunsR m (C.pull q) (fun b => x (q b)) :=
  (hx.v.pull q).r

theorem on (hx : RunsR m C x) (s : Set α) : RunsR m (C.on s) x :=
  (hx.v.on s).r

theorem rate_mono {r s : ℝ} (hx : RunsR (.rate r) C x) (hrs : r ≤ s) :
    RunsR (.rate s) C x :=
  (hx.v.rate_mono hrs).r

end RunsR

/-! ### Lifting `NCOn` across universes

Right from the definition, by mapping to a context that also records the approximation
witnesses.
-/

private def smallMap {Z : Type} (C : Ctx α) (z : α → Z) (a : α) : ℕ × ℕ × Z :=
  (C.n a, C.inp a, z a)

private def smallCtx {Z : Type} (C : Ctx α) (z : α → Z) : Ctx (ℕ × ℕ × Z) where
  n a := a.1
  l := map (smallMap C z) C.l
  inp a := a.2.1
  small := by
    obtain ⟨k, hk⟩ := C.small
    exact ⟨k, eventually_map.mpr hk⟩

theorem NCOn.runsR {f : X → Y} {s : Set X} {x : α → X}
    (hf : NCOn f s) (hx : RunsR .nc C x)
    (he : ∀ᶠ a in C.l, x a ∈ s) :
    RunsR .nc C (fun a => f (x a)) := by
  choose w hw hn using hx
  let z a := (x a, fun k => w k a)
  have h : RunsR .nc (smallCtx C z) (fun i => i.2.2.1) := by
    intro k
    refine ⟨fun i => i.2.2.2 k, ?_, eventually_map.mpr (hn k)⟩
    have hw' := hw k
    rw [Runs, Computes] at hw' ⊢
    obtain ⟨F, hF, he'⟩ := hw'
    exact ⟨F, hF, eventually_map.mpr he'⟩
  exact (hf h (eventually_map.mpr he)).reindex (p := smallMap C z) tendsto_map
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

theorem NCConst.runsR_nc {x : X} (hx : NCConst x) (C : Ctx α) :
    RunsR .nc C (fun _ => x) :=
  (hx (smallCtx C (fun _ => ()))).reindex (p := smallMap C (fun _ => ())) tendsto_map
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

theorem NCAt.runsR_nc {f : X → Y} {x : X} {y : α → X}
    (hf : NCAt f x) (hy : RunsR .nc C y)
    (he : Tendsto y C.l (𝓝 x)) :
    RunsR .nc C (fun a => f (y a)) := by
  obtain ⟨s, hs, hn⟩ := hf.nc
  exact hn.runsR hy (he hs)

/-! ### Magnitude and precision bookkeeping -/

namespace Ctx

variable (C) {i j : ℕ}

theorem mag_pos (k : ℕ) (a : α) : 0 < C.mag k a := pow_pos (by norm_num) _

theorem eps_pos (k : ℕ) (a : α) : 0 < C.eps k a := inv_pos.mpr (C.mag_pos ..)

theorem mag_mono (h : i ≤ j) (a : α) : C.mag i a ≤ C.mag j a :=
  pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem eps_anti (h : i ≤ j) (a : α) : C.eps j a ≤ C.eps i a :=
  inv_anti₀ (C.mag_pos ..) (C.mag_mono h a)

theorem mag_zero (a : α) : C.mag 0 a = 2 := by rw [mag, pow_zero, pow_one]

theorem two_le_mag (k : ℕ) (a : α) : 2 ≤ C.mag k a :=
  (C.mag_zero a).symm.le.trans (C.mag_mono (Nat.zero_le _) _)

theorem eps_le_one (k : ℕ) (a : α) : C.eps k a ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_two.trans (C.two_le_mag ..))

theorem mag_mul_self (k : ℕ) (a : α) :
    C.mag k a * C.mag k a ≤ C.mag (k+1) a := by
  rw [mag, mag, ← pow_add]
  apply pow_le_pow_right₀ one_le_two
  rw [pow_succ, ← mul_two]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)

theorem two_mul_mag (k : ℕ) (a : α) : 2 * C.mag k a ≤ C.mag (k+1) a :=
  (mul_le_mul_of_nonneg_right (C.two_le_mag ..) (C.mag_pos ..).le).trans (C.mag_mul_self ..)

theorem eps_add_self (k : ℕ) (a : α) :
    C.eps (k+1) a + C.eps (k+1) a ≤ C.eps k a := by
  rw [eps, eps, ← two_mul, ← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ (C.mag_pos ..) (C.mag_pos ..)).mpr
    ((C.two_mul_mag ..).trans_eq (one_mul _).symm)

theorem eps_succ_lt (k : ℕ) (a : α) : C.eps (k+1) a < C.eps k a :=
  (lt_add_of_pos_right _ (C.eps_pos ..)).trans_le (C.eps_add_self ..)

end Ctx

/-- A positive tolerance or radius can be met with polynomial guard bits. -/
def Guarded (C : Ctx α) (r : α → ℝ) : Prop :=
  ∃ k, ∀ᶠ a in C.l, C.eps k a ≤ r a

variable {f g : α → ℝ}

namespace Moderate

theorem mono (hf : Moderate C f) (hle : ∀ᶠ a in C.l, g a ≤ f a) : Moderate C g := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, (hle.and hk).mono fun _ h => h.1.trans h.2⟩

theorem congr (hf : Moderate C f) (he : f =ᶠ[C.l] g) : Moderate C g :=
  hf.mono he.ge

theorem mag (k : ℕ) : Moderate C (C.mag k) := ⟨k, Eventually.of_forall fun _ => le_rfl⟩

theorem two_pow {n : α → ℕ} (h : C.Poly n) :
    Moderate C (fun a => (2:ℝ) ^ n a) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.mono fun _ hx => pow_le_pow_right₀ one_le_two hx⟩

theorem natCast {n : α → ℕ} (h : C.Small n) :
    Moderate C (fun a => (n a : ℝ)) :=
  (two_pow h).mono (Eventually.of_forall fun a =>
    (Nat.cast_le (α := ℝ)).mpr (Nat.lt_size_self (n a)).le |>.trans_eq
      (by rw [Nat.cast_pow, Nat.cast_ofNat]; rfl))

theorem const (b : ℝ) : Moderate C (fun _ => b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact (natCast (n := fun _ => n) (IsPoly.const _)).mono
    (Eventually.of_forall fun _ => hn.le)

theorem max (hf : Moderate C f) (hg : Moderate C g) :
    Moderate C (fun a => max (f a) (g a)) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  exact ⟨i ⊔ j, (hi.and hj).mono fun _ h =>
    max_le (h.1.trans (C.mag_mono le_sup_left _)) (h.2.trans (C.mag_mono le_sup_right _))⟩

theorem add (hf : Moderate C f) (hg : Moderate C g) :
    Moderate C (fun a => f a + g a) := by
  obtain ⟨k, hk⟩ := hf.max hg
  exact ⟨k+1, hk.mono fun a h =>
    (add_le_add (le_of_max_le_left h) (le_of_max_le_right h)).trans
      ((two_mul _).symm.le.trans (C.two_mul_mag ..))⟩

theorem mul (hf : Moderate C f) (hg : Moderate C g)
    (h0 : ∀ᶠ a in C.l, 0 ≤ g a) :
    Moderate C (fun a => f a * g a) := by
  obtain ⟨k, hk⟩ := hf.max hg
  exact ⟨k+1, (hk.and h0).mono fun a h =>
    (mul_le_mul (le_of_max_le_left h.1) (le_of_max_le_right h.1) h.2 (C.mag_pos ..).le).trans
      (C.mag_mul_self ..)⟩

theorem pow (hf : Moderate C f) {n : α → ℕ} (hn : C.Poly n)
    (h0 : ∀ᶠ a in C.l, 0 ≤ f a) :
    Moderate C (fun a => f a ^ n a) := by
  obtain ⟨k, hk⟩ := hf
  exact (two_pow ((IsPoly.base k).mul hn)).mono ((hk.and h0).mono fun a h =>
    (pow_le_pow_left₀ h.2 h.1 (n a)).trans_eq (pow_mul _ _ _).symm)

theorem lift (hf : Moderate C f) (he : Ext C D p) :
    Moderate D (fun b => f (p b)) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, (he.tendsto.eventually hk).mono fun b h => by
    unfold Ctx.mag
    rw [← he.n]
    exact h⟩

theorem guard (hf : Moderate C f) (k : ℕ) :
    ∃ j, ∀ᶠ a in C.l, f a * C.eps j a ≤ C.eps k a := by
  obtain ⟨j, hj⟩ := hf.mul (mag k) (Eventually.of_forall fun _ => (C.mag_pos ..).le)
  exact ⟨j, hj.mono fun a h => by
    rw [Ctx.eps, Ctx.eps, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (C.mag_pos ..) (C.mag_pos ..), one_mul]
    exact h⟩

end Moderate

namespace Guarded

theorem mono (hf : Guarded C f) (hle : ∀ᶠ a in C.l, f a ≤ g a) : Guarded C g := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, (hk.and hle).mono fun _ h => h.1.trans h.2⟩

theorem congr (hf : Guarded C f) (he : f =ᶠ[C.l] g) : Guarded C g :=
  hf.mono he.le

theorem eps (k : ℕ) : Guarded C (C.eps k) :=
  ⟨k, Eventually.of_forall fun _ => le_rfl⟩

theorem pos (hf : Guarded C f) : ∀ᶠ a in C.l, 0 < f a := by
  obtain ⟨k, hk⟩ := hf
  exact hk.mono fun _ h => (C.eps_pos ..).trans_le h

theorem exists_lt (hf : Guarded C f) : ∃ k, ∀ᶠ a in C.l, C.eps k a < f a := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k+1, hk.mono fun _ h => (C.eps_succ_lt ..).trans_le h⟩

theorem moderate_inv (hf : Guarded C f) :
    Moderate C (fun a => (f a)⁻¹) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, hk.mono fun _ h => (inv_anti₀ (C.eps_pos ..) h).trans_eq (inv_inv _)⟩

theorem of_inv (h0 : ∀ᶠ a in C.l, 0 < f a)
    (hf : Moderate C (fun a => (f a)⁻¹)) : Guarded C f := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, (hk.and h0).mono fun _ h =>
    (inv_anti₀ (inv_pos.mpr h.2) h.1).trans_eq (inv_inv _)⟩

theorem const {b : ℝ} (hb : 0 < b) : Guarded C (fun _ => b) :=
  of_inv (Eventually.of_forall fun _ => hb) (Moderate.const _)

theorem mul (hf : Guarded C f) (hg : Guarded C g) :
    Guarded C (fun a => f a * g a) :=
  of_inv ((hf.pos.and hg.pos).mono fun _ h => mul_pos h.1 h.2)
    ((hf.moderate_inv.mul hg.moderate_inv (hg.pos.mono fun _ h => (inv_pos.mpr h).le)).congr
      (Eventually.of_forall fun _ => (mul_inv _ _).symm))

theorem min (hf : Guarded C f) (hg : Guarded C g) :
    Guarded C (fun a => min (f a) (g a)) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  exact ⟨i ⊔ j, (hi.and hj).mono fun _ h =>
    le_min ((C.eps_anti le_sup_left _).trans h.1) ((C.eps_anti le_sup_right _).trans h.2)⟩

theorem lift (hf : Guarded C f) (he : Ext C D p) :
    Guarded D (fun b => f (p b)) :=
  of_inv (he.tendsto.eventually hf.pos) (hf.moderate_inv.lift he)

end Guarded

theorem Moderate.guarded_inv (hf : Moderate C f) (h0 : ∀ᶠ a in C.l, 0 < f a) :
    Guarded C (fun a => (f a)⁻¹) :=
  Guarded.of_inv (h0.mono fun _ h => inv_pos.mpr h)
    (hf.congr (Eventually.of_forall fun _ => (inv_inv _).symm))

/-! ### Approximation -/

theorem RunsV.unword {w : α → RWord} (hw : Runs m C w) :
    RunsV m C (fun a => unword (E a) (w a)) :=
  fun _ => ⟨w, hw, Eventually.of_forall fun _ => (dist_self _).trans_le (C.eps_pos ..).le⟩

theorem RunsV.of_approx {x : ∀ a, E a}
    (h : ∀ k, ∃ y, RunsV m C y ∧ ∀ᶠ a in C.l, dist (x a) (y a) ≤ C.eps k a) :
    RunsV m C x := by
  intro k
  obtain ⟨y, hy, hxy⟩ := h (k + 1)
  obtain ⟨w, hw, he⟩ := hy (k + 1)
  exact ⟨w, hw, (hxy.and he).mono fun a ha =>
    (dist_triangle ..).trans ((add_le_add ha.1 ha.2).trans (C.eps_add_self ..))⟩

theorem RunsR.unword {w : α → RWord} (hw : Runs m C w) :
    RunsR m C (fun a => unword X (w a)) :=
  RunsV.unword hw

theorem RunsR.of_approx {x : α → X}
    (h : ∀ k, ∃ y, RunsR m C y ∧ ∀ᶠ a in C.l, dist (x a) (y a) ≤ C.eps k a) :
    RunsR m C x :=
  RunsV.of_approx h

end OAI.MathematicalPhysics.NewtonianGravity.NC
