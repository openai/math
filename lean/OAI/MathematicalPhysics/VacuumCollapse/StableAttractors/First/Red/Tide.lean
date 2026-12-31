module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide.Deck
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Elliptic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

/-!
# Field calculus for the reduction; cap safety

[V] C1. The cap construction depends only on the anchor results and the local
field calculus, independent of gas theory.
Here we prove stability of the low-order safety tests (`persist`, `small_secure`),
establish regularity estimates and introduce linear extensions `LB`, `LD`. The
actual cap projection and its public API are in `Cap`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide

set_option autoImplicit false
set_option synthInstance.maxSize 512
attribute [local instance 2100] Module.Finite.self Module.Finite.pi -- faster synthesis

open scoped Accelerate

open Extensions
open scoped TensRing

open _root_.Filter Topology MeasureTheory
open scoped FastGear
open Gear hiding norm C

/-! ## Connection coefficients -/

theorem dgamma {g h : Met} (ht : Temp g) (hg : COn 1 g {0}ᶜ) (hh : COn 1 h {0}ᶜ) :
    dΓ g h = dpost conn (jet g) (jet h) := by
  funext x
  by_cases hx : x = 0
  · simp [dΓ, dpost, post_zero, hx]
  rw [dΓ, pd_real, dpost, post_eq hx, ← deriv_const_smul_field]
  have l : len x • (fun s : ℝ => christ (g+s•h) x) =
      fun s => conn (jet g x + s • jet h x) := by
    funext s
    change Γ _ x = _
    rw [gamma, jet_line hg hh, post_eq hx]
    rfl
  rw [l]
  exact (((conn_smooth (jet g x) ⟨ht x hx, trivial⟩).diff le_top).along_line _).deriv

variable {s q : ℝ} {k : ℋ ℕ} {g g' g₀ : ℋ Met} {r : ℋ ℝ} {T b : Bool}

namespace Hold

theorem gamma_diff (h : Hold k q g) (h' : Hold k q g') (bs : Band 4 q s)
    (hr : Pace T b k (s+1) (g-g') r) : Pace T b k s (Γ g-Γ g') r :=
  (h.array.lipschitz bs conn_smooth h'.array (h.jet_diff h' hr)).congr
    (Ev.all (by intro; rw [← gamma, ← gamma]))

theorem slope (h : Hold k q g) (bs : Band 4 q s)
    {f : ℋ Met} (hc : Ev (COn 1 f {0}ᶜ)) (hr : Pace T b k (s+1) f r) :
    Pace T b k s (dΓ g f) r := by
  refine (h.array.slope bs conn_smooth (pace_jet hc hr)).congr ?_
  evt [h.temp, h.reg, hc] with t m hc
  exact (dgamma t m hc).symm

theorem secant (h : Hold k q g) (h' : Hold k q g') (h₀ : Hold k q g₀) (bs : Band 4 q s)
    (hu : Uo k (q+1) (g-g₀) 1) (hv : Uo k (q+1) (g'-g₀) 1)
    (hr : Pace T b k (s+1) (g-g') r) :
    Pace T false k s (Γ g-Γ g'-dΓ g₀ (g-g')) r := by
  refine (h.array.secant bs conn_smooth h'.array h₀.array (h.jet_diff h₀ hu)
    (h'.jet_diff h₀ hv) (h.jet_diff h' hr)).congr ?_
  evt [h₀.temp, h₀.reg, h.reg_sub h', h.reg, h'.reg] with t m u v w
  rw [dgamma t m u, jet_sub v w, ← gamma, ← gamma]

theorem tame {k : ℕ} (h : Hold k q g) (hr : Huge r) (hs : 0 < s)
    (hi : o k (s+1) g r) : o k s (Γ g) r :=
  (tame_post hr hs h.array.deck conn_smooth (pace_jet h.reg hi)).congr
    (Ev.all (gamma _).symm)

end Hold

def pushD : Arr3 4 →L[ℝ] Mat 4 →L[ℝ] X 4 := by
  refine LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ
    (fun A f i => ∑ j, ∑ k, A i j k * f j k) ?_ ?_ ?_ ?_)
  all_goals
    intros; funext i; simp only [Pi.add_apply, Pi.smul_apply]; tens_ring

def pushZ : Arr3 4 →L[ℝ] X 4 →L[ℝ] Mat 4 := by
  refine LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ
    (fun A f i j => ∑ k, (A k i j + A k j i) / 2 * f k) ?_ ?_ ?_ ?_)
  all_goals
    intros; funext i j; simp only [Pi.add_apply, Pi.smul_apply]; tens_ring

abbrev AF := X 4 → Arr3 4

def kick : AF →ₗ[ℝ] Met →ₗ[ℝ] Vec := by
  refine LinearMap.mk₂ ℝ (fun A f x => pushD (A x) (f x)) ?_ ?_ ?_ ?_
  all_goals intros; funext x; simp

section

variable {g g' h f : Met}

theorem kickD : subD g g' f = kick (Γ g-Γ g') f := by
  funext x i
  change _ = ∑ j, ∑ k, (Γ g-Γ g') x i j k * f x j k
  simp only [subD, Γ, Pi.smul_apply, Pi.sub_apply]
  tens_ring

theorem kickd : dD g h f = kick (dΓ g h) f := by
  funext x i
  exact dD_eq i

theorem pushZ_eq {u : Vec} (hu : COn 1 u {0}ᶜ) :
    Z g u - Z g' u = fun x => pushZ ((Γ g-Γ g') x) (u x) := by
  funext x
  rw [Pi.sub_apply, Z_eq (hu x), Z_eq (hu x)]
  funext i j
  change _ = ∑ k, ((Γ g-Γ g') x k i j + (Γ g-Γ g') x k j i) / 2 * u x k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Mat.tp]
  tens_ring

end

section

variable {f : ℋ Met} {A : ℋ AF}

theorem kick_left (bs : Band 4 q s)
    (hA : Pace T b k s A r) (hf : Bounded k q f) :
    Pace T b k s (kick A f) r :=
  times pushD bs hA hf

theorem kick_right (bs : Band 4 q s)
    (hA : Bounded k q A) (hf : Pace T b k s f r) :
    Pace T b k s (kick A f) r :=
  times pushD.flip bs hf hA

theorem kick_tiny_left (bs : Band 4 q s)
    (hA : Pace T b k s A r) (hf : Uo k q f 1) :
    Pace T false k s (kick A f) r :=
  tiny pushD bs hA hf

theorem kick_tiny_right (bs : Band 4 q s)
    (hA : Uo k q A 1) (hf : Pace T b k s f r) :
    Pace T false k s (kick A f) r :=
  tiny pushD.flip bs hf hA

theorem kick_cost {u : ℋ ℝ} (bs : Band 4 q s)
    (hA : UO k q A u) (hf : Pace T b k s f r) :
    Pace T b k s (kick A f) (u*r) := by
  have h := bilin pushD.flip bs hf hA
  exact h.rcongr (Ev.all (mul_comm ..))

end

namespace Hold

variable {f : ℋ Met}

theorem kick (h : Hold k q g) (h' : Hold k q g') (bs : Band 4 q s)
    (hf : Pace T b k s f r) : Pace T b k s (subD g g' f) r :=
  (kick_right bs (h.gamma_bd.sub h'.gamma_bd) hf).congr
    (Ev.all kickD.symm)

theorem dkick (h : Hold k q g) (bs : Band 4 q s)
    {v : ℋ Met} (hv : HasE k 10 v) (hf : Bounded k q f)
    (hr : Pace T b k (s+1) v r) : Pace T b k s (dD g v f) r :=
  (kick_left bs (h.slope bs (hv.mono fun m => Tide.reg m (by norm_num)) hr) hf).congr
    (Ev.all kickd.symm)

end Hold

/-! ## Internal regularity and algebra -/

/-- A regular individual metric at level 10 (use Hold on constant sequences).
We use fixed levels 10 for stress and 9 for divergence. -/
def Haven (k : ℕ) (g : Met) := Hold k 9 g

theorem Hold.haven (h : Hold k q g) : Ev (Haven k g) :=
  h.based.elim fun _ w =>
    w.mono fun u => ⟨le_rfl, _, Ev.all (u.lower (by linarith only [h.high]))⟩

namespace Haven

variable {k : ℕ} {g g' : Met}

theorem hold (h : Haven k g) : Hold k 9 g := h

theorem pos (h : Haven k g) : 0 < k := Ev.const_iff.mp h.hold.pos

theorem metric (h : Haven k g) {x : X 4} (hx : x ≠ 0) : MetricAt 1 g x := by
  have t := Ev.const_iff.mp h.hold.temp
  exact ⟨(Ev.const_iff.mp h.hold.reg) x hx,
    (eventually_ne_nhds hx).mono (fun y hy => (t y hy).lorentz.symm),
    (t x hx).lorentz.det⟩

variable {f : Met} {u : Vec}

theorem kick (h : Haven k g) (h' : Haven k g') (hf : Has k 9 f) :
    Has k 9 (subD g g' f) :=
  lot (h.hold.kick h'.hold (band h.hold.high') (const_O hf))

theorem dkick (h : Haven k g) {v : Met} (hv : Has k 10 v) (hf : Has k 10 f) :
    Has k 9 (dD g v f) :=
  lot (h.hold.dkick (band h.hold.high') (Ev.all hv)
    ((const_O (hf.lower (by norm_num))).uloc h.hold.pos) ((const_O hv).lower (by norm_num)))

theorem gauge (h : Haven k g) (hu : Has k 10 u) : Has k 9 (Z g u) :=
  lot ((h.hold.based.Z_bound h.hold.ten (by norm_num) h.hold.ten
    (Ev.all (hu.lower (by norm_num))) (const_O hu)).lower (by norm_num))

end Haven

/-! Working with total linear operators simplifies the algebra.
Extend arbitrarily from the order-nine subspace. -/

section
variable {F G : Type} [Gear F] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]

theorem extended [Lawful F] {k : ℕ} {A : F → G}
    (h : ∀ x y, Has k 9 x → Has k 9 y → ∀ s t : ℝ, A (s • x + t • y) = s • A x + t • A y)
    {x} (hx : Has k 9 x) : Hamel.extend A (Has k 9) x = A x :=
  Hamel.extend_eq _ _ has_zero Has.add (fun _ _ h => h.smul _)
    (fun hx hy => by simpa using h _ _ hx hy 1 1)
    (fun t _ hx => by simpa using h _ _ hx hx t 0) hx

end

def LB (k : ℕ) (a : Anchor) := Hamel.extend a.B (Has k 9)
def LD (k : ℕ) (g : Met) := Hamel.extend (D 0) (Has k 9) + kick (Γ g - Γ 0)

section
variable {k : ℕ} {g g' f : Met}

theorem ld9_eq (hf : Has k 9 f) : LD k g f = D g f := by
  unfold LD
  rw [LinearMap.add_apply, extended _ hf, ← kickD, ← D_sub, add_sub_cancel]
  intro u v hu hv s t
  funext x
  exact D_lin s t (reg hu (by norm_num) x) (reg hv (by norm_num) x)

theorem ld_sub : LD k g f - LD k g' f = subD g g' f := by
  simp only [LD, kickD, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

theorem ld_eq (hf : Has k 10 f) : LD k g f = D g f := ld9_eq (hf.lower (by norm_num))

end

theorem Hold.ld (h : Hold k q g) (hs : 0 ≤ s) (hs' : s ≤ q+1)
    {f : ℋ Met} (hf : HasE k 9 f) (hr : Pace true b k s f r) :
    Pace true b k (s-1) (LD k g f) r :=
  (hr.upgrade (fun _ => h.based.D_bound h.ten hs hs' (low hf (by norm_num)))).congr
    (hf.mono fun w => (ld9_eq w).symm)

theorem Haven.ld {k : ℕ} {g f : Met} (h : Haven k g) (hf : Has k 10 f) :
    Has k 9 (LD k g f) :=
  lot ((h.hold.ld (by norm_num) h.hold.ten (Ev.all (hf.lower (by norm_num)))
    (const_O hf)).lower (by norm_num))

variable {n : ℕ}

theorem fuel_ok : (n:ℝ) + 1 ≤ fuel n := by
  unfold fuel; push_cast; linarith

def Station (k : ℕ) (a : Anchor) : Prop := ∃ K, Dock 0 k a K

namespace Station
variable {k : ℕ} {a : Anchor} {u : Vec}

theorem lb_eq (h : Station k a) (hu : Has k 9 u) : LB k a u = a.B u := by
  obtain ⟨_, w⟩ := h
  exact extended (fun _ _ hv hv' =>
    w.B_lin (hv.lower (by norm_num)) (hv'.lower (by norm_num))) hu

theorem raise (h : Station k a) (hu : Has k 9 u) : Has k 10 (LB k a u) := by
  rw [h.lb_eq hu]
  obtain ⟨_, w⟩ := h
  exact (w.B_spec (by norm_num) (by norm_num) hu).1.lower (by norm_num)

theorem lift_spec (h : Station k a) (hu : Has k 9 u) :
    (LB k a u).Symm ∧ LD k a.g (LB k a u) = u := by
  rw [ld_eq (h.raise hu), h.lb_eq hu]
  obtain ⟨_, w⟩ := h
  exact (w.B_spec (by norm_num) (by norm_num) hu).2

end Station

variable {a a' : ℋ Anchor}

theorem station (h : Moored n k a) : Ev (Station k a) :=
  (h.lower (Nat.zero_le _)).elim fun _ w => w.mono (fun i => ⟨_, i⟩)

theorem anchor_hold (h : Moored n k a) (hn : (20:ℝ) ≤ n) : Hold k n a.g :=
  ⟨le_trans (by norm_num) hn, h.based.lower fuel_ok⟩

section

variable {u : ℋ Vec}

theorem lb_pace (h : Moored n k a) (hs : |s| ≤ n+20)
    (hu : HasE k 9 u) (hr : Pace T b k s u r) :
    Pace T b k (s+1) (LB k a u) r :=
  (h.B_pace hs (low hu (by norm_num)) hr).congr
    (((station h).and hu).mono fun w => (w.1.lb_eq w.2).symm)

theorem lb_diff (h : Moored n k a) (h' : Moored n k a')
    (he : Ev (a.e = a'.e)) (hd : Ev (a.d = a'.d))
    {d : ℋ ℝ} (hl : UO k (fuel n) (a.g-a'.g) d)
    (hs : |s| ≤ n+20) (hu : HasE k 9 u) (hr : Pace T b k s u r) :
    Pace T b k (s+1) (LB k a u - LB k a' u) (d*r) := by
  refine (h.B_sub h' he hd hl hs (low hu (by norm_num)) hr).congr ?_
  evt [station h, station h', hu] with a₁ a₂ hu
  rw [a₁.lb_eq hu, a₂.lb_eq hu]

end

/-! ## Safety

The low margins in both tests persist under little-oh changes of the operators.
We use this twice: for safety stability as configurations vary, and for
a low-order criterion to be applied in D. -/

/-- Regularity of a test pair (anchor, metric). -/
structure Seat (k : ℋ ℕ) (a : ℋ Anchor) (g : ℋ Met) : Prop where
  moored : Moored 0 k a
  hold : Hold k 9 g

def test (a : Anchor) (g f : Met) := a.B (subD g a.g f)

def pilot (a : Anchor) (g : Met) (u : Vec) := D g (Z a.g u)

theorem anchor_low (h : Moored 0 k a) : Hold k 9 a.g :=
  ⟨le_rfl, h.based.lower (by norm_num [fuel])⟩

namespace Seat

theorem anchor (h : Seat k a g) : Hold k 9 a.g := anchor_low h.moored

theorem subd (h : Seat k a g) {f : ℋ Met} (hf : HasE k 10 f) :
    HasE k 9 (subD g a.g f) := by
  evt [h.hold.haven, h.anchor.haven, hf] with u v hf
  exact u.kick v (hf.lower (by norm_num))

theorem test_eq (h : Seat k a g) {f : ℋ Met} (hf : HasE k 10 f) :
    Ev (test a g f = LB k a (subD g a.g f)) := by
  evt [station h.moored, h.subd hf] with w v
  exact (w.lb_eq v).symm

theorem test_has (h : Seat k a g) {f : ℋ Met} (hf : HasE k 10 f) :
    HasE k 0.505 (test a g f) := by
  evt [station h.moored, h.subd hf, h.test_eq hf] with w v e
  rw [e]
  exact (w.raise v).lower (by norm_num)

theorem z9 (h : Seat k a g) {u : ℋ Vec} (hu : HasE k 10 u) :
    HasE k 9 (Z a.g u) := by
  evt [h.anchor.haven, hu] with v hu
  exact v.gauge hu

theorem pilot_has (h : Seat k a g) {u : ℋ Vec} (hu : HasE k 10 u) :
    HasE k (-0.495) (pilot a g u) := by
  have hz := h.z9 hu
  exact ((h.hold.based.D_bound h.hold.ten (by norm_num) (by norm_num)
    (low hz (by norm_num)) (big_norm hz)).lower (by norm_num)).has

theorem test_self (h : Seat k a a.g) {f : ℋ Met} (hf : HasE k 10 f) :
    Ev (test a a.g f = 0) := by
  evt [h.test_eq hf] with e
  rw [e, ← D_sub, sub_self, map_zero]

private theorem unbias {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
    {k : ℕ} {f g : F} {t : ℝ} (hf : Has k s f) (hd : Bd k s (g-f) t) :
    Gear.norm k s g ≤ Gear.norm k s f + t ∧ Gear.norm k s f ≤ Gear.norm k s g + t := by
  have b := hf.bd.add hd
  rw [add_sub_cancel] at b
  have c := b.1.bd.sub hd
  rw [sub_sub_cancel] at c
  exact ⟨b.2, c.2⟩

theorem secure_mk (K : ℝ) (hK : 1 ≤ K)
    (ht : ∀ f : ℋ Met, HasE k 10 f →
      Ev (Gear.norm k 0.505 (test a g f) ≤ (1-1/K) * Gear.norm k 0.505 f))
    (hp : ∀ u : ℋ Vec, HasE k 10 u →
      Ev (Gear.norm k 1.505 u ≤ K * Gear.norm k (-0.495) (pilot a g u))) :
    Secure k a.ref g := by
  have t : Ev (∀ f : Met, Has k 10 f →
      Gear.norm k 0.505 (test a g f) ≤ (1-1/K) * Gear.norm k 0.505 f) :=
    Ev.forall_iff.mpr fun f => Ev.imp_iff.mpr (ht f)
  have p : Ev (∀ u : Vec, Has k 10 u →
      Gear.norm k 1.505 u ≤ K * Gear.norm k (-0.495) (pilot a g u)) :=
    Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr (hp u)
  exact ⟨K, (t.and p).mono fun w => ⟨hK, w.1, w.2⟩⟩

theorem persist (h : Seat k a g) (hs : Secure k a.ref g)
    (ht : ∀ f : ℋ Met, HasE k 10 f →
      o k 0.505 (test a' g' f - test a g f) (Gear.norm k 0.505 f))
    (hp : ∀ u : ℋ Vec, HasE k 10 u →
      o k (-0.495) (pilot a' g' u - pilot a g u) (Gear.norm k 1.505 u)) :
    Secure k a'.ref g' := by
  obtain ⟨K, H⟩ := hs
  have hk : 1 ≤ K := Ev.const_iff.mp (H.mono fun h => h.one_le)
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have d : 0 < 1/(2*K) := by positivity
  refine secure_mk (2*K) (by linarith only [hk]) ?_ ?_
  · intro f hf
    evt [H, hf, h.test_has hf, ht f hf _ d] with safe hf w v
    refine (unbias w v).1.trans ((add_le_add_left (safe.cap_bound f hf) _).trans ?_)
    apply le_of_eq
    ring
  · intro u hu
    evt [H, hu, h.pilot_has hu, hp u hu _ d] with safe hu w v
    have b : Gear.norm k 1.505 u ≤ K * (Gear.norm k (-0.495) (pilot a' g' u) +
        1/(2*K)*Gear.norm k 1.505 u) :=
      (safe.gauge u hu).trans (mul_le_mul_of_nonneg_left (unbias w v).2 hk'.le)
    rw [mul_add, ← mul_assoc K (1/(2*K)), show K * (1/(2*K)) = 1/2 by field_simp] at b
    linarith only [b]

end Seat

theorem secure (ha : Moored n k a) : Secure k a.ref a.g := by
  have h0 := ha.lower (Nat.zero_le n)
  have h : Seat k a a.g := ⟨h0, anchor_low h0⟩
  obtain ⟨K, hK, H⟩ := pace_uniform (fun u : Vec => u)
    (fun u => Gear.norm k (-0.495) (pilot a a.g u)) (Has k 10)
    (fun u hu => h0.DZ_coercive hu (big_norm (h.pilot_has hu)))
  refine Seat.secure_mk (K+1) (le_add_of_nonneg_left hK.le) ?_ ?_
  · intro f hf
    evt [h.test_self hf] with e
    rw [e, Gear.norm_zero]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left hK.le))) (Gear.norm_nonneg ..)
  · intro u hu
    evt [H, hu]
    exact (H u hu).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Gear.norm_nonneg ..))

theorem Seat.zlow (h : Seat k a g) {u : ℋ Vec} (hu : HasE k 10 u)
    (hr : O k 1.505 u r) : O k 0.505 (Z a.g u) r :=
  (h.anchor.based.Z_bound h.anchor.ten (by norm_num) (by norm_num)
    (low hu (by norm_num)) hr).lower (by norm_num)

theorem pilot_close (h : Seat k a g) (h' : Seat k a' g')
    (ha : Uo k 9 (Γ a'.g-Γ a.g) 1) (hg : Uo k 9 (Γ g'-Γ g) 1)
    {u : ℋ Vec} (hu : HasE k 10 u) (hr : O k 1.505 u r) :
    o k (-0.495) (pilot a' g' u - pilot a g u) r := by
  have h9 := h.z9 hu
  have h9' := h'.z9 hu
  have bs : Band 4 9 0.505 := ⟨by norm_num, by norm_num, by norm_num⟩
  have zz : o k 0.505 (Z a'.g u-Z a.g u) r :=
    (tiny pushZ.flip bs (hr.lower (by norm_num)) ha).congr <|
      hu.mono fun w => (pushZ_eq (reg w (by norm_num))).symm
  have p := h'.hold.ld (by norm_num) (by norm_num)
    ((h9'.and h9).mono fun w => w.1.sub w.2) zz
  have q := kick_tiny_right bs hg (h.zlow hu hr)
  refine (Pace.add (s := -0.495) (p.lower (by norm_num)) (q.lower (by norm_num))).congr ?_
  evt [h9, h9']
  unfold pilot
  rw [← kickD, ← ld_sub (k := k), map_sub, sub_add_sub_cancel, ld9_eq h9, ld9_eq h9']

theorem test_close (h : Seat k a g) (h' : Seat k a' g')
    (ha : Uo k 9 (Γ a'.g-Γ a.g) 1) (hg : Uo k 9 (Γ g'-Γ g) 1)
    (he : Ev (a'.e = a.e)) (hd : Ev (a'.d = a.d)) (hm : Uo k (fuel 0) (a'.g-a.g) 1)
    {f : ℋ Met} (hf : HasE k 10 f) (hr : O k 0.505 f r) :
    o k 0.505 (test a' g' f - test a g f) r := by
  have bs : Band 4 9 0.505 := ⟨by norm_num, by norm_num, by norm_num⟩
  have lo : |(0.505:ℝ)| ≤ ((0:ℕ):ℝ)+20 := by norm_num
  have h9 := h.subd hf
  have h9' := h'.subd hf
  have j : o k 0.505 (subD g' a'.g f-subD g a.g f) r := by
    refine (kick_tiny_right bs (hg.sub ha) hr).congr ?_
    evt []
    rw [sub_sub_sub_comm, kickD, kickD, map_sub kick, LinearMap.sub_apply]
  have p := lb_pace h'.moored lo ((h9'.and h9).mono fun w => w.1.sub w.2) j
  obtain ⟨t, ht, -, v⟩ := hm.factor
  have q := (lb_diff h'.moored h.moored he hd
    ((pace_big v).rcongr (Ev.all (mul_one _))) lo h9
    (h.hold.kick h.anchor bs hr)).tiny_mul ht hr.nn
  refine ((p.add q).lower (by norm_num)).congr ?_
  evt [h.test_eq hf, h'.test_eq hf] with e e'
  rw [map_sub, sub_add_sub_cancel, e, e']

theorem persist (hs : Secure k a.ref g)
    (hg : Based k 20 g) (hg' : Based k 20 g')
    (ha : Moored 0 k a) (ha' : Moored 0 k a')
    (he : Ev (a.e = a'.e)) (hd : Ev (a.d = a'.d))
    (hab : Uo k (fuel 0) (a.g-a'.g) 1)
    (hgg : Uo k 20 (g-g') 1) :
    Secure k a'.ref g' := by
  have h : Seat k a g := ⟨ha, le_rfl, hg.lower (by norm_num)⟩
  have h' : Seat k a' g' := ⟨ha', le_rfl, hg'.lower (by norm_num)⟩
  have bs := band h.hold.high'
  have A := h'.anchor.gamma_diff h.anchor bs ((flip hab).lower (by norm_num [fuel]))
  have G := h'.hold.gamma_diff h.hold bs ((flip hgg).lower (by norm_num))
  exact h.persist hs
    (fun _ hf => test_close h h' A G (he.mono fun i => i.symm)
      (hd.mono fun i => i.symm) (flip hab) hf (big_norm (low hf (by norm_num))))
    (fun _ hu => pilot_close h h' A G hu (big_norm (low hu (by norm_num))))

section SafetyTest

def smallTest (k : ℕ) (a : Anchor) (g : Met) (K : ℝ) :=
  ∀ f : Met, Gear.Has k 9 f →
    K * Gear.norm k (-0.495) (subD g a.g f) ≤ Gear.norm k 0.505 f

theorem small_sub (ha : Moored 0 k a) {K : ℋ ℝ} (hK : Huge K)
    (hg : Ev (Haven k g)) (ht : Ev (smallTest k a g K))
    {f : ℋ Met} (hf : HasE k 9 f) (hr : O k 0.505 f r) :
    HasE k 9 (subD g a.g f) ∧ o k (-0.495) (subD g a.g f) r := by
  have h9 : HasE k 9 (subD g a.g f) := by
    evt [hg, (anchor_low ha).haven, hf] with hg hb hf
    exact hg.kick hb hf
  refine ⟨h9, ?_⟩
  obtain ⟨M, hM, m⟩ := hr
  intro d hd
  evt [h9, ht, hf, m, hK (M/d)] with h9 ht hf m kbig
  refine ⟨h9.lower (by norm_num), (mul_le_mul_iff_right₀ (div_pos hM hd)).mp ?_⟩
  rw [← mul_assoc _ d r, div_mul_cancel₀ _ hd.ne']
  exact (mul_le_mul_of_nonneg_right kbig (Gear.norm_nonneg ..)).trans
    ((ht f hf).trans m.2)

theorem small_secure (ha : Moored 0 k a) {K : ℋ ℝ} (hK : Huge K)
    (hg : Ev (Haven k g)) (ht : Ev (smallTest k a g K)) :
    Secure k a.ref g := by
  have h : Seat k a a.g := ⟨ha, anchor_low ha⟩
  refine h.persist (secure ha) ?_ ?_
  · intro f hf
    obtain ⟨u, v⟩ := small_sub ha hK hg ht (low hf (by norm_num)) (big_norm (low hf (by norm_num)))
    refine ((lb_pace ha (by norm_num) u v).lower (by norm_num)).congr ?_
    evt [station ha, u, h.test_self hf] with w u e
    rw [e, sub_zero]
    exact w.lb_eq u
  · intro u hu
    refine (small_sub ha hK hg ht (h.z9 hu)
      (h.zlow hu (big_norm (low hu (by norm_num))))).2.congr <|
      Ev.all D_sub.symm

end SafetyTest

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide
