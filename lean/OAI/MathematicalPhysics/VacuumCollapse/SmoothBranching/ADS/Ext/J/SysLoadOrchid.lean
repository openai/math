module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadIris

/-!
# Temporal extraction on a junction

In the junction calculations (ADS jbelt, dstations) two
representations come up:

* Penrose fields using sky rotations to test frequencies.
* Coefficient tables with offset Floquet labels.

Both can be tested for widths, using carriers (see `Warp`).
The widths and frequencies still track through conversion
from one representation to the other, including at a fixed
ink. Here is this equivalence, in a form for loading the
systems. It works also with tensorial data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace Chamber
open scoped XPay

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

/-! ## Coordinatewise analysis -/

/-- A choice of coordinates on the component space. -/
class Grille (E : Type) [AddCommGroup E] [Module KC E] where
  Pin : Type
  small : Finite Pin
  coords : E ≃ₗ[KC] (Pin → KC)

attribute [instance] Grille.small

abbrev KV := Fin 4 → KC

instance {ι : Type} [Finite ι] : Grille (ι → KC) where
  Pin := ι
  small := inferInstance
  coords := .refl ..

instance : Grille KM where
  Pin := Fin 4 × Fin 4
  small := inferInstance
  coords := {
    toFun f i := f i.1 i.2
    invFun g := Matrix.of fun i j => g (i, j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl
  }

instance : Grille KC where
  Pin := Unit
  small := inferInstance
  coords := {
    toFun z _ := z
    invFun g := g ()
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl
  }

/-- Shorthand to streamline section variable elaboration. -/
abbrev TowerKC (E : Type) [AddCommGroup E] [Module K E] [Module KC E] :=
  IsScalarTower K KC E

open Grille
variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
variable [Module KC E] [TowerKC E] [Grille E] [PriceSMul KC E]
variable [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

def tap (i : Pin E) : E →ₗ[KC] KC :=
  (LinearMap.proj i).comp coords.toLinearMap

theorem agree {x y : E} (h : ∀ i, tap i x = tap i y) : x = y :=
  coords.injective (funext h)

theorem tap_pre {i : Pin E} {x : E} (h : tap i x ≠ 0) : x ≠ 0 :=
  fun e => h (by rw [e, map_zero])

theorem tap_ne {x : E} (h : x ≠ 0) : ∃ i, tap i x ≠ 0 := by
  by_contra! g
  exact h (agree fun i => (g i).trans (map_zero _).symm)

theorem tap_hol {X : Type} [Arcs X] {f : X → E} {U : Set X} :
    Hol f U ↔ ∀ i, Hol (fun x => tap i (f x)) U := by
  refine ⟨fun h i => h.linear ((tap i).restrictScalars K), fun h => ?_⟩
  have g : Hol (fun x => coords (f x)) U := hol_pi_iff.mpr h
  exact (g.linear (coords.symm.toLinearMap.restrictScalars K)).congr fun _ _ =>
    coords.symm_apply_apply _

theorem tap_lifts {X S : Type} [Reps X S] {f : X → E} {U : Set X} :
    LiftsOn f U ↔ ∀ i, LiftsOn (fun x => tap i (f x)) U := by
  refine ⟨fun h i => h.linear ((tap i).restrictScalars K), fun h => ?_⟩
  have g : LiftsOn (fun x => coords (f x)) U := .pi h
  exact (g.linear (coords.symm.toLinearMap.restrictScalars K)).congr fun _ _ =>
    coords.symm_apply_apply _

open Classical in
def tabor (i : Pin E) : E := coords.symm (Pi.single i 1)

open Classical in
theorem tap_tabor (i j : Pin E) : tap i (tabor j) = if i = j then 1 else 0 := by
  change coords (coords.symm _) i = _
  rw [LinearEquiv.apply_symm_apply, Pi.single_apply]

theorem tabor_sum [Fintype (Pin E)] (x : E) :
    ∑ i, tap i x • tabor i = x := by
  classical
  apply agree
  intro j
  simp [tap_tabor]

theorem lifts_cscale {X S : Type} [Reps X S] {U : Set X} {f : X → KC} {g : X → E}
    (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun x => f x • g x) U :=
  hf.bilinear hg ((LinearMap.lsmul KC E).restrictScalars₁₂ K K)

theorem hol_cscale {X : Type} [Arcs X] {U : Set X} {f : X → KC} {g : X → E}
    (hf : Hol f U) (hg : Hol g U) :
    Hol (fun x => f x • g x) U :=
  hf.bilinear hg ((LinearMap.lsmul KC E).restrictScalars₁₂ K K)

section
variable {F S : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
variable [Module KC F] [TowerKC F]
variable [Reps F S] [AddCommGroup S] [Module ℝ S] [RepsCart F S]

variable {s : Stage} {b : Book} {m : Ink b.Wave} {δ : K}

private theorem cane_linear
    {T A : Type} [AddCommGroup T] [Module K T] [Prices T] [Arcs T] [Cart T]
    [Module KC T] [TowerKC T]
    [Reps T A] [AddCommGroup A] [Module ℝ A] [RepsCart T A]
    {f : K4 → T}
    (hf : b.Cane s m δ f) (L : T →ₗ[KC] F) : b.Cane s m δ (fun x => L (f x)) := by
  have reg : Reg (fun x => L (f x)) :=
    let ⟨p, h⟩ := hf.reg
    ⟨p, h.lifts.linear (L.restrictScalars K), fun x => (h.hol x).linear (L.restrictScalars K)⟩
  have flo : Flo (b.tine s m δ) (fun x => L (f x)) := by
    intro x y u k hk
    dsimp only
    rw [hf.flo _ _ _ _ hk, map_smul]
  have ne {x} (h : L (f x) ≠ 0) : f x ≠ 0 := fun e => h (by rw [e, map_zero])
  refine ⟨⟨reg, flo, ?_, fun h d r hd hr t =>
    (hf.soft h d r hd hr t).linear (L.restrictScalars K)⟩, fun h =>
      hf.sector (fun e => h (funext fun x => by rw [e]; exact map_zero _))⟩
  intro h
  have g := hf.hard h
  obtain ⟨p, hp⟩ := g.short
  exact ⟨⟨reg, ⟨p, fun _ h => hp _ (ne h)⟩, flo⟩, fun _ h => g.within _ (ne h),
    fun x t => (g.hol x t).linear (L.restrictScalars K)⟩

theorem cane_tap {f : K4 → E} (hf : b.Cane s m δ f) (i) :
    b.Cane s m δ (fun u => tap i (f u)) :=
  cane_linear hf _

theorem tap_cane {f : K4 → E} (hb : b.Bark s)
    (hf : ∀ i, b.Cane s m δ (fun u => tap i (f u))) :
    b.Cane s m δ f := by
  let g : K4 → Matrix (Pin E) Unit KC := fun u => Matrix.of fun i _ => tap i (f u)
  let U : Matrix (Pin E) Unit KC →ₗ[KC] (Pin E → KC) := {
    toFun := fun M i => M i ()
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let L : Matrix (Pin E) Unit KC →ₗ[KC] E := coords.symm.toLinearMap.comp U
  rw [show f = fun u => L (g u) from funext fun _ => (coords.symm_apply_apply _).symm]
  exact cane_linear (hb.matrix.mpr fun i _ => hf i) _

end

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.Bark.vec
    {s : Stage} {b : Book} (hb : b.Bark s)
    {ι : Type} [Finite ι] {m : Ink b.Wave} {δ : K} {f : K4 → ι → KC} :
    b.Cane s m δ f ↔ ∀ i, b.Cane s m δ (fun x => f x i) :=
  ⟨fun h => cane_tap h, tap_cane (f := f) hb⟩

/- For cheap synthesis of scalar actions on cartesian variables:
prefer action from module (assume canonical diamonds). -/

omit [Request] [Design] [Forecast] in
abbrev moduleAction {V : Type} [AddCommGroup V] [Module KC V] : SMul KC V := inferInstance

attribute [local instance 1001] moduleAction

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [FourierTheory] [GenericTheory]
variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {b : Book} {v : Speed b} {l : ℝ} {m n : Ink b.Wave}
variable (A : c.Stock s d G v l)
variable {f g : Mic → E}
variable {u P q : K4} {h r : ℝ}

/-! ## Chart tests

A seal is tested on a chart box. We ask irrespective of the depth
tilt and wake (i.e., on every loom patch). We strip one carrier.
-/

/-- Remove a chart carrier. -/
def bare (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave)
    (f : Mic → E) (z : Mic) :=
  KC.phase (-c.foil s v m z.1 z.2) • f z

def Seal (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (l : ℝ) (m : Ink b.Wave)
    (h : ℝ) (q : K4) (f : Mic → E) :=
  ∀ i, Stamp s l q h (c.OnLoom s b m q) (fun z => tap i (c.bare s v m f z))

theorem Seal.congr (hf : c.Seal s v l m h q f)
    (e : ∀ a z, z ∈ rindBox s h q → f (a, z) = g (a, z)) :
    c.Seal s v l m h q g :=
  fun i => (hf i).congr fun a z mz => by rw [bare, bare, e a z mz]

theorem unbare (f : Mic → E) (z : Mic) :
    KC.phase (c.foil s v m z.1 z.2) • c.bare s v m f z = f z := by
  rw [bare, smul_smul, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_smul]

theorem Seal.active (hf : c.Seal s v l m h q f) (a) (n : f (a, q) ≠ 0) :
    c.OnLoom s b m q := by
  rw [← unbare (c := c) (s := s) (v := v) (m := m) f] at n
  obtain ⟨i, hn⟩ := tap_ne (right_ne_zero_of_smul n)
  exact (hf i).active a hn

theorem Seal.hol (hf : c.Seal s v l m h q f) (a) :
    Hol (c.bare s v m f) (gateBox s h a q) :=
  tap_hol.mpr fun i => (hf i).hol a

namespace Stock
include A

theorem seal_vanish (e : ∀ a z, z ∈ rindBox s h q → f (a, z) = 0) :
    c.Seal s v l m h q f :=
  fun i => A.stamp_vanish fun a z mz => by rw [bare, e a z mz, smul_zero, map_zero]

theorem seal_add (hf : c.Seal s v l m h q f) (hg : c.Seal s v l m h q g) :
    c.Seal s v l m h q (fun z => f z + g z) :=
  fun i => (A.stamp_add (hf i) (hg i)).congr fun _ _ _ => by
    rw [bare, bare, bare, smul_add, map_add]

private theorem stamp_sum {ι : Type} {S : Finset ι} {g : ι → SkyField} {P : Prop}
    (hg : ∀ i, Stamp s l q h P (g i)) :
    Stamp s l q h P (fun z => ∑ i ∈ S, g i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using A.stamp_zero
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using A.stamp_add (hg i) ih

theorem seal_map (L : K4 → E →ₗ[KC] E)
    (hl : ∀ x, Hol (fun z => L z x) (rindBox s h q))
    (hf : c.Seal s v l m h q f) :
    c.Seal s v l m h q (fun z => L z.2 (f z)) := by
  let := Fintype.ofFinite (Pin E)
  intro i
  have t := A.stamp_sum (S := Finset.univ) fun j =>
    A.stamp_scale (tap_hol.mp (hl (tabor j)) i) (hf j)
  refine t.congr fun a z _ => ?_
  let e := c.bare s v m f (a, z)
  calc ∑ j, tap i (L z (tabor j)) * tap j e
    _ = tap i (L z (∑ j, tap j e • tabor j)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by
      rw [tabor_sum]
      unfold e
      rw [bare, bare, map_smul]

theorem seal_scale {g : K4 → K} (hg : Hol g (rindBox s h q))
    (hf : c.Seal s v l m h q f) :
    c.Seal s v l m h q (fun z => g z.2 • f z) := by
  let L (z : K4) : E →ₗ[KC] E := {
    toFun x := g z • x
    map_add' _ _ := smul_add ..
    map_smul' _ _ := smul_comm ..
  }
  have hL (x : E) : Hol (fun z => L z x) (rindBox s h q) := hg.smul (.const x)
  exact A.seal_map L hL hf

theorem seal_sub (hf : c.Seal s v l m h q f) (hg : c.Seal s v l m h q g) :
    c.Seal s v l m h q (fun z => f z - g z) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    A.seal_add hf (A.seal_scale (.const (-1)) hg)

end Stock

/-! ## Penrose extension in sky rotations -/

/-- A shift in the pen and a rotation match. -/
def Drives (s : Stage) (p : K4) (a : Sky) : Prop :=
  (∃ y u k, IntK k ∧ p = shift4 y u k) ∧ a 0 = s.frame.t p ∧ a 1 = s.frame.z p

/-- Synchronized sky reading of a Penrose field. -/
def Taut (s : Stage) {E : Type} (f : Mic → E) :=
  ∀ ⦃p a⦄, Drives s p a → ∀ u b, f (b, u+p) = f (b+a, u)

/-- Orchid: Penrose data on a sleeve, read with rotations,
tested via the final chart. -/
structure Orchid (c : Chamber) (s : Stage) {b : Book} (v : Speed b)
    (r l : ℝ) (m : Ink b.Wave) (f : Mic → E) : Prop where
  lifts : Lifts f
  taut : Taut s f
  mist (a u) : f (a, u) ≠ 0 → Mist s (s.fy r) u
  patch {q : K4} {h : ℝ} : c.Loom s b h q →
    c.Seal s v l m h q (fun z => f (z.1, c.upChart s z.2))

/-! ## Taking off the modulation -/

/-- Nominal phase under sky extension (plus the speed drift). -/
def pivot (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave) (a : Sky) (u : K4) :=
  (b.charge m.word).1 * a 0 + (b.charge m.word).2 * a 1 +
    v.phase s m.word (s.frame.t u + a 0)

/-- Demodulate for sky response readings. -/
def veil (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave) (f : Mic → E) (u : K4)
    (a : Sky) :=
  KC.phase (-pivot s v m a u) • f (a, u)

theorem unveil (u a) :
    KC.phase (pivot s v m a u) • veil s v m f u a = f (a, u) := by
  rw [veil, smul_smul, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_smul]

/-- Time sky. -/
def eraSky (t : K) : Sky := ![t, 0, 0]

@[simp] theorem era_zero : eraSky 0 = 0 := by funext i; fin_cases i <;> rfl

/-- Extract beat data, using just time rotations. -/
def pluck (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave) (f : Mic → E) (i : Beat)
    (u : K4) : E :=
  s.readBeat (fun t => veil s v m f u (eraSky t)) i

theorem pollen_pluck (u : K4) (i : Beat) :
    pollen s v m u (fun t => f (eraSky t, u)) i = pluck s v m f i u := by
  unfold pollen pluck veil pivot
  change _ = s.readBeat (fun t => KC.phase
    (-((b.charge m.word).1*t + (b.charge m.word).2*0 + v.phase s m.word (s.frame.t u+t))) •
      f (eraSky t, u)) i
  simp only [mul_zero, add_zero]

theorem tap_pluck (u : K4) (j : Pin E) (i : Beat) :
    tap j (pluck s v m f i u) =
      s.readBeat (fun t => tap j (veil s v m f u (eraSky t))) i :=
  s.map_readBeat ..

/-! ### Thin signals

For every pin the demodulated sky response depends only on
time and is a beat signal. We separate this out since it
works even without support in the sleeve.
-/

def Swell (s : Stage) {b : Book} (v : Speed b) (l : ℝ) (m : Ink b.Wave) (f : Mic → E) :=
  ∀ u j, Thin s l (fun a => tap j (veil s v m f u a))

theorem Swell.sound (hf : Swell s v l m f) (u : K4) (j : Pin E) :
    s.Faint l (fun t => tap j (veil s v m f u (eraSky t))) :=
  thin_faint (hf u j)

theorem bare_veil (q a) :
    c.bare s v m (fun z => f (z.1, c.upChart s z.2)) (a, q) =
      KC.phase (-c.skin s (flag s b m) q) • veil s v m f (c.upChart s q) a := by
  rw [bare, veil, smul_smul, ← KC.phase_add, ← neg_add, foil_eq, pivot, ← add_assoc, ← add_assoc]
  rfl

namespace Stock
include A

theorem swell (hr : garthFee s ≤ s.fy r) (hf : c.Orchid s v r l m f) :
    Swell s v l m f := by
  intro u j
  by_cases e : ∀ a, f (a, u) = 0
  · exact thin_congr (A.thin_const 0) (fun _ => by rw [veil, e, smul_zero, map_zero])
  push Not at e
  obtain ⟨_, n⟩ := e
  have p := mist_mono (hf.mist _ _ n) hr
  let q := c.downChart s u
  refine thin_congr (A.thin_mul (A.thin_const (KC.phase (c.skin s (flag s b m) q)))
    (hf.patch (A.mist_patch p) j).thin) ?_
  intro a
  dsimp only [q]
  rw [bare_veil, A.up_down (Quay.mist_pen p), map_smul, smul_eq_mul,
    ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

theorem pluck_allowed (hf : Swell s v l m f) (i : Beat)
    (hn : pluck s v m f i ≠ 0) : s.Allows l i := by
  by_contra g
  exact hn (funext fun u => agree fun j => by
    rw [tap_pluck, Pi.zero_apply, map_zero]
    exact of_not_not fun e => g (A.ear.read_allowed A.full (hf.sound _ _) e))

theorem synth_pluck (hf : Swell s v l m f) (u a) :
    s.synth (fun i => pluck s v m f i u) (a 0) = veil s v m f u a := by
  refine agree fun j => ?_
  rw [s.map_synth]
  simp only [tap_pluck, A.ear.synth_read A.full (hf.sound u j)]
  exact thin_at (hf u j) rfl

theorem pour_pluck (hf : Swell s v l m f) (u : K4) :
    v.pour s m (pluck s v m f) u = f (0, u) := by
  calc
    _ = KC.phase (pivot s v m 0 u) • s.synth (fun i => pluck s v m f i u) ((0 : Sky) 0) := by
      simp [pivot, Stage.synth, Speed.pour]
    _ = _ := by rw [A.synth_pluck hf, unveil]

end Stock

/-! ### Shift equations -/

def hitch (b : Book) (m : Ink b.Wave) (a : Sky) :=
  (b.charge m.word).1 * a 0 + (b.charge m.word).2 * a 1

theorem pivot_shift {p : K4} {a : Sky} (e : Drives s p a) (u : K4) (d : Sky) :
    pivot s v m (d+a) u = pivot s v m d (u+p) + hitch b m a := by
  have te : s.frame.t (u+p) = s.frame.t u + a 0 := by
    rw [e.2.1]
    simp only [Frame.t, Pi.add_apply]; ring
  simp only [pivot, hitch, Pi.add_apply, te, add_comm (d 0) (a 0),
    add_assoc (s.frame.t u)]
  ring

theorem taut_iff :
    Taut s f ↔ ∀ p a, Drives s p a → ∀ u d,
      veil s v m f (u+p) d = KC.phase (hitch b m a) • veil s v m f u (d+a) := by
  constructor
  · intro ht p a e u d
    rw [veil, veil, smul_smul, ← KC.phase_add, pivot_shift e, neg_add_rev, add_neg_cancel_left,
      ht e]
  · intro h p a e u d
    rw [← unveil (v := v) (m := m) (s := s) (f := f) (u+p), h _ _ e, smul_smul, ← KC.phase_add,
      ← pivot_shift e, unveil]

private theorem ph_eq (x y k : K) (a : Sky) (e : Drives s (shift4 x y k) a) (δ : K) :
    ph (b.tine s m δ) x y k = KC.phase (hitch b m a + δ * a 0) := by
  rw [ph, hitch, e.2.1, e.2.2]
  congr 1
  simp only [Book.tine, Frame.lab, b.strand_fst, b.strand_snd, Label.b, Label.q, Label.ell,
    Frame.t, Frame.z, shift4]
  simp
  ring

theorem drive_flo {g : K4 → E} {δ : K} :
    Flo (b.tine s m δ) g ↔ ∀ p a, Drives s p a → ∀ u,
      g (u+p) = KC.phase (hitch b m a + δ * a 0) • g u := by
  constructor
  · intro hf p a e u
    obtain ⟨x, y, k, hk, rfl⟩ := e.1
    rw [hf u x y k hk, ph_eq _ _ _ _ e]
  · intro hf u x y k hk
    let p := shift4 x y k
    let a : Sky := ![s.frame.t p, s.frame.z p, 0]
    have e : Drives s p a := ⟨⟨_, _, _, hk, rfl⟩, rfl, rfl⟩
    rw [ph_eq _ _ _ _ e]
    exact hf p a e u

namespace Stock
include A

theorem read_shift {f : Sky → KC} (hf : Thin s l f) (a : Sky) (i : Beat) :
    s.readBeat (fun t => f (eraSky t + a)) i =
      KC.phase (s.sound i * a 0) • s.readBeat (fun t => f (eraSky t)) i := by
  obtain ⟨g, h, e⟩ := hf
  simp only [e, Pi.add_apply]
  unfold Stage.readBeat
  split
  · exact A.ear.pick_translate _ h.lifts h.periodic (A.stage.sound_mesh i)
  · exact (smul_zero _).symm

theorem pluck_flo (hf : Swell s v l m f) (ht : Taut s f) (i : Beat) :
    Flo (b.tine s m (s.sound i)) (pluck s v m f i) := by
  refine drive_flo.mpr fun p a e u => agree fun j => ?_
  rw [map_smul, tap_pluck, tap_pluck]
  simp only [(taut_iff (m := m) (v := v)).mp ht p a e u, map_smul]
  rw [s.readBeat_smul, KC.phase_add, ← smul_smul]
  exact congrArg _ (A.read_shift (hf u j) _ _)

end Stock

/-! ### Liftability -/

section

variable {I T : Type} [Reps I T] {U : Set I}

theorem frame_t_lifts (s : Stage) {u : I → K4} (hu : LiftsOn u U) :
    LiftsOn (fun x => s.frame.t (u x)) U :=
  .add (.mul (.const _) (hu.apply 0)) (.mul (.const _) (hu.apply 3))

theorem era_lifts : Lifts eraSky := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact .id
  · exact .const _
  · exact .const _

namespace Stock
include A

variable {M : I → Ink b.Wave} {a : I → Sky} {u : I → K4} {i : I → Beat}

theorem pivot_lifts (hm : LiftsOn M U) (ha : LiftsOn a U) (hu : LiftsOn u U) :
    LiftsOn (fun x => pivot s v (M x) (a x) (u x)) U := by
  have h := hm.ink_word.post A.book.lifts_charge
  exact ((h.fst.mul (ha.apply 0)).add (h.snd.mul (ha.apply 1))).add
    ((hm.ink_word.pair ((frame_t_lifts s hu).add (ha.apply 0))).post A.motion.lifts_phase)

open Classical in
theorem read_lifts {g : I → K → E} (hg : Lifts (Function.uncurry g)) (hi : Lifts i) :
    Lifts (fun x => s.readBeat (g x) (i x)) := by
  refine (hi.post A.ear.guard_lifts).if_then_else ?_ (.const _)
  apply LiftsOn.integralZ_finite
  have ht : Lifts (fun x : I × K => s.period * x.2) := .mul (.const _) (.snd .id)
  exact (lifts_cscale (((LiftsOn.id.fst.post (s.lifts_sound hi)).mul ht).neg.phase)
    ((LiftsOn.id.fst.pair ht).post hg)).mono (Set.subset_univ _)

theorem pluck_lifts {f : I → Mic → E} (hf : Lifts (Function.uncurry f))
    (hm : Lifts M) (hi : Lifts i) (hu : Lifts u) :
    Lifts (fun x => pluck s v (M x) (f x) (i x) (u x)) := by
  have ha : Lifts (fun z : I × K => eraSky z.2) := LiftsOn.id.snd.post era_lifts
  have hz : Lifts (fun z : I × K => u z.1) := LiftsOn.id.fst.post hu
  exact A.read_lifts (lifts_cscale
    (A.pivot_lifts (LiftsOn.id.fst.post hm) ha hz).neg.phase
    ((LiftsOn.id.fst.pair (ha.pair hz)).post hf)) hi

end Stock
end

/-! ### Holomorphy under extraction -/

theorem read_hol {T : Type} [Arcs T] {U : Set T} {g : T → K → E}
    (hg : ∀ t, Hol (fun x => g x t) U) (hl : ∀ x ∈ U, Lifts (g x)) (i : Beat) :
    Hol (fun x => s.readBeat (g x) i) U := by
  by_cases e : s.Guard i
  · simp only [Stage.readBeat, ite_eq_left e]
    refine hol_integralZ (fun _ _ => hol_cscale (.const _) (hg _)) (fun x hx => ?_)
    have t : Lifts (fun z => s.period * z) := .mul (.const _) .id
    exact ((lifts_cscale (((LiftsOn.const _).mul t).neg.phase) (t.post (hl x hx))).mono
      (Set.subset_univ _)).integrableZ
  · simp only [Stage.readBeat, ite_eq_right e]
    exact .const _

theorem pluck_ne (i u) (hn : pluck s v m f i u ≠ 0) :
    ∃ a, f (a, u) ≠ 0 := by
  by_contra! g
  apply hn
  simp only [pluck, veil, g, smul_zero, s.readBeat_zero]

theorem Orchid.pluck_mist (hf : c.Orchid s v r l m f) (i) :
    s.Misted r (pluck s v m f i) :=
  fun _ hn =>
    let ⟨_, n⟩ := pluck_ne _ _ hn
    hf.mist _ _ n

namespace Stock
include A

theorem pluck_laced (hf : c.Orchid s v r l m f) (i : Beat) (j : Pin E) :
    c.Laced s b m (fun u => tap j (pluck s v m f i u)) where
  active p hn :=
    let ⟨_, n⟩ := pluck_ne _ _ (tap_pre hn)
    (hf.patch p).active _ n
  hol {q h} p := by
    let F := c.bare s v m (fun z => f (z.1, c.upChart s z.2))
    let g (z) (t) := tap j (F (eraSky t, z))
    have hg (t) : Hol (fun z => g z t) (rindBox s h q) :=
      ((hf.patch p j).hol (eraSky t)).comp (.pair (.const _) .id)
        (fun _ hz => ⟨mem_disc_self, hz⟩)
    have hl (z) (hz : z ∈ rindBox s h q) : Lifts (g z) :=
      (thin_faint (hf.patch (p.move A.stage hz) j).thin).lifts
    refine (read_hol (s := s) hg hl i).congr fun z _ => ?_
    rw [spun]
    dsimp only [g, F]
    rw [tap_pluck]
    simp only [bare_veil, map_smul]
    rw [s.readBeat_smul, smul_eq_mul]

theorem stirred_sound {i : Beat} (hi : s.Allows l i) :
    Stirred s (s.sound i) := by
  have h := A.stage.price_sound (hi.mono A.last).2
  exact h.mono (by unfold Params.lastBand Params.fy; exact le_of_eq (by ring))

/-- Decode a Penrose sky field into lit profiles. -/
theorem pluck_spray (hr : garthFee s ≤ s.fy r)
    (hf : c.Orchid s v r l m f) (hc : f ≠ 0 → m.card ≤ s.armCap) :
    b.Spray s r l m (pluck s v m f) := by
  have hl : Lifts (Function.uncurry (pluck s v m f)) :=
    A.pluck_lifts (LiftsOn.id.snd.post hf.lifts) (.const _) (.fst .id) (.snd .id)
  have hw := A.swell hr hf
  refine ⟨hl, A.pluck_allowed hw, fun i => tap_cane A.bark (fun j => ?_), hf.pluck_mist⟩
  by_cases z : pluck s v m f i = 0
  · simp only [z, Pi.zero_apply, map_zero]; exact A.bark.zero ..
  have hi := A.pluck_allowed hw i z
  have h : f ≠ 0 := by
    intro e
    apply z
    exact funext fun u => of_not_not fun hn =>
      let ⟨_, n⟩ := pluck_ne _ _ hn
      n (by rw [e]; rfl)
  refine A.laced_cane (hc h) (A.stirred_sound hi)
    (((LiftsOn.const i).pair LiftsOn.id).post (tap_lifts.mp hl j))
    ?_ (fun _ hn => (hf.pluck_mist _ _ (tap_pre hn)).mono hr) (A.pluck_laced hf i j)
  intro X x y k e
  dsimp only
  rw [A.pluck_flo hw hf.taut i X x y k e, map_smul]

end Stock

/-! ## Conversely: synthesize and restore modulation -/

/-- Sky extension of an encoded Spray. -/
def bloom (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave)
    (w : Beat → K4 → E) (z : Mic) :=
  KC.phase (pivot s v m z.1 z.2) • s.synth (fun i => w i z.2) (z.1 0)

variable {w : Beat → K4 → E}

theorem bloom_zero (u) : bloom s v m w (0, u) = v.pour s m w u := by
  simp [bloom, pivot, Stage.synth, Speed.pour]

theorem veil_bloom (u a) :
    veil s v m (bloom s v m w) u a = s.synth (fun i => w i u) (a 0) := by
  rw [veil, bloom, smul_smul, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_smul]

theorem bloom_ne {a : Sky} (hn : bloom s v m w (a, u) ≠ 0) : ∃ i, w i u ≠ 0 := by
  by_contra! g
  apply hn
  simp only [bloom, g, s.synth_zero, smul_zero]

theorem bloom_taut (v : Speed b) (hw : b.Spray s r l m w) :
    Taut s (bloom s v m w) := by
  apply (taut_iff (v := v) (m := m)).mpr
  intro p a e u d
  rw [veil_bloom, veil_bloom, Stage.synth, Stage.synth]
  rw [← integralZ_csmul]
  refine integralZ_congr fun i _ => ?_
  rw [drive_flo.mp (hw.cane i).flo _ _ e, smul_smul, smul_smul,
    ← KC.phase_add, ← KC.phase_add, Pi.add_apply, mul_add, add_left_comm]

theorem bloom_mist (hw : b.Spray s r l m w) {a}
    (hn : bloom s v m w (a, u) ≠ 0) : Mist s (s.fy r) u :=
  let ⟨i, n⟩ := bloom_ne hn
  hw.stored i u n

theorem bare_bloom (j : Pin E) (z : Mic) :
    tap j (c.bare s v m (fun z => bloom s v m w (z.1, c.upChart s z.2)) z) =
      s.synth (fun i => c.spun s b m (fun u => tap j (w i u)) z.2) (z.1 0) := by
  cases z
  rw [bare_veil, veil_bloom, map_smul, s.map_synth, ← s.synth_smul]
  rfl

namespace Stock
include A

theorem synth_lifts {I T : Type} [Reps I T] {g : I → Beat → E} {t : I → K}
    (hg : Lifts (Function.uncurry g)) (ht : Lifts t) :
    Lifts (fun i => s.synth (g i) (t i)) :=
  LiftsOn.integralZ_finite ((lifts_cscale
    ((s.lifts_sound (.snd .id)).mul (LiftsOn.id.fst.post ht)).phase hg).mono
      (Set.subset_univ _))

theorem bloom_lifts {I T : Type} [Reps I T] {w : I → Beat → K4 → E}
    {M : I → Ink b.Wave} {z : I → Mic}
    (hw : Lifts (fun p : I × Beat × K4 => w p.1 p.2.1 p.2.2))
    (hm : Lifts M) (hz : Lifts z) :
    Lifts (fun i => bloom s v (M i) (w i) (z i)) :=
  lifts_cscale (A.pivot_lifts hm hz.fst hz.snd).phase
    (A.synth_lifts ((LiftsOn.id.fst.pair (LiftsOn.id.snd.pair
      (LiftsOn.id.fst.post hz.snd))).post hw) (hz.fst.apply _))

/-- A single beat in sky. -/
private theorem stampable_wave {i : Beat} (hi : s.Allows l i) :
    Thin s l (fun a => KC.phase (s.sound i * a 0)) ∧
      ∀ a, Hol (fun z : Sky => KC.phase (s.sound i * z 0)) (disc s.rindTurn a) :=
  ⟨⟨_, A.ear.wave hi, fun _ => rfl⟩, fun a =>
    phase_hol_lin (A.stirred_sound hi) (.apply .id 0) (a 0)
      (fun _ mz => mem_disc.mpr
        (((mem_disc.mp mz).apply 0).mono (by xpay s.weight_pos [])))⟩

theorem stamp_beats {P : Prop} {g : Beat → SkyField}
    (hg : ∀ i, Stamp s l q h P (g i))
    (hl : ∀ y, Lifts (fun z : Beat × Sky => g z.1 (z.2, y))) :
    Stamp s l q h P (fun z => ∫ᶻ i, g i z ∂s.beats) where
  active a hn := by
    by_contra f
    have e (i) : g i (a, q) = 0 := of_not_not fun n => f ((hg i).active _ n)
    apply hn; simp only [e, integralZ_zero]
  thin := A.thin_integral ((hl q).mono (Set.subset_univ _)) (fun i _ => (hg i).thin)
  hol a := hol_integralZ (fun i _ => (hg i).hol a) fun z _ =>
    ((LiftsOn.id.pair (.const z.1)).post (hl z.2)).integrableZ

theorem bloom_orchid (hw : b.Spray s r l m w) (hc : w ≠ 0 → m.card ≤ s.armCap) :
    c.Orchid s v r l m (bloom s v m w) where
  lifts := A.bloom_lifts (LiftsOn.id.snd.post hw.lifts) (.const _) .id
  taut := bloom_taut _ hw
  mist _ _ := bloom_mist hw
  patch {q h} p j := by
    simp only [bare_bloom]
    refine A.stamp_beats (fun i => ?_) ?_
    · by_cases e : w i = 0
      · exact A.stamp_vanish (fun _ _ _ => by
          simp only [spun, e, Pi.zero_apply, map_zero, mul_zero, smul_zero])
      have a := hw.allowed i e
      have laced := A.cane_laced (hc fun z => e (by rw [z]; rfl))
        (A.stirred_sound a) (cane_tap (hw.cane i) j)
      obtain ⟨g, k⟩ := A.stampable_wave a
      exact ⟨fun _ n => laced.active p
          (right_ne_zero_of_mul (right_ne_zero_of_smul n)),
        A.thin_mul g (A.thin_const (c.spun s b m (fun u => tap j (w i u)) q)),
        fun b => ((k b).comp (.fst .id) (fun _ hz => hz.1)).mul
          ((laced.hol p).comp (.snd .id) (fun _ hz => hz.2))⟩
    · exact fun y =>
        ((s.lifts_sound (.fst .id)).mul (LiftsOn.id.snd.apply _)).phase.mul
          ((LiftsOn.const (KC.phase (-c.skin s (flag s b m) y))).mul
            ((LiftsOn.id.fst.pair (.const (c.upChart s y))).post (tap_lifts.mp hw.lifts j)))

end Stock

/-! ## Earnings and stability -/

variable {p t : ℝ} {v' : Speed b}

theorem pour_bound (hw : b.Spray s r l m w) (hp : ∀ i, Price p (w i u)) :
    Price (p - s.fy 1) (∫ᶻ i, w i u ∂s.beats) :=
  (s.price_beats ((LiftsOn.id.pair (.const u)).post hw.lifts) (fun i _ => hp i)).mono
    (sub_le_sub_left (by xpay s.weight_pos []) _)

theorem pour_price (hw : b.Spray s r l m w) (hp : Price p w) :
    Price (p - s.fy 1) (v.pour s m w) :=
  fun _ => by
    rw [Speed.pour, ← zero_add (p - _)]
    exact (Price.phase _).smul (pour_bound hw (fun i => hp i _))

theorem pour_lip (hw : b.Spray s r l m w) (hp : Price p w)
    (e : PhaseNear s v v' m t) :
    Price (p + t - s.fy 1) (v.pour s m w - v'.pour s m w) :=
  fun _ => by
    rw [Pi.sub_apply, Speed.pour, Speed.pour, ← sub_smul, add_comm p t, add_sub_assoc]
    exact (e _).smul (pour_bound hw (fun i => hp i _))

theorem read_price {g : K → E} (hl : Lifts g) (hp : Price p g) :
    Price p (s.readBeat g) := by
  intro i
  unfold Stage.readBeat
  split
  swap; · exact .zero
  unfold Clk.pick
  have t : Lifts (fun z => s.period * z) := .mul (.const _) .id
  rw [← zero_add p]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    ((lifts_cscale (((LiftsOn.const _).mul t).neg.phase) (t.post hl)).mono
      (Set.subset_univ _)) ?_
  intro x _
  rw [← zero_add p]
  exact (Price.phase _).smul (hp _)

namespace Stock
include A

theorem veil_lifts (hl : Lifts (fun a => f (a, u))) :
    Lifts (fun t => veil s v m f u (eraSky t)) :=
  lifts_cscale (A.pivot_lifts (.const _) era_lifts (.const _)).neg.phase
    (era_lifts.post hl)

theorem pluck_price (hl : ∀ u, Lifts (fun a => f (a, u))) (hp : Price p f) :
    Price p (pluck s v m f) :=
  fun i u => read_price (A.veil_lifts (hl u))
    (fun _ => by rw [← zero_add p]; exact (Price.phase _).smul (hp _)) i

theorem pluck_lip (hl : ∀ u, Lifts (fun a => f (a, u))) (hp : Price p f)
    (hv : v'.Valid s l) (e : PhaseNear s v v' m t) :
    Price (p+t) (pluck s v m f - pluck s v' m f) := by
  let B : c.Stock s d G v' l := { A with speed := hv }
  intro i u
  rw [Pi.sub_apply, Pi.sub_apply, pluck, pluck, ← s.readBeat_sub]
  refine read_price ((A.veil_lifts (hl u)).sub (B.veil_lifts (hl u))) ?_ i
  intro x
  dsimp only
  rw [veil, veil, ← sub_smul, add_comm p t]
  refine Price.smul ?_ (hp _)
  rw [pivot, pivot, ← KC.conj_phase, ← KC.conj_phase, ← map_sub]
  apply Price.conj
  rw [KC.phase_add, KC.phase_add _ (v'.phase ..), ← mul_sub, ← zero_add t]
  exact (Price.phase _).mul (e _)

end Stock

/-! ## Symmetries -/

open scoped ComplexConjugate

theorem read_conj {f : K → KC} (i) :
    conj (s.readBeat f i) = s.readBeat (fun t => conj (f t)) (-i) := by
  by_cases h : s.Guard i
  · rw [Stage.readBeat, Stage.readBeat, ite_eq_left h, ite_eq_left ((guard_neg _ _).mpr h)]
    simp [Clk.pick, conj_integral, KC.conj_phase, s.sound_neg]
  · rw [Stage.readBeat, Stage.readBeat, ite_eq_right h, ite_eq_right (mt (guard_neg _ _).mp h), map_zero]

theorem pluck_conj (e : ∀ a j, conj (tap j (f (a, u))) = tap j (g (a, u))) (i j) :
    conj (tap j (pluck s v m f i u)) = tap j (pluck s v m.flip g (-i) u) := by
  rw [tap_pluck, tap_pluck, read_conj]
  have h (a) : pivot s v m.flip a u = -pivot s v m a u := by
    simp only [pivot, Ink.word_flip, Book.charge_neg, Prod.fst_neg, Prod.snd_neg, v.phase_neg,
      neg_mul, neg_add]
  simp only [veil, h, map_smul, smul_eq_mul, map_mul, KC.conj_phase, e]

theorem pluck_sym {f : Mic → KM} (h : ∀ z, (f z).IsSymm) (i) :
    SymF (pluck s v m f i) := by
  intro u
  apply Matrix.IsSymm.ext
  intro x y
  change tap (E := KM) (y, x) (pluck s v m f i u) = tap (E := KM) (x, y) (pluck s v m f i u)
  rw [tap_pluck, tap_pluck]
  have e (z) : tap (E := KM) (y, x) (f z) = tap (E := KM) (x, y) (f z) := (h z).apply ..
  simp only [veil, map_smul, e]

theorem pour_sym {w : Beat → MF} (h : ∀ i, SymF (w i)) :
    SymF (v.pour s m w) := by
  intro u
  rw [Speed.pour]
  apply Matrix.IsSymm.smul
  refine Matrix.IsSymm.ext fun x y => ?_
  rw [ij_sum, ij_sum]
  exact integralZ_congr fun i _ => (h i u).apply ..

/-! ## Moving around the sky -/

variable {a : Sky}

/-- Synchronization in the pen sleeve. -/
def TautHere (s : Stage) {E : Type} (f : Mic → E) :=
  ∀ ⦃p a⦄, Drives s p a → ∀ {u}, u ∈ s.U → ∀ b, f (b, u+p) = f (b+a, u)

/-- With periodicity, field can be mounted. -/
def Float (s : Stage) {E : Type} (f : Mic → E) :=
  TautHere s f ∧ ∀ ⦃a⦄, Period s a → ∀ {u}, u ∈ s.U → f (a, u) = f (0, u)

namespace Drives

theorem two (e : Drives s P a) : P 2 = 0 := by
  obtain ⟨_, _, _, _, rfl⟩ := e.1
  rfl

theorem three (e : Drives s P a) : T.Glide.Turn (P 3) := by
  obtain ⟨_, _, z, h, rfl⟩ := e.1
  change IntK (2*K.pi*z/(2*K.pi))
  rwa [mul_div_cancel_left₀ _ (mul_pos (by norm_num) K.pi_pos).ne']

theorem here (e : Drives s P a) : u + P ∈ s.U ↔ u ∈ s.U := by
  change High _ (s.α * _) ↔ _
  rw [Pi.add_apply, e.two, add_zero]
  rfl

theorem overlap (e : Drives s P a) (hs : s.Valid) :
    s.overlapCoord (u + P) = s.overlapCoord u := by
  obtain ⟨_, _, z, h, rfl⟩ := e.1
  change (u 2 + 0) / s.frame.ξ (u 3 + 2*K.pi*z) = _
  rw [add_zero, mul_comm _ z, hs.frame.plane.ξ_reg.periodic _ _ h]
  rfl

end Drives

namespace Quay
variable (B : c.Quay s d G)
include B

theorem rotate (hu : u ∈ s.U) (e : Drives s P a) :
    c.pen s (u+P) = a.turn.pos (c.pen s u) := by
  rw [B.proper.kit.pen_shift hu e.two e.three, turn_pos, e.2.1, e.2.2]

theorem depth_shift (hu : u ∈ s.U) (e : Drives s P a) :
    c.depth s (u+P) = c.depth s u := by
  rw [depth, B.rotate hu e, B.level_turn]
  rfl

theorem drives (a : Sky) : ∃ P, Drives s P a := by
  let z : K4 := ![a 0, a 1, 0, 0]
  obtain ⟨P, t⟩ : ∃ P, s.frame.move P = z := ⟨_, step_back B.proper.valid.frame z⟩
  have h : s.frame.α * P 2 = 0 := congrFun t 2
  have e : P 3 = 0 := congrFun t 3
  refine ⟨P, ⟨P 0, P 1, 0, IntK.zero, ?_⟩, (congrFun t 0).symm, (congrFun t 1).symm⟩
  funext i; fin_cases i
  · rfl
  · rfl
  · exact (mul_eq_zero.mp h).resolve_left (alpha_pos s).ne'
  · exact e.trans (mul_zero _).symm

theorem deck_drive (ax : IntK s.axial) (h : s.PenDeck P) :
    ∃ a, Drives s P a ∧ Period s a := by
  obtain ⟨e, t, z⟩ := (B.proper.kit.penDeck_iff P).mp h
  refine ⟨![0, s.frame.z P, 0], ⟨e, t.symm, rfl⟩, ?_, ?_⟩
  · change IntK (s.mesh * 0 / _)
    rw [mul_zero, zero_div]
    exact IntK.zero
  · rw [mul_div_assoc]
    exact ax.mul z

end Quay

namespace Stock

private theorem pay_turn {x t ω : K} (hx : 0 < x) (hω : IntK (ω / x))
    (ht : IntK (x*t / (2*K.pi))) : KC.phase (ω*t) = 1 := by
  have e : 2*K.pi * ((ω / x) * (x*t / (2*K.pi))) = ω*t := by
    rw [mul_left_comm, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'),
      ← mul_assoc, div_mul_cancel₀ _ hx.ne']
  rw [← e]
  exact (hω.mul ht).wave_eq_one

include A

theorem sky_step (ha : Period s a) :
    ∃ k, IntK k ∧ a 0 = s.period * k := by
  refine ⟨_, ha.1, ?_⟩
  unfold Clk.period
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ A.stage.clk.mesh_pos.ne',
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]

theorem pivot_turn (ha : Period s a) :
    KC.phase (pivot s v m a u) = KC.phase (pivot s v m 0 u) := by
  have t := A.laws.charge_mesh m.word
  obtain ⟨k, hk, e⟩ := A.sky_step ha
  rw [pivot, KC.phase_add, KC.phase_add,
    pay_turn A.stage.clk.mesh_pos t.1 ha.1, pay_turn A.stage.clk.axial_pos t.2 ha.2, e]
  simpa only [pivot, Pi.zero_apply, mul_zero, zero_add, add_zero, one_mul]
    using A.motion.periodic m.word (s.frame.t u) k hk

theorem floats (hr : garthFee s ≤ s.fy r) (hf : c.Orchid s v r l m f) : Float s f := by
  refine ⟨fun _ _ e u _ => hf.taut e u, ?_⟩
  intro a ha u _
  obtain ⟨k, hk, e⟩ := A.sky_step ha
  have h : veil s v m f u a = veil s v m f u 0 := by
    refine agree fun j => ?_
    obtain ⟨g, h, z⟩ := A.swell hr hf u j
    dsimp only at z
    rw [z, z, e, Pi.zero_apply]
    simpa only [zero_add] using h.periodic 0 k hk
  rw [← unveil (s := s) (v := v) (m := m) (f := f) u a, h, A.pivot_turn ha, unveil]

end Stock

/-! ## Cartesian width interface -/

/-- The wake version for Cartesian fields. -/
def Decked (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (l : ℝ)
    (m : Ink b.Wave) (f : Mic → E) :=
  ∀ i, c.Rind s v l m (fun z => tap i (f z))

theorem Decked.edge (hf : c.Decked s v l m f) (p : c.Lip s b h q) :
    c.Seal s v l m h q (fun z => f (z.1, c.ann.chart z.2)) :=
  fun i => ((hf i).stamp p).congr fun _ _ _ => by rw [bare, map_smul]; rfl

namespace Stock
include A

theorem decked (hf : ∀ q h, c.Lip s b h q →
    c.Seal s v l m h q (fun z => f (z.1, c.ann.chart z.2))) :
    c.Decked s v l m f :=
  fun i => A.rind (fun q h p =>
    (hf q h p i).congr fun _ _ _ => by rw [bare, map_smul]; rfl)

/-- Reading a coarse unstripped width off the patch tests. -/
theorem seal_coarse
    (hf : ∀ q, c.Loom s b (patchMax s) q →
      c.Seal s v l m (patchMax s) q f)
    (hc : m.card ≤ s.armCap) (p : c.Loom s b (patchMax s) q) :
    Hol f (disc (corn s) a ×ˢ disc (chaff s) q) := by
  by_cases hs : b.Sector s m
  · have hb := A.bud hs hc
    refine (hol_cscale ((hb.foil_rough_phase p.mem).mono
      (Set.prod_mono (disc_anti (by xpay s.weight_pos []))
        (disc_anti (by xpay s.weight_pos []))))
      (((hf q p).hol a).mono (Set.prod_mono
        (disc_anti (by xpay s.weight_pos [])) chaff_box))).congr fun _ _ => unbare _ _
  · refine (Hol.const 0).congr fun z mz => ?_
    exact (of_not_not fun n => hs ((hf _ (p.move A.stage (chaff_box mz.2))).active _ n).1).symm

end Stock

/-! ## Working in the sleeve

Here one first constructs just the width test on wake boxes.
Then to clip off to an orchid it suffices to have support where
this width means all test boxes.
-/

/-- Widths on Penrose data before enforcing full-width cutoff. -/
structure Frond (c : Chamber) (s : Stage) {b : Book} (v : Speed b)
    (l : ℝ) (m : Ink b.Wave) (f : Mic → E) : Prop where
  lifts : LiftsOn f (Set.univ ×ˢ s.U)
  taut : TautHere s f
  edge {q : K4} {h : ℝ} : c.Lip s b h q →
    c.Seal s v l m h q (fun z => f (z.1, c.upChart s z.2))

open Classical in
def clipPen (s : Stage) {E : Type} [Zero E] (f : Mic → E) (z : Mic) :=
  if z.2 ∈ s.U then f z else 0

theorem clip_pen (hu : u ∈ s.U) : clipPen s f (a, u) = f (a, u) :=
  ite_eq_left hu

theorem clip_pen_ne (hn : clipPen s f (a, u) ≠ 0) : u ∈ s.U ∧ f (a, u) ≠ 0 := by
  by_cases hu : u ∈ s.U
  · rw [clip_pen hu] at hn; exact ⟨hu, hn⟩
  · exact (hn (ite_eq_right hu)).elim

theorem TautHere.clip (hf : TautHere s f) : Taut s (clipPen s f) := by
  intro P a e u b
  unfold clipPen
  by_cases h : u ∈ s.U
  · rw [ite_eq_left (e.here.mpr h), ite_eq_left h, hf e h]
  · rw [ite_eq_right (mt e.here.mp h), ite_eq_right h]

namespace Stock
include A

theorem orchid (hr : garthFee s ≤ s.fy r)
    (hf : c.Frond s v l m f)
    (hs : ∀ a u, f (a, u) ≠ 0 → Mist s (s.fy r) u)
    (hp : ∀ q h, c.Loom s b h q →
      c.Seal s v l m h q (fun z => f (z.1, c.upChart s z.2))) :
    c.Orchid s v r l m f where
  mist a u h := (hs a u h)
  taut := by
    have e : clipPen s f = f := by
      funext ⟨a, u⟩
      by_cases hu : u ∈ s.U
      · exact clip_pen hu
      · rw [clipPen, ite_eq_right hu]
        exact (of_not_not fun n =>
          hu (Quay.mist_pen (mist_mono (hs a u n) hr))).symm
    rw [← e]
    intro _ _ e
    exact TautHere.clip hf.taut e
  lifts := by
    unfold Lifts
    rw [← Set.univ_prod_univ]
    exact A.kit.glue_pen hf.lifts
      (show s.shirt < garthFee s by xpay s.weight_pos [])
      (fun _ _ _ n => mist_mono (hs _ _ n) hr)
  patch p := hp _ _ p

theorem orchid_of_frond (hr : garthFee s ≤ s.fy r)
    (hf : c.Frond s v l m f)
    (hs : ∀ a u, f (a, u) ≠ 0 →
      Mist s (s.fy r) u ∧ c.Beacon s (c.depth s u)) :
    c.Orchid s v r l m f := by
  refine A.orchid hr hf (fun a u h => (hs a u h).1) ?_
  intro q h p
  by_cases k : c.Lip s b h q
  · exact hf.edge k
  refine A.seal_vanish (fun a z mz => of_not_not fun n => k
    (p.beacon A.toQuay mz ?_))
  have hz := (p.move A.stage mz).mem
  have y := (hs _ _ n).2
  rwa [A.depth_down (A.up_mem hz), A.down_up hz] at y

theorem edge_here (k : c.Lip s b h q) {z} (mz : z ∈ rindBox s h q) :
    c.upChart s z ∈ s.U :=
  A.up_mem (((k.patch A.toQuay).move A.stage mz).mem)

theorem frond_congr (hf : c.Frond s v l m f)
    (he : ∀ a u, u ∈ s.U → f (a, u) = g (a, u)) :
    c.Frond s v l m g where
  lifts := hf.lifts.congr (fun _ hz => he _ _ hz.2)
  taut := by
    intro p a e u hu z
    rw [← he _ _ (e.here.mpr hu), hf.taut e hu, he _ _ hu]
  edge k := (hf.edge k).congr fun _ _ mz => he _ _ (A.edge_here k mz)

theorem orchid_clip (hr : garthFee s ≤ s.fy r)
    (hf : c.Frond s v l m f)
    (hs : ∀ a u, u ∈ s.U → f (a, u) ≠ 0 →
      Mist s (s.fy r) u ∧ c.Beacon s (c.depth s u)) :
    c.Orchid s v r l m (clipPen s f) :=
  A.orchid_of_frond hr (A.frond_congr hf (fun _ _ hu => (clip_pen hu).symm))
    fun _ _ hn => hs _ _ (clip_pen_ne hn).1 (clip_pen_ne hn).2

theorem orchid_frond (hf : c.Orchid s v r l m f) :
    c.Frond s v l m f where
  lifts := hf.lifts.mono (Set.subset_univ _)
  taut := fun _ _ e u _ => hf.taut e u
  edge k := hf.patch (k.patch A.toQuay)

end Stock

/-! ## Mixing -/

/-- Invariant factor for cutting a Penrose field, in the sleeve. -/
structure Brooch (c : Chamber) (s : Stage) (g : K4 → K) : Prop where
  lifts : LiftsOn g s.U
  shift {p : K4} {a : Sky} : Drives s p a → ∀ u ∈ s.U, g (u+p) = g u
  price (u : K4) : Price 0 (g u)
  hol {q : K4} {h : ℝ} {Z : Set K} : c.Patch s Z h q →
    Hol (fun z => g (c.upChart s z)) (rindBox s h q)

namespace Brooch
variable {j k : K4 → K}

theorem one : c.Brooch s (fun _ => 1) where
  lifts := .const _
  shift _ _ _ := rfl
  price _ := .one
  hol _ := .const _

theorem sub (hj : c.Brooch s j) (hk : c.Brooch s k) :
    c.Brooch s (fun u => j u - k u) where
  lifts := hj.lifts.sub hk.lifts
  shift e u hu := by rw [hj.shift e u hu, hk.shift e u hu]
  price u := (hj.price u).sub (hk.price u)
  hol p := (hj.hol p).sub (hk.hol p)

theorem mul (hj : c.Brooch s j) (hk : c.Brooch s k) :
    c.Brooch s (fun u => j u * k u) where
  lifts := hj.lifts.mul hk.lifts
  shift e u hu := by rw [hj.shift e u hu, hk.shift e u hu]
  price u := by simpa using (hj.price u).mul (hk.price u)
  hol p := (hj.hol p).mul (hk.hol p)

end Brooch

namespace Quay
variable (B : c.Quay s d G)
include B

theorem brooch_overlap {g : K → K} (hg : Selvedge g) :
    c.Brooch s (fun u => g (s.overlapCoord u)) where
  lifts := (hg.overlap B).mono (Set.subset_univ _)
  shift e _ _ := congrArg g (e.overlap B.proper.valid)
  price _ := hg.price _
  hol p := hg.patch p B

theorem brooch_hush : c.Brooch s s.hush := B.brooch_overlap Selvedge.snap_pos

theorem brooch_depth {g : K → K} (hg : Batten s g) :
    c.Brooch s (fun u => g (c.depth s u)) where
  lifts := (B.proper.kit.pen_rate.lifts.post B.level_lifts).post hg.lifts
  shift e _ hu := congrArg g (B.depth_shift hu e)
  price _ := hg.price _
  hol p := by
    refine (B.lid_hol hg p.mem
      ((show s.frontCost ≤ radialMin s by unfold Params.frontCost; xpay s.weight_pos []).trans
        p.floor)
      p.coarse).congr fun z mz => ?_
    rw [depth, B.up_pos (p.move B.proper.valid mz).mem]

theorem brooch_tail : c.Brooch s (fun u => s.χtail (c.depth s u)) :=
  B.brooch_depth (Batten.tail _)

end Quay

namespace Stock
include A

theorem frond_sub (hf : c.Frond s v l m f) (hg : c.Frond s v l m g) :
    c.Frond s v l m (fun z => f z - g z) where
  lifts := hf.lifts.sub hg.lifts
  taut := fun _ _ e _ hu a => congrArg₂ (· - ·) (hf.taut e hu a) (hg.taut e hu a)
  edge k := A.seal_sub (hf.edge k) (hg.edge k)

theorem frond_cut {j : K4 → K} (hj : c.Brooch s j) (hf : c.Frond s v l m f) :
    c.Frond s v l m (fun z => j z.2 • f z) where
  lifts := (hj.lifts.comp (.snd .id) (fun _ hz => hz.2)).smul hf.lifts
  taut := fun _ _ e u hu a => congrArg₂ (· • ·) (hj.shift e u hu) (hf.taut e hu a)
  edge k := A.seal_scale (hj.hol (k.patch A.toQuay)) (hf.edge k)

theorem orchid_add (hf : c.Orchid s v r l m f) (hg : c.Orchid s v r l m g) :
    c.Orchid s v r l m (fun z => f z + g z) where
  lifts := hf.lifts.add hg.lifts
  taut := fun _ _ e u a => congrArg₂ (· + ·) (hf.taut e u a) (hg.taut e u a)
  mist a u n := by
    by_cases hf' : f (a, u) = 0
    · exact hg.mist _ _ (fun h => n (by rw [hf', h, zero_add]))
    · exact hf.mist _ _ hf'
  patch p := A.seal_add (hf.patch p) (hg.patch p)

theorem orchid_cut (hr : garthFee s ≤ s.fy r)
    {j : K4 → K} (hj : c.Brooch s j) (hf : c.Orchid s v r l m f) :
    c.Orchid s v r l m (fun z => j z.2 • f z) :=
  A.orchid hr (A.frond_cut hj (A.orchid_frond hf))
    (fun _ _ h => hf.mist _ _ (right_ne_zero_of_smul h))
    (fun _ _ p => A.seal_scale (hj.hol p) (hf.patch p))

end Stock

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
