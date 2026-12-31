module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Shard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Dual prices and fronts

For Hm3 (cf. V.M), working at an infinite laser frequency. A price is a complex-linear
functional on spacetime forces; later we use estimates on test forces of class Cᵐ, and
call a price cheap on a test if it is negligible. The dual front tests a price on plane-phase
launches supported in the halo of a point. For fields use the opposite phase and pair
bilinearly. Waves, forces and pairings are on **spacetime**, not spatial slices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix

open Cross WJ Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4

@[expose] public section

variable {E : Type*}

/-- The halo of a set (standard part belongs to the set). -/
def Here (S : Set X) (y : Hy X) : Prop :=
  ∃ x ∈ S, Near (𝓝 x) y

section
variable [Zero E]

/-- Internal support fits in the halo. For open sets, this is equivalent to being
contained in a fixed compact subset. For singletons, inclusion in the point halo. -/
def Fits (f : Hy (X → E)) (S : Set X) : Prop :=
  ∀ y : Hy X, Ev (y ∈ tsupport f) → Here S y

/-- Standard support point. -/
def Shades (f : Hy (X → E)) (x : X) : Prop :=
  ∃ y : Hy X, Near (𝓝 x) y ∧ Ev (y ∈ tsupport f)

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def Reg (ω : Scale) (m : ℕ) (f : Hy (X → E)) (S : Set X) : Prop :=
  ∀ y : Hy X, Here S y → JetAt ω.poly m 1 f y

def Slow (ω : Scale) (f : Hy (X → E)) (S : Set X) : Prop :=
  ∀ y : Hy X, Here S y → AllJetAt ω.sub 1 f y

def Mist (ω : Scale) (m : ℕ) (f : Hy (X → E)) (S : Set X) : Prop :=
  ∀ y : Hy X, Here S y → TinyJet ω m f y

end

abbrev Signal (ι : Type) := X → ι → ℂ
abbrev Price (ι : Type) := Signal ι →ₗ[ℂ] ℂ
abbrev Eqn (ι : Type) := X → LC ι ℂ

variable {ι : Type}

def Cheap (ω : Scale) (v : Hy (Price ι)) (f : Hy (Signal ι)) : Prop := ‖v f‖ ≺[ω.poly] 1

variable [Fintype ι]

/-- Wave operator (residual, coefficient +1 on ∂₀² for normalized equations).
This is `-crossOp false e u`. -/
def wave (e : Eqn ι) (u : Signal ι) (x : X) : ι → ℂ :=
  (e x).resid (j2 u x)

def Sound (ω : Scale) (v : Hy (Price ι)) (m : ℕ) (S : Set X) : Prop :=
  ∀ f : Hy (Signal ι), Fits f S → Reg ω m f S → ‖v f‖ ≲[ω.poly] 1

def Safe (ω : Scale) (v : Hy (Price ι)) (m : ℕ) (S : Set X) : Prop :=
  ∀ f : Hy (Signal ι), Fits f S → Reg ω m f S → Cheap ω v f

def Quiet (ω : Scale) (v : Hy (Price ι)) (S : Set X) : Prop :=
  ∀ f : Hy (Signal ι), Fits f S → Slow ω f S → Cheap ω v f

def Solves (ω : Scale) (v : Hy (Price ι)) (e : Hy (Eqn ι)) (m : ℕ) (S : Set X) : Prop :=
  ∀ u : Hy (Signal ι), Fits u S → Reg ω (m+2) u S → Cheap ω v (wave e u)

/-- Pure-plane launch (our front test). -/
def Beamlet (ω : Scale) (x p : X) (f : Hy (Signal ι)) : Prop :=
  ∃ (b : Hy ℝ) (q : Hy X) (c : Hy (Signal ι)), Mid ω b ∧ Near (𝓝 p) q ∧
    Kick ω.sub x c ∧ Ev (f = start b (q ⬝ᵥ ·) c)

def Front (ω : Scale) (v : Hy (Price ι)) (x p : X) : Prop :=
  p ≠ 0 ∧ ∃ f : Hy (Signal ι), Beamlet ω x p f ∧ ¬ Cheap ω v f

/-- Bilinear integral pairing (for use with sufficiently regular inputs on the packet
support). -/
def duality (u f : Signal ι) : ℂ := ∫ x, u x ⬝ᵥ f x

/-- Field wave front. Tested with the **negative** phase in spacetime. -/
def FrontOf (ω : Scale) (u : Hy (Signal ι)) (x p : X) : Prop :=
  p ≠ 0 ∧ ∃ f : Hy (Signal ι), Beamlet ω x (-p) f ∧ ¬ (‖duality u f‖ ≺[ω.poly] 1)

/-- Clean coefficients need only have all-orders bounds for a model; actual coefficients may
match through a finite level. -/
def Soft {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ω : Scale) (m : ℕ) (f : Hy (X → F)) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ g : Hy (X → F), Slow ω g {x} ∧ Mist ω m (f - g) {x}

/-- Price shifts exactly on compact tests. The sign convention:
`f(x+P)` is a force moved OPPOSITE the shift; with twist z for fields
one expects a price change z. -/
def Echo (v : Hy (Price ι)) (z : Hy ℂ) (d : X) : Prop :=
  ∀ f : Hy (Signal ι), Fits f Set.univ →
    Ev (v (fun x => f (x + d)) = z * v f)

/-- Input for one step of propagation. Shard available on all spacetime, clean symbols at
the terminal slice; for the forced variant (`all`), clean along the whole passage.
Parameter orientation: for field wavefront at p, pass NEGATIVE p in `P.p`. -/
def Passes (ω : Scale) (P : Passage) (τ : Bool) (m : ℕ)
    (e : Hy (Eqn ι)) (all : Prop) : Prop :=
  ∀ (b : Hy ℝ) (q : Hy X) (c : Hy (Signal ι)), Mid ω b → Near (𝓝 (P.p 0)) q →
    Kick ω.sub (P.x 0) c →
      ∃ w : Hy (Wavelet ι), Shard ω P τ {m} Set.univ e b (q ⬝ᵥ ·) c w ∧
        ∀ z : Hy (V 5), P.Here z → (Ev (z 0 = P.H) ∨ all) → Clean ω w z

structure Traverses (P : Passage) (S : Set X) : Prop where
  good : P.Good
  mem (s) : s ∈ Set.Icc 0 P.H → P.x s ∈ S
  nz (s) : s ∈ Set.Icc 0 P.H → P.p s ≠ 0
  cont (s) : s ∈ Set.Icc 0 P.H → ContinuousWithinAt P.p (Set.Icc 0 P.H) s

/-! ## Core front estimates -/

class FrontAPI : Prop where
  /-- Non-negligibility localizes to a point halo. -/
  localize {ι : Type} {ω : Scale} {v : Hy (Price ι)}
      {f : Hy (Signal ι)} {S : Set X} :
    Fits f S → ¬ Cheap ω v f →
      ∃ x ∈ S, ∃ χ : Hy (X → ℝ), Fits χ {x} ∧ Slow ω χ {x} ∧
        ¬ Cheap ω v (fun y => χ y • f y)
  /-- Unless the price already tests a subpower mode, non-negligibility implies a matched
  pair of fronts. -/
  detect {ι : Type} [Fintype ι] {ω : Scale} {v : Hy (Price ι)}
      {m : ℕ} {f : Hy (Signal ι)} {S : Set X} :
    Sound ω v m S → Quiet ω v S → Fits f S → Reg ω (m+1) f S → ¬ Cheap ω v f →
      ∃ x ∈ S, ∃ p : X, Front ω v x p ∧ FrontOf ω f x p

  /-- A plane launch has only its specified wavefront. -/
  at_beamlet {ι : Type} [Fintype ι] {ω : Scale} {f : Hy (Signal ι)} {x p y q : X} :
    FrontOf ω f x p → Beamlet ω y q f → q ≠ 0 → x = y ∧ ∃ c : ℝ, 0 < c ∧ p = c • q
  /-- Differential operators don't create wavefront at clean points. -/
  of_wave {ι : Type} [Fintype ι] {ω : Scale}
      {u : Hy (Signal ι)} {e : Hy (Eqn ι)} {x p : X} :
    FrontOf ω (wave e u) x p → Soft ω 0 e {x} → Reg ω 2 u {x} →
      FrontOf ω u x p
  /-- The price front is characteristic at clean points. -/
  characteristic {ι : Type} [Fintype ι] {ω : Scale} {v : Hy (Price ι)}
      {e : Hy (Eqn ι)} {m : ℕ} {a : Mat 4 4} {x p : X} :
    Front ω v x p → Sound ω v m {x} → Solves ω v e m {x} → Soft ω m e {x} →
    (∀ y : Hy X, Near (𝓝 x) y → Near (𝓝 a) (e y).a) →
      p ⬝ᵥ (a *ᵥ p) = 0

  /-- Propagate a price front by a transverse shard, possibly crossing an unclean locus. -/
  step {ι : Type} [Fintype ι] {ω : Scale} {v : Hy (Price ι)}
      {e : Hy (Eqn ι)} {m : ℕ} {P : Passage} {S : Set X} {all : Prop} :
    Front ω v (P.x 0) (P.p 0) → Traverses P S → Passes ω P false m e all →
    Sound ω v m S → Solves ω v e m S →
      Front ω v (P.x P.H) (P.p P.H)
  /-- Propagate field wavefront. Use the negative cotangent orientation. For unclean
  passages we only propagate if the equation has no source. -/
  stepOf {ι : Type} [Fintype ι] {ω : Scale} {u : Hy (Signal ι)}
      {e : Hy (Eqn ι)} {P : Passage} {S : Set X} {all : Prop} :
    FrontOf ω u (P.x 0) (-(P.p 0)) → Traverses P S → Passes ω P true 0 e all →
    Reg ω 2 u S → Reg ω 2 e S →
    (Mist ω 0 (wave e u) S ∨
      all ∧ ∀ s ∈ Set.Icc 0 P.H, ¬FrontOf ω (wave e u) (P.x s) (-(P.p s))) →
      FrontOf ω u (P.x P.H) (-(P.p P.H))

export FrontAPI (localize detect)

namespace Front
export FrontAPI (characteristic step)
end Front

namespace FrontOf
export FrontAPI (at_beamlet of_wave stepOf)
end FrontOf

end

public section
open scoped Ultra.Grow

open scoped FastInstances.Normed

/-! ## Support bookkeeping -/

variable {S T : Set X} {x : X} {y : Hy X}

theorem Here.mono (h : Here S y) (hst : S ⊆ T) : Here T y := by
  obtain ⟨x, hx, n⟩ := h
  exact ⟨x, hst hx, n⟩

theorem Here.mem (h : Here S y) (hy : Near (𝓝 x) y) : x ∈ S := by
  obtain ⟨x', hx, n⟩ := h
  rwa [hy.unique n]

theorem Here.inter (h : Here S y) (k : Here T y) : Here (S ∩ T) y := by
  obtain ⟨x, hx, n⟩ := h
  exact ⟨x, ⟨hx, k.mem n⟩, n⟩

theorem here_pt (h : Near (𝓝 x) y) : Here {x} y := ⟨x, rfl, h⟩

theorem Here.near (h : Here {x} y) : Near (𝓝 x) y := by
  obtain ⟨_, rfl, n⟩ := h
  exact n

variable {E F : Type*}

section
open Ultra.Extensions
variable [Zero E] {f : Hy (X → E)}

theorem Shades.closed : IsClosed {x | Shades f x} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨s, hs, h⟩ := exists_set_of_near (l := 𝓝 x) (fun y => y ∉ tsupport f)
    fun y n => ev_not.mpr fun h => hx ⟨y, n, h⟩
  filter_upwards [eventually_eventually_nhds.mpr hs] with z hz
  rintro ⟨y, n, hy⟩
  exact (ev_not.mp (ev_imp.mp (h.all y) (n.mem hz))) hy

theorem Fits.shades_subset (h : Fits f S) : {x | Shades f x} ⊆ S := by
  rintro x ⟨y, n, hy⟩
  exact (h y hy).mem n

theorem Fits.mono (h : Fits f S) (hst : S ⊆ T) : Fits f T :=
  fun y hy => (h y hy).mono hst

theorem Fits.inter (h : Fits f S) (k : Fits f T) : Fits f (S ∩ T) :=
  fun y hy => (h y hy).inter (k y hy)

theorem Fits.shades (h : Fits f S) : Fits f {x | Shades f x} := by
  intro y hy
  obtain ⟨x, _, n⟩ := h y hy
  exact ⟨x, ⟨y, n, hy⟩, n⟩

theorem Fits.of_compact (hs : IsCompact S) (h : Ev (tsupport f ⊆ S)) : Fits f S :=
  fun _ hy => hs.exists_near ((h.and hy).mono fun p => p.1 p.2)

theorem Fits.open (h : Fits f S) (hs : IsOpen S) : Ev (tsupport f ⊆ S) := by
  show Ev (∀ y ∈ tsupport f, y ∈ S)
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, n⟩ := h y hy
  exact n.open hs hx

theorem Fits.compact (h : Fits f S) : IsCompact {x | Shades f x} := by
  obtain ⟨n, hn⟩ := uniformize (fun (n : ℕ) y => y ∈ tsupport f → ‖y‖ ≤ (n : ℝ))
    (.of_forall fun _ _ _ hnm h hy => (h hy).trans (Nat.cast_le.mpr hnm))
    (fun y => by
      by_cases hy : Ev (y ∈ tsupport f)
      · obtain ⟨x, _, n⟩ := h y hy
        obtain ⟨C, _, hC⟩ := n.bounded
        obtain ⟨m, hm⟩ := exists_nat_gt C
        exact ⟨m, hC.mono fun e _ => (e.trans hm).le⟩
      · exact ⟨0, ev_imp.mpr fun h => (hy h).elim⟩)
  refine (isCompact_closedBall (0 : X) (n : ℝ)).of_isClosed_subset Shades.closed ?_
  rintro x ⟨y, k, hy⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact k.norm.le (.const _) (ev_imp.mp (hn.all y) hy)

theorem Fits.enclose (h : Fits f S) (hs : IsOpen S) :
    ∃ K, IsCompact K ∧ K ⊆ S ∧ Ev (tsupport f ⊆ K) := by
  obtain ⟨K, k, i, s⟩ := exists_compact_between h.compact hs h.shades_subset
  exact ⟨K, k, s, ((h.shades.mono i).open isOpen_interior).mono
    fun j => j.trans interior_subset⟩

theorem Fits.enclose' (h : Fits f S) :
    ∃ K, IsCompact K ∧ Ev (tsupport f ⊆ K) := by
  obtain ⟨K, k, -, j⟩ := (h.mono (Set.subset_univ _)).enclose isOpen_univ
  exact ⟨K, k, j⟩

theorem Fits.hasCompactSupport (h : Fits f S) : Ev (HasCompactSupport f) := by
  obtain ⟨K, k, j⟩ := h.enclose'
  exact j.mono fun i => k.of_isClosed_subset (isClosed_tsupport _) i

theorem Fits.pt (h : Fits f {x}) (ht : T ∈ 𝓝 x) : Ev (tsupport f ⊆ T) := by
  show Ev (∀ y ∈ tsupport f, y ∈ T)
  exact ev_forall.mpr fun y => ev_imp.mpr fun hy => (h y hy).near.mem ht

theorem Fits.gone (h : Fits f S) (hy : ¬Here S y) : Ev (f =ᶠ[𝓝 y] fun _ => 0) :=
  (ev_not.mpr fun e => hy (h y e)).mono notMem_tsupport_iff_eventuallyEq.mp

theorem Fits.of_subset [Zero F] {g : Hy (X → F)} (h : Fits f S)
    (hg : Ev (tsupport g ⊆ tsupport f)) : Fits g S :=
  fun y hy => h y ((hg.and hy).mono fun p => p.1 p.2)

theorem Fits.congr {g : Hy (X → E)} (h : Fits f S) (he : Ev (f = g)) : Fits g S :=
  h.of_subset (he.mono fun he => by rw [he])

theorem Fits.smul_right [Zero F] [SMulWithZero E F] (h : Fits f S) (g : Hy (X → F)) :
    Fits (fun y => f y • g y) S :=
  h.of_subset (.of_forall fun h => tsupport_smul_subset_left f g h)

theorem Fits.smul_left [SMulZeroClass F E] (h : Fits f S) (g : Hy (X → F)) :
    Fits (fun y => g y • f y) S :=
  h.of_subset (.of_forall fun h => tsupport_smul_subset_right g f h)

theorem Fits.of_union [Zero F] {G : Type*} [Zero G] {g : Hy (X → F)} {r : Hy (X → G)}
    (h : Fits f S) (k : Fits g S) (hr : Ev (tsupport r ⊆ tsupport f ∪ tsupport g)) :
    Fits r S := by
  intro y hy
  have : Ev (y ∈ tsupport f ∨ y ∈ tsupport g) :=
    (hr.and hy).mono fun p => p.1 p.2
  exact (ev_or.mp this).elim (h y) (k y)

end

section
variable [AddGroup E] {f g : Hy (X → E)}

theorem Fits.add (h : Fits f S) (k : Fits g S) : Fits (f + g) S :=
  h.of_union k (.of_forall fun h => tsupport_add f g h)

theorem Fits.sub (h : Fits f S) (k : Fits g S) : Fits (f - g) S :=
  h.of_union k (.of_forall fun h => tsupport_sub f g h)

end

/-- Pointwise equality on a halo holds as germs. -/
theorem germ {f g : Hy (X → E)} (h : ∀ y : Hy X, Here S y → Ev (f y = g y))
    (hy : Here S y) : Ev (f =ᶠ[𝓝 y] g) := by
  obtain ⟨x, hx, n⟩ := hy
  obtain ⟨s, hs, e⟩ := exists_set_of_near (l := 𝓝 x) (fun y => f y = g y)
    fun y m => h y ⟨x, hx, m⟩
  filter_upwards [e, n.ev (eventually_eventually_nhds.mpr hs)] with i e ys
  exact ys.mono e

theorem Fits.eq [Zero E] {f g : Hy (X → E)} (hf : Fits f S) (hg : Fits g S)
    (h : ∀ y : Hy X, Here S y → Ev (f y = g y)) : Ev (f = g) := by
  have a : Ev (∀ y, f y = g y) := ev_forall.mpr fun y => by
    by_cases hy : Here S y
    · exact h y hy
    filter_upwards [hf.gone hy, hg.gone hy] with i f g
    exact f.self_of_nhds.trans g.self_of_nhds.symm
  exact a.mono fun h => funext h

/-! ## Regularity bookkeeping -/

variable {ω : Scale} {m n : ℕ}

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Hy (X → E)}

namespace Reg

theorem mono (h : Reg ω m f S) (hts : T ⊆ S) : Reg ω m f T :=
  fun y hy => h y (hy.mono hts)

theorem all (h : Reg ω m f S) (hs : Fits f S) (y : Hy X) :
    JetAt ω.poly m 1 f y := by
  by_cases hy : Here S y
  · exact h y hy
  exact .congr .zero (hs.gone hy)

theorem extend (h : Reg ω m f S) (hs : Fits f S) (T : Set X) : Reg ω m f T :=
  fun y _ => h.all hs y

theorem congr (h : Reg ω m f S) (he : ∀ y : Hy X, Here S y → Ev (f y = g y)) :
    Reg ω m g S :=
  fun y hy => (h y hy).congr ((germ he hy).mono fun h => h.symm)

theorem zero : Reg ω m (fun _ => (0 : E)) S := fun _ _ => .zero

theorem add (h : Reg ω m f S) (k : Reg ω m g S) : Reg ω m (f + g) S :=
  fun y hy => (h y hy).add (k y hy)

theorem sub (h : Reg ω m f S) (k : Reg ω m g S) : Reg ω m (f - g) S :=
  fun y hy => (h y hy).sub (k y hy)

theorem smul {a : Hy (X → ℝ)} (h : Reg ω m a S) (k : Reg ω m f S) :
    Reg ω m (fun y => a y • f y) S :=
  fun y hy => by simpa only [one_mul] using (h y hy).smul (k y hy) (.const _)

end Reg

namespace Slow

theorem mono (h : Slow ω f S) (hts : T ⊆ S) : Slow ω f T :=
  fun y hy => h y (hy.mono hts)

theorem all (h : Slow ω f S) (hs : Fits f S) (y : Hy X) :
    AllJetAt ω.sub 1 f y := by
  by_cases hy : Here S y
  · exact h y hy
  exact .congr .zero (hs.gone hy)

theorem extend (h : Slow ω f S) (hs : Fits f S) (T : Set X) : Slow ω f T :=
  fun y _ => h.all hs y

theorem congr (h : Slow ω f S) (he : ∀ y : Hy X, Here S y → Ev (f y = g y)) :
    Slow ω g S :=
  fun y hy => (h y hy).congr ((germ he hy).mono fun h => h.symm)

theorem zero : Slow ω (fun _ => (0 : E)) S := fun _ _ => .zero

theorem add (h : Slow ω f S) (k : Slow ω g S) : Slow ω (f + g) S :=
  fun y hy => (h y hy).add (k y hy)

theorem sub (h : Slow ω f S) (k : Slow ω g S) : Slow ω (f - g) S :=
  fun y hy => (h y hy).sub (k y hy)

theorem smul {a : Hy (X → ℝ)} (h : Slow ω a S) (k : Slow ω f S) :
    Slow ω (fun y => a y • f y) S :=
  fun y hy => by simpa only [one_mul] using (h y hy).smul (k y hy)

end Slow

theorem Reg.le (h : Reg ω m f S) (hn : n ≤ m) : Reg ω n f S :=
  fun y hy => (h y hy).of_le (.of_forall hn)

theorem Slow.reg (h : Slow ω f S) (m : ℕ) : Reg ω m f S :=
  fun y hy => (h y hy m).mono_budget ω.sub_le

theorem Slow.of_std {f : X → E} (h : ∀ x ∈ S, ContDiffAt ℝ (↑(⊤ : ℕ∞)) f x) :
    Slow ω f S := by
  rintro y ⟨x, hx, ny⟩
  exact AllJetAt.of_near (h x hx) ny

theorem Reg.pd (h : Reg ω (m+1) f S) (i : Fin 4) : Reg ω m (pd i f) S :=
  fun y hy => (h y hy).pd i

theorem Slow.pd (h : Slow ω f S) (i : Fin 4) : Slow ω (pd i f) S :=
  fun y hy => (h y hy).pd i

theorem Mist.reg (h : Mist ω m f S) : Reg ω m f S :=
  fun y hy => ⟨(h y hy).cd, (h y hy).tiny.bound⟩

theorem tiny_jet {r : Hy ℝ} (hr : r ≺[ω.poly] 1) (h : JetAt ω.poly m r f y) :
    TinyJet ω m f y :=
  ⟨h.cd, fun k => hr (k.trans h.bound)⟩

theorem tiny_view (h : TinyJet ω m f y) : JetAt ω.poly m (jnorm m f y) f y :=
  ⟨h.cd, .rfl⟩

theorem tiny_gone (h : Ev (f =ᶠ[𝓝 y] fun _ => 0)) : TinyJet ω m f y :=
  tiny_jet (r := 0) (by ugrow []) (.congr .zero h)

theorem Mist.val (h : Mist ω m f S) (y : Hy X) (hy : Here S y) :
    ‖f y‖ ≺[ω.poly] 1 :=
  fun k => (h y hy).tiny (k.trans (tiny_view (h y hy)).val)

theorem Mist.all (h : Mist ω m f S) (hs : Fits f S) (y : Hy X) : TinyJet ω m f y := by
  by_cases hy : Here S y
  · exact h y hy
  exact tiny_gone (hs.gone hy)

theorem Mist.le (h : Mist ω m f S) (hn : n ≤ m) : Mist ω n f S :=
  fun y hy => tiny_jet (h y hy).tiny ((tiny_view (h y hy)).of_le (.of_forall hn))

theorem Mist.mono (h : Mist ω m f S) (hts : T ⊆ S) : Mist ω m f T :=
  fun y hy => h y (hy.mono hts)

theorem Soft.reg (h : Soft ω m f S) : Reg ω m f S := by
  rintro y ⟨x, hx, n⟩
  obtain ⟨g, k, l⟩ := h x hx
  simpa only [sub_add_cancel] using (l.reg.add (k.reg m)) y (here_pt n)

theorem Soft.le (h : Soft ω m f S) (hn : n ≤ m) : Soft ω n f S :=
  fun x hx => (h x hx).imp fun _ k => ⟨k.1, k.2.le hn⟩

theorem Soft.mono (h : Soft ω m f S) (hts : T ⊆ S) : Soft ω m f T :=
  fun x hx => h x (hts hx)

theorem Slow.soft (h : Slow ω f S) (m : ℕ) : Soft ω m f S :=
  fun x hx => ⟨f, h.mono (Set.singleton_subset_iff.mpr hx), fun _ _ =>
    tiny_gone (.of_forall (by intro; rw [sub_self]; exact EventuallyEq.rfl))⟩

end

/-! ## Price rules -/

variable {ι : Type} {v : Hy (Price ι)} {f g : Hy (Signal ι)}

theorem Cheap.zero : Cheap ω v 0 := by
  unfold Cheap
  simp only [map_zero, norm_zero]
  ugrow []

theorem Cheap.congr (h : Cheap ω v f) (he : Ev (f = g)) : Cheap ω v g := by
  unfold Cheap at *
  ugrow [h, show Ev (‖v f‖ = ‖v g‖) from he.mono fun e => by rw [e]]

theorem Cheap.add (h : Cheap ω v f) (k : Cheap ω v g) : Cheap ω v (f + g) := by
  unfold Cheap at *
  simp only [map_add]
  ugrow [h, k, show Ev (‖v f + v g‖ ≤ ‖v f‖ + ‖v g‖) from .of_forall (norm_add_le ..)]

theorem Cheap.neg (h : Cheap ω v f) : Cheap ω v (-f) := by
  unfold Cheap
  simp only [map_neg, norm_neg]
  exact h

theorem Cheap.sub (h : Cheap ω v f) (k : Cheap ω v g) : Cheap ω v (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Cheap.smul (h : Cheap ω v f) {c : Hy ℂ} (hc : ‖c‖ ≲[ω.poly] 1) :
    Cheap ω v (c • f) := by
  unfold Cheap at *
  simp only [map_smul, norm_smul]
  ugrow [h, hc]

variable [Fintype ι]

theorem Sound.mist (h : Sound ω v m S) (hs : Fits f S) (hf : Mist ω m f S) :
    Cheap ω v f := by
  obtain ⟨r, rt, rp, hr⟩ := ω.poly.uniform_little (fun _ => True)
    (fun y => jnorm m f y) (fun _ => 1) (fun y _ => (hf.all hs y).tiny.little)
  simp only [true_implies, abs_one, mul_one] at hr
  have hreg : Reg ω m (r⁻¹ • f) S := by
    intro y hy
    have j : JetAt ω.poly m r f y :=
      ⟨(hf y hy).cd, ?_⟩
    · exact (j.const_smul (c := r⁻¹) .rfl).mono (by ugrow [])
    · ugrow [hr.all y]
  have hv := h (r⁻¹ • f) (hs.smul_left (fun _ => r⁻¹)) hreg
  simp only [LinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs] at hv
  unfold Cheap
  ugrow [rt, rp, hv]

variable {e : Hy (Eqn ι)}

theorem Safe.mono (h : Safe ω v m S) (hts : T ⊆ S) :
    Safe ω v m T :=
  fun f hs hf => h f (hs.mono hts) (hf.extend hs _)

theorem Safe.up (h : Safe ω v m S) (hn : m ≤ n) :
    Safe ω v n S :=
  fun f hs hf => h f hs (hf.le hn)

theorem Sound.mono (h : Sound ω v m S) (hts : T ⊆ S) :
    Sound ω v m T :=
  fun f hs hf => h f (hs.mono hts) (hf.extend hs _)

theorem Sound.up (h : Sound ω v m S) (hn : m ≤ n) :
    Sound ω v n S :=
  fun f hs hf => h f hs (hf.le hn)

theorem Solves.mono (h : Solves ω v e m S) (hts : T ⊆ S) :
    Solves ω v e m T :=
  fun f hs hf => h f (hs.mono hts) (hf.extend hs _)

theorem Solves.up (h : Solves ω v e m S) (hn : m ≤ n) :
    Solves ω v e n S :=
  fun f hs hf => h f hs (hf.le (Nat.add_le_add_right hn _))

theorem Quiet.mono (h : Quiet ω v S) (hts : T ⊆ S) :
    Quiet ω v T :=
  fun f hs hf => h f (hs.mono hts) (hf.extend hs _)

theorem Safe.sound (h : Safe ω v m S) : Sound ω v m S :=
  fun f hs hf => Budget.StrictBound.bound (h f hs hf)

theorem Safe.quiet (h : Safe ω v m S) : Quiet ω v S :=
  fun f hs hf => h f hs (hf.reg m)

theorem safe_of_point [FrontAPI] (h : ∀ x ∈ S, Safe ω v m {x}) : Safe ω v m S := by
  intro f hs hf
  by_contra k
  obtain ⟨x, hx, χ, s, r, ne⟩ := localize hs k
  exact ne (h x hx _ (s.smul_right f) ((r.reg m).smul
    (hf.mono (Set.singleton_subset_iff.mpr hx))))

theorem quiet_of_point [FrontAPI] (h : ∀ x ∈ S, Quiet ω v {x}) : Quiet ω v S := by
  intro f hs hf
  by_contra k
  obtain ⟨x, hx, χ, s, r, ne⟩ := localize hs k
  exact ne (h x hx _ (s.smul_right f) (r.smul
    (hf.mono (Set.singleton_subset_iff.mpr hx))))

theorem safe_of_absent [FrontAPI] (hv : Sound ω v m S) (hq : Quiet ω v S)
    (k : ∀ x ∈ S, ∀ p, ¬Front ω v x p) :
    Safe ω v (m+1) S := by
  intro f hs hf
  by_contra h
  obtain ⟨x, hx, p, hp, _⟩ := detect hv hq hs hf h
  exact k x hx p hp

end

@[expose] public section

/-! ## The travelling price protocol -/

/-- Data comprising the domains and equation, plus a little geometric data referenced by
the price protocol. `region` is regular through high orders, `clear` the subset admitting
clean wave models, `outside` where support dies in finite time. `src` is the red source ray.
`D`, `Z` and `r` are for use at a transverse passage through `src`. -/
structure Pitch (ι : Type) where
  scale : Scale
  e : Hy (Eqn ι)
  m : ℕ
  z : Hy ℂ
  T : ℝ
  region : Set X
  clear : Set X
  outside : Set X
  src : ℝ → X
  caus : X → X → Prop
  D : Hy (Set X)
  Z : Hy (X → X)
  r : ℕ

variable {ι : Type} [Fintype ι]

/-- For an arc near the source ray and covector transverse to the ray, suppose we can test
the whole passage against the equation, with launch in our region, determining a shard that
ends beyond the equation region. There is then no front at launch. -/
def Refund (s : Pitch ι) (v : Hy (Price ι)) : Prop :=
  ∀ (t : ℝ) (p : X), p ⬝ᵥ deriv s.src t ≠ 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Passage,
      P.Good → (∀ a ∈ Set.Icc 0 P.H, dist (P.x a) (s.src t) < δ ∧ dist (P.p a) p < δ) →
      P.x 0 ∈ s.region →
      (∀ y : Hy X, Near (𝓝 (P.x P.H)) y → Ev (y ∉ s.D)) →

      (∀ (b : Hy ℝ) (q : Hy X) (c : Hy (Signal ι)), Mid s.scale b →
        Near (𝓝 (P.p 0)) q → Kick s.scale.sub (P.x 0) c →
        ∃ w : Hy (Wavelet ι), Shard s.scale P false {s.r} s.D s.e b (q ⬝ᵥ ·) c w ∧
          ∀ z : Hy (V 5), P.Here z → Ev (sp (s.Z (sp z)) = 0) → Clean s.scale w z) →
      ¬ Front s.scale v (P.x 0) (P.p 0)

/-- Availability of retarded solutions. -/
def Launch (s : Pitch ι) : Prop :=
  ∀ n : ℕ, s.m ≤ n → n ≤ s.m + 150 →
    ∀ x ∈ s.region, ∀ f : Hy (Signal ι),
      Fits f {x} → Reg s.scale (n+40) f {x} →
      ∃ u : Hy (Signal ι), Reg s.scale n u s.region ∧
        (∀ y : Hy X, Here s.region y → Ev (wave s.e u y = f y)) ∧
        (∀ y ∈ s.region, Shades u y → s.caus x y)

structure Paid (s : Pitch ι) (v : Hy (Price ι)) : Prop where
  sound : Sound s.scale v s.m s.region
  solves : Solves s.scale v s.e s.m s.region
  echo : Echo v s.z (tx s.T 0)
  quiet : Quiet s.scale v s.clear
  safe : Safe s.scale v s.m (s.region ∩ s.outside)
  launch : Launch s
  refund : Refund s v

/-- Conclusion to draw from the price protocol in our geometry. -/
def SafePitch (s : Pitch ι) : Prop :=
  ∀ v : Hy (Price ι), Paid s v → Safe s.scale v (s.m+200) s.region

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual
