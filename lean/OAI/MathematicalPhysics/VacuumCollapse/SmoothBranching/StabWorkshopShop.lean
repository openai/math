module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs

/-!
# Wave bookkeeping on chambers

See Ha (real and complex wave stability), Hg (restoration), V.A5
(inward calculus). We work with `Ground` representatives, so even on a
closed slab a solution is equipped with two-sided derivatives at the edges.
No matching-of-germs interface is needed.

* `Ground.Phase`: pairs for representing Cauchy data and the spatial
  Sobolev gauges, on the torus.
* `Ground.Wave`: time-uniform gauge on (displacement, velocity).
  We also require spacetime C¹ on these representatives. Higher derivatives
  and regularity in time are separate, typically via the equation.
* `Ha.Shop`: a chamber in which we consider a wave. There can be a subchamber
  where we impose vanishing, useful e.g. for corrections on an annulus with
  matched inflow already filled in.
* `Ha.Shop.state`, `.force`: state and force gauges for wave theory.
  For the state we use the canonical extension from the chamber to the torus
  (single fixed stencil). This implements quotients without making the
  ambient type dependent on any data. For the force, one gives any torus
  representative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

noncomputable section

open Set Micro

@[expose] section

namespace Ground

/-- Phase space for a field with values in `E`. -/
abbrev Phase (E : Type*) := (V 3 → E) × (V 3 → E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Level s means H^s × H^(s−1). -/
def Phase.gauge (s : ℝ) : Gauge (Phase E) :=
  (torGauge (sob s)).prod (torGauge (sob (s - 1)))

structure WaveBall (s : ℝ) (T : Set ℝ) (u : Ground E) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : u.Class 1 T
  pair : ∀ t ∈ T, Phase.gauge s (u.pair t) A

def Wave (s : ℝ) (T : Set ℝ) : Gauge (Ground E) where
  ball := WaveBall s T

end Ground

namespace Ha

structure Shop where
  out : Set (V 3)
  inner : ℝ → Set (V 3)
  st : Stencil 3

namespace Shop

open Ground

variable (c : Shop)

def erase : Shop := { c with inner := fun _ => ∅ }
def full : Shop := { c.erase with out := univ }

/-- A stencil works in the outer chamber and in each inner chamber. -/
structure Accepts (st : Stencil 3) : Prop where
  out : st.Inward c.out
  inner : ∀ t, st.Inward (c.inner t)

structure Good : Prop where
  out : c.st.Inward c.out
  inner : ∀ t, ∃ st : Stencil 3, st.Inward (c.inner t)
  sub : ∀ t, c.inner t ⊆ c.out

def Periodic (P : ℝ) : Prop := Function.Periodic c.inner P

/-- Spacetime region corresponding to closures of spatial slices. -/
def region (Ω : ℝ → Set (V 3)) : Set (V 4) :=
  {p | sp p ∈ closure (Ω (p 0))}

/-- Backward invariance geometry imposed on a chamber. -/
structure Past (g : V 4 → Mat 4 4) (T : Set ℝ) (Ω : ℝ → Set (V 3)) : Prop where
  isClosed : IsClosed (region Ω)
  step : ∀ p ∈ region Ω, p 0 ∈ T → PDE.PastStep g (region Ω) p

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Cutting is restriction to `out` followed by canonical extension. -/
def cut : (V 3 → E) →ₗ[ℝ] (V 3 → E) := c.st.extendPhys c.out

def cutPair : Phase E →ₗ[ℝ] Phase E :=
  c.cut.prodMap c.cut

def Canon (u : V 3 → E) : Prop := c.cut u = u
def Safe (t : ℝ) (u : V 3 → E) : Prop := ∀ x ∈ c.inner t, u x = 0
def Fits (t : ℝ) (u : V 3 → E) : Prop := c.Canon u ∧ c.Safe t u

def FitsOn (T : Set ℝ) (u : Ground E) : Prop :=
  ∀ t ∈ T, c.Fits t (u t) ∧ c.Fits t (u.dt t)

/-- Like `Phase.gauge`, with extra conditions at the given time. -/
def state (s t : ℝ) : Gauge (Phase E) where
  ball x A := (c.Fits t x.1 ∧ c.Fits t x.2) ∧ Phase.gauge s x A

structure ForceBall (s : ℝ) (T : Set ℝ) (f : Ground E) (A : ℝ) : Prop where
  safe : ∀ t ∈ T, c.Safe t (f t)
  cont : ContinuousOn f T
  ws : WS (s - 1) 0 T f A

/-- Gauge for a force. Continuity here is only time-wise. -/
def force (s : ℝ) (T : Set ℝ) : Gauge (Ground E) where
  ball := c.ForceBall s T

end Shop

end Ha

/-! ## Basic chamber operations -/

namespace Ha.Shop

variable {c : Shop} {st : Stencil 3} {P : ℝ}

theorem inward_univ (st : Stencil 3) : st.Inward univ where
  torOpen := ⟨isOpen_univ, fun _ _ => Iff.rfl⟩
  sub _ _ _ _ := subset_univ _

theorem inward_empty (st : Stencil 3) : st.Inward ∅ where
  torOpen := ⟨isOpen_empty, fun _ _ => Iff.rfl⟩
  sub _ _ h := by rw [closure_empty] at h; exact h.elim

theorem Accepts.erase (h : c.Accepts st) : c.erase.Accepts st :=
  ⟨h.out, fun _ => inward_empty _⟩

theorem accepts_full : c.full.Accepts st :=
  ⟨inward_univ _, fun _ => inward_empty _⟩

theorem Good.erase (h : c.Good) : c.erase.Good :=
  ⟨h.out, fun _ => ⟨c.st, inward_empty _⟩, fun _ => empty_subset _⟩

theorem good_full : c.full.Good :=
  ⟨inward_univ _, fun _ => ⟨c.st, inward_empty _⟩, fun _ => empty_subset _⟩

theorem periodic_erase : c.erase.Periodic P := fun _ => rfl
theorem periodic_full : c.full.Periodic P := fun _ => rfl

variable {g : V 4 → Mat 4 4} {T T' : Set ℝ} {Ω : ℝ → Set (V 3)}

theorem Past.mono (h : Past g T Ω) (hs : T' ⊆ T) : Past g T' Ω :=
  ⟨h.isClosed, fun p hp ht => h.step p hp (hs ht)⟩

theorem past_univ : Past g T (fun _ => univ) := by
  have he : region (fun _ => univ) = univ := by simp [region]
  constructor <;> rw [he]
  · exact isClosed_univ
  · exact fun _ _ _ => PDE.PastStep.of_mem_nhds Filter.univ_mem

theorem past_empty : Past g T (fun _ => ∅) := by
  have he : region (fun _ => ∅) = ∅ := by simp [region]
  constructor <;> rw [he]
  · exact isClosed_empty
  · exact fun _ h => h.elim

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u v : V 3 → E} {t : ℝ}

theorem canon_zero : c.Canon (0 : V 3 → E) :=
  map_zero _

theorem Canon.add (hu : c.Canon u) (hv : c.Canon v) : c.Canon (u + v) :=
  (map_add ..).trans (congrArg₂ _ hu hv)

theorem Canon.sub (hu : c.Canon u) (hv : c.Canon v) : c.Canon (u - v) :=
  (map_sub ..).trans (congrArg₂ _ hu hv)

theorem Canon.smul (a : ℝ) (hu : c.Canon u) : c.Canon (a • u) :=
  (map_smul ..).trans (congrArg _ hu)

section
omit [FiniteDimensional ℝ E]
section
omit [NormedSpace ℝ E]

theorem safe_zero : c.Safe t (0 : V 3 → E) :=
  fun _ _ => rfl

theorem safe_erase : c.erase.Safe t u :=
  fun _ h => h.elim

theorem Safe.add (hu : c.Safe t u) (hv : c.Safe t v) : c.Safe t (u + v) :=
  fun x hx => by rw [Pi.add_apply, hu x hx, hv x hx, add_zero]

theorem Safe.sub (hu : c.Safe t u) (hv : c.Safe t v) : c.Safe t (u - v) :=
  fun x hx => by rw [Pi.sub_apply, hu x hx, hv x hx, sub_zero]

end

theorem Safe.smul (a : ℝ) (hu : c.Safe t u) : c.Safe t (a • u) :=
  fun x hx => by rw [Pi.smul_apply, hu x hx, smul_zero]

end

theorem fits_zero : c.Fits t (0 : V 3 → E) :=
  ⟨canon_zero, safe_zero⟩

theorem Fits.erase (hu : c.Fits t u) : c.erase.Fits t u :=
  ⟨hu.1, safe_erase⟩

theorem Fits.add (hu : c.Fits t u) (hv : c.Fits t v) : c.Fits t (u + v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

theorem Fits.sub (hu : c.Fits t u) (hv : c.Fits t v) : c.Fits t (u - v) :=
  ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

theorem Fits.smul (a : ℝ) (hu : c.Fits t u) : c.Fits t (a • u) :=
  ⟨hu.1.smul a, hu.2.smul a⟩

theorem FitsOn.mono {u : Ground E} (hu : c.FitsOn T u) (hs : T' ⊆ T) : c.FitsOn T' u :=
  fun t ht => hu t (hs ht)

theorem FitsOn.erase {u : Ground E} (hu : c.FitsOn T u) : c.erase.FitsOn T u :=
  fun t ht => ⟨(hu t ht).1.erase, (hu t ht).2.erase⟩

end Ha.Shop

end

/-! ## A linear trace

Totalized outside regularity; useful to work with linear operators.
-/

namespace Ha
section
variable {E F : Type}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Select a linear solution operator for a relation. -/
def chooseLin (R : E → F → Prop) : E →ₗ[ℝ] F :=
  Classical.epsilon fun L => ∀ x y, R x y → R x (L x)

theorem chooseLin_spec {R : E → F → Prop}
    (hz : R 0 0)
    (ha : ∀ ⦃x y x' y'⦄, R x y → R x' y' → R (x + x') (y + y'))
    (hs : ∀ (a : ℝ) ⦃x y⦄, R x y → R (a • x) (a • y)) :
    ∀ x y, R x y → R x (chooseLin R x) := by
  refine Classical.epsilon_spec (p := fun L : E →ₗ[ℝ] F => ∀ x y, R x y → R x (L x)) ?_
  obtain ⟨L, hL⟩ := linear_choice (k := ℝ) R hz (fun _ _ _ _ hx => ha hx) hs
  exact ⟨L, fun x y h => hL ⟨y, h⟩⟩

/-- Hamel extension given a domain `D` of linearity. -/
def total (D : E → Prop) (f : E → F) : E →ₗ[ℝ] F :=
  chooseLin fun x y => D x ∧ y = f x

theorem total_eq {D : E → Prop} {f : E → F}
    (ha : ∀ ⦃x y⦄, D x → D y → D (x + y) ∧ f (x + y) = f x + f y)
    (hs : ∀ (a : ℝ) ⦃x⦄, D x → D (a • x) ∧ f (a • x) = a • f x)
    {x : E} (hx : D x) : total D f x = f x := by
  have hz : D 0 ∧ f 0 = 0 := by simpa only [zero_smul] using hs 0 hx
  refine (chooseLin_spec (R := fun x y => D x ∧ y = f x) ⟨hz.1, hz.2.symm⟩
    ?_ ?_ x _ ⟨hx, rfl⟩).2
  · rintro x _ y _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
    obtain ⟨h, he⟩ := ha hx hy
    exact ⟨h, he.symm⟩
  · rintro a x _ ⟨hx, rfl⟩
    obtain ⟨h, he⟩ := hs a hx
    exact ⟨h, he.symm⟩

end
end Ha

namespace Ground

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def trace (t : ℝ) : Ground E →ₗ[ℝ] Phase E :=
  (LinearMap.proj t).prod (Ha.total (fun u : Ground E => u.Class 1 {t}) (fun u => dt u t))

theorem fst_trace (t : ℝ) (u : Ground E) : (trace t u).1 = u t := rfl

theorem Class.trace_eq {t : ℝ} {T : Set ℝ} {u : Ground E} (h : u.Class 1 T) (ht : t ∈ T) :
    Ground.trace t u = u.pair t := by
  refine Prod.ext rfl (Ha.total_eq (D := fun u : Ground E => u.Class 1 {t}) (f := fun u => u.dt t)
    ?_ ?_ (h.mono (singleton_subset_iff.mpr ht)))
  · intro x y hx hy
    exact ⟨hx.add hy, hx.dt_add hy (mem_singleton t)⟩
  · intro a x hx
    exact ⟨hx.smul a, hx.dt_smul a (mem_singleton t)⟩

end Ground

/-! ## Gauge operations -/

namespace Ground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s s' t A : ℝ} {T T' : Set ℝ} {u v : Ground E} {z : Phase E}

theorem Class.pair_add (hu : u.Class 1 T) (hv : v.Class 1 T) (ht : t ∈ T) :
    (u + v).pair t = u.pair t + v.pair t :=
  Prod.ext rfl (hu.dt_add hv ht)

theorem Class.pair_smul (hu : u.Class 1 T) (a : ℝ) (ht : t ∈ T) :
    (a • u).pair t = a • u.pair t :=
  Prod.ext rfl (hu.dt_smul a ht)

theorem Class.pair_congr (hu : u.Class 1 T) (hv : v.Class 1 T) (hT : Span T)
    (he : EqOn u v T) (ht : t ∈ T) :
    u.pair t = v.pair t :=
  Prod.ext (he ht) (hu.dt_congr hv hT he ht)

theorem pair_zero (t : ℝ) : (0 : Ground E).pair t = 0 := by
  have h : (0 : Ground E).Class 1 univ := Class.zero
  simpa only [zero_smul] using h.pair_smul 0 (mem_univ t)

theorem Phase.gauge_valid : (Phase.gauge (E := E) s).Valid :=
  (torGauge_valid _).prod (torGauge_valid _)

theorem Phase.sob_mono (h : s ≤ s') : sob (n := 3) s ≤ sob s' := fun _ => by
  refine Real.rpow_le_rpow_of_exponent_le ?_ h
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem Phase.gauge_of_le (h : Phase.gauge s z A) (hs : s' ≤ s) : Phase.gauge s' z A :=
  ⟨TorBall.wmono h.1 (sob_mono hs), TorBall.wmono h.2 (sob_mono (sub_le_sub_right hs _))⟩

theorem Phase.gauge_mem_of_le (h : (Phase.gauge s).mem z) (hs : s' ≤ s) :
    (Phase.gauge s').mem z :=
  h.imp fun _ hz => gauge_of_le hz hs

theorem waveBall (h : Wave s T u A) : WaveBall s T u A := h

theorem Wave_valid : (Wave (E := E) s T).Valid where
  nonneg _ _ h := h.nonneg
  mono _ _ _ h le := ⟨h.nonneg.trans le, h.smooth, fun t ht =>
    Phase.gauge_valid.mono (h.pair t ht) le⟩
  closed _ A h :=
    ⟨le_of_forall_gt_imp_ge_of_dense fun B hB => (h B hB).nonneg,
      (h _ (lt_add_one A)).smooth,
      fun t ht => Phase.gauge_valid.closed fun B hB => (h B hB).pair t ht⟩
  zero := ⟨le_rfl, Class.zero, fun t _ => pair_zero (E := E) t ▸ Phase.gauge_valid.zero⟩
  add _ _ _ _ h g := ⟨add_nonneg h.nonneg g.nonneg, h.smooth.add g.smooth, fun t ht =>
    h.smooth.pair_add g.smooth ht ▸ Phase.gauge_valid.add (h.pair t ht) (g.pair t ht)⟩
  smul a _ _ h := ⟨mul_nonneg (abs_nonneg _) h.nonneg, h.smooth.smul a, fun t ht =>
    h.smooth.pair_smul a ht ▸ Phase.gauge_valid.smul a (h.pair t ht)⟩

theorem Wave_iff :
    Wave s T u A ↔ u.Class 1 T ∧ WS s 0 T u A ∧ WS (s - 1) 0 T u.dt A := by
  rw [WS_zero_iff, WS_zero_iff]
  constructor
  · intro h
    exact ⟨h.smooth, ⟨h.nonneg, fun t ht => (h.pair t ht).1⟩,
      ⟨h.nonneg, fun t ht => (h.pair t ht).2⟩⟩
  · rintro ⟨hu, ⟨hA, h₁⟩, _, h₂⟩
    exact ⟨hA, hu, fun t ht => ⟨h₁ t ht, h₂ t ht⟩⟩

theorem Wave_of_le (h : Wave s T u A) (hs : s' ≤ s) : Wave s' T u A :=
  ⟨h.nonneg, h.smooth, fun t ht => Phase.gauge_of_le (h.pair t ht) hs⟩

theorem Wave_mono (h : Wave s T u A) (hT : T' ⊆ T) : Wave s T' u A :=
  ⟨h.nonneg, h.smooth.mono hT, fun t ht => h.pair t (hT ht)⟩

theorem Wave_congr (h : Wave s T u A) (hT : Span T)
    (hv : v.Class 1 T) (he : EqOn u v T) : Wave s T v A :=
  ⟨h.nonneg, hv, fun t ht => h.smooth.pair_congr hv hT he ht ▸ h.pair t ht⟩

theorem Wave_mem_mono (h : (Wave s T).mem u) (hT : T' ⊆ T) : (Wave s T').mem u :=
  h.imp fun _ hu => Wave_mono hu hT

theorem Wave_mem_of_le (h : (Wave s T).mem u) (hs : s' ≤ s) : (Wave s' T).mem u :=
  h.imp fun _ hu => Wave_of_le hu hs

theorem Wave_pair_mem (h : (Wave s T).mem u) (ht : t ∈ T) : (Phase.gauge s).mem (u.pair t) :=
  h.imp fun _ hu => hu.pair t ht

end Ground

namespace Ha.Shop

open Ground

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Shop} {s s' t A : ℝ} {T T' : Set ℝ} {f g : Ground E}

section
variable [FiniteDimensional ℝ E] {z : Phase E}

theorem state_valid : (c.state (E := E) s t).Valid where
  nonneg _ _ h := Phase.gauge_valid.nonneg h.2
  mono _ _ _ h le := ⟨h.1, Phase.gauge_valid.mono h.2 le⟩
  closed _ A h := ⟨(h _ (lt_add_one A)).1, Phase.gauge_valid.closed fun B hB => (h B hB).2⟩
  zero := ⟨⟨fits_zero, fits_zero⟩, Phase.gauge_valid.zero⟩
  add _ _ _ _ h g :=
    ⟨⟨h.1.1.add g.1.1, h.1.2.add g.1.2⟩, Phase.gauge_valid.add h.2 g.2⟩
  smul a _ _ h :=
    ⟨⟨h.1.1.smul a, h.1.2.smul a⟩, Phase.gauge_valid.smul a h.2⟩

theorem state_of_le (h : c.state s t z A) (hs : s' ≤ s) : c.state s' t z A :=
  ⟨h.1, Phase.gauge_of_le h.2 hs⟩

theorem state_erase (h : c.state s t z A) : c.erase.state s t z A :=
  ⟨⟨h.1.1.erase, h.1.2.erase⟩, h.2⟩

theorem state_mem : (c.state s t).mem z ↔
    (c.Fits t z.1 ∧ c.Fits t z.2) ∧ (Phase.gauge s).mem z :=
  exists_and_left

theorem state_mem_of_le (h : (c.state s t).mem z) (hs : s' ≤ s) : (c.state s' t).mem z :=
  h.imp fun _ hz => state_of_le hz hs

theorem state_mem_erase (h : (c.state s t).mem z) : (c.erase.state s t).mem z :=
  h.imp fun _ hz => state_erase hz

end

theorem forceBall (h : c.force s T f A) : c.ForceBall s T f A := h

theorem force_valid : (c.force (E := E) s T).Valid where
  nonneg _ _ h := WS_valid.nonneg h.ws
  mono _ _ _ h le := ⟨h.safe, h.cont, WS_valid.mono h.ws le⟩
  closed _ A h :=
    let h' := h _ (lt_add_one A)
    ⟨h'.safe, h'.cont, WS_valid.closed fun B hB => (h B hB).ws⟩
  zero := ⟨fun _ _ => safe_zero, continuousOn_const, WS_valid.zero⟩
  add _ _ _ _ h g :=
    ⟨fun t ht => (h.safe t ht).add (g.safe t ht), h.cont.add g.cont, WS_valid.add h.ws g.ws⟩
  smul a _ _ h :=
    ⟨fun t ht => (h.safe t ht).smul a, h.cont.const_smul a, WS_valid.smul a h.ws⟩

theorem force_of_le (h : c.force s T f A) (hs : s' ≤ s) : c.force s' T f A :=
  ⟨h.safe, h.cont, WS_of_le h.ws (sub_le_sub_right hs _) le_rfl⟩

theorem force_mono (h : c.force s T f A) (hT : T' ⊆ T) : c.force s T' f A :=
  ⟨fun t ht => h.safe t (hT ht), h.cont.mono hT, WS_mono h.ws hT⟩

theorem force_congr (h : c.force s T f A) (he : EqOn f g T) : c.force s T g A :=
  ⟨fun t ht => he ht ▸ h.safe t ht, h.cont.congr he.symm, WS_congr h.ws he⟩

theorem force_erase (h : c.force s T f A) : c.erase.force s T f A :=
  ⟨fun _ _ => safe_erase, h.cont, h.ws⟩

theorem force_mem_of_le (h : (c.force s T).mem f) (hs : s' ≤ s) : (c.force s' T).mem f :=
  h.imp fun _ hf => force_of_le hf hs

theorem force_mem_mono (h : (c.force s T).mem f) (hT : T' ⊆ T) : (c.force s T').mem f :=
  h.imp fun _ hf => force_mono hf hT

theorem force_mem_erase (h : (c.force s T).mem f) : (c.erase.force s T).mem f :=
  h.imp fun _ hf => force_erase hf

end Ha.Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
