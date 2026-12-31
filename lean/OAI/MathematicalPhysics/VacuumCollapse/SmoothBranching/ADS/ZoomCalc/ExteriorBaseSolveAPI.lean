module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Render

/-!
# Ordinary differential equations at the symbolic level

* `SolvesZ F y I`: `y` solves the ODE with vector field `F`.
* `FlowZ F y I`: a solution with uniqueness on any subinterval.
* `flowZ F a x b`: endpoint after flowing from time `a`, position `x` to time `b`.
* `Render.flow`: raw procedure which models `flowZ` under a mere uniqueness
  condition on exact solutions of the symbolic ODE. Importantly, the
  procedure only needs a raw vector field, times and initial point. It need
  not be told a change of variables (moving frame, scaling, ...) that may
  have made the symbolic uniqueness argument possible.
* `FlowLipZ`: Lipschitz hypotheses on a tube.
* `SolveTheory`: criteria for existence, uniqueness, propagation of
  analytic regularity, etc. Includes Gronwall estimates in the field K.
  Time intervals can be traversed in either direction.

The notion of solution includes liftability; this and the use of the
integral formulation help avoid disconnectedness issues that could affect
a naive notion based on derivatives only. One must still beware of unstable
equations: e.g., an exponential which is *zero* on an initial subinterval
may become nonzero. A useful sufficient condition for IVPs is that Gronwall
exponential factors along the interval exist at our scale.

This infrastructure supports the organization of the reflecting argument
(e.g., calculations with characteristic flows); not directly a translation
of the manuscript.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra Set
open Cart (size)

section

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-! ## Solution vocabulary -/

/-- Integral defect, including initial discrepancy. -/
@[expose] def defectZ (F : K → A → A) (a : K) (x : A) (y : K → A) (t : K) : A :=
  y t - x - ∫ᶻ s in a..t, F s (y s)

variable [Reps A R]

/-- A solution on a set of times. -/
structure SolvesZ (F : K → A → A) (y : K → A) (I : Set K) : Prop where
  lifts : LiftsOn y I
  lifts_rhs : LiftsOn (fun t => F t (y t)) I
  sub {a b : K} : uIcc a b ⊆ I → y b - y a = ∫ᶻ t in a..b, F t (y t)

/-- A solution with uniqueness through any point of its graph, in both
time directions. We require uniqueness on each closed subinterval, i.e.,
competing solutions need only exist there. -/
structure FlowZ (F : K → A → A) (y : K → A) (I : Set K) : Prop
    extends SolvesZ F y I where
  unique {a b : K} {z : K → A} :
    uIcc a b ⊆ I → SolvesZ F z (uIcc a b) → z a = y a → z b = y b

open Classical in
/-- Flow endpoint (meaningful when uniqueness is known). -/
def flowZ (F : K → A → A) (a : K) (x : A) (b : K) : A :=
  if h : ∃ y, SolvesZ F y (uIcc a b) ∧ y a = x then h.choose b else x

variable {F G : K → A → A} {y z : K → A} {I J : Set K} {a b : K} {x : A}

namespace SolvesZ

theorem mono (h : SolvesZ F y I) (hJ : J ⊆ I) : SolvesZ F y J :=
  ⟨h.lifts.mono hJ, h.lifts_rhs.mono hJ, fun g => h.sub (g.trans hJ)⟩

theorem copy (h : SolvesZ F y I) (e : EqOn y z I)
    (g : ∀ t ∈ I, F t (y t) = G t (z t)) : SolvesZ G z I := by
  refine ⟨h.lifts.congr e, h.lifts_rhs.congr g, ?_⟩
  intro a b hs
  rw [← e (hs left_mem_uIcc), ← e (hs right_mem_uIcc), h.sub hs]
  apply integralZ_congr'
  rw [boxZ_set_k]
  exact fun t ht => g t (hs ht)

theorem congr (h : SolvesZ F y I) (e : EqOn y z I) : SolvesZ F z I :=
  h.copy e (fun t ht => congrArg (F t) (e ht))

theorem congr_field (h : SolvesZ F y I) (e : ∀ t ∈ I, F t (y t) = G t (y t)) :
    SolvesZ G y I :=
  h.copy (fun _ _ => rfl) e

theorem defect (h : SolvesZ F y I) (hs : uIcc a b ⊆ I) :
    defectZ F a (y a) y b = 0 :=
  sub_eq_zero.mpr (h.sub hs)

end SolvesZ

@[simp] theorem flowZ_self (F : K → A → A) (a : K) (x : A) : flowZ F a x a = x := by
  rw [flowZ]
  split
  · rename_i h
    exact h.choose_spec.2
  · rfl

namespace FlowZ

theorem mono (h : FlowZ F y I) (hJ : J ⊆ I) : FlowZ F y J :=
  ⟨h.toSolvesZ.mono hJ, fun g => h.unique (g.trans hJ)⟩

theorem congr (h : FlowZ F y I) (e : EqOn y z I) : FlowZ F z I := by
  refine ⟨h.toSolvesZ.congr e, ?_⟩
  intro a b z' hs
  rw [← e (hs left_mem_uIcc), ← e (hs right_mem_uIcc)]
  exact h.unique hs

theorem flow_eq (h : FlowZ F y I) (hs : uIcc a b ⊆ I) : flowZ F a (y a) b = y b := by
  have ex : ∃ z, SolvesZ F z (uIcc a b) ∧ z a = y a := ⟨y, h.toSolvesZ.mono hs, rfl⟩
  rw [flowZ, dite_eq_left ex]
  exact h.unique hs ex.choose_spec.1 ex.choose_spec.2

theorem eqOn (h : FlowZ F y I) (hI : I.OrdConnected) (ha : a ∈ I) :
    EqOn (flowZ F a (y a)) y I :=
  fun _ hb => h.flow_eq (hI.uIcc_subset ha hb)

theorem flow (h : FlowZ F y I) (hI : I.OrdConnected) (ha : a ∈ I) :
    FlowZ F (flowZ F a (y a)) I :=
  h.congr (h.eqOn hI ha).symm

end FlowZ

end

/-! ## Real procedure -/

namespace Render
variable {R : Type} [AddCommGroup R] [Module ℝ R]

/-- `n` explicit Euler steps, with stride `h`. -/
@[expose] def euler (f : ℝ → R → R) (a : ℝ) (x : R) (h : ℝ) : ℕ → R
  | 0 => x
  | n+1 => euler f a x h n + h • f (a + n * h) (euler f a x h n)

/-- Choose a cluster point of the Euler endpoints as step count increases. -/
@[expose] def flow (f : ℝ → R → R) (a : ℝ) (x : R) (b : ℝ) : R :=
  cluster (fun n => euler f a x ((b-a) / n) n)

end Render

/-! ## Tubes and Lipschitz hypotheses -/

section
variable [Zoom]

/-- Exponential loss (used assuming `ExpOK`). -/
@[expose] def growthZ (L : K → K) (a b : K) : K :=
  K.exp |∫ᶻ t in a..b, L t|

@[expose] def tubeZ {A : Type} (I : Set K) (D : K → Set A) : Set (K × A) :=
  {p | p.1 ∈ I ∧ p.2 ∈ D p.1}

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- A uniform margin of room around a path. -/
@[expose] def TubeRoomZ (I : Set K) (D : K → Set A) (y : K → A) : Prop :=
  ∃ r : K, 0 < r ∧ ∀ t ∈ I, ∀ x, size (x - y t) ≤ r → x ∈ D t

/-- Lipschitz condition whose Gronwall losses are available. -/
structure FlowLipZ [Reps A R] (F : K → A → A) (I : Set K) (D : K → Set A)
    (L : K → K) : Prop where
  lifts : LiftsOn (Function.uncurry F) (tubeZ I D)
  lip : ∀ t ∈ I, ∀ x ∈ D t, ∀ y ∈ D t, size (F t x - F t y) ≤ L t * size (x - y)
  liftsL : LiftsOn L I
  nonneg : ∀ t ∈ I, 0 ≤ L t
  expOK {a b : K} : uIcc a b ⊆ I → ExpOK |∫ᶻ t in a..b, L t|

/-- Lossless at the level of prices. -/
structure FlowSoftZ [Reps A R] (F : K → A → A) (I : Set K) (D : K → Set A)
    (L : K → K) : Prop extends FlowLipZ F I D L where
  price_growth {a b : K} : uIcc a b ⊆ I → Price 0 (growthZ L a b)

variable [Reps A R] {F : K → A → A} {I J : Set K} {D D' : K → Set A} {L : K → K}

theorem FlowLipZ.mono (h : FlowLipZ F I D L) (hJ : J ⊆ I) (hD : ∀ t ∈ J, D' t ⊆ D t) :
    FlowLipZ F J D' L where
  lifts := h.lifts.mono fun _ hp => ⟨hJ hp.1, hD _ hp.1 hp.2⟩
  lip t ht x hx y hy := h.lip t (hJ ht) x (hD t ht hx) y (hD t ht hy)
  liftsL := h.liftsL.mono hJ
  nonneg t ht := h.nonneg t (hJ ht)
  expOK g := h.expOK (g.trans hJ)

theorem FlowLipZ.restrict_time (h : FlowLipZ F I D L) (hJ : J ⊆ I) :
    FlowLipZ F J D L :=
  h.mono hJ (fun _ _ => .rfl)

theorem FlowSoftZ.mono (h : FlowSoftZ F I D L) (hJ : J ⊆ I) (hD : ∀ t ∈ J, D' t ⊆ D t) :
    FlowSoftZ F J D' L :=
  ⟨h.toFlowLipZ.mono hJ hD, fun g => h.price_growth (g.trans hJ)⟩

theorem FlowSoftZ.restrict_time (h : FlowSoftZ F I D L) (hJ : J ⊆ I) :
    FlowSoftZ F J D L :=
  h.mono hJ (fun _ _ => .rfl)

/-- A real bound on each integral suffices for the price conditions. -/
theorem FlowSoftZ.of_limited
    (hl : LiftsOn (Function.uncurry F) (tubeZ I D))
    (hlip : ∀ t ∈ I, ∀ x ∈ D t, ∀ y ∈ D t, size (F t x - F t y) ≤ L t * size (x - y))
    (hL : LiftsOn L I) (hn : ∀ t ∈ I, 0 ≤ L t)
    (hM : ∀ a b, uIcc a b ⊆ I → ∃ C : ℝ, |∫ᶻ t in a..b, L t| ≤ K.real C) :
    FlowSoftZ F I D L := by
  have ok a b (hs : uIcc a b ⊆ I) : ExpOK |∫ᶻ t in a..b, L t| := by
    obtain ⟨C,hC⟩ := hM a b hs
    exact (ExpOK.real C).of_le hC
  refine ⟨⟨hl, hlip, hL, hn, fun hs => ok _ _ hs⟩, ?_⟩
  intro a b hs
  obtain ⟨C,hC⟩ := hM a b hs
  have := K.exp_le_exp (.real C) hC
  rw [K.exp_real] at this
  exact (Price.real _).of_le (K.exp_nonneg (ok a b hs)) this

theorem FlowLipZ.lifts_rhs (h : FlowLipZ F I D L) {y : K → A} (hy : LiftsOn y I)
    (hm : ∀ t ∈ I, y t ∈ D t) :
    LiftsOn (fun t => F t (y t)) I :=
  h.lifts.comp (LiftsOn.id.pair hy) (fun t ht => ⟨ht,hm t ht⟩)

end

/-! ## Contracts

Use the single assembly input `[SolveTheory]` below.
-/

local macro "∀cart " A:ident R:ident ", " e:term : term =>
  `(∀ [Zoom] {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      {$R : Type} [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)

namespace SolveAPI

/-! ### Basic manipulations of solutions -/

class Basic : Prop where
  hasDifZ :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I : Set K} {t : K},
      SolvesZ F y I → NearZ t I → HasDifZ y t 1 (F t (y t))

  of_hasDifZ :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I : Set K},
      LiftsOn y I → LiftsOn (fun t => F t (y t)) I →
      (∀ t, NearZ t I → HasDifZ y t 1 (F t (y t))) →
      SolvesZ F y I

  /-- On an interval one base point suffices. -/
  of_sub :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I : Set K} {a : K},
      I.OrdConnected → a ∈ I →
      LiftsOn y I → LiftsOn (fun t => F t (y t)) I →
      (∀ t ∈ I, y t - y a = ∫ᶻ s in a..t, F s (y s)) →
      SolvesZ F y I

  affine :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I J : Set K} {a c : K},
      SolvesZ F y I → MapsTo (fun t => a + t * c) J I →
      SolvesZ (fun t x => c • F (a + t * c) x) (fun t => y (a + t * c)) J

  flow_affine :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I J : Set K} {a c : K},
      FlowZ F y I → MapsTo (fun t => a + t * c) J I →
      FlowZ (fun t x => c • F (a + t * c) x) (fun t => y (a + t * c)) J

  /-- Weak first exit: no minimality claimed. -/
  first_exit :
    ∀ [Zoom] {a b : K} {f : K → K}, LiftsOn f (uIcc a b) → f a ≤ 0 → 0 ≤ f b →
      ∃ c ∈ uIcc a b, f c = 0 ∧ ∀ t ∈ uIcc a c, f t ≤ 0

  /-- To prove uniqueness it suffices to compare nearby solutions.
  The test radius may depend on the closed subinterval; the competitor
  may live on any initial portion of it. -/
  of_near :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I : Set K}, SolvesZ F y I →
      (∀ a b, uIcc a b ⊆ I → ∃ r : K, 0 < r ∧
        ∀ c ∈ uIcc a b, ∀ z, SolvesZ F z (uIcc a c) → z a = y a →
          (∀ t ∈ uIcc a c, size (z t - y t) ≤ r) → z c = y c) →
      FlowZ F y I

  congr_field_near :
    ∀cart A R, ∀ {F G : K → A → A} {y : K → A} {I : Set K},
      FlowZ F y I →
      (∀ a b, uIcc a b ⊆ I → ∃ r : K, 0 < r ∧
        ∀ t ∈ uIcc a b, ∀ x, size (x - y t) ≤ r → F t x = G t x) →
      FlowZ G y I

  of_split :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I : Set K} {c : K},
      SolvesZ F y (I ∩ Iic c) → SolvesZ F y (I ∩ Ici c) → c ∈ I → SolvesZ F y I

  flow_of_split :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {I : Set K} {c : K},
      FlowZ F y (I ∩ Iic c) → FlowZ F y (I ∩ Ici c) → c ∈ I → FlowZ F y I

  room_ball :
    ∀cart A R, ∀ {c y : K → A} {I : Set K} {r : K → K},
      CompactZ I → LiftsOn c I → LiftsOn y I → LiftsOn r I →
      (∀ t ∈ I, size (y t - c t) < r t) →
      TubeRoomZ I (fun t => {x | size (x - c t) ≤ r t}) y

  room_disc :
    ∀cart A R, ∀ {d : ℝ} {c y : K → A} {I : Set K},
      (∀ t ∈ I, y t ∈ disc d (c t)) → TubeRoomZ I (fun t => disc d (c t)) y

/-! ### Existence and rendering -/

class Peano : Prop where
  /-- Existence via an a priori bound on every partial solution through `x`. -/
  exists_solvesZ :
    ∀cart A R, ∀ {F : K → A → A} {c : K → A} {a b : K} {x : A} {r : K → K},
      LiftsOn c (uIcc a b) → LiftsOn r (uIcc a b) →
      (∀ t ∈ uIcc a b, 0 < r t) →
      LiftsOn (Function.uncurry F)
        (tubeZ (uIcc a b) (fun t => {z | size (z - c t) ≤ r t})) →
      size (x - c a) < r a →
      (∀ t ∈ uIcc a b, ∀ y, SolvesZ F y (uIcc a t) → y a = x →
        (∀ s ∈ uIcc a t, size (y s - c s) ≤ r s) →
        size (y t - c t) < r t) →
      ∃ y, SolvesZ F y (uIcc a b) ∧ y a = x ∧ ∀ t ∈ uIcc a b, size (y t - c t) < r t

  /-- Euler convergence given uniqueness on prefixes. Only the endpoint is
  read. The model need only work on a neighborhood of the trajectory. -/
  euler_reads :
    ∀cart A R, ∀ {F : K → A → A} {y : K → A} {a b : K} {D : K → Set A}
      {g : Hy (ℝ → R → R)} {s t : Hy ℝ} {x : Hy R} {n : Hy ℕ},
      SolvesZ F y (uIcc a b) →
      (∀ c ∈ uIcc a b, ∀ z, SolvesZ F z (uIcc a c) → z a = y a → z c = y c) →
      ModelsOn (Function.uncurry F) (Function.uncurry g) (tubeZ (uIcc a b) D) →
      TubeRoomZ (uIcc a b) D y →
      Reads a s → Reads (y a) x → Reads b t → ZBox.Fine n →
      Reads (y b) (Render.euler g s x ((t-s)/n) n)

end SolveAPI

section Render

export SolveAPI.Peano (exists_solvesZ euler_reads)

variable [Zoom]

private theorem tail_fine : ∃ N : Hy ℕ, ∀ n : Hy ℕ, Ev (N ≤ n) → ZBox.Fine n := by
  obtain ⟨ε, hp, hf⟩ := Render.exists_pos_flat
  refine ⟨⌈1 / ε⌉₊, fun n hn => ?_⟩
  have hb : Ev (1 / ε ≤ n) := hn.mono fun h => (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have hnr : Ev (0 < (n : ℝ)) := (hp.and hb).mono fun h => (one_div_pos.mpr h.1).trans_le h.2
  refine ⟨hnr.mono (fun h => Nat.cast_pos.mp h), hf.of_bound ?_⟩
  refine .of_le (hnr.mono fun h => (one_div_pos.mpr h).le) ?_
  filter_upwards [hnr, hp, hb] with i hi he h
  rwa [div_le_iff₀ hi, mul_comm, ← div_le_iff₀ he]

variable [SolveAPI.Peano]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem SolvesZ.reads_of_unique
    {F : K → A → A} {y : K → A} {a b : K} {D : K → Set A}
    {g : Hy (ℝ → R → R)} {s t : Hy ℝ} {x : Hy R}
    (h : SolvesZ F y (uIcc a b))
    (hu : ∀ c ∈ uIcc a b, ∀ z, SolvesZ F z (uIcc a c) → z a = y a → z c = y c)
    (hm : ModelsOn (Function.uncurry F) (Function.uncurry g) (tubeZ (uIcc a b) D))
    (hd : TubeRoomZ (uIcc a b) D y)
    (ha : Reads a s) (hx : Reads (y a) x) (hb : Reads b t) :
    Reads (y b) (Render.flow g s x t) := by
  obtain ⟨N, hN⟩ := tail_fine
  exact Render.cluster_reads N fun n hn =>
    euler_reads h hu hm hd ha hx hb (hN n hn)

/-- Deterministic renderer reads the endpoint without being told the
symbolic solution or the validity tube. -/
theorem FlowZ.reads
    {F : K → A → A} {y : K → A} {a b : K} {D : K → Set A}
    {g : Hy (ℝ → R → R)} {s t : Hy ℝ} {x : Hy R}
    (h : FlowZ F y (uIcc a b))
    (hm : ModelsOn (Function.uncurry F) (Function.uncurry g) (tubeZ (uIcc a b) D))
    (hd : TubeRoomZ (uIcc a b) D y)
    (ha : Reads a s) (hx : Reads (y a) x) (hb : Reads b t) :
    Reads (y b) (Render.flow g s x t) :=
  h.toSolvesZ.reads_of_unique
    (fun _ hc _ => h.unique (uIcc_subset_uIcc_left hc)) hm hd ha hx hb

/-- With a parameter, endpoint as function of the parameter lifts.
No lift hypothesis on the tubes or their widths. -/
theorem liftsOn_flowZ
    {P S : Type} [Reps P S] {U : Set P}
    {F : P → K → A → A} {y : P → K → A} {a b : P → K} {D : P → K → Set A}
    (h : ∀ p ∈ U, FlowZ (F p) (y p) (uIcc (a p) (b p)))
    (hl : LiftsOn (fun z : P × K × A => F z.1 z.2.1 z.2.2)
      {z | z.1 ∈ U ∧ z.2 ∈ tubeZ (uIcc (a z.1) (b z.1)) (D z.1)})
    (hd : ∀ p ∈ U, TubeRoomZ (uIcc (a p) (b p)) (D p) (y p))
    (ha : LiftsOn a U) (hx : LiftsOn (fun p => y p (a p)) U) (hb : LiftsOn b U) :
    LiftsOn (fun p => y p (b p)) U := by
  refine ⟨fun q => Render.flow (fun t z => hl.model (q, t, z))
    (ha.model q) (hx.model q) (hb.model q), ?_⟩
  intro p hp q hq
  exact (h p hp).reads (fun _ hm _ hr => hl.models ⟨hp,hm⟩ (hq.pair hr)) (hd p hp)
    (ha.models hp hq) (hx.models hp hq) (hb.models hp hq)

end Render

namespace SolveAPI

/-! ### Gronwall -/

class Gronwall : Prop where
  /-- Integral inequality form of Gronwall. -/
  gronwallZ :
    ∀ [Zoom] {f L : K → K} {a b M : K},
      LiftsOn f (uIcc a b) → (∀ t ∈ uIcc a b, 0 ≤ f t) →
      LiftsOn L (uIcc a b) → (∀ t ∈ uIcc a b, 0 ≤ L t) →
      ExpOK |∫ᶻ t in a..b, L t| →
      (∀ t ∈ uIcc a b, f t ≤ M + |∫ᶻ s in a..t, L s * f s|) →
      f b ≤ M * growthZ L a b

  growthZ_mono :
    ∀ [Zoom] {L : K → K} {a b c d : K},
      LiftsOn L (uIcc a b) → (∀ t ∈ uIcc a b, 0 ≤ L t) →
      ExpOK |∫ᶻ t in a..b, L t| →
      uIcc c d ⊆ uIcc a b →
      growthZ L c d ≤ growthZ L a b

  /-- Robust bound with a test only along two given paths. -/
  le_defect :
    ∀cart A R, ∀ {F : K → A → A} {y z : K → A} {L : K → K} {a b M : K},
      SolvesZ F y (uIcc a b) →
      LiftsOn z (uIcc a b) → LiftsOn (fun t => F t (z t)) (uIcc a b) →
      LiftsOn L (uIcc a b) → (∀ t ∈ uIcc a b, 0 ≤ L t) →
      ExpOK |∫ᶻ t in a..b, L t| →
      (∀ t ∈ uIcc a b, size (F t (y t) - F t (z t)) ≤ L t * size (y t - z t)) →
      (∀ t ∈ uIcc a b, size (defectZ F a (y a) z t) ≤ M) →
      size (y b - z b) ≤ M * growthZ L a b

  le_initial :
    ∀cart A R, ∀ {F : K → A → A} {y z : K → A} {L : K → K} {a b : K},
      SolvesZ F y (uIcc a b) → SolvesZ F z (uIcc a b) →
      LiftsOn L (uIcc a b) → (∀ t ∈ uIcc a b, 0 ≤ L t) →
      ExpOK |∫ᶻ t in a..b, L t| →
      (∀ t ∈ uIcc a b, size (F t (y t) - F t (z t)) ≤ L t * size (y t - z t)) →
      size (y b - z b) ≤ size (y a - z a) * growthZ L a b

  /-- On a soft tube (lossless at price level), exact equivalence between
  defect control and solution error control. -/
  price_defect_iff :
    ∀cart A R, ∀ {F : K → A → A} {I : Set K} {D : K → Set A} {L : K → K}
      {y z : K → A} {a : K} {p : ℝ},
      FlowSoftZ F I D L → I.OrdConnected → a ∈ I →
      SolvesZ F y I → (∀ t ∈ I, y t ∈ D t) →
      LiftsOn z I → (∀ t ∈ I, z t ∈ D t) →
      ((∀ t ∈ I, Price p (defectZ F a (y a) z t)) ↔
        ∀ t ∈ I, Price p (y t - z t))

  /-- Uniqueness for any solution with room in a Lipschitz tube.
  Room only required on closed subintervals. -/
  flow_of_solves :
    ∀cart A R, ∀ {F : K → A → A} {I : Set K} {D : K → Set A} {L : K → K} {y : K → A},
      FlowLipZ F I D L → SolvesZ F y I →
      (∀ a b, uIcc a b ⊆ I → TubeRoomZ (uIcc a b) D y) →
      FlowZ F y I

  /-- Differentiable variant (forward). Does not need liftability of the derivative. -/
  gronwallZ_diff :
    ∀ [Zoom] {f L : K → K} {a b : K}, a ≤ b →
      LiftsOn f (Icc a b) →
      LiftsOn L (Icc a b) → (∀ t ∈ Icc a b, 0 ≤ L t) →
      ExpOK |∫ᶻ t in a..b, L t| →
      (∀ t ∈ Ioo a b, ∃ d, HasDifZ f t 1 d ∧ d ≤ L t * f t) →
      f b ≤ f a * growthZ L a b

  /-- Handy for constructing Lipschitz hypotheses from a single integral bound. -/
  abs_int_mono :
    ∀ [Zoom] {L : K → K} {a b c d : K},
      LiftsOn L (uIcc a b) → (∀ t ∈ uIcc a b, 0 ≤ L t) →
      uIcc c d ⊆ uIcc a b →
      |∫ᶻ t in c..d, L t| ≤ |∫ᶻ t in a..b, L t|

/-! ### Initial value problems -/

class IVP : Prop where

  /-- Solve near an approximate solution `c`. The defect is measured from
  the desired initial value `x`. Compare each prefix error against the radius
  at that prefix's endpoint. -/
  ivp_ball :
    ∀cart A R, ∀ {F : K → A → A} {I : Set K} {c : K → A} {r L : K → K} {a : K} {x : A},
      FlowLipZ F I (fun t => {z | size (z - c t) ≤ r t}) L →
      I.OrdConnected → a ∈ I →
      LiftsOn c I → LiftsOn r I →
      (∀ b ∈ I, ∀ t ∈ uIcc a b, size (defectZ F a x c t) * growthZ L a b < r b) →
      FlowZ F (flowZ F a x) I ∧ ∀ t ∈ I, size (flowZ F a x t - c t) < r t

  /-- Global Lipschitz case. -/
  ivp :
    ∀cart A R, ∀ {F : K → A → A} {I : Set K} {L : K → K} {a : K},
      FlowLipZ F I (fun _ => univ) L → I.OrdConnected → a ∈ I →
      ∀ x : A, FlowZ F (flowZ F a x) I

  /-- On a disc with price-zero Gronwall loss only a high-price defect is needed. -/
  ivp_disc :
    ∀cart A R, ∀ {F : K → A → A} {I : Set K} {d : ℝ} {c : K → A} {L : K → K} {a : K} {x : A},
      FlowSoftZ F I (fun t => disc d (c t)) L →
      I.OrdConnected → a ∈ I → LiftsOn c I →
      (∀ t ∈ I, High d (defectZ F a x c t)) →
      FlowZ F (flowZ F a x) I ∧ ∀ t ∈ I, flowZ F a x t ∈ disc d (c t)

/-! ### Analytic regularity -/

class Analytic : Prop where
  /-- Analytic dependence by an implicit interpolation argument.
  The solutions `y p`, `p ∈ delta`, run from `a` to `b`, in discs around
  moving centers. The Gronwall loss on the discs is price zero. No time
  analyticity required.

  To use the result at intermediate times, just restrict the hypotheses.
  For `c` constant in `p`, one typical center is `y 0`. -/
  arc_solution :
    ∀cart A R, ∀ {F : K → K → A → A} {y c : K → K → A} {a b : K} {d : ℝ},
      (∀ p ∈ delta, SolvesZ (F p) (y p) (uIcc a b)) →
      (∀ p ∈ delta, ∃ L, FlowSoftZ (F p) (uIcc a b) (fun t => disc d (c p t)) L) →
      (∀ p ∈ delta, LiftsOn (c p) (uIcc a b)) →
      (∀ p ∈ delta, ∀ t ∈ uIcc a b, y p t ∈ disc d (c p t)) →
      (∀ t ∈ uIcc a b, Arc (fun p => c p t)) →
      (∀ t ∈ uIcc a b, ∀ z, Arc z → (∀ p ∈ delta, z p ∈ disc d (c p t)) →
        Arc (fun p => F p t (z p))) →
      Arc (fun p => y p a) → Arc (fun p => y p b)

  /-- Moving endpoints, via affine reparametrization. Only need arc tests
  along the family of intervals at each fixed interpolation fraction. -/
  arc_solution_moving :
    ∀cart A R, ∀ {F : K → K → A → A} {y c : K → K → A} {a b : K → K} {d : ℝ},
      (∀ p ∈ delta, SolvesZ (F p) (y p) (uIcc (a p) (b p))) →
      (∀ p ∈ delta, ∃ L, FlowSoftZ (F p) (uIcc (a p) (b p)) (fun t => disc d (c p t)) L) →
      (∀ p ∈ delta, LiftsOn (c p) (uIcc (a p) (b p))) →
      (∀ p ∈ delta, ∀ t ∈ uIcc (a p) (b p), y p t ∈ disc d (c p t)) →
      (∀ u ∈ Icc (0 : K) 1, Arc (fun p => c p (a p + u * (b p - a p)))) →
      (∀ u ∈ Icc (0 : K) 1, ∀ z, Arc z →
        (∀ p ∈ delta, z p ∈ disc d (c p (a p + u * (b p - a p)))) →
        Arc (fun p => (b p - a p) • F p (a p + u * (b p - a p)) (z p))) →
      Arc (fun p => y p (a p)) → Arc (fun p => y p (b p))

  /-- Analyticity in time. -/
  hol_solution :
    ∀cart A R, ∀ {F : K → A → A} {y c : K → A} {L : K → K} {I : Set K} {d : ℝ},
      FlowSoftZ F I (fun t => disc d (c t)) L →
      I.OrdConnected →
      SolvesZ F y I → (∀ t ∈ I, y t ∈ disc d (c t)) →
      LiftsOn c I → Hol c I →
      Hol (Function.uncurry F) (tubeZ I (fun t => disc d (c t))) →
      Hol y I

  /-- Differentiate an analytic family of solutions in a parameter,
  on a fixed time interval, given a candidate variational RHS. -/
  solvesZ_variation :
    ∀cart A R, ∀ {F : K → K → A → A} {y : K → K → A} {a b : K}
      {G : K → A → A} {z : K → A} {p v : K},
      (∀ q ∈ delta, SolvesZ (F q) (y q) (uIcc a b)) →
      (∀ t ∈ uIcc a b, Arc (fun q => y q t)) →
      (∀ t ∈ uIcc a b, Arc (fun q => F q t (y q t))) →
      p ∈ delta →
      (∀ t ∈ uIcc a b, HasDifZ (fun q => y q t) p v (z t)) →
      (∀ t ∈ uIcc a b, HasDifZ (fun q => F q t (y q t)) p v (G t (z t))) →
      SolvesZ G z (uIcc a b)

end SolveAPI

/-- ODE API. Use `[SolveTheory]` in assembly; the individual subtheories
are only implementation details for staging the proofs. -/
class SolveTheory : Prop where
  basic : SolveAPI.Basic
  peano : SolveAPI.Peano
  gronwall : SolveAPI.Gronwall
  ivp : SolveAPI.IVP
  analytic : SolveAPI.Analytic

attribute [instance] SolveTheory.basic SolveTheory.peano SolveTheory.gronwall
  SolveTheory.ivp SolveTheory.analytic

namespace SolvesZ
export SolveAPI.Basic (hasDifZ of_hasDifZ of_sub affine of_split)
export SolveAPI.Gronwall (le_defect le_initial)
end SolvesZ

namespace FlowZ
export SolveAPI.Basic (of_near congr_field_near)
alias affine := SolveAPI.Basic.flow_affine
alias of_split := SolveAPI.Basic.flow_of_split
end FlowZ

namespace LiftsOn
export SolveAPI.Basic (first_exit)
end LiftsOn

namespace TubeRoomZ
export SolveAPI.Basic (room_ball room_disc)
end TubeRoomZ

export SolveAPI.Gronwall (gronwallZ growthZ_mono gronwallZ_diff)

namespace FlowLipZ
export SolveAPI.Gronwall (flow_of_solves abs_int_mono)
export SolveAPI.IVP (ivp_ball ivp)
end FlowLipZ

namespace FlowSoftZ
export SolveAPI.Gronwall (price_defect_iff)
export SolveAPI.IVP (ivp_disc)
export SolveAPI.Analytic (hol_solution)
end FlowSoftZ

export SolveAPI.Analytic (arc_solution arc_solution_moving solvesZ_variation)

/-! ## Convenience consequences -/

section
variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R]
variable {F : K → A → A} {I : Set K} {D : K → Set A} {L : K → K}
  {y z : K → A} {a b : K}

theorem FlowLipZ.one_le_growth (h : FlowLipZ F I D L) (hs : uIcc a b ⊆ I) :
    1 ≤ growthZ L a b := by
  rw [growthZ, ← K.exp_zero]
  exact K.exp_le_exp (h.expOK hs) (abs_nonneg _)

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem FlowLipZ.bound [SolveAPI.Gronwall] (h : FlowLipZ F I D L)
    (hy : SolvesZ F y I) (my : ∀ t ∈ I, y t ∈ D t)
    (hz : LiftsOn z I) (mz : ∀ t ∈ I, z t ∈ D t)
    (hs : uIcc a b ⊆ I) {M : K}
    (hm : ∀ t ∈ uIcc a b, size (defectZ F a (y a) z t) ≤ M) :
    size (y b - z b) ≤ M * growthZ L a b :=
  (hy.mono hs).le_defect (hz.mono hs) ((h.lifts_rhs hz mz).mono hs)
    (h.liftsL.mono hs) (fun t ht => h.nonneg t (hs ht)) (h.expOK hs)
    (fun t ht => h.lip t (hs ht) _ (my _ (hs ht)) _ (mz _ (hs ht))) hm

theorem FlowLipZ.compare [SolveAPI.Gronwall] (h : FlowLipZ F I D L)
    (hy : SolvesZ F y I) (my : ∀ t ∈ I, y t ∈ D t)
    (hz : SolvesZ F z I) (mz : ∀ t ∈ I, z t ∈ D t)
    (hs : uIcc a b ⊆ I) :
    size (y b - z b) ≤ size (y a - z a) * growthZ L a b :=
  (hy.mono hs).le_initial (hz.mono hs) (h.liftsL.mono hs)
    (fun t ht => h.nonneg t (hs ht)) (h.expOK hs)
    (fun t ht => h.lip t (hs ht) _ (my _ (hs ht)) _ (mz _ (hs ht)))

theorem FlowZ.of_tube [SolveAPI.Basic] (hy : SolvesZ F y I)
    (hd : TubeRoomZ I D y)
    (hu : ∀ a b, uIcc a b ⊆ I → ∀ z, SolvesZ F z (uIcc a b) → z a = y a →
      (∀ t ∈ uIcc a b, z t ∈ D t) → z b = y b) :
    FlowZ F y I := by
  obtain ⟨r, hp, hr⟩ := hd
  refine .of_near hy fun a _ hs => ⟨r, hp, fun c hc z hz he hm => ?_⟩
  have hc' : uIcc a c ⊆ I := (uIcc_subset_uIcc_left hc).trans hs
  exact hu a c hc' z hz he (fun t ht => hr t (hc' ht) _ (hm t ht))

/-- Special case using the solution at parameter zero for centers. -/
theorem arc_solution_zero [SolveAPI.Analytic]
    {F : K → K → A → A} {y : K → K → A} {d : ℝ}
    (hy : ∀ p ∈ delta, SolvesZ (F p) (y p) (uIcc a b))
    (h : ∀ p ∈ delta, ∃ L, FlowSoftZ (F p) (uIcc a b) (fun t => disc d (y 0 t)) L)
    (my : ∀ p ∈ delta, ∀ t ∈ uIcc a b, y p t ∈ disc d (y 0 t))
    (hf : ∀ t ∈ uIcc a b, ∀ z, Arc z → MapsTo z delta (disc d (y 0 t)) →
      Arc (fun p => F p t (z p)))
    (ha : Arc (fun p => y p a)) :
    Arc (fun p => y p b) :=
  arc_solution (c := fun _ => y 0) hy h (fun _ _ => (hy 0 High.zero).lifts) my
    (fun _ _ => Arc.const _) hf ha

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
