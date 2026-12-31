module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAdmissible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearFProp

/-!
# Evolution API for Rf

* See `Micro.FGenOn`, `prop`, `respond` for propagators.
* `Sys.gen`: generator including the low potential from the remainder field;
  `Sys.lin` without potential (both Galerkin, all ports).
* Ordinary support, continuity, reality lemmas. `GenBase` records the regularity
  needed of the building blocks.
* `EnergyAPI`:
  * Rf8.2, high derivatives for the nonlinear equation, from LP envelopes.
    Here done for Galerkin uniformly as the regularization is removed.
  * Rf5, propagation under low potential: sharp L² and Sobolev, band leakage.
    Insertion estimates for the potential operator.
* Open propagation estimates (Rf5.4) have a separate API over this.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped FilterAll

open Micro Ultra Set
open scoped FastInstances

variable {I : Type} {X : Indices}

/-! ## Flavors of the potential -/

inductive Flavor
| hard
| soft

def Flavor.mu (f : Flavor) (N : ℝ) : ℝ :=
  match f with
  | .hard => N ^ (0.9999 : ℝ)
  | .soft => N ^ (0.39 : ℝ)

def Flavor.nu (f : Flavor) (N : ℝ) : ℝ :=
  match f with
  | .hard => N ^ (0.99995 : ℝ)
  | .soft => N ^ (0.44 : ℝ)

/-- Low cut applied to the history. -/
def low (f : Flavor) (N : ℝ) : FOp 3 I I :=
  lpLow (f.mu N)

/-- Limit insertions to high inputs. At lower frequencies those
insertions will not be needed to get closure. -/
def gate (f : Flavor) (N : ℝ) : FOp 3 I I :=
  1 - lpLow (f.nu N)

namespace Sys

variable (s : Sys I X)

/-- Potential before gating, with low argument `z`. -/
def pot (N t : ℝ) (z : FSeq 3 I) : FOp 3 I I :=
  (2:ℂ) • s.q N t z + (3:ℂ) • s.c N t z z

/-- Potential operator insertion in the evolution generator.
`v` is the value of the history at time t. The low cut on v and
the input gate keep frequency shifts small. -/
def ins (N : ℝ) (f : Flavor) (t : ℝ) (v : FSeq 3 I) : FOp 3 I I :=
  s.pot N t (low f N v) ∘ₗ gate f N

/-- Galerkin generator with potential. -/
def gen (N : ℝ) (f : Flavor) (r : ℝ → FSeq 3 I) (t : ℝ) : FOp 3 I I :=
  s.lin N t + s.ins N f t (r t)

theorem pot_apply (N t z u) :
    s.pot N t z u = (2:ℂ) • s.q N t z u + (3:ℂ) • s.c N t z z u := rfl

theorem ins_apply (N f t v u) :
    s.ins N f t v u = s.pot N t (low f N v) (gate f N u) := rfl

theorem gen_apply (N f r t u) :
    s.gen N f r t u = s.lin N t u + s.ins N f t (r t) u := rfl

theorem pot_zero (N t) : s.pot N t 0 = 0 := by
  simp only [pot, map_zero, smul_zero, add_zero]

theorem ins_zero (N f t) : s.ins N f t 0 = 0 := by
  rw [ins, map_zero, pot_zero, LinearMap.zero_comp]

theorem gen_zero (N f) : s.gen N f 0 = s.lin N := by
  funext t
  rw [gen, Pi.zero_apply, ins_zero, add_zero]

theorem gen_congr {r r' : ℝ → FSeq 3 I} {T : Set ℝ}
    (N f) (h : EqOn r r' T) : EqOn (s.gen N f r) (s.gen N f r') T :=
  fun _ ht => by rw [gen, gen, h ht]

end Sys

attribute [irreducible] Sys.pot Sys.ins Sys.gen

/-! ## Support -/

theorem gate_eqOn (f : Flavor) (N : ℝ) {S : Set (Λ 3 × I)}
    {x y : FSeq 3 I} (h : EqOn x y S) :
    EqOn (gate f N x) (gate f N y) S := by
  intro i hi
  change x i - lpLow _ x i = y i - lpLow _ y i
  rw [lpLow_apply, lpLow_apply, h hi]

namespace Sys

variable (s : Sys I X) {N : ℝ} (hN : 1 ≤ N)
include hN

theorem capped_lin (t x) : Capped N (s.lin N t x) := by
  rw [lin_apply]
  exact capped_lpLow hN _

theorem inSupp_lin (t) : InSupp (cap N) (s.lin N t) := by
  apply InSupp.of_read
  intro x y h
  rw [lin_apply, lin_apply, (inSupp_lpLow (one_le_pow₀ hN)).read h]

theorem outSupp_lin (t) : OutSupp (cap N) (s.lin N t) :=
  OutSupp.of_write (s.capped_lin hN t)

theorem box_lin (t) : Box (cap N) (cap N) (s.lin N t) :=
  ⟨s.inSupp_lin hN t, s.outSupp_lin hN t⟩

theorem capped_q (t u x) : Capped N (s.q N t u x) := by
  rw [q_apply]
  exact capped_lpLow hN _

theorem inSupp_q (t u) : InSupp (cap N) (s.q N t u) := by
  apply InSupp.of_read
  intro x y h
  rw [q_apply, q_apply, (inSupp_lpLow (one_le_pow₀ hN)).read h]

theorem outSupp_q (t u) : OutSupp (cap N) (s.q N t u) :=
  OutSupp.of_write (s.capped_q hN t u)

theorem box_q (t u) : Box (cap N) (cap N) (s.q N t u) :=
  ⟨s.inSupp_q hN t u, s.outSupp_q hN t u⟩

theorem capped_c (t u v x) : Capped N (s.c N t u v x) := by
  rw [c_apply]
  exact capped_lpLow hN _

theorem inSupp_c (t u v) : InSupp (cap N) (s.c N t u v) := by
  apply InSupp.of_read
  intro x y h
  rw [c_apply, c_apply, (inSupp_lpLow (one_le_pow₀ hN)).read h]

theorem outSupp_c (t u v) : OutSupp (cap N) (s.c N t u v) :=
  OutSupp.of_write (s.capped_c hN t u v)

theorem box_c (t u v) : Box (cap N) (cap N) (s.c N t u v) :=
  ⟨s.inSupp_c hN t u v, s.outSupp_c hN t u v⟩

theorem box_pot (t z) : Box (cap N) (cap N) (s.pot N t z) := by
  rw [pot]
  exact ((s.box_q hN ..).smul _).add ((s.box_c hN ..).smul _)

theorem box_ins (f t v) : Box (cap N) (cap N) (s.ins N f t v) := by
  rw [ins]
  have b := s.box_pot hN t (low f N v)
  exact ⟨InSupp.of_read (fun _ _ h => b.inp.read (gate_eqOn f N h)), b.out.comp _⟩

theorem box_gen (f r t) : Box (cap N) (cap N) (s.gen N f r t) := by
  rw [gen]
  exact (s.box_lin hN _).add (s.box_ins hN ..)

theorem capped_pot (t z x) : Capped N (s.pot N t z x) :=
  (s.box_pot hN ..).out.write _

theorem capped_ins (f t v x) : Capped N (s.ins N f t v x) :=
  (s.box_ins hN ..).out.write _

theorem capped_gen (f r t x) : Capped N (s.gen N f r t x) :=
  (s.box_gen hN ..).out.write _

end Sys

/-! ### Gate and low cut -/

namespace Flavor

theorem mu_one (f : Flavor) {N : ℝ} (h : 1 ≤ N) : 1 ≤ f.mu N := by
  cases f <;> rw [mu] <;> exact Real.one_le_rpow h (by norm_num)

theorem nu_one (f : Flavor) {N : ℝ} (h : 1 ≤ N) : 1 ≤ f.nu N := by
  cases f <;> rw [nu] <;> exact Real.one_le_rpow h (by norm_num)

theorem mu_le (f : Flavor) {N : ℝ} (h : 1 ≤ N) : f.mu N ≤ f.nu N := by
  cases f <;> rw [mu, nu] <;> exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

theorem nu_le (f : Flavor) {N : ℝ} (h : 1 ≤ N) : f.nu N ≤ N := by
  cases f <;> rw [nu] <;> exact Real.rpow_le_self_of_one_le h (by norm_num)

end Flavor

theorem low_bd (f : Flavor) (N : ℝ) (w : Wt (Λ 3 × I)) :
    Bd w w (low f N) 1 :=
  lpLow_bd ..

theorem supported_low (f : Flavor) {N : ℝ} (hN : 1 ≤ N) (x : FSeq 3 I) :
    Supported (fball (3 * f.mu N)) (low f N x) :=
  supported_lpLow (f.mu_one hN) _

theorem capped_low (f : Flavor) {N : ℝ} (hN : 1 ≤ N) (x : FSeq 3 I) :
    Capped N (low f N x) := by
  have := (f.mu_le hN).trans (f.nu_le hN)
  exact (supported_low f hN x).mono (fball_mono (by nlinarith))

theorem gate_diag (f : Flavor) (N : ℝ) :
    gate f N = diagOp (fun k : Λ 3 × I => ↑(1 - lpLowSym (f.nu N) (freq k.1) : ℝ)) := by
  apply LinearMap.ext
  intro x
  funext k
  change x k - _ = (↑(1 - _ : ℝ) : ℂ) * x k
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, lpLow_apply]

theorem gate_bd (f : Flavor) (N : ℝ) (w : Wt (Λ 3 × I)) :
    Bd w w (gate f N) 1 := by
  rw [gate_diag]
  apply bd_diagOp zero_le_one
  intro i
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (lpLowSym_le_one ..))]
  exact mul_le_of_le_one_right (w.nonneg _) (sub_le_self _ (lpLowSym_nonneg ..))

theorem supported_gate (f : Flavor) {N : ℝ} (hN : 1 ≤ N) (x : FSeq 3 I) :
    Supported (fball (f.nu N))ᶜ (gate f N x) := by
  intro i hi
  exact sub_eq_zero.mpr (lpLow_eqOn (zero_lt_one.trans_le (f.nu_one hN)) x
    (not_not.mp hi)).symm

theorem gate_zero (f : Flavor) {N : ℝ} (hN : 1 ≤ N) {x : FSeq 3 I}
    (hx : Supported (fball (f.nu N)) x) :
    gate f N x = 0 :=
  sub_eq_zero.mpr (lpLow_eq (zero_lt_one.trans_le (f.nu_one hN)) hx).symm

theorem gate_eq (f : Flavor) {N : ℝ} (hN : 1 ≤ N) {x : FSeq 3 I}
    (hx : Supported (fball (3 * f.nu N))ᶜ x) :
    gate f N x = x := by
  change x - lpLow (f.nu N) x = x
  have h : EqOn x 0 (fball (3 * f.nu N)) :=
    fun i hi => hx i (not_not.mpr hi)
  rw [(inSupp_lpLow (f.nu_one hN)).read h, map_zero, sub_zero]

/-! ## Continuity and reality -/

theorem continuous_low (f : Flavor) (N : ℝ) :
    Continuous (low (I := I) f N) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem continuous_gate (f : Flavor) (N : ℝ) :
    Continuous (gate (I := I) f N) :=
  continuous_pi fun i =>
    (continuous_apply i).sub (continuous_const.mul (continuous_apply i))

theorem flip_low (f : Flavor) (N : ℝ) (x : FSeq 3 I) :
    vflipConj (low f N x) = low f N (vflipConj x) :=
  vflipConj_lpLow ..

theorem flip_gate (f : Flavor) (N : ℝ) (x : FSeq 3 I) :
    vflipConj (gate f N x) = gate f N (vflipConj x) := by
  rw [gate, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, vflipConj_lpLow]
  rfl

/-- Regularity and reality needed for Galerkin generators. -/
structure GenBase (N : ℝ) (s : Sys I X) : Prop where
  lin : Continuous fun z : ℝ × FSeq 3 I => s.lin N z.1 z.2
  q : Continuous fun z : ℝ × FSeq 3 I × FSeq 3 I =>
    s.q N z.1 z.2.1 z.2.2
  c : Continuous fun z : ℝ × FSeq 3 I × FSeq 3 I × FSeq 3 I =>
    s.c N z.1 z.2.1 z.2.2.1 z.2.2.2
  flip_lin (t x) : vflipConj (s.lin N t x) = s.lin N t (vflipConj x)
  flip_q (t x y) : vflipConj (s.q N t x y) = s.q N t (vflipConj x) (vflipConj y)
  flip_c (t x y z) : vflipConj (s.c N t x y z) =
    s.c N t (vflipConj x) (vflipConj y) (vflipConj z)

namespace GenBase

variable {N : ℝ} {s : Sys I X} (h : GenBase N s)
include h

section Continuous

variable {α : Type*} [TopologicalSpace α] {S : Set α} {t : α → ℝ}
    {x y z : α → FSeq 3 I}

theorem lin_on (ht : ContinuousOn t S)
    (hx : ContinuousOn x S) :
    ContinuousOn (fun a => s.lin N (t a) (x a)) S :=
  h.lin.comp_continuousOn (ht.prodMk hx)

theorem q_on (ht : ContinuousOn t S)
    (hx : ContinuousOn x S) (hy : ContinuousOn y S) :
    ContinuousOn (fun a => s.q N (t a) (x a) (y a)) S :=
  h.q.comp_continuousOn (ht.prodMk (hx.prodMk hy))

theorem c_on (ht : ContinuousOn t S)
    (hx : ContinuousOn x S) (hy : ContinuousOn y S) (hz : ContinuousOn z S) :
    ContinuousOn (fun a => s.c N (t a) (x a) (y a) (z a)) S :=
  h.c.comp_continuousOn (ht.prodMk (hx.prodMk (hy.prodMk hz)))

theorem pot_on (ht : ContinuousOn t S)
    (hz : ContinuousOn z S) (hx : ContinuousOn x S) :
    ContinuousOn (fun a => s.pot N (t a) (z a) (x a)) S := by
  simp_rw [Sys.pot_apply]
  exact ((h.q_on ht hz hx).const_smul (2:ℂ)).add ((h.c_on ht hz hz hx).const_smul (3:ℂ))

theorem ins_on (f) (ht : ContinuousOn t S)
    (hz : ContinuousOn z S) (hx : ContinuousOn x S) :
    ContinuousOn (fun a => s.ins N f (t a) (z a) (x a)) S := by
  simp_rw [Sys.ins_apply]
  exact h.pot_on ht ((continuous_low f N).comp_continuousOn hz)
    ((continuous_gate f N).comp_continuousOn hx)

end Continuous

theorem gen_on (f) {T : Set ℝ} {r x : ℝ → FSeq 3 I}
    (hr : ContinuousOn r T) (hx : ContinuousOn x T) :
    ContinuousOn (fun t => s.gen N f r t (x t)) T := by
  simp_rw [Sys.gen_apply]
  exact (h.lin_on continuousOn_id hx).add (h.ins_on f continuousOn_id hr hx)

theorem flip_pot (t z x) :
    vflipConj (s.pot N t z x) = s.pot N t (vflipConj z) (vflipConj x) := by
  simp only [Sys.pot_apply, two_smul, show (3:ℂ) = 2+1 by norm_num, add_smul, one_smul,
    map_add, h.flip_q, h.flip_c]

theorem flip_ins (f t v x) :
    vflipConj (s.ins N f t v x) = s.ins N f t (vflipConj v) (vflipConj x) := by
  rw [Sys.ins_apply, Sys.ins_apply, h.flip_pot, flip_low, flip_gate]

theorem flip_gen (f) {r : ℝ → FSeq 3 I} {t} (hr : vflipConj (r t) = r t) (x) :
    vflipConj (s.gen N f r t x) = s.gen N f r t (vflipConj x) := by
  rw [Sys.gen_apply, Sys.gen_apply, map_add, h.flip_lin, h.flip_ins, hr]

variable [Fintype I]

theorem gen_fgen (hN : 1 ≤ N) (f) {T : Set ℝ} (hT : IsPreconnected T)
    {r : ℝ → FSeq 3 I} (hr : ContinuousOn r T) :
    FGenOn T (cap N) (s.gen N f r) where
  interval := hT
  finite := finite_cap _
  box _ := s.box_gen hN ..
  cont j i := continuousOn_pi.mp
    (h.gen_on f hr (continuousOn_const (c := unit i))) j

theorem admissible_fgen (hN : 1 ≤ N) (f) {T R}
    {r : ℝ → FSeq 3 I} (hr : Admissible N R T r) :
    FGenOn (Icc 0 T) (cap N) (s.gen N f r) :=
  h.gen_fgen hN f isPreconnected_Icc hr.continuousOn

theorem lin_fgen (hN : 1 ≤ N) {T : Set ℝ} (hT : IsPreconnected T) :
    FGenOn T (cap N) (s.lin N) := by
  rw [← s.gen_zero N .hard]
  exact h.gen_fgen hN _ hT continuousOn_const

end GenBase

section Flip

variable {n : ℕ} {T : Set ℝ}

theorem path_flip {y y' : ℝ → FSeq n I} (h : PathDerivOn T y y') :
    PathDerivOn T (vflipConj ∘ y) (vflipConj ∘ y') :=
  fun i t ht => Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (h (-i.1, i.2) t ht)

variable {S : Set (Λ n × I)} {A : ℝ → FOp n I I} {t σ : ℝ}

theorem flip_prop (h : FGenOn T S A)
    (hr : ∀ u ∈ T, ∀ x, vflipConj (A u x) = A u (vflipConj x))
    (ht : t ∈ T) (hs : σ ∈ T) (x) :
    vflipConj (prop A t σ x) = prop A t σ (vflipConj x) :=
  h.prop_intertwine h vflipConj (fun _ _ => path_flip) hr hs ht x

theorem flip_respond (h : FGenOn T S A)
    (hr : ∀ u ∈ T, ∀ x, vflipConj (A u x) = A u (vflipConj x))
    (ht : t ∈ T) (hs : σ ∈ T)
    {g : ℝ → FSeq n I} (hg : ContinuousOn g T) (hg' : ∀ u ∈ T, vflipConj (g u) = g u) :
    vflipConj (respond A σ g t) = respond A σ g t :=
  h.respond_intertwine h vflipConj (fun _ _ => path_flip) hr hg hg
    (fun _ hu => hg' _ hu) hs ht

end Flip

/-! ## High derivatives -/

/-- Besov envelope profile common to u and its time derivative. -/
def profile (N p : ℝ) : ℝ :=
  Real.log N ^ (0.8 : ℝ) * (p ^ (-0.002 : ℝ) + (wt N p)⁻¹)

local notation "N" => Freq.N
local notation "R" => radius Freq.N

section Top

variable [Fintype I] [Freq]

/-- LP envelopes needed in the high energy estimate (the time one
is only needed if the interval has positive length). -/
structure TopSetup (s : Hy (Sys I X)) (K T : Hy ℝ) (u : Hy (ℝ → FSeq 3 I)) : Prop where
  cutoff : Ev (N ≤ K)
  time : Ev (T ∈ Icc 0 1)
  supp : Ev (∀ t ∈ Icc 0 T, Supported (fball (3*K)) (u t))
  real : Ev (∀ t ∈ Icc 0 T, vflipConj (u t) = u t)
  eqn : Ev (PathDerivOn (Icc 0 T) u (fun t => s.gal K t (u t)))
  init (j : ℕ) : OBall subpow (vsob j) (u 0) (N ^ j)
  lp {t p : Hy ℝ} : Ev (t ∈ Icc 0 T) → Ev (p ∈ powers (8*K)) → ∀ x : Hy (V 3),
    ‖vsynth (lpBand p (u t)) x‖ ≲[sharp] profile N p * (wt N p)⁻¹
  lp_dt {t p : Hy ℝ} : Ev (0 < T) → Ev (t ∈ Icc 0 T) → Ev (p ∈ powers (8*K)) →
    ∀ x : Hy (V 3), ‖vsynth (lpBand p (s.gal K t (u t))) x‖ ≲[sharp] profile N p * p

end Top

/-! ## API for band preservation -/

section Bands

variable {J : Type} [Freq]

/-- Scales are far apart on the sharp scale and at least one of the
two is at power high frequency. -/
def BandFar (p q : Hy ℝ) : Prop :=
  (¬ p ≐[sharp] q) ∧ (1 ≺ₛ p ∨ 1 ≺ₛ q)

/-- Scale separation between two cutoffs. -/
def BandsApart (S : Hy (Set (Λ 3 × I))) (T : Hy (Set (Λ 3 × J))) : Prop :=
  ∀ i : Hy (Λ 3 × I), Ev (i ∈ S) → ∀ j : Hy (Λ 3 × J), Ev (j ∈ T) →
    BandFar (brk (freq i.1)) (brk (freq j.1))

/-- Leakage between separated bands is tiny. -/
structure KeepsBands (A : Hy (FOp 3 I J)) : Prop where
  across {S : Hy (Set (Λ 3 × I))} {T : Hy (Set (Λ 3 × J))} : BandsApart S T →
    RBd poly.Little 1 1 (projOp T ∘ₗ A ∘ₗ projOp S) 1

variable {p q : Hy ℝ} {S : Hy (Set (Λ 3 × I))} {T : Hy (Set (Λ 3 × J))}

theorem BandFar.symm (h : BandFar p q) : BandFar q p :=
  ⟨fun g => h.1 ⟨g.2, g.1⟩, h.2.symm⟩

theorem BandsApart.symm (h : BandsApart S T) : BandsApart T S :=
  fun _ hj _ hi => (h _ hi _ hj).symm

theorem BandFar.of_lt (h : p ≺[sharp] q) (hq : 1 ≺ₛ q) : BandFar p q :=
  ⟨fun g => h g.2, Or.inr hq⟩

theorem bandsApart_fball [Later] (hq : Ev (0 ≤ q)) (h : p ≺[sharp] q) (hi : 1 ≺ₛ q) :
    BandsApart (I := I) (J := J) (fball p) (fball q)ᶜ := by
  intro i hi' j hj'
  have a : brk (freq i.1) ≲[sharp] p := .of_le (.of_forall (brk_pos _).le) hi'
  have b : q ≲[sharp] brk (freq j.1) := .of_le hq (hj'.mono (fun g => le_of_lt (lt_of_not_ge g)))
  exact .of_lt (fun g => h ((b.trans g).trans a)) (fun g => hi ((b.mono sharp_le).trans g))

theorem BandFar.mono [Later] {p' q' : Hy ℝ}
    (h : BandFar p q) (a : p' ≐[sharp] p) (b : q' ≐[sharp] q) : BandFar p' q' :=
  ⟨fun g => h.1 ⟨(a.2.trans g.1).trans b.1, (b.2.trans g.2).trans a.1⟩,
    h.2.imp (fun g k => g ((a.2.mono sharp_le).trans k))
      (fun g k => g ((b.2.mono sharp_le).trans k))⟩

omit [Freq] in
theorem same_ann_band {M : Hy ℝ} (hM : Ev (0 < M)) (bM : M ≲[sharp] 1)
    {i : Hy (Λ 3 × I)} (hi : Ev (i ∈ ann M p)) : brk (freq i.1) ≐[sharp] p := by
  have hp : Ev (0 < p) := filter_all _i =>
    pos_of_mul_pos_right ((brk_pos _).trans_le (¡hi).2) (¡hM).le
  constructor <;> apply sharp.of_at (sharp.bound_one.mp bM)
  · exact filter_all _i => by
      rw [abs_of_pos (brk_pos _), abs_of_pos ¡hp]
      exact (¡hi).2
  · exact filter_all _i => by
      rw [abs_of_pos (brk_pos _), abs_of_pos ¡hp, mul_comm]
      exact (div_le_iff₀ ¡hM).mp (¡hi).1

theorem BandFar.ann [Later] (h : BandFar p q)
    {M : Hy ℝ} (hM : Ev (0 < M)) (bM : M ≲[sharp] 1) :
    BandsApart (I := I) (J := J) (ann M p) (ann M q) :=
  fun _ hi _ hj => h.mono (same_ann_band hM bM hi) (same_ann_band hM bM hj)

namespace KeepsBands

variable {A : Hy (FOp 3 I J)}

theorem congr (h : KeepsBands A) {B : Hy (FOp 3 I J)} (e : Ev (A = B)) :
    KeepsBands B where
  across g := (h.across g).congr (e.mono fun e => by rw [e])

theorem cut (h : KeepsBands A) (g : BandsApart S T)
    {K L : Type} {i : Hy (Op K (Λ 3 × I))} {o : Hy (Op (Λ 3 × J) L)}
    (bi : OBd poly 1 1 i 1) (bo : OBd poly 1 1 o 1)
    (hi : Ev (OutSupp S i)) (ho : Ev (InSupp T o)) :
    RBd poly.Little 1 1 (o ∘ₗ A ∘ₗ i) 1 := by
  have m := bo.comp_right ((h.across g).comp bi)
  simp only [one_mul] at m
  exact m.congr (filter_all _i => by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ¡hi,
      ← LinearMap.comp_assoc, ¡ho])

theorem lp [Later] (h : KeepsBands A) (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q))
    (g : BandFar p q) :
    RBd poly.Little 1 1 (lpBand q ∘ₗ A ∘ₗ lpBand p) 1 :=
  h.cut (g.ann (.of_forall (by norm_num)) (.const 3))
    (.of_ball (.of_forall (lpBand_bd ..))) (.of_ball (.of_forall (lpBand_bd ..)))
    (hp.mono fun hp => outSupp_lpBand hp) (hq.mono fun hq => inSupp_lpBand hq)

theorem entry_of (h : KeepsBands A) (g : BandsApart S T)
    {i : Hy (Λ 3 × I)} {j : Hy (Λ 3 × J)}
    (hi : Ev (i ∈ S)) (hj : Ev (j ∈ T)) : Tiny ‖mat A j i‖ := by
  have u : OBall poly 1 (unit i) 1 := .of_ball (.of_forall (ball_unit ..))
  have e := ((h.across g).ap_one u).coord j
  simp only [Wt.one_apply, one_mul, LinearMap.comp_apply] at e
  have eq : Ev (‖projOp T (A (projOp S (unit i))) j‖ = ‖mat A j i‖) :=
    filter_all _i => by rw [(supported_unit ¡hi).proj, projOp_eqOn ¡hj]; rfl
  have b : ‖mat A j i‖ ≲[poly] ‖projOp T (A (projOp S (unit i))) j‖ :=
    .of_le (.of_forall (norm_nonneg _)) (eq.mono (fun g => g.ge))
  intro g
  rcases e with e | e
  · exact ev_not.mp ((g.trans b).nz (.of_forall one_ne_zero)) e
  · exact e (g.trans b)

theorem entry [Later] (h : KeepsBands A) {j : Hy (Λ 3 × J)} {i : Hy (Λ 3 × I)}
    (g : BandFar (brk (freq i.1)) (brk (freq j.1))) : Tiny ‖mat A j i‖ :=
  h.entry_of (g.ann (.of_forall zero_lt_one) (.const 1))
    (.of_forall ⟨(div_one _).le, (one_mul _).ge⟩)
    (.of_forall ⟨(div_one _).le, (one_mul _).ge⟩)

end KeepsBands
end Bands

/-! ## Energy contract -/

/-- Estimates for an admissible propagator slice. -/
structure PropBounds [Freq] (U : Hy (FOp 3 I I)) : Prop where
  sob (j : ℝ) : OBd sharp (vsob j) (vsob j) U 1
  bands : KeepsBands U

/-- An input for an estimate on the potential at one time.
This is weaker than the bound on an admissible path. -/
def InsInput [Freq] (v : Hy (FSeq 3 I)) : Prop :=
  OBall sharp (vsob 0.505) v (R/N)

class EnergyAPI [Engine] : Prop where
  /-- Rf8: propagation of high derivatives for the Galerkin equation. -/
  top {I : Type} {X : Indices} [Fintype I] [Freq] [Later]
      {s : Hy (Sys I X)} (hs : Good s)
      {K T : Hy ℝ} {u : Hy (ℝ → FSeq 3 I)} (h : TopSetup s K T u)
      {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (j : ℕ) :
      OBall subpow (vsob j) (u t) (N ^ j) ∧
      OBall subpow (vsob j) (s.gal K t (u t)) (N ^ (j + 1))
  /-- Sharp bound on a potential insertion. No time derivative needed. -/
  ins_sob {I : Type} {X : Indices} [Fintype I] [Freq] [Later]
      {s : Hy (Sys I X)} (hs : Good s)
      (f : Flavor) (t : Hy ℝ) {v : Hy (FSeq 3 I)} (hv : InsInput v) (j : ℝ) :
      OBd sharp (vsob (j + 1)) (vsob j) (s.ins N f t v) (R/N)
  /-- Leakage for an insertion. -/
  ins_leak {I : Type} {X : Indices} [Fintype I] [Freq] [Later]
      {s : Hy (Sys I X)} (hs : Good s)
      (f : Flavor) (t : Hy ℝ) {v : Hy (FSeq 3 I)} (hv : InsInput v) :
      KeepsBands (s.ins N f t v)
  /-- Rf5: perturbed propagator estimates. -/
  prop_gen {I : Type} {X : Indices} [Fintype I] [Freq] [Later]
      {s : Hy (Sys I X)} (hs : Good s)
      (f : Flavor) {T : Hy ℝ} {r : Hy (ℝ → FSeq 3 I)}
      (hr : Ev (Admissible N R T r))
      {t τ : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t)) :
      PropBounds (prop (s.gen N f r) t τ)

variable [Freq]

theorem PropBounds.l2 {U : Hy (FOp 3 I I)} (h : PropBounds U) :
    OBd sharp 1 1 U 1 := by
  simpa only [vsob_zero] using h.sob 0

theorem insInput_of {T : Hy ℝ} {r : Hy (ℝ → FSeq 3 I)}
    (hr : Ev (Admissible N R T r)) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) :
    InsInput (r t) :=
  RBall.of_ball (filter_all _i => (¡hr).ball t ¡ht)

variable [Engine] [Fintype I] [Later] [EnergyAPI]

theorem EnergyAPI.prop_lin {s : Hy (Sys I X)} (hs : Good s)
    {t τ : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) (hτ : Ev (τ ∈ Icc 0 t)) :
    PropBounds (prop (s.lin N) t τ) := by
  have z : Ev (Admissible (I := I) N R 1 0) :=
    filter_all _i => .zero (¡Freq.huge.pos).le (¡radius_huge.pos).le ⟨zero_le_one, le_rfl⟩
  simpa only [Sys.gen_zero] using EnergyAPI.prop_gen hs .hard z ht hτ

omit [Engine] [Freq] [Fintype I] [Later] [EnergyAPI] in
theorem fball_raises {p : ℝ} (hp : 0 ≤ p) (j : ℝ) :
    Bd (vsob j) (vsob (j+1)) (projOp (fball (I := I) p)) p := by
  classical
  refine ⟨hp, fun {x _} h => h.dom_mul hp fun i => ?_⟩
  rw [projOp_apply]
  split
  next hi =>
    change brk _ ^ (j+1) * _ ≤ _
    rw [Real.rpow_add (brk_pos _), Real.rpow_one, mul_comm (_ ^ j), mul_assoc]
    exact mul_le_mul_of_nonneg_right (mem_fball.mp hi)
      (mul_nonneg ((vsob j).nonneg i) (norm_nonneg _))
  next =>
    rw [norm_zero, mul_zero]
    exact mul_nonneg hp (mul_nonneg ((vsob j).nonneg i) (norm_nonneg _))

theorem EnergyAPI.ins_band {s : Hy (Sys I X)} (hs : Good s)
    (f : Flavor) (t : Hy ℝ) {v : Hy (FSeq 3 I)} (hv : InsInput v)
    {p : Hy ℝ} (hp : Ev (0 ≤ p)) :
    OBd sharp 1 1 (s.ins N f t v ∘ₗ projOp (fball p)) ((R/N) * p) := by
  simpa only [vsob_zero] using
    (EnergyAPI.ins_sob hs f t hv 0).comp (RBd.of_ball (hp.mono fun g => fball_raises g 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
