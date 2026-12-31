module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.ODE.CompleteFlow.Basic
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.KSet


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments.Restart

open Chamber Set Filter
open scoped ContDiff FastVector

section

abbrev VF := R3 → R3
abbrev Movie := ℝ → VF

abbrev slab : Set ℝ := Icc (-2) 2

private theorem start : (-2 : ℝ) ∈ slab := left_mem_Icc.mpr (by norm_num)
private theorem finish : (2 : ℝ) ∈ slab := right_mem_Icc.mpr start.2

/-- Maximal-solution operator, same data as `w` at the slab start. -/
def exactOn (L ν : ℝ) (H w : Movie) : Movie :=
  chamber L (fun _ => ν) H 0 (-2) (w (-2))

/-- Approximate vorticity with residual. -/
structure Draft (L ν : ℝ) (H w F : Movie) : Prop where
  length : 1 ≤ L
  pos : 0 < ν
  amb : CxPer ∞ L H slab
  vort : CxPer ∞ L w slab
  sol : coordDivergence (w (-2)) = 0
  force : CxRPer ∞ L F slab
  equation : VorticityEquation (fun _ => ν) (induced L H w) F w slab

/-- Low bounds *after short time rescaling*. -/
structure Gentle (L : ℝ) (H w : Movie) : Prop where
  low (t) (ht : t ∈ slab) (x) : ‖w t x‖ ≤ 1 / 4
  flow (t) (ht : t ∈ slab) : JetBoundOn 1 1 1 (induced L H w t) univ 1

theorem gradient {f : VF} {D : ℝ} (h : JetBoundOn 1 1 1 f univ D) (x) :
    ‖fderiv ℝ f x‖ ≤ D := by
  simpa using (h.everywhere x).fderiv_le zero_lt_one le_rfl

/-- High norm bounds. -/
structure Budget (L ν : ℝ) (H w F : Movie) (D ε : ℝ) : Prop where
  two : 2 ≤ D
  exp : Real.exp 1 ≤ D
  length : L ≤ D
  inv : ν⁻¹ ≤ D
  amb (t) (ht : t ∈ slab) : bcNorm 13 (H t) ≤ D
  vort (t) (ht : t ∈ slab) : bcNorm 13 (w t) ≤ D
  vel (t) (ht : t ∈ slab) : bcNorm 13 (induced L H w t) ≤ D
  pos : 0 ≤ ε
  force (t) (ht : t ∈ slab) : bcNorm 13 (F t) ≤ ε

/-- Successful restart. -/
structure Valid (L ν : ℝ) (H w : Movie) : Prop where
  cx : CxPer ∞ L w slab
  eqn : VorticityEquation (fun _ => ν) (induced L H w) 0 w slab
  sol (t) (ht : t ∈ slab) : coordDivergence (w t) = 0
  low (t) (ht : t ∈ slab) (x) : ‖w t x‖ ≤ 1
  flow (t) (ht : t ∈ slab) : JetBoundOn 1 1 1 (induced L H w t) univ 2

/-- Bootstrap regime. -/
private structure Under (L ν : ℝ) (H w : Movie) (b : ℝ) : Prop where
  time : b ∈ slab
  ready : Regular ∞ L (fun _ => ν) H 0 (-2) (w (-2)) b
  bound (t) (ht : t ∈ Icc (-2) b) : bcNorm 0 (exactOn L ν H w t) ≤ 1

variable {L ν : ℝ} {H w F : Movie} {D ε b : ℝ}

private theorem Draft.positive (h : Draft L ν H w F) : 0 < L :=
  zero_lt_one.trans_le h.length

theorem initial : exactOn L ν H w (-2) = w (-2) := chamber_initial

private theorem sup_le {f : VF} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) : bcNorm 0 f ≤ M :=
  csSup_le (univ_nonempty.image _) (by rintro _ ⟨x, _, rfl⟩; rw [jetNorm_zero_order]; exact hf x)

private theorem zero_le {M : ℝ} (h : 0 ≤ M) : bcNorm 13 (0 : VF) ≤ M :=
  JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero.weaken h) univ_nonempty

private theorem Under.sub (u : Under L ν H w b) : Icc (-2) b ⊆ slab :=
  Icc_subset_Icc_right u.time.2

private theorem Under.cx (u : Under L ν H w b) :
    CxPer ∞ L (exactOn L ν H w) (Icc (-2) b) :=
  u.ready.cx

private theorem Under.low (u : Under L ν H w b) (hL : 0 < L)
    (t) (ht : t ∈ Icc (-2) b) (x) : ‖exactOn L ν H w t x‖ ≤ 1 :=
  ((perX_infty_iff.mp (u.cx.slice _ ht) 0).norm_le hL x).trans (u.bound t ht)

/-- Continue, given strict improvement wherever regularity and
low supremum bootstrap hold. -/
private theorem bootstrap [ViscousTheory] (h : Draft L ν H w F) (g : Gentle L H w)
    (step : ∀ b, Under L ν H w b → bcNorm 0 (exactOn L ν H w b) < 1) :
    Under L ν H w 2 := by
  -- On any regular prefix, bootstrap succeeds.
  have go (b) (hb : b ∈ slab) (r : Regular ∞ L (fun _ => ν) H 0 (-2) (w (-2)) b) :
      Under L ν H w b := by
    refine ⟨hb, r, fun t ht => le_of_lt ?_⟩
    refine bootstrap_uIcc (y := fun t => bcNorm 0 (exactOn L ν H w t)) ?_ ?_ ?_ t
      (Icc_subset_uIcc ht)
    · rw [uIcc_of_le hb.1]
      exact (cxPer_infty_iff.mp r.cx 0).continuousOn_bcNorm h.positive
    · rw [initial]
      exact (sup_le (g.low _ start)).trans (by norm_num)
    · rw [uIcc_of_le hb.1]
      intro s hs
      rw [uIcc_of_le hs.1]
      exact fun bound => step s ⟨Icc_subset_Icc_right hb.2 hs, r.mono hs.2, bound⟩
  refine go 2 finish (regular_of_bound (nat_le_infty 2) le_rfl h.positive finish.1
    (visc_real h.pos) (h.amb.cxRPer h.positive isCompact_Icc)
    CxRPer.zero (h.vort.slice _ start) 1 ?_)
  exact fun b hb r => (go b (Ico_subset_Icc_self hb) r).low h.positive b ⟨hb.1, le_rfl⟩

section
variable [KernelTheory]

private theorem Under.speed (u : Under L ν H w b) (h : Draft L ν H w F) :
    CxRPer ∞ L (induced L H (exactOn L ν H w)) (Icc (-2) b) :=
  ((h.amb.mono u.sub).induced u.cx h.positive).cxRPer h.positive isCompact_Icc

private theorem Under.diff (u : Under L ν H w b) (h : Draft L ν H w F) {s}
    (hs : s ∈ Icc (-2) b) :
    induced L H w s - induced L H (exactOn L ν H w) s =
      biotSavart L (w s - exactOn L ν H w s) := by
  rw [biotSavart_sub (h.vort.slice _ (u.sub hs)).continuous (u.cx.slice _ hs).continuous
    (.inl h.positive)]
  exact add_sub_add_left_eq_sub ..

variable [ViscousTheory]

private theorem Under.sol (u : Under L ν H w b) (h : Draft L ν H w F) :
    ∀ t ∈ Icc (-2) b, coordDivergence (exactOn L ν H w t) = 0 :=
  (preserve h.positive u.time.1 (visc_real h.pos) ((u.speed h).of_le (nat_le_infty 2))
    CxRPer.zero (u.cx.of_le (nat_le_infty 2)) u.ready.eqn
    (by rw [initial]; exact h.sol)
    (by intro t ht; funext x; simp [coordDivergence])).1

/-- Crude bounds from viscous smoothing. -/
private theorem high :
    ∃ k : ℕ, ∀ {L ν H w F D ε b},
      Draft L ν H w F → Budget L ν H w F D ε → Under L ν H w b →
      ∀ t ∈ Icc (-2) b, bcNorm 13 (exactOn L ν H w t) ≤ D ^ k := by
  obtain ⟨k, hk⟩ := chamber_high (𝕜 := ℝ) (k := 13) (by decide)
  refine ⟨k, ?_⟩
  intro L ν H w F D ε b h p u
  have dp : 0 < D := zero_lt_two.trans_le p.two
  have one := one_le_two.trans p.two
  have le := nat_le_infty 13
  have visc := visc_real (I := Icc (-2) b) h.pos
  have mild := (vorts_iff_mild h.positive u.time.1 visc ((u.speed h).of_le (nat_le_infty 1))
    CxRPer.zero (u.cx.of_le (nat_le_infty 2))).mp u.ready.eqn
  refine hk p.two h.positive p.length u.time.1 visc
    (fun _ _ => (inv_le_comm₀ dp h.pos).mpr p.inv)
    (((h.amb.mono u.sub).of_le le).measPer h.positive isCompact_Icc)
    MeasPer.zero (u.cx.of_le le) mild ?_ (fun _ ht => p.amb _ (u.sub ht))
    (fun _ _ => zero_le dp.le) (fun t ht x => (u.low h.positive _ ht x).trans one)
  rw [initial]
  exact p.vort _ start

variable [VarPairTheory]

/-- Pair with the corrected draft under bootstrap. -/
private theorem pair :
    ∃ k : ℕ, ∀ {L ν H w F D ε b},
      Draft L ν H w F → Gentle L H w → Budget L ν H w F D ε → Under L ν H w b →
      ∀ t ∈ Icc (-2) b, JetBoundOn 1 1 1 (w t - exactOn L ν H w t) univ (D ^ k * ε) := by
  obtain ⟨k, hk⟩ := high
  -- Impulse energy estimate with exponential of the low norm only
  obtain ⟨c, hc⟩ := VarPairTheory.linear 1
  refine ⟨(k + 1 + 1) * c, ?_⟩
  intro L ν H w F D ε b h g p u t ht
  have one := one_le_two.trans p.two
  have dp : 0 < D := zero_lt_two.trans_le p.two
  have big : D ≤ D ^ (k + 1) := le_self_pow₀ one (by omega)
  have last : (D ^ (k + 1) * Real.exp 1) ^ c ≤ D ^ ((k + 1 + 1) * c) := by
    rw [pow_mul, pow_succ _ (k + 1)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left p.exp (by positivity)) _
  have reg := (h.vort.slice _ (u.sub ht)).sub (u.cx.slice _ ht)
  refine ((perX_infty_iff.mp reg 1).jetOn h.positive).weaken ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right last p.pos)
  have speed := ((h.amb.induced h.vort h.positive).mono u.sub).cxRPer h.positive isCompact_Icc
  have le := nat_le_infty 13
  have vel := u.speed h
  have vort := h.vort.mono u.sub
  have eqn := (h.equation.mono u.sub).difference u.ready.eqn
    (fun _ hs => (speed.slice _ hs).smooth.of_le (by decide))
    (fun _ hs => (vel.slice _ hs).smooth.of_le (by decide))
    (fun _ hs => (vort.slice _ hs).smooth.of_le (by decide))
    (fun _ hs => (u.cx.slice _ hs).smooth.of_le (by decide))
  simp only [Pi.zero_apply, sub_zero] at eqn
  refine hc h.positive u.time.1 (by linarith only [u.time.2]) (.inl (visc_real h.pos))
    (p.two.trans big) le_rfl (p.length.trans big)
    ((inv_le_one_of_one_le₀ h.length).trans (one.trans big)) p.pos
    (speed.of_le le) ((u.cx.cxRPer h.positive isCompact_Icc).of_le le)
    ((speed.sub vel h.positive).of_le le) ((h.force.mono u.sub).of_le le)
    ((vort.sub u.cx).of_le le) eqn (u.sol h)
    (fun _ hs => (p.vel _ (u.sub hs)).trans big)
    (fun _ hs => (hk h p u _ hs).trans (pow_le_pow_right₀ one (by omega)))
    (fun _ hs => gradient (g.flow _ (u.sub hs))) (u.low h.positive)
    ?_ (fun _ hs => p.force _ (u.sub hs)) ?_ t ht
  · change bcNorm 13 (w (-2) - exactOn L ν H w (-2)) ≤ _
    rw [initial, sub_self]
    exact zero_le p.pos
  · intro s hs
    change bcNorm 13 ((induced L H w s - induced L H (exactOn L ν H w) s) -
      biotSavart L (w s - exactOn L ν H w s)) ≤ _
    rw [u.diff h hs, sub_self]
    exact zero_le p.pos

end
variable [KernelTheory] [ViscousTheory] [VarPairTheory]

/-- Polynomial validation at low error. -/
theorem validate :
    ∃ k : ℕ, ∀ {L ν H w F D ε},
      Draft L ν H w F → Gentle L H w → Budget L ν H w F D ε → D ^ k * ε ≤ 1 / 4 →
      (shellC 3 * newtonC) * L * (D ^ k * ε) ≤ 1 →
      Valid L ν H (exactOn L ν H w) ∧
      ∀ t ∈ slab, ∀ x, ‖w t x - exactOn L ν H w t x‖ ≤ D ^ k * ε := by
  obtain ⟨k, hk⟩ := pair
  refine ⟨k, ?_⟩
  intro L ν H w F D ε h g p small size
  have u : Under L ν H w 2 := by
    refine bootstrap h g fun b u => ?_
    refine lt_of_le_of_lt (sup_le (M := 1 / 4 + 1 / 4) ?_) (by norm_num)
    intro x
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (g.low _ u.time x))
    rw [norm_sub_rev]
    exact ((hk h g p u _ (right_mem_Icc.mpr u.time.1)).everywhere x).norm_le.trans small
  refine ⟨⟨u.cx, u.ready.eqn, u.sol h, u.low h.positive, ?_⟩,
    fun _ ht x => ((hk h g p u _ ht).everywhere x).norm_le⟩
  intro t ht
  have jet := (g.flow _ ht).sub ((JetBoundOn.biotSavart (hk h g p u _ ht) h.positive).weaken size)
  rw [← u.diff h ht, one_add_one_eq_two] at jet
  simpa only [Pi.sub_apply, sub_sub_cancel] using jet

end

/-!
## Moderate jets and shadows in chamber validation

Two tiers, encoded by the Bool argument of `GrowthTier`.
`Soft`: mere polynomial growth.
`Pale`: rapidly small error.
`Shadow`: corresponding fields with moderate spatial jets coincident
up to pale error.
-/

section

open Analysis.AsymptoticField Topology

variable [Scale]

def GrowthTier : Bool → RepresentativeSequence ℝ → Prop
  | false => PolyGrowth
  | true => Rapid

variable {p q : Bool} {A B : RepresentativeSequence ℝ}

namespace GrowthTier

theorem add (h : GrowthTier p A) (g : GrowthTier p B) : GrowthTier p (A + B) := by
  cases p
  · exact PolyGrowth.add h g
  · exact Rapid.add h g

theorem mag (h : GrowthTier p A) : GrowthTier p (mag A) := by
  cases p
  · exact PolyGrowth.mag h
  · exact Rapid.mag h

theorem mono (h : GrowthTier p A) (le : Ev i, |B i| ≤ |A i|) : GrowthTier p B := by
  cases p
  · exact PolyGrowth.mono h le
  · exact Rapid.mono h le

theorem poly (h : GrowthTier p A) : PolyGrowth A := by
  cases p
  · exact h
  · exact Rapid.polyGrowth h

theorem mul (h : GrowthTier p A) (g : GrowthTier q B) : GrowthTier (p || q) (A * B) := by
  cases p
  · cases q
    · exact PolyGrowth.mul h g
    · exact PolyGrowth.mul_rapid h g
  · exact Rapid.mul h g.poly

theorem scale (h : GrowthTier p B) (hp : PolyGrowth A) : GrowthTier p (A * B) := by
  simpa using GrowthTier.mul (p := false) hp h

end GrowthTier

theorem tiny_of_rapid (h : Rapid A) (c : ℝ) (hc : 0 < c) : Ev i, A i < c :=
  (represents_zero_iff.mpr h).lt (represents_fixed c) (fixed_zero.symm.trans_lt (fixed_lt.mpr hc))

/-- Hyper-uniform majorant at either cost tier. -/
theorem envelope {E : Type} [Nonempty E] {s : RepresentativeSequence (Set E)}
    {f : RepresentativeSequence (E → ℝ)}
    (hs : Ev i, (s i).Nonempty)
    (h : ∀ x : RepresentativeSequence E, (Ev i, x i ∈ s i) → GrowthTier p (fun i => f i (x i))) :
    ∃ B, GrowthTier p B ∧ Ev i, ∀ y ∈ s i, f i y ≤ B i := by
  have hx := ev_nearMax f hs (fun x hx => (h x hx).poly)
  have small : GrowthTier p microstep := by
    cases p
    · exact rapid_microstep.polyGrowth
    · exact rapid_microstep
  exact ⟨_, (h _ (hx.mono fun _ hi => hi.1)).add small, hx.mono fun _ hi => hi.2⟩

def Paid (p : Bool) (k : ℕ) (u : RepresentativeSequence VF) : Prop :=
  ∃ A, GrowthTier p A ∧ Ev i, JetBoundOn k 1 1 (u i) univ (A i)

/-- Moderate in bounded Cᵏ. -/
abbrev Soft := Paid false
/-- Rapid in bounded Cᵏ. -/
abbrev Pale := Paid true

variable {j k : ℕ} {u v U V : RepresentativeSequence VF}

namespace Paid

theorem congr (h : Paid p k u) (e : Ev i, u i = v i) : Paid p k v := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, (h.and e).mono fun _ hi => hi.2 ▸ hi.1⟩

theorem weaken (h : Paid p k u) (le : j ≤ k) : Paid p j u := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.mono fun _ hi => hi.order le⟩

theorem add (h : Paid p k u) (g : Paid p k v) : Paid p k (u + v) := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, b, g⟩ := g
  exact ⟨_, a.add b, (h.and g).mono fun _ hi => hi.1.add hi.2⟩

theorem sub (h : Paid p k u) (g : Paid p k v) : Paid p k (u - v) := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, b, g⟩ := g
  exact ⟨_, a.add b, (h.and g).mono fun _ hi => hi.1.sub hi.2⟩

theorem smul (h : Paid q k u) (a : GrowthTier p A) :
    Paid (p || q) k (fun i => A i • u i) := by
  obtain ⟨_, b, h⟩ := h
  exact ⟨_, a.mag.mul b, h.mono fun i hi => hi.const_smul (A i)⟩

theorem biot [KernelTheory] (h : Paid p k u) (pos : Ev i, 0 < A i)
    (a : PolyGrowth A) : Paid p k (fun i => biotSavart (A i) (u i)) := by
  obtain ⟨_, b, h⟩ := h
  exact ⟨_, b.scale ((PolyGrowth.const (shellC 3 * newtonC)).mul a),
    (pos.and h).mono fun _ hi => JetBoundOn.biotSavart hi.2 hi.1⟩

theorem heat (h : Paid p (k + 2) u) : Paid p k (fun i => coordLaplacian (u i)) := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a.scale (.const _), h.mono fun _ hi => hi.coordLaplacian zero_lt_one⟩

theorem drag (h : Paid p (k + 1) u) (g : Paid q (k + 1) v) :
    Paid (p || q) k (fun i => lieTwo (u i) (v i)) := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, b, g⟩ := g
  exact ⟨_, (a.scale (.const _)).mul b,
    (h.and g).mono fun _ hi => hi.1.lieTwo hi.2 zero_lt_one⟩

theorem bc (h : Paid p k u) : GrowthTier p (fun i => bcNorm k (u i)) := by
  obtain ⟨_, a, h⟩ := h
  exact a.mono (h.mono fun _ hi => by
    rw [abs_of_nonneg (jetSupNorm_nonneg ..)]
    exact (hi.sup_le univ_nonempty).trans (le_abs_self _))

theorem smooth (h : Paid p k u) : Ev i, ContDiff ℝ k (u i) := by
  obtain ⟨_, _, h⟩ := h
  exact h.mono fun _ hi => hi.contDiff

theorem size (h : Paid p k u) (x : RepresentativeSequence R3) :
    GrowthTier p (fun i => ‖u i (x i)‖) := by
  obtain ⟨_, a, h⟩ := h
  exact a.mono (h.mono fun _ hi => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (hi.everywhere _).norm_le.trans (le_abs_self _))

theorem gone (h : Pale k u) (x : RepresentativeSequence R3) : Rapid (fun i => u i (x i)) :=
  rapid_mag.mp (h.size x)

end Paid

private theorem rapid_rpow (h : Rapid A) {θ : ℝ} (hp : 0 < θ) :
    Rapid (fun i => |A i| ^ θ) :=
  ((represents_zero_iff.mpr h).crpow_nonneg hp.le).zero_iff.mp (zero_crpow hp.ne')

/-- Spatial interpolation variant to read jets from values. -/
theorem fade (h : Soft 20 u) (gone : ∀ x : RepresentativeSequence R3, Rapid (fun i => u i (x i))) :
    Pale 15 u := by
  obtain ⟨A, a, h⟩ := h
  obtain ⟨B, b, g⟩ := envelope (E := R3) (s := fun _ => univ) (f := fun i x => ‖u i x‖)
    (p := true) (holds_of_all fun _ => univ_nonempty) (fun x _ => (gone x).mag)
  let θ : ℝ := 3 / 4
  have th : 0 ≤ θ := by unfold θ; positivity
  have th' : θ < 1 := by unfold θ; norm_num
  refine ⟨_, (PolyGrowth.const (interpCost 1 ^ 20)).mul_rapid
    ((rapid_rpow b (sub_pos.mpr th')).mul ((DCol.represents_lift a).crpow_nonneg th).poly), ?_⟩
  filter_upwards [h, g] with i hi gi x _
  exact ((hi.weaken (le_abs_self _)).subset (subset_univ _)).interp zero_lt_one
    (fun y _ => (gi y trivial).trans (le_abs_self _)) th th'.le (by unfold θ; norm_num)

/-- Pair of moderate fields coinciding to rapid error. -/
structure Shadow (k : ℕ) (u v : RepresentativeSequence VF) : Prop where
  first : Soft k u
  last : Soft k v
  diff : Pale k (u - v)

theorem shadow (h : Soft 20 u) (g : Soft 20 v)
    (gone : ∀ x : RepresentativeSequence R3, Rapid (fun i => u i (x i) - v i (x i))) :
      Shadow 15 u v :=
  ⟨h.weaken (by decide), g.weaken (by decide), fade (h.sub g) gone⟩

theorem Shadow.weaken (h : Shadow k u v) (le : j ≤ k) : Shadow j u v :=
  ⟨h.first.weaken le, h.last.weaken le, h.diff.weaken le⟩

theorem Shadow.add (h : Shadow k u U) (g : Shadow k v V) :
    Shadow k (u + v) (U + V) :=
  ⟨h.first.add g.first, h.last.add g.last, by
    rw [add_sub_add_comm]; exact h.diff.add g.diff⟩

theorem Shadow.sub (h : Shadow k u U) (g : Shadow k v V) :
    Shadow k (u - v) (U - V) :=
  ⟨h.first.sub g.first, h.last.sub g.last, by
    rw [sub_sub_sub_comm]; exact h.diff.sub g.diff⟩

theorem Shadow.smul (h : Shadow k u v) (a : PolyGrowth A) (b : PolyGrowth B)
    (d : Rapid (A - B)) : Shadow k (fun i => A i • u i) (fun i => B i • v i) := by
  refine ⟨h.first.smul (p := false) a, h.last.smul (p := false) b, ?_⟩
  refine ((h.diff.smul (p := false) a).add (h.last.smul (p := true) d)).congr ?_
  exact holds_of_all fun i => by
    simp only [Pi.add_apply, Pi.sub_apply, smul_sub, sub_smul]
    exact sub_add_sub_cancel ..

theorem Shadow.heat (h : Shadow (k + 2) u v) :
    Shadow k (fun i => coordLaplacian (u i)) (fun i => coordLaplacian (v i)) := by
  have le : (2 : ℕ∞ω) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
  refine ⟨h.first.heat, h.last.heat, h.diff.heat.congr ?_⟩
  filter_upwards [h.first.smooth, h.last.smooth] with i hi gi
  exact funext fun _ => coordLaplacian_sub (hi.of_le le).contDiffAt (gi.of_le le).contDiffAt

theorem Shadow.biot [KernelTheory] (h : Shadow k u v)
    (pos : Ev i, 0 < A i) (a : PolyGrowth A) :
    Shadow k (fun i => biotSavart (A i) (u i)) (fun i => biotSavart (A i) (v i)) := by
  refine ⟨h.first.biot pos a, h.last.biot pos a, (h.diff.biot pos a).congr ?_⟩
  filter_upwards [h.first.smooth, h.last.smooth, pos] with i hi gi hp
  exact biotSavart_sub hi.continuous gi.continuous (.inl hp)

theorem Shadow.drag (h : Shadow (k + 1) u U) (g : Shadow (k + 1) v V) :
    Shadow k (fun i => lieTwo (u i) (v i)) (fun i => lieTwo (U i) (V i)) := by
  refine ⟨h.first.drag g.first, h.last.drag g.last,
    ((h.diff.drag g.first).add (h.last.drag g.diff)).congr ?_⟩
  have le : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  filter_upwards [h.first.smooth, h.last.smooth, g.first.smooth, g.last.smooth] with i a b c d
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [lieTwo_op.sub_left_pi (a.differentiable le x) (b.differentiable le x),
    lieTwo_op.sub_right_pi _ (c.differentiable le x) (d.differentiable le x)]
  exact sub_add_sub_cancel ..

theorem paid_of_periodic {p : Bool} {L : RepresentativeSequence ℝ} (pos : Ev i, 0 < L i)
    (reg : Ev i, SpatiallyPeriodic ∞ (L i) (u i))
      (bc : GrowthTier p (fun i => bcNorm k (u i))) : Paid p k u :=
  ⟨_, bc, (reg.and pos).mono fun _ hi => (perX_infty_iff.mp hi.1 k).jetOn hi.2⟩

end

/-!
## Validating a shadow draft

The approximate solution's credentials are checked at arbitrary
hyper times; expenses don't need to be summed even over the box.
Lift pointwise costs to internal envelopes and
use the real theorem. Transfer the low velocity/gradient bounds
(with slack) to the exact solution.
-/

section

open Analysis.AsymptoticField Topology

abbrev Runtime (t : RepresentativeSequence ℝ) : Prop := Ev i, t i ∈ slab

def slice (u : RepresentativeSequence Movie)
    (t : RepresentativeSequence ℝ) : RepresentativeSequence VF :=
  fun i => u i (t i)

/-- Hypotheses for validation on the real slab along the scale. -/
structure Candidate [Scale] (L ν : RepresentativeSequence ℝ)
    (H w F : RepresentativeSequence Movie) : Prop where
  draft : Ev i, Draft (L i) (ν i) (H i) (w i) (F i)
  gentle : Ev i, Gentle (L i) (H i) (w i)
  length : PolyGrowth L
  inv : PolyGrowth ν⁻¹
  amb {t} : Runtime t → Soft 13 (slice H t)
  vort {t} : Runtime t → Soft 13 (slice w t)
  force {t} : Runtime t → Pale 13 (slice F t)

def restart (L ν : RepresentativeSequence ℝ)
    (H w : RepresentativeSequence Movie) : RepresentativeSequence Movie :=
  fun i => exactOn (L i) (ν i) (H i) (w i)

variable [Scale] {L ν : RepresentativeSequence ℝ} {H w F : RepresentativeSequence Movie}

private theorem poly_max {A B : RepresentativeSequence ℝ} (h : PolyGrowth A) (g : PolyGrowth B) :
    PolyGrowth (fun i => max (A i) (B i)) :=
  ((DCol.represents_lift h).max (DCol.represents_lift g)).poly

theorem Candidate.pos (h : Candidate L ν H w F) : Ev i, 0 < L i :=
  h.draft.mono fun _ hi => zero_lt_one.trans_le hi.length

variable [KernelTheory]

private def bill (L ν : ℝ) (H w : Movie) (t : ℝ) :=
  max (max (max 2 (Real.exp 1)) (max L ν⁻¹)) (max (max (bcNorm 13 (H t))
    (bcNorm 13 (w t))) (bcNorm 13 (induced L H w t)))

private theorem Candidate.enclosed (h : Candidate L ν H w F) :
    ∃ D ε : RepresentativeSequence ℝ, PolyGrowth D ∧ Rapid ε ∧ Ev i,
      Budget (L i) (ν i) (H i) (w i) (F i) (D i) (ε i) := by
  have bh : ∀ t, Runtime t → GrowthTier false (fun i => bill (L i) (ν i) (H i) (w i) (t i)) := by
    intro t ht
    have speed : Soft 13 (fun i => induced (L i) (H i) (w i) (t i)) :=
      (h.amb ht).add ((h.vort ht).biot h.pos h.length)
    exact poly_max (poly_max (.const _) (poly_max h.length h.inv))
      (poly_max (poly_max (h.amb ht).bc (h.vort ht).bc) speed.bc)
  have mem : (0 : ℝ) ∈ slab := ⟨by norm_num, by norm_num⟩
  have ne : Ev i, ((fun _ => slab) i).Nonempty := holds_of_all fun _ => ⟨_, mem⟩
  obtain ⟨D, d, db⟩ := envelope ne bh
  obtain ⟨ε, p, pb⟩ := envelope (f := fun i t => bcNorm 13 (F i t)) ne
    (fun _ ht => (h.force ht).bc)
  refine ⟨_, _, d, p, ?_⟩
  filter_upwards [db, pb] with i dh ph
  simp only [bill, max_le_iff] at dh
  obtain ⟨⟨⟨a, b⟩, c, e⟩, -⟩ := dh 0 mem
  exact ⟨a, b, c, e, fun _ ht => (dh _ ht).2.1.1, fun _ ht => (dh _ ht).2.1.2,
    fun _ ht => (dh _ ht).2.2, (jetSupNorm_nonneg ..).trans (ph 0 mem), ph⟩

/-- Validated, including pointwise-at-hyper-points comparison with `w`. -/
structure Win (L ν : RepresentativeSequence ℝ) (H w v : RepresentativeSequence Movie) : Prop where
  valid : Ev i, Valid (L i) (ν i) (H i) (v i)
  diff {t} (x : RepresentativeSequence R3) :
    Runtime t → Rapid (fun i => w i (t i) (x i) - v i (t i) (x i))

/-- Validation for rapid residuals. -/
theorem Candidate.win [VarPairTheory] [ViscousTheory] (h : Candidate L ν H w F) :
    Win L ν H w (restart L ν H w) := by
  let v := restart L ν H w
  obtain ⟨D, ε, d, p, pays⟩ := h.enclosed
  obtain ⟨k, hk⟩ := validate
  have err : Rapid (D ^ k * ε) := ((DCol.represents_lift d).pow k).poly.mul_rapid p
  have size := ((PolyGrowth.const (shellC 3 * newtonC)).mul h.length).mul_rapid err
  have val : Ev i, Valid (L i) (ν i) (H i) (v i) ∧
      ∀ t ∈ slab, ∀ x, ‖w i t x - v i t x‖ ≤ D i ^ k * ε i := by
    filter_upwards [h.draft, h.gentle, pays, tiny_of_rapid err (1 / 4) (by norm_num),
      tiny_of_rapid size 1 zero_lt_one] with i hi g pay e s
    simp only [Pi.mul_apply, Pi.pow_apply] at e s
    exact hk hi g pay e.le s.le
  refine ⟨val.mono (fun _ hi => hi.1), fun x ht => err.mono ?_⟩
  filter_upwards [val, ht] with i v' mem
  rw [Pi.mul_apply, Pi.pow_apply]
  exact (v'.2 _ mem (x i)).trans (le_abs_self _)

end

end StableCascade.ExchangeMoments.Restart

end

end OAI.MathematicalPhysics.NavierStokes
