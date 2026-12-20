module

public import OAI.NumberTheory.BSD.C08.Sections.Defs
public import OAI.NumberTheory.BSD.C08.Gain.API
public import OAI.NumberTheory.BSD.C08.Core.API
import OAI.NumberTheory.BSD.C08.Core.Low
import OAI.NumberTheory.BSD.C08.Sections.Greedy
import OAI.NumberTheory.BSD.C08.Sections.Conv
import OAI.NumberTheory.BSD.C08.Scale.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C07.Profile.Approx
import OAI.NumberTheory.BSD.Prob.Penalty.EndpointClosed
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj Filter Topology

/-!
## Recognizing the sections

It suffices to construct maximal sections for lower-semicontinuous masks,
with length a prescribed call value at an arbitrary focus center.
-/

namespace OAI.NumberTheory.BSD.C08.Sections

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {G : PhaseGroup}

variable (R : Rot V G) (B : A.Bundle) (X : B.Cut)
  (T : Kernel A G) (w : ℝ) (z : Z G)

local notation "C" => (T.tape w ⊗ᵦ B)

/-- Expected length, via arbitrary focus center. -/
def cap (M : Profile G) : ℝ :=
  T.rho * B.D.callOn (R.tr B X z) (-(z.freq * (w - M.mass))) / z.freq

def cyl (P : Profile G) : (C).Cut :=
  T.K w P ⊗ₛ ⊤

def bar (P : Profile G) : (C).Cut :=
  (T.K w P).cross (R.tr B X z)

def Candidate (M : Profile G) (U : (C).Cut) : Prop :=
  U ≤ cyl B T w M ∧ T.Passes R w B X U

def Small (r : ℝ → ℝ) (Y : (C).Cut) : Prop :=
  ∀ ε > 0, ∀ y (P : Profile G), P.Thin y (r ε) → gap Y (bar R B X T w y P) ≤ T.rho * P.mass * ε

def Built (r : ℝ → ℝ) : Prop :=
  ∀ M : Profile G, M.Lsc → ∃ Y : (C).Cut,
    Y ≤ cyl B T w M ∧
    (∀ U, Candidate R B X T w M U → U ≤ Y) ∧
    len Y = cap R B X T w z M ∧ R.Core C Y ∧ Small R B X T w r Y

variable {R B X T w z}

theorem Small.passes {Y : (C).Cut} {r} (h : Small R B X T w r Y)
    (hr : ∀ ε > 0, 0 < r ε) : T.Passes R w B X Y :=
  fun ε hε => ⟨r ε, hr ε hε, h ε hε⟩

theorem Built.recognize (hT : T.Good R) {r}
    (h : Built R B X T w z r) (hr : ∀ ε > 0, 0 < r ε) :
    R.Core C (T.Γ R w B X) ∧ Small R B X T w r (T.Γ R w B X) ∧
    len (T.Γ R w B X) = cap R B X T w z 0 ∧
    ∀ M, len (T.Γ R w B X ⊓ cyl B T w M) = cap R B X T w z M := by
  obtain ⟨Y, -, hy, l, c, s⟩ := h 0 Profile.lsc_zero
  have p := s.passes hr
  have e : Y = T.Γ R w B X := by
    refine le_antisymm p.le_Γ (Kernel.Γ_le fun U pu => hy _ ⟨?_, pu⟩)
    simp [cyl, hT.K_zero]
  subst Y
  refine ⟨c, s, l, ?_⟩
  have hlin : LipschitzWith ⟨len (⊤ : B.Cut), len_nonneg _⟩
      (fun U : (T.tape w).Cut => U ⊗ₛ (⊤ : B.Cut)) := by
    apply LipschitzWith.of_dist_le_mul
    intro U U'
    rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, Cut.gap_tens_left, Cut.gap_tens_left,
      ← add_mul, mul_comm]
    exact le_rfl
  have hl : Continuous (cyl B T w) := hlin.continuous.comp (hT.continuous_K w)
  have hr' : Continuous (cap R B X T w z) :=
    (continuous_const.mul ((B.D.continuous_callOn _).comp
      (continuous_const.mul (continuous_const.sub Profile.continuous_mass)).neg)).div_const _
  intro M
  refine closure_minimal ?_
    (isClosed_eq ((continuous_const (y := T.Γ R w B X)).inf hl).len hr') (Profile.dense_lsc M)
  intro M hm
  change len (T.Γ R w B X ⊓ cyl B T w M) = _
  obtain ⟨W, le, mx, lW, -, sW⟩ := h M hm
  have eq : T.Γ R w B X ⊓ cyl B T w M = W :=
    le_antisymm (mx _ ⟨inf_le_right, p.of_le inf_le_left⟩)
      (le_inf (sW.passes hr).le_Γ le)
  rw [eq, lW]

section Build
variable [A.Tilted] [R.EqDist] [CoreAPI] [KernelCrossAPI]

section Tr
variable (hT : T.Good R) (hX : R.Core B X)
include hT hX

theorem core_bar (z P) : R.Core C (bar R B X T w z P) :=
  (hT.core_K w P).cross (hX.tr z)

theorem tr_bar (z P z') :
    R.tr C (bar R B X T w z P) z' = bar R B X T w (z * z') (P.tr z') := by
  rw [bar, (hT.core_K ..).tr_cross (hX.tr z), hT.tr_K, hX.tr_tr]
  rfl

theorem gap_tr_bar {S} (hs : R.Core C S) (z P z') :
    gap (R.tr C S z') (bar R B X T w z P) =
      gap S (bar R B X T w (z * z'⁻¹) (P.tr z'⁻¹)) := by
  rw [← hs.gap_tr (core_bar hT hX ..) z', tr_bar hT hX, Profile.tr_tr,
    inv_mul_cancel, Profile.tr_one, inv_mul_cancel_right]

theorem passes_tr {S} (hs : R.Core C S) (h : T.Passes R w B X S) (z) :
    T.Passes R w B X (R.tr C S z) := by
  intro ε hε
  obtain ⟨r, hr, p⟩ := h ε hε
  refine ⟨r, hr, fun y P hP => ?_⟩
  rw [← bar, gap_tr_bar hT hX hs]
  exact (p _ _ (hP.tr _)).trans_eq (by rw [Profile.mass_tr])

theorem Γ_clear (hc : R.Core C (T.Γ R w B X)) (h : T.Passes R w B X (T.Γ R w B X)) :
    (C).Clear (T.Γ R w B X) :=
  hc.clear_iff.mpr fun z => eq_of_len_eq (passes_tr hT hX hc h z).le_Γ (hc.len_tr z)

end Tr

section
variable (hT : T.Good R) (hB : B.Neutral)
include hT hB

theorem core_cyl (P) : R.Core C (cyl B T w P) :=
  (hT.core_K w P).tens (R.core_top hB)

theorem tr_cyl (P z) : R.tr C (cyl B T w P) z = cyl B T w (P.tr z) := by
  rw [cyl, (hT.core_K ..).tr_tens (R.core_top hB), hT.tr_K, R.tr_top hB]
  rfl
end

theorem conclude (hX : R.Core B X)
    (h : ∀ z, ∃ r : ℝ → ℝ, (∀ ε > 0, 0 < r ε) ∧
      ∀ T : Kernel A G, T.Good R → ∀ w, Built R B X T w z r) :
    Kernel.SectionFacts R B X := by
  obtain ⟨r, hr, H⟩ := h 1
  have l {T} (hT : Kernel.Good T R) (w) :
      len (T.Γ R w B X) = T.rho * B.D.callOn X (-w) := by
    simpa [cap] using ((H _ hT w).recognize hT hr).2.2.1
  refine ⟨?_, ?_, fun hT => l hT, ?_, ?_⟩
  · exact fun ε hε => ⟨_, hr ε hε, fun T hT w => ((H _ hT w).recognize hT hr).2.1 ε hε⟩
  · intro T hT w
    obtain ⟨hc, hs, -⟩ := (H _ hT w).recognize hT hr
    exact Γ_clear hT hX hc (hs.passes hr)
  · intro T hT w P
    simpa [cap, cyl] using ((H _ hT w).recognize hT hr).2.2.2 P
  · intro riche z t
    obtain ⟨T, hT⟩ := riche.kernel
    obtain ⟨r', hr', H'⟩ := h z
    have E := ((H' _ hT (-t)).recognize hT hr').2.2.1
    rw [l hT, cap, neg_neg, Profile.mass_zero, sub_zero, mul_neg, neg_neg] at E
    rw [eq_div_iff z.freq_pos.ne', mul_assoc, mul_comm _ z.freq] at E
    exact mul_left_cancel₀ hT.rho_pos.ne' E.symm

end Build

variable (R B X T w z)

/-- Test system used to apply the greedy construction. -/
structure System (M : Profile G) (r : ℝ → ℝ) (test : (C).Cut → ℝ → Prop) : Prop where
  nonneg {J b} : test J b → 0 ≤ b
  inter {J b J' b'} : test J b → test J' b' → test (J ⊓ J') (b + b')
  lower {J b} : test J b → cap R B X T w z M ≤ len J + b
  le {J b} : test J b → J ≤ cyl B T w M
  core {S b} : test S b → R.Core C S
  mask : test (cyl B T w M) 0
  thin (ε) : 0 < ε → ∀ y (P : Profile G), P.Thin y (r ε) →
    test (cyl B T w M ⊓ bar R B X T w y P) (T.rho * P.mass * ε)

/-- Robust form of the focus upper bound to feed the greedy construction. -/
def Upper (M : Profile G) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ s > 0, ∃ δ > 0,
    ∀ J : (C).Cut, R.Core C J → J ≤ cyl B T w M →
      (∀ y (P : Profile G), P.Thin y s →
        gap J (bar R B X T w y P) ≤ T.rho * P.mass * η + δ) →
      len J ≤ cap R B X T w z M + ε

variable {R B X T w z}

theorem System.bounds {M r test}
    (h : System R B X T w z M r test) (hr : ∀ η > 0, 0 < r η)
    (hT : T.Good R) (u : Upper R B X T w z M) :
    Greedy.Bounds test (Candidate R B X T w M) (cap R B X T w z M) where
  candidate := ⟨⊥, bot_le, hT.passes_bot⟩
  trivial _ hx := ⟨_, h.mask, hx.1⟩
  nonneg := h.nonneg
  inter := h.inter
  lower := h.lower
  upper U hU k hk ε he := by
    obtain ⟨η, hη, hu⟩ := u ε he
    let b := η / (2 * k)
    have hb : 0 < b := div_pos hη (mul_pos (by norm_num) hk)
    obtain ⟨s, hs, hp⟩ := hU.2 b hb
    obtain ⟨δ, hδ, H⟩ := hu _ (lt_min hs (hr b hb))
    refine ⟨δ, hδ, fun J _ hj p => H J (h.core hj) (h.le hj) ?_⟩
    intro y P hP
    refine (gap_anti_right _ inf_le_right).trans
      ((p _ _ (h.thin b hb y P (hP.mono (min_le_right ..)))).trans ?_)
    have g : gap U (cyl B T w M ⊓ bar R B X T w y P) ≤ T.rho * P.mass * b := by
      rw [gap_eq, ← inf_assoc, inf_eq_left.mpr hU.1, ← gap_eq]
      exact hp _ _ (hP.mono (min_le_left ..))
    cash only [g, hk]

theorem build [R.EqDist] [CoreAPI] {r}
    (hT : T.Good R) (hr : ∀ η > 0, 0 < r η)
    (u : ∀ M : Profile G, M.Lsc → Upper R B X T w z M)
    (h : ∀ M : Profile G, M.Lsc → ∃ test, System R B X T w z M r test) :
    Built R B X T w z r := by
  intro M hm
  obtain ⟨test, H⟩ := h M hm
  obtain ⟨Y, l, g, u, a⟩ := Greedy.build (H.bounds hr hT (u M hm))
  refine ⟨Y, le_of_gap (g _ _ H.mask), u, l, ?_, ?_⟩
  · apply (R.isClosed_core _).closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨S, b, h, -, d⟩ := a _ (half_pos hε)
    rw [dist_comm] at d
    exact ⟨S, H.core h, d.trans_lt (half_lt_self hε)⟩
  · intro ε hε y P hP
    exact (gap_anti_right _ inf_le_right).trans (g _ _ (H.thin ε hε y P hP))

theorem built_nonpos [A.Tilted] [R.EqDist] [CoreAPI] {r}
    (hX : R.Core B X) (hT : T.Good R) (hw : w ≤ 0) :
    Built R B X T w z r := by
  intro M _
  have rk : (C).rank = 0 := by
    rw [AC.Bundle.rank_tens, hT.rank, max_eq_right hw, mul_zero, zero_mul]
  have n := hX.neutral
  refine ⟨⊥, bot_le, ?_, ?_, R.core_bot (((R.core_bot (hT.neutral w)).tens hX).neutral), ?_⟩
  · intro U _
    apply le_of_gap
    simpa [gap_eq] using (len_le_total U).trans rk.le
  · let s := -(z.freq * (w - M.mass))
    have hs : 0 ≤ s :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos z.freq_pos.le
        (sub_nonpos.mpr (hw.trans M.mass_nonneg)))
    have h0 : B.D.callOn (R.tr B X z) s = 0 := le_antisymm
      ((B.D.callOn_le_call _ _).trans (n.slopesLE.mono hs).call_eq.le)
      (B.D.callOn_nonneg ..)
    rw [len_bot, cap, h0, mul_zero, zero_div]
  · intro ε hε y P _
    rw [gap_of_le bot_le]
    exact mul_nonneg (mul_nonneg hT.rho_pos.le P.mass_nonneg) hε.le

theorem of_system [A.Tilted] [CoreAPI] [KernelCrossAPI]
    (hX : R.Core B X)
    (u : R.EqDist → ∀ z, ∀ T : Kernel A G, T.Good R → ∀ w > 0,
      ∀ M : Profile G, M.Lsc → Upper R B X T w z M)
    (h : R.EqDist → ∀ z, ∃ r : ℝ → ℝ, (∀ ε > 0, 0 < r ε) ∧
      ∀ T : Kernel A G, T.Good R → ∀ w > 0, ∀ M : Profile G, M.Lsc →
        ∃ test, System R B X T w z M r test) :
    Kernel.SectionFacts R B X := by
  by_cases he : R.EqDist
  · apply conclude hX
    intro z
    obtain ⟨r, hr, H⟩ := h he z
    refine ⟨r, hr, fun T hT w => ?_⟩
    rcases le_or_gt w 0 with hw | hw
    · exact built_nonpos hX hT hw
    · exact build hT hr (u he z _ hT w hw) (H _ hT w hw)
  · constructor
    · exact fun _ _ => ⟨1, zero_lt_one, fun _ hT => (he hT.eqDist).elim⟩
    · exact fun hT => (he hT.eqDist).elim
    · exact fun hT => (he hT.eqDist).elim
    · exact fun hT => (he hT.eqDist).elim
    · intro ri
      exact (he ri.toEqDist).elim

end OAI.NumberTheory.BSD.C08.Sections

/-!
## The focus upper bound

Charge a gain against a pressure, which we bound using tilted convolution on
a top cylinder interval. Apply with low translates, using raw degree gains
to avoid transferring the interval bound to UP.
-/

namespace OAI.NumberTheory.BSD.C08.Sections

variable {L : Type*} [RankLat L] (D : Degree L)

/-- Charge the extra gain from the mask (or zero for no mask) against
pressure with one penalty. The gain hypothesis strengthens supermodularity
for this pair of cuts, modulo the small tolerated error. -/
theorem upper_score
    {Y K A : L} {ξ c η δ p : ℝ} (hp : 0 ≤ p)
    (hξ : ξ ≤ η) (he : 0 ≤ η)
    (hK : D.reg K) (hY : D.reg Y)
    (hzero : D.callOn K (-ξ) ≤ 0)
    (hgain : D.d Y + D.d K + (c - η) * gap Y K ≤
      D.d (Y ⊓ K) + D.d (Y ⊔ K) + δ) :
    D.d Y + ξ * len Y ≤
      D.pressureBetween K ⊤ (-c) (.one p A)
      + 2 * η * (total L - len K)
      + p * gap Y (K ⊔ A) + δ := by
  have low := (D.le_callOn (D.reg_inf hY hK) inf_le_right _).trans hzero
  have high := D.le_pressureBetween hK (D.reg_sup hY hK) le_sup_right le_top (-c) (.one p A)
  rw [Penalty.one_cost, Penalty.one_cost, max_eq_left hp,
    ← mul_sub, show gap (Y ⊔ K) A - gap K A = gap Y (K ⊔ A) by
      simp [gap_eq_sup, sup_assoc]] at high
  cash only [hgain, low, high, gap_eq Y K, gap_eq_sup Y K,
    len_le_total (Y ⊔ K), gap_nonneg Y K, hξ, he]

/-- Compare the length of `S` (e.g. late translates) via `Y` recovering its
degree zero. No transfer of pressure into the ultrapower is needed. -/
theorem upper_cheap
    {ι : Type*} {l : Filter ι} [l.NeBot] {S Y : ι → L}
    {K A : L} {ξ c η p r ε : ℝ} (hp : 0 ≤ p)
    (hpos : 0 ≤ ξ) (hξ : ξ ≤ η)
    (hK : D.reg K) (hzero : D.callOn K (-ξ) ≤ 0)
    (hreg : ∀ᶠ i in l, D.reg (Y i))
    (hd : Tendsto (fun i => D.d (Y i)) l (𝓝 0))
    (hclose : Tendsto (fun i => dist (Y i) (S i)) l (𝓝 0))
    (hlen : ∀ i, len (S i) = r)
    (hgap : ∀ i, gap (S i) (K ⊔ A) ≤ ε)
    (hgain : ∀ δ > 0, ∀ᶠ i in l, D.d (Y i) + D.d K + (c - η) * gap (Y i) K ≤
      D.d (Y i ⊓ K) + D.d (Y i ⊔ K) + δ) :
    ξ * r ≤
      D.pressureBetween K ⊤ (-c) (.one p A)
      + 2 * η * (total L - len K)
      + p * ε := by
  have t : Tendsto (fun i => ξ * r + D.d (Y i) - (p + ξ) * dist (Y i) (S i)) l (𝓝 (ξ * r)) := by
    simpa using (hd.const_add (ξ * r)).sub (hclose.const_mul (p + ξ))
  refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto t ?_
  filter_upwards [hreg, hgain δ hδ] with i hi hg
  have score := upper_score D (A := A) hp hξ (hpos.trans hξ) hK hi hzero hg
  rw [dist_eq_d1, d1_eq]
  cash only [score, hlen i, hgap i, hpos, hp, gap_nonneg (Y i) (S i), gap_nonneg (S i) (Y i),
    sub_le_gap (S i) (Y i), gap_triangle (Y i) (S i) (K ⊔ A)]

section Rect

variable {M N : Type*} [RankLat M] [RankLat N] {D}
  {E : Degree M} {F : Degree N} {R : Rect L M N}
  {K : L}

/-- Tilted convolution on a top cylinder interval bounds pressure by the
sum of calls, using only the upper tail on the left. -/
theorem pressure_bound
    (d : D.Closed) (e : E.Closed) (f : F.Closed)
    (p : Penalty M)
    (h : R.CellConv D (E.penalize p) (F.penalize (p.push R.right)))
    (hk : D.reg K) (rk : F.reg (R.left K)) (c s : ℝ) :
    F.pressureBetween (R.left K) ⊤ (-c) (p.push R.right) ≤
      D.callBetween K ⊤ s * total M + (total L - len K) * E.pressure (s - c) p := by
  have hh := h.left le_top hk D.reg_top
  rw [show R.left ⊤ = ⊤ by simp] at hh
  rw [Degree.pressureBetween, neg_neg, ← (f.penalize _).call_lawBetween rk le_top F.reg_top, hh]
  have key := (D.lawBetween K ⊤).call_mul_add_le (E.penalize p).law s (-(s - c))
  rw [show s + -(s - c) = c by abel, (e.penalize p).call_law, (e.penalize p).mass_law,
    d.call_lawBetween hk le_top D.reg_top, d.mass_lawBetween hk le_top D.reg_top] at key
  exact key

end Rect

end OAI.NumberTheory.BSD.C08.Sections

namespace OAI.NumberTheory.BSD.C08.Sections

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {G : PhaseGroup}

variable (R : Rot V G) (B : A.Bundle) (X : B.Cut)
  (T : Kernel A G) (w : ℝ) (z : Z G)

local notation "C" => (T.tape w ⊗ᵦ B)

local notation "D" => (T.tape w)

/-- Imported cylinder pricing estimates. -/
structure Pricing : Prop where
  zero {K : (D).Cut} (t) : (D).D.callOn K t = 0 →
    (C).D.callOn (K ⊗ₛ ⊤) t = 0
  upper {K : (D).Cut} : (D).Good K → ∀ (Y : B.Cut) c p s,
    (C).D.pressureBetween (K ⊗ₛ ⊤) ⊤ (-c) (.one p (⊤ ⊗ₛ Y)) ≤
      (D).D.callBetween K ⊤ s * B.rank + ((D).rank - len K) * B.D.pressure (s - c) (.one p Y)

/-- Imported gain estimate. -/
def Gain (M : Profile G) : Prop :=
  ∀ b, b < z.freq * M.mass →
  ∀ᶠ F in T.focus z,
    ∀ Y : ℝ → (C).Cut, (∀ᶠ i in Rot.up, (C).Good (Y i)) →
      ((C).up Y ≤ (C).up (fun i => cyl B T w (M.tr (Rot.τ i)))) →
      ∀ δ > 0, ∀ᶠ i in Rot.up,
        let K := cyl B T w F
        (C).price (Y i) + (C).price K + b * gap (Y i) K ≤
          (C).price (Y i ⊓ K) + (C).price (Y i ⊔ K) + δ

def rhs (M : Profile G) (p η : ℝ) : ℝ :=
  T.rho * (B.D.pressure (z.freq * (w - M.mass)) (.one p (R.tr B X z)) +
    η * (3 * B.rank + 2 * p))

variable {R B X T w z} {M : Profile G}

theorem choose_p_eta {u : ℝ} (hu : cap R B X T w z M < u) :
    ∃ p ≥ 0, ∃ η > 0, rhs R B X T w z M p η < z.freq * u := by
  rw [cap, div_lt_iff₀ z.freq_pos, mul_comm u] at hu
  have t := B.closed_D.tendsto_pressure_one
    (R.tr B X z) (z.freq * (w - M.mass))
  obtain ⟨p, hp, h⟩ := ((eventually_ge_atTop 0).and
    ((t.const_mul T.rho).eventually (gt_mem_nhds hu))).exists
  refine ⟨p, hp, ?_⟩
  have h0 : rhs R B X T w z M p 0 < z.freq * u := by
    rw [rhs, zero_mul, add_zero]
    exact h
  have hc : Continuous (rhs R B X T w z M p) := by unfold rhs; fun_prop
  exact (eventually_mem_nhdsWithin.and
    (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0) (gt_mem_nhds h0))).exists

omit [A.Tensor] in
theorem via_focus {p : Prop} (T : Kernel A G) (z : Z G)
    (h : (T.focus z).NeBot) (hp : ∀ᶠ _ in T.focus z, p) : p :=
  hp.exists.choose_spec

theorem upper
    [A.Tilted] [R.EqDist] [CoreAPI] [KernelCrossAPI] [Kernel.FocusAPI] [UPRelax]
    (hT : T.Good R) (hw : 0 < w) (hX : R.Core B X)
    (hp : Pricing B T w) (hg : Gain B T w z M) :
    Upper R B X T w z M := by
  intro ε he
  let u := cap R B X T w z M + ε
  obtain ⟨p, p0, η, hη, cost⟩ :=
    choose_p_eta (show cap R B X T w z M < u from lt_add_of_pos_right _ he)
  let Q := rhs R B X T w z M p η
  refine ⟨η, hη, fun s hs => ?_⟩

  let c := z.freq * M.mass
  have ratio : ∀ᶠ F in T.focus z, Q < (F.comass / F.mass) * u :=
    ((T.focus_ratio z).mul_const u).eventually (lt_mem_nhds cost)
  apply via_focus T z (hT.focus_neBot z)
  filter_upwards [ratio, hg (c - η) (sub_lt_self _ hη), T.focus_lsc z,
    T.focus_thin z hs, T.focus_good z hw, hT.focus_codim z hw,
    hT.focus_call z hw hη, T.focus_pos z,
    (T.focus_comass z).eventually (ge_mem_nhds hη)]
    with F rat gain lsc thin good cod call pos small
  let K := cyl B T w F
  have kg : (C).Good K := (CoreAPI.laws R).good_tens good B.good_top
  let δ := T.rho * F.mass * η
  refine ⟨δ, mul_pos (mul_pos hT.rho_pos pos) hη, fun J hJ hj leak => ?_⟩

  -- Leakage after arbitrary translation is tested by translated focus.
  let U : (C).Cut := ⊤ ⊗ₛ R.tr B X z
  let S i := R.tr C J (Rot.τ i)
  have hgap : ∀ i, gap (S i) (K ⊔ U) ≤ δ + δ := by
    intro i
    change gap (R.tr C J _) (bar R B X T w z F) ≤ _
    rw [gap_tr_bar hT hX hJ]
    exact (leak _ _ (thin.tr _)).trans_eq (by rw [Profile.mass_tr])

  -- Recover a degree tending to zero.
  have cheap : ((C).up S).Cheap := by
    apply ((C).cheap_up hJ.neutral).mpr
    simpa only [one_mul] using hJ.cheap 1
  obtain ⟨Y, recov⟩ := cheap.good.recover
  have hd := recov.tends
  rw [cheap.price_eq] at hd
  have reg := Eventually.of_forall (f := (Rot.up : Filter ℝ)) recov.all_good
  have mask : (C).up Y ≤ (C).up (fun i => cyl B T w (M.tr (Rot.τ i))) := by
    rw [recov.up]
    apply (C).up_mono (Eventually.of_forall fun i => ?_)
    rw [← tr_cyl hT hX.neutral]
    exact (hJ.tr_le_tr (core_cyl hT hX.neutral M) _).mpr hj

  -- Charge its score against pressure.
  have zero : (C).D.callOn K (-F.comass) = 0 := hp.zero _ (hT.call_K w lsc)
  have score := upper_cheap (C).D p0 F.comass_nonneg small kg zero.le reg hd
    ((C).up_eq_iff.mp recov.up) (fun i => hJ.len_tr _) hgap (gain Y reg mask)
  have bound := hp.upper good (R.tr B X z) c p (w * z.freq)
  rw [cod, show w * z.freq - c = z.freq * (w - M.mass) by unfold c; ring] at bound
  have codK : total (C).Cut - len K = T.rho * F.mass * B.rank := by
    change (C).rank - _ = _
    rw [AC.Bundle.rank_tens]
    unfold K cyl
    rw [Cut.len_tens]
    exact (sub_mul _ _ _).symm.trans (congrArg (· * B.rank) cod)
  rw [codK] at score

  have fin : F.comass * len J ≤ F.mass * Q := by
    unfold Q rhs
    unfold δ K cyl U at score
    cash -zeta only [score, bound, mul_le_mul_of_nonneg_right call B.rank_nonneg]
  change len J ≤ u
  cash -zeta only [fin, pos, rat, F.comass_nonneg]

end OAI.NumberTheory.BSD.C08.Sections

/-!
## Charging tests

The construction of the test family with its lower bound. Two basic
charged conditions: an arbitrary mask (charged according to its mass
and the rank we are testing), and a thin test (vanishing cost per unit
mass). Both use the one-test gain estimate, the latter by core matching.

The radius in thin tests is uniform in the kernel and width, crucial
to the later extension argument.
-/

namespace OAI.NumberTheory.BSD.C08.Sections

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {G : PhaseGroup}

variable (R : Rot V G) (B : A.Bundle) (X : B.Cut)
  (T : Kernel A G) (w : ℝ) (z : Z G)

local notation "C" => (T.tape w ⊗ᵦ B)

/-- Charge imposing a core condition in the low-translation limit.
`U` tests the call defining `cap`. -/
def Charge (U : B.Cut) (S : (C).Cut) (b : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ F in T.focus z,
    ∀ Y : (C).UP, Y.Good → Y ≤ (C).fix ((T.K w F).cross U) →
      let Y' := Y ⊓ R.low C S
      (Y').Good ∧
        Y.price + F.comass * len Y ≤
          (Y').price + F.comass * len Y' + F.comass * (b + ε)

/-- The test used in the greedy construction is always intersected
with a fixed mask. Its charge does not include imposing that mask. -/
def Test (M : Profile G) (J : (C).Cut) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∃ S : (C).Cut, R.Core C S ∧ J = cyl B T w M ⊓ S ∧
    ∀ U : B.Cut, U ≤ R.tr B X z → Charge R B T w z U S b

variable {R B X T w z}
variable [CoreAPI] [R.EqDist]
variable {S S' : (T.tape w ⊗ᵦ B).Cut} {M : Profile G} {b b' : ℝ} {U : B.Cut}

theorem Charge.inf (h : Charge R B T w z U S b) (h' : Charge R B T w z U S' b')
    (hs : R.Core C S) (hs' : R.Core C S') :
    Charge R B T w z U (S ⊓ S') (b + b') := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with F hh hh'
  intro Y hY le
  rw [hs.low_inf hs', ← inf_assoc]
  obtain ⟨g, p⟩ := hh Y hY le
  obtain ⟨g', p'⟩ := hh' _ g (inf_le_left.trans le)
  exact ⟨g', by cash only [p, p']⟩

theorem Test.inf (h : Test R B X T w z M S b) (h' : Test R B X T w z M S' b') :
    Test R B X T w z M (S ⊓ S') (b + b') := by
  obtain ⟨hb, V, hv, rfl, c⟩ := h
  obtain ⟨hb', W, hw, rfl, d⟩ := h'
  refine ⟨add_nonneg hb hb', _, hv.inf hw, ?_, ?_⟩
  · rw [inf_inf_inf_comm, inf_idem]
  · exact fun U l => (c U l).inf (d U l) hv hw

theorem charge_top (hn : (C).Neutral) : Charge R B T w z U ⊤ 0 := by
  intro ε hε
  refine .of_forall fun F Y hY _ => ?_
  rw [R.low_top hn, inf_top_eq, zero_add]
  exact ⟨hY, le_add_of_nonneg_right (mul_nonneg F.comass_nonneg hε.le)⟩

variable [UPRelax] [A.Tilted]

theorem Charge.lower [Kernel.FocusAPI] (hT : T.Good R) (hw : 0 < w) (hB : B.Neutral)
    (h : Charge R B T w z U S b) (hs : R.Core C S) (hu : B.Good U) :
    T.rho * (B.price U / z.freq + w * len U) ≤ len S + b := by
  apply le_of_forall_pos_le_add
  intro ε he
  have := hT.focus_neBot z
  have hp := div_pos (half_pos he) hT.rho_pos
  obtain ⟨F, ch, ⟨g, start⟩, m⟩ :=
    ((h _ (half_pos he)).and ((hT.focus_co z hw hB hu hp).and (T.focus_comass_pos z))).exists
  have sc := (ch _ (((C).good_fix _).mpr g) le_rfl).2
  let J := (C).fix ((T.K w F).cross U) ⊓ R.low C S
  have n := J.price_nonpos hs.neutral
  have l : len J ≤ len S := (len_mono inf_le_right).trans_eq hs.len_low
  rw [AC.Bundle.price_fix, AC.Bundle.len_fix] at sc
  have gl := mul_le_mul_of_nonneg_left l m.le
  rw [mul_sub, mul_comm T.rho, mul_assoc F.comass T.rho,
    mul_assoc F.comass T.rho, mul_div_cancel₀ _ hT.rho_pos.ne'] at start
  apply le_of_mul_le_mul_left _ m
  cash only [gl, n, sc, start]

variable [KernelCrossAPI] [Kernel.GainAPI]

theorem charge_cross (hT : T.Good R) (hX : R.Core B X) {P : Profile G} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᶠ F in T.focus z, ∀ (g : R.Germ) (u : Z G), 0 < P u → 0 < F (u * g.θ) →
      ∀ b > 0, b ≤ (u * g.θ).freq * (F (u * g.θ) + P u) →
        gap (g.red b (B.fix U)) (g.red b (R.low B X)) ≤ b * a) :
    Charge R B T w z U ((T.K w P).cross X) (T.rho * P.mass * a) := by
  intro ε hε
  let k := (κ G).real (Function.support P)
  have t : Tendsto (fun F => T.rho * a * (F.height * k)) (T.focus z) (𝓝 0) := by
    simpa using ((T.focus_height z).mul_const k).const_mul (T.rho * a)
  filter_upwards [h, t.eventually (ge_mem_nhds hε), T.focus_lsc z]
    with F bound small lsc
  intro Y hY le
  have el : R.low (T.tape w) (T.K w P) = T.low w P :=
    congrArg (T.tape w).up (funext fun _ => hT.tr_K ..)
  rw [(hT.core_K ..).low_cross hX, el]
  rw [AC.Bundle.fix_cross] at le
  obtain ⟨g, s⟩ := hT.gain w lsc hX.neutral hY le hX.cheap_low P ha bound
  refine ⟨g, s.trans (add_le_add le_rfl ?_)⟩
  cash only [mul_le_mul_of_nonneg_left small F.comass_nonneg]

theorem charge_cyl (hT : T.Good R) (hB : B.Neutral) :
    Charge R B T w z U (cyl B T w M) (T.rho * M.mass * len U) := by
  rw [show cyl B T w M = (T.K w M).cross ⊥ by simp [cyl, Cut.cross]]
  refine charge_cross hT (R.core_bot hB) (len_nonneg _) ?_
  exact .of_forall fun _ g _ _ _ b hb _ => by
    apply (g.gap_red_le ..).trans_eq
    simp [max_eq_left hb.le, R.low_bot hB, gap_eq]

/-- Thin-test lemma. The radius `r` must precede the kernel and width. -/
theorem charge_thin (hX : R.Core B X) (z : Z G) (ε : ℝ) :
    ∃ r : ℝ, 0 < ε → 0 < r ∧
    ∀ (T : Kernel A G), T.Good R → ∀ w > 0,
      ∀ y (P : Profile G), P.Thin y r →
        ∀ U, U ≤ R.tr B X z →
          Charge R B T w z U (bar R B X T w y P) (T.rho * P.mass * ε) := by
  by_cases he : 0 < ε
  swap
  · exact ⟨1, fun h => (he h).elim⟩
  obtain ⟨d, hd, match_near⟩ := hX.matches_low_near ε he
  obtain ⟨s, hs, freq⟩ := Metric.eventually_nhds_iff.mp
    (Z.continuous_freq.continuousAt.eventually
      (ge_mem_nhds (show z.freq < 2 * z.freq by cash only [z.freq_pos])))
  let r := min (s / 2) (d / 4)
  have hr : 0 < r := lt_min (half_pos hs) (by cash only [hd])
  refine ⟨r, fun _ => ⟨hr, fun T hT w _ y P thin U le => ?_⟩⟩
  apply charge_cross hT (hX.tr y) he.le
  filter_upwards [T.focus_thin z hr] with F thin'
  intro g u hp hf b hb bt
  have hy : dist (y * g.θ) z ≤ d := by
    apply (dist_triangle _ (u * g.θ) _).trans
    rw [dist_mul_right, dist_comm y u]
    cash only [thin.dist hp, thin'.dist hf, hd]
  have small : b ≤ d * z.freq := by
    have hz : (u * g.θ).freq ≤ 2 * z.freq :=
      freq ((thin'.dist hf).trans_lt ((min_le_left ..).trans_lt (half_lt_self hs)))
    calc
      _ ≤ _ := bt
      _ ≤ (2 * z.freq) * (d / 2) :=
        mul_le_mul_of_nonneg hz
          (by cash only [thin'.le (u * g.θ), thin.le u])
          (u * g.θ).freq_nonneg (half_pos hd).le
      _ = _ := by ring
  apply (gap_mono_left (g.red_mono b (B.fix_le.mpr le)) _).trans
  refine le_trans ?_ (match_near g y z hy b hb small)
  rw [dist_eq_d1, d1_eq]
  exact le_add_of_nonneg_right (gap_nonneg ..)

variable [Kernel.FocusAPI]

theorem Test.lower (hT : T.Good R) (hw : 0 < w) (hX : R.Core B X)
    (h : Test R B X T w z M S b) :
    cap R B X T w z M ≤ len S + b := by
  rw [cap, div_le_iff₀ z.freq_pos, mul_comm T.rho, ← le_div_iff₀ hT.rho_pos]
  apply B.D.callOn_le
  intro U hu le
  obtain ⟨-, V, hv, rfl, v⟩ := h
  have hc := core_cyl hT hX.neutral M (w := w)
  have cost := (charge_cyl hT hX.neutral).inf (v U le) hc hv
  have ineq := cost.lower hT hw hX.neutral (hc.inf hv) hu
  change B.price U - _ ≤ _
  have h := mul_le_mul_of_nonneg_right ineq z.freq_pos.le
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ z.freq_pos.ne'] at h
  rw [le_div_iff₀ hT.rho_pos]
  cash only [h]

theorem system (hX : R.Core B X) (z : Z G) :
    ∃ r : ℝ → ℝ, (∀ ε > 0, 0 < r ε) ∧
      ∀ T : Kernel A G, T.Good R → ∀ w > 0, ∀ M : Profile G, M.Lsc →
        ∃ test, System R B X T w z M r test := by
  choose r hr using charge_thin hX z
  refine ⟨r, fun ε he => (hr ε he).1, fun T hT w hw M _ => ?_⟩
  have hc := core_cyl hT hX.neutral M (w := w)
  refine ⟨Test R B X T w z M, fun t => t.1, Test.inf, Test.lower hT hw hX, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨-, S, -, rfl, -⟩
    exact inf_le_left
  · rintro _ _ ⟨-, S, hs, rfl, -⟩
    exact hc.inf hs
  · exact ⟨le_rfl, ⊤, R.core_top hc.neutral, by simp, fun _ _ => charge_top hc.neutral⟩
  · intro ε he y P hp
    exact ⟨mul_nonneg (mul_nonneg hT.rho_pos.le P.mass_nonneg) he.le,
      _, core_bar hT hX y P, rfl, (hr ε he).2 _ hT w hw y P hp⟩

end OAI.NumberTheory.BSD.C08.Sections

namespace OAI.NumberTheory.BSD.C08.Sections

theorem pricing {A : AC} [A.Tensor] [A.Tilted] {G : PhaseGroup}
    {B : A.Bundle} {T : Kernel A G} {w : ℝ} (hB : B.Neutral) :
    Pricing B T w where
  zero t h := by rw [AC.Bundle.callOn_tens_top _ hB, h, mul_zero]
  upper hk Y c p s := by
    have d := (T.tape w).closed_D
    have e := B.closed_D
    have f := (T.tape w ⊗ᵦ B).closed_D
    have t := ((T.tape w).tilted B).penalize 0 (.one p Y)
    rw [Degree.penalize_zero, Rect.penalty_zero_left] at t
    have v := t.cellConv d (e.penalize _) (f.penalize _)
    exact pressure_bound d e f _ v hk ((T.tape w).good_tens B hk B.good_top) c s

public theorem gammaTheory [CoreAPI] [KernelCrossAPI] [UPRelax]
    [Kernel.FocusAPI] [Kernel.GainAPI] : GammaTheory where
  sections hX := by
    refine of_system hX ?_ fun _ => system hX
    intro _ z T hT w hw M hm
    refine upper hT hw hX (pricing hX.neutral) fun _ hb =>
      (hT.focus_gain z hw hm hb).mono fun F h Y hy hle => h _ hX.neutral Y hy ?_
    exact hle.trans_eq (AC.Bundle.up_tens_top ..)

end OAI.NumberTheory.BSD.C08.Sections
