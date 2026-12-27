module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Contest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Furnace.Furnace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Gate.Gate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Deficit.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric

/-!
# Blending deficit estimates

Application of Furnace with terminal deficit laws.

Fix a level of the spectator signal. On tape sections, divide the
deficit by the tape width and take an ultralimit to obtain `levy`.
Its Lovász energy on bands of a safe flag is `heat`. Integrating
`heat` over the spectator thresholds gives the action `hearth`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Terminal.Contest
open Furnace Deficit
open BSD.SharedCat BSD.P2 BSD.P2.H
open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory

open MeasureTheory

-- Internal lemmas; often use more context (e.g. neutrality) than necessary.

variable {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
  (C : Contest V M ι) (T : Tape A)

/-! ### Per-width deficit tariff

The quantities are defined for any target cut in the spectator.
For bounds we take it equal to a threshold of `Y`.
-/

abbrev pre (X) (i) := (C.U i).before X
abbrev zone (a) := Eligible (C.pre (T.obj a))
abbrev flatRate (y : Cut M) (a) := δ C.e (C.pre (T.obj a)) y

/-- Deficit of the sections, per unit width in the large width limit. -/
abbrev levy (y : Cut M) := price (fun a => T.Γ a) (C.flatRate T y)

/-- Lovász energy of that levy on bands of a score. -/
abbrev heat (f : SimpleScore (Cut V)) (y : Cut M) :=
  energy f (C.levy T y) C.ε

/-- Aggregate across thresholds. -/
def hearth (f : SimpleScore (Cut V)) :=
  ∫ z in Set.Ioc 0 C.cap, C.heat T f (C.Y.level z)

lemma integrable_heat (f : SimpleScore (Cut V)) :
    IntegrableOn (fun z => C.heat T f (C.Y.level z)) (Set.Ioc 0 C.cap) :=
  integrable_Ioc _ _ _ _

variable [Neutral M]

lemma rateLaws (z) : Deficit.Laws C.e (C.Y.level z) :=
  laws _ C.mass_M (C.rational z)

variable [Neutral V] [Shifts A] [H.Good A] [T.Good] (K : Level)

lemma radial {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    (C : Contest V M ι) (T : Tape A)
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] [T.Good]
    (z) :
    Radial (C.zone T) C.e.θ (C.flatRate T (C.Y.level z)) where
  theta := C.e.θ_pos.le
  tariff _ := {
    nonneg := (C.rateLaws z).nonneg
    self := (C.rateLaws z).self
    submod := (C.rateLaws z).submod
    lip := (C.rateLaws z).lip
  }
  inf _ := Eligible.inf
  valid _ _ _ _ _ hx := Eligible.push hx (fun i => (C.U i).hom_before _)
  push r {a b} h _ _ hxy := by
    have := T.mono_radix r h
    have : Mono (T.radix r a b ▷ V) := (tensorRight V).map_mono _
    exact (C.rateLaws z).push _ (fun i => (C.U i).hom_before _) hxy

lemma closed {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    (C : Contest V M ι) (T : Tape A)
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] [T.Good] (K : Level) :
    SimpleScore.ClosedPred (C.Flats T K) where
  bot := ⟨rational_bot _, T.core_bot K, fun _ => Gate.preserves_bot _⟩
  top := ⟨rational_top _, T.core_top K, fun _ => Gate.preserves_top _⟩
  inf hx hy := ⟨hx.rational.inf hy.rational, hx.core.inf hy.core,
    fun i => (hx.preserves i).inf (hy.preserves i)⟩
  sup hx hy := ⟨hx.rational.sup hy.rational, hx.core.sup hy.core,
    fun i => (hx.preserves i).sup (hy.preserves i)⟩

lemma zone_Γ (a) {x} (hx : C.Flats T K x) : C.zone T a (T.Γ a x) :=
  ⟨hx.core.clear_Γ _, fun i => (hx.preserves i).Γ hx.core a⟩

lemma long : Long (C.Flats T K) (C.zone T) (fun a => T.Γ a) where
  inf := (C.closed T K).inf
  sup := (C.closed T K).sup
  meet a _ _ hx hy := hx.core.Γ_inf hy.core a
  admitted := C.zone_Γ T K
  join a _ _ hx hy := Eligible.sup (C.zone_Γ T K a hx) (C.zone_Γ T K a hy)
  limit hx := by
    simp only [hx.core.size_Γ]
    exact slope_horizon hx.rational.lim_Hcut

lemma tariff (z) :
    Tariff (C.Flats T K) C.e.θ (C.levy T (C.Y.level z)) :=
  (C.long T K).tariff (C.radial T z).tariff

include K in
lemma vanish (z) :
    C.levy T (C.Y.level z) ⊥ ⊥ = 0 ∧ C.levy T (C.Y.level z) ⊤ ⊤ = 0 :=
  ⟨(C.tariff T K z).self (C.closed T K).bot, (C.tariff T K z).self (C.closed T K).top⟩

/-! ### Convexity and continuity -/

lemma const_area {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    (C : Contest V M ι)
    [Neutral M] [Neutral V] [Shifts A] [H.Good A]
    (r : ℝ) :
    (∫ _ in Set.Ioc 0 C.cap, r) = C.cap * r := by
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left C.cap_nonneg, smul_eq_mul]

lemma unit_segment {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    (C : Contest V M ι)
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] :
    size (⊤ : Cut V) = 1 := (size_top _).trans C.mass_V

variable {f g : SimpleScore (Cut V)}

lemma edges {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    (C : Contest V M ι) (T : Tape A)
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] [T.Good] (K : Level)
    {f : SimpleScore (Cut V)}
    (hf : C.Safe T K f) (x) :
    Band (C.Flats T K) (f.level (x+C.ε)) (f.level x) :=
  ⟨hf _, hf _, f.antitone (le_add_of_nonneg_right C.ε_pos.le)⟩

lemma lip (hf : C.Safe T K f) (hg : C.Safe T K g) :
    C.hearth T g ≤ C.hearth T f + 2*C.e.θ*C.cap*f.d₁ g := by
  rw [show 2*C.e.θ*C.cap*f.d₁ g = C.cap * (2*C.e.θ*g.d₁ f) by rw [f.d₁_comm]; ring,
    ← C.const_area, ← sub_le_iff_le_add', hearth, hearth,
    ← integral_sub (C.integrable_heat T g) (C.integrable_heat T f)]
  exact integral_mono ((C.integrable_heat T g).sub (C.integrable_heat T f))
    (integrable_const _) fun z => energy_lip g f _ _ _ fun x =>
      (C.tariff T K z).lip (C.edges T K hg x) (C.edges T K hf x)

lemma blend (hf : C.Safe T K f) (hg : C.Safe T K g) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    C.hearth T (f.scale a + g.scale b) ≤ a*C.hearth T f + b*C.hearth T g := by
  have ia := (C.integrable_heat T f).const_mul a
  have ib := (C.integrable_heat T g).const_mul b
  unfold hearth
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ia ib]
  refine integral_mono (C.integrable_heat T _) (ia.add ib) fun z =>
    energy_blend C.ε_pos.le (C.closed T K) _ ?_ hf hg ha hb hab
  exact fun _ _ _ _ i j k l a b => (C.tariff T K z).submod ⟨i,j,a⟩ ⟨k,l,b⟩

/-! ### Lower bound by commutator displacement -/

lemma reaches {π σ} (h : C.Challenge π σ) (hf : C.Safe T K f) (hπ : π.Fixes f) :
    C.ε * C.value σ ≤ C.hearth T f := by
  rw [C.value_integral, ← integral_const_mul]
  refine integral_mono ((C.integrable_value σ).integrableOn.const_mul C.ε)
    (C.integrable_heat T f) fun z => ?_
  let y := C.Y.level z
  let r := C.e.θ/4 * dist y (pushCut σ.hom y) + cutDeg y
  let φ (x : Cut V) := r * size x
  change C.ε * r ≤ _
  rw [show r = φ ⊤ - φ ⊥ by unfold φ; rw [C.unit_segment, size_bot]; ring]
  refine energy_lower f (C.levy T y) C.ε φ (C.vanish T K z).1 (C.vanish T K z).2 fun x => ?_
  unfold φ
  rw [← mul_sub]
  have b := C.edges T K hf x
  exact (C.long T K).lower (C.radial T z).tariff b r fun a =>
    (C.rateLaws z).lower ((h z).before (T.obj a)) ((C.long T K).band a b)
      ((hπ _).Γ b.1.core a) ((hπ _).Γ b.2.1.core a)

/-! ### Rays

Bounding the levy from above at just one width, by extending
each of two lanes as rays from the base of an active band.
-/

variable {C T K} {D : Series T V} {p : Nat.Primes}
  (rules : D.Rules K p C.ε) (ad : ∀ i, D.Admits (C.U i))

lemma ray {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    {C : Contest V M ι} {T : Tape A}
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] [T.Good] {K : Level}
    {D : Series T V} {p : Nat.Primes} (rules : D.Rules K p C.ε)
    {s t} (hs : 0 ≤ s) (ht : t ≤ s) :
    Ray p (D.z*s) (size (D.L t)) (D.toll (D.L t)) (D.E t) where
  size_eq h := rules.size_E ((mul_le_mul_of_nonneg_left ht rules.z_pos.le).trans h)
    ((mul_nonneg rules.z_pos.le hs).trans h)
  pull h _ _ ha hc := rules.pull_E h ((mul_nonneg rules.z_pos.le hs).trans ha) hc t

include rules ad

omit rules ad in
lemma lane_band {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    {C : Contest V M ι} {T : Tape A}
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] [T.Good] {K : Level}
    {D : Series T V} {p : Nat.Primes} (rules : D.Rules K p C.ε)
    (ad : ∀ i, D.Admits (C.U i))
    (s a) : Band (C.zone T a) (D.E (s-C.ε) a) (D.E s a) :=
  ⟨⟨rules.clear_E _ a, fun i => (ad i).preserves_E _ _⟩,
   ⟨rules.clear_E _ a, fun i => (ad i).preserves_E _ _⟩,
   rules.mono_E (sub_le_self _ C.ε_pos.le) a⟩

omit rules ad in
lemma interval_band {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    {C : Contest V M ι} {T : Tape A}
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] [T.Good] {K : Level}
    {D : Series T V} {p : Nat.Primes} (rules : D.Rules K p C.ε)
    (ad : ∀ i, D.Admits (C.U i))
    (s) : Band (C.Flats T K) (D.L (s-C.ε)) (D.L s) :=
  ⟨C.safe_of_series rules ad _, C.safe_of_series rules ad _,
    D.mono_L (sub_le_self _ C.ε_pos.le)⟩

lemma test (z) {s} (h : D.Active C.ε s) {μ} (hμ : 0 < μ) :
    let a := D.z*s+μ
    μ * C.levy T (C.Y.level z) (D.L (s-C.ε)) (D.L s) ≤
      C.flatRate T (C.Y.level z) a (D.E (s-C.ε) a) (D.E s a) :=
  have hs := rules.active_nonneg C.ε_pos.le h
  (C.radial T z).test (C.long T K) (interval_band rules ad s)
    (mul_nonneg rules.z_pos.le hs)
    (ray rules hs (sub_le_self _ C.ε_pos.le))
    (ray rules hs le_rfl)
    (lane_band rules ad s)
    (rules.le_Γ _) (rules.le_Γ _) _ hμ

/-! ### Landing and potential -/

omit rules ad

variable {B S : A.C} [Bundle B] {t r err : ℝ}
  {j : B ⟶ S ⊗ V} {dest : Cut V → Cut B}
  (hl : D.Landed C.ε t r err j dest)
  {W : ι → Gate B M} (hw : ∀ i, Gate.Hom j (W i) (C.pre S i))

abbrev ratio (J : Cut (B ⊗ M)) := size J / mass B

lemma ratio_le_one {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    {C : Contest V M ι}
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] {B : A.C} [Bundle B]
    (J : Cut (B ⊗ M)) (h : 0 < mass B) : ratio J ≤ 1 := by
  refine (div_le_one h).mpr ?_
  have a : size J ≤ mass (B ⊗ M) := size_le_len J
  rwa [mass_tensor, C.mass_M, mul_one] at a

lemma spectator_le_one {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    {C : Contest V M ι}
    [Neutral M] [Neutral V] [Shifts A] [H.Good A]
    (y : Cut M) : size y ≤ 1 := (size_le_len y).trans C.mass_M.le

variable (C D t r dest W) in
/-- Potential for the band estimate at a fixed threshold. A bulk rank
term controlling the size of lane increments; plus payoff against the
mask; minus the vertical credit recaptured as depth. -/
def bank (y : Cut M) (J : Cut (B ⊗ M)) (x : Cut V) :=
  C.e.θ * (1 - size y) * (mass B + 2*C.ε*D.z) * size x +
    against C.e W y J (dest x) -
    mass B * (1 - ratio J) * D.credit t r x

include rules hl

omit rules hl in
lemma range {A : Arith} {V M : A.C} {ι : Type} [Fintype ι]
    {C : Contest V M ι} {T : Tape A}
    [Neutral M] [Neutral V] [Shifts A] [H.Good A] [T.Good] {K : Level}
    {D : Series T V} {p : Nat.Primes} (rules : D.Rules K p C.ε)
    {B S : A.C} [Bundle B] {t r err : ℝ} {j : B ⟶ S ⊗ V} {dest : Cut V → Cut B}
    (hl : D.Landed C.ε t r err j dest) {W : ι → Gate B M}
    (z) (J : Cut (B ⊗ M)) :
    C.bank D t r dest W (C.Y.level z) J ⊤ - C.bank D t r dest W (C.Y.level z) J ⊥ ≤
      C.e.cutFee W (C.Y.level z) J + (err*mass B + 2*C.ε*D.z*C.e.θ) := by
  unfold bank against
  rw [hl.dest_bot, hl.dest_top C.mass_V, C.unit_segment, size_bot,
    rules.credit_bot, tensorCut_top_top, bot_tensorCut, top_inf_eq, bot_inf_eq,
    (C.rateLaws z).payoff_top, sub_self, C.e.cutFee_eq W C.mass_M]
  have d := mul_le_mul_of_nonneg_left hl.degree
    (sub_nonneg.mpr (C.ratio_le_one J hl.mass_pos))
  have e := mul_nonneg
    (div_nonneg (size_nonneg J) hl.mass_pos.le) (mul_nonneg hl.err_nonneg hl.mass_pos.le)
  have bulk : 0 ≤ 2*C.ε*D.z*C.e.θ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) C.ε_pos.le) rules.z_pos.le) C.e.θ_pos.le
  unfold payoff
  unfold ratio at *
  linear_combination d + e + mul_nonneg bulk (size_nonneg (C.Y.level z))

include ad hw

lemma charge (z) {J : Cut (B ⊗ M)} (hr : Rational J)
    (hi : ∀ s, size (dest (D.L s) ⊗ₖ ⊤ ⊓ J) = ratio J * size (dest (D.L s))) (s) :
    mass B * C.levy T (C.Y.level z) (D.L (s-C.ε)) (D.L s) ≤
      C.bank D t r dest W (C.Y.level z) J (D.L s) -
      C.bank D t r dest W (C.Y.level z) J (D.L (s-C.ε)) := by
  by_cases h : D.L s = D.L (s-C.ε)
  · rw [h, (C.tariff T K z).self (interval_band rules ad s).1, mul_zero, sub_self]
  -- A nonempty band. Test the width, then transfer to mask payoff.
  obtain ⟨f,d,recoup,on',into,land⟩ := hl.launch h
  have := hl.mono
  apply (test rules ad z h hl.mass_pos).trans
  apply ((C.rateLaws z).transfer (C.pre S) (f ▷ V) j d
    (fun i => (C.U i).hom_before _) hw
    (lane_band rules ad s _) (hl.rational_dest _) (hl.rational_dest _)
    (hl.mono_dest (sub_le_self _ C.ε_pos.le)) on' into land hr (hi _) (hi _)).trans
  -- Lane increment ≤ bulk allowance; depth recaptures credit.
  rw [hl.size_dest, hl.size_dest]
  have bulk := mul_le_mul_of_nonneg_left (rules.size_gap C.ε_pos.le hl.mass_pos.le s)
    (mul_nonneg C.e.θ_pos.le (sub_nonneg.mpr (C.spectator_le_one (C.Y.level z))))
  have cost := mul_le_mul_of_nonneg_left (rules.credit_gap C.ε_pos.le hl.t_pos recoup)
    (mul_nonneg hl.mass_pos.le (sub_nonneg.mpr (C.ratio_le_one J hl.mass_pos)))
  unfold bank
  linear_combination bulk + cost

lemma heat_cap (z) {J : Cut (B ⊗ M)} (hr : Rational J)
    (hi : ∀ s, size (dest (D.L s) ⊗ₖ ⊤ ⊓ J) = ratio J * size (dest (D.L s))) :
    mass B * C.heat T D.flag (C.Y.level z) ≤
      C.ε * (C.e.cutFee W (C.Y.level z) J + (err*mass B + 2*C.ε*D.z*C.e.θ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (range rules hl z J) C.ε_pos.le)
  refine energy_upper _ _ _ _ _ (C.vanish T K z).1 (C.vanish T K z).2 fun x => ?_
  rw [← D.L_neg_eq x, ← D.L_neg_eq (x+C.ε), show -(x+C.ε) = -x-C.ε by ring]
  exact charge rules ad hl hw z hr hi _

lemma budget {J : SimpleScore (Cut (B ⊗ M))} (hr : J.Rational)
    (hb : 0 ≤ J) (ht : J ≤ SimpleScore.const C.cap)
    (hi : ∀ s x, size (dest (D.L s) ⊗ₖ ⊤ ⊓ J.level x) =
      size (dest (D.L s)) * (size (J.level x) / mass B)) :
    mass B * C.hearth T D.flag ≤
      C.ε * (C.e.fee W C.Y J + C.cap*(err*mass B + 2*C.ε*D.z*C.e.θ)) := by
  rw [hearth, C.e.fee_integral_Ioc W C.lower C.upper hb ht,
    ← integral_const_mul, ← C.const_area,
    ← integral_add (C.e.integrable_fee ..).integrableOn (integrable_const _),
    ← integral_const_mul]
  exact integral_mono ((C.integrable_heat T D.flag).const_mul _)
    (((C.e.integrable_fee ..).integrableOn.add (integrable_const _)).const_mul _)
    fun z => heat_cap rules ad hl hw z (hr z) (fun s => (hi s z).trans (mul_comm ..))

end BSD.FullSha.Terminal.Contest

namespace BSD.FullSha.Terminal.Contest
open BSD.P2 BSD.P2.H

public theorem hearth_sound {A : Arith} [Shifts A] [H.Good A] {V M : A.C}
    [Neutral V] [Neutral M] {ι : Type} [Fintype ι]
    (C : Contest V M ι) (T : Tape A) [T.Good] (K : Level) :
    C.Sound T K := by
  refine ⟨C.hearth T, ?_⟩
  exact {
    closed := C.closed T K
    lip := C.lip T K
    convex := fun hx hy => C.blend T K hx hy
    lower := C.reaches T K
    upper := by
      intro p D rules ad B S _ _ t r err j dest hl W hw J hr hb ht hi
      exact budget rules ad hl hw hr hb ht hi
  }

end BSD.FullSha.Terminal.Contest

end OAI.NumberTheory.BirchSwinnertonDyer
