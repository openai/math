module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi.HalfOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Finite left quantization and leaders

Principal-symbol calculus *on priced packets* in the semiclassical
regime (for D1, especially D1.4 of [V]). Symbols may have frequency
support slowly drifting with N. Core idea: if two operator formulas
got by composing elementary operations have the same symbol, their
difference gains ε in the estimates on any packet with spacetime
frequency ≲ ε⁻¹. To add an elementary operation, it suffices to have:

* stability for the priced packets, no loss;
* plane-wave formula.

E.g., this admits a spatial left symbol acting slicewise.

We use *leaders* to reason inductively about such compositions.
Elementary operations like ε∂ take leaders to leaders, transforming
the symbol in a simple way. Leaders are relative to a *screen*
(ensemble of reference packets with a common low-pass cutoff);
the symbol comparison is an equality test at ordinary frequencies,
not an operator comparison. In this file `p` is the frequency
exponent for `ε⁻¹`.

See `Principal.comp` (composition on packets), `Leads`,
`screen_exists`. Stability here uses client price
at band `[0,p]`. Price at `[p,p]` will be recovered separately when needed.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi

set_option autoImplicit false

open scoped Dominance

open Torus hiding Slow
open Gauge Filter Topology Stat
open scoped Accelerate FastAdditive
local notation "ν" => (N.val)
set_option synthInstance.maxSize 512 -- Pi normed spaces

variable [Run]

section
open scoped Sat.Tactic

/-! ### Expense notation -/

abbrev Soft {E : Type} [SeminormedAddCommGroup E] (x : ℋ E) := N.g.Dom x (1 : ℋ ℝ)

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symbol estimate: expense `e`, at one point. -/
abbrev Breeze (x : ℋ P) (e : ℝ) (f : ℋ (P → E)) :=
  N.g.Sym ⊤ f x 1 (ν ^ e)

abbrev Calm (e : ℝ) (f : ℋ (P → E)) :=
  ∀ x : ℋ P, Breeze x e f

lemma breeze_zero (x : ℋ P) (f : ℋ (P → E)) :
    Breeze x 0 f ↔ N.g.Sym ⊤ f x 1 1 := by simp [Breeze]

end

/-! ### A saturation device -/

/-- If any radius of positive exponent suffices, some soft radius suffices. -/
lemma soft_choice (p : (ℋ ℝ) → Prop) (hs : Sat p)
    (h : ∀ a : ℝ, 0 < a → p (ν ^ a)) :
    ∃ R : ℋ ℝ, Ev (1 ≤ R) ∧ Soft R ∧ p R := by
  obtain ⟨R, hb, hr, hp⟩ := hs.large_unit N h
  exact ⟨R, hr, Scale.Bd.zero_iff.mp hb, hp⟩

/-! ### Base truncation -/

variable {d : ℕ}

omit [Run] in
lemma grid_mem (k : Z d) (R : ℝ) : k ∈ grid R ↔ ‖lat k‖ ≤ R := by simp [grid]

omit [Run] in
lemma grid_card {R : ℋ ℝ} (h : Ev (0 ≤ R)) :
    Ev (((grid (d := d) R).card : ℝ) ≤ (2*R+1)^d) := by
  evt [h]
  apply card_lat h 0
  simp [grid_mem]

lemma grid_card_dom {R : ℋ ℝ} (h : Ev (0 ≤ R)) :
    N.g.Dom (Nat.cast (R := ℝ) (grid (d := d) R).card) ((2*R+1)^d) := by
  have hn : Ev (0 ≤ ((grid (d := d) R).card : ℝ)) := by evt []; positivity
  dominance only [hn, grid_card h (d := d)]

lemma grid_card_modt {R : ℋ ℝ} (h : Ev (0 ≤ R)) (hr : N.Modt R) :
    N.Modt (Nat.cast (R := ℝ) (grid (d := d) R).card) := by
  dominance only [hr, grid_card_dom h (d := d)]

lemma grid_small {R : ℋ ℝ} (h : Ev (1 ≤ R)) (hr : Soft R) :
    N.Bd 0 (fun [Cur] => ((grid (d := d) R).card : ℝ)) := by
  unfold Soft at hr
  dominance only [hr, grid_card_dom (h.mono (zero_le_one.trans ·)) (d := d)]

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]

def pitch (a : X d × P → ℂ) (k : Z d) (y : P) := fc (fun x => a (x, y)) k

def part (a : X d × P → ℂ) (k : Z d) (z : X d × P) :=
  wave (lat k) z.1 * pitch a k z.2

def scraps (a : X d × P → ℂ) (R : ℝ) (z : X d × P) :=
  a z - ∑ k ∈ grid R, part a k z

def Repeats {E : Type} (a : X d × P → E) :=
  ∀ y, Per (fun x => a (x, y))

lemma fixed_fits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type} [Axes E κ]
    (L : P →L[ℝ] E) (x : ℋ P) :
    N.g.Fits ⊤ L x 1 1 := by
  apply Fits.of_linear
  intro i j
  exact Dom.const _

variable [Fintype ι] {a : ℋ (X d × P → ℂ)} {e : ℝ}

private lemma swap_est (ha : Calm e a) (p : ℋ P) (x : ℋ (X d)) :
    N.g.Sym ⊤ (a ∘ Prod.swap) (p, x) (Sum.elim 1 (fun _ => 1)) (ν ^ e)
      (⊤ : Mask ι).left := by
  have ht : N.g.Sym ⊤ (a ∘ Prod.swap) (p, x) 1 (ν ^ e) :=
    (ha (x, p)).comp (f := Prod.swap) (x := (p, x))
      (fixed_fits (ContinuousLinearEquiv.prodComm ℝ P (X d)).toContinuousLinearMap (p, x))
  refine (ht.mask le_top).cost ?_
  rintro (_|_) <;> exact Dom.refl

/-- Cut to soft base frequencies with remainder at desired expense `c`. -/
lemma truncation (hp : Ev (Repeats a)) (ha : Calm e a) (c : ℝ) :
    ∃ R : ℋ ℝ, Ev (1 ≤ R) ∧ Soft R ∧ Calm c (scraps a R) := by
  refine soft_choice (fun R => Calm c (scraps a R)) (by sati) ?_
  intro b hb z
  obtain ⟨n, hn⟩ := exists_nat_gt ((e-c)/b)
  have hs := sym_partial_series (f := a ∘ Prod.swap) 1 (Ev.all le_rfl)
    (hp.mono fun h => Eventually.of_forall h)
    (swap_est ha z.2) (grid (ν^b)) (N := ν^b) (by dominance only)
    (by evt []; simp [grid_mem, norm_lat]) z.1 n
  have ht : Breeze (z.2, z.1) c (scraps a (ν^b) ∘ Prod.swap) := by
    simp only [Function.comp_apply, Prod.swap_prod_mk, one_pow, mul_one, Mask.top_via] at hs
    refine (hs.mono (by dominance only [(div_lt_iff₀ hb).mp hn])).cost ?_
    rintro (_|_) <;> exact Dom.refl
  exact ht.comp (f := Prod.swap) (x := z)
    (fixed_fits (ContinuousLinearEquiv.prodComm ℝ (X d) P).toContinuousLinearMap z)

lemma pitch_calm (hp : Ev (Repeats a)) (ha : Calm e a) (k : ℋ (Z d)) :
    Calm e (pitch a k) := by
  intro y
  have h := sym_param_fc (f := a ∘ Prod.swap) 1 (Ev.all fun _ => zero_lt_one)
    (hp.mono fun h => Eventually.of_forall h)
    (swap_est ha y) k 0
  simp only [pow_zero, inv_one, mul_one] at h
  exact h

end

/-! ### Symbols -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℋ (Stage → E)} {e e' : ℝ}

/-- Periodic symbols with expense `e` estimates at all soft frequencies. -/
structure Slow (e : ℝ) (a : ℋ (Stage → E)) : Prop where
  per : Ev (Repeats a)
  jet (z : ℋ Stage) (hz : Soft z.2) : Breeze z e a

namespace Slow

lemma zero : Slow e (fun _ => (0 : E)) :=
  ⟨Ev.all fun _ _ _ => rfl, fun _ _ => Sym.zero⟩

lemma fixed (x : E) : Slow 0 (fun _ => x) :=
  ⟨Ev.all fun _ _ _ => rfl, fun _ _ => (breeze_zero _ _).mpr (Sym.fixed x)⟩

lemma unit (ha : Slow 0 a) (z : ℋ Stage) (hz : Soft z.2) :
    N.g.Sym ⊤ a z 1 1 := (breeze_zero _ _).mp (ha.jet z hz)

lemma neg (ha : Slow e a) : Slow e (fun z => -a z) :=
  ⟨ha.per.mono fun h y x k => congrArg Neg.neg (h y x k),
    fun z hz => (ha.jet z hz).neg⟩

lemma add (ha : Slow e a) (hb : Slow e b) :
    Slow e (fun z => a z + b z) :=
  ⟨(ha.per.and hb.per).mono fun h y x k => congrArg₂ _ (h.1 y x k) (h.2 y x k),
    fun z hz => (ha.jet z hz).add (hb.jet z hz)⟩

lemma congr (ha : Slow e a) (he : Ev (a = b)) :
    Slow e b :=
  ⟨(ha.per.and he).mono fun h => h.2 ▸ h.1,
    fun z hz => (ha.jet z hz).congr (he.mono fun h => h.symm.eventuallyEq)⟩

lemma sub (ha : Slow e a) (hb : Slow e b) :
    Slow e (fun z => a z - b z) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : Slow e a) (L : E →L[ℝ] F) :
    Slow e (fun z => L (a z)) :=
  ⟨ha.per.mono fun h y x k => congrArg L (h y x k),
    fun z hz => (ha.jet z hz).clm L⟩

lemma smul [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {c : ℋ (Stage → ℂ)} (hc : Slow e c) (ha : Slow e' a) {t : ℝ} (h : e+e' ≤ t) :
    Slow t (fun z => c z • a z) :=
  ⟨(hc.per.and ha.per).mono fun h y x k => congrArg₂ _ (h.1 y x k) (h.2 y x k),
    fun z hz => ((hc.jet z hz).smul (ha.jet z hz)).mono (by dominance only [h])⟩

lemma snd : Slow 0 (Prod.snd (α := X 4) (β := X 4)) := by
  refine ⟨Ev.all fun _ _ _ => rfl, fun z hz => (breeze_zero _ _).mpr ?_⟩
  have hd : N.g.Drift ⊤ Prod.snd z 1 1 := by
    refine Drift.of_linear (.snd ℝ (X 4) (X 4)) fun i => ?_
    simp only [Pi.one_apply, mul_one]
    exact Dom.const _
  exact hd.sym hz

end Slow

end

/-- Quantization on mode set `W` doesn't miss any modes. -/
def Open {E : Type} [Zero E] (ε : ℝ) (W : Finset (Z 4)) (a : Stage → E) : Prop :=
  ∀ k, k ∉ W → ∀ x, a (x, ε • lat k) = 0

/-- Soft frequency support, no missed modes. -/
structure Wrapped {E : Type} [Zero E] (ε : ℋ ℝ) (W : ℋ (Finset (Z 4)))
    (a : ℋ (Stage → E)) : Prop where
  cover : Ev (Open ε W a)
  supp : ∃ r : ℋ ℝ, Soft r ∧ Ev (∀ y : X 4, r < ‖y‖ → ∀ x, a (x, y) = 0)

omit [Run] in
lemma open_grid {E : Type} [Zero E] {ε r : ℝ} {a : Stage → E}
    (he : 0 < ε) (h : ∀ y, r < ‖y‖ → ∀ x, a (x, y) = 0) :
    Open ε (grid (r / ε)) a := by
  intro k hk
  apply h
  rw [grid_mem, le_div_iff₀' he, not_le] at hk
  simpa [norm_smul, abs_of_pos he] using hk

lemma wrapped_grid {E : Type} [Zero E] {ε r : ℋ ℝ} {a : ℋ (Stage → E)}
    (he : Ev (0 < ε)) (hr : Soft r) (h : Ev (∀ y, r < ‖y‖ → ∀ x, a (x, y) = 0)) :
    Wrapped ε (grid (r / ε)) a :=
  ⟨(he.and h).mono (fun h => open_grid h.1 h.2), r, hr, h⟩

namespace Wrapped
variable {E F : Type} [Zero E] [Zero F] {ε : ℋ ℝ} {W : ℋ (Finset (Z 4))}
  {a : ℋ (Stage → E)} {b : ℋ (Stage → F)}

lemma mono (ha : Wrapped ε W a)
    (hs : Ev (∀ y, (∀ x, a (x, y) = 0) → ∀ x, b (x, y) = 0)) :
    Wrapped ε W b := by
  obtain ⟨r, hr, h⟩ := ha.supp
  refine ⟨?_, r, hr, ?_⟩
  · evt [ha.cover, hs] with hh hs
    exact fun k hk => hs _ (hh k hk)
  · evt [h, hs]
    exact fun y hy => hs _ (h y hy)

lemma quiet (ha : Wrapped ε W a) {z : ℋ Stage} (hz : ¬Soft z.2) :
    Ev (a =ᶠ[𝓝 z] fun _ => 0) := by
  obtain ⟨r, hr, h⟩ := ha.supp
  unfold Soft at hz hr
  have ht : Ev (r < ‖z.2‖) := by dominance only [hr, hz]
  evt [h, ht]
  exact (continuous_snd.norm.continuousAt.eventually (lt_mem_nhds ht)).mono
    fun x hx => h _ hx _

end Wrapped

variable {ε : ℋ ℝ} {W : ℋ (Finset (Z 4))}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℋ (Stage → E)} {e : ℝ}

lemma Slow.calm (ha : Slow e a) (hw : Wrapped ε W a) : Calm e a := by
  intro z
  by_cases hz : Soft z.2
  · exact ha.jet z hz
  · exact Sym.zero.congr (hw.quiet hz)

end

/-! ### Pricing setup -/

/-- Parameters and labels for price estimates. -/
structure Studio where
  P : ℋ Type
  A : ℋ Type
  B : ℋ Type
  [labels : ∀ [Cur], Fintype A]
  [labels' : ∀ [Cur], Fintype B]
  [live : ∀ [Cur], Nonempty P]
  [left : ∀ [Cur], Nonempty A]
  [right : ∀ [Cur], Nonempty B]
  few : Few N A
  few' : Few N B

attribute [instance] Studio.labels Studio.labels' Studio.live Studio.left Studio.right

abbrev Studio.Fields (s : Studio) (E : Type) [Cur] := s.P → s.A → s.B → X 4 → E

variable {s : Studio} {m : Mode} {e b d : ℝ}

lemma fixed_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
    {f : ι → ℋ (s.Fields E)} (hf : ∀ i, PriceT N b d m e (f i)) :
    PriceT N b d m e (fun p i j x => ∑ l, f l p i j x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => PriceT.add) PriceT.zero (fun i _ => hf i)

lemma via_dual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {f : ℋ (s.Fields E)}
    (hf : ∀ L : E →L[ℂ] ℂ, PriceT N b d m e (fun p i j x => L (f p i j x))) :
    PriceT N b d m e f := by
  have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let g := Module.finBasis ℂ E
  have h := fixed_sum (s := s) fun i =>
    (hf (g.coord i).toContinuousLinearMap).clm
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (g i)).restrictScalars ℝ)
  apply h.congr
  evt []
  funext p i j x
  exact g.sum_repr (f p i j x)

/-! ### Finite quantization -/

section
omit [Run]

def plane (k : Z 4) (c : ℂ) (x : X 4) := wave (lat k) x * c

lemma note_eq (k : Z 4) {f : X 4 → ℂ} (hf : Continuous f) :
    note k f = fc f k :=
  Hamel.integral_eq (integrable_wave_mul (integrable_μ hf) _)

lemma note_plane (k j : Z 4) (c : ℂ) :
    note j (plane k c) = if k = j then c else 0 := by
  rw [show plane k c = c • wave (lat k) by funext; exact mul_comm ..,
    note_eq _ (show Continuous (c • wave (lat k)) from
      (continuous_wave continuous_const continuous_id').const_smul _)]
  change fc (fun x => c • wave (lat k) x) j = _
  rw [fc_smul, fc_wave]
  by_cases h : k = j
  · simp [h]
  · simp [h, Ne.symm h]

variable {ε : ℝ} {W : Finset (Z 4)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {a : Stage → E}

lemma op_apply (f : X 4 → ℂ) (x : X 4) :
    op ε W a f x = ∑ k ∈ W, plane k (note k f) x • a (x, ε • lat k) := rfl

lemma op_plane (h : Open ε W a) (k : Z 4) (c : ℂ) (x : X 4) :
    op ε W a (plane k c) x = plane k c x • a (x, ε • lat k) := by
  simp only [op_apply, note_plane, plane, mul_ite, mul_zero, ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq, ite_eq_left_iff]
  intro hk
  simp [h k hk]

end

/-! Compare to the standard PDO. -/

private lemma has3 {f : ℋ (X 4 → ℂ)} (hf : N.RegT f) : Ev ((tor 4).Has 3 (fc f)) := by
  obtain ⟨b, hb⟩ := hf.cBd 3
  evt [hb, hf.per] with hb hp
  simpa using (CBdD.of_fc hp hb).has

private abbrev std : PDO.Plan 4 := (DSS.standard N.g).plan

def compress (ε : ℝ) (z : Stage) : Stage := (z.1, ε • z.2)

private lemma compress_fits {z : ℋ Stage} (he : Soft ε) (hz : Soft (ε • z.2)) :
    N.g.Fits ⊤ (compress ε) z (std.cap z.2) 1 := by
  have hb := Ev.all (p := fun [Cur] => br z.2 ≤ _) (br_le_norm _)
  have hn := Ev.all (p := fun [Cur] => 0 < br z.2) (br_pos _)
  unfold Soft at he hz
  have ht : N.g.Dom ε (br z.2 ^ (-1:ℝ)) := by dominance only [hb, hn, he, hz]
  let L : ℋ (Stage →L[ℝ] Stage) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (ε • ContinuousLinearMap.snd ℝ _ _)
  refine Drift.fits_one (Drift.of_linear L ?_)
  rintro (i|i)
  · change N.g.Dom (compress ε (axis Stage (Sum.inl i))) (1 * br z.2 ^ (0:ℝ))
    simpa [compress] using! (Dom.const (G := N.g) (axis Stage (Sum.inl i)))
  · change N.g.Dom (compress ε (axis Stage (Sum.inr i))) (1 * br z.2 ^ (-1:ℝ))
    simpa [compress] using! ht.smul (Dom.const (axis Stage (Sum.inr i)))

private lemma std_spec {a : ℋ (Stage → ℂ)}
    (he : Soft ε) (ha : Slow e a) (hw : Wrapped ε W a) :
    std.S 0 (ν ^ e) (a ∘ compress ε) where
  per := ha.per.mono fun h y => h (ε • y)
  jet z := by
    simp only [Real.rpow_zero, mul_one]
    by_cases hz : Soft (compress ε z).2
    · exact (ha.jet _ hz).comp (compress_fits he hz)
    refine Sym.zero.congr ?_
    evt [hw.quiet hz] with h
    exact (continuous_fst.prodMk (continuous_snd.const_smul ε)).continuousAt.eventually h

private lemma op_fc {a : ℋ (Stage → ℂ)}
    (he : Soft ε) (ha : Slow e a) (hw : Wrapped ε W a)
    {f : ℋ (X 4 → ℂ)} (hf : N.RegT f) :
    Ev (syn (PDO.op 0 (a ∘ compress ε) (fc f)) = op ε W a f) := by
  have hh := (std_spec he ha hw).syn_op (k := 3) (u := fc f) (by
    change Ev ((torR 4 1).Has 3 (fc f))
    simpa only [torR_one] using has3 hf) (by norm_num)
  evt [hh, hw.cover, hf.contDiff 0] with hh hw hf
  funext x
  rw [op_apply, ← (hh x).tsum_eq, tsum_eq_sum (s := W)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [note_eq _ hf.continuous]
    simp only [plane, smul_eq_mul, Function.comp_apply, compress]
    ring
  intro k hk
  simp [compress, hw k hk]

variable {c : ℝ} {f : ℋ (s.Fields ℂ)}

lemma fields_eq {E : ℋ Type} {f g : ℋ (s.P → s.A → s.B → E)}
    (h : ∀ (p : ℋ s.P) (i : ℋ s.A) (j : ℋ s.B), Ev (f p i j = g p i j)) :
    Ev (f = g) := by
  suffices Ev (∀ p i j, f p i j = g p i j) from
    this.mono fun h => funext fun p => funext fun i => funext (h p i)
  exact Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr (h p i)

private lemma scalar_cost {a : ℋ (Stage → ℂ)}
    (he : Soft ε) (ha : Slow c a) (hw : Wrapped ε W a)
    (hf : PriceT N b d m e f) :
    PriceT N b d m (e+c) (fun p i j => op ε W a (f p i j)) := by
  have h := hf.op s.few s.few' (std_spec he ha hw) (s := c) (by dominance only)
  simp only [zero_mul, max_self, add_zero] at h
  apply h.congr
  apply fields_eq
  exact fun p i j => op_fc he ha hw (hf.band p i j).reg

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

omit [Run] in
lemma op_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (L : E →L[ℂ] F) (ε : ℝ) (W : Finset (Z 4)) (a : Stage → E) (g : X 4 → ℂ) (x : X 4) :
    L (op ε W a g x) = op ε W (fun z => L (a z)) g x := by
  simp [op_apply]

/-- Slow wrapped symbol: operator priced with loss (or gain) by symbol expense. -/
theorem op_cost [FiniteDimensional ℝ E] {a : ℋ (Stage → E)}
    (he : Soft ε) (ha : Slow c a) (hw : Wrapped ε W a)
    (hf : PriceT N b d m e f) :
    PriceT N b d m (e+c) (fun p i j => op ε W a (f p i j)) := by
  apply via_dual
  intro L
  simp only [op_clm]
  apply scalar_cost he (ha.clm (L.restrictScalars ℝ)) _ hf
  apply hw.mono
  evt []
  intro y h x
  rw [h, map_zero]

end

/-! ### Forcing output frequency -/

variable {p : ℝ}

lemma plane_band {k : ℋ (Z 4)} {c : ℋ ℂ}
    (hk : N.Mag p (wt k)) (hc : N.Modt c) :
    N.BandT p p (plane k c) := by
  obtain ⟨e, hc⟩ := hc
  have hr : N.RegT (plane k c) := by
    refine Scale.RegT.of_sym (Ev.all fun x l =>
      congrArg (· * c) (per_wave _ x l)) e p (fun x => ?_)
    refine (((N.g.sym_wave (lat k) x).mul (Sym.const hc.dom)).cost ?_).mono (by simp [Dom.refl])
    intro i
    dominance only [hk, Ev.all (show ‖lat k i‖ ≤ wt k from
      (norm_le_pi_norm _ _).trans (norm_le_br _))]
  refine Scale.BandT.of_freq hr (fun j hj => ?_)
  have he : Ev (k = j) := by
    by_contra h
    rw [← Ev.not_iff] at h
    have hz : Ev (fc (plane k c) j = 0) := by
      evt [h, hr.contDiff 0] with h hc
      rw [← note_eq _ hc.continuous, note_plane, ite_eq_right h]
    exact hj (by dominance only [hz])
  constructor <;> dominance only [hk, he.mono (congrArg wt)]

/-- The wavelength has moderate size, also allowing subpower shells. -/
structure WaveLen (ε : ℋ ℝ) (p : ℝ) : Prop where
  pos : Ev (0 < ε)
  mag : N.Mag (-p) ε
  exponent : 0 ≤ p

lemma WaveLen.soft (h : WaveLen ε p) : Soft ε := by
  unfold Soft; dominance only [h.mag, h.exponent]

lemma WaveLen.hard (h : WaveLen ε p) {k : ℋ (Z 4)}
    (hk : N.Mag 0 (ε • lat k)) : N.Mag p (wt k) := by
  unfold wt
  dominance only [h.mag, h.exponent, hk,
    Ev.all (norm_le_br (lat k)), Ev.all (br_le_norm (lat k))]

def Hard {E : Type} [Zero E] (a : ℋ (Stage → E)) :=
  ∀ y : ℋ (X 4), ¬N.Mag 0 y → Ev (∀ x, a (x, y) = 0)

/-- A symbol with frequency compact in a punctured shell, safely quantized. -/
structure Boxed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℋ ℝ) (W : ℋ (Finset (Z 4))) (a : ℋ (Stage → E)) : Prop where
  slow : Slow 0 a
  wrapped : Wrapped ε W a
  hard : Hard a
  card : N.Modt (Nat.cast (R := ℝ) W.card)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E]

lemma op_band
    (h : WaveLen ε p) {a : ℋ (Stage → E)} (ha : Boxed ε W a)
    {f : ℋ (X 4 → ℂ)} (hf : N.RegT f) :
    N.BandT p p (op ε W a f) := by
  have he : Ev (op ε W a f = fun x =>
      ∑ k ∈ W, plane k (fc f k) x • a (x, ε • lat k)) := by
    evt [hf.contDiff 0] with hc
    funext x
    simp [op_apply, note_eq _ hc.continuous]
  refine Scale.BandT.congr ?_ (he.mono Eq.symm)
  refine Scale.BandT.finsetSum ha.card fun k _ => ?_
  by_cases hk : N.Mag 0 (ε • lat k)
  · have ha' : N.BandT 0 0 (fun x => a (x, ε • lat k)) := by
      refine Scale.BandT.of_sym (ha.slow.per.mono fun h => h _) 0 le_rfl (fun x => ?_)
      simp only [Real.rpow_zero]
      refine (ha.slow.unit (x, _) (by dsimp; unfold Soft; dominance only [hk])).comp
        (f := fun y => (y, ε • lat k)) ?_
      convert! Fits.id.prodMk (Fits.const _) using 1
      funext _ i
      cases i <;> rfl
    have hp := plane_band (h.hard hk) (hf.modt_fc k)
    rcases h.exponent.eq_or_lt with h|h
    · subst p
      simpa only [max_self] using! hp.bilin ha' (ContinuousLinearMap.lsmul ℝ ℂ)
    exact hp.bilin_low ha' h (ContinuousLinearMap.lsmul ℝ ℂ)
  refine Scale.BandT.zero.congr ?_
  evt [ha.hard _ hk] with hk
  funext x
  rw [hk, smul_zero]

/-- Boxed symbol: output has (also) the singleton band. -/
lemma op_box
    (h : WaveLen ε p) {a : ℋ (Stage → E)} (ha : Boxed ε W a)
    (hf : PriceT N b d m e f) :
    PriceT N p p m e (fun p i j => op ε W a (f p i j)) ∧
    PriceT N b d m e (fun p i j => op ε W a (f p i j)) := by
  have hh := op_cost h.soft ha.slow ha.wrapped hf
  rw [add_zero] at hh
  exact ⟨⟨fun p i j => op_band h ha (hf.band p i j).reg, hh.tone⟩, hh⟩

/-! ### Reproducing -/

omit [Run] in
lemma op_multiplier {ε : ℝ} {W : Finset (Z 4)} {c : X 4 → ℂ}
    (h : Open ε W (fun z => c z.2)) {f : X 4 → ℂ} (hf : Continuous f) :
    op ε W (fun z => c z.2) f = syn ((fun k => c (ε • lat k)) * fc f) := by
  funext x
  rw [op_apply, syn, tsum_eq_sum (s := W)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [note_eq k hf, Pi.mul_apply, smul_eq_mul, plane]
    ring
  · intro k hk
    rw [Pi.mul_apply, show c _ = 0 from h k hk x]
    simp

lemma dome_sym {n : ℕ} (x : ℋ (X n)) : N.g.Sym ⊤ dome x 1 1 :=
  N.g.sym_of_compactSupport dome_compact dome_smooth x

lemma domeRing_sym {n : ℕ} (x : ℋ (X n)) : N.g.Sym ⊤ domeRing x 1 1 := by
  unfold domeRing
  have h : N.g.Fits ⊤ (fun ζ => (2:ℝ) • ζ) x 1 1 :=
    fixed_fits ((2:ℝ) • ContinuousLinearMap.id ℝ (X n)) _
  exact (dome_sym _).sub ((dome_sym _).comp h)

def cloth (R : ℝ) (y : X 4) : ℂ := dome (R⁻¹ • y)

lemma cloth_slow' {R : ℋ ℝ} (h : Soft R⁻¹) :
    Slow 0 (fun z => cloth R z.2) := by
  refine ⟨Ev.all fun _ _ _ => rfl, fun z hz => (breeze_zero _ _).mpr ?_⟩
  have ht : N.g.Sym ⊤ (fun x : Stage => R⁻¹ • x.2) z 1 1 :=
    ((Sym.const h).smul
      (Slow.snd.unit z hz)).mono (by dominance only)
  exact ((dome_sym _).comp ht.drift.fits_one).clm Complex.ofRealCLM

lemma cloth_slow {R : ℋ ℝ} (h : Ev (1 ≤ R)) :
    Slow 0 (fun z => cloth R z.2) :=
  cloth_slow' (by unfold Soft; dominance only [h])

omit [Run] in
lemma cloth_zero {R : ℝ} (h : 0 < R) {y : X 4} (hy : 2*R ≤ ‖y‖) :
    cloth R y = 0 := by
  unfold cloth
  rw [dome_zero, Complex.ofReal_zero]
  rwa [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ h, mul_comm]

def hoop (ε R : ℝ) : Finset (Z 4) := grid (2 * R / ε)

omit [Run] in
lemma cloth_open {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    Open ε (hoop ε R) (fun z => cloth R z.2) :=
  open_grid he (fun _ hy _ => cloth_zero hr hy.le)

def patch (ε R : ℝ) :=
  op ε (hoop ε R) (fun z => cloth R z.2)

lemma cloth_wrap {R : ℋ ℝ} (he : Ev (0 < ε)) (h : Ev (1 ≤ R)) (hr : Soft R) :
    Wrapped ε (hoop ε R) (fun z => cloth R z.2) := by
  refine wrapped_grid he ?_ ?_
  · unfold Soft at *; dominance only [hr]
  · evt [h]
    exact fun _ hy _ => cloth_zero (zero_lt_one.trans_le h) hy.le

lemma cloth_soft (R : ℋ ℝ) (y : ℋ (X 4)) :
    Soft (cloth R y) :=
  ((dome_sym _).clm Complex.ofRealCLM).val

lemma cloth_rec (h : WaveLen ε p) {t : ℝ} (ht : 0 < t)
    {f : ℋ (X 4 → ℂ)} (hf : N.BandT 0 p f)
    (x : ℋ (X 4)) :
    N.Negl (patch ε (ν ^ t) f x - f x) := by
  refine (hf.reproduce (fun k => cloth (ν ^ t) (ε • lat k)) 0 ?_ ?_ x).congr ?_
  · intro k
    simp only [Real.rpow_zero, div_one]
    have h := cloth_soft (ν ^ t) (ε • lat k)
    unfold Soft at h
    dominance only [h]
  · intro k _ hb
    have hs : Ev (‖(ν ^ t)⁻¹ • ε • lat k‖ < 1) := by
      dominance only [h.mag, hb, ht, Ev.all (show ‖lat k‖ ≤ wt k from norm_le_br _)]
    have hz : Ev (cloth (ν ^ t) (ε • lat k) - 1 = 0) := by
      evt [hs]; rw [cloth, dome_one hs.le, Complex.ofReal_one, sub_self]
    dominance only [hz]
  · evt [h.pos, hf.reg.contDiff 0] with he hf
    rw [patch, op_multiplier (cloth_open he (Real.rpow_pos_of_pos
      (zero_lt_one.trans N.one_lt) t)) hf.continuous]

/-- Choose the window radius to reproduce a packet ensemble, modulo negligible. -/
lemma patch_choice {L : ℋ Type} {f : ℋ (L → X 4 → ℂ)}
    (h : WaveLen ε p) (hf : ∀ l : ℋ L, N.BandT 0 p (f l)) :
    ∃ R : ℋ ℝ, Ev (1 ≤ R) ∧ Soft R ∧ ∀ (l : ℋ L) (x : ℋ (X 4)),
      N.Negl (patch ε R (f l) x - f l x) :=
  soft_choice (fun R => ∀ (l : ℋ L) (x : ℋ (X 4)),
    N.Negl (patch ε R (f l) x - f l x))
    (by sati)
    (fun _ ht l x => cloth_rec h ht (hf l) x)

end

/-! ### Comparing slow symbols -/

variable {ε : ℋ ℝ} {W : ℋ (Finset (Z 4))} {p e : ℝ}

lemma wave_unit {d : ℕ} {ξ : ℋ (X d)} (h : Soft ξ) (x : ℋ (X d)) :
    N.g.Sym ⊤ (wave ξ) x 1 1 := by
  refine (N.g.sym_wave ξ x).cost fun i => ?_
  simp only [Pi.one_apply]
  unfold Soft at h
  dominance only [h, Ev.all (norm_le_pi_norm ξ i)]

def shifted (ε : ℝ) (d : Z 4) {E : Type} (b : Stage → E) (z : Stage) :=
  b (z + (0, ε • lat d))

lemma Slow.shift_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℋ (Stage → E)} (hb : Slow 0 b) (he : WaveLen ε p)
    {d : ℋ (Z 4)} (hd : Soft (lat d)) :
    Slow (-p) (shifted ε d b - b) := by
  constructor
  · evt [hb.per] with hp
    intro y x k
    simp only [shifted, Pi.sub_apply, Prod.mk_add_mk, add_zero, hp _ x k]
  intro z hz
  let v : ℋ Stage := (0, ε • lat d)
  have ht : N.Bd (-p) v := by
    unfold Soft at hd
    unfold v
    dominance only [he.mag, hd]
  refine Sym.comp_sub_one ?_ (Drift.id.add (.const v)) Drift.id (fun y hy => (hb.unit y ?_).drift)
  · simp only [add_sub_cancel_left]
    exact Sym.const ht.dom
  · have hd : Ev (‖(y-z).2‖ ≤ ‖v‖) := by
      evt [hy]
      refine (norm_snd_le (y-z)).trans ?_
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (convex_closedBall z ‖v‖).segment_subset (by simp) (by simp [dist_eq_norm]) hy
    have hs : Ev (y.2 = (y-z).2 + z.2) := by evt []; simp
    unfold Soft at hz ⊢
    dominance only [hs, hz, hd, ht, he.exponent]

lemma base_wave {k : ℋ (Z 4)} (h : Soft (lat k)) :
    Slow 0 (fun z => wave (lat k) z.1) := by
  refine ⟨Ev.all fun _ => per_wave _, fun z _ => (breeze_zero _ _).mpr ?_⟩
  exact (wave_unit h z.1).comp (fixed_fits (.fst ℝ _ _) z)

lemma part_slow {a : ℋ (Stage → ℂ)} (ha : Slow 0 a)
    (hw : Wrapped ε W a) {k : ℋ (Z 4)} (hk : Soft (lat k)) :
    Slow 0 (part a k) := by
  have hp : Slow 0 (fun z => pitch a k z.2) :=
    ⟨Ev.all fun _ _ _ => rfl, fun z _ =>
      (pitch_calm ha.per (ha.calm hw) k z.2).comp (fixed_fits (.snd ℝ _ _) z)⟩
  exact (base_wave hk).smul hp (le_of_eq (zero_add _))

omit [Run] in
lemma part_zero {a : Stage → ℂ} (k : Z 4) {y : X 4} (h : ∀ x, a (x, y) = 0)
    (x : X 4) : part a k (x, y) = 0 := by
  simp [part, pitch, h, fc]

/-! ### Composition on packets -/

abbrev Reader (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (X 4 → ℂ) →ₗ[ℝ] (X 4 → E)

section
omit [Run]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Plane action of reader. -/
def Reads (ε : ℝ) (B : Reader E) (b : Stage → E) : Prop :=
  ∀ k c x, B (plane k c) x = plane k c x • b (x, ε • lat k)

/-- Composition error as an additive function of the inner symbol. -/
def diff (ε : ℝ) (W : Finset (Z 4)) (f : X 4 → ℂ)
    (B : Reader E) (b : Stage → E) : (Stage → ℂ) →+ (X 4 → E) :=
  AddMonoidHom.mk' (fun a => B (op ε W a f) - op ε W (fun z => a z • b z) f) (by
    intro a c
    have ha : op ε W (a+c) f = op ε W a f + op ε W c f := by
      funext x; simp [op_apply, Finset.sum_add_distrib, mul_add]
    rw [ha, map_add]
    funext x
    simp [op_apply, add_smul, Finset.sum_add_distrib]
    abel)

variable {ε : ℝ} {B : Reader E} {b : Stage → E}
  (hb : Reads ε B b) (W : Finset (Z 4)) (f : X 4 → ℂ)
  (a : Stage → ℂ) (d : Z 4)
include hb

/-- Exact composition with a single base frequency contribution. -/
lemma read_part :
    B (op ε W (part a d) f) =
      op ε W (fun z => part a d z • shifted ε d b z) f := by
  let c (k : Z 4) := note k f * pitch a d (ε • lat k)
  have hh (k x) :
      plane k (note k f) x * part a d (x, ε • lat k) =
      plane (k+d) (c k) x := by
    simp [part, plane, c, wave, lat_add, add_dotProduct, mul_add, Complex.exp_add]
    ring
  have he : op ε W (part a d) f = ∑ k ∈ W, plane (k+d) (c k) := by
    funext x
    simp only [op_apply, smul_eq_mul, hh, Finset.sum_apply]
  rw [he, map_sum]
  funext x
  rw [Finset.sum_apply, op_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hb, smul_smul, hh, shifted, lat_add, smul_add, Prod.mk_add_mk, add_zero]

lemma diff_part :
    diff ε W f B b (part a d) =
      op ε W (fun z => part a d z • (shifted ε d b z - b z)) f := by
  change B _ - _ = _
  rw [read_part hb]
  funext x
  simp only [Pi.sub_apply, op_apply, smul_sub, Finset.sum_sub_distrib]

end

variable {s : Studio} {m : Mode}

/-- A reader and proposed symbol meet the plane and price requirements. -/
structure Principal (s : Studio) (ε : ℋ ℝ) (p : ℝ) (m : Mode)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (B : ℋ (Reader E)) (b : ℋ (Stage → E)) : Prop where
  slow : Slow 0 b
  reads : Ev (Reads ε B b)
  cost {e : ℝ} {f : ℋ (s.Fields ℂ)} :
    PriceT N 0 p m e f →
    PriceT N 0 p m e (fun h i j => B (f h i j))

lemma Wrapped.left {E : Type} [Zero E] [MulActionWithZero ℂ E]
    {a : ℋ (Stage → ℂ)} (ha : Wrapped ε W a) (b : ℋ (Stage → E)) :
    Wrapped ε W (fun z => a z • b z) :=
  ha.mono (Ev.all fun y h x => by rw [h, zero_smul])

namespace Principal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] {B : ℋ (Reader E)} {b : ℋ (Stage → E)}
  {f : ℋ (s.Fields ℂ)}
  (hb : Principal s ε p m B b) (he : WaveLen ε p) (hf : PriceT N 0 p m e f)
  {a : ℋ (Stage → ℂ)}
include hb he hf

lemma low (ha : Slow (-p) a) (hw : Wrapped ε W a) :
    PriceT N 0 p m (e-p) (fun h i j => diff ε W (f h i j) B b a) :=
  (hb.cost (op_cost he.soft ha hw hf)).sub
    (op_cost he.soft (ha.smul hb.slow (le_of_eq (add_zero _))) (hw.left _) hf)

lemma step (ha : Slow 0 a) (hw : Wrapped ε W a)
    (d : ℋ (Z 4)) (hd : Soft (lat d)) :
    PriceT N 0 p m (e-p) (fun h i j => diff ε W (f h i j) B b (part a d)) := by
  have hp := part_slow ha hw hd
  have hs := hp.smul (hb.slow.shift_error he hd) (le_of_eq (zero_add _))
  have hw' : Wrapped ε W (part a d) := hw.mono (Ev.all fun _ => part_zero _)
  apply (op_cost he.soft hs (hw'.left _) hf).congr
  evt [hb.reads] with h
  funext u i j
  exact (diff_part h ..).symm

/-- Composition error gains one power of ε: by base truncation and soft sum. -/
lemma comp (ha : Slow 0 a) (hw : Wrapped ε W a) :
    PriceT N 0 p m (e-p) (fun h i j => diff ε W (f h i j) B b a) := by
  obtain ⟨R, hR, hr, hc⟩ := truncation ha.per (ha.calm hw) (-p)
  have hs : Slow (-p) (scraps a R) := by
    refine ⟨?_, fun z _ => hc z⟩
    evt [ha.per] with hp
    intro y x k
    simp only [scraps, part, per_wave _ x k]
    exact congrArg (· - _) (hp y x k)
  have ht : Wrapped ε W (scraps a R) := by
    apply hw.mono
    evt []
    intro y h x
    simp [scraps, h, fun k => part_zero k h]
  have hh := PriceT.finsetSum (grid_small hR hr) (u :=
    fun d h i j => diff ε W (f h i j) B b (part a d)) (fun d hd =>
      hb.step he hf ha hw d
        ((Dom.of_le (by
          evt [hd]
          exact ((grid_mem _ _).mp hd).trans (le_abs_self _))).trans hr))
  rw [zero_add] at hh
  apply ((hb.low he hf hs ht).add hh).congr
  evt []
  funext h i j x
  have hie : scraps a R + ∑ d ∈ grid R, part a d = a := by
    funext z; simp [scraps, Finset.sum_apply]
  rw [← Finset.sum_apply, ← Pi.add_apply, ← map_sum, ← map_add, hie]

end Principal

/-! ### Envelope coefficients and regularity -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slow periodic field, with expense; e.g. multiplication coefficient. -/
structure Ribbon (t : ℝ) (b : ℋ (X 4 → E)) : Prop where
  per : Ev (Per b)
  calm : Calm t b

namespace Ribbon
variable {t : ℝ} {b : ℋ (X 4 → E)}

lemma slow (hb : Ribbon t b) : Slow t (fun z => b z.1) where
  per := hb.per.mono fun h _ => h
  jet z _ := (hb.calm z.1).comp (fixed_fits (.fst ℝ _ _) z)

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hb : Ribbon t b) (L : E →L[ℝ] F) : Ribbon t (fun x => L (b x)) :=
  ⟨hb.per.mono fun h x k => congrArg L (h x k), fun x => (hb.calm x).clm L⟩

lemma price (hb : Ribbon t b) :
    PriceT N 0 0 .sup t (fun (_ _ _ : Unit) => b) := by
  refine PriceT.sup_iff.mpr ⟨fun _ _ _ =>
    Scale.BandT.of_sym hb.per t le_rfl (fun x => by simpa using! hb.calm x), fun _ x => ?_⟩
  have hv : N.Bd t (b x) := by dominance only [(hb.calm x).val]
  simpa [rss] using hv.norm

lemma tap [FiniteDimensional ℝ E]
    {𝕜 : Type} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜]
    [Module 𝕜 E] [IsScalarTower ℝ 𝕜 E] [IsBoundedSMul 𝕜 E]
    {r : ℋ (X 4 → 𝕜)} (hr : Ribbon t r) {u : ℋ (s.Fields E)}
    {c d : ℝ} (hu : PriceT N c d m e u) :
    PriceT N c d m (t+e) (fun h i j x => r x • u h i j x) :=
  hu.clmField (hr.price.clm (ContinuousLinearMap.lsmul ℝ 𝕜))

end Ribbon

lemma price_cd {u : ℋ (s.Fields E)}
    {b d : ℝ} (hu : PriceT N b d m e u) (n : ℕ) :
    Ev (∀ h i j, ContDiff ℝ n (u h i j)) :=
  Ev.forall_dep.mpr fun h => Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr fun j =>
    (hu.band h i j).reg.contDiff n

lemma price_diff {u : ℋ (s.Fields E)}
    {b d : ℝ} (hu : PriceT N b d m e u) :
    Ev (∀ h i j x, DifferentiableAt ℝ (u h i j) x) :=
  (price_cd hu 1).mono fun h u i j => (h u i j).differentiable (by simp)

end

/-! ### Leaders

Describe several scalar data streams via a common reproducing screen.
Then propagate through any reader with a plane principal symbol.
The label κ indexes columns (input components).
-/

variable {κ : Type} [Fintype κ]

/-- Reference packets and a common symbol cutoff. -/
structure Screen (s : Studio) (ε : ℋ ℝ) (p : ℝ) (m : Mode) (e : ℝ) (κ : Type) where
  wl : WaveLen ε p
  W : ℋ (Finset (Z 4))
  mask : ℋ (Stage → ℂ)
  slow : Slow 0 mask
  wrap : Wrapped ε W mask
  f : ℋ (κ → s.Fields ℂ)
  price (i : κ) : PriceT N 0 p m e (f i)

variable {r : Screen s ε p m e κ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def Screen.eval (r : Screen s ε p m e κ) [Cur] (a : Stage → κ → E) : s.Fields E :=
  fun h i j => ∑ l, op ε r.W (fun z => r.mask z • a z l) (r.f l h i j)

/-- Field given to leading order by symbol acting on screen packets. -/
structure Leads (r : Screen s ε p m e κ) (u : ℋ (s.Fields E))
    (a : ℋ (Stage → κ → E)) : Prop where
  slow (l : κ) : Slow 0 (fun z => a z l)
  err : PriceT N 0 p m (e-p) (u - r.eval a)

namespace Leads
variable {u v : ℋ (s.Fields E)} {a b : ℋ (Stage → κ → E)}

lemma price [FiniteDimensional ℝ E] (hu : Leads r u a) : PriceT N 0 p m e u := by
  have hp := fixed_sum (s := s) fun l => op_cost r.wl.soft
    (r.slow.smul (hu.slow l) (le_of_eq (zero_add _))) (r.wrap.left _) (r.price l)
  rw [add_zero] at hp
  refine ((hu.err.up (sub_le_self e r.wl.exponent)).add hp).congr ?_
  evt []
  funext h i j x
  simp [Screen.eval, Finset.sum_apply]

lemma congr (hu : Leads r u a) (he : Ev (u = v)) (ha : Ev (a = b)) :
    Leads r v b where
  slow l := (hu.slow l).congr (by evt [ha]; rw [ha])
  err := hu.err.congr (by evt [he, ha]; rw [he, ha])

lemma approx (hu : Leads r u a)
    (h : PriceT N 0 p m (e-p) (v-u)) :
    Leads r v a :=
  ⟨hu.slow, (h.add hu.err).congr (Ev.all (by intro; change v-u + (u - _) = _; abel))⟩

lemma at_zero : Leads r u (fun _ _ => 0) ↔ PriceT N 0 p m (e-p) u := by
  have hz : Ev (u - r.eval (fun _ _ => 0) = u) := by
    evt []
    funext h i j x
    simp [Screen.eval, Finset.sum_apply, op_apply]
  exact ⟨fun hu => hu.err.congr hz,
    fun h => ⟨fun _ => Slow.zero, h.congr (hz.mono Eq.symm)⟩⟩

lemma zero : Leads r (fun _ _ _ _ => (0 : E)) (fun _ _ => 0) :=
  at_zero.mpr PriceT.zero

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (hu : Leads r u a) (L : E →L[ℂ] F) :
    Leads r (fun h i j x => L (u h i j x)) (fun z l => L (a z l)) := by
  refine ⟨fun l => (hu.slow l).clm (L.restrictScalars ℝ),
    (hu.err.clm (L.restrictScalars ℝ)).congr ?_⟩
  evt []
  funext h i j x
  simp [Screen.eval, Finset.sum_apply, op_clm]

lemma neg (hu : Leads r u a) :
    Leads r (fun h i j x => -u h i j x) (fun z l => -a z l) :=
  hu.clm (-(ContinuousLinearMap.id ℂ E))

lemma add (hu : Leads r u a) (hv : Leads r v b) :
    Leads r (fun h i j x => u h i j x + v h i j x)
      (fun z l => a z l + b z l) := by
  refine ⟨fun l => (hu.slow l).add (hv.slow l), (hu.err.add hv.err).congr ?_⟩
  evt []
  funext h i j x
  simp only [Screen.eval, Pi.sub_apply, Finset.sum_apply, op_apply,
    smul_add, Finset.sum_add_distrib]
  abel

lemma sub (hu : Leads r u a) (hv : Leads r v b) :
    Leads r (fun h i j x => u h i j x - v h i j x) (fun z l => a z l - b z l) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

variable {J : Type} [Fintype J]

lemma sum {u : J → ℋ (s.Fields E)} {a : J → ℋ (Stage → κ → E)}
    (hu : ∀ j : J, Leads r (u j) (a j)) :
    Leads r (fun h i j x => ∑ k, u k h i j x) (fun z l => ∑ k, a k z l) := by
  simp only [← Finset.sum_apply]
  exact sum_induction₂ _ add zero (fun j _ => hu j)

lemma apply {u : ℋ (s.Fields (J → E))} {a : ℋ (Stage → κ → J → E)}
    (hu : Leads r u a) (k : J) :
    Leads r (fun h i j x => u h i j x k) (fun z l => a z l k) :=
  hu.clm (.proj k)

lemma pi {u : ℋ (s.Fields (J → E))} {a : ℋ (Stage → κ → J → E)}
    (hu : ∀ k : J, Leads r (fun h i j x => u h i j x k) (fun z l => a z l k)) :
    Leads r u a := by
  classical
  apply (sum fun k => (hu k).clm (ContinuousLinearMap.single ℂ (fun _ : J => E) k)).congr
  · evt []
    funext h i j x k
    simp [Finset.sum_apply, Pi.single_apply]
  · evt []
    funext z l k
    simp [Finset.sum_apply, Pi.single_apply]

variable [FiniteDimensional ℝ E]

lemma via_dual (hu : ∀ L : E →L[ℂ] ℂ,
    Leads r (fun h i j x => L (u h i j x)) (fun z l => L (a z l))) :
    Leads r u a := by
  have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let g := Module.finBasis ℂ E
  apply (sum fun i =>
    (hu (g.coord i).toContinuousLinearMap).clm
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (g i))).congr
  · evt []
    funext h i j x
    exact g.sum_repr _
  · evt []
    funext z l
    exact g.sum_repr _

end Leads

variable [FiniteDimensional ℝ E]

/-- Applying reader corresponds to multiplying leaders by its symbol. -/
lemma Leads.read
    {u : ℋ (s.Fields ℂ)} {a : ℋ (Stage → κ → ℂ)}
    {B : ℋ (Reader E)} {b : ℋ (Stage → E)}
    (hu : Leads r u a) (hb : Principal s ε p m B b) :
    Leads r (fun h i j => B (u h i j)) (fun z l => a z l • b z) := by
  refine ⟨fun l => (hu.slow l).smul hb.slow (le_of_eq (zero_add _)), ?_⟩
  have hp := fixed_sum (s := s) fun l =>
    hb.comp r.wl (r.price l)
      (r.slow.smul (hu.slow l) (le_of_eq (zero_add _)))
      (r.wrap.left _)
  apply ((hb.cost hu.err).add hp).congr
  evt []
  funext h i j x
  dsimp only [Pi.sub_apply, Screen.eval]
  rw [← Finset.sum_apply]
  simp [diff, smul_smul, Finset.sum_sub_distrib]

lemma Leads.smul
    {c : ℋ (X 4 → ℂ)} {u : ℋ (s.Fields E)} {a : ℋ (Stage → κ → E)}
    (hu : Leads r u a) (hc : Ribbon 0 c) :
    Leads r (fun h i j x => c x • u h i j x) (fun z l => c z.1 • a z l) := by
  have h := hc.tap hu.err
  rw [zero_add] at h
  refine ⟨fun l => hc.slow.smul (hu.slow l) (le_of_eq (zero_add _)), h.congr ?_⟩
  evt []
  funext h i j x
  simp only [Pi.sub_apply, Screen.eval, Finset.sum_apply, op_apply,
    smul_sub, Finset.smul_sum, smul_comm (c x)]

/-! ### Examples of readers -/

lemma op_principal
    {b : ℋ (Stage → E)} (he : Soft ε) (hb : Slow 0 b) (hw : Wrapped ε W b) :
    Principal s ε p m (op ε W b) b where
  slow := hb
  reads := hw.cover.mono fun h => op_plane h
  cost hf := by simpa using op_cost he hb hw hf

lemma pd_principal (he : WaveLen ε p) (d : Fin 4) :
    Principal s ε p m (ε • Hamel.pd d) (fun z => Complex.I * z.2 d) where
  slow :=
    (Slow.fixed Complex.I).smul
      ((Slow.snd.clm (ContinuousLinearMap.proj d)).clm Complex.ofRealCLM)
      (le_of_eq (zero_add _))
  reads := by
    evt []
    intro k c x
    have hc : ContDiff ℝ 1 (plane k c) :=
      (contDiff_wave contDiff_const contDiff_id).mul contDiff_const
    rw [LinearMap.smul_apply, Pi.smul_apply, Hamel.pd_eq (hc.differentiable (by simp) _)]
    unfold plane
    change ε • pds [d] _ x = _
    rw [pds_wave_mul]
    simp [pdsSymbol]
    ring
  cost := by
    intro e f hf
    have h := (hf.pd s.few s.few' d).smul he.mag.1
    rw [show -p + (e+p) = e by ring] at h
    apply h.congr
    evt [price_diff hf] with hd
    funext h i j x
    rw [LinearMap.smul_apply, Pi.smul_apply, Hamel.pd_eq (hd ..)]

lemma Leads.pd_step
    {u : ℋ (s.Fields E)} {a : ℋ (Stage → κ → E)}
    (hu : Leads r u a) (d : Fin 4) :
    Leads r (fun h i j x => ε • pd d (u h i j) x)
      (fun z l => (Complex.I * z.2 d) • a z l) := by
  apply Leads.via_dual
  intro L
  apply ((hu.clm L).read (pd_principal r.wl d)).congr
  · evt [price_diff hu.price] with hd
    funext h i j x
    let T := L.restrictScalars ℝ
    change ε • Hamel.pd d (fun y => T (u h i j y)) x = T _
    rw [Hamel.pd_eq (show DifferentiableAt ℝ (fun y => T (u h i j y)) x from
      T.differentiableAt.comp x (hd ..)), pd_clm _ _ (hd ..), map_smul]
  · evt []
    funext z l
    rw [map_smul]
    exact mul_comm _ _

/-! ### Initial screen -/

/-- Reference packets themselves lead with identity symbol on some screen. -/
lemma screen_exists [DecidableEq κ] (he : WaveLen ε p)
    {f : ℋ (κ → s.Fields ℂ)}
    (hf : ∀ l : κ, PriceT N 0 p m e (f l)) :
    ∃ r : Screen s ε p m e κ,
      ∀ l : κ, Leads r (f l) (fun _ k => if k = l then 1 else 0) := by
  obtain ⟨R, hR, hr, h⟩ := patch_choice
    (f := fun x : κ × s.P × s.A × s.B => f x.1 x.2.1 x.2.2.1 x.2.2.2) he (fun x => by
      obtain ⟨l, hl⟩ := Ev.exists_const (fun [Cur] => x.1)
      apply ((hf l).band x.2.1 x.2.2.1 x.2.2.2).congr
      evt [hl]; rw [hl])
  let r : Screen s ε p m e κ :=
    ⟨he, _, _, cloth_slow hR, cloth_wrap he.pos hR hr, f, hf⟩
  refine ⟨r, fun l => ⟨fun _ => Slow.fixed _, ?_⟩⟩
  have hp := op_cost he.soft r.slow r.wrap (hf l)
  rw [add_zero] at hp
  have hp' := hp.sub (hf l)
  apply (PriceT.negl (f := fun u i j x =>
      op ε r.W r.mask (f l u i j) x - f l u i j x) s.few s.few' hp'.band
    (fun u i j x => h (l, u, i, j) x)).neg.congr
  evt []
  funext u i j x
  simp only [Pi.sub_apply, neg_sub, Screen.eval, Finset.sum_apply]
  rw [Finset.sum_eq_single l]
  · simp [r]
  · intro k _ hk
    simp [hk, op_apply]
  simp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi
