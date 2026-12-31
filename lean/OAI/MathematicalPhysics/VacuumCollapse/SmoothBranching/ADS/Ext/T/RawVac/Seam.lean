module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Liner

/-!
# Key signature

Interface between the resonant profile equations and the hard-mode
Einstein equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Tempo

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

/-! ## More pricing rules -/

namespace Scale

attribute [tune_rule] Price.normSq Price.sqrt ExactPrice.div ExactPrice.inv

section
variable {A : Type} [Prices A] {p q r : ℝ}

-- Wrapper to send the tactic looking for the value.

structure Valued (p : ℝ) (x : A) : Prop where
  result : ExactPrice p x

@[tune_rule] theorem valued {x : A} (h : ExactPrice p x) (e : q = p) :
    Valued q x := ⟨e ▸ h⟩

section
variable [Monoid A] [PriceMul A] {x : A}
@[tune_rule 1100] lemma sq (h : Price p x) : Price (p+p) (x^2) := by
  rw [pow_two]; exact h.mul h
@[tune_rule 1100] lemma cube (h : Price p x) : Price (3*p) (x^3) := by
  rw [pow_succ,show 3*p = p+p+p by ring]; exact (sq h).mul h
end

variable [Field A] [PriceMul A] [PriceGroup A] [PriceInv A] {x y : A}
@[tune_rule 1100] lemma ex_sq (h : ExactPrice p x) : ExactPrice (p+p) (x^2) := by
  rw [pow_two]; exact h.mul h
@[tune_rule 1100] lemma ex_cube (h : ExactPrice p x) : ExactPrice (3*p) (x^3) := by
  rw [pow_succ,show 3*p = p+p+p by ring]; exact (ex_sq h).mul h

@[tune_rule +contrast] lemma diff_inv (d : Price p (x-y)) (h : Low q x) (g : Low r y) :
    Price (p-(q+r)) (x⁻¹-y⁻¹) := by
  rw [inv_sub_inv h.ne_zero g.ne_zero]
  exact d.sub_symm.div (h.mul g)

end

scoped macro &"tune_exact" "[" hs:term,* "]" : tactic =>
  `(tactic| (apply Valued.result; tune_play [$hs,*]))

section
variable [Zoom] {p : ℝ}

@[tune_rule] lemma normSq {x : K → KC} (h : Arc x) :
    Arc (fun t => (x t).normSq) := by
  simp only [KC.normSq_apply,pow_two]
  exact (h.re.mul h.re).add (h.im.mul h.im)

@[tune_rule] lemma exact_m (m : ℕ+) : ExactPrice 0 ((m : ℕ) : K) := by
  simpa using (Shadows.real (m : ℕ)).exactPrice (by exact_mod_cast m.pos.ne')

section
variable [ArcTheory] {A : Type} [Field A] [Prices A] [Module K A] [Arcs A] [Cart A]
variable [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]
variable {x y : K → A}

@[tune_rule] lemma inv_arc (h : Arc x) (g : ∀ t ∈ delta, ExactPrice p (x t)) :
    Arc (fun t => (x t)⁻¹) :=
  h.inv (fun t ht => (g t ht).price) (g 0 zero_mem_delta).low

@[tune_rule 900] lemma div_arc (h : Arc x) (a : Arc y) (g : ∀ t ∈ delta, ExactPrice p (y t)) :
    Arc (fun t => x t / y t) :=
  h.div a (fun t ht => (g t ht).price) (g 0 zero_mem_delta).low

end

@[tune_rule] lemma sqrt_arc [ElemTheory] {x : K → K} (h : Arc x)
    (g : ∀ t ∈ delta, ExactPrice p (x t)) :
    Arc (fun t => (x t).sqrt) :=
  h.sqrt (g 0 zero_mem_delta).low
    (fun t ht => (g t ht).price.sub (g 0 zero_mem_delta).price)

lemma sqrt_diff {x : K} (hx : 0 ≤ x) (h : Price p (x-1)) : Price p (x.sqrt - 1) := by
  refine h.of_abs_le ?_
  have e : 1 ≤ |x.sqrt + 1| := (le_add_of_nonneg_left x.sqrt_nonneg).trans (le_abs_self _)
  rw [show x - 1 = (x.sqrt - 1)*(x.sqrt+1) by linear_combination -K.sq_sqrt hx, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) e

lemma lift {x y : K} {r : ℝ} (h : Shadows x r) (g : High 0 (y-x)) : Shadows y r := by
  simpa using g.shadows.add h

end

variable [Request] [Design] [Block]

@[tune_rule] lemma exact_τ : ExactPrice τVal τZ := .mon _
@[tune_rule] lemma price_τ : Price τVal τZ := .mon _
@[tune_rule] lemma exact_ε : ExactPrice εVal εZ := .mon _
@[tune_rule] lemma price_ε : Price εVal εZ := .mon _
@[tune_rule] lemma exact_h : ExactPrice hVal hZ := .mon _
@[tune_rule] lemma price_h : Price hVal hZ := .mon _
@[tune_rule] lemma exact_r : ExactPrice rVal rZ := .mon _
@[tune_rule] lemma price_r : Price rVal rZ := .mon _

@[tune_rule] lemma price_kap [Radii.Spec] : Price ℓVal Round.kap :=
  fun i => (Round.kap_exact i).price

variable [Ridge]

@[tune_rule] lemma price_S : Price 0 Round.S := fun _ _ => .real _

variable [Ridge.Valid]

@[tune_rule] lemma exact_S (j i) : ExactPrice 0 (Round.S j i) :=
  (Round.S_sh j i).exactPrice (Ridge.Valid.power_pos j i).ne'

variable [Radii.Spec]

@[tune_rule] lemma price_k : Price ℓVal Round.k :=
  fun j i => (Round.k_exact j i).price

@[tune_rule] lemma price_kAct : Price ℓVal Round.kAct :=
  fun j i => (Round.kAct_exact j i).price

end Scale

open R

/-! ## Normalized slots -/

/-- Collect a decaying family, supported on the respective modes
and priced according to `root`, into one unit slot in `R`. -/
structure Bass (ι : Type) where
  mode : ι → Note
  inj : Function.Injective mode
  root : ι → ℝ
  floor : ∃ p, ∀ i, p ≤ root i
  cap : ∃ p, ∀ i, root i ≤ p

variable [Request] [Design] [Block] [Radii.Spec]

namespace Bass

variable [Arts] {ι : Type} (B : Bass ι) {p : ℝ} {x : R} {f : ι → R}

def level (f : ι → R) (i : ι) : R := mon (-B.root i) • f i

def pack (f : ι → R) := mix (B.level f)

lemma soft (h : Fades f) : Fades (B.level f) := by
  obtain ⟨p,hp⟩ := B.cap
  refine h.map (-p) fun i _ hi => ?_
  unfold level
  tune_price [hi]
  price [hp i]

section
variable [Countable ι] [ArcTheory]

lemma price_pack (h : Fades f) (hp : ∀ i, Price (p+B.root i) (f i)) :
    Price p (B.pack f) := by
  apply (B.soft h).price
  intro i
  unfold level
  tune_price [hp]
  price []

@[tune_rule] lemma echo_pack {v b} (h : Fades f) (g : ∀ i, Echo v b (f i)) :
    Echo v b (B.pack f) := by
  apply Echo.lim (B.soft h).lim
  intro i
  unfold level; tune_play [g]

@[tune_rule] lemma arc_pack {f : K → ι → R} (a : Arc f)
    (h : ∀ t ∈ delta, Fades (f t)) :
    Arc (fun t => B.pack (f t)) :=
  Fades.arc (fun t ht => B.soft (h t ht)) (fun i => by unfold level; tune_play [a])

end
variable [FourierTheory]

def read (x : R) (i : ι) := mon (B.root i) • note (B.mode i) x

lemma price_read (h : Price 0 x) (i) : Price (B.root i) (B.read x i) := by
  unfold read; tune_price [h]; price []

lemma fade [IntegrationTheory] (x) : Fades (B.read x) := by
  obtain ⟨p,hp⟩ := B.floor
  refine ((fades x).comp B.inj).map p fun i _ hi => ?_
  unfold read
  tune_price [hi]
  price [hp i]

@[tune_rule] lemma chord_read (x i) : Chord (B.mode i) (B.read x i) := by
  unfold read; tune_play []

@[tune_rule] lemma echo_read {b} (h : Echo true b x) (i) : Echo true b (B.read x i) := by
  unfold read; tune_play [h]

@[tune_rule] lemma arc_read {x : K → R} (a : Arc x) : Arc (fun t => B.read (x t)) :=
  fun _ => by unfold read; tune_play [a]

lemma get [Countable ι] [ArcTheory] (h : Fades f)
    (g : ∀ i, Chord (B.mode i) (f i)) (i) : B.read (B.pack f) i = f i := by
  have c i : Chord (B.mode i) (B.level f i) := by unfold level; tune_play [g]
  rw [read,pack,select (B.soft h).lim c B.inj,level,smul_smul,← mon_add]
  simp

end Bass
/-! ## Rotating the polarization basis -/

abbrev tiltVal : ℝ := 0.1*τVal

def wide (b : KC) := K.sqrt (1 - b.normSq)

def rot (b : KC) : Fin 2 → Fin 2 → KC :=
  ![![KC.ofK (wide b), -conj b],
    ![b, KC.ofK (wide b)]]

section
omit [Radii.Spec]
variable {b : KC}

@[simp] lemma wide_neg (b) : wide (-b) = wide b := by simp [wide]

lemma wide_sh (h : Price tiltVal b) : Shadows (1 - b.normSq) 1 := by
  simpa using Shadows.one.sub (h.normSq.high (show 0 < tiltVal + tiltVal by tune_time)).shadows

lemma wide_sq (h : Price tiltVal b) : wide b ^ 2 = 1 - b.normSq :=
  K.sq_sqrt ((wide_sh h).pos zero_lt_one).le

lemma wide_diff (h : Price tiltVal b) : Price (tiltVal + tiltVal) (wide b - 1) :=
  Scale.sqrt_diff ((wide_sh h).pos zero_lt_one).le (by simpa using h.normSq.neg)

-- Don't send the tactic looking recursively for a specific price as
-- that search isn't robust. Total cost depending on input price.

@[tune_rule] lemma price_wide {p : ℝ} (h : Price p b) :
    Price (min 0 (p+p) / 2) (wide b) := by unfold wide; tune_play [h]

@[tune_rule] lemma price_rot {p : ℝ} (h : Price p b) : Price (min 0 p) (rot b) := by
  unfold rot
  tune_price (cap := 0) [h]
  price []

@[tune_rule] lemma flag_rot (h : Flag false b) (i j) : Flag false (rot b i j) := by
  fin_cases i <;> fin_cases j <;> simp [rot] <;> tune_play [h]

lemma arc_rot [ElemTheory] {b : K → KC} (h : Arc b)
    (p : ∀ t ∈ delta, Price tiltVal (b t)) : Arc (fun t => rot (b t)) := by
  have e : Arc (fun t => wide (b t)) :=
    Scale.sqrt_arc (by tune_play [h]) (fun t ht => (wide_sh (p t ht)).exactPrice one_ne_zero)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rot] <;> tune_play [e,h]

lemma rot_adj (b i j) : conj (rot b i j) = rot (-b) j i := by
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_inv (h : Price tiltVal b) (i j) :
    ∑ k, rot (-b) i k * rot b k j = if i = j then 1 else 0 := by
  have e := congrArg KC.ofK (wide_sq h)
  rw [KC.ofK_pow,KC.ofK_sub,KC.ofK_one,← KC.mul_conj] at e
  fin_cases i <;> fin_cases j <;> simp [rot] <;> first | linear_combination e | ring

end
variable [Arts]

/-- Rotate from profile components to helicity components. -/
def sway (b : KC) : (Fin 2 → R) →ₗ[KC] Fin 2 → R where
  toFun x j := ∑ k, rot b j k • x k
  map_add' := by intros; funext; simp [smul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a x; funext; simp [smul_comm _ a]

lemma sway_apply (b x i) : sway b x i = ∑ k, rot b i k • x k := rfl

section
variable {p q : ℝ} {x y : Fin 2 → R} {b : KC}

@[tune_rule] lemma price_sway (h : Price p b) (g : Price q x) :
    Price (min 0 p + q) (sway b x) := by
  intro i; rw [sway_apply]; tune_play [g,h]

@[tune_rule +contrast] lemma contrast_sway
    (h : Band.Plain (Price p b)) (g : Price q (x-y)) :
    Price (min 0 p + q) (sway b x - sway b y) := by
  rw [← map_sub]; exact price_sway h g

@[tune_rule] lemma chord_sway {k} (h : ∀ i, Chord k (x i)) (b i) :
    Chord k (sway b x i) := by rw [sway_apply]; tune_play [h]

@[tune_rule] lemma echo_sway {a v} (h : Flag false b) (g : ∀ i, Echo v a (x i)) (i) :
    Echo v a (sway b x i) := by rw [sway_apply]; tune_play [g,h]

@[tune_rule] lemma arc_sway [ArcTheory] {b : K → KC} {x : K → Fin 2 → R}
    (h : Arc (fun t => rot (b t))) (g : Arc x) :
    Arc (fun t => sway (b t) (x t)) :=
  fun i => by simp only [sway_apply]; tune_play [h,g]

lemma sway_inv (h : Price tiltVal b) (x) : sway (-b) (sway b x) = x := by
  funext i
  simp only [sway_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,rot_inv h]
  simp [ite_smul]

lemma sway_right (h : Price tiltVal b) (x) : sway b (sway (-b) x) = x := by
  simpa using sway_inv h.neg x

lemma sway_comm (b) (L : R →ₗ[KC] R) (x : Fin 2 → R) :
    sway b (fun i => L (x i)) = fun i => L (sway b x i) := by
  funext; simp only [sway_apply,map_sum,map_smul]

lemma sway_adj (b) (x y : Fin 2 → R) :
    ∑ i, conj (sway b x i) * y i = ∑ i, conj (x i) * sway (-b) y i := by
  simp only [sway_apply,map_sum, Finset.sum_mul,Finset.mul_sum,Algebra.smul_def,mul_assoc,map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change conj (R.c (rot b j i)) * _ = _
  rw [conj_c, rot_adj, mul_left_comm]
  rfl

lemma sway_grain (h : Price tiltVal b) (x) :
    ∑ i, grain (sway b x i) = ∑ i, grain (x i) := by
  unfold grain; rw [sway_adj,sway_inv h]

end

/-! ## Tune and response -/

abbrev Song := Fin 2 → ℕ+ → Fin 2 → R
abbrev Power := Fin 2 → K
abbrev Pitch := Fin 2 → KV 2

/-- The resonant fields, mixing amplitudes, masses, eigenlevels.
`voice i m` is a pair of waveforms at harmonic m of carrier i,
in the polarization basis tilted by the complex parameter in `tilt`. -/
structure Tune where
  voice : Song
  tilt : Fin 2 → KC
  scale : Power
  level : Power

/-- Expected order. -/
def verse (m : ℕ+) : ℝ :=
  if m = 1 then -τVal else 1.8*hVal - s 260

omit [Radii.Spec] [Arts] in
lemma verse_min (m) : -τVal ≤ verse m := by unfold verse; split <;> tune_time

namespace Song

structure Sung (y : Song) : Prop where
  chord (i m a) : Chord (solo i m) (y i m a)
  fade (i) : Fades (y i)

def Rev (y : Song) : Prop := ∀ i m a, Echo true false (y i m a)

def crowd (y : Song) (i : Fin 2) := ∑ a, grain (y i 1 a)

@[tune_rule] lemma real_crowd (y i) : Echo false false (crowd y i) := by
  unfold crowd; tune_play []

@[tune_rule] lemma arc_crowd [ArcTheory] {y : K → Song} (h : Arc y) (i) :
    Arc (fun t => crowd (y t) i) := by unfold crowd; tune_play [h]

variable {y : Song}

omit [Arts] in
lemma Sung.thin (h : Sung y) (i m a) : Thin (y i m a) :=
  (h.chord i m a).thin (solo_ne _ _)

lemma Sung.thin_crowd (h : Sung y) (i) : Thin (crowd y i) := by
  unfold crowd; tune_play [h.thin]

lemma Sung.chord_crowd (h : Sung y) (i) : Chord 0 (crowd y i) := by
  unfold crowd; tune_play [h.chord]

lemma Rev.echo_crowd (h : Rev y) (i) : Echo true false (crowd y i) := by
  unfold crowd; unfold Rev at h; tune_play [h]

end Song

namespace Tune
variable (M : Tune)

structure Good : Prop extends Song.Sung M.voice where
  weight (i m) : Price (verse m) (M.voice i m)
  slight : Price tiltVal M.tilt
  bright (i) : ExactPrice 0 (M.scale i)
  positive (i) : 0 < M.scale i
  volume : Price 0 M.level

structure Rev : Prop where
  play : Song.Rev M.voice
  flag (i) : Flag false (M.tilt i)

/-- Active density that drives carrier i; comes from the opposite carrier. -/
def shape (i : Fin 2) := M.scale i • M.voice.crowd i.rev

@[tune_rule] lemma real_shape (i) : Echo false false (M.shape i) := by
  unfold shape; tune_play []

def score (i : Fin 2) (m : ℕ+) := sway (M.tilt i) (M.voice i m)

attribute [tune_rule] Good.weight Good.slight Good.bright Good.positive Good.volume Rev.flag

variable {M}

namespace Good

variable (h : M.Good)
include h

section
omit [Arts]
@[tune_rule] lemma scale : Price 0 M.scale := fun i => (h.bright i).price
@[tune_rule] lemma part (i m a) : Chord (solo i m) (M.voice i m a) := h.chord i m a
@[tune_rule] lemma soft (i m a) : Thin (M.voice i m a) := h.thin ..

@[tune_rule 1100] lemma weight_one (i) : Price (-τVal) (M.voice i 1) := h.weight i 1
end

@[tune_rule] lemma chord_score (i m a) : Chord (solo i m) (M.score i m a) := by
  unfold score; tune_play [h]

@[tune_rule] lemma thin_score (i m a) : Thin (M.score i m a) :=
  (h.chord_score i m a).thin (solo_ne _ _)

@[tune_rule] lemma weight_score (i m) : Price (verse m) (M.score i m) := by
  unfold score; tune_price [h]; price []

@[tune_rule 1100] lemma weight_score_one (i) : Price (-τVal) (M.score i 1) :=
  h.weight_score i 1

lemma fade_score (i) : Fades (M.score i) := by
  refine (h.fade i).map 0 fun m p hv => ?_
  unfold score; tune_price [h,hv]; price []

lemma crowd_score (i) : ∑ a, grain (M.score i 1 a) = M.voice.crowd i :=
  sway_grain (h.slight i) _

@[tune_rule] lemma price_crowd (i) : Price (-(2*τVal)) (M.voice.crowd i) := by
  unfold Song.crowd; tune_price [h]; tune_time

@[tune_rule] lemma chord_crowd (i) : Chord 0 (M.voice.crowd i) :=
  h.toSung.chord_crowd i

@[tune_rule] lemma thin_crowd (i) : Thin (M.voice.crowd i) := h.toSung.thin_crowd i

@[tune_rule] lemma price_shape (i) : Price (-(2*τVal)) (M.shape i) := by
  unfold shape; tune_price [h]; tune_time

@[tune_rule] lemma chord_shape (i) : Chord 0 (M.shape i) := by unfold shape; tune_play [h]

@[tune_rule] lemma thin_shape (i) : Thin (M.shape i) := by unfold shape; tune_play [h]

end Good

namespace Rev
variable (g : M.Rev)
include g

omit [Arts] in
@[tune_rule] lemma part (i m a) : Echo true false (M.voice i m a) := g.play i m a

@[tune_rule] lemma echo_score (i m a) : Echo true false (M.score i m a) := by
  unfold score; tune_play [g]

@[tune_rule] lemma echo_crowd (i) : Echo true false (M.voice.crowd i) :=
  g.play.echo_crowd i

@[tune_rule] lemma echo_shape (i) : Echo true false (M.shape i) := by unfold shape; tune_play [g]

end Rev

structure Moving (X : K → Tune) : Prop where
  good : ∀ t ∈ delta, (X t).Good
  voice : Arc (fun t => (X t).voice)
  tilt : Arc (fun t => (X t).tilt)
  scale : Arc (fun t => (X t).scale)
  level : Arc (fun t => (X t).level)

attribute [tune_rule] Moving.voice Moving.tilt Moving.scale Moving.level

namespace Moving
variable {X : K → Tune} (h : Moving X)
include h

omit [Arts] in
@[tune_rule] lemma forward [ElemTheory] (i) : Arc (fun t => rot ((X t).tilt i)) :=
  arc_rot (h.tilt i) fun t ht => (h.good t ht).slight i

omit [Arts] in
@[tune_rule] lemma backward [ElemTheory] (i) : Arc (fun t => rot (-(X t).tilt i)) :=
  arc_rot (h.tilt i).neg fun t ht => ((h.good t ht).slight i).neg

@[tune_rule] lemma shape [ArcTheory] (i) : Arc (fun t => (X t).shape i) := by
  unfold Tune.shape; tune_play [h]

@[tune_rule] lemma score [ArcTheory] [ElemTheory] (i m) : Arc (fun t => (X t).score i m) := by
  unfold Tune.score; tune_play [h]

end Moving
end Tune

variable [Ridge]

/-- Local tangential shift. Uses the rim field instead of normalized
angular form; these agree through error of price τVal. -/
def tiltField (j : Center) (i a : Fin 2) :=
  r (Round.wind i / Round.kAct j i) * rim a

@[tune_rule] lemma price_tiltField [Ridge.Valid] (j i a) : Price 0 (tiltField j i a) := by
  unfold tiltField; tune_price []; tune_time

@[tune_rule] lemma chord_tiltField (j i a) : Chord 0 (tiltField j i a) := by
  unfold tiltField; tune_play []

@[tune_rule] lemma echo_tiltField (v j i a) :
    Echo v (v ^^ tint v a) (tiltField j i a) := by
  unfold tiltField; tune_play []

namespace Tune

def current (M : Tune) (j : Center) (i a : Fin 2) := M.shape i * tiltField j i.rev a

variable {M : Tune}

@[tune_rule] lemma Good.price_current [Ridge.Valid] (h : M.Good) (j i a) :
    Price (-(2*τVal)) (M.current j i a) := by unfold current; tune_price [h]; tune_time

@[tune_rule] lemma Good.chord_current (h : M.Good) (j i a) :
    Chord 0 (M.current j i a) := by unfold current; tune_play [h]

@[tune_rule] lemma Good.thin_current (h : M.Good) (j i a) : Thin (M.current j i a) :=
  (h.thin_shape i).mul_right _

@[tune_rule] lemma Rev.current (h : M.Rev) (j i a) :
    Echo true (true ^^ tint true a) (M.current j i a) := by unfold Tune.current; tune_play [h]

@[tune_rule] lemma real_current (M j i a) : Echo false false (current M j i a) := by
  unfold current; tune_play []

@[tune_rule] lemma Moving.current [ArcTheory] {X} (h : Moving X) (j i a) :
    Arc (fun t => (X t).current j i a) := by unfold Tune.current; tune_play [h]

end Tune

omit [Ridge] in
/-- Diagonal in the helicity basis (opposite multiplier on second component). -/
def kick (b : KC) (μ : R) (x : Fin 2 → R) :=
  sway (-b) (fun a => (if a = 0 then μ else -μ) * sway b x a)

section
omit [Ridge]
variable {p q r s : ℝ} {μ ν : R} {x y : Fin 2 → R} {b : KC}

@[tune_rule] lemma price_kick (h : Price p b) (g : Price q μ) (u : Price r x) :
    Price (2*min 0 p + q + r) (kick b μ x) := by
  unfold kick; tune_price [h,g,u]; price []

@[tune_rule +contrast] lemma contrast_kick (h : Band.Plain (Price p b))
    (g : Band.Plain (Price q μ)) (d : Price r (x-y)) :
    Price (2*min 0 p + q + r) (kick b μ x - kick b μ y) := by
  have e : kick b μ x - kick b μ y = kick b μ (x-y) := by
    unfold kick; rw [map_sub,← map_sub (sway (-b))]
    congr 1
    funext; simp only [Pi.sub_apply,mul_sub]
  rw [e]; exact price_kick h g d

lemma kick_off (b μ) (x : Fin 2 → R) (z : x 1 = 0) :
    kick b μ x 1 = R.c (-2 * KC.ofK (wide b) * b) * μ * x 0 := by
  simp [kick,sway_apply,rot,z,Algebra.smul_def,map_ofNat,show algebraMap KC R = R.c from rfl]
  ring

end

/-! ## Fidelity tests -/

variable [FourierTheory]

def wr (x y : Fin 2 → R) := mass (conj (x 0) * y 1 - conj (y 0) * x 1)

namespace Tune

def wronskian (M : Tune) (y : Song) (i : Fin 2) :=
  wr (M.voice i 1) (y i 1)

/-- Phase test. -/
def phase (M : Tune) (y : Song) (i : Fin 2) :=
  (mass (∑ a, conj (M.voice i 1 a) * y i 1 a)).im

def potential (M : Tune) (g : Pitch) (i : Fin 2) :=
  fog (M.shape i) + εZ • slant (g i) - r (M.level i)

variable [ElemTheory] [ArcTheory] [IntegrationTheory]

def curl (M : Tune) (j : Center) (i : Fin 2) :=
  dz 0 (fog (M.current j i 1)) - dz 1 (fog (M.current j i 0))

/-- Multiplier of the spin correction in the Schrödinger operator. -/
def spin (M : Tune) (j : Center) (i : Fin 2) :=
  (2*hZ^2/Round.kAct j i) • M.curl j i

/-- Force test. -/
def pull (M : Tune) (y : Song) (a : Fin 2) :=
  ∑ i, M.scale i.rev * (mass (∑ b, weave (y i 1 b) (dz a (M.voice i 1 b)))).re

def model (M : Tune) (j : Center) (g : Pitch) : Song :=
  fun i m b => sch ((m : ℕ) * Round.kAct j i) (M.potential g i) (M.voice i m b)

/-- Effective response specifications. A leading approximation holds
through any harmonic. In the fundamental we test the anti-self-adjoint
component at higher precision, against an explicit spin term. -/
structure Fidelity (M : Tune) (j : Center) (g : Pitch) (y : Song) : Prop
    extends Song.Sung y where
  leading (i m) :
    Price (verse m + 1.8*εVal) (y i m - M.model j g i m)
  fine (i) : Price (2*hVal + 3.5*τVal)
    (M.wronskian y i -
      wr (M.voice i 1) (kick (M.tilt i) (M.spin j i) (M.voice i 1)))

/-- Tests suffice to recover the response from the phase tests. -/
def Audible (M : Tune) (y : Song) : Prop :=
  (∀ i m, m ≠ 1 → y i m = 0) ∧
  ∀ p, Price p (M.phase y) → Price (p - 10*τVal) y

variable [Soft.LogTheory]

section
omit [Ridge]
variable {M : Tune} {y : Song} {g : Pitch}

lemma real_potential (M g i) : conj (potential M g i) = potential M g i := by
  apply Echo.real; unfold potential; tune_play []

lemma chord_potential (M g i) : Chord 0 (potential M g i) := by
  unfold potential; tune_play []

lemma Good.price_potential (h : M.Good) (p : Price 0 g) (i) :
    Price 0 (M.potential g i) := by
  unfold potential; tune_price [h,p]; tune_time

omit [ElemTheory] [ArcTheory] in
lemma Rev.wronskian (h : M.Rev) (f : Song.Rev y) (i) : Flag false (M.wronskian y i) := by
  unfold Tune.wronskian wr
  apply Echo.mass (v := true)
  unfold Song.Rev at f
  tune_play [h,f]

omit [ElemTheory] [ArcTheory] in
lemma Rev.phase (h : M.Rev) (f : Song.Rev y) : M.phase y = 0 := by
  funext i
  have e : Echo true false (∑ a, conj (M.voice i 1 a) * y i 1 a) := by
    unfold Song.Rev at f; tune_play [h,f]
  apply neg_eq_self.mp
  simpa only [Tune.phase, KC.conj_im] using congrArg KC.im e.mass.plus

lemma Rev.pull (h : M.Rev) (f : Song.Rev y) : M.pull y 1 = 0 := by
  unfold Tune.pull
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : Echo true true (∑ b, weave (y i 1 b) (dz 1 (M.voice i 1 b))) := by
    unfold Song.Rev at f; tune_play [h,f]
  rw [show (mass _).re = 0 from neg_eq_self.mp (by simpa using congrArg KC.re e.mass.minus.symm),
    mul_zero]

omit [ElemTheory] [ArcTheory] in
lemma Audible.quiet (u : M.Audible y) (h : M.Rev) (f : Song.Rev y) : y = 0 := by
  apply eq_of_price
  intro p
  rw [sub_zero]
  simpa using u.2 (p+10*τVal) (by rw [h.phase f]; exact .zero)

omit [Soft.LogTheory]

omit [ElemTheory] in
@[tune_rule] lemma Moving.wronskian {X Y} (h : Moving X) (f : Arc Y) (i) :
    Arc (fun t => (X t).wronskian (Y t) i) := by
  unfold Tune.wronskian wr; tune_play [h,f]

@[tune_rule] lemma Moving.pull {X Y} (h : Moving X) (f : Arc Y) :
    Arc (fun t => (X t).pull (Y t)) :=
  fun _ => by unfold Tune.pull; tune_play [h,f]

end

variable {M : Tune}

@[tune_rule] lemma Good.price_curl [Ridge.Valid] (h : M.Good) (j i) :
    Price 0 (M.curl j i) := by unfold curl; tune_price [h]; tune_time

@[tune_rule] lemma Good.price_spin [Ridge.Valid] (h : M.Good) (j i) :
    Price (2*hVal + 3*τVal) (M.spin j i) := by unfold spin; tune_price [h]; tune_time

lemma real_curl (M j i) : conj (curl M j i) = curl M j i := by
  apply Echo.real; unfold curl; tune_play []

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
