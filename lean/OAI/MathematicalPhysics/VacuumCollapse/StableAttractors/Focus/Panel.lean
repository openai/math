module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.World
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.DiagonalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Common calculus in the regular regions of the focused solution ([V] K2–5)

A panel holds the coefficient fields. Keep slow fields real from the
start; ignore fast harmonics on them, ignore means on the wave.
Assemble a wave pencil at an event, in unit scaling.
See `Pencil`.

Includes diagonal laws: for example when updating at tick z we
can feed a correction in the metric and settings through to the
pencil at mean harmonic (the effect there is independent of wave
and optical changes at that tick). Likewise for solving the
transports and forcing matching through overlaps.
See `Joint.mean`, `Joint.fast`, `Joint.eik`.
Two quadratic effects:
`Model.second` (circular leading wave; no quadratic interaction
at second harmonic in the second primal tick),
`Model.cross` (beat with the leader at high variation order).
Finally `Compiles` connects with the field-level equations
formalized on `Sheet` (see `Logbook`, `Scroll`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

open scoped Accelerate FastAdditive
set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil ER Rows Set Filter Topology

/-- Fields to assemble the wave pencil. They only matter on the working
patch. Mean metric `g`, ports `d`, phase and amplitude. -/
structure Panel where
  g : Tone → TenF
  d : Tone → Ink
  φ : Tone → ScalF
  a : Tone → Pt → Ten ℂ

namespace Panel

local notation "ι" => Complex.ofRealHom

/-- Part of the pencil from slow fields. -/
def cold (g : TenF) (d : Ink) (φ : ScalF) (p : ℝ) (x : Pt) : Pencil ℝ
  | .p => p
  | .port i => d x i
  | .G i => g x i
  | .G1 s i => grad4 g x s i
  | .G2 s t i => hes4 g x s t i
  | .q s => grad4 φ x s
  | .q1 s t => hes4 φ x s t
  | _ => 0

/-- Oscillatory part. -/
def hot (a : Pt → Ten ℂ) (k : ℤ) (x : Pt) : Pencil ℂ
  | .A i => a x i
  | .A1 s i => grad4 a x s i
  | .A2 s t i => hes4 a x s t i
  | .dot i => Complex.I * k * a x i
  | .dot1 s i => Complex.I * k * grad4 a x s i
  | .ddot i => Complex.I * k * (Complex.I * k * a x i)
  | _ => 0

variable (P : Panel)

/-- Pencil slot p is fixed: coefficient of `Rows.period`. -/
def p (t : Tone) : ℝ := if t = ⟨2, 2, false⟩ then 1 else 0

/-- Cold pencil with data at the given order (used at mean tones). -/
def mean (x : Pt) (t : Tone) : Pencil ℝ :=
  cold (P.g t) (P.d t) (P.φ t) (p t) x

/-- Slot values at a tone: cold at mean; hot otherwise. -/
def jet (x : Pt) (t : Tone) : Pencil ℂ :=
  if t.k = 0 then ι ∘ P.mean x t else hot (P.a t) t.k x

/-- Assemble all slots, all orders, at x. -/
def pen (x : Pt) : Pencil (Rows ℂ) := fun s => ⟨fun t => P.jet x t s⟩

/-- Wave equation residual. See `Pencil.wave` for deletion. -/
def wave (t : Tone) (x : Pt) : Ten ℂ := fun l => coef t ((P.pen x).wave l)

/-- Panel with amplitude cleared. -/
def mute : Panel := {P with a := 0}

/-- Eikonal residual. -/
def eik (t : Tone) (x : Pt) : ℂ := coef t ((P.pen x).eik)

/-- Base pencil. -/
def base (x : Pt) : Pencil ℝ := cold (P.g 0) (P.d 0) (P.φ 0) 0 x

def shift (r : Pt) : Panel :=
  ⟨fun t x => P.g t (x+r), fun t x => P.d t (x+r), fun t x => P.φ t (x+r), fun t x => P.a t (x+r)⟩

/-- Smooth through tick z at x; includes even the ignored harmonics. -/
structure Smooth (x : Pt) (z : Tick) : Prop where
  g (t : Tone) (_ : t.tick ≤ z) : CAt ⊤ (P.g t) x
  d (t : Tone) (_ : t.tick ≤ z) : CAt ⊤ (P.d t) x
  φ (t : Tone) (_ : t.tick ≤ z) : CAt ⊤ (P.φ t) x
  a (t : Tone) (_ : t.tick ≤ z) : CAt ⊤ (P.a t) x

/-! ### Basic jet computations -/

/-- Equality of jets to all orders (in use on smooth fields). -/
def Match {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Pt) (f g : Pt → E) : Prop := ∀ w : List (Fin 4), pds w f x = pds w g x

variable {P} {Q : Panel} {x : Pt} {t : Tone} {z : Tick} {S : Set Pt}

namespace Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Pt → E}

lemma refl (x : Pt) (f : Pt → E) : Match x f f := fun _ => rfl

lemma eq (h : f = g) : Match x f g := h ▸ refl _ _

lemma germ (h : f =ᶠ[𝓝 x] g) : Match x f g := (pds_congr · h)

lemma boundary (hf : CAt ⊤ f x) (hg : CAt ⊤ g x)
    (hx : x ∈ closure (interior S)) (h : EqOn f g S) :
    Match x f g :=
  fun w => pds_eq_boundary hx (by filter_upwards [self_mem_nhdsWithin] using fun _ hx => h hx) w
    (hf.lower le_top) (hg.lower le_top)

lemma symm (h : Match x f g) : Match x g f := fun _ => (h _).symm

lemma trans {v} (h : Match x f g) (k : Match x g v) : Match x f v :=
  fun _ => (h _).trans (k _)

lemma val (h : Match x f g) : f x = g x := h []
lemma grad (h : Match x f g) : grad4 f x = grad4 g x := funext fun i => h [i]
lemma hes (h : Match x f g) : hes4 f x = hes4 g x :=
  funext fun i => funext fun j => h [i, j]

lemma sub_zero (hf : CAt ⊤ f x) (hg : CAt ⊤ g x) (h : Match x f g) :
    Match x (f-g) 0 :=
  fun w => (pds_sub w (hf.lower le_top) (hg.lower le_top)).trans <|
    (sub_eq_zero.mpr (h _)).trans (pds_zero w).symm

end Match

section Jets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Pt → E}

lemma grad_shift (f : Pt → E) (x r : Pt) :
    grad4 (fun y => f (y+r)) x = grad4 f (x+r) :=
  funext fun i => congrFun (pds_comp_add_right [i] f r) x

lemma hes_shift (f : Pt → E) (x r : Pt) :
    hes4 (fun y => f (y+r)) x = hes4 f (x+r) :=
  funext fun i => funext fun j => congrFun (pds_comp_add_right [i, j] f r) x

lemma grad_sub (hf : CAt ⊤ f x) (hg : CAt ⊤ g x) :
    grad4 (f-g) x = grad4 f x - grad4 g x :=
  funext fun i => pds_sub [i] (hf.lower le_top) (hg.lower le_top)

lemma hes_sub (hf : CAt ⊤ f x) (hg : CAt ⊤ g x) :
    hes4 (f-g) x = hes4 f x - hes4 g x :=
  funext fun i => funext fun j => pds_sub [i, j] (hf.lower le_top) (hg.lower le_top)

lemma grad_zero : grad4 (0 : Pt → E) x = 0 := funext fun i => pds_zero [i]

lemma hes_zero : hes4 (0 : Pt → E) x = 0 := funext fun i => funext fun j => pds_zero [i, j]

end Jets

lemma cold_congr {g g' : TenF} {d d' : Ink} {φ φ' : ScalF} (u : ℝ)
    (hg : Match x g g') (hd : d x = d' x) (hp : Match x φ φ') :
    cold g d φ u x = cold g' d' φ' u x := by
  funext s; simp only [cold, hg.val, hd, hg.grad, hg.hes, hp.grad, hp.hes]

lemma hot_congr {a a' : Pt → Ten ℂ} (k : ℤ) (ha : Match x a a') :
    hot a k x = hot a' k x := by
  funext s; simp only [hot, ha.val, ha.grad, ha.hes]

lemma hot_zero (k : ℤ) : hot 0 k x = 0 := by
  funext s; cases s <;> simp [hot, grad_zero, hes_zero]

lemma cold_zero : cold 0 0 0 0 x = 0 := by
  funext s; cases s <;> simp [cold, grad_zero, hes_zero]

lemma cold_sub {g g' : TenF} {φ φ' : ScalF} (hg : CAt ⊤ g x) (hg' : CAt ⊤ g' x)
    (hp : CAt ⊤ φ x) (hp' : CAt ⊤ φ' x) (d d' : Ink) (u : ℝ) :
    cold g d φ u x - cold g' d' φ' u x = cold (g-g') (d-d') (φ-φ') 0 x := by
  funext s
  simp only [Pi.sub_apply, cold, grad_sub hg hg', hes_sub hg hg', grad_sub hp hp', hes_sub hp hp']
  cases s <;> simp only [sub_self]

lemma hot_sub {a b : Pt → Ten ℂ} (ha : CAt ⊤ a x) (hb : CAt ⊤ b x) (k : ℤ) :
    hot a k x - hot b k x = hot (a-b) k x := by
  funext s
  simp only [Pi.sub_apply, hot, grad_sub ha hb, hes_sub ha hb, mul_sub]
  cases s <;> simp only [sub_self]

lemma jet_shift (P : Panel) (x r : Pt) (t : Tone) :
    (P.shift r).jet x t = P.jet (x+r) t := by
  funext s
  simp only [jet]; split
  · simp only [Function.comp_apply, mean, cold, shift, grad_shift, hes_shift]
  · simp only [hot, shift, grad_shift, hes_shift]

lemma pen_shift (P : Panel) (x r : Pt) : (P.shift r).pen x = P.pen (x+r) :=
  funext fun _ => Rows.ext fun _ => congrFun (jet_shift ..) _

lemma wave_shift (P : Panel) (x r : Pt) (t : Tone) : (P.shift r).wave t x = P.wave t (x+r) := by
  unfold wave; rw [pen_shift]

lemma eik_shift (P : Panel) (x r : Pt) (t : Tone) : (P.shift r).eik t x = P.eik t (x+r) := by
  simp only [eik, pen_shift]

lemma Smooth.shift {r : Pt} (h : Smooth P (x+r) z) : Smooth (P.shift r) x z :=
  ⟨fun t ht => (h.g t ht).comp (f := fun y => y+r) x (contDiffAt_id.add contDiffAt_const),
   fun t ht => (h.d t ht).comp (f := fun y => y+r) x (contDiffAt_id.add contDiffAt_const),
   fun t ht => (h.φ t ht).comp (f := fun y => y+r) x (contDiffAt_id.add contDiffAt_const),
   fun t ht => (h.a t ht).comp (f := fun y => y+r) x (contDiffAt_id.add contDiffAt_const)⟩

lemma Smooth.mono (h : Smooth P x z) {y} (hy : y ≤ z) : Smooth P x y :=
  ⟨fun _ ht => h.g _ (ht.trans hy), fun _ ht => h.d _ (ht.trans hy),
    fun _ ht => h.φ _ (ht.trans hy), fun _ ht => h.a _ (ht.trans hy)⟩

lemma jet_mean (P : Panel) (x : Pt) (hm : t.k = 0) :
    P.jet x t = ι ∘ P.mean x t := ite_eq_left hm

lemma jet_hot (P : Panel) (x : Pt) (hm : t.k ≠ 0) :
    P.jet x t = hot (P.a t) t.k x := ite_eq_right hm

lemma jet_base (P : Panel) (x : Pt) : P.jet x 0 = ι ∘ P.base x := jet_mean _ _ rfl

lemma jet_congr
    (hg : t.k = 0 → Match x (P.g t) (Q.g t))
    (hd : t.k = 0 → P.d t x = Q.d t x)
    (hp : t.k = 0 → Match x (P.φ t) (Q.φ t))
    (ha : t.k ≠ 0 → Match x (P.a t) (Q.a t)) :
    P.jet x t = Q.jet x t := by
  unfold jet mean; split
  · rw [cold_congr _ (hg ‹_›) (hd ‹_›) (hp ‹_›)]
  · exact hot_congr _ (ha ‹_›)

lemma jet_silence (hm : t.k ≠ 0) (ha : Match x (P.a t) 0) : P.jet x t = 0 := by
  rw [jet_hot _ _ hm, hot_congr _ ha, hot_zero]

lemma jet_mean_sub (hm : t.k = 0) (hp : Smooth P x t.tick) (hq : Smooth Q x t.tick) :
    P.jet x t - Q.jet x t =
      ι ∘ cold (P.g t - Q.g t) (P.d t - Q.d t) (P.φ t - Q.φ t) 0 x := by
  rw [← cold_sub (hp.g t le_rfl) (hq.g _ le_rfl) (hp.φ t le_rfl) (hq.φ _ le_rfl) _ _ (p t),
    jet_mean _ _ hm, jet_mean _ _ hm]
  exact funext fun _ => (map_sub ι _ _).symm

lemma jet_hot_sub (hm : t.k ≠ 0) (hp : Smooth P x t.tick) (hq : Smooth Q x t.tick) :
    P.jet x t - Q.jet x t = hot (P.a t - Q.a t) t.k x := by
  rw [jet_hot _ _ hm, jet_hot _ _ hm, hot_sub (hp.a t le_rfl) (hq.a _ le_rfl)]

/-! ### Polynomial computations -/

lemma wave_congr (he : ∀ i : Tone, i.tick ≤ t.tick → P.jet x i = Q.jet x i) :
    P.wave t x = Q.wave t x :=
  funext fun l =>
    Pencil.wave.polyrel (EqThrough.poly t.tick) (fun _ => P.pen x) (Q.pen x)
      (fun s i hi => congrFun (he i hi) s) l t le_rfl

lemma eik_congr (he : ∀ i : Tone, i.tick ≤ t.tick → P.jet x i = Q.jet x i) :
    P.eik t x = Q.eik t x :=
  Pencil.eik.polyrel (EqThrough.poly t.tick) (fun _ => P.pen x) (Q.pen x)
    (fun s i hi => congrFun (he i hi) s) t le_rfl

lemma wave_base (P : Panel) (x : Pt) :
    P.wave 0 x = ι ∘ (P.base x).wave := by
  funext l
  change constantCoeff ((P.pen x).wave l) = ι _
  rw [Pencil.map_wave, Pencil.map_wave]
  exact congrArg (fun L : Pencil ℂ => L.wave l) (jet_base P x)

lemma eik_base (P : Panel) (x : Pt) : P.eik 0 x = ι (P.base x).eik := by
  change constantCoeff ((P.pen x).eik) = _
  rw [Pencil.map_eik, Pencil.map_eik]
  exact congrArg (fun L : Pencil ℂ => L.eik) (jet_base P x)

/-- Allowed tone support in the truncated algebra. -/
structure Allowed (s : Set Tone) : Prop where
  zero : 0 ∈ s
  mix {i j k : Tone} : i.Mix j k → i ∈ s → j ∈ s → k ∈ s

def Allowed.poly (s : Set Tone) (hs : Allowed s) (z : Tick) :
    PolyRel Empty ℂ (Rows ℂ) where
  rel _ _ a := ∀ t : Tone, t.tick ≤ z → t ∉ s → coef t a = 0
  zero _ _ _ _ := rfl
  rat q t _ h :=
    (show coef t (C (algebraMap ℚ ℂ q)) = 0 from ite_eq_right <| by rintro rfl; exact h hs.zero)
  add ha hb t ht hm := by simp [ha _ ht hm, hb _ ht hm]
  mul ha hb t ht hm := by
    rw [coef_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := Tone.mem_splits.mp hp
    by_cases hl : p.1 ∈ s
    · rw [hb _ (h.le_right.trans ht) (fun hx => hm (hs.mix h hl hx)), mul_zero]
    · rw [ha _ (h.le_left.trans ht) hl, zero_mul]

lemma Allowed.wave {s : Set Tone} (hs : Allowed s)
    (h : ∀ i : Tone, i.tick ≤ t.tick → i ∉ s → P.jet x i = 0)
    (ht : t ∉ s) : P.wave t x = 0 :=
  funext fun l =>
    Pencil.wave.polyrel (Allowed.poly _ hs t.tick) Empty.elim (P.pen x)
      (fun k i hi hm => congrFun (h i hi hm) k) l t le_rfl ht

lemma Allowed.eik {s : Set Tone} (hs : Allowed s)
    (h : ∀ i : Tone, i.tick ≤ t.tick → i ∉ s → P.jet x i = 0)
    (ht : t ∉ s) : P.eik t x = 0 :=
  Pencil.eik.polyrel (Allowed.poly _ hs t.tick) Empty.elim (P.pen x)
    (fun k i hi hm => congrFun (h i hi hm) k) t le_rfl ht

lemma Allowed.slow : Allowed {t | t.k = 0} :=
  ⟨rfl, fun h hi hj => h.k.symm.trans (by rw [hi, hj, add_zero])⟩

lemma silent_wave (hm : t.k ≠ 0)
    (ha : ∀ i : Tone, i.tick ≤ t.tick → i.k ≠ 0 → Match x (P.a i) 0) :
    P.wave t x = 0 :=
  Allowed.slow.wave (fun i hi hk => jet_silence hk (ha i hi hk)) hm

/-- Keep just the fields for the eikonal residual. -/
def strip (P : Panel) : Panel := {P with a := 0, d := 0}

lemma same_eik (hg : P.g = Q.g) (hp : P.φ = Q.φ) (x : Pt) (t : Tone) :
    P.eik t x = Q.eik t x := by
  have eg : (P.pen x).G = (Q.pen x).G := by
    refine funext fun i => Rows.ext fun k => ?_
    change P.jet x k (.G i) = Q.jet x k (.G i)
    simp only [jet, mean, ite_apply, Function.comp_apply, cold, hot, hg]
  have ep : (P.pen x).q = (Q.pen x).q := by
    refine funext fun i => Rows.ext fun k => ?_
    change P.jet x k (.q i) = Q.jet x k (.q i)
    simp only [jet, mean, ite_apply, Function.comp_apply, cold, hot, hp]
  simp only [eik, Pencil.eik, eg, ep]

lemma strip_eik (P : Panel) (x : Pt) (t : Tone) :
    P.strip.eik t x = P.eik t x := same_eik (P := P.strip) (Q := P) rfl rfl _ _

lemma fast_eik (hm : t.k ≠ 0) : P.eik t x = 0 := by
  rw [← strip_eik]
  exact Allowed.slow.eik (fun _ _ hk => jet_silence hk (.refl _ _)) hm

lemma strip_congr
    (hg : t.k = 0 → Match x (P.g t) (Q.g t))
    (hp : t.k = 0 → Match x (P.φ t) (Q.φ t)) :
    P.strip.jet x t = Q.strip.jet x t :=
  jet_congr (P := P.strip) (Q := Q.strip) hg (fun _ => rfl) hp (fun _ => .refl _ _)

lemma eik_local
    (hg : ∀ i : Tone, i.tick ≤ t.tick → i.k = 0 → Match x (P.g i) (Q.g i))
    (hp : ∀ i : Tone, i.tick ≤ t.tick → i.k = 0 → Match x (P.φ i) (Q.φ i)) :
    P.eik t x = Q.eik t x := by
  rw [← strip_eik, ← strip_eik Q]
  exact eik_congr fun i hi => strip_congr (hg i hi) (hp i hi)

/-!
### In the absence of waves, the phase doesn't register in the wave residual
-/

lemma mute_jet (ha : t.k ≠ 0 → Match x (P.a t) 0) :
    P.jet x t = P.mute.jet x t :=
  jet_congr (P := P) (Q := P.mute) (fun _ => .refl _ _) (fun _ => rfl)
    (fun _ => .refl _ _) ha

lemma mute_wave (ha : ∀ i : Tone, i.tick ≤ t.tick → i.k ≠ 0 → Match x (P.a i) 0) :
    P.wave t x = P.mute.wave t x :=
  wave_congr (fun i hi => mute_jet (ha i hi))

lemma mute_quiet (P : Panel) (x : Pt) : (P.mute.pen x).Quiet := by
  have h (s : Slot) (hs : ∀ t, P.mute.mean x t s = 0) : P.mute.pen x s = 0 := by
    refine Rows.ext fun t => ?_
    change P.mute.jet x t s = 0
    unfold jet; split
    · simp [hs]
    · simp [mute, hot_zero]
  constructor <;> funext <;> exact h _ (fun _ => rfl)

private lemma quiet_same {P Q : Pencil (Rows ℂ)}
    (hp : P.Quiet) (hq : Q.Quiet) (hs : P.slow = Q.slow) (hd : P.drive = Q.drive) :
    P.wave = Q.wave := by
  have hG : P.G = Q.G := funext fun i => congrFun hs (.g i)
  simp only [Pencil.wave, hp.regular, hq.regular, hp.ddot, hq.ddot, smul_zero, hs, hd, hG]

lemma mute_same (hg : P.g = Q.g) (hd : P.d = Q.d) (t : Tone) (x : Pt) :
    P.mute.wave t x = Q.mute.wave t x := by
  have h (s : Slot) (hs : ∀ t, P.mean x t s = Q.mean x t s) :
      P.mute.pen x s = Q.mute.pen x s := by
    refine Rows.ext fun i => ?_
    change P.mute.jet x i s = Q.mute.jet x i s
    unfold jet; split; exact congrArg ι (hs i); rfl
  unfold wave; rw [quiet_same (mute_quiet P x) (mute_quiet Q x)]
  · funext i; cases i <;> refine h _ (fun _ => ?_) <;> simp only [mean, cold, hg, hd]
  · funext i; refine h _ (fun _ => ?_); simp only [mean, cold, hd]

/-- Pencil of muted panel but with p cleared, since in this case
neither residual depends on p. Lets us use `Allowed` even with
supports excluding p's fixed tone. -/
private def brief (P : Panel) (x : Pt) : Pencil (Rows ℂ) :=
  fun s => if s = .p then 0 else P.mute.pen x s

private lemma brief_wave (P : Panel) (x : Pt) : (P.brief x).wave = (P.mute.pen x).wave := by
  refine quiet_same ?_ (mute_quiet ..) rfl rfl
  rcases mute_quiet P x with ⟨a, b, c, d, e, f⟩
  exact ⟨a, b, c, d, e, f⟩

/-- No slow contributions except at tone zero (through tick z). -/
structure Static (P : Panel) (x : Pt) (z : Tick) : Prop where
  g (t : Tone) (_ : t.tick ≤ z) (_ : t.k = 0) (_ : t ≠ 0) : Match x (P.g t) 0
  d (t : Tone) (_ : t.tick ≤ z) (_ : t.k = 0) (_ : t ≠ 0) : P.d t x = 0
  φ (t : Tone) (_ : t.tick ≤ z) (_ : t.k = 0) (_ : t ≠ 0) : Match x (P.φ t) 0

lemma Allowed.zero_set : Allowed {t | t = 0} := by
  refine ⟨rfl, ?_⟩
  rintro i j k h (rfl : i = _) (rfl : j = _)
  exact h.joint_eq.symm

private lemma Static.brief (h : Static P x z) (s : Slot) (i : Tone)
    (hi : i.tick ≤ z) (hne : i ≠ 0) : coef i (P.brief x s) = 0 := by
  unfold Panel.brief
  split
  · rfl
  rename_i hs
  by_cases hm : i.k = 0
  · change P.mute.jet x i s = 0
    rw [jet_mean _ _ hm, Function.comp_apply]
    change ι (cold (P.g i) (P.d i) (P.φ i) _ x s) = _
    rw [cold_congr (d' := 0) _ (h.g i hi hm hne) (h.d i hi hm hne) (h.φ i hi hm hne)]
    have : cold 0 0 0 (p i) x s = cold 0 0 0 0 x s := by
      cases s <;> first | rfl | exact (hs rfl).elim
    rw [this, cold_zero, Pi.zero_apply, map_zero]
  · exact congrFun (jet_silence (P := P.mute) hm (.refl _ _)) _

lemma Static.eik (h : Static P x z) (ht : t.tick ≤ z) (hne : t ≠ 0) : P.eik t x = 0 := by
  rw [same_eik (P := P) (Q := P.mute) rfl rfl x t]
  exact Pencil.eik.polyrel (Allowed.poly _ Allowed.zero_set z)
    Empty.elim (P.brief x) h.brief t ht hne

lemma Static.wave (h : Static P x z) (ht : t.tick ≤ z) (hne : t ≠ 0) :
    P.mute.wave t x = 0 := by
  funext l
  change coef t ((P.mute.pen x).wave l) = _
  rw [← brief_wave]
  exact Pencil.wave.polyrel (Allowed.poly _ Allowed.zero_set z)
    Empty.elim (P.brief x) h.brief l t ht hne

/-! ### Reality -/

lemma hot_star {a : Pt → Ten ℂ} (ha : CAt ⊤ a x) (k : ℤ) :
    hot (star a) (-k) x = star (hot a k x) := by
  have h (w : List (Fin 4)) : pds w (star a) x = star (pds w a x) :=
    pds_clm (starL' ℝ).toContinuousLinearMap w (ha.lower le_top)
  have hg : grad4 (star a) x = star (grad4 a x) := funext fun i => h [i]
  have hh : hes4 (star a) x = star (hes4 a x) := funext fun i => funext fun j => h [i, j]
  funext s
  simp only [Pi.star_apply, hot, hg, hh]
  cases s <;> simp

/-- Reality: opposite harmonics are conjugate (through tick z). -/
structure Actual (P : Panel) (x : Pt) (z : Tick) : Prop extends Smooth P x z where
  real (t : Tone) (_ : t.tick ≤ z) (_ : t.k ≠ 0) : Match x (P.a t.opp) (star (P.a t))

lemma Actual.jet_opp (h : Actual P x z) (ht : t.tick ≤ z) : P.jet x t.opp = star (P.jet x t) := by
  by_cases hm : t.k = 0
  · rw [Tone.opp_eq_self.mpr hm, jet_mean _ _ hm]; funext s; simp
  rw [jet_hot _ _ (by simpa using hm), jet_hot _ _ hm, Tone.k_opp, hot_congr _ (h.real t ht hm),
    hot_star (h.a t ht)]

private lemma Actual.invariant (h : Actual P x z) (s : Slot) :
    EqThrough z (Pencil.map dagger (P.pen x) s) (P.pen x s) := by
  intro i hi
  change star (P.jet x i.opp s) = _
  rw [h.jet_opp hi]
  exact star_star _

lemma Actual.wave_opp (h : Actual P x z) (ht : t.tick ≤ z) :
    P.wave t.opp x = star (P.wave t x) := by
  funext l; apply star_injective
  change coef t (dagger ((P.pen x).wave l)) = star (star _)
  rw [Pencil.map_wave, star_star]
  exact Pencil.wave.polyrel (EqThrough.poly z) (fun _ => Pencil.map dagger (P.pen x))
    (P.pen x) h.invariant l t ht

lemma Actual.wave_real (h : Actual P x z) (ht : t.tick ≤ z) (hm : t.k = 0) :
    P.wave t x = ι ∘ (fun l => (P.wave t x l).re) := by
  have he := h.wave_opp ht
  rw [Tone.opp_eq_self.mpr hm] at he
  exact funext fun l => (Complex.conj_eq_iff_re.mp (congrFun he.symm l)).symm

lemma Actual.eik_real (h : Actual P x z) (ht : t.tick ≤ z) : P.eik t x = ι (P.eik t x).re := by
  by_cases hm : t.k ≠ 0
  · simp [fast_eik hm]
  rw [not_ne_iff] at hm
  symm; apply Complex.conj_eq_iff_re.mp
  conv_lhs => rw [← Tone.opp_eq_self.mpr hm]
  change coef t (dagger (P.pen x).eik) = _
  rw [Pencil.map_eik]
  exact Pencil.eik.polyrel (EqThrough.poly z) (fun _ => Pencil.map dagger (P.pen x))
    (P.pen x) h.invariant t ht

/-! ### Diagonal laws -/

variable {B : Pencil ℝ}

/-- A real base pencil solving the reduced equation; eikonal equation not required. -/
structure Model (B : Pencil ℝ) : Prop where
  stand : B.Standing (invTen B.G) (normalizer B.G)
  pe : B.p = 0

/-- Clearing factor at a model, relative to acceleration normalization. -/
def scale (B : Pencil ℝ) : ℝ := Raw.det B.G * B.slow.den

/-- Contribution of an increment in the macro fields. -/
def rate (B : Pencil ℝ) (x : Pt) (h : TenF) (d : Ink) : Ten ℝ :=
  B.slow.linF (invTen B.G) (normalizer B.G) ((d x).input h x) - (d x).drive

/-- Transport operator in amplitude diagonal. -/
def trans (B : Pencil ℝ) (x : Pt) (a : Pt → Ten ℂ) : Ten ℂ :=
  Raw.det B.G ^ 3 • (Pencil.map ι B).transport (ι ∘ invTen B.G) (a x) (grad4 a x)

lemma Model.cold_diag (h : Model B) (x : Pt) (g : TenF) (d : Ink) (φ : ScalF) :
    B.waveDiag (invTen B.G) (normalizer B.G) (cold g d φ 0 x) =
      scale B • rate B x g d := by
  unfold Pencil.waveDiag
  rw [h.pe, zero_smul, add_zero, show (cold g d φ 0 x).dot = 0 from rfl,
    show (cold g d φ 0 x).dot1 = 0 from rfl, Pencil.transport_zero h.stand.inv, smul_zero, add_zero]
  rfl

lemma Model.hot_diag (h : Model B) (x : Pt) (a : Pt → Ten ℂ) (k : ℤ) :
    (Pencil.map ι B).waveDiag (ι ∘ invTen B.G) (ι (normalizer B.G)) (hot a k x) =
      (Complex.I * k) • trans B x a := by
  have hz : (hot a k x).slow = 0 := by funext i; cases i <;> rfl
  have hp : (Pencil.map ι B).p = 0 := (congrArg ι h.pe).trans (map_zero _)
  have hd : ι (Raw.det B.G) = Raw.det (Pencil.map ι B).G :=
    Raw.det.polyrel (mapPoly ι) (fun _ => B.G) (Pencil.map ι B).G (fun _ => rfl)
  unfold Pencil.waveDiag trans
  rw [hp, zero_smul, add_zero, hz, (Inp.linF_linear ..).map_zero,
    show (hot a k x).drive = 0 from rfl, sub_self, smul_zero, zero_add,
    show (hot a k x).dot = (Complex.I * k) • a x from rfl,
    show (hot a k x).dot1 = (Complex.I * k) • grad4 a x from rfl,
    Pencil.transport_smul (h.stand.map ι).inv, smul_comm,
    ← hd, ← map_pow]
  rw [Complex.ofRealHom_eq_coe, Complex.coe_smul]

lemma rate_congr {g g'} {d d' : Ink} (hg : Match x g g') (hd : d x = d' x) (B : Pencil ℝ) :
    rate B x g d = rate B x g' d' := by
  simp only [rate, Ports.input, hg.val, hd, hg.grad, hg.hes]

lemma rate_zero (B : Pencil ℝ) (x : Pt) : rate B x 0 0 = 0 := by
  have he : (0 : Ports ℝ).input 0 x = 0 := by
    rw [Ports.input, grad_zero, hes_zero]; funext i; cases i <;> rfl
  simp only [rate, Pi.zero_apply, he, (Inp.linF_linear ..).map_zero]
  exact sub_self _

lemma trans_congr {a a'} (ha : Match x a a') (B : Pencil ℝ) :
    trans B x a = trans B x a' := by
  simp only [trans, ha.val, ha.grad]

lemma Model.trans_zero (h : Model B) (x : Pt) : trans B x 0 = 0 := by
  rw [trans, grad_zero, Pi.zero_apply, Pencil.transport_zero (h.stand.map ι).inv, smul_zero]

/-- Two pencils with lower orders in common, at x. -/
structure Joint (P Q : Panel) (B : Pencil ℝ) (x : Pt) (z : Tick) : Prop extends Model B where
  left : Smooth P x z
  right : Smooth Q x z
  pos : z ≠ 0
  base : P.base x = B
  lower (t : Tone) (_ : t.tick < z) : P.jet x t = Q.jet x t

namespace Joint

variable (h : Joint P Q B x t.tick)
include h

private lemma ne : t ≠ 0 := mt Tone.tick_eq_zero.mpr h.pos

private lemma step {L : Pencil ℂ} (he : P.jet x t - Q.jet x t = L) (s : Slot) :
    Step t (P.pen x s) (Q.pen x s) (Pencil.map ι B s) (L s) :=
  ⟨fun i hi => congrFun (h.lower i hi) s,
    by rw [← h.base]; exact congrFun (jet_base ..) s, congrFun he s⟩

/-- Equation change at mean. In particular independent of the phase
and amplitude changes at the top tick. -/
lemma mean (hm : t.k = 0) :
    P.wave t x - Q.wave t x =
      ι ∘ (scale B • rate B x (P.g t - Q.g t) (P.d t - Q.d t)) := by
  funext l
  rw [← h.toModel.cold_diag x _ _ (P.φ t - Q.φ t), Function.comp_apply, Pencil.map_waveDiag]
  exact (Pencil.step_wave (h.stand.map ι) (ne h)
    (step h (jet_mean_sub hm h.left h.right)) l).delta

/-- Equation change at nonzero harmonic. -/
lemma fast (hm : t.k ≠ 0) :
    P.wave t x - Q.wave t x = (Complex.I * t.k) • trans B x (P.a t - Q.a t) := by
  rw [← h.toModel.hot_diag]
  exact funext fun l =>
    (Pencil.step_wave (h.stand.map ι) (ne h) (step h (jet_hot_sub hm h.left h.right)) l).delta

lemma mean_same (hm : t.k = 0)
    (hg : Match x (P.g t) (Q.g t)) (hd : P.d t x = Q.d t x) :
    P.wave t x = Q.wave t x := by
  apply sub_eq_zero.mp
  rw [h.mean hm, rate_congr (d' := 0)
    (hg.sub_zero (h.left.g t le_rfl) (h.right.g _ le_rfl)) (sub_eq_zero.mpr hd),
    rate_zero, smul_zero]
  exact funext fun _ => map_zero _

lemma fast_same (hm : t.k ≠ 0)
    (ha : Match x (P.a t) (Q.a t)) : P.wave t x = Q.wave t x := by
  apply sub_eq_zero.mp
  rw [h.fast hm, trans_congr (ha.sub_zero (h.left.a t le_rfl) (h.right.a _ le_rfl)),
    h.toModel.trans_zero, smul_zero]

/-- Eikonal change at mean (all there is by `fast_eik`). -/
lemma eik (hm : t.k = 0) (hn : Raw.quad (invTen B.G) B.q = 0) :
    P.eik t x - Q.eik t x =
      ι (Raw.det B.G *
        (2 * Raw.bil (invTen B.G) B.q (grad4 (P.φ t - Q.φ t) x) -
          Raw.quad ((P.g t - Q.g t) x) (Raw.mv (invTen B.G) B.q))) := by
  change _ = ι (B.eikDiag (invTen B.G)
    (cold (P.g t - Q.g t) (P.d t - Q.d t) (P.φ t - Q.φ t) 0 x))
  rw [Pencil.map_eikDiag]
  refine (Pencil.step_eik (h.stand.map ι).inv ?_ (ne h)
    (step h (jet_mean_sub hm h.left h.right))).delta
  rw [← map_zero ι, ← hn]
  symm
  exact Raw.quad.polyrel (mapPoly ι) 0 0
    (fun _ => invTen B.G) (ι ∘ invTen B.G) (fun _ => rfl)
    (fun _ => B.q) (ι ∘ B.q) (fun _ => rfl)

end Joint

/-! ### Circular polarization and quadratic beat term -/

/-- When nonzero, null phase and Lorenz. -/
structure Polar (g : Ten ℝ) (q : Four ℝ) (a : Ten ℂ) : Prop where
  null (_ : a ≠ 0) : Raw.quad (invTen g) q = 0
  lorenz : Raw.symC (ι ∘ invTen g) (ι ∘ q) a = 0

/-- Circular polarization. The zero DeWitt contraction is
complex bilinear here. -/
structure Spin (g : Ten ℝ) (q : Four ℝ) (a : Ten ℂ) : Prop
    extends Polar g q a where
  circle : Raw.deWitt (ι ∘ invTen g) a a = 0

open Pencil (lead beat side)

private lemma first {a : Pt → Ten ℂ} {k : ℤ} (hk : k = 1)
    (h : Polar B.G B.q (a x)) : B.FirstMode (hot a k x) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, h.null, h.lorenz⟩
  funext i; simp only [Pencil.dot, hot, hk, Int.cast_one, mul_one]; rfl

private lemma lead_first (h : Polar B.G B.q (P.a lead x)) :
    B.FirstMode ((P.pen x).atTone lead) := by
  change B.FirstMode (P.jet x lead)
  rw [jet_hot _ _ (by decide)]
  exact first rfl h

/-- Circular leader: second harmonic may be set to zero. -/
lemma Model.second (h : Model B) (hb : P.base x = B)
    (hp : Actual P x ⟨2, false⟩)
    (hs : Spin B.G B.q (P.a lead x))
    (ha : ∀ i : Tone, i.tick = ⟨2, false⟩ → i.k ≠ 0 → Match x (P.a i) 0)
    (ht : t.tick = ⟨2, false⟩) (hm : t.k ≠ 0) : P.wave t x = 0 := by
  let j := lead.joint lead
  have tk : j.k ≠ 0 := by decide
  have h0 : (P.pen x).atTone 0 = ι ∘ B := by rw [← hb]; exact jet_base ..
  -- By circularity the +2 harmonic equation contains only
  -- the diagonal contribution (here on zero amplitude).
  have e : P.wave j x = 0 := by
    have hw := Pencil.circular_wave h.stand h.pe h0 (lead_first hs.toPolar) hs.circle
    have hj : (P.pen x).atTone j = hot 0 j.k x := by
      rw [hot_zero]; exact jet_silence tk (ha j rfl tk)
    funext l
    refine (hw l).trans ?_
    rw [show lead.joint lead = j from rfl, hj]
    change (Pencil.map ι B).waveDiag _ _ _ _ = 0
    rw [h.hot_diag, h.trans_zero, smul_zero, Pi.zero_apply]
  have : t = j ∨ t = j.opp := by
    change t = ⟨2, 0, false⟩ ∨ t = ⟨0, 2, false⟩
    simp only [Tone.tick, Tone.n, Tick.mk.injEq] at ht
    unfold Tone.k at hm
    simp only [Tone.ext_iff, ht.2, and_true]
    omega
  rcases this with rfl | rfl
  · exact e
  · rw [hp.wave_opp (show j.tick ≤ _ from le_rfl), e, star_zero]

private lemma index {s : Tone} (ht : t.k = 0) (hd : t.δ = true)
    (hk : s.k = 1) (hs : s.tick = ⟨t.n - 1, true⟩) :
    ∃ n, t = beat n ∧ s = side n := by
  simp only [Tone.tick, Tone.n, Tick.mk.injEq] at hs
  unfold Tone.k at ht hk
  refine ⟨s.m, ?_⟩
  simp only [beat, side, Tone.ext_iff, hd, hs.2, and_true]
  omega

/-- Mean change law, allowing a change of variation amplitude
one step earlier. Here `t` is the target mean tone; `s` is the
+1 harmonic in that earlier variation tick. Only that harmonic
pair (+1 and −1) from the earlier change can contribute — by beating
with the primal order-one amplitudes. If Lorenz, the beat gives
a null source (`Collinear`). -/
lemma Model.cross (h : Model B) (hb : P.base x = B)
    (hp : Actual P x t.tick) (hq : Actual Q x t.tick)
    (hm : t.k = 0) (hd : t.δ = true)
    {s : Tone} (hk : s.k = 1) (hs : s.tick = ⟨t.n - 1, true⟩)
    (hl : Polar B.G B.q (P.a lead x))
    (hv : Polar B.G B.q (P.a s x - Q.a s x))
    (he : ∀ i : Tone, i.tick ≤ t.tick → (i.δ = false ∨ i.n + 1 < t.n) →
      P.jet x i = Q.jet x i) :
    P.wave t x - Q.wave t x =
      ι ∘ (scale B •
        (rate B x (P.g t - Q.g t) (P.d t - Q.d t) -
          accel B.G
            (Quartic.intensity B.G (P.a lead x) (P.a s x - Q.a s x) • Raw.symMul B.q B.q))) := by
  obtain ⟨n, rfl, rfl⟩ := index hm hd hk hs
  have hi : (side n).tick ≤ (beat n).tick := by
    rw [hs]; exact ⟨Nat.sub_le .., le_refl true⟩
  have hj : lead.tick ≤ (beat n).tick := by
    constructor
    · change 1 ≤ (n+1) + (n+1); omega
    · exact le_top (α := Bool)
  have hag : Pencil.BeatAgreement n (P.pen x) (Q.pen x) :=
    fun i hi => he i ⟨hi, le_top (α := Bool)⟩
  have h0 : (P.pen x).atTone 0 = ι ∘ B := by rw [← hb]; exact jet_base ..
  have ei : Pencil.beatDiff (P.pen x) (Q.pen x) (side n) =
      hot (P.a (side n) - Q.a (side n)) (side n).k x :=
    jet_hot_sub (by simp [hk]) (hp.toSmooth.mono hi) (hq.toSmooth.mono hi)
  have eo : Pencil.beatDiff (P.pen x) (Q.pen x) (side n).opp =
      star (Pencil.beatDiff (P.pen x) (Q.pen x) (side n)) := by
    change P.jet x _ - Q.jet x _ = star (P.jet x _ - Q.jet x _)
    rw [hp.jet_opp hi, hq.jet_opp hi, star_sub]
  funext l
  refine (Pencil.real_beat h.stand h.pe hag h0
    (jet_mean_sub hm hp.toSmooth hq.toSmooth) (lead_first hl)
    (by rw [ei]; exact first hk hv)
    (hp.jet_opp hj) eo l).trans ?_
  rw [h.cold_diag, ei, smul_sub]
  rfl

/-! ### Compiling a panel

If the fields are represented as Sheets, applying `outer` and then
evaluating agrees with `jet`. This even holds as germs.
-/

/-- Inputs to the unit-scaled pencil. -/
structure SetUp where
  G : Ten Sheet
  D : Ports Sheet
  φ : Sheet
  A : Ten Sheet

def SetUp.pen (U : SetUp) := outer U.D U.G U.φ U.A

structure Compiles (P : Panel) (U : SetUp) (x : Pt) (z : Tick) : Prop
    extends Smooth P x z where
  metric (t : Tone) (_ : t.tick ≤ z) (l : IdS) :
    coef t (U.G l) =ᶠ[𝓝 x] if t.k = 0 then (fun y => ι (P.g t y l)) else 0
  ink (t : Tone) (_ : t.tick ≤ z) (l : Port) :
    coef t (U.D l) =ᶠ[𝓝 x] if t.k = 0 then (fun y => ι (P.d t y l)) else 0
  phase (t : Tone) (_ : t.tick ≤ z) :
    coef t U.φ =ᶠ[𝓝 x] if t.k = 0 then ι ∘ P.φ t else 0
  amp (t : Tone) (_ : t.tick ≤ z) (l : IdS) :
    coef t (U.A l) =ᶠ[𝓝 x] if t.k = 0 then 0 else fun y => P.a t y l

namespace Compiles

/-- Slotted coefficient jets: differentiate through linear selection.
Used also with zero CLMs (for omitted harmonics). -/
private lemma pick {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pt → E} (hf : CAt ⊤ f x)
    (L L' : E →L[ℝ] ℂ) {c : Prop} [Decidable c]
    {g} (hg : g =ᶠ[𝓝 x] if c then L ∘ f else L' ∘ f) (w : List (Fin 4)) :
    pds w g =ᶠ[𝓝 x] fun y => if c then L (pds w f y) else L' (pds w f y) := by
  refine (pds_congr_ev w hg).trans ?_
  filter_upwards [CAt.ev_nat (n := w.length) (hf.lower le_top)] with y hy
  split <;> exact pds_clm _ w hy

variable {U : SetUp} (h : Compiles P U x z) (ht : t.tick ≤ z)
include h ht

lemma slot (s : Slot) : coef t (U.pen s) =ᶠ[𝓝 x] fun y => P.jet y t s := by
  have hg (l : IdS) := pick (h.g t ht) (Complex.ofRealCLM.comp (.proj l)) 0 (h.metric t ht l)
  have hp := pick (h.φ t ht) Complex.ofRealCLM 0 (h.phase t ht)
  have ha (l : IdS) := pick (h.a t ht) 0 (.proj l) (h.amp t ht l)
  have dot (l : IdS) (w) (F : ℂ → ℂ) (hz : F 0 = 0) :
      F ∘ pds w (coef t (U.A l)) =ᶠ[𝓝 x]
        fun y => if t.k = 0 then 0 else F (pds w (P.a t) y l) := by
    refine ((ha l w).fun_comp F).trans (Eventually.of_forall fun y => ?_)
    split
    · exact hz
    · rfl
  simp only [SetUp.pen, outer, pencil, jet, ite_apply, Function.comp_apply, mean, cold, hot,
    Pi.zero_apply, zero_mul, sub_zero, mul_zero]
  cases s <;> simp only [coef_angDer, map_zero]
  case p =>
    refine Eventually.of_forall fun y => ?_
    by_cases h : t = ⟨2, 2, false⟩
    · have : t.k = 0 := by rw [h]; rfl
      simp only [period, coef_oneAt, ite_eq_left h, ite_eq_left this, p, map_one, Pi.one_apply]
    · simp [period, p, h]
  case port l =>
    refine (h.ink t ht l).trans (Eventually.of_forall fun _ => ?_)
    split <;> rfl
  case G l => exact hg l []
  case G1 i l => exact hg l [i]
  case G2 i j l => exact hg l [i, j]
  case q i => exact hp [i]
  case q1 i j => exact hp [i, j]
  case A l => exact ha l []
  case A1 i l => exact ha l [i]
  case A2 i j l => exact ha l [i, j]
  case dot l => exact dot l [] ((Complex.I * t.k) * ·) (mul_zero _)
  case ddot l => exact dot l [] (fun a => Complex.I * t.k * (Complex.I * t.k * a)) (by simp)
  case dot1 i l => exact dot l [i] ((Complex.I * t.k) * ·) (mul_zero _)

omit ht in
private lemma slots : ∀ᶠ y in 𝓝 x, ∀ s : Slot,
    EqThrough z (Pencil.map (atPtHom y) U.pen s) (P.pen y s) := by
  rw [eventually_all]
  intro s
  filter_upwards [(Finset.eventually_all z.through).mpr
    (fun _ hi => h.slot (Tick.mem_through.mp hi) s)] with y hy
  exact fun i hi => hy i (Tick.mem_through.mpr hi)

lemma wave : (fun y l => coef t (U.pen.wave l) y) =ᶠ[𝓝 x] P.wave t := by
  filter_upwards [h.slots] with y hy
  funext l
  change coef t (atPtHom y (U.pen.wave l)) = _
  rw [Pencil.map_wave]
  exact Pencil.wave.polyrel (EqThrough.poly z)
    (fun _ => Pencil.map (atPtHom y) U.pen) (P.pen y) hy l t ht

lemma eik : coef t U.pen.eik =ᶠ[𝓝 x] P.eik t := by
  filter_upwards [h.slots] with y hy
  change coef t (atPtHom y U.pen.eik) = _
  rw [Pencil.map_eik]
  exact Pencil.eik.polyrel (EqThrough.poly z)
    (fun _ => Pencil.map (atPtHom y) U.pen) (P.pen y) hy t ht

end Compiles

end Panel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
