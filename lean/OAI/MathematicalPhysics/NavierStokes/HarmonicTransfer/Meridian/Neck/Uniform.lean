module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.NetworkPolynomialAndStaticTests

/-!
# Underflow and the uniform network tests

If all samples (defined by weak inequalities) with a given feature NI
and infinitesimal pass a test (a strict inequality), then for some fat
radius all samples with that feature ≤ the radius in magnitude pass.
Similarly for polylogarithmic scales.

Also works in families with varying Scale (for the network tests we need
a single positive real radius usable in each scale). Use saturation of
representatives, which include the scale parameter. So we require **uniform**
NI, i.e., the representative of each operation must be given by a single
formula across scales.

Here we give a relative formulation with representable predicates,
to handle more complex tests. We use this to reduce the network tests at
all sufficiently small fat radii (uniformly in the scale) to verification
just at infinitesimal radius. Underflow in easier, fixed-scale cases will
also be useful when inserting polynomial patches and enabling edits of
the terminal loop.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set
open scoped FastNormed FastCol FastAv

namespace Sat
section

/-! ## Representable predicates -/

/-- Family of configurations `X`. Each has an associated scale.
Raw sequences can encode configurations; then the tag must read out
the scale parameter. -/
structure Universe (X : Type) where
  scale : X → Scale
  Raw : Type
  tag : ℕ → Raw → ℝ
  reads : (ℕ → Raw) → X → Prop
  reads_tag {w x} : reads w x → ∀ i, tag i (w i) = (scale x).n i

variable {X : Type}

/-- Predicate imposed by a countable intersection of internal conditions
on representatives (the condition only needs to express the predicate
on sequences that read out configurations). This includes weak inequalities
of measured observables. -/
def Weak (U : Universe X) (p : X → Prop) : Prop :=
  ∃ r, NClosed r ∧ ∀ w x, U.reads w x → (r w ↔ p x)

def Strict (U : Universe X) (p : X → Prop) : Prop := Weak U fun x => ¬p x

abbrev Observable (U : Universe X) := (x : X) → letI := U.scale x; 𝓡

/-- The varying-scale version of NI. -/
def Measured (U : Universe X) (f : Observable U) : Prop :=
  ∃ F : ℕ → U.Raw → ℝ, ∀ w x, U.reads w x →
    letI := U.scale x; Represents (fun i => F i (w i)) (f x)

variable {U : Universe X} {p q : X → Prop}

lemma Weak.congr (h : Weak U p) (e : ∀ x, p x ↔ q x) : Weak U q :=
  (funext fun x => propext (e x)) ▸ h

lemma Weak.and (h : Weak U p) (g : Weak U q) : Weak U (fun x => p x ∧ q x) := by
  obtain ⟨_, hp, e⟩ := h
  obtain ⟨_, hq, f⟩ := g
  exact ⟨_, hp.and hq, fun v x hv => and_congr (e v x hv) (f v x hv)⟩

lemma Weak.or (h : Weak U p) (g : Weak U q) : Weak U (fun x => p x ∨ q x) := by
  obtain ⟨_, hp, e⟩ := h
  obtain ⟨_, hq, f⟩ := g
  exact ⟨_, hp.or hq, fun v x hv => or_congr (e v x hv) (f v x hv)⟩

lemma Strict.and (h : Strict U p) (g : Strict U q) : Strict U (fun x => p x ∧ q x) :=
  (Weak.or h g).congr (fun _ => not_and_or.symm)

lemma Strict.or (h : Strict U p) (g : Strict U q) : Strict U (fun x => p x ∨ q x) :=
  (Weak.and h g).congr (fun _ => not_or.symm)

lemma Strict.imp (h : Weak U p) (g : Strict U q) : Strict U (fun x => p x → q x) :=
  (Weak.and h g).congr (fun _ => Classical.not_imp.symm)

lemma Weak.all {p : X → ℕ → Prop} (h : ∀ n, Weak U fun x => p x n) :
    Weak U (fun x => ∀ n, p x n) := by
  choose r hr e using h
  exact ⟨_, NClosed.forall_countable hr,
    fun v x hv => forall_congr' fun n => e n v x hv⟩

variable {f g : Observable U}

lemma Measured.binary (hf : Measured U f) (hg : Measured U g)
    (op : ℝ → ℝ → ℝ) {k : Observable U}
    (h : ∀ x, letI := U.scale x; ∀ a b, Represents a (f x) → Represents b (g x) →
      Represents (fun i => op (a i) (b i)) (k x)) :
    Measured U k := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun i v => op (F i v) (G i v), fun w x hw => h x _ _ (hF w x hw) (hG w x hw)⟩

lemma Measured.unary (hf : Measured U f)
    (op : ℝ → ℝ) {k : Observable U}
    (h : ∀ x, letI := U.scale x; ∀ a, Represents a (f x) → Represents (fun i => op (a i)) (k x)) :
    Measured U k :=
  hf.binary hf (fun a _ => op a) (fun x _ _ ha _ => h x _ ha)

lemma Measured.add (hf : Measured U f) (hg : Measured U g) :
    Measured U fun x => letI := U.scale x; f x + g x :=
  hf.binary hg (· + ·) (fun x _ _ => letI := U.scale x; Represents.add)

lemma Measured.mul (hf : Measured U f) (hg : Measured U g) :
    Measured U fun x => letI := U.scale x; f x * g x :=
  hf.binary hg (· * ·) (fun x _ _ => letI := U.scale x; Represents.mul)

lemma Measured.sub (hf : Measured U f) (hg : Measured U g) :
    Measured U fun x => letI := U.scale x; f x - g x :=
  hf.binary hg (· - ·) (fun x _ _ => letI := U.scale x; Represents.sub)

lemma Measured.max (hf : Measured U f) (hg : Measured U g) :
    Measured U fun x => letI := U.scale x; max (f x) (g x) :=
  hf.binary hg Max.max (fun x _ _ => letI := U.scale x; Represents.max)

lemma Measured.neg (hf : Measured U f) :
    Measured U fun x => letI := U.scale x; -f x :=
  hf.unary (-·) (fun x _ ha => letI := U.scale x; ha.neg)

lemma Measured.abs (hf : Measured U f) :
    Measured U fun x => letI := U.scale x; |f x| :=
  hf.unary (|·|) (fun x _ ha => letI := U.scale x; ha.abs)

lemma Measured.pow (hf : Measured U f) (n : ℕ) :
    Measured U fun x => letI := U.scale x; (f x) ^ n :=
  hf.unary (· ^ n) (fun x _ ha => letI := U.scale x; ha.pow n)

lemma Measured.inv (hf : Measured U f)
    (hn : ∀ x, letI := U.scale x; f x ≠ 0) :
    Measured U fun x => letI := U.scale x; (f x)⁻¹ :=
  hf.unary (·⁻¹) (fun x _ ha => letI := U.scale x; ha.inv (hn x))

lemma Measured.logN :
    Measured U fun x => letI := U.scale x; clogN := by
  refine ⟨fun i v => Real.log (U.tag i v), ?_⟩
  intro w x h
  let := U.scale x
  simp_rw [U.reads_tag h]
  exact represents_clogN

lemma Measured.num (n : ℕ) [n.AtLeastTwo] :
    Measured U fun x => letI := U.scale x; ofNat(n) :=
  ⟨fun _ _ => ofNat(n), fun _ x _ => letI := U.scale x; Represents.natCast n⟩

/-!
### Weak inequalities are weak predicates

The key point: vanishing is captured by countably many conditions, even
as the scale varies. This is why we track the tag on representatives.
-/

private lemma rapid [Scale] (w : ℕ → ℝ) :
    Rapid w ↔ ∀ n : ℕ, Ev i, ‖w i‖ ≤ Scale.n i ^ (-(n : ℝ)) := by
  rw [rapid_iff_le_scalePower]
  refine ⟨fun h n => h _, fun h a => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  exact (h n).mono fun i hi => hi.trans
    (scalePower_mono (neg_le.mp hn.le) i)

lemma Weak.zero (hf : Measured U f) : Weak U fun x => letI := U.scale x; f x = 0 := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨_, NClosed.forall_countable (fun n : ℕ =>
    NClosed.ev (fun i y => ‖F i y‖ ≤ U.tag i y ^ (-(n : ℝ)))), ?_⟩
  intro w x h
  let := U.scale x
  change _ ↔ f x = 0
  simpa only [rapid, U.reads_tag h] using (hF w x h).zero_iff.symm

lemma Weak.eq (hf : Measured U f) (hg : Measured U g) : Weak U fun x => f x = g x :=
  (Weak.zero (hf.sub hg)).congr fun x => letI := U.scale x; sub_eq_zero

lemma Weak.le (hf : Measured U f) (hg : Measured U g) :
    Weak U fun x => letI := U.scale x; f x ≤ g x :=
  (Weak.eq (hf.max hg) hg).congr fun x => letI := U.scale x; max_eq_right_iff

lemma Strict.lt (hf : Measured U f) (hg : Measured U g) :
    Strict U fun x => letI := U.scale x; f x < g x :=
  (Weak.le hg hf).congr fun x => letI := U.scale x; not_lt.symm

/-! ### Capturing smallness -/

section
variable [Scale]

private theorem base_gt (v : VScale) : 1 < v.base :=
  one_lt_two.trans_le v.base_two

def radius (v : VScale) (n : ℕ) := (v.base ^ (n + 1))⁻¹

private theorem small_iff (v : VScale) (a : 𝓡) : ¬v.le 1 a ↔ ∀ n, |a| ≤ radius v n := by
  have hv := base_gt v
  have hv' := zero_lt_one.trans hv
  simp only [VScale.rule, abs_one, not_exists, not_le, radius]
  constructor
  · intro h n
    rw [← one_div, le_div_iff₀' (pow_pos hv' _)]
    exact (h _).le
  · intro h n
    calc
      v.base ^ n * |a| ≤ v.base ^ n * (v.base ^ (n + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (h n) (pow_pos hv' _).le
      _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (pow_pos hv' _)]
        exact pow_lt_pow_right₀ hv n.lt_succ_self

end

lemma radius_props [Scale] (v : VScale) (n : ℕ) :
    radius v n ∈ Ioo (0 : 𝓡) 1 ∧ v.le 1 (radius v n) := by
  have hv := base_gt v
  have hp := pow_pos (zero_lt_one.trans hv) (n + 1)
  have hr := inv_pos.mpr hp
  exact ⟨⟨hr, inv_lt_one_of_one_lt₀ (one_lt_pow₀ hv (by omega))⟩,
    VScale.rule.mpr ⟨n + 1, by rw [abs_one, radius, abs_of_pos hr, mul_inv_cancel₀ hp.ne']⟩⟩

lemma Measured.radius (v : VScale) (n : ℕ) :
    Measured U fun x => letI := U.scale x; radius v n := by
  have b : Measured U fun x => letI := U.scale x; v.base := by
    cases v
    · exact .num 2
    · exact .logN
  exact (b.pow _).inv fun x =>
    letI := U.scale x; pow_ne_zero _ (zero_lt_one.trans (base_gt v)).ne'

lemma Weak.tiny (hf : Measured U f) :
    Weak U fun x => letI := U.scale x; f x ≺ₚ 1 :=
  (Weak.all fun n => Weak.le hf.abs (.radius .poly n)).congr fun x =>
    letI := U.scale x; (small_iff .poly (f x)).symm

lemma Strict.substantial (hf : Measured U f) :
    Strict U fun x => letI := U.scale x; 1 ≼ₚ f x :=
  Weak.tiny hf

/-! ## Underflow via saturation -/

/-- A countably closed model matching `s` via the read relation.
This means there is a set of representative sequences, defined by
countably many internal conditions, such that each member encodes
some configuration in `s`, and every configuration in `s` is encoded. -/
def Compact (U : Universe X) (s : Set X) : Prop :=
  ∃ k, NClosed k ∧
    (∀ w, k w → ∃ x ∈ s, U.reads w x) ∧
    ∀ x ∈ s, ∃ w, k w ∧ U.reads w x

variable {s : Set X}

lemma sat {p : ℕ → X → Prop} (hs : Compact U s) (h : ∀ n, Weak U (p n))
    (g : ∀ n, ∃ x ∈ s, ∀ m ≤ n, p m x) :
    ∃ x ∈ s, ∀ n, p n x := by
  obtain ⟨k, hk, down, up⟩ := hs
  choose r hr e using h
  obtain ⟨w, hw⟩ := saturation (fun n => hk.and (hr n)) (by
    intro n
    obtain ⟨x, hx, h⟩ := g n
    obtain ⟨w, hw, hx'⟩ := up x hx
    exact ⟨w, fun m hm => ⟨hw, (e m _ _ hx').mpr (h m hm)⟩⟩)
  obtain ⟨x, hx, hx'⟩ := down w (hw 0).1
  exact ⟨x, hx, fun n => (e n w x hx').mp (hw n).2⟩

/-- On a countably compact set, suppose we have a measured feature `f`, and a
strict test which works whenever `f` is sufficiently small in the sense "smaller
than every threshold" (either ordinary scale or polylog). Then it works whenever
`f` is at most one particular threshold in size. -/
theorem underflow (v : VScale) (hs : Compact U s) (hf : Measured U f) (hp : Strict U p)
    (h : ∀ x ∈ s, letI := U.scale x; ¬v.le 1 (f x) → p x) :
    ∃ n, ∀ x ∈ s, letI := U.scale x; |f x| ≤ radius v n → p x := by
  by_contra! bad
  obtain ⟨x, hx, g⟩ := sat hs (fun n => (Weak.le hf.abs (.radius v n)).and hp) (by
    intro n
    obtain ⟨x, hx, hl, hn⟩ := bad n
    let := U.scale x
    refine ⟨x, hx, fun m hm => ⟨hl.trans ?_, hn⟩⟩
    have hv := base_gt v
    exact inv_anti₀ (pow_pos (zero_lt_one.trans hv) _)
      (pow_le_pow_right₀ hv.le (Nat.succ_le_succ hm)))
  let := U.scale x
  exact (g 0).2 (h x hx ((small_iff v _).mpr fun n => (g n).1))

/-! Fixed-scale case, on usual compact sets. -/

section
variable [sc : Scale] {Y : Type} [Model X (fun _ => Y)]

abbrev here (S : Set X) : Universe X where
  scale _ := sc
  Raw := Y
  tag i _ := Scale.n i
  reads w x := x ∈ S ∧ Represents w x
  reads_tag _ _ := rfl

lemma measured_here {f : X → 𝓡} (hf : NearlyInternalOn f s) : Measured (here s) f := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨F, fun _ _ h => hF h.1 h.2⟩

lemma compact_here (hs : KSet s) : Compact (here s) s := by
  obtain ⟨k, hk, rfl⟩ := hs
  refine ⟨_, NClosed.ev (fun i x => x ∈ k i), ?_, ?_⟩
  · intro w hw
    obtain ⟨x, h⟩ := hk w hw
    exact ⟨x, ⟨w, hw, h⟩, ⟨w, hw, h⟩, h⟩
  · rintro x ⟨w, hw, h⟩
    exact ⟨w, hw, ⟨w, hw, h⟩, h⟩

theorem underflow_here (v : VScale) (hs : KSet s) {f : X → 𝓡} (hf : NearlyInternalOn f s)
    (hp : Strict (here s) p)
    (h : ∀ x ∈ s, ¬v.le 1 (f x) → p x) :
    ∃ δ ∈ Ioo (0 : 𝓡) 1, v.le 1 δ ∧ ∀ x ∈ s, |f x| ≤ δ → p x := by
  obtain ⟨n, hn⟩ := underflow v (compact_here hs) (measured_here hf) hp h
  exact ⟨_, (radius_props v n).1, (radius_props v n).2, hn⟩
end

end

/-!
## Uniform radius by saturation over sampled configurations

We use as raw data the inputs needed for
the tests (radius, position, stream sample, circle vector and label tangent).
To that we adjoin the scale number (for convenience implemented by adjoining
a whole sequence in each slot and reading it on the diagonal). We arrange a
compact box containing all limited data. What remains after that is to
reify our predicates in this universe.
-/

structure Seed where
  sc : Scale
  data : letI := sc; Fin 10 → 𝓡

abbrev Raw := Scale × (Fin 10 → ℝ)

abbrev world : Universe Seed where
  scale := Seed.sc
  Raw := Raw
  tag i a := a.1.n i
  reads w x :=
    letI := x.sc
    (∀ i, (w i).1.n i = x.sc.n i) ∧ Represents (fun i => (w i).2) x.data
  reads_tag h := h.1

def valid (w : ℕ → Raw) :=
  (∀ m : ℕ, Ev i, (m : ℝ) ≤ (w i).1.n i) ∧
  Ev i, ‖(w i).2‖ ≤ Real.log ((w i).1.n i)

lemma seed_of {w} (h : valid w) : ∃ x, world.reads w x := by
  let sc : Scale := {
    n := fun i => (w i).1.n i
    two := fun i => (w i).1.two i
    huge := fun m => by
      obtain ⟨k, hk⟩ := exists_nat_gt m
      exact (h.1 k).mono fun _ => hk.le.trans
    integral := fun i => (w i).1.integral i }
  have hp : PolyGrowth (fun i => (w i).2) :=
    represents_clogN.poly.mono (h.2.mono fun _ hi => hi.trans (le_abs_self _))
  obtain ⟨d, hd⟩ := (poly_iff_represents (X := Fin 10 → 𝓡)).mp hp
  exact ⟨⟨sc, d⟩, fun _ => rfl, hd⟩

def seeds : Set Seed := {x | ∃ w, valid w ∧ world.reads w x}

lemma compact_seeds : Compact world seeds := by
  refine ⟨valid, ?_, ?_, fun _ h => h⟩
  · exact (NClosed.forall_countable fun m : ℕ =>
      NClosed.ev (fun i v => (m : ℝ) ≤ (v : Raw).1.n i)).and
      (NClosed.ev (fun i (v : Raw) => ‖v.2‖ ≤ Real.log (v.1.n i)))
  · intro w hw
    obtain ⟨x, hx⟩ := seed_of hw
    exact ⟨x, ⟨w, hw, hx⟩, hx⟩

lemma in_seeds [sc : Scale] {d : Fin 10 → 𝓡}
    (h : Limited d) : Seed.mk sc d ∈ seeds := by
  obtain ⟨w, hw⟩ := exists_represents d
  have hlt : cmag d < clogN := by actrop [h]
  exact ⟨fun i => (sc, w i),
    ⟨fun m => Scale.huge m, (hw.cmag.lt represents_clogN hlt).mono fun _ hi => hi.le⟩,
    fun _ => rfl, hw⟩

/-! Reify the operations in the network tests. -/

abbrev seedR (x : Seed) := x.data 0
abbrev seedX (x : Seed) := (x.data 1, x.data 2)
abbrev seedS (x : Seed) := (x.data 3, x.data 4, x.data 5)
abbrev seedU (x : Seed) := (x.data 6, x.data 7)
abbrev seedV (x : Seed) := (x.data 8, x.data 9)

lemma measData (i : Fin 10) : Measured world fun x => x.data i :=
  ⟨fun _ y => y.2 i, fun _ x h => letI := x.sc; h.2 i⟩

lemma meas0 : Measured world (fun x => letI := x.sc; 0) :=
  ⟨fun _ _ => 0, fun _ x _ => letI := x.sc; Represents.zero⟩

lemma meas1 : Measured world (fun x => letI := x.sc; 1) :=
  ⟨fun _ _ => 1, fun _ x _ => letI := x.sc; Represents.one⟩

lemma measPi : Measured world (fun x => letI := x.sc; cpi) :=
  ⟨fun _ _ => Real.pi, fun _ x _ => letI := x.sc; represents_cpi⟩

lemma measχ : Measured world (fun x => letI := x.sc; χ) :=
  Measured.logN.unary (|·| ^ (-1 / 6 : ℝ)) fun x _ h => letI := x.sc; h.crpow clogN_pos.ne' _

lemma measSqrt {f} (h : Measured world f) :
    Measured world (fun x => letI := x.sc; csqrt (f x)) :=
  h.unary Real.sqrt (fun x _ => letI := x.sc; Represents.csqrt)

lemma meas_normer : Measured world (fun x => letI := x.sc; normer) := by
  simp only [normer, weight_zero]
  have m := Measured.num (U := world) 16
  exact (m.mul ((m.pow 2).pow 8)).inv fun x => by
    let := x.sc; positivity

lemma inv_num (n : ℕ) [n.AtLeastTwo] :
    Measured world (fun x => letI := x.sc; (ofNat(n) : 𝓡)⁻¹) :=
  (Measured.num n).inv fun x => letI := x.sc; OfNat.ofNat_ne_zero n

-- Close representability goals for formulas, traversing logic and arithmetic.
local macro "measure" : tactic =>
  `(tactic| simp (maxDischargeDepth := 100) only [
    Strict.and, Strict.or, Strict.lt, Strict.substantial, Strict.imp,
    Weak.and, Weak.le, Weak.eq, Weak.tiny,
    Measured.mul, Measured.sub, Measured.pow, Measured.add, Measured.neg, Measured.abs,
    Measured.max, inv_num, measSqrt, meas0, meas1, Measured.num, meas_normer, measPi, measχ,
    measData, *])

lemma dEz [Scale] (x : Plane) :
    dirDerivWithin univ (0, 1) e x = ((x.2 - 1) ^ 2 - 9) + (x.2 - 2) * (2 * (x.2 - 1)) := by
  unfold e; chain_cd; ring

local notation "M(" f ")" => Measured world fun x => @f (Seed.sc x) (seedX x)

lemma parts : M(d) ∧ M(ρ) ∧ M(P) ∧ M(Pa) ∧ M(Pz) := by
  have hd : M(d) := by unfold d; measure
  have hj : M(j) := by unfold j; measure
  have he : M(e) := by unfold e; measure
  have hb : M(b) := by unfold b; measure
  have hq : M(square) := by unfold square; measure
  have hw : M(weight) := by unfold weight; measure
  have hl : M(lead) := by unfold lead; measure
  have ht : M(tail) := by unfold tail; measure
  simp only [P, Pa_eq, Pz_eq, dBz, dEz, ρ, rad, rsq]
  refine ⟨hd, ?_, ?_, ?_, ?_⟩ <;> measure

lemma strict_ready : Strict world (fun x => letI := x.sc;
    csqrt χ ≤ seedR x → Ready (seedR x) (seedX x) (seedS x) (seedU x) (seedV x)) := by
  -- Make polynomial observables available to `measure` as atomic inputs.
  obtain ⟨_, _, _, _, _⟩ := parts
  simp only [Ready, Safe, Zone, Close, tol, Round, rsq, Places, tests_iff, start_iff, Slope,
    Sample.H, Sample.U, Sample.g, Sample.k, Sample.a, Sample.h,
    perp, weightAt, dot, cmag_prod, cmag_real, div_eq_mul_inv,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  measure

end Sat

open Sat

/-- The network tests, if verified at infinitesimal radius with `Little`,
hold for all sufficiently small fat radii, uniformly in the scale. -/
lemma of_little (h : ∀ [Scale] r, Little r → ∀ x s u v, Ready r x s u v) :
    ∃ n, ∀ [Scale] r, r ∈ Ioc (0 : 𝓡) (radius .arch n) → 1 ≼ₐ r → Radius r := by
  obtain ⟨n, b⟩ := underflow .arch compact_seeds (measData 0) strict_ready
    (fun x _ hi hl => letI := x.sc; h _ ⟨hl, hi⟩ ..)
  refine ⟨n, ?_⟩
  intro sc
  rintro r ⟨hp, hb⟩ hf
  have hl := hb.trans_lt (radius_props .arch n).1.2
  have rr : Limited r := limited_real.mpr (by ctrop [hp, hl])
  have go {x : Plane} {s : Sample} {u v : Plane}
      (X : Limited x) (S : Limited s) (U : Limited u) (V : Limited v) : Ready r x s u v := by
    -- Assemble the data of a seed.
    have lim : Limited ![r, x.1, x.2, s.1, s.2.1, s.2.2, u.1, u.2, v.1, v.2] := by
      apply limited_pi.mpr
      intro i
      fin_cases i
      · exact rr
      · exact X.fst
      · exact X.snd
      · exact S.fst
      · exact S.snd.fst
      · exact S.snd.snd
      · exact U.fst
      · exact U.snd
      · exact V.fst
      · exact V.snd
    exact b _ (in_seeds lim) ((abs_of_pos hp).le.trans hb)
      (show csqrt χ ≤ r by ctrop [hp, hf, χinf, χpos])
  exact {
    pos := hp
    lt := hl
    fat := hf
    places := fun X R => ((go X limited_zero R.lim limited_zero).2 R).1
    tests := fun X S => (go X.lim S limited_zero limited_zero).1 X
    start := fun X R S C V => ((go X S R.lim V).2 R).2 C
  }

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
