module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews.NewsSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsMoments
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Mode
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Power.SignalsPaid
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Late markers

Part of the observation charts (phase changes with fixed readings).

Like the unit combinations in Paper VI, choose slots of disjoint time support,
zero memory and prescribed angular energy. Combine with unit vectors to annihilate
the given linear readings. Here slots do not need to depend on any parameter;
we can even proceed one reading at a time.

In a variant of the manuscript chart construction,
we use these as markers: late pulse addends encoding the parameters via isolated
windows, giving simple linear measurements to read off the parameters of a center.
Some more slot coefficients are used as slack to arrange the energy versus strength:
increasing for straight experiments, constant for curved. We also include a
constant slot for the transverse direction needed by the chart at fixed energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Marker

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

noncomputable section

open SmoothBranching
open SmoothBranching.News Set
open scoped ContDiff Matrix.Norms.Elementwise

/-! ### Slots -/

section Slot

variable {c : V 3 → ℝ} {a b : ℝ}

structure Paid (c : V 3 → ℝ) (s : Set ℝ) (e : ℝ) (f : SNews) : Prop where
  support : ∀ p, p 0 ∉ s → f.val p = 0
  mem : f.val.memory = 0
  price : ∀ n ∈ sky, f.val.energy n = e * c n

/-- A normalized slot. Compress a Smooth Branching drum to the given interval
and multiply by the angular factor needed to prescribe its energy. -/
lemma slot (hc : ∀ n ∈ sky, ContDiffAt ℝ ∞ c n) (hp : ∀ n ∈ sky, 0 < c n)
    (hab : a < b) : ∃ f, Paid c (Icc a b) 1 f := by
  obtain ⟨f, h, s, m, e⟩ := Power.slot hab (fun _ hn => ⟨hc _ hn, hp _ hn⟩)
  exact ⟨⟨f, h⟩, s, m, fun n hn => (e n hn).trans (one_mul _).symm⟩

end Slot

variable {c : V 3 → ℝ} {a b : ℝ} {q : ℕ} {T : SNews →L[ℝ] V q}

section

variable {s t r : Set ℝ} {e d : ℝ} {f g : SNews}

lemma Paid.zero : Paid c s 0 0 :=
  ⟨fun _ _ => rfl, memory_zero, by simp⟩

lemma Paid.compact (hf : Paid c (Icc a b) e f) : f.val.CompactTime := by
  exact Power.band_compactTime hf.support

lemma Paid.smul (hf : Paid c s 1 f) (u : ℝ) : Paid c s (u^2) (u • f) where
  support p hp := by rw [SNews.val_smul, Pi.smul_apply, hf.support p hp, smul_zero]
  mem := by rw [SNews.val_smul, memory_smul, hf.mem, smul_zero]
  price n hn := by
    rw [SNews.val_smul, energy_smul, Pi.smul_apply, smul_eq_mul, hf.price n hn, one_mul]

lemma Paid.add (hf : Paid c s e f) (hg : Paid c t d g)
    (hd : Disjoint s t) (hs : s ⊆ r) (ht : t ⊆ r) : Paid c r (e+d) (f+g) where
  support p hp := by
    rw [SNews.val_add, Pi.add_apply, hf.support p (mt (@hs _) hp),
      hg.support p (mt (@ht _) hp), add_zero]
  mem := by rw [SNews.val_add, memory_add f.schwartz g.schwartz, hf.mem, hg.mem, add_zero]
  price n hn := by
    rw [SNews.val_add, energy_add_disjoint f.schwartz g.schwartz, Pi.add_apply, add_mul,
      hf.price n hn, hg.price n hn]
    intro p
    by_cases hp : p 0 ∈ s
    · exact Or.inr (hg.support _ (disjoint_left.mp hd hp))
    · exact Or.inl (hf.support _ hp)

lemma halves (hab : a < b) :
    ∃ x y, a < x ∧ y < b ∧ Disjoint (Icc a x) (Icc y b) ∧
      Icc a x ⊆ Icc a b ∧ Icc y b ⊆ Icc a b := by
  obtain ⟨x, hx, hx'⟩ := exists_between hab
  obtain ⟨y, hy, hy'⟩ := exists_between hx'
  exact ⟨x, y, hx, hy', disjoint_left.mpr fun _ h k => hy.not_ge (k.1.trans h.2),
    Icc_subset_Icc_right hx'.le, Icc_subset_Icc_left (hx.trans hy).le⟩

lemma unit_pair (x y : ℝ) : ∃ u v, u^2 + v^2 = 1 ∧ u*x + v*y = 0 := by
  by_cases hx : x = 0
  · exact ⟨1, 0, by simp, by simp [hx]⟩
  have hn : 0 < x^2 + y^2 := by positivity
  refine ⟨-y / Real.sqrt (x^2 + y^2), x / Real.sqrt (x^2 + y^2), ?_, by ring⟩
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hn.le, neg_sq, add_comm (y^2), div_self hn.ne']

variable (T) (hc : ∀ n ∈ sky, ContDiffAt ℝ ∞ c n) (hp : ∀ n ∈ sky, 0 < c n)
include hc hp

/-- Combine slots with unit vectors to annihilate the readings. -/
lemma silent_slot (hab : a < b) : ∃ f, Paid c (Icc a b) 1 f ∧ T f = 0 := by
  suffices ∀ L : List (Fin q), ∃ f, Paid c (Icc a b) 1 f ∧ ∀ i ∈ L, T f i = 0 by
    obtain ⟨f, hf, hf'⟩ := this (List.finRange q)
    exact ⟨f, hf, funext fun i => hf' i (by simp)⟩
  intro L
  induction L generalizing a b with
  | nil =>
    obtain ⟨f, hf⟩ := slot hc hp hab
    exact ⟨f, hf, by simp⟩
  | cons i L ih =>
    obtain ⟨x, y, hx, hy, hd, hs, ht⟩ := halves hab
    obtain ⟨f, hf, hf'⟩ := ih hx
    obtain ⟨g, hg, hg'⟩ := ih hy
    obtain ⟨u, v, huv, hz⟩ := unit_pair (T f i) (T g i)
    refine ⟨u • f + v • g, huv ▸ (hf.smul u).add (hg.smul v) hd hs ht, fun j hj => ?_⟩
    rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hz
    · rw [hf' _ hj, hg' _ hj, smul_zero, smul_zero, add_zero]

end

/-! ### Writing a list of coefficients to markers

For any finite list of smooth scalar functions of the parameters
(affine in the strength for the straight experiment),
weight a corresponding list of disjoint normalized slots by these coefficients.
Energy is proportional to sum of squares; the slots are live, so we can decode
any coefficient of the list by looking at a single point.
-/

abbrev Pm (k : ℕ) := ℝ × V k

variable {k : ℕ} {m : Mode}

structure Eligible (m : Mode) (u : Pm k → ℝ) : Prop where
  cd : ContDiff ℝ ∞ u
  affine : m = .line → ∀ y, ∃ α β : ℝ, ∀ x, u (x, y) = α + x * β

lemma Eligible.family {u : Pm k → ℝ} (hu : Eligible m u) {f : SNews} (hf : f.val.CompactTime) :
    PulseFamily univ (fun z => u z • f.val) where
  smooth z _ := f.schwartz.toSmooth.smul _
  cd z _ p hp :=
    (hu.cd.contDiffAt.comp _ contDiffAt_fst).smul
      ((f.schwartz.angular p hp).cd.comp _ contDiffAt_snd)
  support :=
    let ⟨R, h⟩ := hf
    ⟨R, fun z _ p hp => by rw [Pi.smul_apply, h p hp, smul_zero]⟩

lemma Eligible.aff {u : Pm k → ℝ} (hu : Eligible m u) (hm : m = .line) (f : SNews) :
    StrengthAffine univ (fun z => u z • f.val) := by
  intro y
  obtain ⟨α, β, h⟩ := hu.affine hm y
  exact ⟨α • f.val, β • f.val, fun x _ => by dsimp only; rw [h, add_smul, mul_smul]⟩

/-- Squared amplitude of a list of marker coefficients. -/
def fee (L : List (Pm k → ℝ)) (z : Pm k) := (L.map fun u => u z ^ 2).sum

lemma fee_cons (u : Pm k → ℝ) (L) (z) : fee (u :: L) z = u z ^ 2 + fee L z := by simp [fee]

lemma Paid.live {s : Set ℝ} {f : SNews} (hf : Paid c s 1 f) (hp : ∀ n ∈ sky, 0 < c n) :
    ∃ p, p 0 ∈ s ∧ f.val p ≠ 0 := by
  have hn : dir (1 : V 3) ∈ sky := rad_dir one_ne_zero
  by_contra! h
  have hv : f.val = 0 := by
    funext p
    classical
    exact if hp' : p 0 ∈ s then h p hp' else hf.support _ hp'
  apply (hp _ hn).ne
  simpa only [hv, energy_zero, Pi.zero_apply, one_mul] using hf.price _ hn

structure Tape (m : Mode) (T : SNews →L[ℝ] V q) (c : V 3 → ℝ)
    (s : Set ℝ) (L : List (Pm k → ℝ)) (f : Pm k → SNews) : Prop where
  family : PulseFamily univ (fun z => (f z).val)
  affine : m = .line → StrengthAffine univ (fun z => (f z).val)
  paid (z) : Paid c s (fee L z) (f z)
  silent (z) : T (f z) = 0
  write : ∀ u ∈ L, ∃ p, p 0 ∈ s ∧ ∃ x ≠ 0, ∀ z, (f z).val p = u z • x

lemma tape (T : SNews →L[ℝ] V q) (hc : ∀ n ∈ sky, ContDiffAt ℝ ∞ c n) (hp : ∀ n ∈ sky, 0 < c n)
    (hab : a < b) (L : List (Pm k → ℝ)) (hL : ∀ u ∈ L, Eligible m u) :
    ∃ f, Tape m T c (Icc a b) L f := by
  induction L generalizing a b with
  | nil =>
    exact ⟨fun _ => 0, .const _ .zero' ⟨0, by simp⟩, fun _ => .const _,
      fun _ => .zero, fun _ => map_zero _, by simp⟩
  | cons v L ih =>
    simp only [List.forall_mem_cons] at hL
    obtain ⟨x, y, hx, hy, hd, hs, ht⟩ := halves hab
    obtain ⟨g, hg, hg'⟩ := silent_slot T hc hp hx
    obtain ⟨f, hf⟩ := ih hy hL.2
    refine ⟨fun z => v z • g + f z, (hL.1.family hg.compact).add hf.family,
      fun hm => (hL.1.aff hm g).add (hf.affine hm), fun z => ?_,
      fun z => by rw [map_add, map_smul, hg', smul_zero, zero_add, hf.silent],
      fun u hu => ?_⟩
    · rw [fee_cons]
      exact (hg.smul _).add (hf.paid z) hd hs ht
    · rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨p, h, h'⟩ := hg.live hp
        refine ⟨p, hs h, _, h', fun z => ?_⟩
        rw [SNews.val_add, Pi.add_apply, (hf.paid z).support p (disjoint_left.mp hd h), add_zero]
        rfl
      · obtain ⟨p, h, _, h', he⟩ := hf.write u hu
        refine ⟨p, ht h, _, h', fun z => ?_⟩
        rw [SNews.val_add, Pi.add_apply, SNews.val_smul, Pi.smul_apply,
          hg.support p (disjoint_left.mp hd.symm h), smul_zero, zero_add, he]

lemma Tape.read {s : Set ℝ} {L : List (Pm k → ℝ)} {f : Pm k → SNews}
    (hf : Tape m T c s L f) {u : Pm k → ℝ} (hu : u ∈ L) :
    ∃ ℓ : News →L[ℝ] ℝ, (∀ g : News, (∀ p, p 0 ∈ s → g p = 0) → ℓ g = 0) ∧
      ∀ z, ℓ (f z).val = u z := by
  obtain ⟨p, h, x, hx, he⟩ := hf.write u hu
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hx
  refine ⟨L.comp (ContinuousLinearMap.proj p), fun g hg => ?_, fun z => ?_⟩
  · change L (g p) = 0
    rw [hg p h, map_zero]
  · change L ((f z).val p) = _
    rw [he, map_smul, hL, smul_eq_mul, mul_one]

lemma Tape.projection {s : Set ℝ} {L : List (Pm k → ℝ)} {f : Pm k → SNews}
    (hf : Tape m T c s L f) (hx : Prod.fst ∈ L) (hy : ∀ i, (fun z => z.2 i) ∈ L) :
    ∃ ℓ : News →L[ℝ] Pm k, (∀ g : News, (∀ p, p 0 ∈ s → g p = 0) → ℓ g = 0) ∧
      ∀ z, ℓ (f z).val = z := by
  obtain ⟨a, ha, ha'⟩ := hf.read hx
  choose b hb hb' using fun i => hf.read (hy i)
  exact ⟨a.prod (ContinuousLinearMap.pi b),
    fun g hg => Prod.ext (ha _ hg) (funext fun i => hb i _ hg),
    fun z => Prod.ext (ha' z) (funext fun i => hb' i z)⟩

/-! ### Slack coefficients

Take two coefficients per parameter: that parameter itself, plus a slack coefficient.

Each y-coordinate pairs with a smooth square-root slack for constant energy.
The strength parameter x is paired likewise in the curved experiment;
for the straight one pair x with the affine 5+x, making energy increasing.

`pack` then accounts also for one extra unit of energy (the final adjustment slot).
-/

open Real

def slack (x : ℝ) : ℝ := √(10 - x^2 * smoothTransition (5 - x^2))

lemma slack_cd : ContDiff ℝ ∞ slack := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => x^2) := contDiff_id.pow _
  refine (contDiff_const.sub (h.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub h)))).sqrt (fun x => ne_of_gt ?_)
  dsimp only [Function.comp_apply]
  by_cases h : x^2 ≤ 5
  · have : x^2 * smoothTransition (5 - x^2) ≤ x^2 :=
      mul_le_of_le_one_right (sq_nonneg _) (smoothTransition.le_one _)
    linarith
  · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num

lemma slack_sq {x : ℝ} (hx : |x| ≤ 2) : x^2 + slack x ^ 2 = 10 := by
  have : x^2 ≤ 4 := by rcases abs_le.mp hx with ⟨h₁, h₂⟩; nlinarith
  rw [slack, smoothTransition.one_of_one_le (by linarith), mul_one,
    sq_sqrt (by linarith)]
  ring

lemma tail_pack (m : Mode) (is : List (Fin k)) :
    ∃ L : List (Pm k → ℝ),
      (∀ u ∈ L, Eligible m u) ∧
      (∀ i ∈ is, (fun z => z.2 i) ∈ L) ∧
      ∀ z, ‖z.2‖ ≤ 1 → fee L z = 10 * is.length := by
  induction is with
  | nil => exact ⟨[], by simp, by simp, by simp [fee]⟩
  | cons i is ih =>
    obtain ⟨L, h, hc, he⟩ := ih
    have cd : ContDiff ℝ ∞ (fun z : Pm k => z.2 i) :=
      (contDiff_apply ℝ ℝ i).comp contDiff_snd
    refine ⟨(fun z => z.2 i) :: (fun z => slack (z.2 i)) :: L, ?_, ?_, ?_⟩
    · rw [List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨⟨cd, fun _ y => ⟨y i, 0, by simp⟩⟩,
        ⟨slack_cd.comp cd, fun _ y => ⟨slack (y i), 0, by simp⟩⟩, h⟩
    · rw [List.forall_mem_cons]
      exact ⟨List.mem_cons_self, fun j hj => .tail _ (.tail _ (hc j hj))⟩
    · intro z hz
      have hx : |z.2 i| ≤ 2 :=
        (norm_le_pi_norm z.2 i).trans (hz.trans (by norm_num))
      rw [fee_cons, fee_cons, ← add_assoc, slack_sq hx, he z hz,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

lemma lead_pack (m : Mode) (d : ℝ) (hd : 0 ≤ d) :
    ∃ (u : Pm k → ℝ) (g : ℝ → ℝ), Eligible m u ∧ m.Slope g ∧
      (∀ x, 0 ≤ g x) ∧ ∀ z, z.1 ∈ Icc (-2) 2 → z.1^2 + u z ^ 2 + d = g z.1 := by
  cases m with
  | curve =>
    refine ⟨fun z => slack z.1, fun _ => 10 + d,
      ⟨slack_cd.comp contDiff_fst, by simp⟩, ⟨_, rfl⟩, fun _ => by positivity, ?_⟩
    exact fun z hz => congrArg (· + d) (slack_sq (abs_le.mpr hz))
  | line =>
    refine ⟨fun z => 5 + z.1, fun x => x^2 + (5+x)^2 + d,
      ⟨contDiff_const.add contDiff_fst, fun _ y => ⟨5, 1, by simp⟩⟩,
      ⟨((contDiff_id.pow _).add ((contDiff_const.add contDiff_id).pow _)).add contDiff_const,
        fun x hx => ?_⟩, fun _ => by positivity, fun _ _ => rfl⟩
    erw [((((hasDerivAt_id' x).pow 2).add
      (((hasDerivAt_id' x).const_add 5).pow 2)).add_const d).deriv]
    norm_num
    linarith [hx.1]

lemma pack (m : Mode) (k : ℕ) :
    ∃ (L : List (Pm k → ℝ)) (g : ℝ → ℝ),
      (∀ u ∈ L, Eligible m u) ∧ Prod.fst ∈ L ∧ (∀ i, (fun z => z.2 i) ∈ L) ∧
      m.Slope g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ z, z.1 ∈ Icc (-2) 2 → ‖z.2‖ ≤ 1 → fee L z + 1 = g z.1 := by
  obtain ⟨L, hL, hc, he⟩ := tail_pack m (List.finRange k)
  obtain ⟨u, g, hu, hs, hp, he'⟩ :=
    lead_pack (k := k) m (10 * (List.finRange k).length + 1) (by positivity)
  refine ⟨Prod.fst :: u :: L, g, ?_, List.mem_cons_self,
    fun i => .tail _ (.tail _ (hc i (by simp))), hs, hp, ?_⟩
  · rw [List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨⟨contDiff_fst, fun _ y => ⟨0, 1, by simp⟩⟩, hu, hL⟩
  · intro z hx hy
    rw [fee_cons, fee_cons, ← add_assoc, add_assoc (_ + _), he _ hy, he' _ hx]

/-! ### Result -/

/-- Data in two time windows, for appending to chart centers.

In the first window (marker) the coefficient list encodes the parameters: a
linear measurement on this window recovers them exactly. In the second window
we have the single fixed slot φ, later used for adjusting energy in the chart.
The total angular energy is a prescribed angular shape times a scalar, which
is strictly increasing (line) or constant (curve) in the strength parameter.
The linear readings are silent, as is the integral memory. -/
public structure Valid (m : Mode) (T : SNews →L[ℝ] V q) (c : V 3 → ℝ)
    (mark adjust : Set ℝ) (r : ℝ × V k → SNews) (φ : SNews)
    (ℓ : News →L[ℝ] ℝ × V k) (g : ℝ → ℝ) : Prop where
  family : PulseFamily univ (fun z => (r z).val)
  affine : m = .line → StrengthAffine univ (fun z => (r z).val)
  support (z) (p) : p 0 ∉ mark ∪ adjust → (r z).val p = 0
  memory (z) : (r z).val.memory = 0
  silent (z) : T (r z) = 0
  slope : m.Slope g
  nonneg (x) : 0 ≤ g x
  energy : ∀ z ∈ Icc (-2) 2 ×ˢ Metric.closedBall 0 1, ∀ n ∈ sky,
    (r z).val.energy n = c n * g z.1
  φ_support (p) : p 0 ∉ adjust → φ.val p = 0
  φ_mem : φ.val.memory = 0
  φ_energy : ∀ n ∈ sky, φ.val.energy n = c n
  φ_agree (z) (p) : p 0 ∈ adjust → (r z).val p = φ.val p
  ignores (f : News) : (∀ p, p 0 ∈ mark → f p = 0) → ℓ f = 0
  proj (z) : ℓ (r z).val = z

/-- Construct markers, together with a slot for adjusting angular energy.
The two windows can be chosen arbitrarily late and disjoint. -/
public theorem make (k : ℕ) (m : Mode) (T : SNews →L[ℝ] V q)
    (hc : ∀ n ∈ sky, ContDiffAt ℝ ∞ c n) (hp : ∀ n ∈ sky, 0 < c n)
    {u v : ℝ} (huv : u < v) (hva : v < a) (hab : a < b) :
    ∃ r φ ℓ g, Valid (k := k) m T c (Icc a b) (Icc u v) r φ ℓ g := by
  obtain ⟨L, g, hL, hx, hy, hs, hn, he⟩ := pack m k
  obtain ⟨f, hf⟩ := tape T hc hp hab L hL
  obtain ⟨ℓ, hℓ, hproj⟩ := hf.projection hx hy
  obtain ⟨φ, hφ, hφ'⟩ := silent_slot T hc hp huv
  have hd : Disjoint (Icc a b) (Icc u v) :=
    disjoint_left.mpr fun _ h k => hva.not_ge (h.1.trans k.2)
  have paid z := (hf.paid z).add hφ hd subset_union_left subset_union_right
  refine ⟨fun z => f z + φ, φ, ℓ, g,
    hf.family.add (.const _ φ.schwartz.toSmooth hφ.compact),
    fun hm => (hf.affine hm).add (.const _),
    fun z => (paid z).support, fun z => (paid z).mem,
    fun z => by rw [map_add, hf.silent, hφ', add_zero], hs, hn, ?_,
    hφ.support, hφ.mem, fun n h => (hφ.price n h).trans (one_mul _), ?_, hℓ, ?_⟩
  · intro z hz n h
    have hy' : ‖z.2‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz.2
    rw [(paid z).price n h, he _ hz.1 hy', mul_comm]
  · intro z p h
    rw [SNews.val_add, Pi.add_apply, (hf.paid z).support p (disjoint_left.mp hd.symm h), zero_add]
  · intro z
    have hj := hℓ _ (fun p h => hφ.support p (disjoint_left.mp hd h))
    rw [SNews.val_add, map_add, hproj, hj, add_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Marker
