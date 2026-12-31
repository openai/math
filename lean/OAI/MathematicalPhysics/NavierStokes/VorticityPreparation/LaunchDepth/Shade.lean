module

public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Scalar semantic filters for rates

A shade is a weight filtration of a (possibly restricted) algebra
of scalar-valued families on a model index set. Closed under uniform limits
and integration (under regularity and boundedness hypotheses).

One common usage is pointwise on fields: for every point in space,
the family of field values lies in a certain shade. For another usage
the point itself moves in families. By reindexing, we can package even
these conditions on fields as a shade, on (index × space).

Besides closure lemmas we include coefficient extraction,
analytic substitution, reindexing, disc tests, and define `Notch`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter

/-- Integer rate-order (counts half-powers of main winding).
`⊤`: unrestricted rates; mere spectral dependence required. -/
abbrev Weight := WithTop ℤ

variable [Scale]

/-- A weight filtration on families. Each level also stable under
sequential uniform limits, Col integration and summation (with regularity). -/
structure Shade (ι : Type) {ι₀ : ℕ → Type} [Model ι ι₀] where
  fit (f : ι → 𝓡) (w : Weight) : Prop
  mono {f} {w v} : fit f w → w ≤ v → fit f v
  zero (w) : fit (fun _ => 0) w
  const (a) : fit (fun _ => a) 0
  add {f g} {w} : fit f w → fit g w → fit (fun i => f i + g i) w
  mul {f g} {w v} : fit f w → fit g v → fit (fun i => f i * g i) (w + v)
  closed {f : ℕ → ι → 𝓡} {g} {w} :
    (∀ n, fit (f n) w) → TendstoUniformly f g atTop → fit g w
  ci {f : ι → 𝓡 → 𝓡} {a b w} {A : ℝ} :
    (∀ x ∈ uIcc a b, fit (fun i => f i x) w) →
    NearlyInternalOn (Function.uncurry f) (univ ×ˢ uIcc a b) →
    (∀ i, ∀ x ∈ uIcc a b, ‖f i x‖ ≤ A) →
    fit (fun i => intervalIntegral a b (f i)) w
  isum {f : ι → 𝓡 → 𝓡} {a b w} {A : ℝ} :
    (∀ x ∈ irange a b, fit (fun i => f i x) w) →
    NearlyInternalOn (Function.uncurry f) (univ ×ˢ irange a b) →
    (∀ i, ∀ x ∈ irange a b, ‖f i x‖ ≤ A) →
    fit (fun i => isum a b (f i)) w

namespace Shade
open scoped Topology

/-! ## Basic closure lemmas for shades

Methods on a shade `S`. In particular,

* `S.approx`: approximability to every precision, uniformly;
* `S.hsum`: hyperfinite sums, with uniform bounds.
-/

section
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable (S : Shade I)
variable {f g : I → 𝓡} {w v u : Weight}

lemma congr (h : S.fit f w) (e : ∀ i, f i = g i) : S.fit g w :=
  (funext e : f = g) ▸ h

lemma mul_le (hf : S.fit f w) (hg : S.fit g v) (le : w + v ≤ u) :
    S.fit (fun i => f i * g i) u :=
  S.mono (S.mul hf hg) le

lemma mul0 (hf : S.fit f 0) (hg : S.fit g 0) :
    S.fit (fun i => f i * g i) 0 :=
  S.mul_le hf hg (by simp)

lemma const_mul (c) (h : S.fit f w) : S.fit (fun i => c * f i) w :=
  S.mul_le (S.const c) h (by simp)

lemma mul_const (h : S.fit f w) (c) : S.fit (fun i => f i * c) w :=
  S.mul_le h (S.const c) (by simp)

lemma neg (h : S.fit f w) : S.fit (fun i => -f i) w :=
  S.congr (S.const_mul (-1) h) fun _ => neg_one_mul _

lemma sub (hf : S.fit f w) (hg : S.fit g w) : S.fit (fun i => f i - g i) w :=
  S.congr (S.add hf (S.neg hg)) fun _ => (sub_eq_add_neg ..).symm

lemma pow (h : S.fit f w) (n : ℕ) : S.fit (fun i => f i ^ n) (n • w) := by
  induction n with
  | zero => simpa only [pow_zero, zero_smul] using S.const 1
  | succ n ih => simpa only [pow_succ, succ_nsmul] using S.mul ih h

lemma pow0 (h : S.fit f 0) (n : ℕ) : S.fit (fun i => f i ^ n) 0 := by
  simpa only [smul_zero] using S.pow h n

lemma sum {α : Type*} {s : Finset α} {f : I → α → 𝓡}
    (h : ∀ a ∈ s, S.fit (fun i => f i a) w) :
    S.fit (fun i => ∑ a ∈ s, f i a) w := by
  have := Finset.sum_induction (fun a i => f i a) (fun g => S.fit g w)
    (fun _ _ => S.add) (S.zero w) h
  exact S.congr this fun i => Finset.sum_apply i ..

section
variable {n : Type} [Fintype n] [DecidableEq n]
variable {A : I → Matrix n n 𝓡}

lemma prod0 {α : Type*} {s : Finset α} {f : I → α → 𝓡}
    (h : ∀ a ∈ s, S.fit (fun i => f i a) 0) :
    S.fit (fun i => ∏ a ∈ s, f i a) 0 := by
  have := Finset.prod_induction (fun a i => f i a) (fun g => S.fit g 0)
    (fun _ _ => S.mul0) (S.const 1) h
  exact S.congr this fun i => Finset.prod_apply i ..

lemma det (h : ∀ j l, S.fit (fun i => A i j l) 0) : S.fit (fun i => (A i).det) 0 := by
  simp only [Matrix.det_apply']
  exact S.sum fun _ _ => S.const_mul _ (S.prod0 fun _ _ => h _ _)

lemma adjugate (h : ∀ j l, S.fit (fun i => A i j l) 0) (a b) :
    S.fit (fun i => (A i).adjugate a b) 0 := by
  simp only [Matrix.adjugate_apply]
  apply S.det
  intro j l
  simp only [Matrix.updateRow_apply]
  split
  · exact S.const _
  · exact h _ _

end

lemma approx (h : ∀ ε : ℝ, 0 < ε → ∃ g, S.fit g w ∧ ∀ i, ‖f i - g i‖ ≤ ε) :
    S.fit f w := by
  obtain ⟨u, _, hu, ulim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg hbound using fun n => h (u n) (hu n)
  apply S.closed hg
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ulim.eventually (gt_mem_nhds hε)] with n hn i
  rw [dist_eq_norm]
  exact (hbound n i).trans_lt hn

lemma hsum {α : Type} [Nonempty α] {s : Hyper (Finset α)} (hs : s.card.Poly)
    {f : I → Hyper α → 𝓡} {A : ℝ}
    (h : ∀ a ∈ s, S.fit (fun i => f i a) w)
    (ni : NearlyInternalOn (Function.uncurry f) (univ ×ˢ s.carrier))
    (bound : ∀ i, ∀ a ∈ s, ‖f i a‖ ≤ A) :
    S.fit (fun i => s.sum (f i)) w := by
  simp only [Hyper.sum_isum]
  refine S.isum (A := A) (fun x hx => h _ (hs.enum_mem hx)) ?_
    (fun i x hx => bound i _ (hs.enum_mem hx))
  exact ni.comp (NearlyInternalOn.id.fst.prod
    (s.niOn_enum.comp NearlyInternalOn.id.snd fun _ h => h.2))
    (fun _ h => ⟨trivial, hs.enum_mem h.2⟩)

lemma hsum_range {n : Hyper ℕ} (hn : n.Poly) {f : I → Hyper ℕ → 𝓡} {A : ℝ}
    (h : ∀ a, a < n → S.fit (fun i => f i a) w)
    (ni : NearlyInternalOn (Function.uncurry f) (univ ×ˢ Iio n))
    (bound : ∀ i a, a < n → ‖f i a‖ ≤ A) :
    S.fit (fun i => n.range.sum (f i)) w :=
  S.hsum hn.card_range (fun a ha => h a (Hyper.mem_range.mp ha))
    (ni.mono (fun _ h => ⟨trivial, Hyper.mem_range.mp h.2⟩))
    (fun i a ha => bound i a (Hyper.mem_range.mp ha))

end

/-! ## Series in scalar filters

If `f i x` is a bounded disc in `x`, uniformly in `i`, then the following
are equivalent:
* Every evaluation at a point on the disc passes a given shade test in `i`.
* Every Taylor coefficient in `x` passes the test.

More generally we have substitution with variable argument, provided
one can prove all the terms in the expansion are well shaded.
-/

section
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable (S : Shade I)
variable {f : I → 𝓡 → 𝓡} {A r : ℝ} {w : Weight}

/-- Uniform closure in `ε` form with errors tending to zero along a filter. -/
lemma of_tendsto {J : Type*} {l : Filter J} [l.NeBot] {err : J → ℝ} {g : I → 𝓡}
    (t : Tendsto err l (𝓝 0))
    (h : ∀ᶠ j in l, ∃ f, S.fit f w ∧ ∀ i, ‖g i - f i‖ ≤ err j) :
    S.fit g w := by
  apply S.approx
  intro ε hε
  obtain ⟨_, hj, f, hf, e⟩ := ((t.eventually (gt_mem_nhds hε)).and h).exists
  exact ⟨_, hf, fun i => (e i).trans hj.le⟩

private lemma tiny : ‖(0 : 𝓡)‖ < 1 := by simp

lemma fit_dslope (hf : ∀ i, BDisc (f i) A)
    (h : ∀ x, ‖x‖ < 1 → S.fit (fun i => f i x) w) :
    ∀ x, ‖x‖ < 1 → S.fit (fun i => dslope (f i) 0 x) w := by
  have step x hx (ne : x ≠ 0) : S.fit (fun i => dslope (f i) 0 x) w :=
    S.congr (S.mul_const (S.sub (h x hx) (h 0 tiny)) x⁻¹)
      (fun _ => by rw [dslope_of_ne _ ne, slope_def_field, sub_zero, div_eq_mul_inv])
  intro x hx
  rcases ne_or_eq x 0 with ne | rfl
  · exact step x hx ne
  let l := 𝓝[≠] (0 : 𝓡)
  have t : Tendsto (fun y => ‖y‖) l (𝓝 ‖(0 : 𝓡)‖) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).norm
  have s := t.mul_const A
  rw [norm_zero, zero_mul] at s
  apply S.of_tendsto s
  filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds tiny)] with y ne hy
  refine ⟨_, step y hy ne, fun i => ?_⟩
  rw [norm_sub_rev]
  simpa only [sub_zero] using (hf i).dslope_zero.norm_sub_le hy tiny

/-- Extract coefficients. -/
lemma fit_dcoeff (hf : ∀ i, BDisc (f i) A)
    (h : ∀ x, ‖x‖ < 1 → S.fit (fun i => f i x) w) (n : ℕ) :
    S.fit (fun i => dcoeff (f i) n) w := by
  induction n generalizing f with
  | zero => exact h 0 tiny
  | succ n ih =>
    exact ih (fun i => (hf i).dslope_zero) (S.fit_dslope hf h)

/-- Substitute with variable argument. -/
lemma substitute (hf : ∀ i, BDisc (f i) A) {x : I → 𝓡}
    (h : ∀ n, S.fit (fun i => x i ^ n * dcoeff (f i) n) w)
    (hr : r < 1) (hx : ∀ i, ‖x i‖ ≤ r) :
    S.fit (fun i => f i (x i)) w := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_left 0 r)
    (max_lt zero_lt_one hr)).mul_const A
  rw [zero_mul] at t
  apply S.of_tendsto t
  refine .of_forall fun n => ⟨_, S.sum (s := Finset.range n) (fun k _ => h k), fun i => ?_⟩
  refine ((hf i).remainder_le n ((hx i).trans_lt hr)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ((hx i).trans (le_max_right _ _)) n) (hf i).nonneg

lemma of_dcoeff (hf : ∀ i, BDisc (f i) A)
    (h : ∀ n, S.fit (fun i => dcoeff (f i) n) w)
    {x : 𝓡} (hx : ‖x‖ < 1) :
    S.fit (fun i => f i x) w :=
  S.substitute hf (x := fun _ => x) (fun n => S.const_mul _ (h n)) hx (fun _ => le_rfl)

/-- After dropping the constant coefficient, value tests still equivalent to coefficient
tests (apply this also when launch data have broader rates than solution increments). -/
lemma variation_iff {f : I → 𝓡 → 𝓡} {A : ℝ}
    (hf : ∀ i, BDisc (f i) A) {v : Weight} :
    (∀ z, ‖z‖ < 1 → S.fit (fun i => f i z - f i 0) v) ↔
    (∀ m, m ≠ 0 → S.fit (fun i => dcoeff (f i) m) v) := by
  have disc i : BDisc (fun z => f i z - f i 0) (max A A) :=
    (hf i).sub ((BDisc.const _).weaken (hf i).norm_zero_le)
  have eq i {m} (hm : m ≠ 0) : dcoeff (fun z => f i z - f i 0) m = dcoeff (f i) m := by
    rw [(hf i).dcoeff_sub (BDisc.const _), dcoeff_const, ite_eq_right hm, sub_zero]
  constructor
  · exact fun h m hm => S.congr (S.fit_dcoeff disc h m) (fun i => eq i hm)
  · intro h z hz
    refine S.of_dcoeff disc (fun m => ?_) hz
    rcases eq_or_ne m 0 with rfl | hm
    · exact S.congr (S.zero v) (fun _ => (sub_self _).symm)
    · exact S.congr (h m hm) (fun i => (eq i hm).symm)

lemma compose {g : 𝓡 → 𝓡} (hg : BDisc g A) {x : I → 𝓡}
    (h : S.fit x 0) (hr : r < 1) (hx : ∀ i, ‖x i‖ ≤ r) :
    S.fit (fun i => g (x i)) 0 :=
  S.substitute (fun _ => hg) (fun n => S.mul_const (S.pow0 h n) _) hr hx

end

/-! ## Operations on scalar filters

Intersections, reindexing, and the analytic path test.
-/

variable {ι κ : Type} {ι₀ κ₀ : ℕ → Type}
variable [Model ι ι₀] [Model κ κ₀]

def all {α : Sort*} (S : α → Shade ι) : Shade ι where
  fit f w := ∀ a, (S a).fit f w
  mono h le a := (S a).mono (h a) le
  zero w a := (S a).zero w
  const c a := (S a).const c
  add h g a := (S a).add (h a) (g a)
  mul h g a := (S a).mul (h a) (g a)
  closed h ht a := (S a).closed (fun n => h n a) ht
  ci h hn hb a := (S a).ci (fun x hx => h x hx a) hn hb
  isum h hn hb a := (S a).isum (fun x hx => h x hx a) hn hb

def both (S T : Shade ι) : Shade ι where
  fit f w := S.fit f w ∧ T.fit f w
  mono h le := ⟨S.mono h.1 le, T.mono h.2 le⟩
  zero w := ⟨S.zero w, T.zero w⟩
  const c := ⟨S.const c, T.const c⟩
  add h g := ⟨S.add h.1 g.1, T.add h.2 g.2⟩
  mul h g := ⟨S.mul h.1 g.1, T.mul h.2 g.2⟩
  closed h ht := ⟨S.closed (fun n => (h n).1) ht, T.closed (fun n => (h n).2) ht⟩
  ci h hn hb := ⟨S.ci (fun x hx => (h x hx).1) hn hb, T.ci (fun x hx => (h x hx).2) hn hb⟩
  isum h hn hb :=
    ⟨S.isum (fun x hx => (h x hx).1) hn hb, T.isum (fun x hx => (h x hx).2) hn hb⟩

/-- Transport to a new index set along an NI map. -/
def reindex (S : Shade ι) (p : ι → κ) (hp : NearlyInternal p) : Shade κ where
  fit f w := S.fit (fun i => f (p i)) w
  mono h le := S.mono h le
  zero w := S.zero w
  const c := S.const c
  add h g := S.add h g
  mul h g := S.mul h g
  closed h ht := S.closed h (ht.comp p)
  ci h hn hb :=
    S.ci h (hn.comp ((hp.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      (fun _ hx => ⟨trivial, hx.2⟩)) (fun i => hb (p i))
  isum h hn hb :=
    S.isum h (hn.comp ((hp.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      (fun _ hx => ⟨trivial, hx.2⟩)) (fun i => hb (p i))

/-- Pointwise in the second parameter. -/
def byPt (S : Shade ι) : Shade (ι × κ) :=
  all fun x => S.reindex (fun i => (i, x)) (by fun_prop)

/-- Enforce equality at two indices. -/
def equal (x y : ι) : Shade ι where
  fit f _ := f x = f y
  mono h _ := h
  zero _ := rfl
  const _ := rfl
  add h g := congrArg₂ _ h g
  mul h g := congrArg₂ _ h g
  closed h ht := tendsto_nhds_unique (ht.tendsto_at x)
    ((ht.tendsto_at y).congr fun n => (h n).symm)
  ci h _ _ := intervalIntegral_congr (fun _ ht => h _ ht)
  isum h _ _ := isum_congr (fun _ ht => h _ ht)

/-- Enforce analyticity along one path (ignoring weight). -/
def discOn (p : 𝓡 → ι) : Shade ι where
  fit f _ := Disc (fun z => f (p z))
  mono h _ := h
  zero _ := Disc.const _
  const c := Disc.const c
  add h g := Disc.add h g
  mul h g := Disc.mul h g
  closed h ht r hr := by
    apply IsTate.of_approx
    intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp ht ε hε).exists
    exact ⟨_, h n r hr, fun z _ => by simpa [dist_eq_norm] using (hn (p (r * z))).le⟩
  ci {f _ _ _ A} h hn hb _ hr :=
    (BDisc.ci (f := fun z => f (p z)) (A := A)
      (fun t ht => ⟨fun hs => h t ht _ hs, fun _ => hb _ t ht⟩)
      (fun z _ => hn.comp ((NearlyInternalOn.const (p z)).prod NearlyInternalOn.id)
        (fun _ ht => ⟨trivial, ht⟩))).tate hr
  isum {f _ _ _ A} h hn hb _ hr :=
    (BDisc.isum (f := fun z => f (p z)) (A := A)
      (fun t ht => ⟨fun hs => h t ht _ hs, fun _ => hb _ t ht⟩)
      (fun z _ => hn.comp ((NearlyInternalOn.const (p z)).prod NearlyInternalOn.id)
        (fun _ ht => ⟨trivial, ht⟩))).tate hr

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

/-- Shade with trivial test. -/
def pass : Shade I where
  fit _ _ := True
  mono _ _ := trivial
  zero _ := trivial
  const _ := trivial
  add _ _ := trivial
  mul _ _ := trivial
  closed _ _ := trivial
  ci _ _ _ := trivial
  isum _ _ _ := trivial

/-- Forget weights: use only membership at a specific weight (typically zero or top). -/
def freeze (S : Shade I) (w : Weight) (h₀ : 0 ≤ w) (h₂ : w + w ≤ w) : Shade I where
  fit f _ := S.fit f w
  mono h _ := h
  zero _ := S.zero w
  const a := S.mono (S.const a) h₀
  add h h' := S.add h h'
  mul h h' := S.mul_le h h' h₂
  closed h t := S.closed h t
  ci h n b := S.ci h n b
  isum h n b := S.isum h n b

/-- Just test level 0. -/
def atZero (S : Shade I) : Shade I := S.freeze 0 le_rfl (by simp)

/-- Just test level `⊤`. -/
def erased (S : Shade I) : Shade I := S.freeze ⊤ le_top le_top

end Shade

/-! ## A non-aliasing twist grid

The shade governs dependence on a free twist; invariance under shifting
the twist by a grid step suffices to ensure complete independence.
-/

/-- No aliasing of twisted functions with grid size `p`:
one-step shift symmetry forces complete twist independence. -/
structure Notch (sh : Shade 𝓡) (p : Hyper ℕ) : Prop where
  mono {f w} : sh.fit f w → ∀ v, sh.fit f v
  kill {f w} : sh.fit f w → Function.Periodic f p.colNat⁻¹ → ∀ x, f x = f 0

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
