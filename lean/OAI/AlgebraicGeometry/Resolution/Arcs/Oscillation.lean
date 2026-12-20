module

public import OAI.AlgebraicGeometry.Resolution.Arcs.FrobeniusTower
public import OAI.Analysis.Nonarchimedean.BoundedSeries.Basic
public import OAI.Analysis.Nonarchimedean.Saturation.Diagonal
import OAI.RingTheory.PowerSeries.Substitution

/-!
# Oscillation along a Frobenius tower

For a motion in bounded power series, the maximum norm of its coefficients
in degrees `1, …, pⁿ − 1` defines an oscillation `Fₙ`. The proof uses only
the ultrametric bounds and Frobenius scaling of these functions.

Suppose the motion fixes all but one coordinate and has nontrivial reduction.
Then `Fₙ` vanishes on the nth field of the tower. From some stage onward,
a uniform bound on oscillation also bounds the distance to the intersection
of the fields (`Oscillation.exists_approximation_stage`).

* Choose the least offset `d` at which some integral element `a` of a stage
  `m` has `Fₘ₊d(a) = 1`. Its residue is missing from the next stage.
  Successive p-th powers give such witnesses at every later stage.
* Each witness generates the unit ball over the next unit ball.
  Consequently at stage `j ≥ m` every witness has full oscillation at
  index `j + d`, whereas integral elements have oscillation bounded by
  `Fₘ₊d₋₁(a) < 1` at the preceding index.
* Subtracting a best approximation in the next stage and rescaling the
  difference gives a witness. Its full oscillation bounds the approximation
  error. Iteration and saturation give an approximation in the intersection.

For a translated coordinate `x` the oscillation is constant from index one.
`Oscillation.exists_residueWitness` then gives a witness by rescaling
`x ^ (p ^ m)` and subtracting a center in the intersection.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.Analysis.Nonarchimedean Reduction

variable {Z : Type*} [NormedField Z]

/-- A sequence of norm bounds for the displacement of elements of `D`.
The bounds increase with the truncation order and satisfy ultrametric sum and
product estimates. Frobenius shifts the index by one and raises the bound to
the p-th power. -/
structure Oscillation (p : ℕ) (D : Subfield Z) where
  value : ℕ → Z → ℝ
  nonneg (n x) : 0 ≤ value n x
  le_norm (n x) : value n x ≤ ‖x‖
  mono {m n} (h : m ≤ n) (x) : value m x ≤ value n x
  sub (n) {x y} : x ∈ D → y ∈ D → value n (x - y) ≤ max (value n x) (value n y)
  mul (n) {x y} : x ∈ D → y ∈ D → value n (x * y) ≤ max (value n x * ‖y‖) (‖x‖ * value n y)
  frobenius (n) {x} : x ∈ D → value (n + 1) (x ^ p) = value n x ^ p
  base (x) : value 0 x = 0

namespace Oscillation
variable {p : ℕ} [Fact p.Prime] {D : Subfield Z} (o : Oscillation p D)

private theorem one (n) : o.value n 1 = 0 := by
  induction n with
  | zero => exact o.base _
  | succ n ih => simpa [ih, NeZero.ne p] using o.frobenius n D.one_mem

private def ring (o : Oscillation p D) (n : ℕ) (S : Subring Z) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, r * ‖x‖ ≤ r) : Subring Z :=
  let P x := x ∈ D ∧ x ∈ S ∧ o.value n x ≤ r
  have zero : P 0 := ⟨D.zero_mem, S.zero_mem, (o.le_norm _ _).trans (by simpa)⟩
  have sub {x y} (hx : P x) (hy : P y) : P (x - y) :=
    ⟨D.sub_mem hx.1 hy.1, S.sub_mem hx.2.1 hy.2.1, (o.sub n hx.1 hy.1).trans (max_le hx.2.2 hy.2.2)⟩
  have neg {x} (hx : P x) : P (-x) := by simpa using sub zero hx
  { carrier := {x | P x}
    zero_mem' := zero
    one_mem' := ⟨D.one_mem, S.one_mem, (o.one _).le.trans hr⟩
    neg_mem' := neg
    add_mem' := fun hx hy => by simpa using sub hx (neg hy)
    mul_mem' := fun hx hy => ⟨D.mul_mem hx.1 hy.1, S.mul_mem hx.2.1 hy.2.1,
      (o.mul n hx.1 hy.1).trans (max_le
        ((mul_le_mul_of_nonneg_right hx.2.2 (norm_nonneg _)).trans (h _ hy.2.1))
        ((mul_le_mul_of_nonneg_left hy.2.2 (norm_nonneg _)).trans
          ((mul_comm ..).le.trans (h _ hx.2.1))))⟩ }

omit [Fact p.Prime] in
theorem residueWitness_of_gap (n) (E : Subfield Z) (le : E ≤ D)
    (h : ∀ a ∈ E, ‖a‖ ≤ 1 → o.value n a < 1)
    {C : Subfield Z} {x : Z} (hle : C ≤ D) (hx : x ∈ C) (hx' : ‖x‖ ≤ 1) (hf : 1 ≤ o.value n x)
    [IsUltrametricDist Z] : ResidueWitness C E x := by
  refine ⟨hx, hx', fun a ha => ?_⟩
  rw [norm_sub_rev]
  by_contra! has
  have hf' := o.sub n (le ha) (D.sub_mem (le ha) (hle hx))
  rw [sub_sub_cancel] at hf'
  exact (hf.trans hf').not_gt (max_lt (h a ha (Ultrametric.norm_le has.le hx'))
    ((o.le_norm _ _).trans_lt has))

end Oscillation

variable [IsUltrametricDist Z]

namespace Oscillation
variable {p : ℕ} {D : Subfield Z} (o : Oscillation p D)
variable {C E : Subfield Z}

private theorem exists_near_of_residueWitness [SphericallyComplete E]
    (he : E ≤ C) (hc : C ≤ D)
    (K : Subfield Z) (hk : K ≤ E) [AllRadii K]
    (s : Set ℕ) (hf : ∀ n ∈ s, ∀ c ∈ K, o.value n c = 0)
    {x : Z} (hx : x ∈ C) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ n ∈ s, o.value n x ≤ r)
    (hs : ∀ n ∈ s, ∀ y ∈ E, ‖y‖ ≤ ‖x‖ → o.value n y ≤ r)
    (hp : ∀ z, ResidueWitness C E z → ∀ b : ℝ, 0 ≤ b → (∀ n ∈ s, o.value n z ≤ b) → 1 ≤ b) :
    ∃ y ∈ E, ‖x - y‖ ≤ r := by
  obtain ⟨a, ha⟩ := SphericallyComplete.exists_best_approximation
    (show Isometry (fun y : E => (y : Z)) from isometry_subtype_coe) x
  simp only [dist_eq_norm_sub] at ha
  have ha' : ‖x - a‖ ≤ ‖x‖ := by simpa using ha 0
  refine ⟨a, a.property, ?_⟩
  by_contra! hdist
  have hpos := hr.trans_lt hdist
  obtain ⟨⟨c, hc'⟩, hn⟩ := AllRadii.exists_norm_eq (R := K) _ hpos
  change ‖c‖ = _ at hn
  rw [← hn] at hpos hdist
  refine ((div_lt_one hpos).mpr hdist).not_ge
    (hp ((x - a) / c) ⟨C.div_mem (C.sub_mem hx (he a.property)) (he (hk hc')),
      ?_, ?_⟩ _ (div_nonneg hr hpos.le) ?_)
  · rw [norm_div, ← hn, div_self hpos.ne']
  · intro b hb
    rw [div_sub' (norm_pos_iff.mp hpos), norm_div, le_div_iff₀ hpos,
      one_mul, sub_sub, hn]
    exact ha ⟨_, E.add_mem a.property (E.mul_mem (hk hc') hb)⟩
  · intro n hns
    have hmn := (o.sub n (hc hx) (hc (he a.property))).trans
      (max_le (hm n hns)
        (hs n hns _ a.property (by simpa using Ultrametric.sub le_rfl ha')))
    rw [div_eq_mul_inv]
    apply (o.mul n (D.sub_mem (hc hx) (hc (he a.property)))
      (hc (he (hk (K.inv_mem hc'))))).trans
    rw [norm_inv, hf n hns _ (K.inv_mem hc'), mul_zero, div_eq_mul_inv]
    exact max_le (mul_le_mul_of_nonneg_right hmn (inv_nonneg.mpr hpos.le))
      (mul_nonneg hr (inv_nonneg.mpr hpos.le))

end Oscillation

namespace Oscillation
variable {p : ℕ} [Fact p.Prime]
variable {ι : Type*} [Finite ι] {A : ℕ → Subfield Z} {y : ι → Z}
variable (o : Oscillation p (A 0)) (l : FrobeniusTower p y A)
include l

omit [IsUltrametricDist Z] in
theorem vanishes (hy : ∀ n i, o.value n (y i) = 0) (n) :
    ∀ x ∈ A n, o.value n x = 0 := by
  induction n with
  | zero => exact fun _ _ => o.base _
  | succ n ih =>
    let R := o.ring (n + 1) ⊤ le_rfl (by simp)
    have h : (A (n + 1)).toSubring ≤ R :=
      (l.step n).le_subring
        (fun i => ⟨(l.step 0).mem i, trivial, (hy _ _).le⟩)
        (fun x hx => by
          have hx' := l.antitone (Nat.zero_le n) hx
          exact ⟨(A 0).pow_mem hx' _, trivial, by
            rw [o.frobenius n hx', ih x hx, zero_pow (NeZero.ne p)]⟩)
    exact fun _ hx => le_antisymm (h hx).2.2 (o.nonneg _ _)

variable [CharP Z p]

private theorem via {j n : ℕ} {z : Z} (t : ResidueWitness (A j) (A (j + 1)) z)
    {r : ℝ} (hz : o.value n z ≤ r) (h : ∀ x ∈ A (j + 1), ‖x‖ ≤ 1 → o.value n x ≤ r) :
    ∀ x ∈ A j, ‖x‖ ≤ 1 → o.value n x ≤ r := by
  have hr := (o.nonneg _ _).trans hz
  let R := o.ring n (UnitBall.subring Z) hr fun _ hx => mul_le_of_le_one_right hr hx
  have hR := (l.step j).unitBall_subset (R := R) t
    ⟨l.antitone (Nat.zero_le _) t.mem, t.norm_le_one, hz⟩
    (fun _ hx hx' => ⟨l.antitone (Nat.zero_le _) hx, hx', h _ hx hx'⟩)
  exact fun x hx hx' => (hR x hx hx').2.2

/-- After some stage, peaks propagate, and they are detected exactly at
a given offset; one level lower we have a uniform strict bound. -/
private theorem detect (hy : ∀ n i, o.value n (y i) = 0)
    (h : ∃ n x, x ∈ A 0 ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value n x) :
    ∃ (m e : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ j ≥ m,
      (∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      (∀ z, ResidueWitness (A j) (A (j + 1)) z → 1 ≤ o.value (e + j + 1) z) ∧
      (∀ x ∈ A j, ‖x‖ ≤ 1 → o.value (e + j) x ≤ r) := by
  classical
  let moves (d j : ℕ) (x : Z) := x ∈ A j ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value (d + j) x
  have ex : ∃ d j x, moves d j x := h.elim fun d h => ⟨d, 0, h⟩
  obtain ⟨m, a, ha⟩ := Nat.find_spec ex
  have dpos : 0 < Nat.find ex := Nat.pos_of_ne_zero fun hd => ha.2.2.not_gt
    (by rw [hd, zero_add, o.vanishes l hy m a ha.1]; exact zero_lt_one)
  let e := Nat.find ex - 1
  have he : ∀ j, Nat.find ex + j = e + j + 1 := by intro; unfold e; omega
  have low (j) : ∀ x ∈ A j, ‖x‖ ≤ 1 → o.value (e + j) x < 1 :=
    fun x hx hx' => lt_of_not_ge fun hn => Nat.find_min ex
      (show e < Nat.find ex by unfold e; omega) ⟨j, x, hx, hx', hn⟩
  let r := o.value (e + m) a
  have hr : 0 ≤ r := o.nonneg _ _
  have hr' : r < 1 := low m a ha.1 ha.2.1
  let test (j : ℕ) (z : Z) := moves (Nat.find ex) j z ∧ o.value (e + j) z ≤ r
  have succ {j z} (t : test j z) : test (j + 1) (z ^ p) := by
    have hm := l.antitone (Nat.zero_le _) t.1.1
    refine ⟨⟨(l.step j).pow_mem t.1.1, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) t.1.2.1,
      by rw [← add_assoc, o.frobenius _ hm]; exact one_le_pow₀ t.1.2.2⟩, ?_⟩
    rw [← add_assoc, o.frobenius _ hm]
    exact (pow_le_pow_left₀ (o.nonneg _ _) t.2 p).trans (pow_le_of_le_one hr hr'.le (NeZero.ne p))
  have peak {j z} (t : test j z) : ResidueWitness (A j) (A (j + 1)) z :=
    o.residueWitness_of_gap (e + j + 1) _ (l.antitone (Nat.zero_le _)) (low _) (l.antitone
        (Nat.zero_le _))
      t.1.1 t.1.2.1 ((he j) ▸ t.1.2.2)
  have testable j (hj : m ≤ j) : ∃ z, test j z := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨a, ha, le_rfl⟩
    | succ _ _ ih => obtain ⟨_, t⟩ := ih; exact ⟨_, succ t⟩
  -- Now strengthen the low bound to uniform r using these peaks.
  have hlow d (hd : d ≤ e) j (hj : m ≤ j) :
      ∀ x ∈ A j, ‖x‖ ≤ 1 → o.value (d + j) x ≤ r := by
    induction d generalizing j with
    | zero => exact fun x hx _ => by rw [zero_add, o.vanishes l hy j x hx]; exact hr
    | succ d ih =>
      obtain ⟨z, t⟩ := testable j hj
      apply o.via l (peak t) ((o.mono (Nat.add_le_add_right hd j) _).trans t.2)
      rw [Nat.succ_add]
      exact ih (Nat.le_of_succ_le hd) _ (Nat.le_succ_of_le hj)
  refine ⟨m, e, r, hr, hr', fun j hj => ?_⟩
  obtain ⟨x, t⟩ := testable j hj
  refine ⟨⟨_, peak t, peak (succ t)⟩, ?_, hlow _ le_rfl j hj⟩
  intro z hz
  have hm : 1 ≤ o.value (e + j + 1) x := (he j) ▸ t.1.2.2
  have hh : 1 ≤ max (o.value (e + j + 1) z) r :=
    hm.trans (o.via l hz (le_max_left _ _)
      (fun y h h' => le_max_of_le_right (hlow _ le_rfl _ (Nat.le_succ_of_le hj) y h h'))
      x t.1.1 t.1.2.1)
  exact (le_max_iff.mp hh).resolve_right hr'.not_ge

theorem exists_approximation_stage (hy : ∀ n i, o.value n (y i) = 0)
    (h : ∃ n x, x ∈ A 0 ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value n x)
    {s : Saturation Z} (hA : ∀ j, s.DiagonalStable (A j))
    [AllRadii ↥(⨅ j, A j)] :
    ∃ m : ℕ,
      (∀ j ≥ m, ∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      ∀ x ∈ A m, ∀ r, 0 ≤ r → (∀ n, o.value n x ≤ r) →
        ∃ a ∈ ⨅ j, A j, ‖x - a‖ ≤ r := by
  obtain ⟨m, e, r, hr, hr', hd⟩ := o.detect l hy h
  refine ⟨m, fun j hj => (hd j hj).1, fun x hx r' hr'₀ hF => ?_⟩
  let B := ⨅ j, A j
  have hB n : ∀ a ∈ B, o.value n a = 0 :=
    fun a ha => o.vanishes l hy n a (iInf_le A n ha)
  have := (Saturation.DiagonalStable.iInf hA).sphericallyComplete
  refine o.exists_near_of_residueWitness (iInf_le A m) (l.antitone (Nat.zero_le _)) B le_rfl Set.univ
    (fun n _ => hB n) hx hr'₀ (fun n _ => hF n)
    (fun n _ a ha _ => (hB n a ha).le.trans hr'₀) ?_
  intro z hz b _ hb
  by_contra! hlt
  let u := max b r
  have hu : 0 ≤ u := le_max_of_le_right hr
  have hu' : u < 1 := max_lt hlt hr'
  have hz₀ := l.antitone (Nat.zero_le _) hz.mem
  have ex (j) : ∃ a ∈ A j, ‖z - a‖ ≤ u := by
    induction j with
    | zero => exact ⟨z, hz₀, by simpa⟩
    | succ j ih =>
      obtain hj | hj := lt_or_ge j m
      · exact ⟨z, l.antitone hj hz.mem, by simpa⟩
      obtain ⟨a, ha, ha'⟩ := ih
      have ha₀ := l.antitone (Nat.zero_le _) ha
      have ha₁ : ‖a‖ ≤ 1 := by simpa using Ultrametric.sub hz.norm_le_one (ha'.trans hu'.le)
      have hm n : o.value n a ≤ u := by
        rw [← sub_sub_cancel z a]
        exact (o.sub n hz₀ ((A 0).sub_mem hz₀ ha₀)).trans
          (max_le (le_max_of_le_left (hb n trivial)) ((o.le_norm _ _).trans ha'))
      have := (hA (j + 1)).sphericallyComplete
      obtain ⟨c, hc, hc'⟩ := o.exists_near_of_residueWitness (l.step j).le (l.antitone (Nat.zero_le _)) B
        (iInf_le A _) {e + j + 1} (fun n _ => hB n) ha hu (fun n _ => hm n)
        (by
          rintro _ rfl z hz hz'
          exact le_max_of_le_right ((hd (j + 1) (Nat.le_succ_of_le hj)).2.2 z hz (hz'.trans ha₁)))
        (fun w hw _ _ hw' => ((hd j hj).2.1 w hw).trans (hw' _ rfl))
      exact ⟨c, hc, Ultrametric.trans ha' hc'⟩
  obtain ⟨a, ha, ha'⟩ := Saturation.DiagonalStable.exists_mem_iInf hA l.antitone ex
  exact (hz.one_le_norm_sub a ha).not_gt (ha'.trans_lt hu')

theorem exists_residueWitness (hy : ∀ n i, o.value n (y i) = 0)
    (h : ∃ n x, x ∈ A 0 ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value n x)
    {s : Saturation Z} (hA : ∀ j, s.DiagonalStable (A j))
    {k : Subfield Z} [AllRadii k] (hk : k ≤ ⨅ j, A j)
    {x : Z} (hx : x ∈ A 0) {r : ℝ} (hr : 0 < r) (hf : ∀ n, o.value (n + 1) x = r) :
    ∃ m : ℕ,
      (∀ j ≥ m, ∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      ∃ c ∈ k, c ≠ 0 ∧ ∃ a ∈ ⨅ j, A j, ResidueWitness (A m) (A (m + 1)) (x ^ p ^ m / c - a) := by
  have : AllRadii ↥(⨅ j, A j) := by
    constructor
    intro t ht
    obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := k) t ht
    exact ⟨Subfield.inclusion hk c, hc⟩
  obtain ⟨m, ht, hd⟩ := o.exists_approximation_stage l hy h hA
  have eq j n : o.value (n + 1 + j) (x ^ p ^ j) = r ^ p ^ j := by
    induction j with
    | zero => simpa using hf n
    | succ j ih => rw [pow_succ, pow_mul, ← add_assoc, o.frobenius _ ((A 0).pow_mem hx _), ih, pow_mul]
  obtain ⟨⟨c, hc⟩, cn⟩ := AllRadii.exists_norm_eq (R := k) _ (pow_pos hr (p ^ m))
  change ‖c‖ = _ at cn
  have cp : 0 < ‖c‖ := cn.symm ▸ pow_pos hr _
  have cne := norm_pos_iff.mp cp
  obtain ⟨a, ha, ha'⟩ := hd _ (l.pow_mem hx m) _ cp.le fun n =>
    (o.mono (show n ≤ n + 1 + m by omega) _).trans ((eq _ _).trans cn.symm).le
  refine ⟨m, ht, c, hc, cne, a / c, div_mem ha (hk hc), ?_⟩
  rw [div_sub_div_same]
  refine ⟨(A m).div_mem ((A m).sub_mem (l.pow_mem hx m) (iInf_le A m ha)) (iInf_le A m (hk hc)),
    by rw [norm_div]; exact (div_le_one cp).mpr ha', fun u hu => ?_⟩
  rw [div_sub' cne, sub_sub, norm_div, le_div_iff₀ cp, one_mul, cn, ← eq m 0, zero_add,
    add_comm 1 m]
  let v := a + c * u
  have hv : v ∈ A (m + 1) := (A _).add_mem (iInf_le A _ ha) ((A _).mul_mem (iInf_le A _ (hk hc)) hu)
  have hv₀ := l.antitone (Nat.zero_le _) hv
  have h := o.sub (m + 1) hv₀ ((A 0).sub_mem hv₀ ((A 0).pow_mem hx (p ^ m)))
  rw [sub_sub_cancel, o.vanishes l hy _ _ hv, max_eq_right (o.nonneg _ _)] at h
  exact h.trans ((o.le_norm _ _).trans (norm_sub_rev ..).le)

end Oscillation

/-! ## Oscillation from bounded power series -/

open BoundedSeries

variable {p : ℕ} [Fact p.Prime] [CharP Z p] {D : Subfield Z}

/-- The maximum of the norms of the coefficients at orders strictly between
zero and `p ^ n` is an oscillation. On an affine shift it detects the slope. -/
theorem exists_oscillation (τ : D →+*₁ BoundedSeries D) :
    ∃ o : Oscillation p D, (∀ n (x : D) i, 0 < i → i < p ^ n → ‖coeff i (τ x)‖ ≤ o.value n x) ∧
      ∀ x a c : D, τ x = C a + C c * X → ∀ n, o.value (n + 1) x = ‖c‖ := by
  classical
  let g (x : Z) (i : ℕ) := if h : 0 < i ∧ x ∈ D then ‖coeff i (τ ⟨x, h.2⟩)‖ else 0
  choose w hw using fun (n : ℕ) x => Finite.exists_max (fun i : Fin (p ^ n) => g x i)
  let F n x := g x (w n x)
  have lower (n) (x : D) i (hi : 0 < i) (hi' : i < p ^ n) :
      ‖coeff i (τ x)‖ ≤ F n x :=
    le_trans (by change _ ≤ g x i; rw [show g _ _ = _ from dite_eq_left ⟨hi, x.property⟩])
      (hw n x ⟨i, hi'⟩)
  have casesF {n x} : F n x = 0 ∨ ∃ i, 0 < i ∧ i < p ^ n ∧
      ∃ h : x ∈ D, F n x = ‖coeff i (τ ⟨x, h⟩)‖ := by
    unfold F g
    split
    next h => exact .inr ⟨_, h.1, (w n x).isLt, h.2, rfl⟩
    next => exact .inl rfl
  have nn n x : 0 ≤ F n x := by unfold F g; split; exacts [norm_nonneg _, le_rfl]
  have sm (x : D) i : ‖coeff i (τ x)‖ ≤ ‖(x : Z)‖ :=
    (norm_coeff_le ..).trans (τ.norm_le x)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' := hp.trans' Nat.zero_lt_one
  have upper {n} (x : D) {r} (hr : 0 ≤ r)
      (h : ∀ i, 0 < i → i < p ^ n → ‖coeff i (τ x)‖ ≤ r) : F n x ≤ r := by
    rcases @casesF n x with e | ⟨i, hi, hi', _, e⟩
    · exact e.le.trans hr
    · exact e.le.trans (h i hi hi')
  refine ⟨⟨F, nn, ?_, ?_, ?_, ?_, ?_, ?_⟩, lower, ?_⟩
  · intro n x
    rcases @casesF n x with e | ⟨_, -, -, _, e⟩
    · exact e.le.trans (norm_nonneg _)
    · exact e.le.trans (sm _ _)
  · intro m n h x
    exact hw n x ⟨_, (w m x).isLt.trans_le (pow_le_pow_right₀ hp.le h)⟩
  · intro n x y hx hy
    refine upper (⟨x, hx⟩ - ⟨y, hy⟩) (le_max_of_le_left (nn ..)) ?_
    intro i hi hi'
    rw [map_sub, map_sub]
    exact Ultrametric.sub (le_max_of_le_left (lower _ _ i hi hi')) (le_max_of_le_right (lower _ _ i hi hi'))
  · intro n x y hx hy
    have hp := mul_nonneg (nn n x) (norm_nonneg y)
    refine upper (⟨x, hx⟩ * ⟨y, hy⟩) (le_max_of_le_left hp) ?_
    intro i hi hi'
    rw [map_mul, coeff_mul]
    refine Ultrametric.sum (le_max_of_le_left hp) ?_
    rintro ⟨j, k⟩ hjk
    replace hjk : j + k = i := Finset.mem_antidiagonal.mp hjk
    rcases j with _|j
    · exact le_max_of_le_right (Ultrametric.mul (sm _ _) (lower n _ k (by omega) (by omega)))
    · exact le_max_of_le_left (Ultrametric.mul (lower n _ (j + 1) (Nat.succ_pos _) (by omega)) (sm _ _))
  · intro n x hx
    let y : D := ⟨x, hx⟩
    have powc i : coeff i (τ (y ^ p)) =
        if p ∣ i then coeff (i / p) (τ y) ^ p else 0 := by
      rw [map_pow, ← coeff_toPowerSeries, map_pow]
      simpa only [pow_one, coeff_toPowerSeries] using
        OAI.RingTheory.PowerSeries.coeff_char_pow_iterate p 1 i (toPowerSeries (τ y))
    apply le_antisymm
    · have hr := pow_nonneg (nn n x) p
      refine upper (y ^ p) hr ?_
      intro i hi hi'
      rw [powc]; split
      next hd =>
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (lower n y _
          (Nat.div_pos (Nat.le_of_dvd hi hd) hp')
          ((Nat.div_lt_iff_lt_mul hp').mpr (by rwa [← pow_succ]))) p
      next => rwa [norm_zero]
    · rcases @casesF n x with e | ⟨i, hi, hi', _, e⟩
      · rw [e, zero_pow hp'.ne']; exact nn ..
      · have h := lower (n + 1) (y ^ p) (p * i) (Nat.mul_pos hp' hi)
          (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hi' hp')
        rw [powc, ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hp', norm_pow] at h
        rw [e]; exact h
  · intro x
    rcases @casesF 0 x with e | ⟨i, hi, hi', _⟩
    · exact e
    · rw [pow_zero] at hi'; omega
  · intro x a c h n
    change F (n + 1) x = _
    have eq i (hi : 0 < i) : coeff i (τ x) = if i = 1 then c else 0 := by
      rw [h, map_add, coeff_C, ite_eq_right hi.ne', zero_add, coeff_C_mul, coeff_X]
      split
      · exact mul_one _
      · exact mul_zero _
    apply le_antisymm
    · refine upper x (norm_nonneg _) fun i hi _ => ?_
      rw [eq i hi]
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · have h := lower (n + 1) x 1 Nat.one_pos (one_lt_pow₀ hp (Nat.succ_ne_zero _))
      rwa [eq 1 Nat.one_pos, ite_eq_left rfl] at h

end OAI.AlgebraicGeometry.Resolution.Arcs
