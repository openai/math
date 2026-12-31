module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Crown

/-! # Core order calculus

Near the axis center, the cap is built to vanish to high order,
counting area as a variable of weight two. We need also actual
constant-factor bounds for derivatives on the unit core. This file gives:
* The filtered algebra “vanishes through weight n-1 with bounded derivatives”.
* The gain for the Euler defect, for approximate homogeneity.
* Quantitative bounds by mean value.
* An elliptic recursion from pure axial vanishing to weighted vanishing.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap
open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale] {q : Chart}

/-- Unit core for area-axial profiles. -/
def core : Set Chart := {q | q ∈ face ∧ size q ≤ 1}

theorem face_page : face ⊆ page := fun _ h => ⟨h.1, trivial⟩

theorem core_page : core ⊆ page := fun _ h => face_page h.1

theorem zero_core : (0 : Chart) ∈ core := by
  refine ⟨⟨⟨.inl le_rfl, .inl ?_⟩, le_rfl⟩, ?_⟩
  · show (0 : 𝓡) ≤ _
    norm_num
  · simp [size]

theorem size_abs (q : Chart) : |q.2| ≤ size q := le_max_right _ _
theorem size_nonneg (q : Chart) : 0 ≤ size q := (abs_nonneg _).trans (size_abs q)

theorem size_sq (hq : q ∈ face) : q.1 ≤ size q ^ 2 :=
  (sq_csqrt hq.2).symm.trans_le
    (pow_le_pow_left₀ (csqrt_nonneg _) (le_max_left _ _) _)

/-! ## The filtered algebra -/

inductive Axis | a | z

namespace Axis

def wt : Axis → ℕ
  | a => 2
  | z => 1

def vec : Axis → Chart
  | a => (1, 0)
  | z => (0, 1)

abbrev d (i : Axis) (f : Profile) := dirDerivWithin univ i.vec f

def total : List Axis → ℕ
  | [] => 0
  | i :: l => wt i + total l

abbrev iter (l : List Axis) : Profile → Profile := cds univ (l.map vec).reverse

theorem iter_cons (l : List Axis) (i : Axis) (f : Profile) :
    iter (i :: l) f = iter l
      (d i f) := by rw [iter, List.map_cons, List.reverse_cons, cds_append]; rfl

end Axis

open Axis

/-- Where we want constant-factor control. -/
structure Window where
  dom : Set Chart
  face : dom ⊆ face
  zero : 0 ∈ dom

abbrev Window.core : Window := ⟨Cap.core, fun _ h => h.1, zero_core⟩
abbrev Window.full : Window := ⟨Cap.face, Set.Subset.rfl, zero_core.1⟩

variable {S : Window} {f g : Profile} {n m : ℕ}

/-- Criterion on one derivative. -/
structure Meets (S : Window) (n : ℕ) (f : Profile) : Prop where
  finite : ∃ C : 𝓡, 0 ≤ C ∧ C ≼ₐ 1 ∧ ∀ q ∈ S.dom, |f q| ≤ C
  zero : 0 < n → f 0 = 0

/-- Bounded derivatives with order of vanishing.
Our physical domain `face` is on the nonnegative side in area,
but the profiles extend smoothly in `page`. -/
structure Weight (S : Window) (n : ℕ) (f : Profile) : Prop where
  reg : RegularOn f page
  all : ∀ l, Meets S (n - total l) (iter l f)

theorem Weight.meets (h : Weight S n f) : Meets S n f := h.all []

theorem Weight.at_page (h : Weight S n f) (hq : q ∈ page) : RegularAt f q :=
  h.reg.regAt (op_page.mem_nhds hq)

theorem reg_d (h : RegularOn f page) (i : Axis) : RegularOn (i.d f) page :=
  h.cds_univ op_page [i.vec]

theorem Weight.der (h : Weight S n f) (i : Axis) : Weight S (n - wt i) (i.d f) where
  reg := reg_d h.reg i
  all l := by rw [Nat.sub_sub]; rw [← iter_cons]; exact h.all (i :: l)

theorem Weight.step (hr : RegularOn f page) (h : Meets S n f)
    (hd : ∀ i, Weight S (n - wt i) (d i f)) : Weight S n f where
  reg := hr
  all
    | [] => h
    | i :: l => by rw [iter_cons, total, ← Nat.sub_sub]; exact (hd i).all l

theorem Meets.mono (h : Meets S n f) (hle : m ≤ n) : Meets S m f :=
  ⟨h.finite, fun p => h.zero (p.trans_le hle)⟩

theorem Weight.mono (h : Weight S n f) (hle : m ≤ n) : Weight S m f :=
  ⟨h.reg, fun l => (h.all l).mono (Nat.sub_le_sub_right hle _)⟩

theorem Meets.restrict {T : Window} (h : Meets S n f) (sub : T.dom ⊆ S.dom)
    (e : EqOn g f T.dom) : Meets T n g where
  finite := by
    obtain ⟨C, a, b, H⟩ := h.finite
    exact ⟨C, a, b, fun q hq => by rw [e hq]; exact H q (sub hq)⟩
  zero p := (e T.zero).trans (h.zero p)

theorem Weight.restrict {T : Window} (h : Weight S n f) (hr : RegularOn g page) (sub : T.dom ⊆ S.dom)
    (e : ∀ q ∈ T.dom, g =ᶠ[𝓝 q] f) : Weight T n g :=
  ⟨hr, fun l => (h.all l).restrict sub (fun q hq => cds_congr_nhds (e q hq) _)⟩

theorem Weight.congr (h : Weight S n f) (e : EqOn g f page) : Weight S n g :=
  h.restrict (h.reg.congr e) .rfl (fun _ hq =>
    Eventually.mono (op_page.mem_nhds (face_page (S.face hq))) fun _ hx => e hx)

theorem Meets.add (h : Meets S n f) (k : Meets S n g) :
    Meets S n (fun q => f q + g q) where
  finite := by
    obtain ⟨C, c, hc, b⟩ := h.finite
    obtain ⟨D, d, hd, b'⟩ := k.finite
    exact ⟨C + D, add_nonneg c d, Arch.add hc hd, fun q hq =>
      (abs_add_le _ _).trans (add_le_add (b q hq) (b' q hq))⟩
  zero p := by rw [h.zero p, k.zero p, add_zero]

theorem Meets.mul (h : Meets S n f) (k : Meets S m g) :
    Meets S (n + m) (fun q => f q * g q) where
  finite := by
    obtain ⟨C, c, hc, b⟩ := h.finite
    obtain ⟨D, d, hd, b'⟩ := k.finite
    refine ⟨C * D, mul_nonneg c d, Arch.mul_unit hc hd, fun q hq => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (b q hq) (b' q hq) (abs_nonneg _) c
  zero p := by
    rcases Nat.eq_zero_or_pos n with rfl | p
    · rw [k.zero (by omega), mul_zero]
    · rw [h.zero p, zero_mul]

private theorem Meets.bridge {l : List Axis} {r : Profile}
    (h : Meets S n (iter l f)) (k : Meets S n (iter l g))
    (hf : RegularOn f page) (hg : RegularOn g page)
    (e : EqOn r (fun q => f q + g q) page) :
    Meets S n (iter l r) := by
  refine (h.add k).restrict .rfl fun q hq => ?_
  have hpage := op_page.mem_nhds (face_page (S.face hq))
  rw [iter, cds_congr_nhds (e.eventuallyEq_of_mem hpage)]
  exact (hf.regAt hpage).cdr.cds_add (hg.regAt hpage).cdr _

namespace Weight

theorem add (h : Weight S n f) (k : Weight S n g) :
    Weight S n (fun q => f q + g q) :=
  ⟨h.reg.add k.reg, fun l =>
    (h.all l).bridge (k.all l) h.reg k.reg (fun _ _ => rfl)⟩

theorem mul (h : Weight S n f) (k : Weight S m g) :
    Weight S (n + m) (fun q => f q * g q) where
  reg := h.reg.mul k.reg
  all l := by
    induction l generalizing n m f g with
    | nil => exact h.meets.mul k.meets
    | cons i l ih =>
      rw [iter_cons, total]
      refine ((ih (h.der i) k).mono (by omega)).bridge
        ((ih h (k.der i)).mono (by omega)) ((h.der i).reg.mul k.reg)
        (h.reg.mul (k.der i).reg) ?_
      intro q hq
      exact (((h.at_page hq).cdat i.vec).mul ((k.at_page hq).cdat i.vec)).2

theorem const' {c : 𝓡} (hc : c ≼ₐ 1) (hz : 0 < n → c = 0) :
    Weight S n (fun _ => c) where
  reg := RegularOn.const _
  all l := by
    cases l with
    | nil => exact ⟨⟨|c|, abs_nonneg _, Arch.abs hc, fun _ _ => le_rfl⟩, hz⟩
    | cons i l =>
      rw [iter]
      have e (q : Chart) := cds_const (S := univ) (x := q) c
        (vs := ((i :: l).map vec).reverse) (by simp)
      exact ⟨⟨0, le_rfl, Arch.zero _, fun q _ => by rw [e, abs_zero]⟩, fun _ => e 0⟩

theorem zero : Weight S n (fun _ => 0) := const' (Arch.zero _) (fun _ => rfl)

theorem const {c : 𝓡} (hc : c ≼ₐ 1) : Weight S 0 (fun _ => c) :=
  const' hc (by simp)

theorem mul₀ (h : Weight S 0 f) (k : Weight S m g) : Weight S m (fun q => f q * g q) :=
  (h.mul k).mono (zero_add m).ge

theorem neg (h : Weight S n f) : Weight S n (fun q => -f q) :=
  ((const (Arch.neg (Arch.refl 1))).mul₀ h).congr fun _ _ => (neg_one_mul _).symm

theorem sub (h : Weight S n f) (k : Weight S n g) :
    Weight S n (fun q => f q - g q) :=
  (h.add k.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem pow (h : Weight S n f) (p : ℕ) : Weight S (n * p) (fun q => f q ^ p) := by
  induction p with
  | zero => simpa using const (Arch.refl 1)
  | succ p ih =>
    rw [Nat.mul_succ]
    exact (ih.mul h).congr (fun _ _ => pow_succ _ _)

theorem fst : Weight S 2 Prod.fst := by
  refine step RegularOn.id.fst ⟨⟨1, zero_le_one, Arch.refl _, fun q hq => ?_⟩, fun _ => rfl⟩ ?_
  · rw [abs_of_nonneg (S.face hq).2]
    exact (lt_one_strip (S.face hq).1).le
  intro i
  cases i
  · exact (const (Arch.refl 1)).congr
      (fun q _ => (HasRegularDerivAlongAt.id (x := q) (v := a.vec)).fst.2)
  · exact zero.congr (fun q _ => (HasRegularDerivAlongAt.id (x := q) (v := z.vec)).fst.2)

theorem snd : Weight .core 1 Prod.snd := by
  refine step RegularOn.id.snd ⟨⟨1, zero_le_one, Arch.refl _, fun q hq =>
    (size_abs q).trans hq.2⟩, fun _ => rfl⟩ ?_
  intro i
  cases i
  · exact zero.congr (fun q _ => (HasRegularDerivAlongAt.id (x := q) (v := a.vec)).snd.2)
  · exact (const (Arch.refl 1)).congr
      (fun q _ => (HasRegularDerivAlongAt.id (x := q) (v := z.vec)).snd.2)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Profile}
    (h : ∀ i, Weight S n (F i)) : Weight S n (fun q => ∑ i ∈ s, F i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- Bounded derivatives by following a family closed under differentiation
(up to limited scalar factors). -/
theorem family {ι : Type*} (F : ι → Profile)
    (hr : ∀ i, RegularOn (F i) page)
    (hb : ∀ i, ∃ C : 𝓡, 0 ≤ C ∧ C ≼ₐ 1 ∧ ∀ q ∈ S.dom, |F i q| ≤ C)
    (hd : ∀ i v, ∃ c : 𝓡, c ≼ₐ 1 ∧ ∃ j, EqOn (d v (F i)) (fun q => c * F j q) page)
    (i) : Weight S 0 (F i) where
  reg := hr i
  all l := by
    rw [Nat.zero_sub]
    induction l generalizing i with
    | nil => exact ⟨hb i, by simp⟩
    | cons v l ih =>
      rw [iter_cons]
      obtain ⟨c, hc, j, e⟩ := hd i v
      refine ((const hc).meets.mul (ih j)).restrict .rfl fun q hq => ?_
      have s := op_page.mem_nhds (face_page (S.face hq))
      rw [iter, cds_congr_nhds (e.eventuallyEq_of_mem s)]
      exact ((hr j).regAt s).cdr.cds_const_mul _ _

end Weight

/-! ## Homogeneity defect -/

private theorem d_euler (hr : RegularAt f q) (i : Axis) (hle : wt i ≤ n) :
    d i (euler n f) q = euler (n - wt i) (d i f) q := by
  have hh (v) := ((hr.cd v).cdat i.vec).of_eq (hr.dirDerivWithin_comm _ _)
  have h₁ := (HasRegularDerivAlongAt.id.fst.const_mul 2).mul (hh (1, 0))
  have h₂ := HasRegularDerivAlongAt.id.snd.mul (hh (0, 1))
  refine ((h₁.add h₂).sub ((hr.cdat i.vec).const_mul _)).2.trans ?_
  rw [euler, Nat.cast_sub hle]
  cases i <;> simp [d, da, dz, vec, wt] <;> ring

theorem Weight.euler_gain (h : Weight .core n f) : Weight .core (n + 1) (euler n f) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have wa := (Weight.const Arch.two).mul₀ (Weight.fst (S := .core))
    have wz := Weight.snd
    have e : Weight .core n (euler n f) :=
      (((wa.mul (h.der .a)).mono (by dsimp [wt]; omega)).add
        ((wz.mul (h.der .z)).mono (by dsimp [wt]; omega))).sub
          ((Weight.const (Arch.natCast n)).mul₀ h)
    refine step e.reg ⟨e.meets.finite, fun _ => ?_⟩ ?_
    · rcases Nat.eq_zero_or_pos n with rfl | p
      · simp [euler]
      · exact e.meets.zero p
    intro i
    rcases lt_or_ge n (wt i) with lt | le
    · exact (e.der i).mono (by omega)
    · have pos : 0 < wt i := by cases i <;> decide
      exact ((ih _ (by omega) (h.der i)).congr
        (fun _ hq => d_euler (h.at_page hq) i le)).mono (by omega)

/-! ## Growth -/

theorem area_mvt (h : RegularOn f page) (z : 𝓡) {a b : 𝓡} (ha : a ∈ strip) (hb : b ∈ strip) :
    ∃ x ∈ uIcc a b, f (b, z) - f (a, z) = da f (x, z) * (b - a) := by
  have s {x} (hx : x ∈ uIcc a b) : (x, z) ∈ page := ⟨ord_strip.uIcc_subset ha hb hx, trivial⟩
  have r : RegularOn (fun x => f (x, z)) (uIcc a b) :=
    h.comp (RegularOn.id.prod (.const _)) (fun _ hx => s hx)
  exact r.ni.mvt (f' := fun x => da f (x, z)) fun x hx =>
    hasDerivAt_dirDerivWithin_left (h.regAt (op_page.mem_nhds (s hx))).diff

/-- Movement from the axis to positive area, for later compensation too. -/
theorem from_axis (h : RegularOn f page) (hq : q ∈ face) :
    ∃ p ∈ face, p.2 = q.2 ∧ size p ≤ size q ∧
      f q - f (0, q.2) = da f p * q.1 := by
  have mem : ∀ x ∈ Icc 0 q.1, (x, q.2) ∈ face := fun _ hx =>
    ⟨ord_strip.out zero_core.1.1 hq.1 hx, hx.1⟩
  obtain ⟨x, hx, e⟩ := area_mvt h q.2 (a := 0) zero_core.1.1 hq.1
  rw [uIcc_of_le hq.2] at hx
  rw [sub_zero] at e
  exact ⟨_, mem x hx, rfl, max_le_max (csqrt_le_csqrt hx.2) le_rfl, e⟩

theorem axis_face (t : 𝓡) : (0, t) ∈ face := zero_core.1
theorem axis_page (t : 𝓡) : (0, t) ∈ page := face_page (axis_face _)
theorem regular_axis (h : RegularOn f page) : Regular (fun t => f (0, t)) :=
  h.comp ((RegularOn.const _).prod .id) (fun _ _ => axis_page _)

private theorem along_axis (h : RegularOn f page) (q : Chart) :
    ∃ p ∈ face, size p ≤ size q ∧ f (0, q.2) - f 0 = dz f p * q.2 := by
  obtain ⟨x, hx, e⟩ := ((regular_axis h).ni.mono (subset_univ (uIcc 0 q.2))).mvt
    (f' := fun x => dz f (0, x)) fun x _ =>
      hasDerivAt_dirDerivWithin_right (h.regAt (op_page.mem_nhds (axis_page x))).diff
  rw [sub_zero] at e
  have hx' := abs_sub_left_of_mem_uIcc hx
  exact ⟨_, axis_face x, max_le_max (by simp; exact csqrt_nonneg _) (by simpa using hx'), e⟩

theorem Weight.bound (h : Weight .core n f) :
    ∃ C : 𝓡, 0 ≤ C ∧ C ≼ₐ 1 ∧ ∀ q ∈ core, |f q| ≤ C * size q ^ n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pn
    · simpa using h.meets.finite
    obtain ⟨A, pA, aA, hA⟩ := ih _ (by dsimp [wt]; omega) (h.der .a)
    obtain ⟨Z, pZ, aZ, hZ⟩ := ih _ (by dsimp [wt]; omega) (h.der .z)
    refine ⟨A + Z, add_nonneg pA pZ, Arch.add aA aZ, fun q hq => ?_⟩
    have b {k : ℕ} {C v : 𝓡} {g : Profile} {p : Chart} (pC : 0 ≤ C)
        (hg : ∀ x ∈ core, |g x| ≤ C * size x ^ (n - k)) (hp : p ∈ face)
        (hs : size p ≤ size q) (hv : |v| ≤ size q ^ k) :
        |g p * v| ≤ C * size q ^ n := by
      have l := hg p ⟨hp, hs.trans hq.2⟩
      rw [abs_mul]
      have l' := l.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (size_nonneg _) hs _) pC)
      refine (mul_le_mul l' hv (abs_nonneg _) ((abs_nonneg _).trans l')).trans ?_
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (size_nonneg _) hq.2 (by omega)) pC
    obtain ⟨p, hp, _, sp, e⟩ := from_axis h.reg hq.1
    obtain ⟨y, hy, sy, e'⟩ := along_axis h.reg q
    rw [h.meets.zero pn, sub_zero] at e'
    rw [sub_eq_iff_eq_add.mp e, e', add_mul]
    exact (abs_add_le ..).trans (add_le_add
      (b pA hA hp sp (by rw [abs_of_nonneg hq.1.2]; exact size_sq hq.1))
      (b pZ hZ hy sy (by simpa [wt] using size_abs q)))

theorem Weight.growth (h : Weight .core n f) (hq : q ∈ core) :
    f q ≼ₐ size q ^ n :=
  let ⟨_, _, lim, b⟩ := h.bound
  (Arch.trans (Arch.of_abs_le ((b q hq).trans (le_abs_self _))))
    (Arch.mul_unit lim (Arch.refl _))

theorem cds_iterate (f : Profile) (v : Chart) (j : ℕ) :
    (dirDerivWithin univ v)^[j] f = cds univ (List.replicate j v) f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ, cds_cons]

theorem mixed (f : Profile) (i j : ℕ) :
    da^[i] (dz^[j] f) = cds univ
      (List.replicate i (1, 0) ++ List.replicate j (0, 1)) f := by
  unfold da dz
  rw [cds_iterate, cds_iterate, cds_append]

theorem Weight.der_iter (h : Weight .core n f) (v : Axis) (k : ℕ) :
    Weight .core (n - v.wt * k) ((d v)^[k] f) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.sub_sub]
    exact ih.der v

def scaled (f : Profile) (q : Chart) := base * f q

theorem Weight.order (h : Weight .core n f) : CoreOrder n (scaled f) := by
  intro q hq hq1 i j
  have hc : q ∈ core := ⟨hq, hq1⟩
  unfold scaled
  rw [mixed, (h.at_page (core_page hc)).cdr.cds_const_mul,
    ← mixed]
  refine Arch.mul (Arch.refl _) ?_
  have b := ((h.der_iter .z j).der_iter .a i).growth hc
  rw [Nat.sub_sub, add_comm, show wt z * j = j by simp [wt]] at b
  exact b

theorem Weight.order_euler (h : Weight .core n f) : CoreOrder (n + 1) (euler n (scaled f)) := by
  have E : euler n (scaled f) = scaled (euler n f) := by
    funext q
    have d (v) : dirDerivWithin univ v (scaled f) q = base *
      dirDerivWithin univ v f q := dirDerivWithin_smul_post ..
    unfold euler da dz
    rw [d, d]
    unfold scaled
    ring
  rw [E]
  exact h.euler_gain.order

/-! ## Elliptic recursion -/

private def lap (m : ℕ) (f : Profile) (q : Chart) :=
  2 * q.1 * da (da f) q + 2 * (m + 1) * da f q + dz (dz f) q

/-- Harmonicity for a radial amplitude. -/
def Harmonic (m : ℕ) (f : Profile) : Prop :=
  ∀ q ∈ page, 2 * q.1 * da (da f) q + 2 * (m + 1) * da f q + dz (dz f) q = 0

private def inc : Axis → ℕ | .a => 1 | .z => 0

private theorem lap_der (hr : RegularAt f q) (i : Axis) :
    d i (lap m f) q = lap (m + inc i) (d i f) q := by
  have h₁ := ((hr.cd a.vec).cdat i.vec).of_eq (hr.dirDerivWithin_comm _ _)
  have h₂ (v) := (((hr.cd v).cd v).cdat i.vec).of_eq ((hr.cds_dirDerivWithin [v, v] _).symm)
  have h₃ := (HasRegularDerivAlongAt.id.fst.const_mul 2).mul (h₂ a.vec)
  refine ((h₃.add (h₁.const_mul _)).add (h₂ z.vec)).2.trans ?_
  cases i <;> simp [cds, lap, inc, vec, d, da, dz]
  ring

private theorem harmonic_der (hr : RegularOn f page) (h : Harmonic m f) (i : Axis) :
    Harmonic (m + inc i) (d i f) := by
  intro q hq
  have s := op_page.mem_nhds hq
  have e : lap m f =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [s] with p hp
    exact h p hp
  exact (lap_der (hr.regAt s) i).symm.trans
    ((cds_congr_nhds e [i.vec]).trans (dirDerivWithin_const _ _))

/-- If the elliptic profile vanishes through degree n-1 on the axis,
it vanishes through that weighted degree at the center. -/
theorem Weight.of_axis (h : Weight .core 0 f) (hl : Harmonic m f)
    (hz : ∀ j, j < n → dz^[j] f 0 = 0) :
    Weight .core n f := by
  induction n using Nat.strong_induction_on generalizing m f with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact h
    refine step h.reg ⟨h.meets.finite, fun _ => hz 0 pos⟩ ?_
    intro i
    have : 0 < i.wt := by cases i <;> decide
    refine ih _ (by omega) ((h.der i).mono (Nat.zero_le _)) (harmonic_der h.reg hl i) fun j hj => ?_
    cases i with
    | z => exact hz (j + 1) (by change j < n - 1 at hj; omega)
    | a =>
      -- A transverse derivative at the axis recovers from two axial derivatives.
      have hp (k) : Harmonic m (dz^[k] f) := by
        induction k with
        | zero => exact hl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact harmonic_der (h.der_iter .z k).reg ih .z
      have h0 := core_page zero_core
      have e := hp j 0 h0
      have d : dz (dz (dz^[j] f)) 0 = 0 := by
        have aux := hz (j + 1 + 1) (by change j < n - 2 at hj; omega)
        rwa [Function.iterate_succ_apply', Function.iterate_succ_apply'] at aux
      rw [d, add_zero, Prod.fst_zero, mul_zero, zero_mul, zero_add] at e
      unfold dz Axis.d
      rw [cds_iterate, (h.at_page h0).cds_dirDerivWithin, ← cds_iterate]
      exact (mul_eq_zero.mp e).resolve_left (by positivity)

end HarmonicTransfer.Cap

end

end OAI.MathematicalPhysics.NavierStokes
