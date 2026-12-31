module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Kernel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Smale
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.Analysis.AsymptoticField.Glue
public import OAI.Analysis.AsymptoticField.FlatAt


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian.Disk

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

section

/-! ### Periodic extension

Preservation of regularity (including global NI), given an equality across the seam. -/

def wrap (t : 𝓡) := cbar 1 (t - 1 / 2) + 1 / 2

lemma wrap_mem (t : 𝓡) : wrap t ∈ Icc 0 1 := by
  obtain ⟨h, h'⟩ := cbar_mem zero_lt_one (t - 1 / 2)
  exact ⟨neg_le_iff_add_nonneg.mp h,
    (add_le_add_left h'.le _).trans (add_halves (1 : 𝓡)).le⟩

lemma wrap_id {t} (h : t ∈ Ico 0 1) : wrap t = t := by
  rw [wrap, cbar_of_mem ⟨le_sub_iff_add_le.mpr (((neg_add_cancel _).trans_le h.1)),
    sub_lt_iff_lt_add.mpr (h.2.trans_eq (add_halves _).symm)⟩, sub_add_cancel]

lemma wrap_periodic : Function.Periodic wrap 1 := by
  intro t
  rw [wrap, wrap, add_sub_right_comm, cbar_periodic zero_le_one]

variable {Y : Type} {f : 𝓡 → Y}

def Seam (f : 𝓡 → Y) := ∀ t, |t| ≤ 1 / 4 → f (t + 1) = f t

lemma Seam.wrap_eq (h : Seam f) {t} (ht : t ∈ Icc (-(1 / 4)) (1 / 4 + 1)) :
    f (wrap t) = f t := by
  obtain ⟨hl, hu⟩ := ht
  rcases lt_or_ge t 0 with ht | ht
  · have low : -1 ≤ t := le_trans (by norm_num) hl
    rw [← wrap_periodic t, wrap_id ⟨neg_le_iff_add_nonneg.mp low,
      (add_lt_of_neg_left _ ht)⟩]
    exact h _ (abs_le.mpr ⟨hl, ht.le.trans (by norm_num)⟩)
  rcases lt_or_ge t 1 with ht'|ht'
  · rw [wrap_id ⟨ht, ht'⟩]
  · have low := sub_nonneg.mpr ht'
    have high := sub_le_iff_le_add.mpr hu
    rw [← sub_add_cancel t 1, wrap_periodic _, h (t - 1) (by rwa [abs_of_nonneg low]),
      wrap_id ⟨low, high.trans_lt (by norm_num)⟩]

variable {Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]

lemma Seam.av (h : Seam f) (hf : AvReg f) : AvReg (fun t => f (wrap t)) := by
  intro t ht
  have hw := slim (wrap_mem t)
  have hg : AvReg (fun y => f (wrap t + (y - t))) :=
    hf.comp ((AvReg.const hw).add (AvReg.id.sub (AvReg.const ht)))
  refine (hg ht).congr ?_
  filter_upwards [cmag_mem_aNhd t (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
  have hy' : |y - t| < 1 / 4 := by
    change cmag _ < fixedHom (𝕜 := ℝ) (1 / 4) at hy
    rw [cmag_real, map_div₀, map_one, map_ofNat] at hy
    exact hy
  obtain ⟨l, u⟩ := abs_lt.mp hy'
  obtain ⟨l', u'⟩ := wrap_mem t
  rw [← h.wrap_eq (t := wrap t + (y - t))
    ⟨le_add_of_nonneg_of_le l' l.le, (add_le_add u' u.le).trans_eq (add_comm ..)⟩]
  unfold wrap
  rw [show cbar 1 (t - 1 / 2) + 1 / 2 + (y - t) - 1 / 2 = cbar 1 (t - 1 / 2) + (y - t) by ring,
    cbar_cbar_add, show t - 1 / 2 + (y - t) = y - 1 / 2 by ring]

omit [FiniteDimensional ℝ Y₀] in
lemma Seam.reg (h : Seam f) (hf : AvReg f) : Regular (fun t => f (wrap t)) := by
  let U := {t | |cbar 1 (t - 1 / 2)| < 1 / 2}
  let V := {t | |cbar 1 t| < 1 / 4}
  have hu : OpenRep U :=
    (OpenRep.Iio _).preimage
      ((ni_abs_cbar 1).after (NearlyInternalOn.id.sub (NearlyInternalOn.const _)))
  have hv : OpenRep V := (OpenRep.Iio _).preimage (ni_abs_cbar 1)
  have r : RegularOn wrap U := ((regularOn_cbar 1).comp (RegularOn.id.sub (RegularOn.const _))
    (fun _ h => h)).add (RegularOn.const _)
  have ru : RegularOn (fun t => f (wrap t)) U :=
    hf.regOn.comp r fun _ _ => slim (wrap_mem _)
  have rv : RegularOn (fun t => f (wrap t)) V := by
    have rg : RegularOn (fun t => f (cbar 1 t)) V := hf.regOn.comp
      ((regularOn_cbar 1).mono fun _ h => lt_trans h (by norm_num))
      fun t ht => limited_unit (by rw [cmag_real]; exact le_trans (le_of_lt ht) (by norm_num))
    apply rg.congr
    intro t ht
    dsimp only
    have ⟨l, u⟩ := abs_lt.mp (show |cbar 1 t| < 1 / 4 from ht)
    rw [← h.wrap_eq (t := cbar 1 t)
      ⟨l.le, u.le.trans (le_add_of_nonneg_right zero_le_one)⟩]
    simp [wrap, sub_eq_add_neg]
  refine (ru.union rv hu hv).mono fun t _ => ?_
  obtain ⟨l, u⟩ := cbar_mem zero_lt_one (t - 1 / 2)
  rcases l.eq_or_lt with e | l
  · right
    change |cbar 1 t| < 1 / 4
    rw [← sub_add_cancel t (1 / 2), ← cbar_cbar_add, ← e, neg_add_cancel, cbar_of_zero]
    norm_num
  exact Or.inl (abs_lt.mpr ⟨l, u⟩)

end

/-! ### Hermite approximation

Recursive division at the points; at the leaf use smoothing.
The proof of convergence threads in a weight and pullback, useful
both for the recursion step and the application.
-/

namespace Hermite

/-- Divided difference component. -/
def split (p d : Plane) (g : Plane → 𝓡) (x : Plane) :=
  intervalIntegral 0 1 fun t => fderiv 𝓡 g (p + t • (x - p)) d

/-- Recursive Hermite approximation: split affinely from point p,
approximate both residuals using the remaining points. -/
def approx (n : ℕ × ℕ) : List Plane → (Plane → 𝓡) → Plane → 𝓡
  | [], g => Kernel.leaf n g
  | p :: ps, g => fun x =>
    g p +
    (x.1 - p.1) * approx n ps (split p (1, 0) g) x +
    (x.2 - p.2) * approx n ps (split p (0, 1) g) x

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]

attribute [local fun_prop] AvReg.ci

lemma split_family {p : X → Plane} (hp : AvReg p) {g : X → Plane → 𝓡}
    (hg : Av2 g) {d : Plane} (hd : Limited d) :
    Av2 (fun t => split (p t) d (g t)) := by
  unfold split; disk_av

section

variable {p x : Plane} {g f : Plane → 𝓡}

lemma av_split (hg : AvReg g) (hp : Limited p) {d} (hd : Limited d) :
    AvReg (split p d g) :=
  (split_family (g := fun _ : 𝓡 => g)
    (AvReg.const hp) (hg.comp AvReg.id.snd) hd).right limited_zero

lemma split_congr (h : ∀ y, Limited y → g y = f y)
    (hp : Limited p) (d) (hx : Limited x) :
    split p d g x = split p d f x := by
  apply intervalIntegral_congr
  intro t ht
  have hl := hp.add ((limited_zero.uIcc limited_one ht).smul (hx.sub hp))
  dsimp only
  rw [EventuallyEq.fderiv_eq ((Asymptotic.Limited.loc hl).mono h)]

lemma split_eq (hg : AvReg g) (hp : Limited p) (hx : Limited x) :
    (x.1 - p.1) * split p (1, 0) g x + (x.2 - p.2) * split p (0, 1) g x = g x - g p := by
  let l (t : 𝓡) := p + t • (x - p)
  have hl : AvReg l := by unfold l; disk_av
  have hd d (hd : Limited d) :
      NearlyInternalOn (fun t => fderiv 𝓡 g (l t) d) (uIcc 0 1) :=
    av_interval (by disk_av) limited_zero limited_one
  have h1 := hd _ (limited_one.prod limited_zero)
  have h2 := hd _ (limited_zero.prod limited_one)
  simp only [split, ← smul_eq_mul]
  rw [← intervalIntegral_smul h1, ← intervalIntegral_smul h2, ← intervalIntegral_add
    ((NearlyInternalOn.const _).smul h1) ((NearlyInternalOn.const _).smul h2)]
  have hj := hg.comp hl
  rw [intervalIntegral_eq_sub (av_interval hj limited_zero limited_one)]
  · simp [l]
  intro t ht
  have ht := limited_zero.uIcc limited_one ht
  rw [← map_smul, ← map_smul, ← map_add, show
    (x.1 - p.1) • ((1, 0) : Plane) + (x.2 - p.2) • (0, 1) = x - p by ext <;> simp,
    show x - p = deriv l t by symm; unfold l; disk_cd; simp, ← der_comp hg hl ht]
  exact (hj.reg ht).diff.hasDerivAt.hasDerivWithinAt

variable (n : ℕ × ℕ) {ps : List Plane}

lemma approx_congr (hps : ∀ p ∈ ps, Limited p)
    (h : ∀ y, Limited y → g y = f y) :
    approx n ps g = approx n ps f := by
  induction ps generalizing g f with
  | nil =>
    refine funext fun _ => intervalIntegral_congr fun y hy => ?_
    dsimp only
    congr 2
    exact intervalIntegral_congr fun z hz => by
      dsimp only
      rw [h (z, y) ((Kernel.compact.limited hz).prod (Kernel.compact.limited hy))]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hps
    have e d : approx n ps (split p d g) = approx n ps (split p d f) :=
      ih hps (fun _ => split_congr h hp d)
    rw [approx, approx, h p hp, e, e]

lemma approx_poly (hps : ∀ p ∈ ps, Limited p) (hg : AvReg g) :
    IsPoly ((2 * n.2 + 4 * n.1) + 2 * ps.length) (approx n ps g) := by
  induction ps generalizing g with
  | nil => simpa [approx] using Kernel.leaf_poly hg n
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hps
    have h₁ := ih hps (av_split hg hp (limited_one.prod limited_zero))
    have h₂ := ih hps (av_split hg hp (limited_zero.prod limited_one))
    rw [approx, List.length_cons]
    exact .add (.add (.const _)
      (((IsPoly.fst.sub (.const _)).mul h₁).mono (by omega)))
      (((IsPoly.snd.sub (.const _)).mul h₂).mono (by omega))

lemma approx_family {g : X → Plane → 𝓡} (hg : Av2 g)
    {F : X → Plane → Plane} (hf : Av2 F) (hps : ∀ p ∈ ps, Limited p) :
    Av2 (fun t => approx n (ps.map (F t)) (g t)) := by
  induction ps generalizing g with
  | nil => simpa [approx] using Kernel.leaf_av hg n
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hps
    have h₁ := ih (split_family (hf.left hp) hg (limited_one.prod limited_zero)) hps
    have h₂ := ih (split_family (hf.left hp) hg (limited_zero.prod limited_one)) hps
    simp only [List.map_cons, approx]
    exact AvReg.add (AvReg.add (by disk_av) (AvReg.mul (by disk_av) h₁))
      (AvReg.mul (by disk_av) h₂)

end

/-- Error pulled back by F; use F-images of ps as interpolation points. -/
def err (n : ℕ × ℕ) (ps : List Plane) (F : X → Plane → Plane) (g : X → Plane → 𝓡)
    (t : X) (x : Plane) :=
  approx n (ps.map (F t)) (g t) (F t x) - g t (F t x)

section

variable {F : X → Plane → Plane} {g : X → Plane → 𝓡} {ps : List Plane}

lemma err_av (n : ℕ × ℕ) (hf : Av2 F) (hg : Av2 g) (hps : ∀ p ∈ ps, Limited p) :
    Av2 (err n ps F g) :=
  ((approx_family n hg hf hps).comp (AvReg.id.fst.prod hf)).sub
    (hg.comp (AvReg.id.fst.prod hf))

private lemma err_step (n : ℕ × ℕ) (hf : Av2 F) (hg : Av2 g) {t} (ht : Limited t)
    {p} (hp : Limited p) {x} (hx : Limited x) (c : 𝓡) :
    c * err n (p :: ps) F g t x =
      (c * ((F t x).1 - (F t p).1)) *
        err n ps F (fun s => split (F s p) (1, 0) (g s)) t x +
      (c * ((F t x).2 - (F t p).2)) *
        err n ps F (fun s => split (F s p) (0, 1) (g s)) t x := by
  unfold err
  rw [List.map_cons, approx]
  linear_combination c * (split_eq (hg.right ht) (hf.lim ht hp) (hf.lim ht hx))

/-- Every occurrence of m contributes a factor vanishing at m. -/
lemma err_flat (n : ℕ × ℕ) (hf : Av2 F) (hg : Av2 g)
    (hps : ∀ p ∈ ps, Limited p) {t} (ht : Limited t) {m} (hm : Limited m) :
    FlatAt (ps.count m) (err n ps F g t) m := by
  induction ps generalizing g with
  | nil => exact FlatAt.zero (((err_av n hf hg hps).right ht).reg hm)
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hps
    let k := if p = m then 1 else 0
    rw [show (p :: ps).count m = k + ps.count m by
      simp [List.count_cons, k]; split <;> omega]
    have hol {a : Plane → 𝓡} (ha : AvReg a) : FlatAt k (fun x => a x - a p) m := by
      have hr := (ha.sub (AvReg.const (ha.limited hp))).reg hm
      unfold k; split
      · next e => exact FlatAt.one hr (by rw [e, sub_self])
      · exact FlatAt.zero hr
    have h₁ := ih (split_family (hf.left hp) hg (limited_one.prod limited_zero)) hps
    have h₂ := ih (split_family (hf.left hp) hg (limited_zero.prod limited_one)) hps
    have ha := (hol (hf.right ht).fst).mul h₁
    have hb := (hol (hf.right ht).snd).mul h₂
    apply (ha.add hb).congr
    filter_upwards [Asymptotic.Limited.loc hm] with x hx
    simpa only [one_mul] using (err_step (ps := ps) n hf hg ht hp hx 1).symm

omit [FiniteDimensional ℝ X₀] in
lemma mul_av {f g : X → Plane → 𝓡} (hf : Av2 f) (hg : Av2 g) :
    Av2 (fun t x => f t x * g t x) := hf.mul hg

/-- Convergence in the two smoothing degrees: for large first degree,
then large second degree. -/
lemma err_mild {g C : 𝓡 → Plane → 𝓡} (hg : Av2 g) (hc : Av2 C)
    {F : 𝓡 → Plane → Plane} (hf : Av2 F)
    (hi : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, F t x ∈ disk)
    (hps : ∀ p ∈ ps, Limited p) {ε} (hε : Fat ε) :
    ∀ᶠ n in atTop.curry atTop, Mild (fun t x => C t x * err n ps F g t x) ε := by
  induction ps generalizing g C ε with
  | nil => exact Kernel.leaf_mild hg hc hf hi hε
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hps
    have h₁ := split_family (hf.left hp) hg (limited_one.prod limited_zero)
    have h₂ := split_family (hf.left hp) hg (limited_zero.prod limited_one)
    have ca : Av2 (fun t x => C t x * ((F t x).1 - (F t p).1)) := by disk_av
    have cb : Av2 (fun t x => C t x * ((F t x).2 - (F t p).2)) := by disk_av
    filter_upwards [ih h₁ ca hps (hε.div fat_two), ih h₂ cb hps (hε.div fat_two)] with n ha hb
    have h := Mild.add (mul_av ca (err_av n hf h₁ hps)) (mul_av cb (err_av n hf h₂ hps)) ha hb
    exact h.congr fun _ ht _ hx => (Asymptotic.Limited.loc (disk_lim hx)).mono
      fun _ hx => (err_step n hf hg (slim ht) hp hx _).symm

end

abbrev Param := Plane × 𝓡

/-- Turn a polynomial function into periodic coefficients,
with a bound uniform along small deformations. -/
lemma periodize {d : ℕ} {f : Param → Plane → 𝓡} (hf : Av2 f)
    (hp : ∀ p, Limited p → IsPoly d (f p)) (hs : ∀ u, Seam (fun t => f (u, t))) :
    ∃ B : 𝓡, Fat B ∧ ∀ᶠ u in aNhd 0, ∃ P : 𝓡 → PolyB d 𝓡,
      AvReg P ∧ Regular P ∧ Function.Periodic P 1 ∧ (∀ t, cmag (P t) ≤ B) ∧
      ∀ t ∈ Icc 0 1, ∀ y, (P t).eval y = f (u, t) y := by
  let coeff u t := extractPoly d (f (u, t))
  have h : Av2 coeff := avReg_extractPoly d hf
  obtain ⟨K, hK, hK', -⟩ := (limited_zero (X := Plane)).aCompact_mem univ_mem
  obtain ⟨C, hC, hb⟩ := (hK.prod (aCompact_Icc limited_zero limited_one)).bound h
  refine ⟨_, fat_fixed hC, ?_⟩
  filter_upwards [hK'] with u hu
  have lu := hK.limited hu
  have e : Seam (coeff u) := fun t ht => congr_arg (extractPoly d) (hs u t ht)
  refine ⟨fun t => coeff u (wrap t), e.av (h.right lu), e.reg (h.right lu),
    fun t => congr_arg _ (wrap_periodic t),
    fun t => (hb (u, _) ⟨hu, wrap_mem t⟩).le, fun t ht y => ?_⟩
  dsimp only
  rw [e.wrap_eq ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩]
  exact (hp _ (lu.prod (slim ht))).eval_extract y

private lemma slice {f : Param → Plane → 𝓡} (hf : Av2 f)
    {u} (hu : Limited u) : Av2 (fun t => f (u, t)) := by disk_av

/-- Approximate g by polynomials in space. The error will be measured
after pullback by F and multiplication by C. All three ingredients can
depend on time, and we allow (two-parameter) deformations of all three
after fixing the degree budget. For periodic coefficients we have seam
conditions on the inputs actually used to construct the approximant:
g and the tracks of the marks.

E only needs to describe this error on the period in question; we
output an extension chosen for simplicity.
-/
theorem deform {g₀ C₀ : 𝓡 → Plane → 𝓡} {F₀ : 𝓡 → Plane → Plane}
    (hg₀ : Av2 g₀) (hf₀ : Av2 F₀) (hc₀ : Av2 C₀)
    (hi : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, F₀ t x ∈ disk)
    {marks : List Plane} (hm : ∀ p ∈ marks, Limited p)
    {ε : 𝓡} (hε : Fat ε) :
    ∃ d, ∀ (g : Param → Plane → 𝓡) (F : Param → Plane → Plane) (C : Param → Plane → 𝓡),
      Av2 g → Av2 F → Av2 C →
      (∀ t, Limited t → ∀ x, Limited x →
        g (0, t) x = g₀ t x ∧ F (0, t) x = F₀ t x ∧ C (0, t) x = C₀ t x) →
      (∀ u, Seam (fun t => g (u, t))) →
      (∀ u, ∀ p ∈ marks, Seam (fun t => F (u, t) p)) →
        ∃ B : 𝓡, Fat B ∧ ∀ᶠ u in aNhd 0, ∃ P : 𝓡 → PolyB d 𝓡,
          AvReg P ∧ Regular P ∧ Function.Periodic P 1 ∧ (∀ t, cmag (P t) ≤ B) ∧
          ∃ E, Av2 E ∧ Mild E ε ∧
            (∀ t ∈ Icc 0 1, ∀ p ∈ marks, FlatAt 5 (E t) p) ∧
            ∀ t ∈ Icc 0 1, ∀ x, E t x =
              C (u, t) x * ((P t).eval (F (u, t) x) - g (u, t) (F (u, t) x)) := by
  -- Choose degrees at the base point
  let ps := marks ++ marks ++ marks ++ marks ++ marks
  have hp : ∀ p ∈ ps, p ∈ marks := by simp [ps]
  have hps := fun p h => hm p (hp p h)
  have aux {p : ℕ × ℕ → Prop} (h : ∀ᶠ n in atTop.curry atTop, p n) : ∃ n, p n := by
    obtain ⟨_, h⟩ := (eventually_curry_iff.mp h).exists
    obtain ⟨_, h⟩ := h.exists
    exact ⟨_, h⟩
  obtain ⟨n, hn⟩ := aux (err_mild hg₀ hc₀ hf₀ hi hps (hε.div fat_two))
  let d := (2 * n.2 + 4 * n.1) + 2 * ps.length
  refine ⟨d, ?_⟩
  intro g F C hg hf hc h0 hs ht

  -- Fit the deformation
  let fit q := approx n (ps.map (F q)) (g q)
  have av := approx_family n hg hf hps
  have points q (hq : Limited q) : ∀ y ∈ ps.map (F q), Limited y := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hf.lim hq (hps p hp)
  have poly q (hq : Limited q) : IsPoly d (fit q) := by
    simpa using approx_poly n (points q hq) (hg.right hq)
  have seam u : Seam (fun t => fit (u, t)) := by
    intro t hl
    unfold fit
    exact congr (congr_arg (approx n) (List.map_congr_left (fun p h => ht u p (hp p h) t hl)))
      (hs u t hl)
  obtain ⟨B, hB, hper⟩ := periodize av poly seam

  -- Smallness persists
  let e q x := C q x * err n ps F g q x
  have he : Av2 e := mul_av hc (err_av n hf hg hps)
  have hnear : ∀ᶠ u in aNhd 0, Mild (fun t => e (u, t)) ε := by
    refine mild_persist he limited_zero hε (hn.congr fun t ht x hx => ?_)
    have a := h0 t (slim ht)
    have eF : ps.map (F (0, t)) = ps.map (F₀ t) :=
      List.map_congr_left fun p hp => (a p (hps p hp)).2.1
    filter_upwards [Asymptotic.Limited.loc (disk_lim hx)] with x hx
    have eg := fun y hy => (a y hy).1
    have hg := eg _ (hf₀.lim (slim ht) hx)
    unfold e err
    rw [(a x hx).2.2, (a x hx).2.1, hg,
      approx_congr n (points _ (limited_zero.prod (slim ht))) eg, eF]
  refine ⟨B, hB, ?_⟩
  filter_upwards [limited_zero.eventually, hper, hnear] with u hu h he'
  obtain ⟨P, h₁, h₂, h₃, h₄, hP⟩ := h
  refine ⟨P, h₁, h₂, h₃, h₄, _, slice he hu, he', ?_, ?_⟩
  · intro t ht p hp
    have lp := hm p hp
    have lq := hu.prod (slim ht)
    have high : 5 ≤ ps.count p := by
      have := List.count_pos_iff.mpr hp
      simp [ps]; omega
    exact ((err_flat n hf hg hps lq lp).mono high).left_mul ((hc.right lq).reg lp)
  · intro t ht x
    rw [hP t ht]
    rfl

end Hermite

/-! ### Enactment in chart coordinates -/

/-- Small high derivatives plus exact vanishing,
to the required sharp error bounds. -/
lemma Mild.weighted {f : 𝓡 → Plane → 𝓡} (hf : Av2 f)
    {ε} (hε : 0 ≤ ε) (h : Mild f ε)
    {t} (ht : t ∈ Icc 0 1) {m} (hm : m ∈ disk) (hz : FlatAt 5 (f t) m)
    {x} (hx : x ∈ disk) (ds : List Plane)
    (hk : ds.length ≤ 5) (hd : ∀ d ∈ ds, cmag d ≤ 1) :
    |cds univ ds (f t) x| ≤ ε * cmag (x - m) ^ (5 - ds.length) := by
  generalize he : 5 - ds.length = n
  induction n generalizing ds x with
  | zero => rw [pow_zero, mul_one]; exact h.bound ht hx ds hk hd
  | succ n ih =>
    have h0 := hz.van ds (by omega)
    let r := cmag (x - m)
    have hr := cmag_nonneg (x - m)
    have hg : AvReg (cds univ ds (f t)) :=
      fun _ hy => ((hf.right (slim ht)) hy).cds ds fun d hd' => limited_unit (hd d hd')
    obtain ⟨s, hs, he'⟩ := exists_cmag_line
      (hg.regOn.ni.mono (fun _ => disk_lim))
      (fun _ hy => (hg.reg (disk_lim hy)).diff)
      (fun _ hs => convex_disk.add_smul_sub_mem hm hx hs)
    let y := m + s • (x - m)
    have hy : y ∈ disk := convex_disk.add_smul_sub_mem hm hx hs
    obtain ⟨d, hd', e⟩ := cmag_scale_unit (x - m)
    have hy' : cmag (y - m) ≤ r := by
      unfold y
      rw [add_sub_cancel_left, cmag_smul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left hr hs.2
    have hi := ih hy (d :: ds) (by simp; omega)
      (List.forall_mem_cons.mpr ⟨hd', hd⟩) (by simp; omega)
    change _ ≤ cmag (fderiv 𝓡 _ y (x - m)) at he'
    rw [h0, sub_zero, cmag_real, ← e, map_smul, cmag_smul, abs_of_nonneg hr, cmag_real,
      ← dirDerivWithin_univ, ← cds_cons] at he'
    rw [pow_succ, ← mul_assoc, mul_comm _ (cmag (x - m))]
    exact he'.trans (mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cmag_nonneg _) hy' _) hε)) hr)

/-- Along a moving chart F followed by a static one B. Given a target
Hamiltonian, the discrepancy from the Hamiltonian of F gives the motion
in this frame. -/
private lemma along (m : Motion) {t x} (ht : Limited t) (hx : Limited x)
    {B : Plane → Plane} (hb : AvReg B) {c : 𝓡}
    (hj : jac (fun y => B (m.F t y)) x = c) (hc : c ≠ 0)
    {H S : Plane → 𝓡} (hh : Differentiable 𝓡 H) (hs : RegularAt S x)
    (eqn : (fun y => H (B (m.F t y)) / c) =ᶠ[𝓝 x]
      (fun y => m.H t (m.F t y) + S y)) :
    fderiv 𝓡 (fun p : 𝓡 × Plane => B (m.F p.1 p.2)) (t, x) (1, ham S x) =
      ham H (B (m.F t x)) := by
  have hy := m.avF.lim ht hx
  have hd := ((hb.comp (m.avF.right ht)).reg hx).diff
  have he := ((m.avF.right ht).reg hx).diff
  have hg := ((m.avH.right ht).reg hy).diff
  have v := ham_pull_div (f := fun y => B (m.F t y)) (hh _) hd hj hc
  rw [ham_congr eqn, ham_add (((m.avH.right ht).comp (m.avF.right ht)).reg hx).diff hs.diff,
    fderiv_fun_comp _ (hb.reg hy).diff he, ContinuousLinearMap.comp_apply,
    map_add (fderiv 𝓡 (m.F t) x), ham_pull hg he, m.area t ht x hx, one_smul] at v
  change fderiv 𝓡 (B ∘ Function.uncurry m.F) _ _ = _
  rw [fderiv_comp (t, x) (f := Function.uncurry m.F) (hb.reg hy).diff (m.avF.reg₂ ht hx).diff,
    ContinuousLinearMap.comp_apply, m.avF.chain ht hx]
  rw [← m.dt t ht x hx] at v
  exact v

structure Chart (φ ψ : Plane → Plane) (ε : 𝓡) : Prop where
  av : AvReg φ
  inv : AvReg ψ
  spec : ∀ x, Limited x → φ (ψ x) = x ∧ ψ (φ x) = x ∧ jac φ x = 1 ∧
    (q x ≤ -ε ∨ 4 ≤ rsq x → φ x = x)
  bound : ∀ x ∈ disk, cmag (φ x) ≤ 2

variable {φ ψ : Plane → Plane} {ε δ : 𝓡}
  {D : Plane → Plane} {marks : List Plane} {Ω : 𝓡}
  {m : Sheet Ω} {E : 𝓡 → Plane → 𝓡}

private def back (δ : 𝓡) (x : Plane) := δ⁻¹ • (x - (1, 1))

private lemma jac_shift (δ : 𝓡) (x : Plane) : jac (shift δ) x = δ ^ 2 := by
  have d v : fderiv 𝓡 (shift δ) x v = δ • v := by unfold shift; disk_cd; simp
  simp [jac, d, wedge, sq]

/-- Verification from matching the stream discrepancy near the disk. -/
theorem chart_enacts (h : Chart φ ψ ε) (hε : Fat ε) (hd : Sample D marks)
    (hm : m.Models D) (hδ : Fat δ) (hδ' : δ ≤ 1 / 10)
    (he : Av2 E) (hs : Mild E ε)
    (hz : ∀ t ∈ Icc 0 1, ∀ z ∈ marks, FlatAt 5 (E t) z)
    {b : ℕ} {M : 𝓡 → PolyB b 𝓡}
    (eqn : ∀ t ∈ Icc 0 1, ∀ z ∈ disk, ∀ᶠ x in 𝓝 z,
      (M t).stream (shift δ (φ (m.F t x))) / δ ^ 2 =
        m.H t (m.F t x) + q x ^ 3 * E t x) :
    Enacts D marks ε δ M := by
  let B x := shift δ (φ x)
  let A t x := B (m.F t x)
  let inv t x := m.G t (ψ (back δ x))
  let f : Plate := ⟨A, inv, E⟩
  have hd' : AvReg (shift δ) := by have := hδ.limited; unfold shift; disk_av
  have hk : AvReg (back δ) := by have := hδ.inv.limited; unfold back; disk_av
  have hb : AvReg B := hd'.comp h.av
  have ha : Av2 A := hb.comp m.avF
  have hi : Av2 inv := by have := h.inv; unfold inv; disk_av
  have area t (ht : Limited t) x (hx : Limited x) : jac (A t) x = δ ^ 2 := by
    have hu := m.avF.lim ht hx
    unfold A
    rw [jac_comp_av hb (m.avF.right ht) hx, m.area t ht x hx, mul_one]
    unfold B
    rw [jac_comp_av hd' h.av hu, jac_shift, (h.spec _ hu).2.2.1, mul_one]
  refine ⟨f, ⟨ha, hi, he, ?_, ?_, area, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht x hx
    change inv t (A t x) = _
    unfold inv A B back shift
    rw [add_sub_cancel_left, inv_smul_smul₀ hδ.ne,
      (h.spec _ (m.avF.lim ht hx)).2.1, m.inv.left t ht x hx]
  · intro t ht x hx
    change A t (inv t x) = _
    unfold A inv B
    have hu := hk.limited hx
    rw [m.inv.right t ht _ (h.inv.limited hu), (h.spec _ hu).1,
      shift, back, smul_inv_smul₀ hδ.ne, add_sub_cancel]
  · intro x hx
    exact congr_arg B (by simpa using hm.seam 0 (by norm_num) x (disk_lim hx))
  · intro x hx
    have hl := disk_lim (q_nonpos.mp (hx.trans (neg_nonpos.mpr hε.pos.le)))
    change A 0 x = _
    unfold A B
    rw [m.start _ hl, (h.spec _ hl).2.2.2 (.inl hx)]; rfl
  · intro x hx hu
    change A 0 x = _
    unfold A B
    rw [m.start _ hx, (h.spec _ hx).2.2.2 (.inr hu)]; rfl
  · intro t ht x hx
    change cmag (A t x - _) ≤ _
    unfold A B shift
    rw [add_sub_cancel_left, cmag_smul, abs_of_pos hδ.pos]
    exact (mul_le_mul_of_nonneg_left (h.bound _ (m.disk (slim ht) hx)) hδ.pos.le).trans
      (by linarith)
  · exact fun _ ht _ hx ds hk => hs.bound ht hx ds (by omega)
  · exact fun t ht _ hx ds hk hds z hzm => hs.weighted he hε.pos.le ht
      (hd.disk_mark hzm) (hz t ht z hzm) hx ds (by omega) hds
  · intro t ht x hx
    have tx := slim ht
    have xx := disk_lim hx
    have hs' : RegularAt (fun y => q y ^ 3 * f.E t y) x :=
      ((av_q.reg xx).pow _).mul ((he.right tx).reg xx)
    exact along m.toMotion tx xx hb (area t tx x xx) (hδ.pow _).ne (M t).diff_stream hs'
      (eqn t ht x hx)

/-! ### The backdrop theorem -/

lemma Backdrop.Good.nearby {L : Backdrop} (h : L.Good ε) :
    ∀ᶠ u in aNhd 0, Chart (L.φ u) (L.ψ u) ε ∧
      ∀ x ∈ disk, ∀ᶠ y in 𝓝 x, 1 / 2 ≤ L.w u y := by
  have hf : Av2 L.φ := h.avr_φ
  have hg : Av2 L.ψ := h.avr_ψ
  have hw : Av2 (fun u x => 1 - L.w u x) :=
    (AvReg.const limited_one).sub h.avr_w
  have he := fat_one.div fat_two
  have hb := persist hf limited_zero disk_compact fat_two
    (fun x hx => by rw [(h.start x (disk_lim hx)).1]; simpa using disk_bound hx)
  have ha := persist hw limited_zero disk_compact he
    (fun x hx => by rw [(h.start x (disk_lim hx)).2.2.2, sub_self, cmag_zero]; norm_num)
  filter_upwards [limited_zero.eventually, h.chart, hb, ha] with u hu hc hb ha
  refine ⟨⟨hf.right hu, hg.right hu, hc, fun x hx => (hb x hx).le⟩, fun x hx => ?_⟩
  have h0 := ha x hx
  rw [cmag_real] at h0
  have lt := (le_abs_self _).trans_lt h0
  have h := (hw.right hu).reg (disk_lim hx)
  filter_upwards [h.diff.continuousAt.eventually (gt_mem_nhds lt)] with y hy
  exact (sub_half _).symm.le.trans (sub_le_comm.mp hy.le)

/-- Matching the two error formulas (r = exact remainder, p = polynomial,
k = boundary factor). -/
private lemma discrepancy (a k r m w p s : 𝓡) (hs : w * s = 1) :
    (a * k) ^ 3 * (m + w * p) =
    (a * k) ^ 3 * r + a ^ 3 * (k ^ 3 * w * (p - (r - m) * s)) := by
  linear_combination a ^ 3 * k ^ 3 * (r - m) * hs

/-- Disk realization with deformation and a fixed degree budget. -/
theorem deform
    (hd : Sample D marks) (hε : Fat ε) :
    ∃ d, CanDeform D marks ε d := by
  obtain ⟨m, hm⟩ := exact_sheet hd
  have marks_lim := fun p hp => disk_lim (hd.disk_mark (z := p) hp)
  -- Fit the exact remainder
  have hfactor := m.factor_av
  have hc : Av2 (fun t x => m.factor t x ^ 3) := hfactor.pow _
  obtain ⟨d, h⟩ := Hermite.deform m.avR m.avF hc
    (fun _ ht _ => m.disk (slim ht)) marks_lim hε
  refine ⟨d, ?_⟩
  intro L hL

  -- Fit in backdrop coordinates, subtracting the backdrop term and
  -- dividing by the backdrop weight (softly away from the disk).
  obtain ⟨s, hsa, hs⟩ := soft_inv (fat_one.div fat_two)
  let g (p : Hermite.Param) y :=
    (m.R p.2 (L.ψ p.1 y) - L.m p.1 (L.ψ p.1 y)) * s (L.w p.1 (L.ψ p.1 y))
  let F (p : Hermite.Param) x := L.φ p.1 (m.F p.2 x)
  let C (p : Hermite.Param) x := m.factor p.2 x ^ 3 * L.w p.1 (m.F p.2 x)

  have hw := hL.avr_w
  have hg : Av2 g := by
    have hb := hL.avr_m
    have := hL.avr_ψ
    unfold g; disk_av
  have hF : Av2 F := by have := hL.avr_φ; unfold F; disk_av
  have hC : Av2 C := by unfold C; disk_av
  have h0 t (ht : Limited t) x (hx : Limited x) :
      g (0, t) x = m.R t x ∧ F (0, t) x = m.F t x ∧ C (0, t) x = m.factor t x ^ 3 := by
    obtain ⟨-, e, b, c⟩ := hL.start _ hx
    obtain ⟨a, -, -, c'⟩ := hL.start _ (m.avF.lim ht hx)
    have s1 : s 1 = 1 := by simpa using hs 1 (by norm_num)
    simp [g, F, C, e, b, c, s1, a, c']
  have gs u : Seam (fun t => g (u, t)) := by
    intro t ht
    obtain ⟨lo, hi⟩ := abs_le.mp ht
    have lb : 3 / 4 ≤ t + 1 := sub_le_iff_le_add.mp (le_trans (by norm_num) lo)
    ext y
    simp only [g, hm.off t (.inl hi), hm.off (t + 1) (.inr lb)]
  have fs u p (hp : p ∈ marks) : Seam (fun t => F (u, t) p) := by
    intro t ht
    simp only [F, hm.seam t ht p (marks_lim p hp), hd.fixed p hp]
  obtain ⟨B, hB, h⟩ := h g F C hg hF hC h0 gs fs

  -- The Hermite error term is the one needed for chart enactment
  refine ⟨B, hB, ?_⟩
  filter_upwards [hL.nearby, h] with u hu h
  obtain ⟨P, h₁, h₂, h₃, h₄, E, he, hsize, hvan, eqn⟩ := h
  refine ⟨P, h₁, h₂, h₃, h₄, fun δ hδ hδ' b M prof => ?_⟩
  apply chart_enacts hu.1 hε hd hm hδ hδ' he hsize hvan
  intro t ht z hz
  have lt := slim ht
  have ct := ((m.avF.right lt).reg (disk_lim hz)).diff.continuousAt
  filter_upwards [Asymptotic.Limited.loc (disk_lim hz), ct.eventually (hu.2 _ (m.disk lt hz))]
    with x hx hw
  have hy := m.avF.lim lt hx
  rw [prof _ ht _ hy, m.shape _ lt _ hy, (m.evolve lt hx).2, add_assoc, eqn t ht]
  simp only [C, F, g, (hu.1.spec _ hy).2.1]
  exact congrArg (_ + ·) (discrepancy _ _ _ _ _ _ _ (hs _ hw))

end HarmonicTransfer.Meridian.Disk

end

end OAI.MathematicalPhysics.NavierStokes
