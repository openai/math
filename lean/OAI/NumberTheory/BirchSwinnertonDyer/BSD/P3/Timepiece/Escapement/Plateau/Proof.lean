module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau.Narrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.FiniteDeck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory CategoryTheory.Limits
open scoped Cut ENNReal

variable {p : Nat.Primes} {n : ℕ} {k a b t : ℝ} {X Y Z : Fob p} {f g h : Prof p}
variable {i : Bin X n} {j : Bin Y n} {φ ψ : Phase p} {back : Bool}
open WeilGroup
open Phase (period period_pos)

/-! ## Incidence and triangles -/

section

abbrev see (n : ℕ) (f : Prof p) := resolved (level n) f

lemma eventually_see (f : Prof p) : ∀ᶠ n in atTop, see n f :=
  tall_level.eventually (eventually_resolved f)


lemma see.reverseProf (rf : see n f) : see n (Escapement.reverseProf f) :=
  fun σ τ e => rf _ _ (by rw [map_inv, e, map_inv])

section
variable (i j)

lemma shade_arc (rf : see n f) (σ : inert p) :
    shade i j (arc i j σ) f = f σ := by
  unfold shade
  split
  next h =>
    refine rf _ _ (mul_left_cancel (div_left_inj.mp h.choose_spec))
  next h => exact (h ⟨_, rfl⟩).elim

lemma shade_arc_of_ne {c} (hne : shade i j c f ≠ 0) :
    ∃ σ : inert p, c = arc i j σ := by
  unfold shade at hne
  split at hne
  next h => exact ⟨_, h.choose_spec.symm⟩
  next => exact (hne rfl).elim

lemma shade_inv (rf : see n f) (c) :
    shade i j (c⁻¹) f = shade j i c (reverseProf f) := by
  have swap (σ) : arc j i (σ⁻¹) = (arc i j σ)⁻¹ := by simp [arc, div_eq_mul_inv, mul_assoc]
  by_cases hc : c ∈ Set.range (arc j i)
  · obtain ⟨σ, rfl⟩ := hc
    have e : (arc j i σ)⁻¹ = arc i j (σ⁻¹) := by rw [← inv_inj, ←swap]; simp
    rw [e, shade_arc _ _ rf, shade_arc _ _ rf.reverseProf]
    rfl
  rw [shade, _root_.dite_eq_right (by rintro ⟨σ, h⟩; exact hc ⟨_, by rw [swap, h, inv_inv]⟩), shade, _root_.dite_eq_right hc]
  rfl

lemma window_transpose (back : Bool) (r t : ℝ) :
    Real.exp (-t) * window i j back r (-t) = window j i (!back) r t := by
  unfold window
  rw [← trPlateau.flip]
  simp only [neg_neg, show -(-t - (i.T - j.T)) = t - (j.T - i.T) by ring]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  cases back <;> simp; ring

lemma pour_transpose (rf : see n f) (back) (r) :
    (pour i j back r f).transpose = pour j i (!back) r (reverseProf f) := by
  ext z
  refine (Profile.transpose_apply ..).trans ?_
  rw [pour_apply, pour_apply, map_inv]
  unfold melt TimeType.R
  simp
  rw [← mul_assoc, ← Real.exp_neg, window_transpose, shade_inv _ _ rf]

lemma window_bound (back) (r t) :
    window i j back r t ≤ Real.exp (if back then -j.T - t else -i.T) :=
  mul_le_of_le_one_left (Real.exp_pos _).le (trPlateau.le_one ..)

lemma window_max (back) {r t} (ht : |t - (i.T - j.T)| ≤ r) :
    window i j back r t = Real.exp (if back then -j.T - t else -i.T) := by
  have := gap_pos p n
  rw [window, trPlateau.one (by linarith) (by linarith) (abs_le.mp ht), one_mul]

end

abbrev wind (X Y : Fob p) (φ ψ : Phase p) (w : WeilGroup p) :=
  X.rep φ * deck w / Y.rep ψ

def ratio (i : Bin X n) (j : Bin Y n) (back : Bool) (φ ψ : Phase p) :=
  Real.exp (if back then (Y.rep ψ).t - j.T else (X.rep φ).t - i.T)

section
variable (hφ : φ ∈ bin i) (hψ : ψ ∈ bin j)
include hφ hψ

lemma ratio_range (back : Bool) : ratio i j back φ ψ ∈ Icc 1 (Real.exp (gap p n)) := by
  obtain ⟨_, _⟩ := bin_T hφ
  obtain ⟨_, _⟩ := bin_T hψ
  simp [ratio]
  split <;> constructor <;> linarith

lemma wind_g (σ : inert p) : ((level n).resTime (wind X Y φ ψ σ)).g = arc i j σ := by
  simp [wind, arc, color_apply, bin_g hφ, bin_g hψ]

omit hφ hψ in
lemma wind_t (σ : inert p) : (wind X Y φ ψ σ).t = (X.rep φ).t - (Y.rep ψ).t := by
  simp [wind, deck_t]

lemma wind_window {r} (hr : gap p n ≤ r) (back) (σ : inert p) :
    (X.rep φ).R * window i j back r (wind X Y φ ψ σ).t = ratio i j back φ ψ := by
  obtain ⟨_, _⟩ := bin_T hφ
  obtain ⟨_, _⟩ := bin_T hψ
  rw [wind_t, window_max, TimeType.R, ratio, ←Real.exp_add]
  · congr 1; split <;> ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma strength_pour (rf : see n f) {r} (hr : gap p n ≤ r) (hr' : r ≤ 7 * gap p n)
    (back : Bool) (w : WeilGroup p) :
    strength X Y (pour i j back r f) φ ψ w = ratio i j back φ ψ * outProf f w := by
  rw [strength, pour_apply, melt, ← mul_assoc]
  change _ * window _ _ _ _ (wind X Y φ ψ w).t *
    shade _ _ ((level n).resTime (wind X Y φ ψ w)).g _ = _
  by_cases h : w ∈ inert p
  · obtain ⟨σ, rfl⟩ : ∃ σ : inert p, σ.val = w := ⟨⟨_, h⟩, rfl⟩
    rw [wind_g hφ hψ, wind_window hφ hψ hr, shade_arc _ _ rf, outProf_val]
  rw [outProf_of_notMem _ h, mul_zero]
  suffices window i j back r (wind X Y φ ψ w).t = 0 by rw [this, mul_zero, zero_mul]
  by_contra hw
  have hd : 1 ≤ |(w.deg : ℝ)| := by exact_mod_cast Int.one_le_abs ((not_congr inert.mem).mp h)
  have ht := window_supp _ _ _ _ hw
  simp [wind, deck_t] at ht
  obtain ⟨_, _⟩ := bin_T hφ
  obtain ⟨_, _⟩ := bin_T hψ
  replace ht := abs_lt.mp ht
  have hdt : |(w.deg : ℝ)*period p| < period p := by
    have := gap_small p n
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (period_pos p)] at hdt
  exact hdt.not_ge (le_mul_of_one_le_left (period_pos p).le hd)

end

open scoped Topology in
lemma late (p : Nat.Primes) (c : ℝ) {x y : ℝ} (h : x < y) :
    ∀ᶠ n in atTop, Real.exp (c * gap p n) * x ≤ y := by
  have t : Tendsto (fun n => Real.exp (c * gap p n) * x) atTop (𝓝 x) := by
    simpa using (((gap_zero p).const_mul c).rexp.mul_const x)
  exact t.eventually (ge_mem_nhds h)

lemma late_k (p : Nat.Primes) (c : ℝ) (hk : 1 < k) :
    ∀ᶠ n in atTop, Real.exp (c * gap p n) ≤ k := by simpa using late p c hk

theorem Impl.incident (X Y : Fob p) (hf : 0 ≤ f) (hk : 1 < k) :
    ∀ᶠ n in atTop, ∀ (i : Bin X n) (j : Bin Y n),
      ∀ φ ∈ bin i, ∀ ψ ∈ bin j, ∀ w,
        outProf f w ≤ strength X Y (plate i j f) φ ψ w ∧
        strength X Y (plate i j f) φ ψ w ≤ k * outProf f w := by
  filter_upwards [eventually_see f, late_k p 1 hk] with n rf he i j φ hφ ψ hψ w
  rw [one_mul] at he
  obtain ⟨rl, ru⟩ := ratio_range hφ hψ false
  have := gap_pos p n
  rw [plate, strength_pour hφ hψ rf (by linarith) (by linarith)]
  exact ⟨le_mul_of_one_le_left (outProf_nonneg hf _) rl,
    mul_le_mul_of_nonneg_right (ru.trans he) (outProf_nonneg hf _)⟩

abbrev glow (i : Bin X n) (j : Bin Y n) (back : Bool) :=
  pour i j back (2 * gap p n)
abbrev shine (i : Bin X n) (j : Bin Y n) (back : Bool) :=
  window i j back (2 * gap p n)

lemma melt_support {y}
    (hy : melt i j back (2 * gap p n) f y ≠ 0) :
    |y.t - (i.T - j.T)| ≤ 3 * gap p n := by
  linarith [window_supp _ _ _ _ (left_ne_zero_of_mul hy)]

lemma melt_arc {y} (rf : see n f)
    (hy : melt i j back (2 * gap p n) f y ≠ 0) :
    ∃ σ, f σ ≠ 0 ∧ y.g = arc i j σ := by
  have := right_ne_zero_of_mul hy
  obtain ⟨σ, hs⟩ := shade_arc_of_ne _ _ this
  rw [hs, shade_arc _ _ rf] at this
  exact ⟨σ, this, hs⟩

private lemma flank (rf : see n f) (hf : 0 ≤ f) {u v}
    (hs : 0 < (plate i j f).thick u v) :
    |(u / v).t - (i.T - j.T)| ≤ 3 * gap p n ∧
    ∃ σ, 0 < f σ ∧ ((level n).resTime (u / v)).g = arc i j σ ∧
      (plate i j f).thick u v ≤ Real.exp (u.t - i.T) * f σ := by
  rw [Profile.thick, plate, pour_apply] at hs ⊢
  have := right_ne_zero_of_mul hs.ne'
  obtain ⟨σ, hσ, he⟩ := melt_arc rf this
  refine ⟨melt_support this, σ, lt_of_le_of_ne' (hf _) hσ, he, ?_⟩
  rw [melt, he, shade_arc _ _ rf]
  rw [←mul_assoc, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (window_bound ..) u.R_pos.le) (hf _)

theorem Impl.triple (X Y Z : Fob p) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (tri : ∀ σ τ, 0 < f σ → 0 < g τ → f σ + g τ ≤ h (σ * τ)) (hk : 1 < k) :
    ∀ᶠ n in atTop, ∀ (i : Bin X n) (j : Bin Y n) (m : Bin Z n),
      ∃ G : Seam, 0 ≤ G ∧ G.Compact ∧
        Profile.Triangle (plate i j f).transpose (plate j m g) G ∧
        ∀ φ ∈ bin i, ∀ ψ ∈ bin m, ∀ w, strength X Z G φ ψ w ≤ k * outProf h w := by
  filter_upwards [eventually_see f, eventually_see g, eventually_see h, late_k p 5 hk]
    with n rf rg rh he i j m
  have := gap_pos p n
  refine ⟨Real.exp (4 * gap p n) • pour i m false (7 * gap p n) h,
    smul_nonneg (by positivity) (pour_nonneg _ _ _ _ hh),
    (pour_compact ..).smul _, ?_, ?_⟩
  · intro u v w
    change 0 < (Profile.transpose _).thick u v → _ →
      (Profile.transpose _).thick u v + _ ≤ _
    rw [Profile.thick_transpose]
    intro hu hv
    obtain ⟨ts, σ, hσ, es, hs⟩ := flank rf hf hu
    obtain ⟨tt, τ, hτ, et, ht⟩ := flank rg hg hv
    refine (add_le_add hs ht).trans ?_
    rw [Profile.thick]
    have eg : ((level n).resTime (v / w)).g = arc i m (σ * τ) := by
      rw [← div_mul_div_cancel v u w, map_mul, TimeType.mul_g, es, et]
      unfold arc
      rw [map_mul]
      simp [div_eq_mul_inv, mul_assoc]
    simp [abs_le] at ts tt
    change _ ≤ v.R * (_ * pour i m false (7 * gap p n) h (v / w))
    rw [pour_apply, melt, eg, shade_arc _ _ rh, window_max]
    · rw [TimeType.R, ←mul_assoc, ←mul_assoc, ←Real.exp_add, ←Real.exp_add]
      simp only [Bool.false_eq_true, ↓reduceIte]
      grw [←tri σ τ hσ hτ]
      rw [mul_add]
      gcongr <;> linarith
    · simp [abs_le]; constructor <;> linarith
  · intro φ hφ ψ hψ w
    rw [strength_smul, strength_pour hφ hψ rh (by linarith) le_rfl, ←mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ he) (outProf_nonneg hh _)
    grw [(ratio_range hφ hψ false).2]
    rw [←Real.exp_add, Real.exp_le_exp]
    linarith

end

/-! ## Paying edge prices -/

section

variable {x y : (level n).Time} {σ : inert p} {M : ℝ}

def site (j : Bin Y n) : FPlace (level n) :=
  j.g • (ratPlace p).over (level n).toIntermediateField.val

lemma place_site (hψ : ψ ∈ bin j) :
    ψ.place.val.res (level n) = .finite (site j) := by
  rw [← Y.of_rep ψ, Phase.place_of, PlaceOver.val_smul, AbsPlace.res_smul, bin_g hψ]
  rfl

lemma site_period (j : Bin Y n) : Guard.period (site j) = period p := by
  obtain ⟨ψ, h⟩ := j.attained
  exact (Phase.covers (place_site (show ψ ∈ bin j from h))).period_eq.symm

/-- Downstairs price inputs. -/
abbrev ink (i : Bin X n) (j : Bin Y n) (back) (f) :=
  (glow i j back f).down (level n)

lemma ink_eq : ink i j back f x = shine i j back x.t * shade i j x.g f := pour_down ..

def near (i : Bin X n) (j : Bin Y n) (x : (level n).Time) : Prop :=
  |x.t - (i.T - j.T)| ≤ 3 * gap p n

lemma ink_near (hx : ink i j back f x ≠ 0) : near i j x := by
  rw [ink_eq] at hx
  exact melt_support hx

lemma ink_arc (rf : see n f) (hx : ink i j back f x ≠ 0) :
    ∃ σ, f σ ≠ 0 ∧ x.g = arc i j σ := by
  rw [ink_eq] at hx
  exact melt_arc rf hx

lemma near.narrow (hn : near i j x) (y) (hy : ink i j back f y ≠ 0) :
    |y.t - x.t| < Guard.period (site j) := by
  have := gap_pos p n
  have := gap_small p n
  have := abs_le.mp hn
  have := abs_le.mp (ink_near hy)
  rw [site_period, abs_lt]
  constructor <;> linarith

private def lens (j : Bin Y n) :=
  (MulAut.conj j.g).toMonoidHom.comp (color p (level n)).toMonoidHom

private lemma map_lens (j : Bin Y n) (u : ℝ) :
    (inert.upper p u).map (lens j) = (site j).upper ℚ u :=
  map_conj_color ..

private lemma arc_lens (σ) : i.g / j.g * lens j σ = arc i j σ := by
  simp [lens, MulAut.conj_apply, arc, div_eq_mul_inv, mul_assoc]

private lemma lens_ink (rf : see n f) (back) (ex : x.g = arc i j σ) :
    ∃ H : (level n).G → ℝ,
      (∀ τ, (shine i j back x.t • f) τ = H (lens j τ)) ∧
      ∀ g, H (lens j σ * g) = ink i j back f (x * ⟨0, g⟩) := by
  refine ⟨fun c => ink i j back f ⟨x.t, i.g / j.g * c⟩, fun τ => ?_, fun g => ?_⟩
  all_goals beta_reduce
  · rw [arc_lens, ink_eq]
    dsimp
    rw [shade_arc _ _ rf]
  · rw [←mul_assoc, arc_lens]
    congr 1
    ext <;> simp [ex]

lemma near.potential (hn : near i j x) (rf : see n f)
    (back) (ex : x.g = arc i j σ) (hf : f σ = 0) :
    potential (level n) (.finite (site j)) (glow i j back f) x =
      period p * x.R * shine i j back x.t * peek f σ := by
  have hz : ink i j back f x = 0 := by rw [ink_eq, ex, shade_arc _ _ rf, hf, mul_zero]
  rw [narrow_potential _ hn.narrow hz, site_period, mul_assoc (_ * _)]
  obtain ⟨H, hH, hH'⟩ := lens_ink rf back ex
  have h := peek_calc _ _ ((site j).isUpper ℚ) (map_lens j) _ _ hH σ
  have : (shine i j back x.t • f) σ = 0 := by change _ * f _ = _; rw [hf, mul_zero]
  simp only [map_smul, this, sub_zero, hH'] at h
  exact congrArg _ h.symm

private lemma near.orbit (hn : near i j x) (rf : see n f)
    (back) (ex : x.g = arc i j σ) :
    Guard.period (site j) / Guard.index (site j) *
      (∑' y : Guard.orbit (site j) x,
        (y : (level n).Time).R * (glow i j back f).down (level n) y) =
      period p * x.R * shine i j back x.t * wd f := by
  rw [narrow_orbit _ hn.narrow, site_period]
  obtain ⟨H, hH, hH'⟩ := lens_ink rf back ex
  have h := avg_calc _ _ _ (map_lens j 0) _ _ hH σ
  rw [avg_nonpos le_rfl] at h
  simp only [map_smul, smul_eq_mul, FPlace.upper_nonpos _ _ le_rfl, hH'] at h
  rw [mul_assoc (period p * _), h]
  have := Guard.index_pos (site j)
  field_simp

def cap (i : Bin X n) := period p * Real.exp (-i.T)

lemma cap_pos (i : Bin X n) : 0 < cap i :=
  mul_pos (period_pos p) (Real.exp_pos _)

lemma dot_le_cap (hφ : φ ∈ bin i) : X.dot φ ≤ cap i := by
  rw [Fob.dot, TimeType.R, cap, div_eq_mul_inv, ←Real.exp_neg]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (bin_T hφ).1)) (period_pos p).le

private lemma near.bounds (hn : near i j x) (back) (hψ : ψ ∈ bin j) :
    x.R * cap i ≤ Y.dot ψ * Real.exp (4 * gap p n) ∧
    period p * x.R * shine i j back x.t ≤ Y.dot ψ * Real.exp (4 * gap p n) := by
  have := (abs_le.mp hn).2
  have := (bin_T hψ).2
  have := gap_pos p n
  rw [cap, mul_left_comm, Fob.dot, TimeType.R, TimeType.R, div_eq_mul_inv, ←Real.exp_neg,
      mul_assoc, mul_assoc, ←Real.exp_add, ←Real.exp_add]
  refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (period_pos p).le,
    mul_le_mul_of_nonneg_left ?_ (period_pos p).le⟩
  refine (mul_le_mul_of_nonneg_left (window_bound ..) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add, Real.exp_le_exp]
  split <;> linarith

lemma cost_one (rf : see n f) (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hb : Real.exp (4 * gap p n) * (a + wd f) ≤ b)
    (back) (hψ : ψ ∈ bin j)
    (A : Pole) (hA : ∀ v, A.down (level n) v ≤ a * cap i) :
    cost (level n) (ψ.place.val.res (level n)) (Rx.ofSeam (glow i j back f)) (Rx.ofX A) ≤
      ENNReal.ofReal (b * Y.dot ψ) := by
  rw [place_site hψ]
  refine cost_fin_orbit_pin (pour_nonneg _ _ _ _ hf) (pour_compact ..) (fun x hx _ => ?_)
  obtain ⟨σ, _, ex⟩ := ink_arc rf hx.ne'
  have hn := ink_near hx.ne'
  rw [hn.orbit rf back ex]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Y.dot_pos _).le)
  grw [hA] <;> try exact x.R_pos.le
  obtain ⟨h₁, h₂⟩ := hn.bounds back hψ
  have := wd_nonneg hf
  rw [mul_comm a, ←mul_assoc]
  grw [h₁, h₂]
  exact le_of_eq (by ring)

lemma ink_separate (rfg : Purse f g M) {x y}
    (hx : ink i j back f x ≠ 0) (hy : ink i j back g y ≠ 0) :
    x.g ≠ y.g := by
  rw [ink_eq] at hx hy
  intro e
  rw [e] at hx
  unfold shade at hx hy
  split at hx
  next h =>
    rw [_root_.dite_eq_left h] at hy
    exact (rfg.apart h.choose).elim (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy)
  next => exact (right_ne_zero_of_mul hx rfl)

private lemma potential_le (rf : see n f) (rg : see n g)
    (hf : 0 ≤ f) (rfg : Purse f g M) (hψ : ψ ∈ bin j)
    (hy : ink i j back g y ≠ 0) :
    potential (level n) (.finite (site j)) (glow i j back f) y ≤
      (Y.dot ψ * Real.exp (4 * gap p n)) * (M * wd f) := by
  obtain ⟨σ, hg, ey⟩ := ink_arc rg hy
  have hn := ink_near hy
  have hfσ := (rfg.apart σ).resolve_right hg
  rw [hn.potential rf _ ey hfσ]
  exact mul_le_mul (hn.bounds back hψ).2 (rfg.left hg) (peek_nonneg hf hfσ)
    (mul_nonneg (Y.dot_pos _).le (Real.exp_pos _).le)

lemma cost_two (rf : see n f) (rg : see n g) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (rfg : Purse f g M)
    (hb : Real.exp (4 * gap p n) * (M * (wd f + wd g)) ≤ b)
    (i : Bin X n) (back) (hψ : ψ ∈ bin j) :
    cost (level n) (ψ.place.val.res (level n))
        (Rx.ofSeam (glow i j back f)) (Rx.ofSeam (glow i j back g)) ≤
      ENNReal.ofReal (b * Y.dot ψ) := by
  rw [place_site hψ]
  refine cost_pair _ (pour_nonneg _ _ _ _ hf) (pour_nonneg _ _ _ _ hg)
    (pour_compact ..) (pour_compact ..) (fun x => ?_) (fun x y hx hy => ?_)
  · by_contra h
    exact ink_separate rfg (left_ne_zero_of_mul h) (right_ne_zero_of_mul h) rfl
  · refine (add_le_add (potential_le rf rg hf rfg hψ hy.ne')
      (potential_le rg rf hg rfg.symm hψ hx.ne')).trans ?_
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right hb (Y.dot_pos _).le)

def edge (i : Bin X n) (j : Bin Y n) (back : Bool) (hf : 0 ≤ f) : Cut Seam :=
  ⟨glow i j back f, pour_nonneg _ _ _ _ hf⟩

end

/-! ## Integrating the price -/

section

variable {U V : Set (Phase p)} {M : ℝ} {d : Stop p}

lemma Around.factor {x y} (h : Around k x y) (z) : Around k (z*x) (z*y) :=
  ⟨by grw [h.1], by grw [h.2]; exact le_of_eq (mul_left_comm ..)⟩

lemma around_of_ratio {x y r : ℝ} (hx : 0 ≤ x) (hr : r ∈ Icc 1 k) (e : y = r*x) :
    Around k (ENNReal.ofReal x) (ENNReal.ofReal y) := by
  subst y
  refine ⟨ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hx hr.1), ?_⟩
  rw [ENNReal.ofReal_mul' hx]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hr.2) _

lemma around_integral {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F : A → ℝ} {G : A → ℝ≥0∞} {c : ℝ} (hf : ∀ a, 0 ≤ F a)
    (hi : Integrable F μ)
    (h : ∀ᵐ a ∂μ, Around k (ENNReal.ofReal (F a * c)) (G a)) :
    Around k (ENNReal.ofReal ((∫ a, F a ∂μ) * c)) (∫⁻ a, G a ∂μ) := by
  rw [ENNReal.ofReal_mul (integral_nonneg hf),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_mul (hf _)] at h
  exact ⟨lintegral_mono_ae (h.mono fun _ t => t.1), by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (h.mono fun _ t => t.2)⟩

lemma passage (X Y : Fob p) (hU : MeasurableSet U) (ψ : Phase p)
    {H : TimeAxis → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z in {z : TimeAxis | z • ψ ∈ U}, H z) =
      ∫⁻ φ in U, ∫⁻ w, ENNReal.ofReal (period p) * H (wind X Y φ ψ w) := by
  have hs : MeasurableSet {z : TimeAxis | z • ψ ∈ U} := (by fun_prop :
    Measurable (fun z : TimeAxis => z • ψ)) hU
  rw [←lintegral_indicator hs, X.passage Y ψ (hH.indicator hs)]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ←lintegral_indicator hU]
  exact lintegral_congr fun φ => by
    by_cases h : φ ∈ U <;> simp [indicator, Fob.wind_smul, h, wind,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma ray_eq (hφ : φ ∈ bin i) (hψ : ψ ∈ bin j) (rf : see n f)
    (back : Bool) (w : WeilGroup p) :
    period p * glow i j back f (wind X Y φ ψ w) =
      ratio i j back φ ψ * X.dot φ * outProf f w := by
  have := gap_pos p n
  have er : strength X Y (glow i j back f) φ ψ w = _ :=
    strength_pour hφ hψ rf (by linarith) (by linarith) back w
  rw [mul_right_comm _ (X.dot φ), ← er, strength, Fob.dot]
  have := (X.rep φ).R_pos
  unfold wind
  field_simp

lemma around_wind (hU : MeasurableSet U) (hi : U ⊆ bin i)
    (hV : MeasurableSet V) (hj : V ⊆ bin j) (hf : 0 ≤ f)
    (rf : see n f) (H : Prof p) (hH : 0 ≤ H)
    (J : Phase p → TimeAxis → ℝ) (hJ : ∀ ψ, Measurable (J ψ))
    (hr : ∀ᵐ ψ, ψ ∈ V → ∀ φ ∈ bin i, ∀ σ : inert p, ∃ r ∈ Icc 1 k,
      ratio i j back φ ψ * f σ * J ψ (wind X Y φ ψ σ) = r * (H σ * Y.dot ψ)) :
    Around k
      (ENNReal.ofReal (mass (Duration.cut U X.rate) * mass (Duration.cut V Y.rate) * wd H))
      (∫⁻ ψ in V, ∫⁻ z in {z : TimeAxis | z • ψ ∈ U},
        ENNReal.ofReal (glow i j back f z) * ENNReal.ofReal (J ψ z)) := by
  rw [X.mass_cut_rate hU, Y.mass_cut_rate hV, mul_comm (∫ _ in U, _), mul_assoc]
  apply around_integral (fun a => (Y.dot_pos a).le) (Y.dot_memLp.integrable le_top).restrict
  filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem hV] with ψ hp hψ
  rw [passage X Y hU ψ, mul_left_comm]
  swap
  · exact (glow i j back f).measurable.ennreal_ofReal.mul (hJ ψ).ennreal_ofReal
  apply around_integral (fun a => (X.dot_pos a).le) (X.dot_memLp.integrable le_top).restrict
  filter_upwards [ae_restrict_mem hU] with φ hφ
  rw [inert.lintegral_veil]
  · rw [←mul_assoc, mul_comm, wd_apply]
    refine around_integral hH
      (H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun σ => ?_)
    rw [←ENNReal.ofReal_mul (pour_nonneg i j back _ hf _),
      ←ENNReal.ofReal_mul (period_pos p).le, ←mul_assoc (period p),
      ray_eq (hi hφ) (hj hψ) rf, outProf_val]
    obtain ⟨r, hr', er⟩ := hp hψ φ (hi hφ) σ
    exact around_of_ratio (mul_nonneg (hH σ)
      (mul_nonneg (X.dot_pos _).le (Y.dot_pos _).le)) hr'
        (by linear_combination X.dot φ * er)
  · intro w hw
    rw [←mul_assoc, ←ENNReal.ofReal_mul (period_pos p).le, ray_eq (hi hφ) (hj hψ) rf,
      outProf_of_notMem _ hw, mul_zero, ENNReal.ofReal_zero, zero_mul]

structure Sector (i : Bin X n) (U : Set (Phase p)) (d : Stop p) (a : ℝ) : Prop where
  meas : MeasurableSet U
  sub : U ⊆ bin i
  eqn : d.val = a • Duration.cut U X.rate
  scale : 0 ≤ a

lemma Sector.ae (s : Sector i U d a) :
    d.val =ᵐ[volume] U.indicator (fun φ => a * X.dot φ) := by
  rw [s.eqn]
  filter_upwards [Lp.coeFn_smul a (Duration.cut U X.rate),
    Duration.cut_ae s.meas X.rate, X.rate_ae] with φ h₁ h₂ h₃
  by_cases h : φ ∈ U <;> simp [h₁, h₂, h, h₃]

variable {d' : Stop p}

lemma around_one (s : Sector i U d a) (t : Sector j V d' b)
    (hk : Real.exp (gap p n) ≤ k) (back : Bool) (rf : see n f) (hf : 0 ≤ f) :
    Around k
      (ENNReal.ofReal (mass (Duration.cut U X.rate) * mass (Duration.cut V Y.rate) * (b * wd f)))
      (Toll.one U V (edge i j back hf) d') := by
  rw [← smul_eq_mul b (wd f), ← map_smul]
  refine around_wind (back := back) s.meas s.sub t.meas t.sub hf rf _
    (smul_nonneg t.scale hf) (fun ψ _ => d'.val ψ) (fun _ => measurable_const) ?_
  filter_upwards [t.ae] with ψ e hψ φ hφ σ
  obtain ⟨rl, ru⟩ := ratio_range hφ (t.sub hψ) back
  refine ⟨_, ⟨rl, ru.trans hk⟩, ?_⟩
  rw [e, indicator_of_mem hψ]
  change _ = _ * (b * f σ * _)
  ring

lemma ray_potential (hφ : φ ∈ bin i) (hψ : ψ ∈ bin j) (rg : see n g)
    (back : Bool) {σ} (hg : g σ = 0) :
    potential (level n) (ψ.place.val.res (level n)) (glow i j back g)
        ((level n).resTime (wind X Y φ ψ σ)) =
      ratio i j back φ ψ * Y.dot ψ * peek g σ := by
  have := gap_pos p n
  have hn : near i j ((level n).resTime (wind X Y φ ψ σ)) := by
    obtain ⟨_, _⟩ := bin_T hφ
    obtain ⟨_, _⟩ := bin_T hψ
    change |(wind X Y φ ψ σ).t - _| ≤ _
    rw [wind_t, abs_le]; constructor <;> linarith
  rw [place_site hψ, hn.potential rg _ (wind_g hφ hψ σ) hg]
  let l := shine i j back (wind X Y φ ψ σ).t
  have ratio' : (X.rep φ).R * l = ratio i j back φ ψ :=
    wind_window hφ hψ (by linarith) _ _
  rw [←ratio', Fob.dot]
  change period p * Real.exp (wind X Y φ ψ σ).t * l * _ = _
  rw [wind_t, Real.exp_sub]
  unfold TimeType.R
  ring

lemma around_two (s : Sector i U d a) (t : Sector j V d' b)
    (hk : Real.exp (2 * gap p n) ≤ k) (back : Bool)
    (rf : see n f) (rg : see n g) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (rfg : Purse f g M) :
    Around k
      (ENNReal.ofReal (mass (Duration.cut U X.rate) * mass (Duration.cut V Y.rate) * tip f g))
      (Toll.two U V (level n) (edge i j back hf) (edge i j back hg)) := by
  rw [tip_eq_wd]
  refine around_wind (back := back) s.meas s.sub t.meas t.sub hf rf _ ?_
    (fun ψ z => potential (level n) (ψ.place.val.res (level n))
      (glow i j back g) ((level n).resTime z)) (fun ψ =>
        (measurable_potential ..).comp (by fun_prop)) (ae_of_all _ ?_)
  · intro σ
    change 0 ≤ f σ * peek g σ
    rcases rfg.apart σ with e|e
    · simp [e]
    exact mul_nonneg (hf _) (peek_nonneg hg e)
  · intro ψ hψ φ hφ σ
    obtain ⟨rl, ru⟩ := ratio_range hφ (t.sub hψ) back
    refine ⟨ratio i j back φ ψ ^ 2, ⟨one_le_pow₀ rl, le_trans ?_ hk⟩, ?_⟩
    · rw [two_mul, Real.exp_add, ←sq]
      exact pow_le_pow_left₀ (zero_le_one.trans rl) ru _
    · change _ = _ * (f σ * peek g σ * _)
      rcases rfg.apart σ with e|e
      · simp [e]
      rw [ray_potential hφ (t.sub hψ) rg _ e]
      ring

end

/-! ## Local length comparison for plates -/

section

variable {U V : Set (Phase p)} {M : ℝ} {d : Stop p}

private lemma Sector.supported (s : Sector i U d a) : d.val.Supported U := by
  filter_upwards [s.ae] with φ h hm
  rw [h, indicator_of_notMem hm]

private lemma Sector.paid (s : Sector j V d b) {e e' : Rx}
    (h : ∀ ψ ∈ bin j, cost (level n) (ψ.place.val.res (level n)) e e' ≤
      ENNReal.ofReal (b * Y.dot ψ)) :
    Toll.Paid d V (level n) e e' := by
  filter_upwards [s.ae] with ψ eqn hm
  rw [eqn, indicator_of_mem hm]
  exact h ψ (s.sub hm)

private lemma Sector.pin (s : Sector i U d a) :
    ∃ A : Cut Pole, A.val.IsPin ∧ A.val.AtLevel (level n) ∧
      d.val ≤ RefinedPole.duration p A.val ∧
      ∀ v, A.val.down (level n) v ≤ a * cap i := by
  have h := mul_nonneg s.scale (cap_pos i).le
  refine ⟨⟨(a * cap i) • Pole.atBase (.finite p), smul_nonneg h (Pole.atBase_nonneg _)⟩,
    (Pole.isPin_atBase _).smul _, (Pole.atLevel_atBase ..).smul _, ?_, fun v => ?_⟩
  · simp only [RefinedPole.duration_uniform]
    apply (Lp.coeFn_le ..).mp
    filter_upwards [s.ae] with φ e
    rw [e, Duration.const_apply]
    by_cases hm : φ ∈ U
    · exact (indicator_of_mem hm _).trans_le
        (mul_le_mul_of_nonneg_left (dot_le_cap (s.sub hm)) s.scale)
    rw [indicator_of_notMem hm]; exact h
  · simp only [Pole.down]
    split
    · simp [Pole.atBase_inl]
      split <;> simp [h]
    · exact h

private lemma turn (rf : see n f) (i : Bin X n) (j : Bin Y n) (back) (hf : 0 ≤ f) :
    (edge i j back hf).val.transpose = glow j i (!back) (reverseProf f) :=
  pour_transpose i j rf back _

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C]
variable [LengthInf C] [SubobjectComplete C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {S : Sh I (T I p) C} {c : ℝ}
variable {P : Box I p} {D : T I p} {x y : I}

private lemma quote_comm (X Y : Fob p) (U V) (P : Box I p) (x y) (c t) :
    quoteFor X Y U V P x y c t = quoteFor Y X V U P y x c t := by
  simp only [quoteFor, Toll.factor]
  rw [Finset.erase_right_comm, mul_comm (mass _)]

private lemma shorter (eco : Eco S c) (act : P.active = Set.univ) (ne : x ≠ y)
    (s : Sector i U (P.d x) a) (t : Sector j V (P.d y) b)
    (rf : see n f) (hf : 0 ≤ f) (hk : Real.exp (gap p n) ≤ k)
    (back) (ha : Real.exp (4 * gap p n) * (b + wd f) ≤ a) :
    Around k (quoteFor X Y U V P x y c (b * wd f))
      (edefect ⊤ ((book S).ideal P D (seamCut x y (edge i j back hf)))) := by
  obtain ⟨A, pin, lvl, dom, hA⟩ := t.pin
  rw [Toll.single eco ⟨act, ne, s.meas, t.meas, s.supported, t.supported⟩
    (by exact pour_compact ..) (by exact pour_level ..) A pin lvl dom]
  · exact (around_one s t hk back rf hf).factor _
  · apply s.paid
    intro ψ hψ
    rw [turn rf]
    exact cost_one rf.reverseProf (reverseProf_nonneg hf) t.scale
      (by rwa [wd_reverseProf]) _ hψ _ hA

private lemma longer (eco : Eco S c) (act : P.active = Set.univ) (ne : x ≠ y)
    (s : Sector i U (P.d x) a) (t : Sector j V (P.d y) b)
    (rf : see n f) (hf : 0 ≤ f) (hk : Real.exp (gap p n) ≤ k)
    (back) (hb : Real.exp (4 * gap p n) * (a + wd f) ≤ b) :
    Around k (quoteFor X Y U V P x y c (a * wd f))
      (edefect ⊤ ((book S).ideal P D (seamCut x y (edge i j back hf)))) := by
  have er : revCut (edge i j back hf) = edge j i (!back) (reverseProf_nonneg hf) :=
    Subtype.ext (turn rf i j back hf)
  rw [quote_comm, ←seamCut_rev, er, ←wd_reverseProf f]
  exact shorter eco act ne.symm t s rf.reverseProf _ hk _ (by rwa [wd_reverseProf])

private lemma both (eco : Eco S c) (act : P.active = Set.univ) (ne : x ≠ y)
    (s : Sector i U (P.d x) a) (t : Sector j V (P.d y) b)
    (rf : see n f) (rg : see n g) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (rfg : Purse f g M) (hk : Real.exp (2 * gap p n) ≤ k)
    (back) (hab : Real.exp (4 * gap p n) * (M * (wd f + wd g)) ≤ min a b) :
    Around k (quoteFor X Y U V P x y c (tip f g))
      (edefect ⊤
        ((book S).ideal P D (seamCut x y (edge i j back hf)) ⊔
         (book S).ideal P D (seamCut x y (edge i j back hg)))) := by
  rw [Toll.double (F := level n) eco ⟨act, ne, s.meas, t.meas, s.supported, t.supported⟩]
  · exact (around_two s t hk back rf rg hf hg rfg).factor _
  · exact ⟨pour_compact .., pour_compact .., pour_level .., pour_level ..,
      fun _ _ hx hy => ink_separate rfg hx.ne' hy.ne'⟩
  · apply s.paid
    intro ψ hψ
    rw [turn rf, turn rg]
    exact cost_two rf.reverseProf rg.reverseProf (reverseProf_nonneg hf)
      (reverseProf_nonneg hg) rfg.reverseProf
      (by simpa using hab.trans (min_le_left ..)) _ _ hψ
  · exact t.paid fun _ hψ =>
      cost_two rf rg hf hg rfg (hab.trans (min_le_right ..)) _ _ hψ

theorem Impl.price_cells (eco : Eco S c) {x y : I} (hxy : x ≠ y) (X Y : Fob p)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (price : PricedAt f g a b t) (hk : 1 < k) :
    ∀ᶠ n in atTop, OnQuote S x y X Y hf hg a b c t k n := by
  have h1 : ∀ᶠ n in atTop, Real.exp (gap p n) ≤ k := by simpa using late_k p 1 hk
  rcases price with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨M, _, rfg, h, rfl⟩
  · filter_upwards [eventually_see g, h1, late p 4 h]
      with n rf hk' hp i j U V hi hj hu hv P act ex ey D
    rw [sup_idem]
    exact longer eco act hxy ⟨hu, hi, ex, ha⟩ ⟨hv, hj, ey, hb⟩ rf hf hk' false hp
  · filter_upwards [eventually_see g, h1, late p 4 h]
      with n rf hk' hp i j U V hi hj hu hv P act ex ey D
    rw [sup_idem]
    exact shorter eco act hxy ⟨hu, hi, ex, ha⟩ ⟨hv, hj, ey, hb⟩ rf hf hk' false hp
  filter_upwards [eventually_see f, eventually_see g, late_k p 2 hk, late p 4 h]
    with n rf rg hk' hp i j U V hi hj hu hv P act ex ey D
  exact both eco act hxy ⟨hu, hi, ex, ha⟩ ⟨hv, hj, ey, hb⟩ rf rg hf hg rfg hk' false hp

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau
