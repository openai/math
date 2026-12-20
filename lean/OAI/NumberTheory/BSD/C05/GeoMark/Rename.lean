module

public import OAI.NumberTheory.BSD.C05.GeoMark.Generated

/-!
# Renaming and level change on a placement
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
namespace MarkPlace

open scoped Matrix

variable {ι κ : Type} [Finite ι] [Finite κ] {c : Color}
variable (p q : MarkPlace ι) (u : MarkPlace κ)

theorem pullW_placeW_comp (e : ι ↪ κ) (A : Herm ι ℚ) :
    pullW (p.placeW (u.comp e)) (p.put A) = u.put (A.pad e) := by
  rw [pullW_placeW, put_pad]

theorem vecMul_row_placeW (v : ι → ℚ) :
    FMat.vecMul (p.row v) (p.placeW q) = q.row v := by
  classical
  let := Fintype.ofFinite ι
  rw [placeW_eq, vecMul_mat, Matrix.vecMul_one]

theorem real_placeW : RealMatrix (p.placeW q) :=
  p.real_mat q _

theorem placeW_int (x y : Axis) : p.placeW q x y ∈ ZI := by
  by_cases hx : x ∈ p.scope
  · obtain ⟨i,rfl⟩ := p.mem_scope.mp hx
    rw [row_placeW]; split <;> simp
  · rw [(p.on_placeW q).1 hx]; exact ZI.zero_mem

omit [Finite ι] in
@[simp] theorem comp_refl : p.comp (.refl _) = p := rfl

theorem scope_disjoint (r : MarkPlace (ι ⊕ κ)) :
    Disjoint (r.comp .inl).scope (r.comp .inr).scope := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i,rfl⟩ := (r.comp .inl).mem_scope.mp hx
  obtain ⟨j,hj⟩ := (r.comp .inr).mem_scope.mp hx'
  cases r.injective hj

theorem scope_union (r : MarkPlace (ι ⊕ κ)) :
    (r.comp .inl).scope ∪ (r.comp .inr).scope = r.scope := by
  ext x
  simp [mem_scope]

namespace Uniform

variable {p q} (hp : p.Uniform c)
include hp

theorem subst_finite_placeW (hq : q.Uniform c) : AGSubst false false (p.placeW q) where
  toRatBlock := hp.ratBlock_placeW hq
  int := fun _ _ _ => p.placeW_int ..
  lower := by simp

theorem lev_eq (r : ℚ) : lev p.scope r = r • projW p.scope := by
  ext x y : 1
  rw [lev,FMat.diag_apply,FMat.smul_apply,projW,FMat.proj_apply]
  split
  next h => rw [ite_eq_left (hp.2 h.1)]; simp [Algebra.smul_def]
  next => simp

theorem lev_ratBlock (r : ℚ) : RatBlock (lev p.scope r) := by
  rw [hp.lev_eq, ← p.put_one, ← p.put_smul]
  exact hp.ratBlock_mat hp _

theorem pullW_lev (A : Herm ι ℚ) (r : ℚ) :
    pullW (lev p.scope r) (p.put A) = p.put ((r^2) • A) := by
  rw [hp.lev_eq,pullW,star_smul,star_trivial,projW,FMat.star_proj,
    FMat.smul_mul, (p.in_put _).1.proj_mul, FMat.mul_smul,
    FMat.smul_mul, (p.in_put _).2.mul_proj, put_smul,sq,smul_smul]

variable {u} (hu : u.Uniform c)
include hu

theorem lev_mul_mat (m : Matrix ι κ ℚ) (r : ℚ) :
    lev p.scope r * p.mat u m = p.mat u m * lev u.scope r := by
  rw [hp.lev_eq,hu.lev_eq,FMat.smul_mul,FMat.mul_smul,
    (p.on_mat ..).1.proj_mul,(p.on_mat ..).2.mul_proj]

theorem pullM_mat_lev (m : Matrix ι κ ℚ) (r : ℚ) (s : MarkVal) :
    pullM (p.mat u m) (pullM (lev p.scope r) s) =
      pullM (lev u.scope r) (pullM (p.mat u m) s) := by
  rw [pullM_pullM (hp.lev_ratBlock _) (hp.ratBlock_mat hu _),
    pullM_pullM (hp.ratBlock_mat hu _) (hu.lev_ratBlock _), hp.lev_mul_mat hu]

omit hu in
theorem placeM_twice {q : MarkPlace ι} (hq : q.Uniform c)
    {s : MarkVal} (hs : s.In p.scope) :
    q.placeM p (p.placeM q s) = s := by
  rw [hp.placeM_placeM hq hp, p.placeM_self hs]

end Uniform
end MarkPlace

namespace C05.GeoMark
open MarkPlace

variable {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
variable (c : Color)

/-- Rename/pad on the standard placements. -/
def shift (e : ι ↪ κ) : MarkVal →ₐ[Kalg] MarkVal :=
  (std ι c).placeM ((std κ c).comp e)

/-- External product. -/
def pair (ι κ : Type) [Finite ι] [Finite κ] (x y : MarkVal) : MarkVal :=
  shift c (Function.Embedding.inl (α := ι) (β := κ)) x *
  shift c (Function.Embedding.inr (α := ι) (β := κ)) y

/-- Division-level pullback. -/
def dilate (ι : Type) [Finite ι] (r : ℚ) : MarkVal →ₐ[Kalg] MarkVal :=
  pullM (lev (std ι c).scope r)

theorem shift_eq (e : ι ↪ κ) :
    shift c e = MarkAlg.Gen.pull c (QEmb.pad e).mat := by
  rw [MarkAlg.Gen.pull, mat_pad]; rfl

theorem shift_in (e : ι ↪ κ) (s : MarkVal) :
    MarkVal.In (shift c e s) (std κ c).scope :=
  ((uniform_std _ _).placeM_in ((uniform_std _ _).comp e) _).mono
    ((std κ c).scope_comp_subset e)

theorem shift_dilate (e : ι ↪ κ) (r : ℚ) (s : MarkVal) :
    shift c e (dilate c ι r s) = dilate c κ r (shift c e s) := by
  rw [shift_eq]
  exact (uniform_std _ _).pullM_mat_lev (uniform_std _ _) _ _ _

theorem shift_refl {s : MarkVal} (hs : s.In (std ι c).scope) :
    shift c (.refl ι) s = s :=
  placeM_self _ hs

theorem shift_shift (e : ι ↪ κ) (f : κ ↪ σ) (s : MarkVal) :
    shift c f (shift c e s) = shift c (e.trans f) s := by
  let p := std ι c
  let q := std κ c
  let r := (std σ c).comp f
  have hp : p.Uniform c := uniform_std ..
  have hq : q.Uniform c := uniform_std ..
  have hr : r.Uniform c := (uniform_std ..).comp _
  change q.placeM r (p.placeM (q.comp e) s) = p.placeM (r.comp e) s
  rw [← hq.placeM_comp hr e (hp.placeM_in (hq.comp e) s),
    hp.placeM_placeM (hq.comp e) (hr.comp e)]

theorem shift_shift_of_eq (e : ι ↪ κ) (f : κ ↪ σ) (g : ι ↪ σ) (h : ∀ i, f (e i) = g i)
    (s : MarkVal) :
    shift c f (shift c e s) = shift c g s := by
  rw [shift_shift, show e.trans f = g by ext i; exact h i]

theorem pair_mul (x x' y y' : MarkVal) :
    pair c ι κ (x*x') (y*y') = pair c ι κ x y * pair c ι κ x' y' := by
  rw [pair,pair,pair,map_mul,map_mul]; ring

theorem pair_dilate (x y : MarkVal) (r : ℚ) :
    pair c ι κ (dilate c ι r x) (dilate c κ r y) = dilate c (ι ⊕ κ) r (pair c ι κ x y) := by
  simp [pair,shift_dilate]

theorem pair_braid (x y : MarkVal) :
    shift c (Equiv.sumComm ι κ).toEmbedding (pair c ι κ x y) = pair c κ ι y x := by
  simp only [pair,map_mul,shift_shift]
  exact mul_comm ..

theorem pair_assoc (x y z : MarkVal) :
    shift c (Equiv.sumAssoc ι κ σ).toEmbedding (pair c (ι ⊕ κ) σ (pair c ι κ x y) z) =
      pair c ι (κ ⊕ σ) x (pair c κ σ y z) := by
  simp only [pair,map_mul,shift_shift]
  exact mul_assoc ..

theorem pair_reindex {ι' κ' : Type} [Finite ι'] [Finite κ']
    (e : ι ≃ ι') (f : κ ≃ κ') (x y : MarkVal) :
    shift c (e.sumCongr f).toEmbedding (pair c ι κ x y) =
      pair c ι' κ' (shift c e.toEmbedding x) (shift c f.toEmbedding y) := by
  simp only [pair,map_mul,shift_shift]
  rfl

theorem pair_unitLeft {x : MarkVal} (hx : x.In (std ι c).scope) :
    shift c (Equiv.emptySum Empty ι).toEmbedding (pair c Empty ι 1 x) = x := by
  simp only [pair,map_one,one_mul,shift_shift]
  exact shift_refl c hx

theorem pair_unitRight {x : MarkVal} (hx : x.In (std ι c).scope) :
    shift c (Equiv.sumEmpty ι Empty).toEmbedding (pair c ι Empty x 1) = x := by
  simp only [pair,map_one,mul_one,shift_shift]
  exact shift_refl c hx

end C05.GeoMark
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C05.GeoMark

open Filter MarkPlace

/-! ### Factorial levels -/

/-- The level on divided axes. -/
def level (n : ℕ) : ℕ+ :=
  ⟨n.factorial, n.factorial_pos⟩

/-- Multiplicity scale. -/
def scale (n : ℕ) : ℚ :=
  (level n : ℕ)^2

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  have := (level n).pos
  positivity

/-- Depth at the given level corresponding to thickness x ≥0. -/
def depth (n : ℕ) (x : ℚ) : ℕ := ⌊scale n * x⌋₊

@[simp] theorem depth_zero (n : ℕ) : depth n 0 = 0 := by simp [depth]

theorem level_dvd (d : ℕ+) : ∀ᶠ n in atTop, d ∣ level n := by
  filter_upwards [eventually_ge_atTop (d:ℕ)] with n hn
  exact PNat.dvd_iff.symm.mp (Nat.dvd_factorial d.pos hn)

theorem integral_scale (x : ℚ) :
    ∀ᶠ n in atTop, ∃ z : ℤ, scale n * x = z := by
  filter_upwards [level_dvd ⟨x.den,x.den_pos⟩] with n hn
  obtain ⟨k,hk⟩ : x.den ∣ (level n : ℕ) := PNat.dvd_iff.symm.mpr hn
  refine ⟨(level n : ℕ)*k*x.num, ?_⟩
  unfold scale
  rw [sq,mul_assoc,hk]
  push_cast
  rw [mul_assoc _ (k : ℚ) (x.num : ℚ), ← Rat.den_mul_eq_num]
  ring

theorem depth_eq {x : ℚ} (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, (depth n x : ℚ) = scale n * x := by
  filter_upwards [integral_scale x] with n hn
  obtain ⟨z,hz⟩ := hn
  have h : 0 ≤ z := by exact_mod_cast (mul_nonneg (scale_pos n).le hx).trans_eq hz
  lift z to ℕ using h
  push_cast at hz
  simp [depth,hz]

theorem depth_add {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ n in atTop, depth n (x+y) = depth n x + depth n y := by
  filter_upwards [depth_eq hx, depth_eq hy, depth_eq (add_nonneg hx hy)] with n h h' e
  rw [mul_add,← h,← h'] at e
  exact_mod_cast e

theorem depth_mul (m : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, depth n (m*x) = m * depth n x := by
  filter_upwards [depth_eq hx, depth_eq (mul_nonneg (Nat.cast_nonneg m) hx)] with n h e
  rw [mul_left_comm,← h] at e
  exact_mod_cast e

theorem depth_dvd {d : ℕ} (hd : 0 < d) {x : ℚ} (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, d ∣ depth n x := by
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  filter_upwards [depth_mul d (div_nonneg hx hd'.le)] with n h
  rw [mul_div_cancel₀ x hd'.ne'] at h
  exact ⟨_, h⟩

theorem depth_pos {x : ℚ} (hx : 0 < x) :
    ∀ᶠ n in atTop, 0 < depth n x := by
  filter_upwards [depth_eq hx.le] with n e
  exact_mod_cast (mul_pos (scale_pos n) hx).trans_eq e.symm

theorem valid_scale {ι : Type} [Finite ι] {p : MarkPlace ι} {c : Color}
    (hp : p.Uniform c) (A : Herm ι ℚ) :
    ∀ᶠ n in atTop, AGWidth false (p.put (scale n • A)) := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    integral_scale (A i j / 2)))] with n h
  have even : ∀ x y, p.put (scale n • A) x y / 2 ∈ ZI := by
    apply p.all_mat p _ (P := fun _ _ z => z / 2 ∈ ZI) (by simp)
    intro i j
    obtain ⟨z,hz⟩ := h i j
    rw [← mul_div_assoc] at hz
    have : (((scale n • A).mat i j : ℚ):ℂ) / 2 = z := by
      exact_mod_cast hz
    rw [this]
    exact intCast_mem ZI z
  have hw := hp.goodWidth_put (scale n • A)
  exact { toBlockWidth := hw.toBlockWidth
          rat := hw.rat
          int := fun _ _ _ _ => mem_ZI_of_half (even ..)
          evenM := fun _ _ _ _ _ => even .. }

end OAI.NumberTheory.BSD.C05.GeoMark
