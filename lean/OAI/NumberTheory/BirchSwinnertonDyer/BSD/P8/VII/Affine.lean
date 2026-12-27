module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.SurfaceCore

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII Polynomial

/-- Coordinate ring of the affine curve. -/
abbrev Coord (R : Type) [CommRing R] :=
  QuadraticAlgebra R[X] (quintic R) 0

namespace Coord

open scoped QuadraticAlgebra
variable {R S : Type} [CommRing R] [CommRing S]

/-- Polynomials in x, as regular functions. -/
def emb : R[X] →+* Coord R := algebraMap _ _

@[simp] theorem emb_re (u : R[X]) : (emb u).re = u := rfl

@[simp] theorem emb_im (u : R[X]) : (emb u).im = 0 := rfl

theorem emb_injective : Function.Injective (emb (R := R)) :=
  QuadraticAlgebra.algebraMap_injective

@[simp] theorem emb_eq_zero (u : R[X]) : emb u = 0 ↔ u = 0 :=
  (map_eq_zero_iff _ emb_injective)

theorem emb_dvd {u : R[X]} {g : Coord R} :
    emb u ∣ g ↔ u ∣ g.re ∧ u ∣ g.im :=
  QuadraticAlgebra.algebraMap_dvd_iff

@[simp] theorem star_emb (u : R[X]) : star (emb u) = emb u := by
  ext : 1 <;> simp

@[simp] theorem norm_emb (u : R[X]) : (emb u).norm = u ^ 2 :=
  QuadraticAlgebra.norm_algebraMap u

theorem emb_norm (g : Coord R) : emb g.norm = g * star g :=
  QuadraticAlgebra.algebraMap_norm_eq_mul_star g

theorem norm_eq (g : Coord R) : g.norm = g.re ^ 2 - quintic R * g.im ^ 2 := by
  simp [QuadraticAlgebra.norm_def, pow_two, mul_assoc]

def Y : Coord R := ⟨0, 1⟩

@[simp] theorem Y_re : (Y : Coord R).re = 0 := rfl
@[simp] theorem Y_im : (Y : Coord R).im = 1 := rfl

@[simp] theorem star_Y : star Y = -(Y : Coord R) := by ext : 1 <;> simp

theorem Y_sq : Y ^ 2 = emb (quintic R) := by ext : 1 <;> simp [sq]

theorem decomp (g : Coord R) : emb g.re + emb g.im * Y = g := by
  ext : 1 <;> simp

/-- A vertical function. -/
def vert (x : R) : Coord R := emb (X - C x)

@[simp] theorem star_vert (x : R) : star (vert x) = vert x := star_emb _

/-- The graph cutting function. -/
def cut (v : R[X]) : Coord R := Y - emb v

@[simp] theorem cut_re (v : R[X]) : (cut v).re = -v := by simp [cut]
@[simp] theorem cut_im (v : R[X]) : (cut v).im = 1 := by simp [cut]

theorem cut_norm (v : R[X]) : (cut v).norm = -(quintic R - v ^ 2) := by
  simp [norm_eq]

section

variable [Nontrivial R]

@[simp] theorem vert_ne (x : R) : vert x ≠ 0 := by
  exact mt (emb_eq_zero _).mp (X_sub_C_ne_zero _)

@[simp] theorem Y_ne : (Y : Coord R) ≠ 0 := by
  intro h; simpa using congrArg QuadraticAlgebra.im h

@[simp] theorem cut_ne (v : R[X]) : cut v ≠ 0 := by
  intro h; simpa using congrArg QuadraticAlgebra.im h

end

section

variable (i : R →+* S)

/-- Change coefficients. -/
def base : Coord R →+* Coord S where
  toFun g := ⟨g.re.map i, g.im.map i⟩
  map_zero' := by ext : 1 <;> simp
  map_one' := by ext : 1 <;> simp
  map_add' _ _ := by ext : 1 <;> simp
  map_mul' _ _ := by ext : 1 <;> simp

@[simp] theorem base_re (g : Coord R) : (base i g).re = g.re.map i := rfl
@[simp] theorem base_im (g : Coord R) : (base i g).im = g.im.map i := rfl

theorem base_injective {i : R →+* S} (hi : Function.Injective i) :
    Function.Injective (base i) := fun _ _ h => QuadraticAlgebra.ext
  (Polynomial.map_injective _ hi (congrArg QuadraticAlgebra.re h))
  (Polynomial.map_injective _ hi (congrArg QuadraticAlgebra.im h))

@[simp] theorem base_emb (u : R[X]) : base i (emb u) = emb (u.map i) := by
  ext : 1 <;> simp

@[simp] theorem base_Y : base i Y = Y := by ext : 1 <;> simp

@[simp] theorem base_vert (x : R) : base i (vert x) = vert (i x) := by simp [vert]

@[simp] theorem base_cut (v : R[X]) : base i (cut v) = cut (v.map i) := by simp [cut]

@[simp] theorem base_star (g : Coord R) : base i (star g) = star (base i g) := by
  ext : 1 <;> simp

@[simp] theorem base_norm (g : Coord R) : (base i g).norm = g.norm.map i := by
  simp [norm_eq]

end

section

variable (p : Cpt R)

/-- Evaluation at a point. -/
def atPt : Coord R →+* R where
  toFun g := g.re.eval p.x + g.im.eval p.x * p.y
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp; ring
  map_mul' g h := by
    simp [← p.eqn]
    ring

theorem atPt_eq (g : Coord R) :
    atPt p g = g.re.eval p.x + g.im.eval p.x * p.y := rfl

@[simp] theorem atPt_emb (u : R[X]) : atPt p (emb u) = u.eval p.x := by simp [atPt_eq]

@[simp] theorem atPt_Y : atPt p Y = p.y := by simp [atPt_eq]

@[simp] theorem atPt_vert (x : R) : atPt p (vert x) = p.x - x := by simp [vert]

@[simp] theorem atPt_cut (v : R[X]) : atPt p (cut v) = p.y - v.eval p.x := by simp [cut]

@[simp] theorem atPt_star (g : Coord R) : atPt p (star g) = atPt p.flip g := by
  simp [atPt_eq]

theorem atPt_base (i : R →+* S) (g : Coord R) :
    atPt (p.map i) (base i g) = i (atPt p g) := by
  simp [atPt_eq, eval_map_apply]

theorem vert_dvd {x : R} {g : Coord R} :
    vert x ∣ g ↔ g.re.eval x = 0 ∧ g.im.eval x = 0 := by
  simp only [vert, emb_dvd, dvd_iff_isRoot, IsRoot]

theorem vert_dvd_mul {g : Coord R} (h : atPt p g = 0) :
    vert p.x ∣ g * (Y + emb (C p.y)) := by
  rw [atPt_eq] at h
  rw [vert_dvd]
  simp [← p.eqn, h]
  linear_combination p.y * h

end

section

/-- The universal point. -/
def univ (R : Type) [CommRing R] : Cpt (Coord R) :=
  ⟨emb X, Y, by rw [Y_sq]; simp [quintic]⟩

def evalPt (i : R →+* S) (p : Cpt S) : Coord R →+* S :=
  (atPt p).comp (base i)

theorem algebra_eq (r : R) : algebraMap R (Coord R) r = emb (C r) := rfl

theorem evalPt_comp (i : R →+* S) (p : Cpt S) :
    (evalPt i p).comp (algebraMap R _) = i := by
  ext r; simp [evalPt, algebra_eq]

@[simp] theorem evalPt_univ (i : R →+* S) (p : Cpt S) :
    (univ R).map (evalPt i p) = p := by
  ext <;> simp [univ, evalPt]

theorem hom_ext {f g : Coord R →+* S}
    (h : f.comp (algebraMap R _) = g.comp (algebraMap R _))
    (h' : (univ R).map f = (univ R).map g) :
    f = g := by
  have he : f.comp emb = g.comp emb := Polynomial.ringHom_ext
    (fun _ => DFunLike.congr_fun h _) (congrArg Cpt.x h')
  have hh (u : R[X]) : f (emb u) = g (emb u) := DFunLike.congr_fun he u
  have hy : f Y = g Y := congrArg Cpt.y h'
  ext a
  rw [← decomp a]
  simp [hh, hy]

theorem bijective (i : R →+* S) :
    Function.Bijective (fun f : {f : Coord R →+* S // f.comp (algebraMap R _) = i} =>
      (univ R).map f.val) :=
  ⟨fun f g h => Subtype.ext (hom_ext (f.property.trans g.property.symm) h),
   fun p => ⟨⟨_, evalPt_comp i p⟩, evalPt_univ i p⟩⟩

instance : Algebra.FiniteType R (Coord R) :=
  Algebra.FiniteType.trans (S := R[X]) inferInstance inferInstance

end

/-! ### Leading term at infinity -/

/-- Compute the leading term by replacing x by X² and y by X⁵.
The two possible contributions don't cancel, by parity.
The relation y² = x⁵ + lower terms ensures multiplicativity over domains. -/
def shadow (g : Coord R) : R[X] :=
  expand R 2 g.re + expand R 2 g.im * X ^ 5

def pole (g : Coord R) : ℕ := g.shadow.natDegree

def lead (g : Coord R) : R := g.shadow.leadingCoeff

@[simp] theorem shadow_zero : (0 : Coord R).shadow = 0 := by simp [shadow]

theorem shadow_base (i : R →+* S) (g : Coord R) :
    (base i g).shadow = g.shadow.map i := by
  simp [shadow, map_expand]

theorem shadow_emb (u : R[X]) : (emb u).shadow = expand R 2 u := by simp [shadow]

@[simp] theorem pole_emb (u : R[X]) : (emb u).pole = u.natDegree * 2 := by
  simp [pole, shadow_emb, natDegree_expand]

@[simp] theorem lead_emb (u : R[X]) : (emb u).lead = u.leadingCoeff := by
  rw [lead, shadow_emb, leadingCoeff_expand (by decide)]

theorem shadow_star (g : Coord R) :
    (star g).shadow = g.shadow.comp (-X) := by
  simp [shadow, expand_eq_comp_X_pow, Polynomial.comp_assoc, show (-X : R[X]) ^ 5 = -X ^ 5 by ring]

theorem shadow_mul (g h : Coord R) :
    (g * h).shadow = g.shadow * h.shadow +
      (X ^ 6 + X ^ 4 + X ^ 2 + 1) * expand R 2 g.im * expand R 2 h.im := by
  simp [shadow, quintic]
  ring

section

variable [IsDomain R]

@[simp] theorem pole_star (g : Coord R) : (star g).pole = g.pole := by
  simp [pole, shadow_star, natDegree_comp]

theorem lead_star (g : Coord R) : (star g).lead = g.lead * (-1) ^ g.pole := by
  simp [lead, shadow_star, leadingCoeff_comp, pole]

variable {g h : Coord R}

theorem pole_max (hg : g.im ≠ 0) :
    g.pole = max (g.re.natDegree * 2) (g.im.natDegree * 2 + 5) := by
  have h₁ := natDegree_expand 2 g.re
  have h₂ : (expand R 2 g.im * X ^ 5).natDegree = g.im.natDegree * 2 + 5 := by
    rw [natDegree_mul ((expand_ne_zero (by decide)).mpr hg) (by simp),
      natDegree_expand, natDegree_X_pow]
  unfold pole shadow
  rcases le_or_gt (g.re.natDegree * 2) (g.im.natDegree * 2 + 5) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega), h₂, max_eq_right h]
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h₁, max_eq_left h.le]

theorem of_pole_lt (h : g.pole < 5) : emb g.re = g := by
  refine QuadraticAlgebra.ext rfl ?_
  rw [emb_im]
  by_contra! hg
  rw [pole_max (Ne.symm hg)] at h
  omega

theorem of_pole_zero (h : g.pole = 0) : ∃ c : R, g = emb (C c) := by
  have e := of_pole_lt (g := g) (by omega)
  rw [← e, pole_emb] at h
  exact ⟨_, e.symm.trans (congrArg emb (eq_C_of_natDegree_eq_zero (by omega)))⟩

theorem shadow_ne (hg : g ≠ 0) : g.shadow ≠ 0 := by
  intro he
  obtain ⟨c, rfl⟩ := of_pole_zero (g := g) (by simp [pole, he])
  rw [shadow_emb] at he
  exact (expand_ne_zero (by decide)).mpr (mt (emb_eq_zero _).mpr hg) he

theorem lead_ne (hg : g ≠ 0) : g.lead ≠ 0 := leadingCoeff_ne_zero.mpr (shadow_ne hg)

theorem cut_pole (v : R[X]) :
    (cut v).pole = max (v.natDegree * 2) 5 := by
  rw [pole_max (by simp)]; simp

theorem pole_lead_mul (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).pole = g.pole + h.pole ∧
    (g * h).lead = g.lead * h.lead := by
  let r : R[X] := X ^ 6 + X ^ 4 + X ^ 2 + 1
  have hr : r.natDegree ≤ 6 := by unfold r; compute_degree!
  have hs := natDegree_mul (shadow_ne hg) (shadow_ne hh)
  have d : (r * expand R 2 g.im * expand R 2 h.im).degree <
      (g.shadow * h.shadow).degree := by
    by_cases h₁ : g.im = 0
    · simp [bot_lt_iff_ne_bot, h₁, shadow_ne hg, shadow_ne hh]
    by_cases h₂ : h.im = 0
    · simp [bot_lt_iff_ne_bot, h₂, shadow_ne hg, shadow_ne hh]
    apply degree_lt_degree
    rw [hs]
    refine natDegree_mul_le.trans_lt ?_
    refine (Nat.add_le_add_right natDegree_mul_le _).trans_lt ?_
    rw [natDegree_expand, natDegree_expand]
    have e₁ := pole_max h₁
    have e₂ := pole_max h₂
    unfold pole at *
    omega
  unfold pole lead
  rw [shadow_mul, natDegree_add_eq_left_of_degree_lt d, leadingCoeff_add_of_degree_lt' d]
  exact ⟨hs, leadingCoeff_mul ..⟩

instance : IsDomain (Coord R) := by
  suffices NoZeroDivisors (Coord R) from NoZeroDivisors.to_isDomain _
  constructor
  intro g h e
  by_contra! ne
  have w := (pole_lead_mul ne.1 ne.2).2
  simp [e, lead, shadow_ne ne.1, shadow_ne ne.2] at w

theorem norm_ne (hg : g ≠ 0) : g.norm ≠ 0 := by
  rw [Ne, ← emb_eq_zero, emb_norm]
  exact mul_ne_zero hg (by simpa)

theorem norm_natDegree (hg : g ≠ 0) : g.norm.natDegree = g.pole := by
  have e := (pole_lead_mul hg (show star g ≠ 0 by simpa)).1
  rw [← emb_norm, pole_emb, pole_star] at e
  omega

theorem norm_leadingCoeff (hg : g ≠ 0) :
    g.norm.leadingCoeff = (-1) ^ g.pole * g.lead ^ 2 := by
  rw [← lead_emb, emb_norm, (pole_lead_mul hg (by simpa)).2, lead_star]
  ring

end

theorem lead_base {i : R →+* S} (hi : Function.Injective i) (g : Coord R) :
    (base i g).lead = i g.lead := by
  rw [lead, lead, shadow_base, leadingCoeff_map_of_injective hi]

theorem pole_base {i : R →+* S} (hi : Function.Injective i) (g : Coord R) :
    (base i g).pole = g.pole := by
  rw [pole, pole, shadow_base, natDegree_map_eq_of_injective hi]

theorem reduced [IsReduced R] : IsReduced (Coord R) := by
  constructor
  intro g hg
  suffices h : ∀ n, g.re.coeff n = 0 ∧ g.im.coeff n = 0 from
    QuadraticAlgebra.ext (Polynomial.ext fun n => by simp [(h n).1])
      (Polynomial.ext fun n => by simp [(h n).2])
  intro n
  have h (P : Ideal R) (hp : P.IsPrime) :
      g.re.coeff n ∈ P ∧ g.im.coeff n ∈ P := by
    have e := (hg.map (base (Ideal.Quotient.mk P))).eq_zero
    constructor
    · simpa [coeff_map, Ideal.Quotient.eq_zero_iff_mem] using congrArg (fun u => u.re.coeff n) e
    · simpa [coeff_map, Ideal.Quotient.eq_zero_iff_mem] using congrArg (fun u => u.im.coeff n) e
  constructor
  all_goals
    apply IsNilpotent.eq_zero
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  · exact fun P hp => (h P hp).1
  · exact fun P hp => (h P hp).2

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
