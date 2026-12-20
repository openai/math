module
public import OAI.NumberTheory.BSD.AG.Stage.Basic
public import OAI.NumberTheory.BSD.AG.Pos.Tower
import OAI.NumberTheory.BSD.AG.Stage.Split

/-!
# The tower of stages

Over any base, the division stage is a limit of ordinary stages indexed
by divisibility on positive integers. We will use geometric statements
about such towers; this file only proves the formal limit property.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {E : Geo} {X : Space} {R : LR}

namespace DT

/-! ## Compatible divisions -/

variable {G : Type*} [AddCommGroup G]

theorem exists_fraction (q : ℚ) : ∃ (a : ℤ) (d : ℕ+), q = a / (d:ℚ) :=
  ⟨q.num, ⟨q.den,q.den_pos⟩, (Rat.num_div_den q).symm⟩

theorem addHom_ext {f g : ℚ →+ G} (h : ∀ d : ℕ+, f (d:ℚ)⁻¹ = g (d:ℚ)⁻¹) : f = g := by
  ext q
  obtain ⟨a,d,rfl⟩ := exists_fraction q
  rw [div_eq_mul_inv, ← zsmul_eq_mul, map_zsmul, map_zsmul, h]

/-- Compatible divisions give rise to an additive homomorphism. -/
theorem exists_addHom (x : ℕ+ → G) (h : ∀ d e : ℕ+, (e:ℕ) • x (d*e) = x d) :
    ∃ f : ℚ →+ G, ∀ d : ℕ+, f (d:ℚ)⁻¹ = x d := by
  have scale (a : ℤ) (d e : ℕ+) :
      (a * (e:ℕ)) • x (d*e) = a • x d := by rw [mul_smul, natCast_zsmul, h]
  have ex (q : ℚ) : ∃ y, ∀ (b : ℤ) (e : ℕ+), q = b / (e:ℚ) → y = b • x e := by
    obtain ⟨a,d,rfl⟩ := exists_fraction q
    refine ⟨a • x d, fun b e he => ?_⟩
    have hmul := (div_eq_div_iff (by positivity) (by positivity)).mp he
    have : a * (e:ℕ) = b * (d:ℕ) := by exact_mod_cast hmul
    rw [← scale a d e, this, mul_comm d e, scale]
  choose f hf using ex
  have add (p q : ℚ) : f (p+q) = f p + f q := by
    obtain ⟨a,d,hp⟩ := exists_fraction p
    obtain ⟨b,e,hq⟩ := exists_fraction q
    have hpq : p+q = ((a * (e:ℕ) + b * (d:ℕ) : ℤ) : ℚ) / ((d*e:ℕ+) : ℚ) := by
      rw [hp, hq, div_add_div _ _ (by positivity) (by positivity)]
      simp [mul_comm]
    rw [hf _ _ _ hp, hf _ _ _ hq, hf _ _ _ hpq, add_smul, scale, mul_comm d e, scale]
  exact ⟨⟨⟨f, by simpa using (add 0 0).symm⟩, add⟩, fun d =>
    (hf _ 1 d (by simp)).trans (one_smul _ _)⟩

end DT

namespace cell

theorem exists_lift (b : Bool) (f : ℕ+ → Hom X (Curve E))
    (h : ∀ d e : ℕ+, (if b then (e:ℕ) else 1) • f (d*e) = f d) :
    ∃ g : Hom X (cell E b), ∀ d : ℕ+,
      (evalQ E b (if b then (d:ℚ)⁻¹ else 1)).comp g = f d := by
  cases b with
  | false =>
    refine ⟨f 1, fun d => ?_⟩
    have hf : f d = f 1 := by simpa using h 1 d
    rw [hf]
    exact Hom.ext _ _ fun _ => evalQ_one_false _
  | true =>
    obtain ⟨a,ha⟩ := DT.exists_addHom f h
    exact ⟨DT.lift a, ha⟩

theorem ext_level {b : Bool} {x y : cell E b R}
    (h : ∀ d : ℕ+, evalQ E b (if b then (d:ℚ)⁻¹ else 1) x =
      evalQ E b (if b then (d:ℚ)⁻¹ else 1) y) : x = y := by
  cases b
  · simpa using h 1
  · exact DT.addHom_ext h

end cell

namespace stage

variable {A : Type} [CommRing A] {J : Scope}

theorem ext_proj {x y : stage E A true J R}
    (h : ∀ d, proj E A J d x = proj E A J d y) : x = y := by
  refine ext_get (congrArg (·.1) (h 1)) fun i _ => cell.ext_level fun d => ?_
  change coordQ E A true J i (if i.div then (d:ℚ)⁻¹ else 1) x =
    coordQ E A true J i (if i.div then (d:ℚ)⁻¹ else 1) y
  rw [← coord_proj, ← coord_proj, h]

theorem hom_ext_proj {f g : Hom X (stage E A true J)}
    (h : ∀ d, (proj E A J d).comp f = (proj E A J d).comp g) : f = g :=
  Hom.ext _ _ fun x => ext_proj fun d => congrArg (fun k => k x) (h d)

theorem universal (f : ℕ+ → Hom X (stage E A false J))
    (h : ∀ d e, (step E A J e).comp (f (d*e)) = f d) :
    ∃! g : Hom X (stage E A true J), ∀ d, (proj E A J d).comp g = f d := by
  have ex (i : Axis) := cell.exists_lift i.div
    (fun d => (coord E A false J i).comp (f d)) (fun d e => by
      rw [← h d e, ← Hom.comp_assoc, coord_comp_step]; rfl)
  choose c hc using ex
  let g : Hom X (stage E A true J) := assemble ((base E A false J).comp (f 1)) fun i _ => c i
  have hg (d) : (proj E A J d).comp g = f d := by
    unfold g
    refine hom_ext_false ?_ fun i hi => ?_
    · rw [← Hom.comp_assoc, base_comp_proj, base_comp_assemble, ← h 1 d, one_mul]
      rfl
    · rw [← Hom.comp_assoc, coord_comp_proj, coordQ_eq, Hom.comp_assoc,
          get_comp_assemble _ _ hi]
      exact hc i d
  exact ⟨g,hg,fun _ hg' => hom_ext_proj fun d => (hg' d).trans (hg d).symm⟩

private theorem divExact_mul (d e : ℕ+) : PNat.divExact (d*e) d = e :=
  mul_left_cancel (PNat.mul_div_exact (dvd_mul_right _ _))

/-- The stage tower, with first level at denominator 1. -/
def tower (E : Geo) (A : Type) [CommRing A] (J : Scope) :
    Tower (fun _ => stage E A false J) (stage E A true J) where
  lower d e _ := step E A J (PNat.divExact e d)
  proj := proj E A J
  lower_self d := by simp [show PNat.divExact d d = 1 by simpa using divExact_mul d 1]
  lower_comp_lower {d e f} h h' := by
    rw [← step_mul]
    congr 1
    apply mul_left_cancel (a := d)
    rw [PNat.mul_div_exact (dvd_trans h h'), ← mul_assoc,
        PNat.mul_div_exact h, PNat.mul_div_exact h']
  lower_comp_proj := by
    rintro d _ ⟨e,rfl⟩
    rw [divExact_mul, step_comp_proj_mul]
  universal f h := universal f fun d e => by
    simpa only [divExact_mul] using h d (d*e) (dvd_mul_right _ _)

theorem tower_lower (d e) (h : d ∣ e) :
    (tower E A J).lower d e h = step E A J (PNat.divExact e d) := rfl

@[simp] theorem tower_proj (d) : (tower E A J).proj d = proj E A J d := rfl

@[simp] theorem tower_lower_mul (d e) (h : d ∣ d * e) :
    (tower E A J).lower d (d*e) h = step E A J e := by rw [tower_lower, divExact_mul]

@[simp] theorem tower_lower_one (e) (h : 1 ∣ e) :
    (tower E A J).lower 1 e h = step E A J e := by
  rw [tower_lower, show PNat.divExact e 1 = e by simpa using divExact_mul 1 e]

/-- The stage tower starting with arbitrary denominator. -/
def towerFrom (E : Geo) (A : Type) [CommRing A] (J : Scope) (n : ℕ+) :
    Tower (fun _ => stage E A false J) (stage E A true J) :=
  (tower E A J).tail n

@[simp] theorem towerFrom_proj (n d) :
    (towerFrom E A J n).proj d = proj E A J (n*d) := rfl

theorem towerFrom_proj_one (n) :
    (towerFrom E A J n).proj 1 = proj E A J n := by simp

@[simp] theorem towerFrom_lower (n d e) (h : d ∣ e) :
    (towerFrom E A J n).lower d e h = (tower E A J).lower d e h := by
  change step E A J (PNat.divExact (n*e) (n*d)) = step E A J (PNat.divExact e d)
  obtain ⟨a,rfl⟩ := h
  rw [← mul_assoc, divExact_mul, divExact_mul]

/-! ### Special scopes -/

theorem step_eq_mul (h : AllDiv J) (d : ℕ+) :
    step E A J d = mul E A false J d := by
  refine hom_ext_false rfl fun i hi => ?_
  rw [coord_comp_step, coord_comp_mul, ite_eq_left (h hi), natCast_zsmul]

/-- Multiplication by e on an all-divided scope gives back the lower
projection when seen at a level divisible by e. -/
theorem proj_mul_comp_mul (h : AllDiv J) (d e : ℕ+) :
    (proj E A J (d*e)).comp (mul E A true J e) = proj E A J d := by
  rw [proj_comp_mul, ← step_eq_mul h, step_comp_proj_mul]

theorem mul_isIso (h : AllDiv J) (e : ℕ+) : (mul E A true J e).IsIso := by
  obtain ⟨g,hg⟩ := (universal (fun d => proj E A J (d*e))
    (fun d d' => by rw [mul_right_comm, step_comp_proj_mul])).exists
  refine ⟨g, hom_ext_proj fun d => ?_, hom_ext_proj fun d => ?_⟩
  · rw [← Hom.comp_assoc, hg, proj_mul_comp_mul h, Hom.comp_id]
  · rw [← Hom.comp_assoc, proj_comp_mul, Hom.comp_assoc, hg, ← step_eq_mul h,
        step_comp_proj_mul, Hom.comp_id]

theorem step_eq_id (h : ∀ i ∈ J, i.div = false) (d : ℕ+) :
    step E A J d = Hom.id _ :=
  hom_ext_false rfl fun _ hi => by simp [coord_comp_step, h _ hi]

theorem proj_eq_proj_one (h : ∀ i ∈ J, i.div = false) (d : ℕ+) :
    proj E A J d = proj E A J 1 := by
  simpa [step_eq_id h] using step_comp_proj_mul (E := E) (A := A) (J := J) 1 d

theorem proj_isIso (h : ∀ i ∈ J, i.div = false) (d : ℕ+) :
    (proj E A J d).IsIso := by
  obtain ⟨g,hg⟩ := (universal (fun _ => Hom.id (stage E A false J))
    (fun _ _ => by simp [step_eq_id h])).exists
  refine ⟨g, hom_ext_proj fun e => ?_, hg d⟩
  rw [← Hom.comp_assoc, hg, Hom.id_comp, Hom.comp_id, proj_eq_proj_one h d,
      proj_eq_proj_one h e]

end stage
end OAI.NumberTheory.BSD.AG
