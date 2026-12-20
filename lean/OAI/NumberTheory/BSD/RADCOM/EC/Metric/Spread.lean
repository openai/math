module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Dense

/-!
# Spreading sections

Evaluation criterion for a section of a line after base extension
to be defined over the base, using the base-valued points.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
variable {X Y : Space A}

namespace Space

/-- Image of a point under change of local base. -/
def mapValue (X : Space A) (φ : A →+* B) (x : X (.self A)) :
    X.base φ (.self B) :=
  X.mapOne (S := (LR.self B).restrict φ) (Algebra.ofId A _) x


theorem Hom.mapValue_apply (f : X ⟶ Y) (φ : A →+* B) (x : X (.self A)) :
    Y.mapValue φ (f x) = f.base φ (X.mapValue φ x) :=
  (f.natural_one (S := (LR.self B).restrict φ) _ _).symm

theorem mapValue_value (φ : A →+* B) (p : pt A ⟶ X) :
    X.mapValue φ (value p) = value (X := X.base φ) (p.base φ) :=
  p.mapValue_apply φ ()

def Test.ofBase (φ : A →+* B) (x : X (.self A)) : X.Test ((LR.self B).restrict φ) :=
  ⟨.one (R := .self A) (Algebra.ofId A _), fun _ => x⟩

end Space

open Space
namespace Line

variable {L M : Line X} {s t : X.Fn}

/-- Fiber transport when changing base. -/
def mapAct (L : Line X) (φ : A →+* B) (x : X (.self A)) : Bˣ :=
  L.act (.ofBase φ x)

theorem extend_mapValue (hs : s ∈ L.sects) (φ : A →+* B) (x : X (.self A)) :
    X.extend φ s (X.mapValue φ x) = L.mapAct φ x * φ (s x) :=
  hs (.ofBase φ x)

section
variable (L M) (φ : A →+* B) (x : X (.self A))

@[simp] theorem mapAct_zero : (0 : Line X).mapAct φ x = 1 := rfl
@[simp] theorem mapAct_add : (L+M).mapAct φ x = L.mapAct φ x * M.mapAct φ x := rfl
@[simp] theorem mapAct_neg : (-L).mapAct φ x = (L.mapAct φ x)⁻¹ := rfl
@[simp] theorem mapAct_sub : (L-M).mapAct φ x = L.mapAct φ x / M.mapAct φ x :=
  sub_act _ _ _
@[simp] theorem mapAct_nsmul (n : ℕ) : (n • L).mapAct φ x = L.mapAct φ x ^ n :=
  nsmul_act _ _ _
@[simp] theorem mapAct_zsmul (n : ℤ) : (n • L).mapAct φ x = L.mapAct φ x ^ n :=
  zsmul_act _ _ _
@[simp] theorem mapAct_pull (f : Y ⟶ X) (y : Y (.self A)) :
    (L.pull f).mapAct φ y = L.mapAct φ (f y) := rfl
end

/-- Fiber criterion at all base-valued points. -/
def ValuesOver (L : Line X) (φ : A →+* B) (s : (X.base φ).Fn) : Prop :=
  ∀ x, ∃ a : A, s (X.mapValue φ x) = L.mapAct φ x * φ a

theorem valuesOver_extend (hs : s ∈ L.sects) (φ : A →+* B) :
    L.ValuesOver φ (X.extend φ s) :=
  fun x => ⟨s x, extend_mapValue hs φ x⟩

theorem ValuesOver.mul {φ : A →+* B} {s t : (X.base φ).Fn}
    (hs : L.ValuesOver φ s) (ht : M.ValuesOver φ t) :
    (L+M).ValuesOver φ (s*t) := by
  intro x
  obtain ⟨a,ha⟩ := hs x
  obtain ⟨b,hb⟩ := ht x
  exact ⟨a*b, by rw [Fn.mul_apply, ha, hb, mapAct_add, Units.val_mul, map_mul,
    mul_mul_mul_comm]⟩

theorem ValuesOver.comap {φ : A →+* B} {s : (X.base φ).Fn}
    (hs : L.ValuesOver φ s) (f : Y ⟶ X) :
    (L.pull f).ValuesOver φ ((f.base φ).comap s) := by
  intro y
  rw [Hom.comap_apply, ← Hom.mapValue_apply, mapAct_pull]
  exact hs (f y)

/-- Sufficiency of the criterion for sections after base change. -/
def Spread (L : Line X) (φ : A →+* B) : Prop :=
  ∀ ⦃s⦄, s ∈ (L.base φ).sects → L.ValuesOver φ s → ∃ t ∈ L.sects, X.extend φ t = s

end Line

namespace Space.Dense

theorem extend_eq_iff {T : Set (pt A ⟶ X)} (hd : X.Dense T)
    {φ : A →+* B} (hinj : Function.Injective φ) {L : Line X} {s t : X.Fn}
    (hs : s ∈ L.sects) (ht : t ∈ L.sects) :
    X.extend φ s = X.extend φ t ↔ s = t := by
  refine ⟨fun h => sub_eq_zero.mp (hd.eq_zero_value (L.sects.sub_mem hs ht) ?_), congrArg _⟩
  intro p _
  rw [Fn.sub_apply, sub_eq_zero]
  apply hinj
  apply (L.mapAct φ _).isUnit.mul_left_cancel
  rw [← Line.extend_mapValue hs, ← Line.extend_mapValue ht, h]

end Space.Dense

namespace Line

variable {L M : Line X} {φ : A →+* B}

omit [IsLocalRing A] in
/-- If every point admits some auxiliary denominator unit there
making a function a section, the function is a section. -/
theorem mem_of_local_mul {s : X.Fn}
    (h : ∀ ⦃R⦄ (x : X R), ∃ M : Line X, ∃ u ∈ M.sects, IsUnit (u x) ∧ s*u ∈ (L+M).sects) :
    s ∈ L.sects := by
  intro R t
  obtain ⟨M,u,hu,hx,hm⟩ := h (X.map t.grid t.x)
  apply (show IsUnit (t.tgt u) from hx).mul_right_cancel
  rw [← map_mul, hm t, map_mul, hu t, add_act, Units.val_mul, mul_mul_mul_comm]

omit [IsLocalRing A] in
/-- Solve for a multiple against a generating family. -/
theorem solve_mul {ι : Sort*} {N : ι → Line X} {u t : ι → X.Fn}
    (hu : ∀ i, u i ∈ (N i).sects) (ht : ∀ i, t i ∈ (L + N i).sects)
    (hc : ∀ i j, t i * u j = t j * u i)
    (hg : ∀ ⦃R⦄ (x : X R), ∃ i, IsUnit (u i x)) :
    ∃ s ∈ L.sects, ∀ i, s * u i = t i := by
  have h {R} (x : X R) : ∃ a, ∀ i, a * u i x = t i x := by
    obtain ⟨j,hj⟩ := hg x
    refine ⟨(hj.unit⁻¹ : Rˣ) * t j x, fun i => ?_⟩
    rw [mul_assoc, ← Fn.mul_apply, hc, Fn.mul_apply, mul_comm (t i x)]
    exact Units.inv_mul_cancel_left hj.unit _
  let s : X.Fn := fun _ x => (h x).choose
  have hs (i) : s * u i = t i := Fn.ext _ _ fun x => (h x).choose_spec i
  refine ⟨s, mem_of_local_mul ?_, hs⟩
  intro R x
  obtain ⟨i,hi⟩ := hg x
  exact ⟨_, _, hu i, hi, (hs i).symm ▸ ht i⟩

/-- To prove spreading, one may multiply against a generating family. -/
theorem Spread.of_cover {T : Set (pt A ⟶ X)} (hd : X.Dense T)
    (hinj : Function.Injective φ)
    (h : ∀ ⦃R⦄ (x : X R), ∃ M : Line X, ∃ u ∈ M.sects, IsUnit (u x) ∧ (L+M).Spread φ) :
    L.Spread φ := by
  intro s hs ho
  let ι := Σ R, X R
  choose N u hu hg hn using fun i : ι => h i.2
  choose t ht he using fun i =>
    hn i (mul_mem hs ((N i).extend_mem φ (hu i))) (ho.mul (valuesOver_extend (hu i) φ))
  have hc (i j) : t i * u j = t j * u i := by
    apply (hd.extend_eq_iff hinj (mul_mem (ht i) (hu j))
      (by rw [add_right_comm]; exact mul_mem (ht j) (hu i))).mp
    rw [map_mul, map_mul, he, he, mul_right_comm]
  obtain ⟨g,hg',eg⟩ := solve_mul hu ht hc fun R x => ⟨⟨R,x⟩,hg ⟨R,x⟩⟩
  refine ⟨g,hg',Fn.ext _ _ ?_⟩
  intro R x
  let i : ι := ⟨R.restrict φ, x⟩
  have hx : IsUnit (X.extend φ (u i) x) := hg i
  apply hx.mul_right_cancel
  rw [← Fn.mul_apply, ← map_mul, eg, he]
  rfl

/-- Spread by restricting along a split subspace, when the generic
sections are insensitive to the complementary coordinates. -/
theorem Spread.of_restrict (f : Y ⟶ X) (g : X ⟶ Y)
    (h : (L.pull f).Spread φ) (e : (L.pull f).pull g = L)
    (he : ∀ ⦃s⦄, s ∈ (L.base φ).sects → (g.base φ).comap ((f.base φ).comap s) = s) :
    L.Spread φ := by
  intro s hs ho
  obtain ⟨t,ht,et⟩ := h (Line.comap_mem _ (f.base φ) hs) (ho.comap f)
  have hm := Line.comap_mem _ g ht
  rw [e] at hm
  exact ⟨_, hm, show (g.base φ).comap (Y.extend φ t) = s by rw [et, he hs]⟩

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
