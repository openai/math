module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Change of complexes and cone vanishing
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

variable {W X Y Z : DC R}

/-- For a quasi-isomorphism, the induced linear equivalence in a degree. -/
def Hom.Quasi.equiv {f : X ⟶d Y} (h : f.Quasi) (i : ℤ) :
    X.H i ≃ₗ[R] Y.H i :=
  LinearEquiv.ofBijective _ (h i)

theorem Hom.Quasi.van {f : X ⟶d Y} (h : f.Quasi) (i) : X.Van i ↔ Y.Van i :=
  (h.equiv i).toEquiv.subsingleton_congr

theorem Hom.Quasi.of_comp_right {f : X ⟶d Y} {g : Y ⟶d Z}
    (h : (g.comp f).Quasi) (hf : f.Quasi) : g.Quasi := by
  intro i
  specialize h i
  rw [Hom.comp_H] at h
  exact ((hf i).of_comp_iff _).mp h

theorem Hom.Quasi.of_comp_left {f : X ⟶d Y} {g : Y ⟶d Z}
    (h : (g.comp f).Quasi) (hg : g.Quasi) : f.Quasi := by
  intro i
  specialize h i
  rw [Hom.comp_H] at h
  exact ((hg i).of_comp_iff' _).mp h

theorem quasi_id (X : DC R) : X.id.Quasi :=
  X.id.quasi_of_bijective bijective_id

/-- A truncated quasi-isomorphism; equivalently cone vanishes in degrees < n. -/
structure Hom.Through (f : X ⟶d Y) (n : ℤ) : Prop where
  inj (i : ℤ) (hi : i ≤ n) : Injective (f.H i)
  surj (i : ℤ) (hi : i < n) : Surjective (f.H i)

namespace Hom

theorem through_iff (f : X ⟶d Y) (n : ℤ) : f.Through n ↔ ∀ i < n, f.cone.Van i := by
  constructor
  · intro h i hi
    exact (f.cone_van_iff i _ rfl).mpr ⟨h.surj i hi, h.inj _ (by omega)⟩
  · intro h
    exact ⟨fun i hi ↦ ((f.cone_van_iff (i-1) i (by omega)).mp (h _ (by omega))).2,
      fun i hi ↦ ((f.cone_van_iff i _ rfl).mp (h i hi)).1⟩

theorem Quasi.through {f : X ⟶d Y} (h : f.Quasi) (n : ℤ) : f.Through n :=
  ⟨fun i _ ↦ (h i).1, fun i _ ↦ (h i).2⟩

theorem Through.bij {f : X ⟶d Y} {n} (h : f.Through n) (i) (hi : i < n) :
    Bijective (f.H i) := ⟨h.inj i hi.le, h.surj i hi⟩

theorem Through.mono {f : X ⟶d Y} {n} (h : f.Through n) {m} (hm : m ≤ n) :
    f.Through m :=
  ⟨fun i hi ↦ h.inj i (hi.trans hm), fun i hi ↦ h.surj i (hi.trans_le hm)⟩

theorem Through.comp {f : X ⟶d Y} {g : Y ⟶d Z} {n}
    (hg : g.Through n) (hf : f.Through n) : (g.comp f).Through n := by
  constructor
  · intro i hi; rw [comp_H]; exact (hg.inj i hi).comp (hf.inj i hi)
  · intro i hi; rw [comp_H]; exact (hg.surj i hi).comp (hf.surj i hi)

/-- Cone of shifted map. -/
def coneShift (f : X ⟶d Y) (n : ℤ) :
    f.cone.shift n ⟶d (f.shift n).cone where
  f := (alt n • (LinearMap.id : X →ₗ[R] X)).prodMap .id
  d_f z := by ext <;> simp [smul_add]
  p_f i z := by ext <;> simp [add_right_comm i 1]

@[simp] theorem coneShift_f (f : X ⟶d Y) (n : ℤ) (z : f.cone) :
    (f.coneShift n).f z = (alt n • z.1, z.2) := rfl

theorem coneShift_bijective (f : X ⟶d Y) (n : ℤ) : Bijective (f.coneShift n).f := by
  have h : Involutive (f.coneShift n).f := by intro z; ext <;> simp
  exact h.bijective

theorem cone_van_shift (f : X ⟶d Y) (n i : ℤ) :
    (f.shift n).cone.Van i ↔ f.cone.Van (i+n) := by
  have h := (f.coneShift n).quasi_of_bijective (f.coneShift_bijective n)
  rw [← h.van, shift_van]

theorem quasi_shift (f : X ⟶d Y) (n : ℤ) : (f.shift n).Quasi ↔ f.Quasi := by
  simp only [quasi_iff, cone_van_shift]
  constructor
  · intro h i; simpa using h (i-n)
  · exact fun h i ↦ h (i+n)

theorem through_shift (f : X ⟶d Y) (n k : ℤ) :
    (f.shift n).Through k ↔ f.Through (k+n) := by
  simp only [through_iff, cone_van_shift]
  constructor
  · intro h i hi; simpa using h (i-n) (by omega)
  · intro h i hi; exact h (i+n) (by omega)

end Hom

/-! Vanishing in adjacent terms of a long exact sequence. -/

theorem van_of_subsingleton (X : DC R) (h : Subsingleton X) (i) : X.Van i :=
  van_of X i (fun _ ↦ h.elim ..)

section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] {u : A →ₗ[R] B} {v : B →ₗ[R] C}

theorem surj_of_van (h : Exact u v) (c : Subsingleton C) : Surjective u :=
  fun b ↦ (h b).mp (c.elim ..)

theorem inj_of_van (h : Exact u v) (a : Subsingleton A) : Injective v := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨x, rfl⟩ := (h b).mp hb
  rw [a.elim x 0, map_zero]

theorem van_middle (h : Exact u v) (a : Subsingleton A) (c : Subsingleton C) :
    Subsingleton B :=
  (surj_of_van h c).subsingleton

end

namespace Short

variable {f : X ⟶d Y} {g : Y ⟶d Z}
variable (s : Short f g)
include s

theorem van_left (i : ℤ) (hz : Z.Van (i-1)) (hy : Y.Van i) : X.Van i :=
  van_middle (s.exact_δ_H (i-1) i (by omega)) hz hy

theorem van_mid (i : ℤ) (hx : X.Van i) (hz : Z.Van i) : Y.Van i :=
  van_middle (s.exact_H i) hx hz

theorem van_right (i : ℤ) (hy : Y.Van i) (hx : X.Van (i+1)) : Z.Van i :=
  van_middle (s.exact_H_δ i (i+1) rfl) hy hx

theorem cone_van_first (i : ℤ) : f.cone.Van i ↔ Z.Van i := by
  rw [f.cone_van_iff i (i+1) rfl]
  refine ⟨?_, fun hz ↦ ⟨surj_of_van (s.exact_H i) hz, inj_of_van (s.exact_δ_H i _ rfl) hz⟩⟩
  rintro ⟨a, b⟩
  suffices ∀ z : Z.H i, z = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro z
  obtain ⟨y, rfl⟩ := (s.exact_H_δ i _ rfl z).mp (b (by
    rw [map_zero]; exact (s.exact_δ_H i _ rfl).apply_apply_eq_zero z))
  exact (s.exact_H i y).mpr (a y)

theorem cone_van_second (i : ℤ) : g.cone.Van i ↔ X.Van (i+1) := by
  rw [g.cone_van_iff i (i+1) rfl]
  refine ⟨?_, fun hx ↦ ⟨surj_of_van (s.exact_H_δ i _ rfl) hx, inj_of_van (s.exact_H _) hx⟩⟩
  rintro ⟨a, b⟩
  suffices ∀ x : X.H (i+1), x = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  obtain ⟨z, rfl⟩ := (s.exact_δ_H i _ rfl x).mp (b (by
    rw [map_zero]; exact (s.exact_H _).apply_apply_eq_zero x))
  exact (s.exact_H_δ i _ rfl z).mpr (a z)

theorem quasi_first : f.Quasi ↔ ∀ i, Z.Van i := by
  simp only [Hom.quasi_iff, s.cone_van_first]

theorem quasi_second : g.Quasi ↔ ∀ i, X.Van i := by
  simp only [Hom.quasi_iff, s.cone_van_second]
  constructor
  · intro h i; simpa using h (i-1)
  · exact fun h i ↦ h (i+1)

theorem shift (n : ℤ) : Short (f.shift n) (g.shift n) := by
  constructor
  intro i
  exact s.part (i+n)

end Short

namespace Hom

theorem cone_van (f : X ⟶d Y) (i : ℤ) (hy : Y.Van i) (hx : X.Van (i+1)) :
    f.cone.Van i :=
  van_middle (f.exact_coneBd i _ rfl) hy hx

theorem van_source (f : X ⟶d Y) (i : ℤ) (hc : f.cone.Van (i-1)) (hy : Y.Van i) :
    X.Van i :=
  van_middle (f.exact_coneH (i-1) i (by omega)) hc hy

theorem van_target (f : X ⟶d Y) (i : ℤ) (hx : X.Van i) (hc : f.cone.Van i) :
    Y.Van i :=
  van_middle (f.exact_coneIn i) hx hc

end Hom

/-!
## Map of short exact sequences
-/

namespace Short

variable {X' Y' Z' : DC R}
  {f : X ⟶d Y} {g : Y ⟶d Z} {f' : X' ⟶d Y'} {g' : Y' ⟶d Z'}

/-- Taking vertical cones of a map of short exact sequences. -/
theorem cones (s : Short f g) (s' : Short f' g')
    (u : X ⟶d X') (v : Y ⟶d Y') (w : Z ⟶d Z')
    (h : ∀ x, v.f (f.f x) = f'.f (u.f x))
    (k : ∀ y, w.f (g.f y) = g'.f (v.f y)) :
    Short (u.coneMap v f f' h) (v.coneMap w g g' k) := by
  constructor
  intro i
  constructor
  · rintro ⟨x, px⟩ ⟨y, py⟩ e
    have a := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext
      (s.inj (congrArg Prod.fst px) (congrArg Prod.fst py) (congrArg Prod.fst a))
      (s'.inj (congrArg Prod.snd px) (congrArg Prod.snd py) (congrArg Prod.snd a)))
  · rintro ⟨y, py⟩
    constructor
    · intro e
      have a := congrArg Subtype.val e
      obtain ⟨x, px, ex⟩ := s.lift (congrArg Prod.fst py) (congrArg Prod.fst a)
      obtain ⟨x', px', ex'⟩ := s'.lift (congrArg Prod.snd py) (congrArg Prod.snd a)
      exact ⟨⟨(x,x'), Prod.ext px px'⟩, Subtype.ext (Prod.ext ex ex')⟩
    · rintro ⟨⟨x, px⟩, e⟩
      rw [← e]
      exact Subtype.ext (Prod.ext (s.zero (congrArg Prod.fst px)) (s'.zero (congrArg Prod.snd px)))
  · rintro ⟨z, pz⟩
    obtain ⟨y, py, ey⟩ := s.surj (congrArg Prod.fst pz)
    obtain ⟨y', py', ey'⟩ := s'.surj (congrArg Prod.snd pz)
    exact ⟨⟨(y,y'), Prod.ext py py'⟩, Subtype.ext (Prod.ext ey ey')⟩

variable (s : Short f g) (s' : Short f' g')
    (u : X ⟶d X') (v : Y ⟶d Y') (w : Z ⟶d Z')
    (h : ∀ x, v.f (f.f x) = f'.f (u.f x))
    (k : ∀ y, w.f (g.f y) = g'.f (v.f y))
include s s' h k

theorem compare_quasi_mid (hu : u.Quasi) (hw : w.Quasi) : v.Quasi := by
  simp only [Hom.quasi_iff] at *
  exact fun i ↦ (s.cones s' u v w h k).van_mid _ (hu i) (hw i)

theorem compare_quasi_left (hv : v.Quasi) (hw : w.Quasi) : u.Quasi := by
  simp only [Hom.quasi_iff] at *
  exact fun i ↦ (s.cones s' u v w h k).van_left _ (hw _) (hv i)

theorem compare_quasi_right (hu : u.Quasi) (hv : v.Quasi) : w.Quasi := by
  simp only [Hom.quasi_iff] at *
  exact fun i ↦ (s.cones s' u v w h k).van_right _ (hv i) (hu _)

end Short

namespace Hom

variable {X' Y' : DC R}

theorem coneMap_cone_van (f : X ⟶d Y) (f' : X' ⟶d Y')
    (u : X ⟶d X') (v : Y ⟶d Y') (h : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (i : ℤ) (hu : u.cone.Van (i+1)) (hv : v.cone.Van i) :
    (f.coneMap f' u v h).cone.Van i :=
  (f.cone_short.cones f'.cone_short v (f.coneMap f' u v h) (u.shift 1)
    (by simp) (fun _ ↦ rfl)).van_mid i hv ((u.cone_van_shift 1 i).mpr hu)

theorem coneMap_quasi (f : X ⟶d Y) (f' : X' ⟶d Y')
    (u : X ⟶d X') (v : Y ⟶d Y') (h : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (hu : u.Quasi) (hv : v.Quasi) :
    (f.coneMap f' u v h).Quasi := by
  rw [quasi_iff] at *
  exact fun i ↦ coneMap_cone_van f f' u v h i (hu _) (hv _)

theorem coneMap_bijective (f : X ⟶d Y) (f' : X' ⟶d Y')
    (u : X ⟶d X') (v : Y ⟶d Y') (h : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (hu : Bijective u.f) (hv : Bijective v.f) :
    Bijective (f.coneMap f' u v h).f :=
  hu.prodMap hv

theorem cone_van_congr (f : X ⟶d Y) (f' : X' ⟶d Y')
    (u : X ⟶d X') (v : Y ⟶d Y') (h : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (hu : u.Quasi) (hv : v.Quasi) (i : ℤ) :
    f.cone.Van i ↔ f'.cone.Van i :=
  (f.coneMap_quasi f' u v h hu hv).van i

theorem through_congr (f : X ⟶d Y) (f' : X' ⟶d Y')
    (u : X ⟶d X') (v : Y ⟶d Y') (h : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (hu : u.Quasi) (hv : v.Quasi) (i : ℤ) :
    f.Through i ↔ f'.Through i := by
  simp only [through_iff, cone_van_congr f f' u v h hu hv]

theorem quasi_congr (f : X ⟶d Y) (f' : X' ⟶d Y')
    (u : X ⟶d X') (v : Y ⟶d Y') (h : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (hu : u.Quasi) (hv : v.Quasi) :
    f.Quasi ↔ f'.Quasi := by
  simp only [quasi_iff, cone_van_congr f f' u v h hu hv]

end Hom

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
