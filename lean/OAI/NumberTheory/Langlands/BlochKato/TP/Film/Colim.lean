module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Film
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Directed colimits
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Film

variable {R : Type} [Ring R]

open DC

variable {D E : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
  [Preorder E] [IsDirectedOrder E] [Nonempty E]

variable (F : Film R D)

def transition (i j) (a : i ≤ j) : F.X i →ₗ[R] F.X j := (F.arr a).f

instance : DirectedSystem (fun i ↦ F.X i) (F.transition · · ·) where
  map_self _ x := F.arr_self _ x
  map_map _ _ _ a b x := F.arr_arr a b x

def colimOb : Ob R := Ob.of R (DirectLimit (fun i ↦ F.X i) F.transition)

def inOb (i) : F.X i →ₗ[R] F.colimOb := DirectLimit.Module.of R D _ F.transition i

theorem inOb_arr {i j} (a : i ≤ j) (x) :
    F.inOb j ((F.arr a).f x) = F.inOb i x :=
  DirectLimit.Module.of_f (f := F.transition) (hij := a) (x := x)

theorem exists_inOb (z : F.colimOb) : ∃ i x, F.inOb i x = z := by
  change DirectLimit _ F.transition at z
  induction z using DirectLimit.induction with
  | _ i x => exact ⟨i, x, rfl⟩

variable {A : Type} [AddCommGroup A] [Module R A]

def liftOb (v : ∀ i, F.X i →ₗ[R] A)
    (h : ∀ {i j} (a : i ≤ j) x, v j ((F.arr a).f x) = v i x) :
    F.colimOb →ₗ[R] A :=
  DirectLimit.Module.lift R D _ F.transition v (@h)

def colimD : F.colimOb →ₗ[R] F.colimOb :=
  F.liftOb (fun i ↦ (F.inOb i).comp (F.X i).d) (by simp [inOb_arr])

def colimP (n : ℤ) : F.colimOb →ₗ[R] F.colimOb :=
  F.liftOb (fun i ↦ (F.inOb i).comp ((F.X i).p n)) (by simp [inOb_arr])

theorem colimD_inOb (i) (x) : F.colimD (F.inOb i x) = F.inOb i ((F.X i).d x) := rfl

theorem colimP_inOb (n) (i) (x) : F.colimP n (F.inOb i x) = F.inOb i ((F.X i).p n x) := rfl

/-- Directed colimit complex. -/
def colim : DC R := ⟨F.colimOb, {
  d := F.colimD
  p := F.colimP
  dd z := by
    obtain ⟨i, x, rfl⟩ := F.exists_inOb z
    simp [colimD_inOb]
  pp n m z := by
    obtain ⟨i, x, rfl⟩ := F.exists_inOb z
    rw [colimP_inOb, colimP_inOb, colimP_inOb, pp]
    split <;> simp
  dp n z := by
    obtain ⟨i, x, rfl⟩ := F.exists_inOb z
    simp [colimP_inOb, colimD_inOb, dp]
}⟩

def ι (i) : F.X i ⟶d F.colim :=
  ⟨F.inOb i, F.colimD_inOb i, fun n ↦ F.colimP_inOb n i⟩

@[simp] theorem ι_arr {i j} (a : i ≤ j) (x) :
    (F.ι j).f ((F.arr a).f x) = (F.ι i).f x :=
  F.inOb_arr a x

theorem ι_arr_comp {i j} (a : i ≤ j) :
    (F.ι j).comp (F.arr a) = F.ι i :=
  DC.Hom.ext_apply (F.ι_arr a)

@[simp] theorem ι_arr_H {i j} (a : i ≤ j) (n) (x) :
    (F.ι j).H n ((F.arr a).H n x) = (F.ι i).H n x := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, ι_arr_comp]

theorem exists_ι (z : F.colim) : ∃ i x, (F.ι i).f x = z := F.exists_inOb z

theorem exists_ι_ge (i : D) (z : F.colim) : ∃ j, i ≤ j ∧ ∃ x, (F.ι j).f x = z := by
  obtain ⟨k, x, rfl⟩ := F.exists_ι z
  obtain ⟨j, a, b⟩ := exists_ge_ge i k
  exact ⟨j, a, _, F.ι_arr b x⟩

theorem ι_eq_ι (i j) (x y) :
    (F.ι i).f x = (F.ι j).f y ↔
      ∃ (k : D) (a : i ≤ k) (b : j ≤ k), (F.arr a).f x = (F.arr b).f y := by
  constructor
  · intro h
    obtain ⟨k, a, b, e⟩ := Quotient.exact h
    exact ⟨k, a, b, e⟩
  · rintro ⟨k, a, b, e⟩
    rw [← F.ι_arr a, e, F.ι_arr]

theorem ι_eq_zero (i) (x) :
    (F.ι i).f x = 0 ↔ ∃ (j : D) (a : i ≤ j), (F.arr a).f x = 0 := by
  rw [← map_zero (F.ι i).f, ι_eq_ι]
  simp

theorem exists_ι_H (n) (z : F.colim.H n) : ∃ i x, (F.ι i).H n x = z := by
  obtain ⟨x, -, dx, rfl⟩ := F.colim.exists_cls z
  obtain ⟨i, y, rfl⟩ := F.exists_ι x
  rw [DC.Hom.d_f, ι_eq_zero] at dx
  obtain ⟨j, a, e⟩ := dx
  refine ⟨j, (F.X j).cls n ((F.arr a).f y), ?_⟩
  rw [DC.Hom.H_cls _ _ (by rw [DC.Hom.d_f, e]), ι_arr]

theorem ι_H_eq_zero (n) (i) (x) :
    (F.ι i).H n x = 0 ↔ ∃ (j : D) (a : i ≤ j), (F.arr a).H n x = 0 := by
  constructor
  · obtain ⟨x, px, dx, rfl⟩ := (F.X i).exists_cls x
    rw [(F.ι i).H_cls n dx, F.colim.cls_eq_zero ((F.ι i).homog px) ((F.ι i).cycle dx)]
    rintro ⟨w, hw⟩
    obtain ⟨j, y, rfl⟩ := F.exists_ι w
    rw [DC.Hom.d_f, ι_eq_ι] at hw
    obtain ⟨k, b, a, e⟩ := hw
    refine ⟨k, a, ?_⟩
    rw [(F.arr a).H_cls n dx, ← e, ← DC.Hom.d_f, cls_d]
  · rintro ⟨j, a, e⟩
    rw [← F.ι_arr_H a, e, map_zero]

theorem exists_ι_H_ge (n) (i : D) (z : F.colim.H n) :
    ∃ j, i ≤ j ∧ ∃ x, (F.ι j).H n x = z := by
  obtain ⟨k, x, rfl⟩ := F.exists_ι_H n z
  obtain ⟨j, a, b⟩ := exists_ge_ge i k
  exact ⟨j, a, _, F.ι_arr_H b n x⟩

theorem ι_H_eq (n) (i j) (x y) :
    (F.ι i).H n x = (F.ι j).H n y ↔
      ∃ (k : D) (a : i ≤ k) (b : j ≤ k), (F.arr a).H n x = (F.arr b).H n y := by
  constructor
  · obtain ⟨k, a, b⟩ := exists_ge_ge i j
    rw [← F.ι_arr_H a, ← F.ι_arr_H b, ← sub_eq_zero, ← map_sub, ι_H_eq_zero]
    rintro ⟨l, c, e⟩
    rw [map_sub, sub_eq_zero, arr_arr_H, arr_arr_H] at e
    exact ⟨l, _, _, e⟩
  · rintro ⟨k, a, b, e⟩
    rw [← F.ι_arr_H a, e, ι_arr_H]

def hArr (n : ℤ) (i j : D) (a : i ≤ j) := (F.arr a).H n

instance (n) : DirectedSystem (fun i ↦ (F.X i).H n) (F.hArr n · · ·) where
  map_self _ x := F.arr_self_H _ n x
  map_map _ _ _ a b x := F.arr_arr_H a b n x

def hEquiv (n) :
    DirectLimit (fun i ↦ (F.X i).H n) (F.hArr n) ≃ₗ[R] F.colim.H n :=
  LinearEquiv.ofBijective (DirectLimit.Module.lift R D _ (F.hArr n)
      (fun i ↦ (F.ι i).H n) (fun _ _ a ↦ F.ι_arr_H a n)) <| by
    constructor
    · intro x y
      induction x using DirectLimit.induction with
      | _ i x =>
        induction y using DirectLimit.induction with
        | _ j y =>
          intro e
          obtain ⟨k, a, b, h⟩ := (F.ι_H_eq n i j x y).mp e
          exact Quotient.sound ⟨k, a, b, h⟩
    · intro z
      obtain ⟨i, x, rfl⟩ := F.exists_ι_H n z
      exact ⟨⟦⟨i, x⟩⟧, rfl⟩

def descH (n) (v : ∀ i, (F.X i).H n →ₗ[R] A)
    (h : ∀ {i j} (a : i ≤ j) x, v j ((F.arr a).H n x) = v i x) :
    F.colim.H n →ₗ[R] A :=
  (DirectLimit.Module.lift R D _ (F.hArr n) v (@h)).comp (F.hEquiv n).symm.toLinearMap

@[simp] theorem descH_ι (n) (v : ∀ i, (F.X i).H n →ₗ[R] A)
    (h : ∀ {i j} (a : i ≤ j) x, v j ((F.arr a).H n x) = v i x) (i) (x) :
    F.descH n v (@h) ((F.ι i).H n x) = v i x := by
  rw [show (F.ι i).H n x = F.hEquiv n ⟦⟨i, x⟩⟧ from rfl, descH, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

def descF (v : ∀ i, F.X i →ₗ[R] A)
    (h : ∀ {i j} (a : i ≤ j) x, v j ((F.arr a).f x) = v i x) :
    F.colim →ₗ[R] A := F.liftOb v h

@[simp] theorem descF_ι (v : ∀ i, F.X i →ₗ[R] A)
    (h : ∀ {i j} (a : i ≤ j) x, v j ((F.arr a).f x) = v i x) (i) (x) :
    F.descF v (@h) ((F.ι i).f x) = v i x := rfl

variable {Y : DC R}

def desc (v : ∀ i, F.X i ⟶d Y)
    (h : ∀ {i j} (a : i ≤ j) x, (v j).f ((F.arr a).f x) = (v i).f x) :
    F.colim ⟶d Y where
  f := F.descF (fun i ↦ (v i).f) h
  d_f z := by obtain ⟨i, x, rfl⟩ := F.exists_ι z; simp
  p_f n z := by obtain ⟨i, x, rfl⟩ := F.exists_ι z; simp

@[simp] theorem desc_ι (v : ∀ i, F.X i ⟶d Y)
    (h : ∀ {i j} (a : i ≤ j) x, (v j).f ((F.arr a).f x) = (v i).f x) (i) (x) :
    (F.desc v (@h)).f ((F.ι i).f x) = (v i).f x := rfl

@[simp] theorem desc_ι_H (v : ∀ i, F.X i ⟶d Y)
    (h : ∀ {i j} (a : i ≤ j) x, (v j).f ((F.arr a).f x) = (v i).f x) (i) (n) (x) :
    (F.desc v (@h)).H n ((F.ι i).H n x) = (v i).H n x := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H]
  rfl

/-- Map of colimits along reindexing. -/
def colimPre (g : E → D) (hg : Monotone g) :
    (F.pre g (@hg)).colim ⟶d F.colim :=
  (F.pre g hg).desc (fun i ↦ F.ι (g i)) (fun a ↦ F.ι_arr (hg a))

@[simp] theorem colimPre_ι (g : E → D) (hg : Monotone g) (i) (x) :
    (F.colimPre g (@hg)).f (((F.pre g (@hg)).ι i).f x) = (F.ι (g i)).f x := rfl

@[simp] theorem colimPre_ι_H (g : E → D) (hg : Monotone g) (i) (n) (x) :
    (F.colimPre g (@hg)).H n (((F.pre g (@hg)).ι i).H n x) = (F.ι (g i)).H n x := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H]
  rfl

theorem colimPre_bijective (g : E → D) (hg : Monotone g)
    (h : ∀ i : D, ∃ j, i ≤ g j) :
    Bijective (F.colimPre g (@hg)).f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨i, x, rfl⟩ := (F.pre g hg).exists_ι z
    rw [colimPre_ι, ι_eq_zero, ι_eq_zero]
    rintro ⟨j, a, e⟩
    obtain ⟨k, b⟩ := h j
    obtain ⟨l, c, d⟩ := exists_ge_ge i k
    refine ⟨l, c, ?_⟩
    change (F.arr (a.trans (b.trans (hg d)))).f x = _
    rw [← F.arr_arr a (b.trans (hg d)), e, map_zero]
  · intro z
    obtain ⟨i, x, rfl⟩ := F.exists_ι z
    obtain ⟨j, a⟩ := h i
    exact ⟨((F.pre g hg).ι j).f ((F.arr a).f x), F.ι_arr a x⟩

variable {F} {G H : Film R D}

def Hom.colimMap (f : F ⟶f G) : F.colim ⟶d G.colim :=
  F.desc (fun i ↦ (G.ι i).comp (f.app i)) (by simp [← f.naturality])

@[simp] theorem Hom.colimMap_ι (f : F ⟶f G) (i) (x) :
    f.colimMap.f ((F.ι i).f x) = (G.ι i).f ((f.app i).f x) := rfl

@[simp] theorem Hom.colimMap_ι_H (f : F ⟶f G) (i) (n) (x) :
    f.colimMap.H n ((F.ι i).H n x) = (G.ι i).H n ((f.app i).H n x) := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, ← LinearMap.comp_apply, ← DC.Hom.comp_H]
  rfl

@[simp] theorem colimMap_id (F : Film R D) : F.id.colimMap = F.colim.id := by
  ext z
  obtain ⟨i, x, rfl⟩ := F.exists_ι z
  rfl

@[simp] theorem Hom.colimMap_comp (g : G ⟶f H) (f : F ⟶f G) :
    (g.comp f).colimMap = g.colimMap.comp f.colimMap := by
  ext z
  obtain ⟨i, x, rfl⟩ := F.exists_ι z
  rfl

@[simp] theorem Hom.colimMap_zero : (0 : F ⟶f G).colimMap = 0 := by
  ext z
  obtain ⟨i, x, rfl⟩ := F.exists_ι z
  simp

theorem Hom.colimMap_quasi (f : F ⟶f G) (h : ∀ i, (f.app i).Quasi) :
    f.colimMap.Quasi := by
  intro n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨i, x, rfl⟩ := F.exists_ι_H n z
    rw [colimMap_ι_H, ι_H_eq_zero, ι_H_eq_zero]
    rintro ⟨j, a, e⟩
    exact ⟨j, a, (h j n).1 (by rw [map_zero, ← f.naturality_H, e])⟩
  · intro z
    obtain ⟨i, x, rfl⟩ := G.exists_ι_H n z
    obtain ⟨y, rfl⟩ := (h i n).2 x
    exact ⟨_, f.colimMap_ι_H i n y⟩

theorem colimMap_ses (f : F ⟶f G) (g : G ⟶f H)
    (h : ∀ i, SES (f.app i).f (g.app i).f) :
    SES f.colimMap.f g.colimMap.f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨i, x, rfl⟩ := F.exists_ι z
    rw [Hom.colimMap_ι, ι_eq_zero, ι_eq_zero]
    rintro ⟨j, a, e⟩
    exact ⟨j, a, (h j).inj (by rw [map_zero, ← f.naturality, e])⟩
  · intro z
    constructor
    · obtain ⟨i, y, rfl⟩ := G.exists_ι z
      rw [Hom.colimMap_ι, ι_eq_zero]
      rintro ⟨j, a, e⟩
      rw [g.naturality] at e
      obtain ⟨x, hx⟩ := ((h j).ex _).mp e
      exact ⟨(F.ι j).f x, by rw [Hom.colimMap_ι, hx, ι_arr]⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨i, x, rfl⟩ := F.exists_ι z
      simp [(h i).zero]
  · intro z
    obtain ⟨i, x, rfl⟩ := H.exists_ι z
    obtain ⟨y, rfl⟩ := (h i).surj x
    exact ⟨_, g.colimMap_ι i y⟩

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP
