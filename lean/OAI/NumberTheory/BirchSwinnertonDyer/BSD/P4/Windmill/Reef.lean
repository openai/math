module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.KernelQI


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

universe v u

open _root_.CategoryTheory CategoryTheory Category Preadditive Limits
open Weft P5.Delta

variable {C : Type*} [Category* C] [Preadditive C]
variable {X Y : ℤ → C}

/-- Contraction on the kernel of a split quotient. `d` is the basic
differential, `h` the reverse pairing. -/
structure Reef (D : Ink X) (ρ : ∀ i, Retract (Y i) (X i)) where
  d (i : ℤ) : X i ⟶ X (i+1)
  h (i : ℤ) : X (i+1) ⟶ X i
  contract (i) : h i ≫ d i + d (i+1) ≫ h (i+1) = 𝟙 _
  down (i) : (𝟙 _ - (ρ i).r ≫ (ρ i).i) ≫ d i ≫ (ρ (i+1)).r = 0
  back (i) : (𝟙 _ - (ρ (i+1)).r ≫ (ρ (i+1)).i) ≫ h i ≫ (ρ i).r = 0
  plain (i) : (𝟙 _ - (ρ i).r ≫ (ρ i).i) ≫ (D.d₀ i - d i) = 0
  tilt (i) : (𝟙 _ - (ρ i).r ≫ (ρ i).i) ≫ D.d₁ i = 0

namespace Reef

variable {ρ : ∀ i, Retract (Y i) (X i)}

section
variable {D : Ink X} (c : Reef D ρ)

private lemma restrict (i) (f : X i ⟶ X (i+1))
    (w : (𝟙 _ - (ρ i).r ≫ (ρ i).i) ≫ f ≫ (ρ (i+1)).r = 0) :
    (ρ i).r ≫ (ρ i).i ≫ f ≫ (ρ (i+1)).r = f ≫ (ρ (i+1)).r := by
  rw [sub_comp, id_comp, assoc, sub_eq_zero] at w
  exact w.symm

include c in
@[reassoc] lemma plain_r (i) :
    (ρ i).r ≫ (ρ i).i ≫ D.d₀ i ≫ (ρ (i+1)).r = D.d₀ i ≫ (ρ (i+1)).r := by
  have w := c.plain i
  rw [comp_sub, sub_eq_zero] at w
  exact restrict _ _ (by rw [← assoc, w, assoc, c.down])

include c in
@[reassoc] lemma tilt_r (i) :
    (ρ i).r ≫ (ρ i).i ≫ D.d₁ i ≫ (ρ (i+1)).r = D.d₁ i ≫ (ρ (i+1)).r :=
  restrict _ _ (by rw [← assoc, c.tilt, zero_comp])

/-- Descended ink. -/
def ink : Ink Y where
  d₀ i := (ρ i).i ≫ D.d₀ i ≫ (ρ (i+1)).r
  d₁ i := (ρ i).i ≫ D.d₁ i ≫ (ρ (i+1)).r
  sq₀ i := by rw [assoc, assoc, c.plain_r, ← assoc (D.d₀ _), D.sq₀, zero_comp, comp_zero]
  sq₁ i := by rw [assoc, assoc, c.tilt_r, ← assoc (D.d₁ _), D.sq₁, zero_comp, comp_zero]
  cross i := by
    simp only [assoc]
    rw [c.plain_r, c.tilt_r, ← comp_add, ← assoc (D.d₀ _), ← assoc (D.d₁ _),
      ← add_comp, D.cross, zero_comp, comp_zero]

@[reassoc] lemma ink₀ (i) : (ρ i).r ≫ c.ink.d₀ i = D.d₀ i ≫ (ρ (i+1)).r := c.plain_r i

@[reassoc] lemma ink₁ (i) : (ρ i).r ≫ c.ink.d₁ i = D.d₁ i ≫ (ρ (i+1)).r := c.tilt_r i

end

variable {A B : C} {a b : A ⟶ B} {G : Glide X a b}

/-- Descended glide, composing both components with projection to the shorter terms. -/
def glide (c : Reef G.toInk ρ) : Glide Y a b where
  toInk := c.ink
  f := G.f ≫ (ρ 1).r
  g := G.g ≫ (ρ 2).r
  comm₀ := by rw [assoc, ink₀, ← assoc, G.comm₀, assoc]; rfl
  comm₁ := by rw [assoc, ink₁, ← assoc, G.comm₁, assoc]; rfl
  cycle₀ := by rw [assoc, ink₀, ← assoc, G.cycle₀, zero_comp]
  cycle₁ := by rw [assoc, ink₁, ← assoc, G.cycle₁, zero_comp]

section
variable {E : Type u} [Category.{v} E] [Abelian E]
open _root_.HomologicalComplex HomologicalComplex

private lemma qi {L M : CochainComplex E ℤ} (f : L ⟶ M) (e : ∀ i, Epi (f.f i))
    (h : ∀ (i) {U : E} (x : U ⟶ L.X (i+1)), x ≫ f.f (i+1) = 0 →
      x ≫ L.d (i+1) (i+1+1) = 0 → ∃ y, y ≫ f.f i = 0 ∧ y ≫ L.d i (i+1) = x) : QuasiIso f := by
  let S := ShortComplex.mk _ _ (kernel.condition f)
  have s : S.ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f))
      (inferInstanceAs (Mono (kernel.ι f))) (epi_of_epi_f f e)
  refine s.quasiIso_g_of_acyclic (fun j => ?_)
  obtain ⟨i,rfl⟩ : ∃ i, i+1 = j := ⟨j-1,by omega⟩
  rw [exactAt_iff' _ i _ (i+1+1) (by simp) (by simp),
    ShortComplex.exact_iff_exact_up_to_refinements]
  intro U x hx
  change U ⟶ S.X₁.X (i+1) at x
  change x ≫ S.X₁.d _ (i+1+1) = 0 at hx
  let T i := S.map (eval E _ i)
  have t (i) : (T i).ShortExact := s.map_of_exact _
  have : ∀ i, Mono (T i).f := fun i => (t i).mono_f
  obtain ⟨y,hy,eq⟩ := h i (x ≫ S.f.f (i+1)) (by
    rw [assoc, show S.f.f (i+1) ≫ f.f _ = 0 from (T _).zero, comp_zero]) (by
    change _ ≫ S.X₂.d _ _ = _
    rw [assoc, S.f.comm, ← assoc, hx, zero_comp])
  obtain ⟨a,ha⟩ : ∃ a, a ≫ S.f.f i = y := ⟨_,(t i).exact.lift_f y hy⟩
  refine ⟨U,𝟙 _,inferInstance,a,?_⟩
  have : Mono (S.f.f (i+1)) := (t _).mono_f
  change _ = _ ≫ S.X₁.d i _
  rw [id_comp, ← cancel_mono (S.f.f (i+1)), assoc, ← S.f.comm, ← assoc, ha]
  exact eq.symm

variable {D : Ink X} (c : Reef D ρ)
variable (F : C ⥤ E) [F.Additive] (z : F ⟶ F)

private def projection : D.complex F z ⟶ c.ink.complex F z where
  f i := F.map (ρ i).r
  comm' := by
    rintro i _ rfl
    rw [Ink.complex_d, Ink.complex_d, Ink.step, Ink.step, comp_add,
      ← F.map_comp, ← F.map_comp_assoc, ink₀, ink₁, F.map_comp, F.map_comp,
      assoc, z.naturality, add_comp, assoc]

omit [F.Additive] in
private lemma onKernel {i} {U : E} {x : U ⟶ F.obj (X i)}
    (hx : x ≫ F.map (ρ i).r = 0) {Z : C} {f : X i ⟶ Z}
    (w : (𝟙 _ - (ρ i).r ≫ (ρ i).i) ≫ f = 0) : x ≫ F.map f = 0 := by
  rw [sub_comp, id_comp, sub_eq_zero] at w
  rw [w, assoc, F.map_comp, ← assoc, hx, zero_comp]

private lemma see {i} {U : E} {x : U ⟶ F.obj (X i)}
    (hx : x ≫ F.map (ρ i).r = 0) :
    x ≫ (D.complex F z).d i (i+1) = x ≫ F.map (c.d i) := by
  have w := onKernel F hx (c.plain i)
  rw [F.map_sub, comp_sub, sub_eq_zero] at w
  rw [Ink.complex_d, Ink.step, comp_add, w, ← assoc, onKernel F hx (c.tilt i),
    zero_comp, add_zero]

private lemma quasi : QuasiIso (c.projection F z) := by
  refine qi _ (fun i => inferInstanceAs (Epi ((ρ i).map F).r)) ?_
  intro i U x
  change U ⟶ F.obj (X (i+1)) at x
  intro hx cycle
  change x ≫ F.map (ρ _).r = 0 at hx
  rw [c.see F z hx] at cycle
  have s : (x ≫ F.map (c.h i)) ≫ F.map (ρ _).r = 0 := by
    rw [assoc, ← F.map_comp]
    exact onKernel F hx (c.back i)
  refine ⟨_,s,?_⟩
  rw [c.see F z s]

  have w := congrArg (fun a => x ≫ F.map a) (c.contract i)
  rw [F.map_add, F.map_comp, F.map_comp, F.map_id, comp_id, comp_add,
    ← assoc, ← assoc, cycle, zero_comp, add_zero] at w
  exact w

end

/-- Quotient still has the universal flow property. -/
theorem flows (c : Reef G.toInk ρ) (h : Glide.Flows.{v,u} G) :
    Glide.Flows.{v,u} c.glide := by
  intro E _ _ F _ z
  have e : c.glide.arrow F z = G.arrow F z ≫ c.projection F z :=
    Model.ext (F.map_comp G.f _) (F.map_comp G.g _)
  rw [e]
  have := c.quasi F z
  have := h F z
  change QuasiIso (G.arrow F z ≫ c.projection F z)
  infer_instance

end Reef

variable {D : Type*} [Category* D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {A B : C} {a b : A ⟶ B} (G : Glide X a b)
variable {s : F.obj A ⟶ F.obj B} (hs : s = F.map a)

/-- Realize a glide with an additive functor. May specify the first
model coefficient (typically identity). -/
def paint (hs : s = F.map a) : Glide (fun i => F.obj (X i)) s (F.map b) where
  d₀ i := F.map (G.d₀ i)
  d₁ i := F.map (G.d₁ i)
  sq₀ i := by rw [← F.map_comp, G.sq₀, F.map_zero]
  sq₁ i := by rw [← F.map_comp, G.sq₁, F.map_zero]
  cross i := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, G.cross, F.map_zero]
  f := F.map G.f
  g := F.map G.g
  comm₀ := by rw [← F.map_comp, G.comm₀, F.map_comp, hs]
  comm₁ := by rw [← F.map_comp, G.comm₁, F.map_comp]
  cycle₀ := by rw [← F.map_comp, G.cycle₀, F.map_zero]
  cycle₁ := by rw [← F.map_comp, G.cycle₁, F.map_zero]

theorem flows_paint (h : Glide.Flows.{v,u} G) :
    Glide.Flows.{v,u} (paint F G hs) := by
  subst s
  intro E _ _ T _ z
  exact h (F ⋙ T) (Functor.whiskerLeft F z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill
