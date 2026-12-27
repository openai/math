module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CyclTwo

/-!
# Arithmetic pipes

A pipe is a rational linear map defined on a subspace. Its graph must be
stable under monodromy and, after extending scalars to ℚ₂, under the
Galois operators near the identity. A surjective map from this subspace
presents the target as a subquotient of the source.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter
open scoped TensorProduct Topology

/-- A rational space decorated with a monodromy operator
and a Galois action. Here we only care about the latter near
the identity and do not impose group axioms.
-/
@[ext] structure Leaf (V : Type) [AddCommGroup V] [Module ℚ V] where
  mono : End ℚ V
  gal : GalAbs ℚ → End ℚ_[2] (ℚ_[2] ⊗[ℚ] V)

variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module ℚ V] [Module ℚ W] [Module ℚ U]

namespace Leaf

/-- Twist by the cyclotomic character. -/
def twist (X : Leaf V) (b : ℤ) : Leaf V where
  mono := X.mono
  gal g := cycl₂ g ^ b • X.gal g

/-- Tate leaf of exponent `b`. -/
def tate (b : ℤ) : Leaf ℚ where
  mono := 1
  gal g := cycl₂ g ^ b • 1

lemma twist_zero (X : Leaf V) : X.twist 0 = X := by simp [twist]

lemma twist_twist (X : Leaf V) (a b : ℤ) :
    (X.twist a).twist b = X.twist (a + b) := by
  rw [add_comm]
  simp [twist, zpow_add₀ (cycl₂_ne_zero _), mul_smul]

lemma twist_tate (a b : ℤ) :
    (tate a).twist b = tate (a + b) := by
  rw [add_comm]
  simp [twist, tate, zpow_add₀ (cycl₂_ne_zero _), mul_smul]

/-- Compatibility with arithmetic. For injective maps one can
build a reverse pipe. -/
structure Hom (X : Leaf V) (Y : Leaf W) (f : V →ₗ[ℚ] W) : Prop where
  mono : ∀ x, f (X.mono x) = Y.mono (f x)
  gal : ∀ᶠ g in 𝓝 1, ∀ x,
    f.baseChange ℚ_[2] (X.gal g x) = Y.gal g (f.baseChange ℚ_[2] x)

end Leaf

/-- Arithmetic subquotient map; action outside `dom` is don't-care. -/
structure Pipe (X : Leaf V) (Y : Leaf W) where
  dom : Submodule ℚ V
  send : V →ₗ[ℚ] W
  mono : ∀ x ∈ dom, X.mono x ∈ dom ∧ send (X.mono x) = Y.mono (send x)
  gal : ∀ᶠ g in 𝓝 1, ∀ x ∈ dom.baseChange ℚ_[2],
    X.gal g x ∈ dom.baseChange ℚ_[2] ∧
      send.baseChange ℚ_[2] (X.gal g x) = Y.gal g (send.baseChange ℚ_[2] x)

variable {X : Leaf V} {Y : Leaf W} {Z : Leaf U}

namespace Pipe

/-- How a complex flag term maps through the pipe. -/
def hits (p : Pipe X Y) (S : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    Submodule ℂ (ℂ ⊗[ℚ] W) :=
  (S ⊓ p.dom.baseChange ℂ).map (p.send.baseChange ℂ)

lemma mem_hits (p : Pipe X Y) {S : Submodule ℂ (ℂ ⊗[ℚ] V)} {y : ℂ ⊗[ℚ] W} :
    y ∈ p.hits S ↔ ∃ x ∈ S, x ∈ p.dom.baseChange ℂ ∧ p.send.baseChange ℂ x = y := by
  simp only [hits, Submodule.mem_map, Submodule.mem_inf, and_assoc]

lemma hits_bot (p : Pipe X Y) : p.hits ⊥ = ⊥ := by simp [hits]

lemma hits_mono (p : Pipe X Y) : Monotone p.hits :=
  fun _ _ h ↦ Submodule.map_mono (inf_le_inf_right _ h)

/-- Pipe surjectivity. -/
def Full (p : Pipe X Y) : Prop := p.dom.map p.send = ⊤

lemma full_iff (p : Pipe X Y) : p.Full ↔ p.hits ⊤ = ⊤ := by
  rw [hits, top_inf_eq, ← BC.bc_map, ← Submodule.baseChange_top,
    (BC.bc_injective ℂ).eq_iff]
  rfl

lemma full_of_hits (p : Pipe X Y) {S} (h : p.hits S = ⊤) : p.Full :=
  p.full_iff.mpr (top_unique <| h.ge.trans (p.hits_mono le_top))

/-- Composite, left to right. -/
def thenPipe (p : Pipe X Y) (q : Pipe Y Z) : Pipe X Z where
  dom := p.dom ⊓ q.dom.comap p.send
  send := q.send ∘ₗ p.send
  mono := by
    rintro x ⟨hx, hy⟩
    obtain ⟨hx', hpx⟩ := p.mono x hx
    obtain ⟨hy', hqy⟩ := q.mono _ hy
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.comp_apply, hpx]
    exact ⟨⟨hx', hy'⟩, hqy⟩
  gal := by
    simp only [BC.bc_inf, BC.bc_comap, Submodule.mem_inf, Submodule.mem_comap,
      LinearMap.baseChange_comp, LinearMap.comp_apply]
    filter_upwards [p.gal,q.gal] with g hp hq
    rintro x ⟨hx, hy⟩
    obtain ⟨hx', hpx⟩ := hp x hx
    obtain ⟨hy', hqy⟩ := hq _ hy
    rw [hpx]
    exact ⟨⟨hx', hy'⟩, hqy⟩

lemma hits_thenPipe (p : Pipe X Y) (q : Pipe Y Z) (S) :
    (p.thenPipe q).hits S = q.hits (p.hits S) := by
  ext
  simp only [mem_hits, thenPipe, BC.bc_inf, BC.bc_comap,
    Submodule.mem_inf, Submodule.mem_comap, LinearMap.baseChange_comp, LinearMap.comp_apply]
  constructor
  · rintro ⟨x, hx, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, ⟨x, hx, h1, rfl⟩, h2, rfl⟩
  · rintro ⟨_, ⟨x, hx, h1, rfl⟩, h2, rfl⟩
    exact ⟨x, hx, ⟨h1, h2⟩, rfl⟩

lemma Full.thenPipe {p : Pipe X Y} {q : Pipe Y Z} (hp : p.Full) (hq : q.Full) :
    (p.thenPipe q).Full := by
  rw [full_iff, hits_thenPipe, p.full_iff.mp hp, q.full_iff.mp hq]

/-- Simultaneous twist. -/
def twist (p : Pipe X Y) (b : ℤ) : Pipe (X.twist b) (Y.twist b) where
  dom := p.dom
  send := p.send
  mono := p.mono
  gal := by
    filter_upwards [p.gal] with g h x hx
    obtain ⟨h1, h2⟩ := h x hx
    simp only [Leaf.twist, LinearMap.smul_apply, map_smul, h2]
    exact ⟨Submodule.smul_mem _ _ h1, trivial⟩

lemma hits_twist (p : Pipe X Y) (b : ℤ) (S) :
    (p.twist b).hits S = p.hits S := rfl

def cast {X' : Leaf V} {Y' : Leaf W} (p : Pipe X Y) (hx : X = X') (hy : Y = Y') :
    Pipe X' Y' where
  dom := p.dom
  send := p.send
  mono := by subst_vars; exact p.mono
  gal := by subst_vars; exact p.gal

lemma hits_cast {X' : Leaf V} {Y' : Leaf W} (p : Pipe X Y) (hx : X = X') (hy : Y = Y') (S) :
    (p.cast hx hy).hits S = p.hits S := rfl

end Pipe

namespace Leaf.Hom
variable {f : V →ₗ[ℚ] W}

lemma id (X : Leaf V) : X.Hom X LinearMap.id where
  mono _ := rfl
  gal := by rw [LinearMap.baseChange_id]; exact .of_forall fun _ _ ↦ rfl

lemma comp (h : X.Hom Y f) {g : W →ₗ[ℚ] U} (k : Y.Hom Z g) :
    X.Hom Z (g ∘ₗ f) where
  mono x := by simp only [LinearMap.comp_apply, h.mono, k.mono]
  gal := by
    filter_upwards [h.gal, k.gal] with _ h1 h2 x
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply, h1, h2]

lemma twist (h : X.Hom Y f) (b : ℤ) : (X.twist b).Hom (Y.twist b) f where
  mono := h.mono
  gal := by
    filter_upwards [h.gal] with g hg x
    simp only [Leaf.twist, LinearMap.smul_apply, map_smul, hg]

/-- Covariant pipe. -/
def pipe (h : X.Hom Y f) : Pipe X Y where
  dom := ⊤
  send := f
  mono x _ := ⟨trivial, h.mono x⟩
  gal := by
    rw [Submodule.baseChange_top]
    filter_upwards [h.gal] with _ hg x _
    exact ⟨trivial, hg x⟩

lemma hits_pipe (h : X.Hom Y f) (S) :
    h.pipe.hits S = S.map (f.baseChange ℂ) := by simp [Pipe.hits, pipe]

lemma pipe_full (h : X.Hom Y f) (hf : Function.Surjective f) : h.pipe.Full := by
  simpa [pipe, Pipe.Full, ← LinearMap.range_eq_map] using LinearMap.range_eq_top.mpr hf

private def left (hf : Function.Injective f) : W →ₗ[ℚ] V :=
  (f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)).choose

private lemma left_spec (hf : Function.Injective f) : left hf ∘ₗ f = LinearMap.id :=
  (f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)).choose_spec

private lemma bc_left {K : Type} [Field K] [Algebra ℚ K]
    (hf : Function.Injective f) (x : K ⊗[ℚ] V) :
    (left hf).baseChange K (f.baseChange K x) = x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    left_spec, LinearMap.baseChange_id]
  rfl

/-- Contravariant pipe for an injection. -/
@[no_expose] def reverse (h : X.Hom Y f) (hf : Function.Injective f) : Pipe Y X where
  dom := f.range
  send := left hf
  mono := by
    have e (x : V) : left hf (f x) = x := LinearMap.congr_fun (left_spec hf) x
    rintro _ ⟨x,rfl⟩
    rw [← h.mono, e, e]
    exact ⟨⟨_, rfl⟩, rfl⟩
  gal := by
    rw [BC.bc_range]
    filter_upwards [h.gal] with g hg
    rintro _ ⟨x,rfl⟩
    rw [← hg, bc_left, bc_left]
    exact ⟨⟨_, rfl⟩, rfl⟩

lemma hits_reverse (h : X.Hom Y f) (hf : Function.Injective f) (S) :
    (h.reverse hf).hits S = S.comap (f.baseChange ℂ) := by
  ext y
  simp only [Pipe.mem_hits, reverse, BC.bc_range, Submodule.mem_comap]
  constructor
  · rintro ⟨_, hx, ⟨x, rfl⟩, rfl⟩
    rwa [bc_left]
  · exact fun hy ↦ ⟨_, hy, ⟨_, rfl⟩, bc_left hf y⟩

lemma reverse_full (h : X.Hom Y f) (hf : Function.Injective f) :
    (h.reverse hf).Full := by rw [Pipe.full_iff, hits_reverse]; rfl

end Leaf.Hom

namespace Pipe

/-- With the given input flag, this pipe has all output at one index. -/
def Edge (p : Pipe X Y) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (i : ℤ) : Prop :=
  p.hits (F i) = ⊤ ∧ p.hits (F (i+1)) = ⊥

lemma Edge.full {p : Pipe X Y} {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} {i : ℤ}
    (h : p.Edge F i) : p.Full := p.full_of_hits h.1

lemma line_top_or_bot (S : Submodule ℂ (ℂ ⊗[ℚ] ℚ)) : S = ⊤ ∨ S = ⊥ := by
  by_cases h : S = ⊥
  · exact .inr h
  left; apply top_unique
  intro y _
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let f := BC.line ℚ ℂ
  have hy : y = (f y / f x) • x := by
    apply f.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (by simpa using hx0)]
  exact hy ▸ S.smul_mem _ hx

lemma exists_edge {Y : Leaf ℚ} (p : Pipe X Y)
    {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} {a b : ℤ} (hab : a ≤ b)
    (ha : p.hits (F a) = ⊤) (hb : p.hits (F (b+1)) = ⊥) :
    ∃ i ∈ Set.Icc a b, p.Edge F i := by
  obtain ⟨i,⟨hi,e⟩,h⟩ := Int.exists_greatest_of_bdd (P := fun i ↦ i ≤ b ∧ p.hits (F i) = ⊤)
    ⟨b, fun _ hi ↦ hi.1⟩ ⟨a,hab,ha⟩
  refine ⟨i, ⟨h _ ⟨hab,ha⟩, hi⟩, e, ?_⟩
  rcases hi.eq_or_lt with rfl | hi'
  · exact hb
  rcases line_top_or_bot (p.hits (F (i+1))) with h'|h'
  · exact False.elim (by have := h (i+1) ⟨by omega,h'⟩; omega)
  exact h'

end Pipe

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
