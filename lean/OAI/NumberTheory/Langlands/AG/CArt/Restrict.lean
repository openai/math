module

public import OAI.NumberTheory.Langlands.Bands

/-!
# Bands and restriction of scalars
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Function

namespace CArt

open BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C P Q D : BComplex R}

open TensorProduct

variable {M N L : ModuleCat.{0} R}

lemma Band.of_equiv (d : Band M N) (e : L ≃ₗ[R] N) : Band M L :=
  .retract d e.toLinearMap e.symm.toLinearMap e.left_inv

lemma band_free (n : ℕ) :
    Band (ModuleCat.of R R) (ModuleCat.of R (Fin n → R)) := by
  induction n with
  | zero => exact .retract .root 0 0 (fun _ => funext fun i => Fin.elim0 i)
  | succ n ih =>
    exact (Band.pair .root ih).of_equiv (Fin.consLinearEquiv R (fun _ => R)).symm

lemma band_fp (p : FiniteProjective R M) : Band (ModuleCat.of R R) M := by
  let := p.projective
  let := p.finite
  obtain ⟨n, f, g, _, _, e⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact .retract (band_free n) g f (DFunLike.ext_iff.mp e)

abbrev tensorMod (M N : ModuleCat.{0} R) := ModuleCat.of R (M ⊗[R] N)

lemma Band.leftTensor (d : Band M N) (L : ModuleCat.{0} R) :
    Band (tensorMod L M) (tensorMod L N) := by
  induction d with
  | root => exact .root
  | pair _ _ u v => exact (Band.pair u v).of_equiv (prodRight R R L _ _)
  | retract _ i p e ih =>
    refine .retract ih (i.lTensor L) (p.lTensor L) ?_
    intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add, map_add, a, b]
    | tmul => simp [e]

def tensorSingle (M N : ModuleCat.{0} R) :
    Hom ((single M 0).tensor (single N 0)) (single (tensorMod M N) 0) where
  m := LinearMap.id
  p_m i x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add, map_add, a, b]; simp
    | tmul x y =>
      have gx : (single M 0).Deg 0 x := by simp [Deg]
      have gy : (single N 0).Deg 0 y := by simp [Deg]
      rw [(gx.tensor gy).p, single_p]
      rfl
  d_m x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add, map_add, a, b]; simp
    | tmul => rw [d_tmul]; simp

lemma solid_band_quot {q : Hom A (single L 0)}
    (m : (q.tensor (single M 0).id).QI)
    (l : PerfLength R 1 (tensorMod L M)) (a : Solid D (A.tensor (single M 0)))
    (d : Band M P.M) : Solid D (A.tensor P) := by
  refine solid_band_tensor a ?_ d
  intro N t
  have w : Band M (single N 0).M := t
  exact (qi_band m (P := single N 0) w).res.mpr
    ((qi_bijective (f := tensorSingle L N) bijective_id).res.mpr
      (((t.leftTensor L).perf l).perfModule.res 0))

section restriction

variable {U : Type} [CommRing U] {ρ : T →+* U} {ν : S →+* U}

def resMod (σ : R →+* S) (M : ModuleCat.{0} S) : ModuleCat.{0} R :=
  letI := Module.compHom M σ
  ModuleCat.of R M

def resLin (σ : R →+* S) {M N : ModuleCat.{0} S} (f : M →ₗ[S] N) :
    resMod σ M →ₗ[R] resMod σ N :=
  ⟨⟨f, map_add f⟩, fun c => f.map_smul (σ c)⟩

def restrict (σ : R →+* S) (X : BComplex S) : BComplex R where
  M := resMod σ X.M
  p i := resLin σ (X.p i)
  d := resLin σ X.d
  p_p := X.p_p
  bound := X.bound
  sep := X.sep
  p_d := X.p_d
  d_d := X.d_d

lemma band_restrict {X : BComplex S} (p : X.IsPerf) (σ : R →+* S) :
    Band (scalar σ) (restrict σ X).M := by
  suffices ∀ {N}, Band (ModuleCat.of S S) N → Band (scalar σ) (resMod σ N) from
    this (band_fp p)
  intro N d
  induction d with
  | root => exact Band.root (M := scalar σ)
  | pair _ _ u v => exact Band.pair u v
  | retract _ i j e ih => exact Band.retract ih (resLin σ i) (resLin σ j) e

variable {φ : R →+* T} {X Y Z : BComplex S} {W : BComplex U}

def leave (σ : R →+* S) (X : BComplex S) : Map σ (restrict σ X) X :=
  ⟨⟨⟨fun x => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ => rfl⟩

def resMap (e : ∀ x, ν (σ x) = ρ (φ x)) (f : Map ν X W) :
    Map φ (restrict σ X) (restrict ρ W) :=
  ⟨⟨⟨f.m, map_add _⟩, fun c x => (map_smulₛₗ f.m (σ c) x).trans
    (congrArg (· • (f.m x)) (e c))⟩, f.p_m, f.d_m⟩

def resHom (σ : R →+* S) (f : Hom X Y) : Hom (restrict σ X) (restrict σ Y) :=
  resMap (fun _ => rfl) f

lemma leave_qi (σ : R →+* S) (X : BComplex S) : (leave σ X).QI :=
  qi_bijective bijective_id

end restriction

/-- Comparison over possibly different but equal ring morphisms. -/
inductive Cmp {X : BComplex S} : {σ σ' : R →+* S} → Map σ A X → Map σ' A X → Prop
  | intro {σ : R →+* S} {f g} (h : f ≈ₕ g) : Cmp (σ := σ) f g

scoped infix:50 " ≈ₘ " => Cmp

variable {σ' σ'' : R →+* S} {X Y Z : BComplex S} {W : BComplex T}
variable {f : Map σ A X} {g : Map σ' A X} {j : Map σ'' A X}

lemma Cmp.refl (f : Map σ A X) : f ≈ₘ f := .intro (.of rfl)
lemma Cmp.symm (e : f ≈ₘ g) : g ≈ₘ f := by cases e with | intro e => exact .intro e.symm
lemma Cmp.trans (e : f ≈ₘ g) (h : g ≈ₘ j) : f ≈ₘ j := by
  cases e; cases h; exact .intro (Rel.trans ‹_› ‹_›)

lemma Cmp.eq (e : f ≈ₘ g) : σ = σ' := by cases e; rfl

lemma Cmp.rel {g : Map σ A X} (e : f ≈ₘ g) : f ≈ₕ g := by cases e; assumption

lemma cmp_ext (e : ∀ x, σ x = σ' x) (p : ∀ x, f.m x = g.m x) : f ≈ₘ g := by
  obtain rfl : σ = σ' := RingHom.ext e
  exact .intro (rel_ext p)

variable {τ' : S →+* T} {a : Map τ X W} {b : Map τ' X W}

lemma Cmp.comp (e : a ≈ₘ b) (h : f ≈ₘ g) : a.comp f ≈ₘ b.comp g := by
  cases e; cases h; exact .intro (Rel.comp ‹_› ‹_›)

lemma Cmp.pre (e : a ≈ₘ b) (f : Map σ A X) : a.comp f ≈ₘ b.comp f := e.comp (.refl f)

lemma Cmp.post (h : f ≈ₘ g) (a : Map τ X W) : a.comp f ≈ₘ a.comp g := (Cmp.refl a).comp h

lemma Cmp.qi (e : f ≈ₘ g) (h : f.QI) : g.QI := by cases e; exact h.congr ‹_›
lemma Cmp.cart (e : f ≈ₘ g) (h : f.IsCart) : g.IsCart := by cases e; exact h.congr ‹_›

lemma Cmp.tensor {f' : Map σ P Y} {g' : Map σ' P Y} (e : f ≈ₘ g) (d : f' ≈ₘ g') :
    f.tensor f' ≈ₘ g.tensor g' := by
  cases e; exact .intro (Rel.tensor ‹_› d.rel)

lemma leave_cancel {i k : Map σ A (restrict τ W)}
    (e : (leave τ W).comp i ≈ₘ (leave τ W).comp k) : i ≈ₕ k := by
  obtain ⟨h, u, v⟩ := e.rel
  exact ⟨⟨⟨h, map_add h⟩, map_smulₛₗ h⟩, u, v⟩

lemma resRel {i k : Hom X Y} (e : i ≈ₕ k) : resHom σ i ≈ₕ resHom σ k :=
  leave_cancel (.intro (e.pre (leave σ X)))

lemma resEqv (σ : R →+* S) {i : Hom X Y} (e : i.IsEqv) : (resHom σ i).IsEqv := by
  obtain ⟨b, u, v⟩ := e
  exact ⟨resHom σ b, resRel (σ := σ) u, resRel (σ := σ) v⟩

lemma triangle_res {i : Hom X Y} {k : Hom Y Z} {l : Hom Z X.shift}
    (t : Triangle i k l) (σ : R →+* S) : Triangle (resHom σ i) (resHom σ k) (resHom σ l) := by
  obtain ⟨p, q, u, v⟩ := t
  exact ⟨resHom σ p, resEqv σ q, resRel (σ := σ) u, resRel (σ := σ) v⟩

def enter {ρ : R →+* T} (e : ∀ x, ρ x = τ (σ x)) (j : Map ρ A W) :
    Map σ A (restrict τ W) :=
  ⟨⟨⟨j.m, map_add j.m⟩, fun c x => (map_smulₛₗ j.m c x).trans
    (congrArg (· • (j.m x)) (e c))⟩, j.p_m, j.d_m⟩

lemma leave_enter {ρ : R →+* T} (e : ∀ x, ρ x = τ (σ x)) (j : Map ρ A W) :
    (leave τ W).comp (enter e j) ≈ₘ j :=
  cmp_ext (fun x => (e x).symm) (fun _ => rfl)

end CArt
end OAI.NumberTheory.Langlands.AG
