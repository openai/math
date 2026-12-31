module

public import OAI.NumberTheory.Langlands.AG.BComplex.Defs
import Mathlib.Tactic.Abel
public import Mathlib.Data.Int.Interval

/-!
# Bounded complexes: basic lemmas
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {P P' : BComplex R} {Q Q' : BComplex S} {Z Z' : BComplex T}

lemma map_ext {f g : Map σ P Q} (h : ∀ x, f.m x = g.m x) : f = g :=
  Map.ext (LinearMap.ext h)

@[symm] lemma Rel.symm {f g : Map σ P Q} : f ≈ₕ g → g ≈ₕ f := by
  rintro ⟨h,p,d⟩
  exact ⟨-h, by simp [p], fun x => by rw [← neg_sub,d]; simp [add_comm]⟩

lemma Rel.trans {f g j : Map σ P Q} : f ≈ₕ g → g ≈ₕ j → f ≈ₕ j := by
  rintro ⟨h,p,d⟩ ⟨h',p',d'⟩
  refine ⟨h+h', by simp [p,p'], fun x => ?_⟩
  rw [← sub_add_sub_cancel _ (g.m x), d, d']
  simp only [LinearMap.add_apply, map_add]
  abel

lemma Rel.of {f g : Map σ P Q} (e : f = g) : f ≈ₕ g := e ▸ Rel.refl _

lemma rel_ext {f g : Map σ P Q} (h : ∀ x, f.m x = g.m x) : f ≈ₕ g :=
  Rel.of (map_ext h)

lemma Rel.pre {g g' : Map τ Q Z} (e : g ≈ₕ g') (f : Map σ P Q) :
    g.comp f ≈ₕ g'.comp f := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  obtain ⟨h,p,d⟩ := e
  exact ⟨h.comp f.m, by simp [p], by simp [d]⟩

lemma Rel.post {f f' : Map σ P Q} (e : f ≈ₕ f') (g : Map τ Q Z) :
    g.comp f ≈ₕ g.comp f' := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  obtain ⟨h,p,d⟩ := e
  exact ⟨g.m.comp h, by simp [p], fun x => by simp; rw [← map_sub, d, map_add]⟩

lemma Rel.comp {f f' : Map σ P Q} {g g' : Map τ Q Z}
    (e : g ≈ₕ g') (d : f ≈ₕ f') : g.comp f ≈ₕ g'.comp f' :=
  (e.pre f).trans (d.post g')

section
variable {P'' : BComplex R}

lemma isEqv_id (P : BComplex R) : P.id.IsEqv := ⟨P.id, Rel.refl P.id, Rel.refl _⟩

lemma Map.IsEqv.comp {f : Hom P P'} {g : Hom P' P''} (hg : g.IsEqv) (hf : f.IsEqv) :
    (g.comp f).IsEqv := by
  obtain ⟨f',ef,ef'⟩ := hf
  obtain ⟨g',eg,eg'⟩ := hg
  exact ⟨f'.comp g', ((eg.pre f).post f').trans ef, ((ef'.pre g').post g).trans eg'⟩

lemma Map.IsEqv.congr {f g : Hom P P'} (hf : f.IsEqv) (e : f ≈ₕ g) : g.IsEqv := by
  obtain ⟨i,a,b⟩ := hf
  exact ⟨i, (e.symm.post i).trans a, (e.symm.pre i).trans b⟩

lemma isEqv_of_bijective {f : Hom P P'} (h : Function.Bijective f.m) : f.IsEqv := by
  let e := LinearEquiv.ofBijective f.m h
  let g : Hom P' P := {
    m := e.symm.toLinearMap
    p_m i x := by
      obtain ⟨x,rfl⟩ := h.2 x
      rw [f.p_m]
      change P.p i (e.symm (e x)) = e.symm (e _)
      simp
    d_m x := by
      obtain ⟨x,rfl⟩ := h.2 x
      rw [f.d_m]
      change P.d (e.symm (e x)) = e.symm (e _)
      simp
  }
  exact ⟨g, rel_ext (fun x => e.symm_apply_apply x), rel_ext (fun x => e.apply_symm_apply x)⟩
end

lemma isCart_of_isBC {f : Map σ P Q} (h : IsBC f.m) : f.IsCart :=
  ⟨Q,f,Q.id,h,isEqv_id _,Rel.refl f⟩

/-- Homogeneous -/
def Deg (P : BComplex R) (n : ℤ) (x : P.M) : Prop := P.p n x = x

variable {n : ℤ} {x y : P.M}

lemma Deg.p (h : P.Deg n x) (i) : P.p i x = if i = n then x else 0 := by
  have e : P.p n x = x := h
  simpa only [e] using P.p_p i n x

lemma Deg.eq (h : P.Deg n x) : P.p n x = x := h

@[simp] lemma deg_p (P : BComplex R) (n) (x) : P.Deg n (P.p n x) := by simp [Deg]

@[simp] lemma deg_zero : P.Deg n 0 := by simp [Deg]

lemma Deg.add (h : P.Deg n x) (g : P.Deg n y) : P.Deg n (x+y) := by simp [Deg,h.eq,g.eq]

lemma Deg.neg (h : P.Deg n x) : P.Deg n (-x) := by simp [Deg,h.eq]

lemma Deg.d (h : P.Deg n x) : P.Deg (n+1) (P.d x) := by simp [Deg,h.eq]

lemma Deg.map (h : P.Deg n x) (f : Map σ P Q) : Q.Deg n (f.m x) := by simp [Deg,h.eq]

noncomputable def grades (P : BComplex R) : Finset ℤ :=
  Finset.Icc P.bound.choose P.bound.choose_spec.choose

lemma p_of_notMem (h : n ∉ P.grades) (x) : P.p n x = 0 := by
  simp [grades] at h
  exact P.bound.choose_spec.choose_spec _ (by omega) _

lemma sum_p (P : BComplex R) (x) : ∑ i ∈ P.grades, P.p i x = x :=
  P.sep _ _ fun i => by
    by_cases h : i ∈ P.grades
    · simp [h]
    simp [p_of_notMem h]

@[elab_as_elim] lemma inductionOn (P : BComplex R) {motive : P.M → Prop} (x)
    (deg : ∀ n y, P.Deg n y → motive y)
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  rw [← P.sum_p x]
  exact Finset.sum_induction _ motive add (deg 0 _ deg_zero) fun i _ => deg i _ (deg_p ..)

lemma p_comm {f : P.M →ₛₗ[σ] Q.M} (h : ∀ n x, P.Deg n x → Q.Deg n (f x)) (i x) :
    Q.p i (f x) = f (P.p i x) := by
  induction x using P.inductionOn with
  | deg n x hx => rw [(h n x hx).p i, hx.p i]; split <;> simp
  | add => simp [*]

variable {N : Type} [AddCommGroup N] [Module S N]

/-- Combine maps by degree -/
noncomputable def join (P : BComplex R) (f : ℤ → P.M →ₛₗ[σ] N) : P.M →ₛₗ[σ] N :=
  ∑ i ∈ P.grades, (f i).comp (P.p i)

lemma Deg.join (h : P.Deg n x) (f : ℤ → P.M →ₛₗ[σ] N) :
    P.join f x = f n x := by
  by_cases hn : n ∈ P.grades
  · simp [BComplex.join, LinearMap.sum_apply, h.p, apply_ite, hn]
  · have hx := h.eq.symm.trans (p_of_notMem hn x)
    simp [hx]

end OAI.NumberTheory.Langlands.AG.BComplex
