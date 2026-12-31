module

public import OAI.NumberTheory.Langlands.AG.BComplex.Basic
public import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Scalar extension and cartesian maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

lemma exists_bc_aux {N : ModuleCat.{0} S} {f : P.M →ₛₗ[σ] N} (h : IsBC f) :
    ∃ Q : BComplex S, ∃ i : Map σ P Q, IsBC i.m := by
  let p := fun i => h.lift (f.comp (P.p i))
  let d := h.lift (f.comp P.d)
  let Q : BComplex S := {
    M := N, p := p, d := d
    p_p i j x := by
      induction x using h.inductionOn with
      | mem => by_cases e : i=j <;> simp [p,e]
      | add _ _ a b => simp only [map_add,a,b]; split <;> simp
      | smul _ _ a => simp only [map_smul,a]; split <;> simp
    bound := by
      obtain ⟨l,u,b⟩ := P.bound
      refine ⟨l,u,fun i e x => ?_⟩
      induction x using h.inductionOn with
      | mem => simp [p,b i e]
      | add | smul => simp [*]
    sep x y e := by
      have s (v) : ∑ i ∈ P.grades, p i v = v := by
        induction v using h.inductionOn with
        | mem => simp [p,← map_sum,sum_p]
        | add => simp [Finset.sum_add_distrib, *]
        | smul => simp [← Finset.smul_sum, *]
      rw [← s x,← s y]
      exact Finset.sum_congr rfl (fun i _ => e i)
    p_d i x := by
      induction x using h.inductionOn with
      | mem => simp [p,d]
      | add | smul => simp [*]
    d_d x := by
      induction x using h.inductionOn with
      | mem => simp [d]
      | add | smul => simp [*]
  }
  exact ⟨Q,⟨f,fun i => h.lift_apply _,h.lift_apply _⟩, h⟩

open scoped TensorProduct in
lemma exists_bc (P : BComplex R) (σ : R →+* S) :
    ∃ Q : BComplex S, ∃ i : Map σ P Q, IsBC i.m := by
  let := σ.toAlgebra
  exact exists_bc_aux (N := ModuleCat.of S (S ⊗[R] P.M)) (isBC_extendSL R S P.M)

variable {f : Map σ P Q}

lemma bc_lift (h : IsBC f.m) (τ : S →+* T) (a : Map (τ.comp σ) P Z) :
    ∃ g : Map τ Q Z, g.comp f = a := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  obtain ⟨g,e⟩ := h.exists_liftₛₗ τ a.m
  refine ⟨⟨g,fun i x => ?_,fun x => ?_⟩,map_ext e⟩
  all_goals induction x using h.inductionOn <;> simp [*,map_smulₛₗ]

lemma bc_ext (h : IsBC f.m) {a b : Map τ Q Z} (e : a.comp f ≈ₕ b.comp f) : a ≈ₕ b := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  obtain ⟨k,p,d⟩ := e
  obtain ⟨j,u⟩ := h.exists_liftₛₗ τ k
  refine ⟨j,fun i x => ?_,fun x => ?_⟩
  · induction x using h.inductionOn <;> simp [*,map_smulₛₗ]
  induction x using h.inductionOn with
  | mem m => simpa [u] using d m
  | add => simp [add_sub_add_comm, *]; rw [add_add_add_comm]
  | smul => simp [map_smulₛₗ,← smul_sub, *,smul_add]

namespace Map

lemma IsCart.lift (h : f.IsCart) (τ : S →+* T) (a : Map (τ.comp σ) P Z) :
    ∃ g : Map τ Q Z, g.comp f ≈ₕ a := by
  obtain ⟨_,i,k,b,⟨j,l,_⟩,e⟩ := h
  obtain ⟨t,rfl⟩ := bc_lift b τ a
  exact ⟨t.comp j,(e.symm.post (t.comp j)).trans ((l.pre i).post t)⟩

lemma IsCart.liftR (h : f.IsCart) (a : Map σ P Q') :
    ∃ g : Hom Q Q', g.comp f ≈ₕ a := h.lift (RingHom.id _) a

lemma IsCart.ext (h : f.IsCart) {a b : Map τ Q Z} (u : a.comp f ≈ₕ b.comp f) : a ≈ₕ b := by
  obtain ⟨_,i,k,d,⟨j,_,r⟩,e⟩ := h
  have t : a.comp k ≈ₕ b.comp k := bc_ext d ((e.post a).trans (u.trans (e.symm.post b)))
  exact (r.symm.post a).trans ((t.pre j).trans (r.post b))

lemma isCart_of_universal
    (lift : ∀ (Q' : BComplex S) (a : Map σ P Q'), ∃ g : Hom Q Q', g.comp f ≈ₕ a)
    (ext : ∀ {a b : Hom Q Q}, a.comp f ≈ₕ b.comp f → a ≈ₕ b) : f.IsCart := by
  obtain ⟨_,i,h⟩ := exists_bc P σ
  obtain ⟨g,d⟩ := lift _ i
  obtain ⟨k,e⟩ := (isCart_of_isBC h).liftR f
  exact ⟨_,i,k,h,⟨g,bc_ext h ((e.post g).trans d), ext ((d.post k).trans e)⟩,e⟩

lemma IsCart.congr (h : f.IsCart) {i} (d : f ≈ₕ i) : i.IsCart := by
  obtain ⟨_,a,b,c,k,e⟩ := h
  exact ⟨_,a,b,c,k,e.trans d⟩

variable {g : Map τ Q Z}

lemma IsCart.comp (j : g.IsCart) (h : f.IsCart) : (g.comp f).IsCart := by
  refine isCart_of_universal (fun _ a => ?_) fun {_ _} e => j.ext (h.ext e)
  obtain ⟨k,u⟩ := h.lift τ a
  obtain ⟨d,t⟩ := j.liftR k
  exact ⟨d,(t.pre f).trans u⟩

lemma IsCart.of_comp (h : f.IsCart) (j : (g.comp f).IsCart) : g.IsCart := by
  refine isCart_of_universal (fun _ a => ?_) fun {_ _} e => j.ext (e.pre f)
  obtain ⟨k,u⟩ := j.liftR (a.comp f)
  exact ⟨k,h.ext u⟩

lemma IsEqv.cart {a : Hom P P'} (h : a.IsEqv) : a.IsCart :=
  ⟨P,P.id,a,IsBC.id,h,Rel.refl a⟩

lemma IsCart.eqv {a : Hom P P'} (h : a.IsCart) : a.IsEqv := by
  obtain ⟨b,d⟩ := h.liftR P.id
  exact ⟨b,d,h.ext (d.post a)⟩

end Map
end OAI.NumberTheory.Langlands.AG.BComplex
