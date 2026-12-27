module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Border
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Stability of finite models

If a trio of projectives has a based finite free model, perturbing by
"tiny" operators (approximable in norm by factorizations through finite
free spaces) preserves this and the charge.

We also allow a change of coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP
open Function Module

variable {p : Nat.Primes} {R : Coeff p}
    {X Y Z : Space R}

def Factors (f : X →L[R] Y) : Prop :=
  ∃ (M : Space R) (ι : Type) (_ : Fintype ι) (_ : Basis ι R M)
    (a : X →L[R] M) (b : M →L[R] Y), b.comp a = f

def Tiny (f : X →L[R] Y) : Prop :=
  f.restrictScalars ℚ_[p] ∈ closure ((fun g : X →L[R] Y =>
    g.restrictScalars ℚ_[p]) '' {g | Factors g})

namespace Tiny

variable {f g : X →L[R] Y}

lemma factors (h : Factors f) : Tiny f := subset_closure ⟨f,h,rfl⟩

lemma through (M : Space R) {ι : Type} [Fintype ι] (b : Basis ι R M)
    (u : X →L[R] M) (v : M →L[R] Y) : Tiny (v.comp u) :=
  factors ⟨M,ι,inferInstance,b,u,v,rfl⟩

lemma congr (hf : Tiny f) (h : ∀ x, f x = g x) : Tiny g :=
  (ContinuousLinearMap.ext h) ▸ hf

lemma add (hf : Tiny f) (hg : Tiny g) : Tiny (f + g) := by
  refine map_mem_closure₂ (f := (· + ·)) continuous_add hf hg ?_
  rintro _ ⟨_,⟨M,i,_,b,a,c,rfl⟩,rfl⟩ _ ⟨_,⟨N,j,_,d,u,v,rfl⟩,rfl⟩
  exact ⟨_,⟨M.prod N,i ⊕ j,inferInstance,b.prod d,a.prod u,c.coprod v,rfl⟩,rfl⟩

lemma pre (hf : Tiny f) (k : Z →L[R] X) : Tiny (f.comp k) := by
  refine map_mem_closure (x := f.restrictScalars ℚ_[p])
    (continuous_id.clm_comp_const (k.restrictScalars ℚ_[p])) hf ?_
  rintro _ ⟨_,⟨M,i,t,b,u,v,rfl⟩,rfl⟩
  exact ⟨_,⟨M,i,t,b,u.comp k,v,rfl⟩,rfl⟩

lemma post (hf : Tiny f) (k : Y →L[R] Z) : Tiny (k.comp f) := by
  refine map_mem_closure (x := f.restrictScalars ℚ_[p])
    (continuous_id.const_clm_comp (k.restrictScalars ℚ_[p])) hf ?_
  rintro _ ⟨_,⟨M,i,t,b,u,v,rfl⟩,rfl⟩
  exact ⟨_,⟨M,i,t,b,u,k.comp v,rfl⟩,rfl⟩

lemma smul (hf : Tiny f) (r : R) : Tiny (r • f) :=
  hf.post (r • ContinuousLinearMap.id R Y)

lemma prod (hf : Tiny f) {k : X →L[R] Z} (hk : Tiny k) :
    Tiny (Y := Y.prod Z) (f.prod k) := by
  refine ((hf.post (Z := Y.prod Z) (.inl ..)).add (hk.post (.inr ..))).congr fun x => ?_
  simp

lemma repair (k : X →L[R] X) (h : Tiny (ContinuousLinearMap.id R X - k)) :
    Repairable R k := by
  obtain ⟨_,⟨_,⟨M,i,t,b,u,v,rfl⟩,rfl⟩,e⟩ := Metric.mem_closure_iff.mp h 1 one_pos
  rw [dist_eq_norm] at e
  let f := k.restrictScalars ℚ_[p]
  let g := (v.comp u).restrictScalars ℚ_[p]
  have h : ‖1 - (f + g)‖ < 1 := by
    rw [← sub_sub]
    exact e
  have hu : IsUnit (f + g) := by
    rw [← sub_sub_self 1 (f + g)]
    exact (Units.oneSub _ h).isUnit
  exact ⟨i,t,M,inferInstance,inferInstance,b,v.toLinearMap,u.toLinearMap,
    ContinuousLinearMap.isUnit_iff_bijective.mp hu⟩

end Tiny

namespace Grid

variable (G H : Grid X Y Z)

/-- The algebraic finite-borders lemma applies after perturbation,
given an even-odd isomorphism having old differentials as the
specified corner entries. -/
lemma perturb_iso
    (hd : Tiny (G.d - H.d)) (hδ : Tiny (G.δ - H.δ))
    {A B : Space R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (bA : Basis ι R A) (bB : Basis κ R B)
    (e : (Y × A) ≃L[R] ((X × B) × Z))
    (col : ∀ x, (e.symm ((x,0),0)).1 = G.d x)
    (row : ∀ y, (e (y,0)).2 = G.δ y) :
    H.trio.Melodic ((Fintype.card κ : ℤ) - Fintype.card ι) := by
  let f : (Y × A) →L[R] X :=
    (ContinuousLinearMap.fst ..).comp ((ContinuousLinearMap.fst ..).comp e.toContinuousLinearMap)
  let q : (Y × A) →L[R] Z := (ContinuousLinearMap.snd ..).comp e.toContinuousLinearMap
  apply melodic_border _ bA bB e.toLinearEquiv
  · let u : Y →L[R] X := f.comp (.inl ..)
    let t : X →L[R] (Y × A) := e.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ..).comp (.inl ..))
    let a : X →L[R] A := (ContinuousLinearMap.snd ..).comp t
    have eq (x : X) : u (G.d x) + f (0,a x) = x := by
      rw [← col]
      change f ((t x).1,0) + f (0,(t x).2) = _
      rw [← map_add, show ((t x).1,0) + (0,(t x).2) = t x by simp]
      exact congrArg (fun y => y.1.1) (e.apply_symm_apply ((x,0),0))
    refine Tiny.repair (u.comp H.d) ?_
    refine ((hd.post u).add (Tiny.through A bA a (f.comp (.inr ..)))).congr fun x => ?_
    change u (G.d x - H.d x) + f (0,a x) = x - u (H.d x)
    rw [map_sub, sub_add_eq_add_sub, eq]
  · let t : Z →L[R] (Y × A) := e.symm.toContinuousLinearMap.comp (.inr ..)
    let u : Z →L[R] Y := (ContinuousLinearMap.fst ..).comp t
    let a : Z →L[R] A := (ContinuousLinearMap.snd ..).comp t
    have eq (z : Z) : G.δ (u z) + q (0,a z) = z := by
      rw [← row]
      change q ((t z).1,0) + q (0,(t z).2) = _
      rw [← map_add, show ((t z).1,0) + (0,(t z).2) = t z by simp]
      exact congrArg Prod.snd (e.apply_symm_apply (0,z))
    refine Tiny.repair (H.δ.comp u) ?_
    refine ((hδ.pre u).add (Tiny.through A bA a (q.comp (.inr ..)))).congr fun z => ?_
    change G.δ (u z) - H.δ (u z) + q (0,a z) = z - H.δ (u z)
    rw [sub_add_eq_add_sub, eq]

/-- Perturbing by tiny operators. -/
lemma perturb (hx : X.Projective) (hy : Y.Projective) (hz : Z.Projective)
    (hd : Tiny (G.d - H.d)) (hδ : Tiny (G.δ - H.δ))
    {n} (h : G.trio.Melodic n) :
    H.trio.Melodic n := by
  obtain ⟨I,F,f,rfl,hf⟩ := Lane.exists_model h
  obtain ⟨s⟩ := Lane.split f hx hy hz hf
  let e := s.iso (Lane.vu f) (Lane.wv f)
  let k : (Y × (Lane.A R I × Lane.C R I)) ≃L[R] (Lane.A R I × Y × Lane.C R I) := {
    toFun x := (x.2.1,x.1,x.2.2)
    invFun x := (x.2.1,x.1,x.2.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }
  have ch : I.charge = (Fintype.card I.I1 : ℤ) - Fintype.card (I.I0 ⊕ I.I2) := by
    simp [Tracks.charge, sub_add_eq_sub_sub]
  rw [ch]
  refine perturb_iso G H hd hδ
    (A := (Lane.A R I).prod (Lane.C R I)) (B := Lane.B R I)
    ((Pi.basisFun ..).prod (Pi.basisFun ..)) (Pi.basisFun ..)
    (k.trans e) ?_ ?_
  · intro x
    change (Lane.v f (x,0) + s.c 0).1 = G.d x
    rw [map_zero,add_zero]
    change G.d x + f.f1 0 = _
    simp
  · intro y
    change G.δ y + f.f2 0 = _
    simp

lemma perturb_conjugate (hx : X.Projective) (hy : Y.Projective) (hz : Z.Projective)
    (a : X ≃L[R] X) (b : Y ≃L[R] Y)
    (hd : Tiny (G.d.comp a.toContinuousLinearMap - b.toContinuousLinearMap.comp H.d))
    (hδ : Tiny (G.δ.comp b.toContinuousLinearMap - H.δ))
    {n} (h : G.trio.Melodic n) :
    H.trio.Melodic n := by
  let K : Grid X Y Z := {
    d := b.toContinuousLinearMap.comp (H.d.comp a.symm.toContinuousLinearMap)
    δ := H.δ.comp b.symm.toContinuousLinearMap
    sq x := by simp [H.sq]
  }
  let f : Trio.Hom K.trio H.trio := {
    f0 := a.symm.toLinearEquiv.toLinearMap
    f1 := b.symm.toLinearEquiv.toLinearMap
    f2 := .id
    comm0 x := (b.symm_apply_apply (H.d (a.symm x))).symm
    comm1 _ := rfl
  }
  have hf : f.Quasi := f.quasi_of_bijective a.symm.bijective b.symm.bijective bijective_id
  refine (hf.melodic_iff n).mp (perturb G K hx hy hz ?_ ?_ h)
  · refine (hd.pre (Z := X) a.symm.toContinuousLinearMap).congr fun x => ?_
    simp [K]
  · refine (hδ.pre (Z := Y) b.symm.toContinuousLinearMap).congr fun x => ?_
    simp [K]

end Grid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP
