module

public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cone
public import OAI.NumberTheory.Transcendence.Geo.QC.HFinite
import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle

/-!
# Peeling a cohomology module off a complex

If a cohomology module in degree n is finite, hit it with a finite free
module (single), then take the cone. Below n−1 and above n the
cohomology is unchanged; degrees n−1 and n sit in a four-term sequence.
We will use the compatibility with derived base change.
-/

public section
open Function TensorProduct
namespace OAI.NumberTheory.Transcendence.Cx

variable {R S : Type} [CommRing R] [CommRing S]
  {P X : Cx.{0}} [P.Scalar R] [X.Scalar R]
  {σ : R →+* S}
  {P' X' : Cx.{0}} [P'.Scalar S] [X'.Scalar S]
  {n : ℤ} {u : P ⟶ₖ X}

/-- Extension of scalars for a semilinear map of complexes. -/
lemma Hom.Semilinear.exists_extend {f : X ⟶ₖ X'} (hf : f.Semilinear σ) :
    ∃ (Y : Cx.{0}) (_ : Y.Scalar S) (i : X ⟶ₖ Y) (g : Y ⟶ₖ X'),
      i.TermBC σ ∧ g.Linear S ∧ g.comp i = f := by
  let := σ.toAlgebra
  let : (coeff R S X).Scalar S :=
    { inst := fun j => inferInstanceAs (Module S (S ⊗[R] X.E j))
      d_smul := fun h => _root_.map_smul ((X.dLinear R h).baseChange S) }
  change f.Semilinear (algebraMap R S) at hf
  refine ⟨_, inferInstance, coeff.incl R X (1 : S), Hom.extend hf,
    fun j => IsBC.tensor ..,
    fun j => _root_.map_smul (Extend.moduleMap (f.fSemilinear hf j)),
    ?_⟩
  ext; simp

lemma cone.rbc_map {α : P ⟶ₖ P'} {β : X ⟶ₖ X'} {u' : P' ⟶ₖ X'}
    [Fact (u.Linear R)] [Fact (u'.Linear S)] (w : u'.comp α = β.comp u)
    (a : α.RBC σ) (b : β.RBC σ) : (cone.map α β w).RBC σ :=
  (shortExact u).mid_rbc (shortExact u') linear_ι linear_π
    linear_ι linear_π (map_ι α β w).symm (π_map ..) b
    (semilinear_map _ _ _ a.semilinear b.semilinear) (a.shift _)

/-- Peel data. -/
structure Peel (R : Type) [CommRing R] (n : ℤ)
    {P X : Cx.{0}} [P.Scalar R] (u : P ⟶ₖ X) : Prop where
  isLE : P.IsLE n
  flat : ∀ i, Module.Flat R (P.E i)
  free : Module.Free R (P.H n)
  finite : Module.Finite R (P.H n)
  vanish (i) (ne : i ≠ n) : Subsingleton (P.H i)
  surjective : Surjective (u.H n)

lemma peel (h : Module.Finite R (X.H n)) :
    ∃ (P : Cx.{0}) (_ : P.Scalar R) (u : P ⟶ₖ X) (_ : Fact (u.Linear R)), Peel R n u := by
  obtain ⟨r,f,hf⟩ := Module.Finite.exists_fin' R (X.H n)
  obtain ⟨g,e⟩ := Module.projective_lifting_property _ f (X.clLinear_surjective R n)
  let l := (X.cycleSub R n).subtype.comp g
  let A := Fin r → R
  let u : single n A ⟶ₖ X := single.desc l.toAddMonoidHom (fun x => (g x).property)
  let equiv : (single n A).H n ≃ₗ[R] A :=
    { single.HEquiv n A with map_smul' := single.HEquiv_smul }
  have lin : u.Linear R := AbSh.single.semilinear_desc (σ := .id R) _ (map_smul l)
  refine ⟨_, inferInstance, u, ⟨lin⟩, single.isLE, ?_, Module.Free.of_equiv equiv.symm,
    Module.Finite.equiv equiv.symm, ?_, ?_⟩
  · intro i
    by_cases hi : i = n
    · subst i
      let e : (single n A).E n ≃ₗ[R] A :=
        { single.val with
          invFun := single.mk n
          left_inv := single.mk_val
          right_inv := single.val_mk n
          map_smul' := single.val_smul }
      have := Module.Free.of_equiv e.symm
      infer_instance
    · have := single.subsingleton (A := A) hi
      infer_instance
  · intro i hi
    have := single.subsingleton (A := A) hi
    infer_instance
  · intro x
    obtain ⟨a,rfl⟩ := hf x
    refine ⟨(single n A).cl (single.mk n a), ?_⟩
    rw [u.H_cl (single.cycle _)]
    have hd := single.desc_f l.toAddMonoidHom (fun x => (g x).property)
    have ha := DFunLike.congr_fun hd (single.mk n (A := A) a)
    calc
      _ = X.cl (l a) := congrArg X.cl (by simpa using ha)
      _ = f a := DFunLike.congr_fun e a

lemma cone.linear_les [h : Fact (u.Linear R)] : (cone.les u).Linear R :=
  ⟨fun i => map_smul (u.HLinear h.out i),
    fun i => map_smul ((ι u).HLinear linear_ι i), fun {_ _} => δ_smul⟩

omit [P.Scalar R] [X.Scalar R] in
lemma cone.bijective_ι {i : ℤ} (h : Subsingleton (P.H i)) (h' : Subsingleton (P.H (i+1))) :
    Bijective ((cone.ι u).H i) :=
  ⟨inj_of_exact_zero ((les u).mid i) h, surj_of_exact_zero ((les u).right rfl) h'⟩

namespace Peel
omit [X.Scalar R] in
lemma iso (p : Peel R n u) {i : ℤ} (h : i ≠ n) (h' : i+1 ≠ n) :
    Bijective ((cone.ι u).H i) :=
  cone.bijective_ι (p.vanish i h) (p.vanish _ h')

omit [X.Scalar R] in
lemma killed (p : Peel R n u) : Subsingleton ((cone u).H n) :=
  zero_of_exact_surj_inj ((cone.les u).mid n) ((cone.les u).right rfl)
    ((cone.les u).left rfl) p.surjective (fun _ _ _ => (p.vanish _ (by omega)).elim ..)

variable [Fact (u.Linear R)]

lemma cone_finite [IsNoetherianRing R] (p : Peel R n u) (h : IsHFinite R X) :
    IsHFinite R (cone u) := by
  refine cone.linear_les.right_isHFinite ⟨⟨n, fun i hi => p.vanish i hi.ne⟩,
    ⟨n, fun i hi => p.vanish i hi.ne'⟩, ?_⟩ h
  intro i
  by_cases hi : i=n
  · exact hi ▸ p.finite
  have := p.vanish i hi
  infer_instance

lemma bc (p : Peel R n u) {β : X ⟶ₖ X'} (hβ : β.RBC σ) :
    ∃ (P' : Cx.{0}) (_ : P'.Scalar S) (u' : P' ⟶ₖ X') (_ : Fact (u'.Linear S))
      (α : P ⟶ₖ P') (γ : cone u ⟶ₖ cone u'),
      (∀ i, IsBC σ (α.H i)) ∧
      (∀ i : ℤ, i ≠ n → Subsingleton (P'.H i)) ∧
      γ.RBC σ ∧ γ.comp (cone.ι u) = (cone.ι u').comp β := by
  have semi : (β.comp u).Semilinear σ := by
    intro i r x
    exact (congrArg (β.f i) ((Fact.out : u.Linear R) i r x)).trans (hβ.semilinear i r _)
  obtain ⟨P',_,α,u',term,lin,w⟩ := semi.exists_extend
  have : Fact (u'.Linear S) := ⟨lin⟩
  have r := term.rbc p.isLE p.flat
  have hα (i) : IsBC σ (α.H i) := by
    refine r.isBC i (.inr fun j _ => ?_)
    by_cases hj : j=n
    · subst j; have := p.free; infer_instance
    have := p.vanish j hj
    infer_instance
  exact ⟨_, _, _, _, _, _, hα,
    fun i hi => have := p.vanish i hi; (hα i).subsingleton_target,
    cone.rbc_map w r hβ, cone.map_ι ..⟩

end Peel
end OAI.NumberTheory.Transcendence.Cx
