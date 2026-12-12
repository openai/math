module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Prod
public import OAI.AlgebraicGeometry.ZilberPink.AG.Point

/-!
# Finite products

Following `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Product`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

lemma exists_data_pi (ι : Type) [Finite ι] (A : ι → Type) [∀ i, Var (A i)] :
    ∃ d : VarData (∀ i, A i), letI := d.var
      (∀ {X : Type} [Var X] (f : X → ∀ i, A i), Morph f ↔ ∀ i, Morph (fun x => f x i)) ∧
      ∀ [∀ i, QForm (A i)], ∃ (_ : QForm (∀ i, A i)),
        ∀ {X : Type} [Var X] [QForm X] (f : X → ∀ i, A i),
          QMorph f ↔ ∀ i, QMorph (fun x => f x i) := by
  induction ι using Finite.induction_empty_option with
  | h_empty =>
    refine ⟨PointVar.data _, fun f => ⟨fun _ i => i.elim, fun _ => PointVar.morph _ _⟩, ?_⟩
    intro _
    exact ⟨PointVar.qform _, fun f => ⟨fun _ i => i.elim, fun _ => PointVar.qmorph _ _⟩⟩
  | of_equiv e ih =>
    obtain ⟨d,h,g⟩ := ih (fun i => A (e i))
    let := d.var
    let u := (Equiv.piCongrLeft A e).symm
    have hu (x) : HolAt u x := regAt_pi'.mpr (.of_forall fun _ i => regAt_apply (e i))
    have hs (x) : HolAt u.symm x := by
      refine regAt_pi'.mpr (.of_forall fun _ i => ?_)
      obtain ⟨j,rfl⟩ := e.surjective i
      exact (regAt_apply j).congr (.of_forall fun _ => (Equiv.piCongrLeft_apply_apply ..).symm)
    refine ⟨Transport.data u hu hs, ?_, ?_⟩
    · intro X _ f
      refine (Transport.morph_iff u hu hs f).trans ((h _).trans ?_)
      symm; exact e.surjective.forall
    · intro _
      obtain ⟨q,k⟩ := g
      let := q
      refine ⟨Transport.qform u hu hs, ?_⟩
      intro X _ _ f
      refine (Transport.qmorph_iff u hu hs f).trans ((k _).trans ?_)
      symm; exact e.surjective.forall
  | h_option ih =>
    obtain ⟨d,h,g⟩ := ih (fun i => A (some i))
    let := d.var
    let u := Equiv.piOptionEquivProd (β := A)
    have hu (x) : HolAt u x :=
      (regAt_apply none).prodMk (regAt_pi.mpr fun i => regAt_apply (some i))
    have hs (x) : HolAt u.symm x := by
      refine regAt_pi.mpr ?_
      rintro (_ | i)
      · exact regAt_fst
      · exact (regAt_apply i).comp regAt_snd
    refine ⟨Transport.data u hu hs, ?_, ?_⟩
    · intro X _ f
      refine (Transport.morph_iff u hu hs f).trans (morph_prod_iff.trans ?_)
      rw [h,Option.forall]
      rfl
    · intro _
      obtain ⟨q,k⟩ := g
      let := q
      refine ⟨Transport.qform u hu hs, ?_⟩
      intro X _ _ f
      refine (Transport.qmorph_iff u hu hs f).trans (qmorph_prod_iff.trans ?_)
      rw [k,Option.forall]
      rfl

variable {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Var (A i)]
  {X : Type} [Var X] {f : X → ∀ i, A i}

instance : Var (∀ i, A i) := (exists_data_pi ι A).choose.var

lemma morph_pi_iff : Morph f ↔ ∀ i, Morph (fun x => f x i) :=
  (exists_data_pi ι A).choose_spec.1 f

@[fun_prop] lemma Morph.pi (h : ∀ i, Morph (fun x => f x i)) :
    Morph (fun x i => f x i) :=
  morph_pi_iff.mpr h

@[fun_prop] lemma morph_apply (i : ι) : Morph (fun x : ∀ i, A i => x i) :=
  morph_pi_iff.mp Morph.id i

lemma Morph.apply (hf : Morph f) (i : ι) : Morph (fun x => f x i) :=
  morph_pi_iff.mp hf i

variable [∀ i, QForm (A i)] [QForm X]

instance : QForm (∀ i, A i) := (exists_data_pi ι A).choose_spec.2.choose

lemma qmorph_pi_iff : QMorph f ↔ ∀ i, QMorph (fun x => f x i) :=
  (exists_data_pi ι A).choose_spec.2.choose_spec f

@[fun_prop] lemma QMorph.pi (h : ∀ i, QMorph (fun x => f x i)) :
    QMorph (fun x i => f x i) :=
  qmorph_pi_iff.mpr h

@[fun_prop] lemma qmorph_apply (i : ι) : QMorph (fun x : ∀ i, A i => x i) :=
  qmorph_pi_iff.mp QMorph.id i

lemma QMorph.apply (hf : QMorph f) (i : ι) : QMorph (fun x => f x i) :=
  qmorph_pi_iff.mp hf i

@[simp] lemma qconj_pi_apply (σ : QGal) (x : ∀ i, A i) (i : ι) :
    qconj σ x i = qconj σ (x i) :=
  ((qmorph_apply i).qconj_apply σ x).symm

lemma qpt_pi_iff {x : ∀ i, A i} : QPt x ↔ ∀ i, QPt (x i) :=
  ⟨fun h i => (qmorph_apply i).map_qpt h,
    fun h σ => funext fun i => (qconj_pi_apply ..).trans (h i σ)⟩

lemma defined_pi {I : Set ι} {s : ∀ i, Set (A i)} (h : ∀ i ∈ I, Defined (s i)) :
    Defined (I.pi s) := by
  intro σ x hx i hi
  rw [qconj_pi_apply]
  exact h i hi σ (hx i hi)

end OAI.AlgebraicGeometry.ZilberPink.AG
