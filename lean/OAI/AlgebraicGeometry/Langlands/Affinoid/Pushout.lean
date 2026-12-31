module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates

import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateMap

/-!
# Pushouts and base change of domains
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
  {D : Type} [NormedCommRing D] [NormedAlgebra K D] [IsUltrametricDist D]
    [CompleteSpace D] [Affinoid K D]
  {E : Type} [NormedCommRing E] [NormedAlgebra K E] [IsUltrametricDist E]
    [CompleteSpace E] [Affinoid K E]
  {T : Type} [NormedCommRing T] [NormedAlgebra K T] [IsUltrametricDist T]
    [CompleteSpace T]

/-- Pushout in Banach algebras. -/
structure IsPushout (f : A →ₐ[K] B) (g : A →ₐ[K] C)
    (i : B →ₐ[K] D) (j : C →ₐ[K] D) : Prop where
  eqn : i.comp f = j.comp g
  factor {T : Type} [NormedCommRing T] [NormedAlgebra K T] [IsUltrametricDist T] [CompleteSpace T]
    (u : B →ₐ[K] T) (v : C →ₐ[K] T) (hu : Continuous u) (hv : Continuous v)
    (he : u.comp f = v.comp g) :
    ∃! w : D →ₐ[K] T, Continuous w ∧ w.comp i = u ∧ w.comp j = v

namespace IsPushout

variable {f : A →ₐ[K] B} {g : A →ₐ[K] C}
  {i : B →ₐ[K] D} {j : C →ₐ[K] D}

-- Throughout, lemmas stated for the affinoid setting as intended.
set_option linter.unusedSectionVars false

lemma symm (h : IsPushout f g i j) : IsPushout g f j i := by
  refine ⟨h.eqn.symm, fun u v hu hv he => ?_⟩
  simpa only [and_comm (a := _ = v)] using h.factor v u hv hu he.symm

lemma eqn_apply (h : IsPushout f g i j) (a : A) : i (f a) = j (g a) :=
  DFunLike.congr_fun h.eqn _

lemma map_eq (h : IsPushout f g i j) (x : Berk D) :
    Berk.map f (Berk.map i x) = Berk.map g (Berk.map j x) := by
  rw [← Berk.map_comp, h.eqn, Berk.map_comp]

lemma ext_cont (h : IsPushout f g i j) {w w' : D →ₐ[K] T} (hw : Continuous w)
    (hw' : Continuous w') (hi : w.comp i = w'.comp i) (hj : w.comp j = w'.comp j) :
    w = w' :=
  (h.factor _ _ (hw'.comp (continuous i)) (hw'.comp (continuous j))
    (by rw [AlgHom.comp_assoc, h.eqn, AlgHom.comp_assoc])).unique
      ⟨hw,hi,hj⟩ ⟨hw',rfl,rfl⟩

lemma ext (h : IsPushout f g i j) {w w' : D →ₐ[K] E}
    (hi : w.comp i = w'.comp i) (hj : w.comp j = w'.comp j) : w = w' :=
  h.ext_cont (continuous _) (continuous _) hi hj

lemma exists_lift (h : IsPushout f g i j) (u : B →ₐ[K] E) (v : C →ₐ[K] E)
    (he : u.comp f = v.comp g) :
    ∃ w : D →ₐ[K] E, w.comp i = u ∧ w.comp j = v :=
  (h.factor u v (continuous _) (continuous _) he).exists.imp fun _ h => h.2


lemma exists_equiv (h : IsPushout f g i j)
    {i' : B →ₐ[K] E} {j' : C →ₐ[K] E} (k : IsPushout f g i' j') :
    ∃ e : D ≃ₐ[K] E, e.toAlgHom.comp i = i' ∧ e.toAlgHom.comp j = j' := by
  obtain ⟨r,ri,rj⟩ := h.exists_lift _ _ k.eqn
  obtain ⟨s,si,sj⟩ := k.exists_lift _ _ h.eqn
  refine ⟨.ofAlgHom r s (k.ext ?_ ?_) (h.ext ?_ ?_), ri,rj⟩ <;>
    simp only [AlgHom.comp_assoc, si, sj, ri, rj, AlgHom.id_comp]

lemma of_equiv (h : IsPushout f g i j) (e : D ≃ₐ[K] E) :
    IsPushout f g (e.toAlgHom.comp i) (e.toAlgHom.comp j) := by
  constructor
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, h.eqn]
  intro T _ _ _ _ u v hu hv he
  obtain ⟨w,⟨hw,wi,wj⟩,uniq⟩ := h.factor u v hu hv he
  let w' := w.comp e.symm.toAlgHom
  have eq : w'.comp e.toAlgHom = w := by ext; simp [w']
  refine ⟨w', ⟨hw.comp (continuous _), by rw [← AlgHom.comp_assoc, eq, wi],
    by rw [← AlgHom.comp_assoc, eq, wj]⟩, ?_⟩
  rintro t ⟨ht,ti,tj⟩
  have eq' := uniq (t.comp e.toAlgHom) ⟨ht.comp (continuous _),ti,tj⟩
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact DFunLike.congr_fun (eq'.trans eq.symm) y


lemma base_change_dom (h : IsPushout f g i j) {U : Set (Berk A)} (hf : IsDom U f) :
    IsDom (Berk.map g ⁻¹' U) j := by
  constructor
  · intro x
    exact show Berk.map g _ ∈ U from (h.map_eq x) ▸ hf.mem _
  intro T _ _ _ _ ht v hv hm
  have k := hf.factor ht (v.comp g) (hv.comp (continuous g)) hm
  obtain ⟨u,hu,he⟩ := k.exists
  have l := h.factor u v hu hv he
  obtain ⟨w,hw,wi,wj⟩ := l.exists
  refine ⟨w,⟨hw,wj⟩,?_⟩
  rintro t ⟨tc,tj⟩
  refine l.unique ⟨tc,k.unique ⟨tc.comp (continuous i), ?_⟩ ⟨hu,he⟩,tj⟩ ⟨hw,wi,wj⟩
  rw [AlgHom.comp_assoc,h.eqn,← AlgHom.comp_assoc,tj]

end IsPushout

open Langlands.TateAlg


private lemma exists_pushout_gen (f : A →ₐ[K] B) (g : A →ₐ[K] C)
    {σ : Type} [Finite σ] {x : σ → B} (hf : Generates f x) :
    ∃ (D : AffinoidAlg K) (i : B →ₐ[K] D) (j : C →ₐ[K] D),
      IsPushout f g i j ∧ Generates j (fun s => i (x s)) := by
  have xp := hf.power
  obtain ⟨p,ps,pc,px⟩ := hf
  let m := map σ g (continuous g)
  let I := (RingHom.ker p).map m
  have := isClosed K I
  let q := Ideal.Quotient.mkₐ K I
  have qs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hr : RingHom.ker p ≤ RingHom.ker (q.comp m) :=
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let i := p.liftOfSurjective ps (q.comp m) hr
  have he (a) : i (p a) = q (m a) :=
    DFunLike.congr_fun (p.liftOfSurjective_comp ps (q.comp m) hr) a
  have hex (s) : q (X s) = i (x s) := by rw [← px, he]; simp [m]
  let j := q.comp (IsScalarTower.toAlgHom K C _)
  have hj : Generates j (fun s => i (x s)) := ⟨q, qs, fun _ => rfl, hex⟩
  refine ⟨.of K _, i,j,?_,hj⟩
  change IsPushout f g i j
  constructor
  · ext a
    rw [AlgHom.comp_apply, ← pc, he]
    simp [m,j]
  intro T _ _ _ _ u v hu hv heq
  let l := aeval v (fun s => u (x s)) (v.bound_of_continuous hv)
    (fun s => (xp s).map u (u.bound_of_continuous hu))
  have lc : Continuous l := continuous_aeval ..
  have leq : l.comp m = u.comp p :=
    algHom_ext (lc.comp (continuous m)) (hu.comp (continuous p))
      (fun a => by simpa [l,m,pc] using DFunLike.congr_fun heq.symm a)
      (by simp [l,m,px])
  have lk : I ≤ RingHom.ker l := by
    refine Ideal.map_le_iff_le_comap.mpr (fun a ha => ?_)
    change l.comp m a = 0
    rw [leq, AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]
  let w := Ideal.Quotient.liftₐ I l (fun _ ha => lk ha)
  have wc : Continuous w := continuous_surjective q qs w lc
  have wi : w.comp i = u := by
    ext b
    obtain ⟨a,rfl⟩ := ps b
    rw [AlgHom.comp_apply, he]
    exact DFunLike.congr_fun leq _
  have wj : w.comp j = v := by
    ext c
    change l (algebraMap C _ _) = _
    simp [l]
  refine ⟨w,⟨wc,wi,wj⟩,?_⟩
  rintro t ⟨tc,ti,tj⟩
  exact hj.ext_cont tc wc (fun _ => DFunLike.congr_fun (tj.trans wj.symm) _)
    (fun _ => DFunLike.congr_fun (ti.trans wi.symm) _)


lemma exists_pushout (f : A →ₐ[K] B) (g : A →ₐ[K] C) :
    ∃ (D : AffinoidAlg K) (i : B →ₐ[K] D) (j : C →ₐ[K] D), IsPushout f g i j := by
  obtain ⟨_,_,hf⟩ := exists_generates f
  obtain ⟨D,i,j,h,-⟩ := exists_pushout_gen f g hf
  exact ⟨D,i,j,h⟩

variable {f : A →ₐ[K] B} {g : A →ₐ[K] C}
  {i : B →ₐ[K] D} {j : C →ₐ[K] D} {U : Set (Berk A)}

lemma IsPushout.base_change_gen (h : IsPushout f g i j) {σ : Type} [Finite σ] {x : σ → B}
    (hf : Generates f x) : Generates j (fun s => i (x s)) := by
  obtain ⟨E,i',j',k,hj⟩ := exists_pushout_gen f g hf
  obtain ⟨e,rfl,rfl⟩ := k.exists_equiv h
  exact hj.map _ e.surjective

lemma IsPushout.of_dom (hf : IsDom U f) (hj : IsDom (Berk.map g ⁻¹' U) j)
    (he : i.comp f = j.comp g) : IsPushout f g i j := by
  obtain ⟨E,i',j',k⟩ := exists_pushout f g
  have hd := k.base_change_dom hf
  let e := hd.equiv hj
  have ej : e.toAlgHom.comp j' = j := DFunLike.ext _ _ (hd.equiv_apply hj)
  have ei : e.toAlgHom.comp i' = i :=
    hf.ext (by rw [he, AlgHom.comp_assoc, k.eqn, ← AlgHom.comp_assoc, ej])
  simpa [ei,ej] using k.of_equiv e


lemma IsDom.exists_pushout (hf : IsDom U f) (hj : IsDom (Berk.map g ⁻¹' U) j) :
    ∃ i : B →ₐ[K] D, IsPushout f g i j := by
  obtain ⟨i,hi⟩ := hf.exists_lift (j.comp g) hj.mem
  exact ⟨i, .of_dom hf hj hi⟩

lemma IsRegion.preimage (h : IsRegion K U) (g : A →ₐ[K] C) :
    IsRegion K (Berk.map g ⁻¹' U) := by
  obtain ⟨_,_,_,k⟩ := exists_pushout h.res g
  exact (k.base_change_dom h.isDom).isRegion

lemma IsRegion.inter {V : Set (Berk A)} (h : IsRegion K U) (k : IsRegion K V) :
    IsRegion K (U ∩ V) := by
  simpa [Set.image_preimage_eq_inter_range,k.isDom.range] using
    k.isDom.image_isRegion (h.preimage k.res)

lemma IsPushout.dense_of_subalgebra (h : IsPushout f g i j) (S : Subalgebra K D)
    (hi : ∀ b, i b ∈ S) (hj : ∀ c, j c ∈ S) : Dense (S : Set D) := by
  obtain ⟨_,_,hf⟩ := exists_generates f
  exact (h.base_change_gen hf).dense_of_subalgebra S hj (fun _ => hi _)

end OAI.AlgebraicGeometry.Langlands.Affinoid
