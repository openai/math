module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.Divisor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.AC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac

open Common CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Sch.proper_curve Sch.integral_curve Sch.smooth_dim_curve

section RigidityPart

open Sch

variable {K : Type} [Field K] [IsAlgClosed K] {X : Sch K} [X.IsCurve]
variable {o : X.pts K} {A B : AV K} {j : X ⟶ A.space}

namespace Witness

omit [IsAlgClosed K] in
lemma pointed (h : Witness o A j) : j.app (.id K) o = (0 : A.pts K) := by
  obtain ⟨-,e,he⟩ := h
  exact e.injective (by rw [map_zero]; exact (he o).trans (jac_self o))

omit [IsAlgClosed K] in
lemma equiv_pow {n : ℕ} (e : A.pts K ≃+ pic0 X) (he : ∀ x, e (j.app _ x) = jac o x)
    (p : Fin n → X.pts K) :
    e ((powSum j n).app _ p) = ∑ i, jac o (p i) := by
  change e (∑ i, (show A.pts K from j.app _ (p i))) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => he _

lemma spans (h : Witness o A j) {g} (hg : g = X.genus) :
    Function.Surjective ((powSum j g).app (.id K)) := by
  obtain ⟨-,e,he⟩ := h
  intro z
  obtain ⟨p,hp⟩ := onto o hg (e z)
  exact ⟨p, e.injective ((equiv_pow e he p).trans hp)⟩

omit [IsAlgClosed K] in
lemma pow_proper (n : ℕ) : IsProper (powSum j n).scheme.left := by
  let f := powSum j n
  have : IsProper (f.scheme.left ≫ A.scheme.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp f.scheme.left A.scheme.hom

lemma onto_pow (h : Witness o A j) {g} (hg : g = X.genus) :
    Surjective (powSum j g).scheme.left := by
  have := pow_proper (j := j) g
  refine ⟨fun y => closure_minimal ?_ (powSum j g).scheme.left.isClosedMap.isClosed_range
    (dense_support y)⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨p,rfl⟩ := h.spans hg z
  exact ⟨_,(support_app _ _).symm⟩

variable (β : X ⟶ B.space) (f : B.Hom A)

omit [IsAlgClosed K] [X.IsCurve] in
lemma square (e : β ≫ f.space = j) (n : ℕ) :
    powSum β n ≫ f.space = powSum j n := by
  subst j
  ext _ _ i p
  change f.app i (∑ l, (show B.pt i from β.app _ (p l))) = _
  rw [map_sum]
  rfl

private theorem through {U V W : Scheme.{0}} (i : U ⟶ V) (q : V ⟶ W) [IrreducibleSpace V]
    [LocallyQuasiFinite q] [IsProper i] (h : Surjective (i ≫ q)) :
    Surjective i := by
  obtain ⟨x,hx⟩ := h.surj (q (genericPoint V))
  have he : i x = genericPoint V := by
    by_contra hn
    exact (Dimension.strictMono q (Dimension.lt (genericPoint_specializes _) hn)).ne hx
  exact ⟨fun y => (genericPoint_specializes y).mem_closed i.isClosedMap.isClosed_range ⟨x,he⟩⟩

/-- A lift of j through an abelian variety of dimension at most g is
necessarily an isomorphic copy. -/
lemma rigidity [CharZero K] (h : Witness o A j)
    (e : β ≫ f.space = j) (le : B.dim ≤ X.genus) : IsIso f := by
  let g := X.genus
  have both : Surjective ((powSum β g).scheme.left ≫ f.scheme.left) := by
    change Surjective (_ ≫ f.space.scheme.left)
    rw [← Over.comp_left, ← scheme_comp, square β f e]
    exact h.onto_pow rfl
  have hf : f.IsFiniteIsogeny := f.finiteIsogeny_iff_surj.mpr
    ⟨⟨Function.Surjective.of_comp (g := (powSum β g).scheme.left) both.surj⟩,
      le.trans_eq h.1.symm⟩
  have := hf.finite
  have := pow_proper (j := β) g
  have := B.toGS.integral_of_smooth_conn
  have := A.toGS.integral_of_smooth_conn
  have := through _ _ both
  obtain ⟨z,hz⟩ := exists_wide o (rfl : g = _)
  obtain ⟨p,hp⟩ := onto o (rfl : g = _) z
  subst z
  let y : B.pts K := (powSum β g).app _ p
  obtain ⟨-,e',he'⟩ := h
  have comm (q : Fin g → X.pts K) :
      e' (f.app _ ((powSum β g).app _ q)) = ∑ i, jac o (q i) := by
    change e' ((powSum β g ≫ f.space).app _ q) = _
    rw [square β f e, equiv_pow _ he']
  have singleton (x : B.pts K) (hx : f.app _ x = f.app _ y) : x = y := by
    obtain ⟨q,rfl⟩ := surjective_app_ac (powSum β g) (.id K) x
    obtain ⟨σ,hσ⟩ := wide_perm o (q := q) (by rw [← comm, ← comm]; exact congrArg _ hx.symm) hz
    refine (Equiv.sum_comp σ (fun i => (show B.pts K from β.app _ (q i)))).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun hσ i)
  have zero (x : (GS.ker f).pt (.id K)) : x = 0 := by
    have hh : f.app _ x.val = 0 := x.property
    have := singleton (x.val + y) (by erw [map_add, hh, zero_add])
    exact Subtype.ext (add_right_cancel (this.trans (zero_add y).symm))
  have : Subsingleton ((GS.ker f).pt (.id K)) :=
    ⟨fun x x' => (zero x).trans (zero x').symm⟩
  obtain ⟨n,hn⟩ := hf.card_ker_mul (.id K) 1
  exact hf.isIso_iff.mpr (by rw [← hn, one_pow, mul_one]; exact Nat.card_unique)

end Witness

end RigidityPart

section DescendPart

open Sch


variable {K L : Type} [Field K] [Field L] {X : Sch K} [X.IsCurve]

section

variable [Algebra K L] [Algebra.IsAlgebraic K L] [CharZero K]

private theorem lift (J : AV L) (j : X.bc (algebraMap K L) ⟶ J.space) :
    ∃ (A : AV K) (f : X ⟶ A.space) (v : (A.bc (algebraMap K L)).Hom J),
      f.bc (algebraMap K L) ≫ v.space = j := by
  obtain ⟨F,_,G,_,⟨e⟩⟩ := GS.descend_finite K J.toGS
  have := GS.IsAV.of_iso e
  have := GS.IsAV.of_bc G (algebraMap F L)
  obtain ⟨E,_,h,w,hw⟩ := Sch.exists_hom_finite (F := F)
    (X := X.bc (algebraMap K F)) (Y := G.space) (j ≫ e.inv.space)
  let D : AV E := ⟨G.bc (IntermediateField.inclusion h).toRingHom, inferInstance⟩
  change X.bc (algebraMap K E) ⟶ D.space at w
  let f : X ⟶ (D.res K).space := (Sch.resAdj X D.space) w
  have hf : f.bc (algebraMap K E) ≫ (D.resEval K).space = w :=
    (Sch.resAdj X D.space).symm_apply_apply w
  refine ⟨D.res K, f, (D.resEval K).bc (algebraMap E L) ≫ e.hom, ?_⟩
  change (f.bc (algebraMap K E) ≫ (D.resEval K).space).bc (algebraMap E L) ≫ e.hom.space = _
  rw [hf]
  replace hw : w.bc (algebraMap E L) = j ≫ e.inv.space := hw
  erw [hw, Category.assoc]
  change j ≫ (e.inv ≫ e.hom).space = j
  rw [e.inv_hom_id]
  rfl

private theorem based_lift (o : X.pts K) (J : AV L) (j : X.bc (algebraMap K L) ⟶ J.space)
    (hj : j.app (.id L) (X.map (algebraMap K L) rfl o) = (0 : J.pts L)) :
    ∃ (A : AV K) (f : X ⟶ A.space) (v : (A.bc (algebraMap K L)).Hom J),
      f.app (.id K) o = (0 : A.pts K) ∧ f.bc (algebraMap K L) ≫ v.space = j := by
  obtain ⟨A,f,v,rfl⟩ := lift J j
  let f' : X ⟶ A.space := {
    app a x := (show A.pt a from f.app _ x) - (show A.pt a from f.app _ (X.map a rfl o))
    naturality i h x := by
      rw [f.naturality, ← X.map_map_eq h, f.naturality]
      exact (map_sub (A.toGS.map i h) ..).symm }
  refine ⟨A,f',v,?_,?_⟩
  · dsimp [f']; rw [map_id, sub_self]
  let j := f.bc (algebraMap K L) ≫ v.space
  ext S _ a x
  have z : j.app a (X.map (a.comp (algebraMap K L)) rfl o) = (0 : J.pt a) := by
    have e := j.naturality (f := .id L) a rfl (X.map (algebraMap K L) rfl o)
    unfold j at e
    rw [hj] at e
    erw [X.map_map] at e
    exact e.trans (map_zero (J.toGS.map a rfl))
  exact (map_sub (v.app a) ..).trans (sub_eq_self.mpr z)

end

def Good (o : X.pts K) (A : AV K) (f : X ⟶ A.space) (a : K →+* L) : Prop :=
  Witness (X := X.bc a) (X.map a rfl o) (A.bc a) (f.bc a)

theorem good [Algebra K L] [Algebra.IsAlgebraic K L]
    [CharZero K] [CharZero L] [IsAlgClosed L] (o : X.pts K) :
    ∃ (A : AV K) (f : X ⟶ A.space),
      f.app (.id K) o = (0 : A.pts K) ∧ Good o A f (algebraMap K L) := by
  let a := algebraMap K L
  obtain ⟨J,j,hj⟩ := ac (X := X.bc a) (X.map a rfl o)
  obtain ⟨D,g,v,hg,eg⟩ := based_lift o J j hj.pointed
  obtain ⟨A,f,u,hf,rfl,d⟩ := bound o D g hg
  refine ⟨A,f,hf,?_⟩
  let w : (A.bc a).Hom J := u.bc a ≫ v
  change f.bc a ≫ w.space = j at eg
  have : IsIso w := hj.rigidity _ _ eg
    (by erw [GS.dim_bc, genus_bc]; exact d)
  obtain ⟨d',e,he⟩ := hj
  refine ⟨(GS.dim_iso (asIso w)).trans d', (AddEquiv.ofBijective _
    ((GS.isIso_iff_app w).mp inferInstance (algebraMap L L))).trans e, ?_⟩
  intro x
  rw [← eg] at he
  exact he x

end DescendPart

section UniversalPart

open Sch


variable {K : Type} [Field K] [CharZero K] {X : Sch K} [X.IsCurve]


section

variable {o : X.pts K} {A : AV K} {j : X ⟶ A.space}
variable {L : Type} [Field L] [IsAlgClosed L] [CharZero L] {i : K →+* L}

lemma universal (h : Good o A j i) (ho : j.app (.id K) o = (0 : A.pts K))
    (B : AV K) (f : X ⟶ B.space) (hf : f.app (.id K) o = (0 : B.pts K)) :
    ∃! g : A.Hom B, j ≫ g.space = f := by
  obtain ⟨D,β,g,-,hg,le⟩ := bound o (A.prod B) (prodLift j f) (Prod.ext ho hf)
  let r : D.Hom A := g ≫ GS.prodFst _ _
  let t : D.Hom B := g ≫ GS.prodSnd _ _
  have er : β ≫ r.space = j :=
    by exact (congrArg (· ≫ prodFst A.space B.space) hg : _ = prodLift j f ≫ _)
  have et : β ≫ t.space = f :=
    by exact (congrArg (· ≫ prodSnd A.space B.space) hg : _ = prodLift j f ≫ _)
  have : IsIso (r.bc i) := Witness.rigidity (B := D.bc i) (β.bc i) _ h
    (congrArg (fun b : X ⟶ A.space => b.bc i) er)
    (by erw [GS.dim_bc, genus_bc]; exact le)
  have := GS.isIso_of_bc r i
  let g₀ : A.Hom B := inv r ≫ t
  have h₀ : j ≫ g₀.space = f := by
    rw [← er]
    change β ≫ (r ≫ inv r ≫ t).space = _
    rwa [IsIso.hom_inv_id_assoc]
  refine ⟨g₀,h₀, fun g' h' => GS.hom_ext_ac (a := i) (fun x => ?_)⟩
  obtain ⟨p,rfl⟩ := Witness.spans h rfl x
  change g'.app i (∑ n, (show A.pt i from j.app i (p n))) =
    g₀.app i (∑ n, (show A.pt i from j.app i (p n)))
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun n _ =>
    congrArg (fun a : X ⟶ B.space => a.app i (p n)) (h'.trans h₀.symm)

end

public theorem main_result (X : Sch K) [X.IsCurve] (o : X.pts K) :
    ∃ (A : AV K) (j : X ⟶ A.space),
      j.app (.id K) o = (0 : A.pts K) ∧
      A.dim = X.genus ∧
      (∀ (B : AV K) (f : X ⟶ B.space), f.app (.id K) o = (0 : B.pts K) →
        ∃! h : A.Hom B, j ≫ h.space = f) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (i : K →+* L) (x : A.pt i),
        ∃ p : Fin X.genus → X.pt i, (∑ m, (show A.pt i from j.app i (p m))) = x := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨A,j,ho,h⟩ := good (L := AlgebraicClosure K) o
  refine ⟨A,j,ho, ?_, universal h ho, ?_⟩
  · exact (GS.dim_bc A.toGS i).symm.trans (h.1.trans (genus_bc i))
  · intro L _ _ a x
    have := Witness.pow_proper (j := j) X.genus
    have : Surjective (powSum j X.genus).scheme.left :=
      descend_left (@Surjective) (ff_field i) _ (Witness.onto_pow h (genus_bc i).symm)
    exact surjective_app_ac (powSum j X.genus) a x

end UniversalPart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac
