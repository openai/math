module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Map
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Products
import OAI.NumberTheory.BSD.RADCOM.EC.H.Raw
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid
import Mathlib.RingTheory.Finiteness.Basic

/-! # Degree-zero cohomology -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Cech

variable (V : Bundle X m) {T : ι → X.Sub}

lemma meet_one_covers (h : Covers T) :
    Covers (fun w : Word ι 1 => meet T w) := by
  intro R x
  obtain ⟨i,hi⟩ := h x
  exact ⟨fun _ => i, fun _ => hi⟩

lemma zSection_inj (h : Covers T) : Injective (zSection V T) := by
  intro s t e
  refine Subtype.ext (Mat.fn_ext ?_)
  intro R x
  obtain ⟨w,hx⟩ := meet_one_covers h x
  exact congrArg (fun z => read z.val w x hx) e

private lemma glue_aux (z : (complex V T).Z 0) (w : Word ι 2)
    {R} (x : X R) (hx : meet T w x) :
    read z.val (Fin.tail w) x (meet_anti T (range_tail w) x hx) =
      read z.val (Coeff.fst w) x (meet_anti T (Coeff.range_fst w) x hx) := by
  have e := ((cf V T).δ_one z.val w).symm.trans (congrFun z.property w)
  exact congrArg (fun a => a.val.map (Fn.eval (X := (meet T w).space) ⟨x,hx⟩))
    (sub_eq_zero.mp e)

private lemma glue_eq (z : (complex V T).Z 0) (u v : Word ι 1)
    {R} (x : X R) (hu : meet T u x) (hv : meet T v x) :
    read z.val u x hu = read z.val v x hv := by
  let w := cons (v 0) u
  have hw : meet T w x := by rw [meet_cons]; exact ⟨hv 0,hu⟩
  have hu' : Fin.tail w = u := Fin.tail_cons ..
  have hv' : Coeff.fst w = v := by
    funext j
    rw [show j = 0 by exact Subsingleton.elim ..]
    simp [Coeff.fst,w,cons]
  clear_value w
  subst u; subst v
  exact glue_aux V z w x hw

lemma zSection_surj [Finite ι] (h : Covers T) : Surjective (zSection V T) := by
  intro z
  choose w hw using fun (R) (x : X R) => meet_one_covers h x
  let s : Matrix m Unit X.Fn :=
    Mat.fn fun {R} x => read z.val (w R x) x (hw R x)
  have e (u : Word ι 1) : s.map (meet T u).ι.comap = (z.val u).val :=
    Mat.fn_ext fun x => glue_eq V z _ _ x.1 (hw _ _) x.2
  have hs : s ∈ V.sects := by
    apply Bundle.mem_hom_of_cover (fun u : Word ι 1 => meet T u) (meet_one_covers h)
    intro u; rw [e]; exact (z.val u).property
  exact ⟨⟨s,hs⟩, Subtype.ext (funext fun u => Subtype.ext (e u))⟩

lemma cSection_bijective_of_covers [Finite ι] (h : Covers T) :
    Bijective (cSection V T) := by
  rw [show cSection V T = (cl V T 0).comp (zSection V T) from LinearMap.ext cSection_eq]
  change Bijective ((cl V T 0) ∘ (zSection V T))
  exact Bijective.comp ⟨cl_inj_zero,cl_surj⟩ ⟨zSection_inj V h,zSection_surj V h⟩

lemma cSection_bijective (h : BasicCover T) : Bijective (cSection V T) :=
  have := h.finite
  cSection_bijective_of_covers V h.covers

lemma ref_bijective_zero {S : κ → X.Sub} (h : BasicCover T) (k : BasicCover S)
    {g : κ → ι} (e : Refines S T g) : Bijective (cRef V e 0) := by
  apply ((cSection_bijective V h).of_comp_iff _).mp
  rw [show cRef V e 0 ∘ cSection V T = cSection V S from funext (ref_section e)]
  exact cSection_bijective V k

lemma toH_cSection [X.Admissible] (h : BasicCover T) (s : V.sects) :
    toH V T 0 (cSection V T s) = V.toH0 s := by
  have hr := ref_bijective_zero V (basic_sum h (basic_fam X)) h (.inl T (fam X))
  rw [← ref_section (.inl T (fam X))]
  exact ((comparison V T 0).spec hr _).trans (ref_section _ _)

end Cech

namespace Bundle
variable (V : Bundle X m)

lemma toH0_bijective [X.Admissible] : Bijective V.toH0 :=
  Cech.cSection_bijective V (Cech.basic_fam X)

/-- The natural isomorphism from sections to degree-zero cohomology. -/
def equivH0 [X.Admissible] : V.sects ≃ₗ[A] V.H 0 :=
  LinearEquiv.ofBijective V.toH0 V.toH0_bijective

lemma equivH0_apply [X.Admissible] (s : V.sects) : V.equivH0 s = V.toH0 s := rfl

lemma Hpull_toH0 [X.Admissible] [Y.Admissible] (u : Y ⟶ X) (s : V.sects) :
    V.Hpull u 0 (V.toH0 s) = (V.pull u).toH0 (V.Γpull u s) := by
  refine ((pullModel V u 0).eqn (Cech.cSection _ _ s)).trans ?_
  rw [Cech.pull_section, Cech.toH_cSection _ (Cech.basic_pull (Cech.basic_fam X) u)]

lemma Hbase_toH0 [X.Admissible] (φ : A →+* B) (s : V.sects) :
    V.Hbase φ 0 (V.toH0 s) = (V.base φ).toH0 (V.Γbase φ s) := by
  refine ((baseModel V φ 0).eqn (Cech.cSection _ _ s)).trans ?_
  rw [Cech.base_section, Cech.toH_cSection _ (Cech.basic_base (Cech.basic_fam X) φ)]

lemma isBC_Hbase_zero_iff [X.Admissible] (φ : A →+* B) :
    IsBC (V.Hbase φ 0) ↔ IsBC (V.Γbase φ) := by
  refine ⟨fun h => h.square V.equivH0.symm.toLinearMap (V.base φ).equivH0.symm.toLinearMap
      ?_ V.equivH0.symm.bijective (V.base φ).equivH0.symm.bijective,
    fun h => h.square V.toH0 (V.base φ).toH0 (fun s => (V.Hbase_toH0 φ s).symm)
      V.toH0_bijective (V.base φ).toH0_bijective⟩
  intro x; obtain ⟨s,rfl⟩ := V.equivH0.surjective x
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [equivH0_apply,Hbase_toH0,← equivH0_apply,LinearEquiv.symm_apply_apply]

variable {V} [X.Admissible]

lemma GoodBaseChange.finite_sects (h : V.GoodBaseChange) : Module.Finite A V.sects :=
  (Module.Finite.equiv_iff V.equivH0).mpr (h.finite _)

lemma GoodBaseChange.projective_sects (h : V.GoodBaseChange) : Module.Projective A V.sects :=
  have := h.projective 0
  Module.Projective.of_equiv V.equivH0.symm

lemma GoodBaseChange.bc_sects (h : V.GoodBaseChange) (φ : A →+* B) : IsBC (V.Γbase φ) :=
  (V.isBC_Hbase_zero_iff φ).mp (h.bc φ _)

end Bundle

namespace Line
variable (L : Line X) [X.Admissible]

lemma toH0_bijective : Bijective L.toH0 :=
  L.bundle.toH0_bijective.comp L.sectsEquiv.bijective

def equivH0 : L.sects ≃ₗ[A] L.H 0 :=
  LinearEquiv.ofBijective _ L.toH0_bijective

lemma equivH0_apply (s : L.sects) : L.equivH0 s = L.toH0 s := rfl

lemma Hpull_toH0 [Y.Admissible] (u : Y ⟶ X) (s : L.sects) :
    L.Hpull u 0 (L.toH0 s) = (L.pull u).toH0 (L.Γpull u s) :=
  L.bundle.Hpull_toH0 u (L.sectsEquiv s)

lemma Hbase_toH0 (φ : A →+* B) (s : L.sects) :
    L.Hbase φ 0 (L.toH0 s) = (L.base φ).toH0 (L.Γbase φ s) :=
  L.bundle.Hbase_toH0 φ (L.sectsEquiv s)

lemma isBC_Hbase_zero_iff (φ : A →+* B) :
    IsBC (L.Hbase φ 0) ↔ IsBC (L.Γbase φ) := by
  refine ⟨fun h => h.square L.equivH0.symm.toLinearMap (L.base φ).equivH0.symm.toLinearMap
      ?_ L.equivH0.symm.bijective (L.base φ).equivH0.symm.bijective,
    fun h => h.square L.toH0 (L.base φ).toH0 (fun s => (L.Hbase_toH0 φ s).symm)
      L.toH0_bijective (L.base φ).toH0_bijective⟩
  intro x; obtain ⟨s,rfl⟩ := L.equivH0.surjective x
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [equivH0_apply,Hbase_toH0,← equivH0_apply,LinearEquiv.symm_apply_apply]

variable {L}

lemma GoodBaseChange.finite_sects (h : L.GoodBaseChange) : Module.Finite A L.sects :=
  (Module.Finite.equiv_iff L.equivH0).mpr (h.finite _)

lemma GoodBaseChange.projective_sects (h : L.GoodBaseChange) : Module.Projective A L.sects :=
  have := h.projective 0
  Module.Projective.of_equiv L.equivH0.symm

lemma GoodBaseChange.bc_sects (h : L.GoodBaseChange) (φ : A →+* B) : IsBC (L.Γbase φ) :=
  (L.isBC_Hbase_zero_iff φ).mp (h.bc φ _)

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
