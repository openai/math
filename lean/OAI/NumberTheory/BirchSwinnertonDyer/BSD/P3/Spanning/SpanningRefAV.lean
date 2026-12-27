module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Results
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.SpanningAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.PlanF.Selmer


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open _root_.CategoryTheory CategoryTheory Limits
open Common Selmer Sequences Raw CRep

variable {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) (p : Nat.Primes) (r : Ref K)
    {i j : ℕ} (h : i ≤ j)

abbrev TC (i : ℕ) := A.torsGalP p i

def raise : TC A p i ⟶ TC A p j := A.galPts.ctorsRaise p h
def lower : TC A p j ⟶ TC A p i := A.galPts.ctorsLower p h

lemma mem_sel {i} (x : (TC A p i).H1) :
    x ∈ A.selmerPowAbs p i r ↔ A.galPts.ctorsObs p i x ∈ A.sha :=
  (A.mem_selmerPowAbs_av ..).trans (A.mem_sha_obs_iff p i r _).symm

def classPull {i j} (f : TC A p i ⟶ TC A p j)
    (hf : ∀ x : classicalSel A p i r, A.galPts.ctorsObs p j (f.H1 x.val) ∈ A.sha) :
    classicalSel A p i r ⟶ classicalSel A p j r :=
  arrow <| (f.H1.toAddMonoidHom.comp (A.selmerPowAbs p i r).subtype.toAddMonoidHom).codRestrict _
    (fun x => (mem_sel ..).mpr (hf x))

def moves : (sequences A p r).Steps where
  up h := classPull A p r (raise A p h) fun x => by
    rw [raise, ctorsObs_raise]
    exact (mem_sel A p r _).mp x.prop
  down h := classPull A p r (lower A p h) fun x => by
    rw [lower, ctorsObs_lower]
    exact A.sha.nsmul_mem ((mem_sel A p r _).mp x.prop) _
  up_pt {i j} h := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    change (raise A p h).H1 (A.kummerPow p i x) = A.kummerPow p j (asc p _ h x)
    induction x using ModPow.induction_on with | _ x =>
    rw [asc_mk]
    exact A.kummerPow_raise p h x)
  down_pt h := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (A.kummerPow_lower p h x)
  up_obs {i j} h := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Subtype.ext (by
      change (A.selmerPowObs p j r _).val.val = (A.selmerPowObs p i r x).val.val
      rw [GS.selmerPowObs_val, GS.selmerPowObs_val]
      exact A.galPts.ctorsObs_raise p h x.val))
  down_obs {i j} h := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Subtype.ext (by
      change (A.selmerPowObs p i r _).val.val = p.val^(j-i) • (A.selmerPowObs p j r x).val.val
      rw [GS.selmerPowObs_val, GS.selmerPowObs_val]
      exact A.galPts.ctorsObs_lower p h x.val))

variable {A p} {S : Finset Nat.Primes} (ready : Ready A p S)

/-- Coefficient map descended from the absolute group. -/
abbrev desc (f : TC A p i ⟶ TC A p j) : ready.coeff i ⟶ ready.coeff j :=
  ⟨(f.descend (ready.unram_tors i) (ready.unram_tors j)).ab⟩

lemma desc_inf (f : TC A p i ⟶ TC A p j) (x : (ready.coeff i).obj.H1) :
    ready.inflate j ((desc ready f).hom.H1 x) = f.H1 (ready.inflate i x) := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective x
  rfl

abbrev pinAux (i : ℕ) : classicalSel A p i r ⟶ (ready.coeff i).obj.H 1 :=
  inv (ready.inflateSel i r) ≫ (ready.kummer i r).incl
def pin (i : ℕ) : (sequences A p r).sel i ⟶ (ready.coeff i).obj.H 1 := pinAux r ready i

lemma inf_pin (i : ℕ) (x : classicalSel A p i r) :
    ready.inflate i ((ready.coeff i).obj.h1Equiv (pin r ready i x)) = x.val := by
  change ready.inflate i ((ready.coeff i).obj.h1Equiv (pinAux r ready i x)) = _
  rw [pinAux, ConcreteCategory.comp_apply, Condition.incl_class, ← Ready.inflateSel_apply,
    ← ConcreteCategory.comp_apply, IsIso.inv_hom_id]
  rfl

def Induces (f : TC A p i ⟶ TC A p j) (a : (sequences A p r).Pass i j) : Prop :=
  ∀ x : classicalSel A p i r, (a.mid x).val = f.H1 x.val

lemma pin_nat {f : TC A p i ⟶ TC A p j} {a : (sequences A p r).Pass i j}
    (hf : Induces r f a) :
    pin r ready i ≫ (desc ready f).hom.H 1 = a.mid ≫ pin r ready j := by
  apply ConcreteCategory.hom_ext
  intro x
  apply (ready.coeff j).obj.h1Equiv.injective
  apply ready.injective_inflate
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h1Equiv_natural,
    desc_inf, inf_pin, inf_pin]
  exact (hf x).symm

variable (A p) in
lemma raise_induces : Induces r (raise A p h) ((moves A p r).rise h) :=
  fun _ => rfl

variable (A p) in
lemma lower_induces : Induces r (lower A p h) ((moves A p r).fall h) :=
  fun _ => rfl

def tuck (i : ℕ) (x : (ready.coeff i).obj.invariants) : A.galPts.invariants :=
  ⟨x.val.val, fun σ => congrArg Subtype.val (x.prop (GalS.proj K S σ))⟩

def fixed (i : ℕ) : (ready.coeff i).obj.invariants ≃+ layer p A.galPts.invariants i where
  toFun x := ⟨tuck ready i x, ntors.mem_iff.mpr (Subtype.ext (ntors.mem_iff.mp x.val.prop))⟩
  invFun x := ⟨⟨x.val.val, ntors.mem_iff.mpr (congrArg Subtype.val (ntors.mem_iff.mp x.prop))⟩, by
    intro g
    obtain ⟨σ, rfl⟩ := GalRam.proj_surjective K S g
    exact Subtype.ext (x.val.prop σ)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def ntEq {M N : Type} [AddCommGroup M] [AddCommGroup N] (n : ℕ) (e : M ≃+ N) :
    ntors M n ≃+ ntors N n where
  __ := ntors.map n e.toAddMonoidHom
  invFun := ntors.map n e.symm.toAddMonoidHom
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

/-- Degree zero classical cohomology identifies with rational torsion. -/
def fixedIso (i : ℕ) : (ready.coeff i).obj.H 0 ≅ boxT p (A.pts K) i :=
  ((ready.coeff i).obj.h0Equiv.trans ((fixed ready i).trans
    (ntEq _ A.galPointEquiv.symm)).toIntLinearEquiv).toModuleIso

section
variable {C : Type*} [Category* C] [Abelian C] (D : Screen (sequences A p r) C)

/-- Compare the arrow on kernels with one specified on H¹. -/
lemma compare_kernel
    {X Y : C} {inc : D.K i ⟶ X} {inc' : D.K j ⟶ Y}
    {al : D.W.obj ((ready.coeff i).obj.H 1) ⟶ X}
    {al' : D.W.obj ((ready.coeff j).obj.H 1) ⟶ Y}
    (ha : (D.iso i).hom ≫ inc = D.W.map (pin r ready i) ≫ al)
    (hb : (D.iso j).hom ≫ inc' = D.W.map (pin r ready j) ≫ al')
    {f : TC A p i ⟶ TC A p j} {a : (sequences A p r).Pass i j} (hf : Induces r f a)
    {k : X ⟶ Y} (hk : al ≫ k = D.W.map ((desc ready f).hom.H 1) ≫ al') :
    D.kMap a ≫ inc' = inc ≫ k := by
  rw [← cancel_epi (D.iso i).hom, Screen.kMap]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hb]
  rw [← Category.assoc _ inc, ha, Category.assoc, hk,
    ← Category.assoc, ← Category.assoc _ (D.W.map ((desc ready f).hom.H 1)),
    ← Functor.map_comp, ← Functor.map_comp, pin_nat r ready hf]

lemma recovery_iso {H : C} (e : D.W.obj ((ready.coeff 1).obj.H 0) ≅ H) :
    D.Recovery (moves A p r) H :=
  have := A.mordellWeil K
  D.recovery _ ⟨by infer_instance, ⟨e.symm ≪≫ D.W.mapIso (fixedIso ready 1)⟩⟩

end
open _root_.HomologicalComplex HomologicalComplex
variable {C : P4.Context} {D : Sheet C} {X : Atlas K S} {J : Finset ℝ}

section
variable (cmp : X.Comparison D J) (hJ : 2 ≤ J.card)
    (codes : ∀ n, (ready.kummer n X.ref).Codes)

abbrev actualIncl (i : ℕ) :
    (actual cmp hJ ready codes).K i ⟶ (X.mero D J (ready.coeff i)).homology 1 :=
  kernel.ι _

lemma actual_pin (i : ℕ) :
    ((actual cmp hJ ready codes).iso i).hom ≫ actualIncl ready cmp hJ codes i =
      D.PW.map (pin X.ref ready i) ≫ X.meroAlpha D J _ 1 := by
  refine ((classical_comparison ready i cmp hJ (codes i)).iso_hom_ι).trans ?_
  unfold kummerEval Selmer.eval
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

/-- Use with `raise_induces` and `lower_induces`: up and down arrows of
kernels are exactly the ones induced by coefficient change. Recall arrows
modulo marks descend from these by `Screen.π_push`. -/
theorem actual_arrow {f : TC A p i ⟶ TC A p j} {a : (sequences A p X.ref).Pass i j}
    (hf : Induces X.ref f a) :
    (actual cmp hJ ready codes).kMap a ≫ actualIncl ready cmp hJ codes j =
      actualIncl ready cmp hJ codes i ≫
        homologyMap ((X.meroFunctor D J).map (desc ready f)) 1 :=
  compare_kernel X.ref ready _ (actual_pin ready cmp hJ codes i)
    (actual_pin ready cmp hJ codes j) hf (X.meroAlpha_naturality D J _ _)

theorem actual_recovery :
    (actual cmp hJ ready codes).Recovery (moves A p X.ref)
      ((X.mero D J (ready.coeff 1)).homology 0) := by
  have := (cmp.mero _ (ready.admissible 1)).iso 0 (by unfold localRange; omega)
  exact recovery_iso X.ref ready _ (@asIso _ _ _ _ (X.meroAlpha D J _ 0) this)

end

open scoped Formal.Lengths
variable (cmp : X.FComparison D J) (hJ : 2 ≤ J.card)
    (codes : ∀ n, (ready.kummer n X.ref).Codes)

/-- Spanning test screen with formal interiors. -/
def formal : Screen (sequences A p X.ref) (Formal.PIP C) where
  W := D.PWC .f
  len := D.nlenF
  norm M _ e := (D.measuresF.reads M inferInstance _ e.symm).2
  K n := kernel (PlanF.test X D J (codes n))
  iso n := (PlanF.classical_comparison ready n cmp hJ (codes n)).iso

lemma formal_len_ok {Y : Formal.PIP C}
    (hy : (formal ready cmp hJ codes).Measured Y) : SharedCat.FinLen Y := by
  obtain ⟨M, hM, ⟨e⟩⟩ := hy
  exact (D.measuresF.reads M inferInstance _ e.symm).1

abbrev formalIncl (i : ℕ) :
    (formal ready cmp hJ codes).K i ⟶ (X.meroC .f D J (ready.coeff i)).homology 1 :=
  kernel.ι _

lemma formal_pin (i : ℕ) :
    ((formal ready cmp hJ codes).iso i).hom ≫ formalIncl ready cmp hJ codes i =
      (D.PWC .f).map (pin X.ref ready i) ≫ X.meroAlphaC .f D J _ 1 := by
  refine ((PlanF.classical_comparison ready i cmp hJ (codes i)).iso_hom_ι).trans ?_
  unfold PlanF.kummerEval PlanF.eval
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

/-- Use with `raise_induces` and `lower_induces`: up and down arrows of
kernels are exactly the ones induced by coefficient change. Recall arrows
modulo marks descend from these by `Screen.π_push`. -/
theorem formal_arrow {f : TC A p i ⟶ TC A p j} {a : (sequences A p X.ref).Pass i j}
    (hf : Induces X.ref f a) :
    (formal ready cmp hJ codes).kMap a ≫ formalIncl ready cmp hJ codes j =
      formalIncl ready cmp hJ codes i ≫
        homologyMap ((X.meroFunctorC .f D J).map (desc ready f)) 1 :=
  compare_kernel X.ref ready _ (formal_pin ready cmp hJ codes i)
    (formal_pin ready cmp hJ codes j) hf (X.meroAlpha_naturalityC .f D J _ _)

theorem formal_recovery :
    (formal ready cmp hJ codes).Recovery (moves A p X.ref)
      ((X.meroC .f D J (ready.coeff 1)).homology 0) := by
  have := (cmp.mero _ (ready.admissible 1)).iso 0 (by unfold shortRange; omega)
  exact recovery_iso X.ref ready _ (@asIso _ _ _ _ (X.meroAlphaC .f D J _ 0) this)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
