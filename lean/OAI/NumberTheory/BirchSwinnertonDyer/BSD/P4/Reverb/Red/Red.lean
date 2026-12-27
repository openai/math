module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reductions
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.ProZero

/-!
# Reduction quasi-isomorphism

`Red.quasi`: given

* a complex K over ℤp with finite type cohomology in each degree,
* reductions Vₙ of K,
* a spread (exact amplification),

the natural map from the amplification of K into the limit
of W(Vₙ) is a quasi-isomorphism. On cohomology this is pro-UCT
followed by Milnor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

namespace Red

open Opposite Tower

variable {A : Type*} [Category* A] [Abelian A] {p : Nat.Primes}

/-- The wire as a functor of ℤp-modules. -/
abbrev wire (p : Nat.Primes) (W : ModuleCat.{0} ℤ ⥤ A) := forgetAb ℤ_[p] ⋙ W

variable [HasCountableLimits A] {W : ModuleCat.{0} ℤ ⥤ A} (u : Spread p W)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section
variable {X X' Y Y' : ModuleCat.{0} ℤ_[p]}

def Killed (X : ModuleCat.{0} ℤ_[p]) (n : ℕ) : Prop := ∀ x : X, p.val ^ n • x = 0

/-- Reduction component. -/
def μ {n} (f : X ⟶ Y) (h : Killed Y n) : u.U.obj X ⟶ (wire p W).obj Y :=
  u.ρ.app X ≫ amp.π W X n ≫ (wire p W).map (modPowTower.descend f (fun _ => h _))

@[reassoc]
lemma natural {n : ℕ} (f : X ⟶ Y) (g : X' ⟶ Y') (h : Killed Y n) (k : Killed Y' n)
    (a : X ⟶ X') (b : Y ⟶ Y') (e : f ≫ b = a ≫ g) :
    μ u f h ≫ (wire p W).map b = u.U.map a ≫ μ u g k := by
  unfold μ
  rw [Category.assoc, u.ρ.naturality_assoc, amp.map_π_assoc, Category.assoc,
    ← (wire p W).map_comp,
    ← Functor.comp_map, ← (wire p W).map_comp]
  congr 3
  rw [← cancel_epi (modPowTower.π X n), modPowTower.π_descend_assoc, e,
    modPowTower.π_map_assoc, modPowTower.π_descend]

@[reassoc]
lemma comm {n m : ℕ} (t : op n ⟶ op m)
    (f : X ⟶ Y) (g : X ⟶ Y') (h : Killed Y n) (k : Killed Y' m)
    (b : Y ⟶ Y') (e : f ≫ b = g) :
    μ u f h ≫ (wire p W).map b = μ u g k := by
  unfold μ
  rw [Category.assoc, Category.assoc, ← amp.transition_assoc W X t,
    ← (wire p W).map_comp,
    ← Functor.comp_map, ← (wire p W).map_comp]
  congr 3
  rw [← cancel_epi (modPowTower.π X n), modPowTower.π_descend_assoc, e,
    modPowTower.π_transition_assoc, modPowTower.π_descend]

@[reassoc]
lemma point {n : ℕ} (f : X ⟶ Y) (h : Killed Y n) (x : X)
    {M : ModuleCat.{0} ℤ} (b : (forgetAb ℤ_[p]).obj Y ⟶ M)
    (g : P3.CoeffMod.cyc (p.val ^ n) ⟶ M)
    (e : b (f x) = g (1 : ZMod (p.val ^ n))) :
    u.root.hom ≫ u.U.map (vector x) ≫ μ u f h ≫ W.map b =
      lamp.π p W n ≫ W.map g := by
  rw [μ, Category.assoc, u.ρ.naturality_assoc, Spread.root_hom_app_assoc,
    Category.assoc, amp.map_π_assoc,
    ← lampAmp_hom_rootProj_assoc]
  congr 1
  rw [Functor.comp_map, ← W.map_comp, ← W.map_comp]
  apply amp.root_test
  rw [← Category.assoc, ← Functor.map_comp, ConcreteCategory.comp_apply, ← e]
  congr 1
  change (((modPowTower p).map (vector x)).app (op n) ≫
    modPowTower.descend f (fun _ => h _)) (modPowTower.π (amp.rootUnit p) n (1:ℤ_[p])) = f x
  rw [← ConcreteCategory.comp_apply, modPowTower.π_map_assoc, modPowTower.π_descend,
    ConcreteCategory.comp_apply, vector_one]

end

variable {K : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
  {V : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ} (r : Reductions K V)

include r in
lemma killed (n i) : Killed ((V.obj (op n)).X i) n := by
  intro x
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  exact (r.isRed n).killed_term i _

include r in
lemma killedZ (n i) : Killed ((V.obj (op n)).cycles i) n := by
  intro x
  apply (ModuleCat.mono_iff_injective ((V.obj _).iCycles i)).mp inferInstance
  rw [map_nsmul, killed r n, map_zero]

include r in
lemma killedH (n i) : Killed ((V.obj (op n)).homology i) n := by
  intro x
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  exact (r.isRed n).killed i _

include r in
lemma epi {a b} (t : a ⟶ b) : Epi (V.map t) :=
  letI := (r.isRed b.unop).ses.epi
  epi_of_epi_fac (r.comm t)

variable [PreservesFiniteLimits W]

abbrev stages (V : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ) (W : ModuleCat.{0} ℤ ⥤ A)
    [PreservesFiniteLimits W] :=
  V ⋙ (wire p W).mapHomologicalComplex _

def cone : Cone (stages V W) where
  pt := (u.U.mapHomologicalComplex _).obj K
  π :=
    { app := fun n =>
        { f := fun i => μ u ((r.red n.unop).f i) (killed r n.unop i)
          comm' := fun i j _ => natural u _ _ (killed r n.unop i) (killed r n.unop j)
            _ _ ((r.red n.unop).comm i j) }
      naturality := fun n m t => by
        erw [Functor.const_obj_map, Category.id_comp]
        exact HomologicalComplex.hom_ext _ _ (fun i =>
          (comm u t _ _ (killed r n.unop i) (killed r m.unop i) ((V.map t).f i) (congr_hom (r.comm t) i)).symm) }

def red : (u.U.mapHomologicalComplex _).obj K ⟶ limit (stages V W) :=
  limit.lift _ (cone u r)

@[reassoc]
lemma red_π (n) :
    red u r ≫ limit.π _ n = (cone u r).π.app n := limit.lift_π ..

variable [PreservesFiniteColimits W]

omit [PreservesFiniteColimits W] in
@[reassoc]
lemma square {K' V'} (r' : Reductions K' V') (n : ℕ)
    (a : K ⟶ K') (b : V.obj (op n) ⟶ V'.obj (op n))
    (h : r.red n ≫ b = a ≫ r'.red n) :
    (cone u r).π.app (op n) ≫ ((wire p W).mapHomologicalComplex _).map b =
      (u.U.mapHomologicalComplex _).map a ≫ (cone u r').π.app (op n) :=
  HomologicalComplex.hom_ext _ _ (fun i =>
    natural u _ _ (killed r n i) (killed r' n i) _ _ (congr_hom h i))

def comp (i : ℤ) :
    (ampTower p W).obj (K.homology i) ⟶ stages V W ⋙ homologyFunctor A _ i :=
  Functor.whiskerRight (r.compare i) (wire p W) ≫
    { app := fun n => ((V.obj n).mapHomologyIso (wire p W) i).inv
      naturality := fun _ _ t => mapHomologyIso_inv_naturality (wire p W) i (V.map t) }

lemma μZ (n : ℕ) (i : ℤ) :
    (K.mapCyclesIso u.U i).inv ≫ cyclesMap ((cone u r).π.app (op n)) i =
      μ u (cyclesMap (r.red n) i) (killedZ r n i) ≫
        ((V.obj (op n)).mapCyclesIso (wire p W) i).inv := by
  erw [← cancel_mono (((stages V W).obj (op n)).iCycles i),
    Category.assoc, Category.assoc, mapCyclesIso_inv_iCycles,
    cyclesMap_i, mapCyclesIso_inv_iCycles_assoc]
  exact (natural u _ _ (killedZ r n i) (killed r n i) _ _ (cyclesMap_i (r.red n) i)).symm

lemma μH (n : ℕ) (i : ℤ) :
    (K.mapHomologyIso u.U i).inv ≫ homologyMap ((cone u r).π.app (op n)) i =
      μ u (homologyMap (r.red n) i) (killedH r n i) ≫
        ((V.obj (op n)).mapHomologyIso (wire p W) i).inv := by
  erw [← cancel_epi (u.U.map (K.homologyπ i)), mapHomologyIso_inv_π_assoc,
    homologyπ_naturality, ← Category.assoc, μZ, Category.assoc,
    ← natural_assoc u _ _ (killedZ r n i) (killedH r n i) _ _
      (homologyπ_naturality (r.red n) i).symm,
    ← mapHomologyIso_inv_π]
  rfl

lemma over (i : ℤ) :
    (K.mapHomologyIso u.U i).inv ≫ homologyMap (red u r) i ≫
      limit.post (stages V W) (homologyFunctor A _ i) =
    u.ρ.app (K.homology i) ≫ limMap (comp (W := W) r i) := by
  refine limit.hom_ext ?_
  rintro ⟨n⟩
  rw [Category.assoc, Category.assoc]
  erw [limit.post_π]
  change _ ≫ homologyMap (red u r) i ≫ homologyMap (limit.π _ _) i = _
  erw [← homologyMap_comp, red_π, μH, μ, Category.assoc, Category.assoc,
    Category.assoc, limMap_π]
  rfl

omit [HasCountableLimits A] in
include r in
lemma stage_epi {a b} (t : a ⟶ b) : Epi ((stages V W).map t) := by
  have := epi r t
  apply epi_of_epi_f
  intro i
  change Epi ((wire p W).map _)
  infer_instance

variable [∀ i, Module.Finite ℤ_[p] (K.homology i)]

omit [HasCountableLimits A] in
lemma proIso (i : ℤ) : (comp (W := W) r i).IsProIso := by
  apply NatTrans.IsProIso.comp ((r.proIso i).whiskerRight (wire p W))
  refine @NatTrans.IsProIso.of_isIso _ _ _ _ _ _ _ ?_
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  exact (inferInstance : IsIso ((V.obj n).mapHomologyIso (wire p W) i).inv)

variable [Replete A] [CountableAB4Star A]

include r in
lemma preserves (i : ℤ) :
    PreservesLimit (stages V W) (homologyFunctor A _ i) := by
  refine HomologyLimit.preserves_of_acyclic _ _ (j := i-1) (sub_add_cancel ..) ?_
    (Tower.Acyclic.of_proIso ?_ (proIso r (i-1)))
  · refine fun k => acyclic_of_epi (fun n => ?_)
    have := stage_epi (W := W) r (homOfLE (Nat.le_succ n)).op
    change Epi (((stages V W).map _).f k)
    infer_instance
  · refine acyclic_of_epi (fun n => ?_)
    change Epi ((wire p W).map (((modPowTower p).obj _).map _))
    infer_instance

theorem quasi : QuasiIso (red u r) := by
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have p' := preserves (W := W) r i
  have p'' := (proIso (W := W) r i).isIso_lim
  suffices IsIso ((K.mapHomologyIso u.U i).inv ≫ homologyMap (red u r) i) from
    IsIso.of_isIso_comp_left ((K.mapHomologyIso u.U i).inv) _
  have h : IsIso (((K.mapHomologyIso u.U i).inv ≫ homologyMap (red u r) i) ≫
      limit.post (stages V W) (homologyFunctor A _ i)) := by
    rw [Category.assoc, over]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (u.iso _) p''
  have q : IsIso (limit.post (stages V W) (homologyFunctor A _ i)) := by infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ q h

end Red
end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
