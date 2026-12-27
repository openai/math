module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning.Temper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool

/-!
# A two-term truncation by exact functors

In degree one, eliminate the real component via boundaries from degree zero
(cf. OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagFlow). In degree two, take cycles. This gives a
subcomplex quasi-isomorphic to C⁺. For amplitude see `plusAmp` (compact
limit of the Poitou–Tate calculation of plus-amplitude for discrete modules).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Patch Function
open Nat (Primes)

open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open BirchSwinnertonDyer.CochainComplex.mappingFiber hiding map_zero map_add map_smul
variable {S : Finset Primes}
    {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : RepMat Γ ι R}
    (h : Ready S ρ) {A B C : Box R}


scoped instance (A : Box R) : IsTopologicalAddGroup A :=
  _root_.IsModuleTopology.isTopologicalAddGroup R A

private def turns (A : Box R) : (roster h A).Spool where
  obj n := roster h (A.level n)
  finite n :=
    have : Finite (A.level n) := Tight.finite_layer R A n
    inferInstance
  disc n :=
    have : DiscreteTopology (A.level n) := Tight.discrete_layer R A n
    inferInstance
  f n := rosterMap h (A.π n)
  onto _ := Surjective.piMap fun _ => Submodule.mkQ_surjective _
  sep e := funext fun i => A.limit.ext fun n => congrFun (e n) i
  t n := rosterMap h (A.transition n)
  step _ _ := rfl

private theorem ses {f : A →ₗ[R] B} {g : B →ₗ[R] C} (e : Short f g) :
    CRep.StrictSES (rosterMap h f) (rosterMap h g) :=
  .of_tight (Injective.piMap fun _ => e.inj) (exact_piMap _ _ fun _ => e.ex)
    (Surjective.piMap fun _ => e.surj)

/-- Global continuous cochains in degree one. -/
abbrev X : Form R where
  obj A := (roster h A).cochains.X 1
  map := {
    toFun f := ((rosterMap h f).cochains.f 1).hom
    map_add' _ _ := LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
    map_smul' _ _ := LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
  map_id _ _ := ContinuousMap.ext fun _ => rfl
  map_comp _ _ _ := ContinuousMap.ext fun _ => rfl

theorem clearX : Clear (X h) where
  short e := by
    have p := (ses h e).cochains.f 1
    exact ⟨p.inj,p.ex,p.surj⟩
  limit A :=
    have := Tight.compact_module R A
    (turns h A).cochainLimit 1

def rosterChain {A B : Box R} :
    (A →ₗ[R] B) →ₗ[R] ((roster h A).plusComplex ⟶ (roster h B).plusComplex) where
  toFun f := (CRep.plusFunctor R S).map (rosterMap h f)
  map_add' f g := (CRep.plusFunctor R S).map_add (f:=rosterMap h f) (g:=rosterMap h g)
  map_smul' r f := (CRep.plusFunctor R S).map_smul r (rosterMap h f)

theorem rosterChain_id (A : Box R) :
    rosterChain h (LinearMap.id : A →ₗ[R] A) = 𝟙 _ :=
  (CRep.plusFunctor R S).map_id _

theorem rosterChain_comp (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    rosterChain h (g.comp f) = rosterChain h f ≫ rosterChain h g :=
  (CRep.plusFunctor R S).map_comp (rosterMap h f) (rosterMap h g)

abbrev term (i : ℤ) : Form R where
  obj A := (roster h A).plusComplex.X i
  map := {
    toFun f := ((rosterChain h f).f i).hom
    map_add' _ _ := by rw [map_add]; rfl
    map_smul' _ _ := by rw [map_smul]; rfl }
  map_id _ _ := by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [rosterChain_id]; rfl
  map_comp _ _ _ := by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [rosterChain_comp]; rfl

theorem clearTerm (i : ℤ) : Clear (term h i) where
  short e := by
    have p := (ses h e).plusComplex.f i
    exact ⟨p.inj,p.ex,p.surj⟩
  limit A :=
    have := Tight.compact_module R A
    plusCochainLimit (turns h A) i

namespace Tie
variable {F G : Form R} (t : Tie F G)

abbrev ker : Form R where
  obj A := ModuleCat.of R (LinearMap.ker (t A))
  map := {
    toFun f := (F.map f).restrict (by
      intro x (hx : t _ x = 0)
      exact (t.sq f x).trans (by rw [hx,map_zero]))
    map_add' _ _ := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_add F.map ..) x.val)
    map_smul' _ _ := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_smul F.map ..) x.val) }
  map_id _ x := Subtype.ext (F.map_id _ x.val)
  map_comp f g x := Subtype.ext (F.map_comp f g x.val)

theorem clear_ker (s : Clear F) (k : Clear G)
    (right : ∀ {A B : Box R} (f : A →ₗ[R] B), Surjective f → Surjective (t.ker.map f)) :
    Clear t.ker where
  short {A B C f g} e := by
    have p := s.short e
    refine ⟨fun _ _ h => Subtype.ext (p.inj (congrArg Subtype.val h)),fun x => ?_, right _ e.surj⟩
    constructor
    · intro h
      obtain ⟨y,hy⟩ := (p.ex x.val).mp (congrArg Subtype.val h)
      have ky : t A y = 0 := (k.short e).inj (by rw [← t.sq,hy,map_zero]; exact x.property)
      exact ⟨⟨y,ky⟩,Subtype.ext hy⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (p.ex.apply_apply_eq_zero y.val)
  limit A := {
    comm n a := Subtype.ext ((s.limit A).comm n a.val)
    ext h := Subtype.ext ((s.limit A).ext fun n => congrArg Subtype.val (h n))
    exists_lift x hx := by
      obtain ⟨a,ha⟩ := (s.limit A).exists_lift (fun n => (x n).val)
        (fun n => congrArg Subtype.val (hx n))
      have ka : t A a = 0 := (k.limit A).ext fun n => by
        rw [← t.sq,ha,map_zero]; exact (x n).property
      exact ⟨⟨a,ka⟩,fun n => Subtype.ext (ha n)⟩ }

end Tie

def diff (i j : ℤ) : Tie (term h i) (term h j) where
  app A := ((roster h A).plusComplex.d _ _).hom
  sq f x := ConcreteCategory.congr_hom ((rosterChain h f).comm i j) x

def incl : Tie (X h) (term h 1) where
  app A := (inl (roster h A).toLeft 1).hom
  sq f x := ConcreteCategory.congr_hom
    (inl_map_f _ _ _ _ ((CRep.leftRes R S).naturality (rosterMap h f)) 1).symm x

/-- 2-cycles. -/
abbrev Y : Form R := (diff h 2 (2+1)).ker

def d : Tie (X h) (Y h) where
  app A := (((diff h 1 2).comp (incl h)) A).codRestrict _ fun x =>
    d_d_apply (roster h A).plusComplex 1 2 (2+1) (incl h A x)
  sq f x := Subtype.ext (((diff h 1 2).comp (incl h)).sq f x)

section

variable (A)

local notation "M" => roster h A
local notation "K" => CRep.plusComplex M

/-- Inclusion of anchored cocycles as 1-cochains. Composing with
`incl` gives `prPair`, composing further with class gives `prEquiv`. -/
def emit : (roster h A).Pr →ₗ[R] X h A := (M).to1.comp (M).toZ

theorem emit_injective : Injective (emit h A) :=
  (M).to1_injective.comp (fun _ _ e => Subtype.ext (congrArg (fun z : (M).Z1 => z.val) e))

def hear : Y h A →ₗ[R] (M).plusH 2 := (K).clsMap 2

theorem hear_onto : Surjective (hear h A) := (K).clsMap_surjective 2

local notation "v" => CRep.toLeft M

theorem exact_emit : Exact (emit h A) (d h A) := by
  intro x
  constructor
  · intro hx
    have w : (K).d 1 2 (inl v 1 x) = 0 := congrArg Subtype.val hx
    have f := congrArg (mappingFiber.fst v 2) w
    rw [fst_d,fst_inl,map_zero] at f
    have g := congrArg (mappingFiber.snd v 2 1 rfl) w
    rw [snd_d v 1 2 0 rfl rfl,fst_inl,snd_inl,map_zero,sub_zero,map_zero] at g
    exact ⟨⟨(M).from1 _ f, ((M).mem_Pr_iff ((M).from1 _ f)).mpr
      ((congrArg _ ((M).to1_from1 _ f)).trans g)⟩,(M).to1_from1 _ f⟩
  · rintro ⟨z,rfl⟩
    exact Subtype.ext ((M).prPair_cycle z)

-- Kill the real coordinate as in [`surjective_prCls`](../../../Common/CRep/MagFlow.lean).
theorem exact_hear : Exact (d h A) (hear h A) := by
  intro y
  refine (cls_eq_zero_iff' (K) 2 1 rfl y.val y.property).trans ?_
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,hb⟩ := (M).toLeft_bijective.surjective (mappingFiber.snd v 1 0 rfl x)
    let t := x - (K).d 0 1 (inl v 0 b)
    have e : inl v 1 (mappingFiber.fst v 1 t) = t := by
      apply element_ext v 1 0 rfl
      · rw [fst_inl]
      · dsimp only [t]
        rw [snd_inl,map_sub,snd_d v 0 1 (-1) rfl rfl,fst_inl,snd_inl,map_zero,sub_zero,hb,sub_self]
    refine ⟨mappingFiber.fst v 1 t, Subtype.ext ?_⟩
    change (K).d 1 2 (inl v 1 _) = _
    rw [e]
    unfold t
    rw [map_sub,d_d_apply,hx,sub_zero]
  · rintro ⟨x,rfl⟩
    exact ⟨incl h A x,rfl⟩

end

theorem hear_map (f : A →ₗ[R] B) (y : Y h A) :
    hear h B ((Y h).map f y) = plusTwo (rosterMap h f) (hear h A y) :=
  (homologyMap_cls (rosterChain h f) 2 y.val y.property).symm

theorem clearY {p : Primes} [Algebra ℤ_[p] R] (hp : p ∈ S) : Clear (Y h) := by
  apply Tie.clear_ker _ (clearTerm ..) (clearTerm ..)
  intro A B f hf y
  obtain ⟨c,hc⟩ := plusTwo_onto hp (rosterMap h f)
    (Surjective.piMap fun _ => hf) (hear h B y)
  obtain ⟨z,rfl⟩ := hear_onto h A c
  obtain ⟨x,hx⟩ := (exact_hear h B (y - (Y h).map f z)).mp
    (by rw [map_sub,hear_map,hc,sub_self])
  obtain ⟨x,rfl⟩ := (clearX h).onto f hf x
  exact ⟨d h A x + z, by rw [map_add,← (d h).sq,hx,sub_add_cancel]⟩

/-- Reading global 1-cochain values. -/
def view : Tie (X h) (Rows R (Γ × ι)) where
  app _ := {
    toFun x gi := x (fun _ => GalS.proj ℚ S gi.1) gi.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  sq _ _ := rfl

theorem view_emit (z : (roster h A).Pr) (g : Γ) (i : ι) :
    view h A (emit h A z) (g,i) = z.val (GalS.proj ℚ S g) i := rfl

theorem view_injective (A : Box R) : Injective (view h A) := by
  intro x y e
  refine ContinuousMap.ext fun s => ?_
  obtain ⟨g,hg⟩ := GalRam.proj_surjective _ _ (s 0)
  rw [show s = fun _ => GalS.proj ℚ S g from funext fun i => by fin_cases i; exact hg.symm]
  exact funext fun i => congrFun e (g,i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning
