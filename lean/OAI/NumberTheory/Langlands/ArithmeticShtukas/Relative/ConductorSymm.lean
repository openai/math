module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative.ConductorWeil
import OAI.NumberTheory.Langlands.LFieldGroup

/-!
# Comparing with Galois-symmetrized conductors

`weilKernel_eq` below. This spells out that the normal-core
convention agrees with symmetrizing the local-unit conductor before
passing to the class group.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative

open GroupTheory.Langlands Langlands
open Langlands.GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {S : Finset Nat.Primes}

lemma map_units {x : Idele g.E} (hx : x ∈ Idele.finiteUnits g.E) (f : g.E →+* g.E) :
    Idele.map f x ∈ Idele.finiteUnits g.E := by
  obtain ⟨hp,hi⟩ := Idele.mem_finiteUnits.mp hx
  rw [Idele.mem_finiteUnits]
  constructor
  · intro v
    have e : v.toPlace.restrict f = (v.restrict f).toPlace := rfl
    rw [Idele.map_apply f e, v.mem_ringUnits]
    change ‖Place.map f e _‖ = _
    rw [Place.norm_map]
    exact ((v.restrict f).mem_ringUnits _).mp (hp _)
  · intro v
    have e : v.toPlace.restrict f = (v.comap f).toPlace := rfl
    rw [Idele.map_apply f e, hi, map_one]

def mapUnits (f : g.E →+* g.E) :
    Idele.finiteUnits g.E →ₜ* Idele.finiteUnits g.E :=
  ((Idele.map f).comp ⟨(Idele.finiteUnits g.E).subtype, continuous_subtype_val⟩).codRestrict _
    (fun x => map_units x.property _)

lemma map_off {x : Idele.finiteUnits g.E} (hx : x ∈ off g S)
    (f : g.E →+* g.E) : mapUnits f x ∈ off g S := by
  have h := ((mem_offUnits g x).mp hx).2
  refine (mem_offUnits g (mapUnits f x)).mpr ⟨(mapUnits f x).property, fun v hv => ?_⟩
  have e : v.toPlace.restrict f = (v.restrict f).toPlace := rfl
  change Idele.map f x.val v.toPlace = _
  rw [Idele.map_apply f e, h, map_one]
  rwa [v.p_restrict]

/-- Intersection over all endomorphisms (of course automorphisms). -/
def swept (U : Conductors g S) : Conductors g S :=
  ⟨⟨⨅ f : g.E →+* g.E, U.1.toSubgroup.comap (mapUnits f).toMonoidHom, by
      change IsOpen ((⨅ f : g.E →+* g.E, U.1.toSubgroup.comap
        (mapUnits f).toMonoidHom : Subgroup _) : Set (Idele.finiteUnits g.E))
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun f => U.1.isOpen.preimage (mapUnits f).continuous⟩,
    fun _ hx => Subgroup.mem_iInf.mpr fun f => U.2 (map_off hx f)⟩

lemma mem_swept (U : Conductors g S) (x : Idele.finiteUnits g.E) :
    x ∈ (swept U).1 ↔ ∀ f : g.E →+* g.E, mapUnits f x ∈ U.1 :=
  ⟨fun h f => Subgroup.mem_iInf.mp h f, fun h => Subgroup.mem_iInf.mpr h⟩

open _root_.NumberField

def intoClass (g : Config F) :=
  (IdeleClass.mk g.E).toMonoidHom.comp (Idele.finiteUnits g.E).subtype

lemma units_inj (g : Config F) : Function.Injective (intoClass g) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  rintro ⟨x,hx⟩ he
  obtain ⟨a,rfl⟩ := (IdeleClass.mk_eq_one x).mp he
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace g.E))
  have ha := congrArg Units.val ((Idele.mem_finiteUnits.mp hx).2 v)
  rw [Idele.principal_apply_val, Units.val_one, ← map_one (algebraMap g.E v.toPlace.Comp)] at ha
  have : a = 1 := Units.ext ((algebraMap _ _).injective ha)
  subst a
  exact Subtype.ext (map_one _)

lemma into_map (x : Idele.finiteUnits g.E) (f : g.E →+* g.E) :
    IdeleClass.map f (intoClass g x) = intoClass g (mapUnits f x) :=
  IdeleClass.map_mk _ _

private lemma arc (g : Config F) (k : GlobalWeilCompact) :
    ∃ a : MotionArc GlobalWeilCompact g.i g.i, a.k = k := by
  let σ := GalCompact.gal _ k
  have h : (g.i.comp (ClosureHom.auto σ⁻¹)).range ≤ g.i.range := by
    rintro _ ⟨x,rfl⟩
    change (g.i.comp (ClosureHom.auto σ⁻¹)).galMap x ∈ _
    rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv]
    exact g.split.normal_U.conj_mem _ ⟨x,rfl⟩ σ
  obtain ⟨f,hf⟩ := g.i.exists_factor g.i.finite _ h
  refine ⟨⟨f,k,?_⟩,rfl⟩
  change (f.comp g.i).comp (ClosureHom.auto σ) = _
  rw [hf, ClosureHom.comp_assoc, ← ClosureHom.auto_mul, inv_mul_cancel,
    ClosureHom.auto_one, ClosureHom.comp_id]

private lemma bijective (a : MotionArc GlobalWeilCompact g.i g.i) :
    Function.Bijective a.map := by
  refine ⟨a.map_injective, fun x => ?_⟩
  obtain ⟨b,hb⟩ := arc g a.k⁻¹
  refine ⟨b.map x, ZF.subtype_injective _ _ ?_⟩
  rw [a.subtype_map, b.subtype_map, hb,
    show ((1,a.k⁻¹) : GlobalWeil) = (1,a.k)⁻¹ from Prod.ext (inv_one).symm rfl]
  group

variable [GlobalWeilLaws]

/-- Conjugate (on a Galois field group) via an arc. -/
private lemma transport (a : MotionArc GlobalWeilCompact g.i g.i) (x : GW g.i) :
    ∃ y : GW g.i,
      ZF.subtype _ _ y = (1,a.k)⁻¹ * ZF.subtype _ _ x * (1,a.k) ∧
      GW.classArith _ y = IdeleClass.map a.f.base (GW.classArith _ x) := by
  obtain ⟨y,rfl⟩ := (bijective a).2 x
  refine ⟨y, by rw [a.subtype_map]; group, ?_⟩
  rw [← GlobalWeilLaws.ver_classArith]
  exact (ver_bijective _ _ (bijective a) y).symm

omit [GlobalWeilLaws] in
lemma mem_weil (U : Conductors g S) (z : GlobalWeil) :
    z ∈ weilQuiet U ↔ ∃ x : GW g.i, ZF.subtype _ _ x = z ∧
      ∃ t ∈ U.1, intoClass g t = GW.classArith _ x := by
  constructor
  · rintro ⟨x,⟨_,⟨t,ht,rfl⟩,hc⟩,rfl⟩
    exact ⟨x,rfl,t,ht,hc⟩
  · rintro ⟨x,rfl,t,ht,hc⟩
    exact ⟨x,⟨_,⟨t,ht,rfl⟩,hc⟩,rfl⟩

lemma weilKernel_eq (U : Conductors g S) : weilKernel U = weilQuiet (swept U) := by
  apply le_antisymm
  · intro _ hz
    obtain ⟨x,rfl,t,-,hc⟩ := (mem_weil U _).mp (Subgroup.normalCore_le _ hz)
    refine (mem_weil _ _).mpr ⟨x,rfl,t,(mem_swept U _).mpr (fun f => ?_),hc⟩
    obtain ⟨a,ha⟩ := MotionArc.exists_arc GlobalWeilCompact g.i g.i (ClosureHom.of f)
    obtain ⟨y,hy,hc'⟩ := transport a x
    have h := hz (1,a.k)⁻¹
    rw [inv_inv, ← hy] at h
    obtain ⟨y',he,t',ht',hc''⟩ := (mem_weil U _).mp h
    obtain rfl : y' = y := ZF.subtype_injective _ _ he
    rw [hc',ha, ← hc,into_map] at hc''
    exact (show t' = mapUnits f t from units_inj g hc'') ▸ ht'
  · intro _ hz k
    obtain ⟨x,rfl,t,ht,hc⟩ := (mem_weil _ _).mp hz
    obtain ⟨a,ha⟩ := arc g k.2⁻¹
    obtain ⟨y,hy,hc'⟩ := transport a x
    refine (mem_weil U _).mpr ⟨y,?_,_,(mem_swept U _).mp ht a.f.base,?_⟩
    · rw [hy,ha]
      exact Prod.ext (by simp) (by simp)
    · rw [← into_map, hc, hc']

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
