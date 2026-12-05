module

public import OAI.AlgebraicTopology.AugmentedComplex.ExactSequence

namespace OAI

@[expose] public section

/-!
# Subcomplexes, relative groups.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedComplex
open Function LinearMap
universe u v w w'
variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v} k} {B : AugmentedComplex.{u, w} k} {C : AugmentedComplex.{u, w'} k}
variable {n : ℕ}

structure Subcomplex (A : AugmentedComplex.{u, v} k) where
  S : ∀ {n}, Submodule k (A.M n)
  d_mem : ∀ {n} {x : A.M (n+1)}, x ∈ S → A.d x ∈ S

namespace Subcomplex
variable (T L : A.Subcomplex) (U : B.Subcomplex) (V : C.Subcomplex)
variable {x y : A.M n}
abbrev ContainedIn (T U : Subcomplex A) := ∀ n, @T.S n ≤ U.S
abbrev MapsInto (T : A.Subcomplex) (U : B.Subcomplex) (f : A.Hom B) := ∀ n, @T.S n ≤ U.S.comap f.f

theorem MapsInto.comp {f : A.Hom B} {g : B.Hom C} {T U V} (p : MapsInto T U f)
    (q : MapsInto U V g) : MapsInto T V (f.compose g) :=
  fun n x hx => q _ (show f.f x ∈ U.S from p n hx)

def complex : AugmentedComplex.{u, v} k where
  M n := @T.S n
  d := (A.d ∘ₗ T.S.subtype).codRestrict _ fun x => T.d_mem x.2
  sq x := Subtype.ext (A.sq x.1)

def inclusion : T.complex.Hom A := ⟨T.S.subtype, fun _ => rfl⟩
abbrev term (x : A.M n) (e : x ∈ T.S) : T.complex.M n := ⟨x, e⟩
theorem cycle (h : x ∈ T.S) : T.complex.Cycle (T.term x h) ↔ A.Cycle x :=
  ⟨fun e => T.inclusion.cycle e, fun e => by cases n with
    | zero => exact Cycle.degree_zero _
    | succ n => exact (Cycle.iff_d_eq_zero _).mpr (Subtype.ext ((Cycle.iff_d_eq_zero _).mp e))⟩

def quotientComplex : AugmentedComplex.{u, v} k where
  M n := A.M n ⧸ T.S
  d := T.S.mapQ T.S A.d fun _ hx => T.d_mem hx
  sq := fun {_} x => Submodule.Quotient.induction_on _ x fun y => show T.S.mkQ (A.d (A.d y)) = T.S.mkQ 0 from
    congrArg _ (A.sq y)

def quotientMap : A.Hom T.quotientComplex := ⟨T.S.mkQ, fun _ => rfl⟩
theorem shortExact : ShortExact T.inclusion T.quotientMap :=
  ⟨fun _ => Subtype.val_injective, fun _ => Submodule.mkQ_surjective _, fun n => exact_subtype_mkQ (@T.S n)⟩

theorem reduced_ker : T.quotientMap.f x = 0 ↔ x ∈ T.S := Submodule.Quotient.mk_eq_zero _
theorem reduced_eq : T.quotientMap.f x = T.quotientMap.f y ↔ x-y ∈ T.S := Submodule.Quotient.eq _
theorem exists_lift (x : T.quotientComplex.M n) : ∃ w, T.quotientMap.f w = x := T.shortExact.surj n x

variable {T U V L} {f : A.Hom B} {g : B.Hom C}
variable (h : MapsInto T U f)
def subcomplexMap : Hom T.complex U.complex :=
  ⟨(f.f ∘ₗ T.S.subtype).codRestrict _ fun x => h _ x.2,fun x => Subtype.ext (f.comm x.val)⟩
lemma subcomplexMap_inc : (subcomplexMap h).compose U.inclusion = T.inclusion.compose f :=
    Hom.ext _ _ fun _ _ => rfl
def relativeMap : Hom T.quotientComplex U.quotientComplex :=
  ⟨T.S.mapQ U.S f.f (h _), fun x => by obtain ⟨y, rfl⟩ := T.exists_lift x; exact congrArg (fun x => U.quotientMap.f x) (f.comm y)⟩
lemma relativeMap_exit : T.quotientMap.compose (relativeMap h) = f.compose U.quotientMap :=
    Hom.ext _ _ fun _ _ => rfl
lemma relativeMap_dec {q : MapsInto U V g} : (relativeMap h).compose
    (relativeMap q) = relativeMap (h.comp q) := by
  ext n x; obtain ⟨z, rfl⟩ := T.exists_lift x; rfl
lemma subcomplexMap_dec {q : MapsInto U V g} : (subcomplexMap h).compose
    (subcomplexMap q) = subcomplexMap (h.comp q) := Hom.ext _ _ fun _ _ => rfl
lemma subcomplexMap_ident {T : Subcomplex A} {h : MapsInto T T (.id A)} :
    subcomplexMap h = .id T.complex := Hom.ext _ _ fun _ _ => rfl
lemma relativeMap_ident {T : Subcomplex A} {h : MapsInto T T (.id A)} :
    relativeMap h = .id T.quotientComplex := by
  ext n x; obtain ⟨z, rfl⟩ := T.exists_lift x; rfl
lemma subcomplexMap_term (w : x ∈ T.S) : (subcomplexMap h).f (T.term x w) = U.term (f.f x)
    (h _ w) := rfl
lemma relativeMap_proj (x : A.M n) : (relativeMap h).f (T.quotientMap.f x) = U.quotientMap.f
    (f.f x) := rfl

abbrev inclusionMap (p : ContainedIn T L) : Hom T.complex L.complex :=
    subcomplexMap (T:=T) (U:=L) (f:=.id A) p
abbrev relativeInclusion (p : ContainedIn T L) : Hom T.quotientComplex L.quotientComplex :=
    relativeMap (T:=T) (U:=L) (f:=.id A) p
lemma inc_comp_inclusionMap {p : ContainedIn T L} :
    (inclusionMap p).compose L.inclusion = T.inclusion := Hom.ext _ _ fun _ _ => rfl

-- representation of relative classes
abbrev RelativeCycle (T : Subcomplex A) (x : A.M n) := T.quotientComplex.Cycle (T.quotientMap.f x)
abbrev RelativeBoundary (T : Subcomplex A) (x : A.M n) :=
    T.quotientComplex.IsBoundary (T.quotientMap.f x)
variable (T)
theorem relativeCycle_iff (x : A.M (n+1)) :
    T.RelativeCycle x ↔ A.d x ∈ T.S := by rw [RelativeCycle, Cycle.iff_d_eq_zero, T.quotientMap.comm, T.reduced_ker]
theorem relativeBoundary_iff (x : A.M n) : T.RelativeBoundary x ↔ ∃ y, A.d y-x ∈ T.S := by
  constructor
  · intro hx; obtain ⟨y, r⟩ := hx; obtain ⟨z, rfl⟩ := T.exists_lift y; exact ⟨z, T.reduced_eq.mp ((T.quotientMap.comm _).symm.trans r)⟩
  rintro ⟨y, h⟩; exact ⟨T.quotientMap.f y, (T.quotientMap.comm _).trans (T.reduced_eq.mpr h)⟩
variable {T}
lemma RelativeCycle.of (hx : A.Cycle x) : T.RelativeCycle x := T.quotientMap.cycle hx
lemma RelativeCycle.away (hx : x ∈ T.S) :
    T.RelativeCycle x := by rw [RelativeCycle, T.reduced_ker.mpr hx]; exact Cycle.zero
include h in
lemma RelativeCycle.map (e : T.RelativeCycle x) : U.RelativeCycle (f.f x) := (relativeMap h).cycle e
include h in
lemma RelativeBoundary.map (e : T.RelativeBoundary x) : U.RelativeBoundary (f.f x) :=
    (relativeMap h).boundary e
lemma RelativeCycle.mono (e : T.RelativeCycle x) (p : ContainedIn T L) : L.RelativeCycle x :=
    (relativeInclusion p).cycle e
lemma RelativeBoundary.mono (e : T.RelativeBoundary x) (p : ContainedIn T L) :
    L.RelativeBoundary x := (relativeInclusion p).boundary e
lemma RelativeCycle.sub (hx : T.RelativeCycle x) (hy : T.RelativeCycle y) : T.RelativeCycle
    (x-y) := by rw [RelativeCycle, map_sub]; exact Cycle.sub hx hy
lemma RelativeCycle.add (hx : T.RelativeCycle x) (hy : T.RelativeCycle y) : T.RelativeCycle
    (x+y) := by rw [RelativeCycle, map_add]; exact Cycle.add hx hy
lemma RelativeCycle.smul (hx : T.RelativeCycle x) (r : k) : T.RelativeCycle
    (r • x) := by rw [RelativeCycle, map_smul]; exact Cycle.smul hx r
lemma RelativeBoundary.of (hx : A.IsBoundary x) : T.RelativeBoundary x := T.quotientMap.boundary hx
lemma RelativeBoundary.away (hx : x ∈ T.S) :
    T.RelativeBoundary x := by rw [RelativeBoundary, T.reduced_ker.mpr hx]; exact IsBoundary.zero
lemma RelativeBoundary.sub (hx : T.RelativeBoundary x) (hy : T.RelativeBoundary y) :
    T.RelativeBoundary (x-y) := by rw [RelativeBoundary, map_sub]; exact IsBoundary.sub hx hy
lemma RelativeBoundary.add (hx : T.RelativeBoundary x) (hy : T.RelativeBoundary y) :
    T.RelativeBoundary (x+y) := by rw [RelativeBoundary, map_add]; exact IsBoundary.add hx hy
lemma RelativeBoundary.smul (hx : T.RelativeBoundary x) (r : k) : T.RelativeBoundary
    (r • x) := by rw [RelativeBoundary, map_smul]; exact IsBoundary.smul hx r

abbrev relativeClass (x : A.M n) (hx : T.RelativeCycle x) : T.quotientComplex.H n :=
    homologyClass (T.quotientMap.f x) hx
lemma relativeClass_eq (hx : T.RelativeCycle x) (hy : T.RelativeCycle y) :
    relativeClass x hx = relativeClass y hy ↔ T.RelativeBoundary
    (x-y) := by rw [relativeClass, relativeClass, class_eq,← map_sub]
lemma relativeClass_zero (hx : T.RelativeCycle x) :
    relativeClass x hx = 0 ↔ T.RelativeBoundary x := class_zero hx
lemma relativeClass_mv (e : T.RelativeCycle x) : (relativeMap h).homologyMap n
    (relativeClass x e) = relativeClass (f.f x) (e.map h) := rfl
lemma relativeClass_up (e : T.RelativeCycle x) (p : ContainedIn T L) :
    (relativeInclusion p).homologyMap n (relativeClass x e) = relativeClass x (e.mono p) := rfl
lemma exists_representative (x : T.quotientComplex.H n) : ∃ (z : A.M n)
    (hz : T.RelativeCycle z), relativeClass z hz = x := by
  obtain ⟨z, hz, rfl⟩ := eq_class x; obtain ⟨x, rfl⟩ := T.exists_lift z; exact ⟨x, hz, rfl⟩
lemma relativeClass_sub (hx : T.RelativeCycle x) (hy : T.RelativeCycle y) : relativeClass (x-y)
    (hx.sub hy) = relativeClass x hx-relativeClass y hy := by
  rw [relativeClass, relativeClass, relativeClass, ← class_sub hx hy, class_eq]; rw [map_sub, sub_self]; exact IsBoundary.zero
lemma relativeClass_add (hx : T.RelativeCycle x) (hy : T.RelativeCycle y) : relativeClass (x+y)
    (hx.add hy) = relativeClass x hx+relativeClass y hy := by
  rw [relativeClass, relativeClass, relativeClass, ← class_add hx hy, class_eq]; rw [map_add, sub_self]; exact IsBoundary.zero
lemma relativeClass_smul (hx : T.RelativeCycle x) (r : k) : relativeClass (r • x)
    (hx.smul r) = r • relativeClass x hx := by
  rw [relativeClass, relativeClass,← class_smul r hx, class_eq]; rw [map_smul, sub_self]; exact IsBoundary.zero
lemma relativeClass_down (hx : A.Cycle x) : relativeClass x (T := T)
    (RelativeCycle.of hx) = T.quotientMap.homologyMap n (homologyClass x hx) := rfl
lemma relativeClass_vanishes : T.quotientComplex.Vanishes n ↔ ∀ x :
    A.M n, T.RelativeCycle x → T.RelativeBoundary x := by
  refine ⟨fun h x => h (T.quotientMap.f x), fun h x e => ?_⟩
  obtain ⟨z, rfl⟩ := T.exists_lift x; exact h z e

variable (T L)
def plus : Subcomplex A :=
  ⟨T.S⊔L.S, fun h => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h; rw [map_add]; exact Submodule.mem_sup.mpr ⟨_, T.d_mem hx, _, L.d_mem hy, rfl⟩⟩
def inter : Subcomplex A := ⟨T.S⊓L.S, fun ⟨hx, hy⟩ => ⟨T.d_mem hx, L.d_mem hy⟩⟩
lemma mem_plus : x ∈ (T.plus L).S ↔ ∃ a ∈ T.S, ∃ b ∈ L.S, a+b = x := Submodule.mem_sup
lemma left_le_sum : ContainedIn T (T.plus L) := fun _ => le_sup_left
lemma right_le_sum : ContainedIn L (T.plus L) := fun _ => le_sup_right
lemma inter_le_left : ContainedIn (T.inter L) T := fun _ => inf_le_left
lemma inter_le_right : ContainedIn (T.inter L) L := fun _ => inf_le_right
@[ext] theorem ext (p : ∀ n, @T.S n=L.S) : T=L := by cases T; cases L; congr; funext n; exact p n
end Subcomplex
end AlgebraicTopology.AugmentedComplex

end

end

end OAI
