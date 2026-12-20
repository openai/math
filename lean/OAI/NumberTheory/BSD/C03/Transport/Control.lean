module
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C03.Slope.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} (u : Ultrafilter ι) {A : ι → AC}

/-- Uniformly integrable family of bundles. -/
def UI (X : ∀ i, (A i).Bundle) : Prop :=
  Law.UI u (fun i => (X i).law)

/-- A UI bundle presentation of a family of coherent objects. -/
structure Resolution (X : ∀ i, (A i).C.Obj) where
  kernel : ∀ i, (A i).Bundle
  cover : ∀ i, (A i).Bundle
  ui_kernel : UI u kernel
  ui_cover : UI u cover
  inc : ∀ i, kernel i ⟶ᵦ cover i
  proj : ∀ i, (cover i).obj ⟶ₒ X i
  short : ∀ i, Hom.Short (inc i).obj (proj i)

/-- Admitting a UI bundle presentation. -/
def Controlled (X : ∀ i, (A i).C.Obj) : Prop :=
  Nonempty (Resolution u X)

/-- Basic closure properties of UI bundle families. -/
structure UIStable (A : ι → AC) [∀ i, (A i).Tensor] : Prop where
  unit : UI u (fun i => (A i).unit)
  tens {X Y : ∀ i, (A i).Bundle} :
    UI u X → UI u Y → UI u (fun i => X i ⊗ᵦ Y i)
  sandwich {X Y Z : ∀ i, (A i).Bundle} (hx : UI u X) (hz : UI u Z)
    (f : ∀ i, X i ⟶ᵦ Y i) (g : ∀ i, Y i ⟶ᵦ Z i)
    (hf : ∀ i, Surjective (f i).fiber) (hg : ∀ i, Injective (g i).fiber) :
    UI u Y
  extn {X Y Z : ∀ i, (A i).Bundle} (hx : UI u X) (hz : UI u Z)
    (f : ∀ i, (X i).obj ⟶ₒ (Y i).obj) (g : ∀ i, (Y i).obj ⟶ₒ (Z i).obj)
    (h : ∀ i, Hom.Short (f i) (g i)) :
    UI u Y

variable {u}

namespace Resolution

variable {X Y : ∀ i, (A i).C.Obj}

theorem controlled (r : Resolution u X) : Controlled u X := ⟨r⟩

theorem surjective_proj (r : Resolution u X) (i : ι) : Surjective (r.proj i) :=
  (r.short i).surjective

theorem injective_inc (r : Resolution u X) (i : ι) : Injective (r.inc i).obj :=
  (r.short i).injective

theorem ker_proj (r : Resolution u X) (i : ι) :
    (r.proj i).ker = (r.inc i).obj.range :=
  (r.short i).exact.range.symm

theorem proj_inc (r : Resolution u X) (i : ι) :
    r.proj i ∘ₒ (r.inc i).obj = 0 :=
  (r.short i).exact.comp_zero

def iso (r : Resolution u X) (e : ∀ i, X i ≅ₒ Y i) : Resolution u Y where
  __ := r
  proj i := (e i).hom ∘ₒ r.proj i
  short i := by
    refine ⟨r.injective_inc i, ?_, (e i).surjective.comp (r.surjective_proj i)⟩
    rw [Hom.Exact, Hom.ker_comp, Iso.ker_hom, Hom.comap_bot, ker_proj]

end Resolution

theorem Controlled.iso {X Y : ∀ i, (A i).C.Obj} (h : Controlled u X)
    (e : ∀ i, X i ≅ₒ Y i) : Controlled u Y := by
  obtain ⟨r⟩ := h
  exact (r.iso e).controlled

namespace Controlled

theorem of_short {X Y : ∀ i, (A i).Bundle} {Z : ∀ i, (A i).C.Obj}
    (hx : UI u X) (hy : UI u Y)
    (f : ∀ i, (X i).obj ⟶ₒ (Y i).obj) (g : ∀ i, (Y i).obj ⟶ₒ Z i)
    (h : ∀ i, (f i).Short (g i)) : Controlled u Z :=
  ⟨⟨X, Y, hx, hy, fun i => (X i).ofObj (Y i) (f i), g, h⟩⟩

end Controlled

variable [∀ i, (A i).Tensor]

namespace UIStable

variable {X Y Z : ∀ i, (A i).Bundle}

theorem sandwich_obj (S : UIStable u A) (hx : UI u X) (hz : UI u Z)
    (f : ∀ i, (X i).obj ⟶ₒ (Y i).obj) (g : ∀ i, (Y i).obj ⟶ₒ (Z i).obj)
    (hf : ∀ i, Surjective (f i)) (hg : ∀ i, Injective (g i)) : UI u Y := by
  refine S.sandwich hx hz (fun i => (X i).ofObj (Y i) (f i)) (fun i => (Y i).ofObj (Z i) (g i))
    (fun i => Bundle.Hom.surjective_fiber _ (hf i))
    (fun i => (Bundle.Hom.injective_iff _).mpr (hg i))

theorem iso_obj (S : UIStable u A) (h : UI u X)
    (e : ∀ i, (X i).obj ≅ₒ (Y i).obj) : UI u Y :=
  S.sandwich_obj h h (fun i => (e i).hom) (fun i => (e i).symm.hom)
    (fun i => (e i).surjective) (fun i => (e i).symm.injective)

theorem iso (S : UIStable u A) (h : UI u X)
    (e : ∀ i, X i ≅ᵦ Y i) : UI u Y :=
  S.iso_obj h (fun i => (e i).obj)

theorem zero (S : UIStable u A) (h : ∀ i, Subsingleton (X i).obj) : UI u X :=
  S.sandwich_obj S.unit S.unit (fun _ => 0) (fun _ => 0)
    (fun _ _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun _ _ _ _ => Subsingleton.elim _ _)

theorem prod (S : UIStable u A) (hx : UI u X) (hy : UI u Y) :
    UI u (fun i => X i ×ᵦ Y i) := by
  refine S.extn hx hy (fun i => (X i).obj.inl (Y i).obj)
    (fun i => (X i).obj.snd (Y i).obj) fun i => ?_
  refine ⟨fun _ _ e => congrArg Prod.fst e, Hom.exact_iff.mpr ?_, fun y => ⟨(0,y), rfl⟩⟩
  intro p
  exact ⟨by rintro ⟨x, rfl⟩; rfl, fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩

private theorem piAux (S : UIStable u A) (n : ℕ) :
    ∀ {κ : Type} [Fintype κ], Fintype.card κ = n →
    ∀ {X : κ → ∀ i, (A i).Bundle}, (∀ j, UI u (X j)) →
      UI u (fun i => Bundle.pi (fun j => X j i)) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro κ _ hc X hx
    cases isEmpty_or_nonempty κ with
    | inl he =>
      exact S.zero fun _ => ⟨fun _ _ => funext (fun j => isEmptyElim j)⟩
    | inr hn =>
      obtain ⟨j⟩ := hn
      let Y (k : {k // k ≠ j}) := X k.1
      have hy := ih (Fintype.card {k // k ≠ j})
        ((Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)).trans_eq hc) rfl
        (X := Y) (fun k => hx k.1)
      refine S.iso_obj (S.prod (hx j) hy) fun i => Iso.symm ⟨?_, ?_⟩
      · exact (Obj.eval (fun k => (X k i).obj) j).prod
          (Hom.pi (fun k => Obj.eval (fun k => (X k i).obj) k.1))
      · exact (Equiv.piSplitAt j (fun k => (X k i).obj)).bijective

theorem pi (S : UIStable u A) {κ : Type} [Finite κ]
    {X : κ → ∀ i, (A i).Bundle} (hx : ∀ j, UI u (X j)) :
    UI u (fun i => Bundle.pi (fun j => X j i)) :=
  letI := Fintype.ofFinite κ
  piAux S _ rfl hx

theorem pack (S : UIStable u A) {n : ℕ} {X : Fin n → ∀ i, (A i).Bundle}
    (hx : ∀ j, UI u (X j)) :
    UI u (fun i => Bundle.pack (fun j => X j i)) := by
  induction n with
  | zero =>
    exact S.iso_obj S.unit fun i => Obj.packFoldIso (fun j => (X j i).obj)
  | succ n ih =>
    refine S.iso_obj
      (S.tens (hx 0) (ih (X := fun j => X j.succ) (fun j => hx j.succ))) fun i => ?_
    exact (Iso.tens (.refl (X 0 i).obj)
      (Obj.packFoldIso (fun j : Fin n => (X j.succ i).obj)).symm).trans
        (Obj.packFoldIso (fun j => (X j i).obj))

theorem tensor (S : UIStable u A) {κ : Type*} [Finite κ] {X : κ → ∀ i, (A i).Bundle}
    (hx : ∀ j, UI u (X j)) :
    UI u (fun i => Bundle.tensor (fun j => X j i)) :=
  S.pack (X := fun j => X (Cat.enumFin κ j)) (fun _ => hx _)

end UIStable

namespace Resolution

/-- Resolution of a UI bundle, with itself as cover. -/
def ofUI (S : UIStable u A) {X : ∀ i, (A i).Bundle} (h : UI u X) :
    Resolution u (fun i => (X i).obj) where
  kernel _ := Bundle.pi (fun j : Empty => nomatch j)
  cover := X
  ui_kernel := S.zero (fun _ => ⟨fun _ _ => funext (fun j => nomatch j)⟩)
  ui_cover := h
  inc _ := 0
  proj i := (X i).obj.id
  short i := by
    refine ⟨fun _ _ _ => funext (fun j => nomatch j), ?_, fun x => ⟨x,rfl⟩⟩
    simp [Hom.Exact]

variable {X Y : ∀ i, (A i).C.Obj}

def prod (S : UIStable u A) (r : Resolution u X) (s : Resolution u Y) :
    Resolution u (fun i => X i ×ₒ Y i) where
  kernel i := r.kernel i ×ᵦ s.kernel i
  cover i := r.cover i ×ᵦ s.cover i
  ui_kernel := S.prod r.ui_kernel s.ui_kernel
  ui_cover := S.prod r.ui_cover s.ui_cover
  inc i := (r.inc i).prodMap (s.inc i)
  proj i := (r.proj i).prodMap (s.proj i)
  short i := by
    refine ⟨(r.injective_inc i).prodMap (s.injective_inc i),
      Hom.exact_iff.mpr ?_, (r.surjective_proj i).prodMap (s.surjective_proj i)⟩
    intro p
    constructor
    · rintro ⟨x,rfl⟩
      exact Prod.ext ((r.short i).exact.apply_eq_zero x.1) ((s.short i).exact.apply_eq_zero x.2)
    · intro h
      obtain ⟨x, hx⟩ := (r.short i).exact.exists_eq (y := p.1) (congrArg Prod.fst h)
      obtain ⟨y, hy⟩ := (s.short i).exact.exists_eq (y := p.2) (congrArg Prod.snd h)
      exact ⟨(x,y), Prod.ext hx hy⟩

end Resolution

namespace UIStable

theorem controlled (S : UIStable u A) {X : ∀ i, (A i).Bundle} (h : UI u X) :
    Controlled u (fun i => (X i).obj) :=
  (Resolution.ofUI S h).controlled

theorem controlled_prod (S : UIStable u A) {X Y : ∀ i, (A i).C.Obj}
    (hx : Controlled u X) (hy : Controlled u Y) :
    Controlled u (fun i => X i ×ₒ Y i) := by
  obtain ⟨r⟩ := hx
  obtain ⟨s⟩ := hy
  exact (r.prod S s).controlled

end UIStable

end OAI.NumberTheory.BSD.AC
