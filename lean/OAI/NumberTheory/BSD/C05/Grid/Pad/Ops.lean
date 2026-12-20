module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Cut
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Induce
public import OAI.NumberTheory.BSD.C05.Grid.Rep.SubExact
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Prod
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Subquotients and finite sums/products of padded families

As usual, operations reduce definitionally at each tier to the
corresponding `Rep` operations. To construct the splitting isomorphisms
we use functor links: at each split vertex, we have a link along the
tensor-right functor using the padding object at that vertex.

Taking the subfamily of a cut requires flatness (tensor product exact).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Family
open ShaFiniteness Stage

variable {Λ : PadShape} {C : Stage} [C.Tensor] {Q : FamShape Λ} {Y : Padding Λ C}
  {D E F G : Family Q Y}

/-! ## Links at split vertices -/

def splitLink (D : Family Q Y) (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    ((Y.layer e.layer).obj y).tensRight.Link
      ((D.tier e.src).obj x) ((D.tier e.dst).obj z) :=
  ⟨(D.pads.split e s).symm⟩

lemma splitLink_symm (D : Family Q Y) (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    (D.splitLink e s).iso.symm = D.pads.split e s :=
  Obj.Iso.symm_symm _

section

variable {e : Edge} {x : (Q.shape e.src).Vtx} {y : (Λ.shape e.layer).Vtx}
  {z : (Q.shape e.dst).Vtx} {s : Q.VSplit e x y z}
  {A B : C.Obj}
  {l : ((Y.layer e.layer).obj y).tensRight.Link A B}

lemma splitLink_left {f g}
    (h : (D.splitLink e s).relHom l f g) :
    l.iso.symm.hom ∘ₒ g =
      f ⊗ₕ ((Y.layer e.layer).obj y).id ∘ₒ (D.pads.split e s).hom := by
  rw [← D.splitLink_symm]
  exact h.sq.vinv.w

lemma splitLink_right {f g}
    (h : l.relHom (D.splitLink e s) f g) :
    (D.pads.split e s).hom ∘ₒ g =
      f ⊗ₕ ((Y.layer e.layer).obj y).id ∘ₒ l.iso.symm.hom := by
  rw [← D.splitLink_symm]
  exact h.sq.vinv.w

end

lemma Hom.rel_split (f : D.Hom E) (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    (D.splitLink e s).relHom (E.splitLink e s)
      ((f.tier e.src).app x) ((f.tier e.dst).app z) :=
  (AddFun.Link.relHom_iff_sq ..).mpr
    (Sq.vinv (l := D.pads.split e s) (r := E.pads.split e s) ⟨f.comm e s⟩)

lemma relCut_splitLink_iff (D : Family Q Y) (e : Edge) {x y z} (s : Q.VSplit e x y z) (U u) :
    (D.splitLink e s).relCut U u ↔
      (D.pads.split e s).hom.map u = ((Y.layer e.layer).obj y).tensRight.cut U := by
  simp only [AddFun.Link.relCut, AddFun.Link.cut, splitLink]
  constructor
  · rintro rfl; rw [← Obj.Hom.comp_map, Obj.Iso.hom_symm_comp, Obj.Hom.id_map]
  · intro h
    rw [← h, ← Obj.Hom.comp_map, Obj.Iso.symm_hom_comp, Obj.Hom.id_map]

lemma Cut.rel_split (U : D.Cut) (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    (D.splitLink e s).relCut ((U.tier e.src).app x) ((U.tier e.dst).app z) :=
  (relCut_splitLink_iff ..).mpr (U.map_split e s)

/-! ## Subquotients -/

namespace Cut

variable (U : D.Cut)

@[implicit_reducible]
def quot : Family Q Y where
  tier t := (U.tier t).quot
  pads := Pads.ofJointEpi
    (fun e {_ _ _} s => ((D.splitLink e s).quot (U.rel_split e s)).iso.symm)
    (fun _ : Unit => D)
    (fun _ t => (U.tier t).proj)
    (fun t x => JointEpi.of_surjective () ((U.tier t).proj_surjective x))
    (fun _ e {_ _ _} s => splitLink_left ((D.splitLink e s).rel_proj (U.rel_split e s)))

lemma quot_tier (t) : U.quot.tier t = (U.tier t).quot := rfl

lemma quot_splitLink (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    U.quot.splitLink e s = (D.splitLink e s).quot (U.rel_split e s) :=
  AddFun.Link.ext (Obj.Iso.symm_symm _)

@[implicit_reducible]
def proj : D.Hom U.quot where
  tier t := (U.tier t).proj
  comm e {_ _ _} s := splitLink_left ((D.splitLink e s).rel_proj (U.rel_split e s))

lemma proj_tier (t) : U.proj.tier t = (U.tier t).proj := rfl

lemma proj_surjective : U.proj.Surjective := fun t => (U.tier t).proj_surjective

@[simp] lemma range_proj : U.proj.range = ⊤ :=
  ext_tier fun t => (U.tier t).range_proj

variable [C.TensorFlat]

@[implicit_reducible]
def sub : Family Q Y where
  tier t := (U.tier t).sub
  pads := Pads.ofJointMono
    (fun e {_ _ _} s => ((D.splitLink e s).sub (U.rel_split e s)).iso.symm)
    (fun _ : Unit => D)
    (fun _ t => (U.tier t).incl)
    (fun t x => JointMono.of_injective () ((U.tier t).incl_injective x))
    (fun _ e {_ _ _} s => splitLink_right ((D.splitLink e s).rel_incl (U.rel_split e s)))

lemma sub_tier (t) : U.sub.tier t = (U.tier t).sub := rfl

lemma sub_splitLink (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    U.sub.splitLink e s = (D.splitLink e s).sub (U.rel_split e s) :=
  AddFun.Link.ext (Obj.Iso.symm_symm _)

def incl : U.sub.Hom D where
  tier t := (U.tier t).incl
  comm e {_ _ _} s := splitLink_right ((D.splitLink e s).rel_incl (U.rel_split e s))

lemma incl_tier (t) : U.incl.tier t = (U.tier t).incl := rfl

lemma incl_injective : U.incl.Injective := fun t => (U.tier t).incl_injective

@[simp] lemma range_incl : U.incl.range = U := ext_tier fun t => (U.tier t).range_incl
@[simp] lemma ker_incl : U.incl.ker = ⊥ := ext_tier fun t => (U.tier t).ker_incl
@[simp] lemma ker_proj : U.proj.ker = U := ext_tier fun t => (U.tier t).ker_proj

lemma short : U.incl.Short U.proj := fun t => (U.tier t).short

end Cut

section
variable [C.TensorFlat]

namespace Hom

def restrict (φ : D.Hom E) (V : E.Cut) (h : φ.range ≤ V) : D.Hom V.sub :=
  ofJointMono (fun t => (φ.tier t).restrict _ (h t)) (fun _ : Unit => V.incl)
    (fun t x => JointMono.of_injective () (V.incl_injective t x)) (fun _ => ⟨φ, fun _ => rfl⟩)

def descend (φ : D.Hom E) (U : D.Cut) (h : U ≤ φ.ker) : U.quot.Hom E :=
  ofJointEpi (fun t => (φ.tier t).descend _ (h t)) (fun _ : Unit => U.proj)
    (fun t x => JointEpi.of_surjective () (U.proj_surjective t x)) (fun _ => ⟨φ, fun _ => rfl⟩)

@[simp] lemma incl_restrict (φ : D.Hom E) (V : E.Cut) (h : φ.range ≤ V) :
    V.incl.comp (φ.restrict V h) = φ := rfl

@[simp] lemma descend_proj (φ : D.Hom E) (U : D.Cut) (h : U ≤ φ.ker) :
    (φ.descend U h).comp U.proj = φ := rfl

variable (φ : D.Hom E) (U : D.Cut) (V : E.Cut)

def subMap (h : φ.map U ≤ V) : U.sub.Hom V.sub :=
  (φ.comp U.incl).restrict V (by
    rw [range, comp_map, map_top, Cut.range_incl]
    exact h)

def quotMap (h : φ.map U ≤ V) : U.quot.Hom V.quot :=
  (V.proj.comp φ).descend U (by
    rw [ker, comp_comap, comap_bot, Cut.ker_proj]
    exact map_le.mp h)

lemma subMap_tier (h : φ.map U ≤ V) (i) :
    (φ.subMap U V h).tier i = (φ.tier i).subMap _ _ (h i) := rfl

lemma quotMap_tier (h : φ.map U ≤ V) (i) :
    (φ.quotMap U V h).tier i = (φ.tier i).quotMap _ _ (h i) := rfl

lemma incl_subMap (h : φ.map U ≤ V) :
    V.incl.comp (φ.subMap U V h) = φ.comp U.incl := rfl

lemma quotMap_proj (h : φ.map U ≤ V) :
    (φ.quotMap U V h).comp U.proj = V.proj.comp φ := rfl

end Hom

namespace Cut

variable (U W : D.Cut)

/-- Interval object, denominator first. -/
abbrev interval : Family Q Y := (U.proj.map W).sub

def cls : W.sub.Hom (U.interval W) := U.proj.subMap W _ le_rfl

lemma incl_cls : (U.proj.map W).incl.comp (U.cls W) = U.proj.comp W.incl := rfl

lemma cls_tier (i) : (U.cls W).tier i = (U.tier i).cls (W.tier i) := rfl

lemma cls_surjective : (U.cls W).Surjective := fun i => (U.tier i).cls_surjective (W.tier i)

end Cut

namespace Hom

variable (φ : D.Hom E) (U W : D.Cut) (V Z : E.Cut)

def intervalMap (hu : φ.map U ≤ V) (hw : φ.map W ≤ Z) :
    (U.interval W).Hom (V.interval Z) :=
  (φ.quotMap U V hu).subMap _ _ (by
    rw [← comp_map, quotMap_proj, comp_map]
    exact V.proj.map_mono hw)

lemma intervalMap_tier (hu : φ.map U ≤ V) (hw : φ.map W ≤ Z) (i) :
    (φ.intervalMap U W V Z hu hw).tier i =
      (φ.tier i).intervalMap (U.tier i) (W.tier i) (V.tier i) (Z.tier i) (hu i) (hw i) := rfl

lemma intervalMap_cls (hu : φ.map U ≤ V) (hw : φ.map W ≤ Z) :
    (φ.intervalMap U W V Z hu hw).comp (U.cls W) =
      (V.cls Z).comp (φ.subMap W Z hw) := rfl

end Hom

namespace Cut

def inclusion (U V : D.Cut) (h : U ≤ V) : U.sub.Hom V.sub :=
  D.id.subMap U V (by rwa [Hom.id_map])

lemma incl_inclusion {U V : D.Cut} (h : U ≤ V) :
    V.incl.comp (U.inclusion V h) = U.incl :=
  rfl

lemma short_cls {U V : D.Cut} (h : U ≤ V) :
    (U.inclusion V h).Short (U.cls V) :=
  fun i => Rep.Cut.short_cls (h i)

end Cut
end

/-! ## Pi -/

section
open AddFun

variable {ι : Type} [Finite ι] (A : ι → Family Q Y)

@[implicit_reducible]
def pi : Family Q Y where
  tier t := Rep.pi fun i => (A i).tier t
  pads := Pads.ofJointMono
    (fun e {_ _ _} s => (Link.pi fun i => (A i).splitLink e s).iso.symm)
    A
    (fun i _ => Rep.eval _ i)
    (fun _ _ => jointMono_eval _)
    (fun i e {_ _ _} s =>
      splitLink_right (Link.rel_eval (fun j => (A j).splitLink e s) i))

lemma pi_tier (t) : (pi A).tier t = Rep.pi fun i => (A i).tier t := rfl

lemma pi_splitLink (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    (pi A).splitLink e s = Link.pi (fun i => (A i).splitLink e s) :=
  Link.ext (Obj.Iso.symm_symm _)

def eval (i : ι) : (pi A).Hom (A i) where
  tier _ := Rep.eval _ i
  comm e {_ _ _} s := splitLink_right (Link.rel_eval (fun j => (A j).splitLink e s) i)

def single [DecidableEq ι] (i : ι) : (A i).Hom (pi A) where
  tier t := Rep.single (fun j => (A j).tier t) i
  comm e {_ _ _} s := by exact splitLink_left (Link.rel_single (fun j => (A j).splitLink e s) i)

lemma eval_tier (i t) : (eval A i).tier t = Rep.eval (fun j => (A j).tier t) i := rfl

lemma single_tier [DecidableEq ι] (i t) :
    (single A i).tier t = Rep.single (fun j => (A j).tier t) i := rfl

variable {A} {B : ι → Family Q Y}

namespace Hom

def pi (φ : ∀ i, D.Hom (A i)) : D.Hom (Family.pi A) :=
  ofJointMono (fun t => Rep.Hom.pi fun i => (φ i).tier t)
    (eval A) (fun _ _ => jointMono_eval _) (fun i => ⟨φ i, fun _ => rfl⟩)

lemma pi_tier (φ : ∀ i, D.Hom (A i)) (t) :
    (pi φ).tier t = Rep.Hom.pi (fun i => (φ i).tier t) := rfl

@[simp] lemma eval_pi (φ : ∀ i, D.Hom (A i)) (i : ι) : (eval _ i).comp (pi φ) = φ i := rfl

lemma pi_ext {φ ψ : D.Hom (Family.pi A)}
    (h : ∀ i, (eval _ i).comp φ = (eval _ i).comp ψ) : φ = ψ := by
  exact congrArg pi (funext h)

def piMap (φ : ∀ i, (A i).Hom (B i)) : (Family.pi A).Hom (Family.pi B) :=
  pi (fun i => (φ i).comp (eval _ i))

lemma piMap_tier (φ : ∀ i, (A i).Hom (B i)) (t) :
    (piMap φ).tier t = Rep.Hom.piMap (fun i => (φ i).tier t) := rfl

end Hom

def Iso.pi (r : ∀ i, (A i).Iso (B i)) : (Family.pi A).Iso (Family.pi B) :=
  (Hom.piMap (fun i => (r i).hom)).iso (fun t =>
    (Rep.Iso.pi (fun i => (r i).tier t)).bijective)

@[implicit_reducible]
def Cut.pi (U : ∀ i, (A i).Cut) : (Family.pi A).Cut where
  tier t := Rep.Cut.pi (fun i => (U i).tier t)
  map_split e {_ _ _} s := by
    rw [← relCut_splitLink_iff, pi_splitLink]
    exact Link.rel_pi_cut (fun i => (U i).rel_split e s)

lemma Cut.pi_tier (U : ∀ i, (A i).Cut) (t) :
    (pi U).tier t = Rep.Cut.pi (fun i => (U i).tier t) := rfl

end

/-! ## Products -/

open AddFun

section
variable (D E)

@[implicit_reducible]
def prod : Family Q Y where
  tier t := (D.tier t).prod (E.tier t)
  pads := Pads.ofJointMono
    (fun e {_ _ _} s => ((D.splitLink e s).prod (E.splitLink e s)).iso.symm)
    (Bool.rec D E)
    (fun i t => Bool.rec ((D.tier t).fst (E.tier t)) ((D.tier t).snd (E.tier t)) i)
    (by
      intro t x
      apply JointMono.of_apply
      intro a h
      exact Prod.ext (h false) (h true))
    (by
      intro i e x y z s
      cases i
      · exact splitLink_right ((D.splitLink e s).rel_fst (E.splitLink e s))
      · exact splitLink_right ((D.splitLink e s).rel_snd (E.splitLink e s)))

lemma prod_tier (t) : (D.prod E).tier t = (D.tier t).prod (E.tier t) := rfl

lemma prod_splitLink (e : Edge) {x y z} (s : Q.VSplit e x y z) :
    (D.prod E).splitLink e s = (D.splitLink e s).prod (E.splitLink e s) :=
  Link.ext (Obj.Iso.symm_symm _)

def fst : (D.prod E).Hom D where
  tier t := (D.tier t).fst (E.tier t)
  comm e {_ _ _} s := splitLink_right ((D.splitLink e s).rel_fst (E.splitLink e s))

lemma fst_tier (t) : (D.fst E).tier t = (D.tier t).fst (E.tier t) := rfl

def snd : (D.prod E).Hom E where
  tier t := (D.tier t).snd (E.tier t)
  comm e {_ _ _} s := splitLink_right ((D.splitLink e s).rel_snd (E.splitLink e s))

lemma snd_tier (t) : (D.snd E).tier t = (D.tier t).snd (E.tier t) := rfl

namespace Hom

variable {D E}

def prod (φ : F.Hom D) (ψ : F.Hom E) : F.Hom (D.prod E) where
  tier t := (φ.tier t).prod (ψ.tier t)
  comm e {_ _ _} s := by
    exact splitLink_left ((φ.rel_split e s).prod (ψ.rel_split e s))

lemma prod_tier (φ : F.Hom D) (ψ : F.Hom E) (t) :
    (φ.prod ψ).tier t = (φ.tier t).prod (ψ.tier t) := rfl

@[simp] lemma fst_prod (φ : F.Hom D) (ψ : F.Hom E) : (D.fst E).comp (φ.prod ψ) = φ := rfl
@[simp] lemma snd_prod (φ : F.Hom D) (ψ : F.Hom E) : (D.snd E).comp (φ.prod ψ) = ψ := rfl

lemma prod_ext {φ ψ : F.Hom (D.prod E)} (h : (D.fst E).comp φ = (D.fst E).comp ψ)
    (g : (D.snd E).comp φ = (D.snd E).comp ψ) : φ = ψ :=
  congrArg₂ prod h g

def prodMap (φ : F.Hom D) (ψ : G.Hom E) : (F.prod G).Hom (D.prod E) :=
  (φ.comp (F.fst G)).prod (ψ.comp (F.snd G))

lemma prodMap_tier (φ : F.Hom D) (ψ : G.Hom E) (t) :
    (φ.prodMap ψ).tier t = (φ.tier t).prodMap (ψ.tier t) := rfl

end Hom

def inl : D.Hom (D.prod E) := D.id.prod 0
def inr : E.Hom (D.prod E) := Hom.prod 0 E.id

lemma inl_tier (t) : (D.inl E).tier t = (D.tier t).inl (E.tier t) := rfl
lemma inr_tier (t) : (D.inr E).tier t = (D.tier t).inr (E.tier t) := rfl

lemma inl_fst_add_inr_snd :
    (D.inl E).comp (D.fst E) + (D.inr E).comp (D.snd E) = (D.prod E).id :=
  Hom.ext_tier fun t => Rep.inl_fst_add_inr_snd (D.tier t) (E.tier t)

end

@[implicit_reducible]
def Cut.prod (U : D.Cut) (V : E.Cut) : (D.prod E).Cut where
  tier t := (U.tier t).prod (V.tier t)
  map_split e {_ _ _} s := by
    rw [← relCut_splitLink_iff, prod_splitLink]
    exact (U.rel_split e s).prod (V.rel_split e s)

lemma Cut.prod_tier (U : D.Cut) (V : E.Cut) (t) :
    (U.prod V).tier t = (U.tier t).prod (V.tier t) := rfl

def Iso.prod (r : D.Iso F) (s : E.Iso G) : (D.prod E).Iso (F.prod G) :=
  (r.hom.prodMap s.hom).iso (fun t => ((r.tier t).prod (s.tier t)).bijective)

/-! ## Zero -/

@[implicit_reducible]
def zero (Q : FamShape Λ) (Y : Padding Λ C) : Family Q Y where
  tier _ := Rep.zero _ _
  pads :=
    let X : Family Q Y := pi (fun i : Empty => i.elim)
    have h : X.tier = fun _ => Rep.zero _ _ := funext fun _ =>
      congrArg Rep.pi (funext fun i => i.elim)
    h ▸ X.pads

lemma zero_tier (t) : (zero Q Y).tier t = Rep.zero _ _ := rfl

instance zero_subsingleton (t x) : Subsingleton (((zero Q Y).tier t).obj x) :=
  Rep.zero_subsingleton x

end OAI.NumberTheory.BSD.C05.Family
