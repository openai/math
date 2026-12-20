module

public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.Cat.Conj
public import OAI.NumberTheory.BSD.AG.VB.Triv
import OAI.NumberTheory.BSD.Cat.Mat.Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.AffEval

open AG ShaFiniteness Stage Function

variable {X : Space} {U V T : VB X}
variable {C : Stage} {W : C.Obj}

structure Split (X : Space) : Prop where
  retract (U : VB X) : ∃ (n : ℕ) (i : U ⟶ᵥ VB.triv X (Fin n)), ∃ r, VB.Hom.comp r i = U.id
  ses {U V T : VB X} {f : U ⟶ᵥ V} {g : V ⟶ᵥ T} : VB.SES f g →
    ∃ (p : V ⟶ᵥ U) (s : T ⟶ᵥ V),
      p.comp f = U.id ∧ g.comp s = T.id ∧ f.comp p + s.comp g = V.id

variable (ρ : O X →+* W.End)

section Trivial

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def matrix (f : VB.triv X I ⟶ᵥ VB.triv X J) : C.copies I W ⟶ₒ C.copies J W :=
  W.matrix ρ f.trivMat

lemma matrix_apply (f : VB.triv X I ⟶ᵥ VB.triv X J) (x) (j) :
    matrix ρ f x j = ∑ i, ρ (f.trivMat j i) (x i) :=
  Obj.matrix_apply ρ f.trivMat x j

lemma matrix_id :
    matrix ρ (VB.triv X I).id = (C.copies I W).id := by
  rw [matrix, VB.Hom.id_trivMat, Obj.matrix_one]
  rfl

lemma matrix_comp (g : VB.triv X J ⟶ᵥ VB.triv X K) (f : VB.triv X I ⟶ᵥ VB.triv X J) :
    matrix ρ (g.comp f) = matrix ρ g ∘ₒ matrix ρ f := by
  rw [matrix, VB.Hom.comp_trivMat, Obj.matrix_mul]
  rfl

lemma matrix_add (f g : VB.triv X I ⟶ᵥ VB.triv X J) :
    matrix ρ (f + g) = matrix ρ f + matrix ρ g := by
  rw [matrix, VB.Hom.add_trivMat, Obj.matrix_add]
  rfl

def entrywise (I : Type) [Finite I] (e : W.End) : (C.copies I W).End :=
  Obj.Hom.piMap (fun _ => e)

lemma matrix_singleton (f : VB.triv X Unit ⟶ᵥ VB.triv X Unit) :
    matrix ρ f = entrywise Unit (ρ (f.trivMat () ())) := by
  apply Obj.Hom.ext
  intro x
  funext i
  rw [matrix_apply, Finset.univ_unique, Finset.sum_singleton]
  rfl

lemma matrix_comm (e : W.End) (he : ∀ a, Commute e (ρ a))
    (f : VB.triv X I ⟶ᵥ VB.triv X J) :
    entrywise J e ∘ₒ matrix ρ f = matrix ρ f ∘ₒ entrywise I e := by
  apply Obj.Hom.ext
  intro x
  funext j
  change e (matrix _ _ _ _) = matrix _ _ _ _
  rw [matrix_apply, matrix_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (he _).eq (x i)

lemma matrix_osmul (a : O X) (f : VB.triv X I ⟶ᵥ VB.triv X J) :
    matrix ρ (a • f) = entrywise J (ρ a) ∘ₒ matrix ρ f := by
  apply Obj.Hom.ext
  intro x
  funext j
  change matrix _ _ _ _ = ρ a (matrix _ _ _ _)
  rw [matrix_apply, matrix_apply, map_sum, VB.Hom.osmul_trivMat]
  simp

lemma matrix_smul {A : Type} [CommRing A] [Over A X] (k : C.Scalars A)
    (hk : ∀ a, ρ (algebraMap A (O X) a) = k.map W a)
    (a : A) (f : VB.triv X I ⟶ᵥ VB.triv X J) :
    matrix ρ (a • f) = k.map _ a ∘ₒ matrix ρ f := by
  change matrix ρ (algebraMap A (O X) a • f) = _
  rw [matrix_osmul, hk]
  congr 1
  apply Obj.Hom.ext
  intro x
  funext j
  exact (k.comm_apply (Obj.eval _ j) a x).symm

end Trivial

namespace Split

variable (sp : Split X)

def n (U) := (sp.retract U).choose
def i (U) : U ⟶ᵥ VB.triv X (Fin (sp.n U)) := (sp.retract U).choose_spec.choose
def r (U) : VB.triv X (Fin (sp.n U)) ⟶ᵥ U := (sp.retract U).choose_spec.choose_spec.choose

lemma ri (U) : (sp.r U).comp (sp.i U) = U.id :=
  (sp.retract U).choose_spec.choose_spec.choose_spec

/-- Non-unital representation on copies of W. -/
def m (f : U ⟶ᵥ V) : C.copies (Fin (sp.n U)) W ⟶ₒ C.copies (Fin (sp.n V)) W :=
  matrix ρ ((sp.i V).comp (f.comp (sp.r U)))

lemma m_comp (g : V ⟶ᵥ T) (f : U ⟶ᵥ V) :
    sp.m ρ (g.comp f) = sp.m ρ g ∘ₒ sp.m ρ f := by
  unfold m
  rw [← matrix_comp, VB.Hom.assoc, VB.Hom.assoc, VB.Hom.assoc,
    ← VB.Hom.assoc (sp.r V), sp.ri, VB.Hom.id_comp]

lemma m_add (f g : U ⟶ᵥ V) : sp.m ρ (f + g) = sp.m ρ f + sp.m ρ g := by
  unfold m
  rw [VB.Hom.add_comp, VB.Hom.comp_add, matrix_add]

def obj (U : VB X) := (sp.m ρ U.id).range.sub
def incl (U) : sp.obj ρ U ⟶ₒ C.copies (Fin (sp.n U)) W :=
  (sp.m ρ U.id).range.incl

lemma inj (U) : Injective (sp.incl ρ U) := Obj.Cut.incl_injective _

lemma fixed (x : sp.obj ρ U) : sp.m ρ U.id (sp.incl ρ U x) = sp.incl ρ U x := by
  have mem : sp.incl ρ U x ∈ (sp.m ρ U.id).range := x.property
  obtain ⟨_, e⟩ := Obj.Hom.mem_range.mp mem
  rw [← e, ← Obj.Hom.comp_apply, ← m_comp, VB.Hom.id_comp]

def map (f : U ⟶ᵥ V) : sp.obj ρ U ⟶ₒ sp.obj ρ V :=
  (sp.m ρ V.id).toRange ∘ₒ sp.m ρ f ∘ₒ sp.incl ρ U

lemma incl_map (f : U ⟶ᵥ V) (x) :
    sp.incl ρ V (sp.map ρ f x) = sp.m ρ f (sp.incl ρ U x) := by
  change sp.m ρ V.id (sp.m ρ f (sp.incl ρ U x)) = _
  rw [← Obj.Hom.comp_apply, ← m_comp, VB.Hom.id_comp]

lemma map_id (U) : sp.map ρ U.id = (sp.obj ρ U).id := by
  refine Obj.Hom.ext fun x => sp.inj ρ U ?_
  rw [incl_map, fixed]
  rfl

lemma map_comp (g : V ⟶ᵥ T) (f : U ⟶ᵥ V) :
    sp.map ρ (g.comp f) = sp.map ρ g ∘ₒ sp.map ρ f := by
  refine Obj.Hom.ext fun x => sp.inj ρ T ?_
  rw [incl_map, m_comp, Obj.Hom.comp_apply, Obj.Hom.comp_apply, incl_map, incl_map]

set_option backward.isDefEq.respectTransparency false in
lemma map_add (f g : U ⟶ᵥ V) :
    sp.map ρ (f + g) = sp.map ρ f + sp.map ρ g := by
  rw [map, map, map, m_add, Obj.Hom.add_comp, Obj.Hom.comp_add]

lemma map_zero : sp.map ρ (0 : U ⟶ᵥ V) = 0 := by
  simpa using (sp.map_add ρ (0 : U ⟶ᵥ V) 0).symm

lemma map_short {f : U ⟶ᵥ V} {g : V ⟶ᵥ T} (h : VB.SES f g) :
    (sp.map ρ f).Short (sp.map ρ g) := by
  obtain ⟨p, s, ep, es, eq⟩ := sp.ses h
  have left : LeftInverse (sp.map ρ p) (sp.map ρ f) := fun x => by
    rw [← Obj.Hom.comp_apply, ← map_comp, ep, map_id]; rfl
  have right : RightInverse (sp.map ρ s) (sp.map ρ g) := fun x => by
    rw [← Obj.Hom.comp_apply, ← map_comp, es, map_id]; rfl
  refine ⟨left.injective, ?_, right.surjective⟩
  ext x
  rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    have z : g.comp f = 0 := VB.Hom.ext fun a => (h.exact a).linearMap_comp_eq_zero
    rw [← Obj.Hom.comp_apply, ← map_comp, z, map_zero]
    rfl
  · intro hx
    refine ⟨sp.map ρ p x, ?_⟩
    have e := congrArg (sp.map ρ) eq
    rw [map_add, map_comp, map_comp, map_id] at e
    simpa [hx] using DFunLike.congr_fun e x

@[implicit_reducible] def eval : LexMod (.empty X) C where
  obj U := sp.obj ρ U.vb
  map _ _ f := sp.map ρ f
  map_id _ := sp.map_id ρ _
  map_comp _ _ _ := sp.map_comp ρ
  map_add _ _ := sp.map_add ρ
  map_ses _ _ _ _ _ h := (sp.map_short ρ h).lexact

lemma exact : (sp.eval ρ).Exact :=
  fun _ => ⟨fun h => sp.map_short ρ h⟩

lemma linear {A : Type} [CommRing A] [Over A X] (k : C.Scalars A)
    (hk : ∀ a, ρ (algebraMap A (O X) a) = k.map W a) :
    (sp.eval ρ).IsLinear k where
  map_smul U V a f := by
    refine Obj.Hom.ext fun x => sp.inj ρ V.vb ?_
    change sp.incl _ _ (sp.map ρ (a • f) x) =
      sp.incl _ _ (k.map _ a (sp.map ρ f x))
    rw [incl_map, k.comm_apply, incl_map, m, m, VB.Hom.smul_comp, VB.Hom.comp_smul,
      matrix_smul _ k hk]
    rfl

section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def coord : sp.obj ρ (VB.triv X I) ≅ₒ C.copies I W where
  hom := matrix ρ (sp.r (VB.triv X I)) ∘ₒ sp.incl ρ _
  bijective := by
    let V := VB.triv X I
    have i_r : matrix ρ (sp.i V) ∘ₒ matrix ρ (sp.r V) = sp.m ρ V.id := by
      rw [← matrix_comp, m, VB.Hom.id_comp]
    have ri (y) : matrix ρ (sp.r V) (matrix ρ (sp.i V) y) = y := by
      rw [← Obj.Hom.comp_apply, ← matrix_comp, sp.ri, matrix_id]; rfl
    constructor
    · intro x y h
      have h' := congrArg (matrix ρ (sp.i V)) h
      rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, ← Obj.Hom.comp_apply, i_r, fixed,
        ← Obj.Hom.comp_apply, i_r, fixed] at h'
      exact sp.inj ρ V h'
    · intro y
      refine ⟨(sp.m ρ V.id).toRange (matrix ρ (sp.i V) y), ?_⟩
      change matrix ρ _ (sp.m ρ V.id (matrix ρ (sp.i V) y)) = y
      rw [← i_r, Obj.Hom.comp_apply, ri, ri]

lemma coord_map (f : VB.triv X I ⟶ᵥ VB.triv X J) (x) :
    sp.coord ρ (sp.map ρ f x) = matrix ρ f (sp.coord ρ x) := by
  change matrix ρ _ (sp.incl _ _ _) = matrix ρ _ (matrix ρ _ _)
  rw [incl_map, m, ← Obj.Hom.comp_apply, ← matrix_comp, ← VB.Hom.assoc, sp.ri,
    VB.Hom.id_comp, matrix_comp]; rfl

end

/-- Base frame. -/
def gauge : (sp.eval ρ).base ≅ₒ W :=
  (sp.coord (I := Unit) ρ).trans
    ⟨Obj.eval _ (), fun _ _ h => funext fun _ => h, fun x => ⟨fun _ => x, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
lemma gauge_scalar (a : O X) :
    (sp.gauge ρ).conj ((sp.eval ρ).hom (a • (0 : Line X).vb.id)) = ρ a := by
  apply Obj.Iso.conj_eq_iff.mpr
  refine Obj.Hom.ext fun x => ?_
  change sp.coord ρ (sp.map ρ (a • (VB.triv X Unit).id) x) () = _
  rw [coord_map, matrix_osmul, matrix_id]
  rfl

variable (e : W.End)

def lift (U : VB X) : (sp.obj ρ U).End :=
  (sp.m ρ U.id).toRange ∘ₒ entrywise _ e ∘ₒ sp.incl ρ U

variable (he : ∀ a, Commute e (ρ a))
include he

lemma entrywise_m (f : U ⟶ᵥ V) (x) :
    entrywise _ e (sp.m ρ f x) = sp.m ρ f (entrywise _ e x) :=
  DFunLike.congr_fun (matrix_comm ρ e he _) x

lemma incl_lift (x : sp.obj ρ U) :
    sp.incl ρ U (sp.lift ρ e U x) = entrywise _ e (sp.incl ρ U x) := by
  change sp.m ρ U.id (entrywise _ e (sp.incl ρ U x)) = _
  rw [← entrywise_m _ _ _ he, fixed]

lemma lift_map (f : U ⟶ᵥ V) :
    sp.lift ρ e V ∘ₒ sp.map ρ f = sp.map ρ f ∘ₒ sp.lift ρ e U := by
  refine Obj.Hom.ext fun x => sp.inj ρ V ?_
  rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, incl_lift _ _ _ he, incl_map, incl_map,
    incl_lift _ _ _ he, entrywise_m _ _ _ he]

lemma coord_lift {I : Type} [Fintype I] [DecidableEq I]
    (x : sp.obj ρ (VB.triv X I)) :
    sp.coord ρ (sp.lift ρ e _ x) = entrywise _ e (sp.coord ρ x) := by
  change matrix ρ _ (sp.incl _ _ _) = _
  rw [incl_lift _ _ _ he]
  exact (DFunLike.congr_fun (matrix_comm ρ e he _) _).symm

lemma lifts : ∃ f : (sp.eval ρ).Hom (sp.eval ρ), (sp.gauge ρ).conj f.base = e := by
  refine ⟨⟨fun U => sp.lift ρ e U.vb, fun _ _ => sp.lift_map ρ e he⟩,
    Obj.Iso.conj_eq_iff.mpr (Obj.Hom.ext fun x => congrFun (sp.coord_lift ρ e he x) ())⟩

end Split

end OAI.NumberTheory.BSD.C11.AffEval
