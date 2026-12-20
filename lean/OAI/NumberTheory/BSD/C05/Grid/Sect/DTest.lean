module
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C05.Grid.Raise.LexVal
public import OAI.NumberTheory.BSD.Cat.VolLe
import OAI.NumberTheory.BSD.C04.Wall.Lexact

/-!
# Finite linear tests on grids

A `DTest` is a finite system of linear equations involving restriction maps among
tiny faces at a common width. Applying to a diagram gives its solution object,
a kernel between finite biproducts. We give basic API, functoriality and left
exactness; also provide the label action and inheritance of pencil exactness.

* `t.obj d W` elements are tuples `x.val c`, with equation `t.eqn d W x.val = 0`.
* `t.proj d W c`, `t.lift ...` to project from and lift to the kernel.
* `t.vol d W` solution length.
* `t.map φ W` for diagram hom `φ`; `t.between ...` for a natural transformation
  at just one width to another.
* `t.op d a` graded label action on `t.obj d`.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

/-- Finite test. -/
structure DTest (ι : Bool → Type) where
  Col : Type
  Row : Type
  [finiteCol : Finite Col]
  [finiteRow : Finite Row]
  src : Col → PCFace ι
  tgt : Row → PCFace ι
  mat : Row → Col → ℤ
  incidence : ∀ {r c}, mat r c ≠ 0 → src c ≤ tgt r

attribute [instance] DTest.finiteCol DTest.finiteRow

namespace DTest

variable {ι : Bool → Type} (t : DTest ι)

/-- Push faces through a monotone map. -/
@[implicit_reducible] def push {κ : Bool → Type}
    (f : PCFace ι → PCFace κ) (hf : Monotone f) : DTest κ where
  Col := t.Col
  Row := t.Row
  src := f ∘ t.src
  tgt := f ∘ t.tgt
  mat := t.mat
  incidence h := hf (t.incidence h)

variable [∀ b, Finite (ι b)]
variable {M : MarkAlg} {C : Stage}

section Basic

variable (d : GDiag M ι C) (W : DWidth ι)

/-- Test domain. -/
@[implicit_reducible] def dom : C.Obj := C.pi fun c => d.cell (t.src c) W

/-- Test codomain. -/
@[implicit_reducible] def cod : C.Obj := C.pi fun r => d.cell (t.tgt r) W

/-- Matrix entry. -/
def entry (r : t.Row) (c : t.Col) : d.cell (t.src c) W ⟶ₒ d.cell (t.tgt r) W :=
  if h : t.mat r c = 0 then 0 else t.mat r c • d.res (t.incidence h) W

/-- Equation matrix. -/
def eqn : t.dom d W ⟶ₒ t.cod d W :=
  Obj.Hom.matrix (t.entry d W)

/-- Solution object. -/
@[implicit_reducible] def obj : C.Obj := (t.eqn d W).ker.sub

/-- Solution length. -/
def vol : ℝ := (t.obj d W).vol

/-- Inclusion. -/
def incl : t.obj d W ⟶ₒ t.dom d W := (t.eqn d W).ker.incl

/-- Projection from solution object to a variable. -/
def proj (c : t.Col) : t.obj d W ⟶ₒ d.cell (t.src c) W :=
  Obj.eval _ c ∘ₒ t.incl d W

theorem entry_of_zero {r c} (h : t.mat r c = 0) : t.entry d W r c = 0 :=
  dite_eq_left h

theorem entry_of_le {r c} (h : t.src c ≤ t.tgt r) :
    t.entry d W r c = t.mat r c • d.res h W := by
  unfold entry; split
  · rename_i h
    rw [h, zero_smul]
  · rfl

theorem entry_apply {r c} (h : t.src c ≤ t.tgt r) (x) :
    t.entry d W r c x = t.mat r c • d.res h W x := by
  rw [t.entry_of_le d W h]
  exact map_zsmul (Obj.evalAt x) _ _

theorem eqn_apply [Fintype t.Col] (x : t.dom d W) (r) :
    t.eqn d W x r = ∑ c, t.entry d W r c (x c) :=
  Obj.Hom.matrix_apply _ x r

theorem incl_apply (x) : t.incl d W x = x.val := rfl
theorem proj_apply (c) (x) : t.proj d W c x = x.val c := rfl

theorem incl_lexact : (t.incl d W).LExact (t.eqn d W) :=
  Obj.Hom.lexact_ker _

theorem incl_injective : Function.Injective (t.incl d W) := (t.incl_lexact d W).1

theorem vol_nonneg : 0 ≤ t.vol d W := Obj.vol_nonneg _

theorem vol_le_sum [Fintype t.Col] :
    t.vol d W ≤ ∑ c, (d.cell (t.src c) W).vol := by
  rw [← Obj.vol_pi (fun c => d.cell (t.src c) W), vol, obj, Obj.Cut.vol_sub]
  exact Obj.Cut.len_le_vol _

theorem vol_shift (T) : t.vol (d.shift T) W = t.vol d (W + T) := rfl

variable {d W}

theorem solve (x : t.obj d W) : t.eqn d W x.val = 0 := x.2

theorem proj_ext {x y : t.obj d W} (h : ∀ c, t.proj d W c x = t.proj d W c y) :
    x = y :=
  Subtype.ext (funext h)

theorem proj_eq_zero {x : t.obj d W} (h : ∀ c, t.proj d W c x = 0) : x = 0 :=
  t.proj_ext h

def lift {X : C.Obj} (f : X ⟶ₒ t.dom d W) (h : ∀ x, t.eqn d W (f x) = 0) :
    X ⟶ₒ t.obj d W :=
  f.restrict _ (Obj.Hom.range_le_ker.mpr (Obj.Hom.ext h))

@[simp] theorem incl_lift {X : C.Obj} (f : X ⟶ₒ t.dom d W) (h) (x) :
    t.incl d W (t.lift f h x) = f x := rfl

@[simp] theorem proj_lift {X : C.Obj} (f : X ⟶ₒ t.dom d W) (h) (c) (x) :
    t.proj d W c (t.lift f h x) = f x c := rfl

theorem vol_eq_zero (h : ∀ c, (d.cell (t.src c) W).vol = 0) :
    t.vol d W = 0 := by
  let := Fintype.ofFinite t.Col
  exact le_antisymm (by simpa [h] using t.vol_le_sum d W) (t.vol_nonneg ..)

end Basic

/-! ### Transforming solutions by natural maps -/

variable {d d' d'' : GDiag M ι C} {U V W : DWidth ι}

/-- A family of maps natural in face restrictions. -/
structure NatMap (d d' : GDiag M ι C) (U V : DWidth ι) where
  app (f : PCFace ι) : d.cell f U ⟶ₒ d'.cell f V
  res : ∀ {f g} (h : f ≤ g), app g ∘ₒ d.res h U = d'.res h V ∘ₒ app f

def NatMap.ofHom (φ : d ⟶ᵣ d') (W) : NatMap d d' W W where
  app f := φ.app ⟨f,W⟩
  res h := φ.naturality_res h W

def NatMap.op (d : GDiag M ι C) (a : FLbl M ι) (U V) : NatMap d d U V where
  app f := (d.op f a).run U V
  res h := (d.res_op h a U V).symm

section

variable (p : NatMap d d' U V)

def onDom : t.dom d U ⟶ₒ t.dom d' V := Obj.Hom.piMap (fun c => p.app (t.src c))

def onCod : t.cod d U ⟶ₒ t.cod d' V := Obj.Hom.piMap (fun r => p.app (t.tgt r))

theorem onDom_apply (x) (c) : t.onDom p x c = p.app (t.src c) (x c) := rfl

theorem onCod_apply (x) (r) : t.onCod p x r = p.app (t.tgt r) (x r) := rfl

theorem comm_entry (r c) (x) :
    p.app (t.tgt r) (t.entry d U r c x) =
      t.entry d' V r c (p.app (t.src c) x) := by
  by_cases h : t.mat r c = 0
  · rw [t.entry_of_zero _ _ h, t.entry_of_zero _ _ h]
    exact map_zero _
  · rw [t.entry_apply _ _ (t.incidence h), t.entry_apply _ _ (t.incidence h), map_zsmul]
    exact congrArg (_ • ·) (DFunLike.congr_fun (p.res (t.incidence h)) x)

theorem comm_eqn_apply (x) :
    t.onCod p (t.eqn d U x) = t.eqn d' V (t.onDom p x) := by
  let := Fintype.ofFinite t.Col
  funext r
  rw [onCod_apply, eqn_apply, map_sum, eqn_apply]
  exact Finset.sum_congr rfl fun c _ => t.comm_entry p r c (x c)

theorem comm_eqn :
    t.onCod p ∘ₒ t.eqn d U = t.eqn d' V ∘ₒ t.onDom p :=
  Obj.Hom.ext (t.comm_eqn_apply p)

/-- Transform solutions. -/
def between : t.obj d U ⟶ₒ t.obj d' V :=
  t.lift (t.onDom p ∘ₒ t.incl d U) (fun x => by
    rw [Obj.Hom.comp_apply, ← comm_eqn_apply, incl_apply, solve, map_zero])

@[simp] theorem proj_between (x) (c) :
    t.proj d' V c (t.between p x) = p.app (t.src c) (t.proj d U c x) := rfl

theorem between_val (x) : (t.between p x).val = t.onDom p x.val := rfl

theorem between_injective (h : ∀ c, Function.Injective (p.app (t.src c))) :
    Function.Injective (t.between p) :=
  fun _ _ e => t.proj_ext fun c => h c (congrArg (t.proj d' V c) e)

-- If the image of a tuple solves, and p injective on rows, then original tuple solves.
theorem solves_of_map (x) (h : t.eqn d' V (t.onDom p x) = 0)
    (hp : ∀ r, Function.Injective (p.app (t.tgt r))) : t.eqn d U x = 0 := by
  rw [← comm_eqn_apply] at h
  exact funext fun r => hp r ((congrFun h r).trans (map_zero _).symm)

theorem between_bijective (hc : ∀ c, Function.Bijective (p.app (t.src c)))
    (hr : ∀ r, Function.Injective (p.app (t.tgt r))) :
    Function.Bijective (t.between p) := by
  refine ⟨t.between_injective p (fun c => (hc c).1), fun y => ?_⟩
  choose x hx using fun c => (hc c).2 (t.proj d' V c y)
  have h : t.onDom p x = y.val := funext hx
  refine ⟨⟨x, t.solves_of_map p x ?_ hr⟩, Subtype.ext h⟩
  rw [h, solve]

theorem between_lexact (q : NatMap d' d'' V W)
    (hc : ∀ c, (p.app (t.src c)).LExact (q.app (t.src c)))
    (hr : ∀ r, Function.Injective (p.app (t.tgt r))) :
    (t.between p).LExact (t.between q) := by
  refine ⟨t.between_injective p (fun c => (hc c).1), Obj.Hom.exact_iff.mpr fun y => ?_⟩
  constructor
  · rintro ⟨x, rfl⟩
    exact t.proj_eq_zero fun c => (hc c).exact.apply_eq_zero (x.val c)
  · intro h
    have hz c : q.app (t.src c) (y.val c) = 0 := congrArg (t.proj d'' W c) h
    choose x hx using fun c => (hc c).exact.exists_eq (hz c)
    have e : t.onDom p x = y.val := funext hx
    refine ⟨⟨x, t.solves_of_map p x ?_ hr⟩, Subtype.ext e⟩
    rw [e, solve]

end

/-! ### Functoriality on diagrams -/

def map (φ : d ⟶ᵣ d') (W : DWidth ι) : t.obj d W ⟶ₒ t.obj d' W :=
  t.between (NatMap.ofHom φ W)

@[simp] theorem proj_map (φ : d ⟶ᵣ d') (x) (c) :
    t.proj d' W c (t.map φ W x) = φ.app ⟨t.src c, W⟩ (t.proj d W c x) := rfl

@[simp] theorem map_id (d : GDiag M ι C) (W) : t.map d.id W = (t.obj d W).id := rfl

theorem map_comp (φ : d ⟶ᵣ d') (ψ : d' ⟶ᵣ d'') (W) :
    t.map (ψ.comp φ) W = t.map ψ W ∘ₒ t.map φ W := rfl

theorem map_add (φ ψ : d ⟶ᵣ d') (W) : t.map (φ + ψ) W = t.map φ W + t.map ψ W := rfl

theorem map_lexact {φ : d ⟶ᵣ d'} {ψ : d' ⟶ᵣ d''} (h : φ.LExact ψ) (W) :
    (t.map φ W).LExact (t.map ψ W) :=
  t.between_lexact (NatMap.ofHom φ W) (NatMap.ofHom ψ W) (fun _ => h _) (fun _ => (h _).1)

theorem vol_le {φ : d ⟶ᵣ d'} {ψ : d' ⟶ᵣ d''} (h : φ.LExact ψ) (W) :
    t.vol d' W ≤ t.vol d W + t.vol d'' W :=
  (t.map_lexact h W).vol_le

def mapIso (e : d ≅ᵣ d') (W) : t.obj d W ≅ₒ t.obj d' W :=
  ⟨t.map e.hom W, t.between_bijective (NatMap.ofHom e.hom W)
    (fun _ => e.bijective _) (fun _ => (e.bijective _).1)⟩

theorem vol_iso (e : d ≅ᵣ d') (W) : t.vol d W = t.vol d' W :=
  (t.mapIso e W).vol_eq

section

variable {κ : Type} [Finite κ] (D : κ → GDiag M ι C) (W : DWidth ι)

/-- Canonical comparison to biproduct of solution objects. -/
def piIso : t.obj (Rep.pi D) W ≅ₒ C.pi (fun i => t.obj (D i) W) :=
  ⟨Obj.Hom.pi (fun i => t.map (Rep.eval D i) W), by
    constructor
    · intro x y h
      exact t.proj_ext (fun c => funext fun i => congrArg (t.proj (D i) W c) (congrFun h i))
    · intro y
      let x : t.dom (Rep.pi D) W := fun c i => (y i).val c
      have : t.eqn (Rep.pi D) W x = 0 := by
        funext r i
        have hi := t.comm_eqn_apply (NatMap.ofHom (Rep.eval D i) W) x
        exact congrFun (hi.trans (t.solve (y i))) r
      exact ⟨⟨x, this⟩, rfl⟩⟩

end

theorem vol_pi {κ : Type} [Fintype κ] (D : κ → GDiag M ι C) (W) :
    t.vol (Rep.pi D) W = ∑ i, t.vol (D i) W :=
  (t.piIso D W).vol_eq.trans (Obj.vol_pi _)

theorem lexVal (W) : LexVal (fun d : GDiag M ι C => t.vol d W) where
  iso e := t.vol_iso e W
  add_pi D := t.vol_pi D W
  lex h := t.vol_le h W

/-! ### Actions on solutions -/

variable (d)

/-- Label action on solutions. -/
def op (a : FLbl M ι) : GOp (t.obj d) (t.obj d) where
  deg := a.deg
  run U V := t.between (NatMap.op d a U V)
  off {U _} h := Obj.Hom.ext fun x => t.proj_eq_zero fun c =>
    DFunLike.congr_fun ((d.op (t.src c) a).off h) (t.proj d U c x)

@[simp] theorem deg_op (a) : (t.op d a).deg = a.deg := rfl

@[simp] theorem proj_op (a U V x c) :
    t.proj d V c ((t.op d a).run U V x) =
      (d.op (t.src c) a).run U V (t.proj d U c x) := rfl

@[simp] theorem op_one : t.op d 1 = 1 := by
  refine GOp.ext_on (by simp) (fun U V h => ?_)
  simp only [deg_op, FLbl.deg_one, add_zero] at h
  subst V
  rw [GOp.run_one]
  refine Obj.Hom.ext fun x => t.proj_ext fun c => ?_
  rw [proj_op, Rep.op_one, GOp.run_one]
  rfl

theorem op_mul (a b) : t.op d (a * b) = t.op d a * t.op d b := by
  refine GOp.ext_on (by simp [add_comm]) (fun U V _ => ?_)
  rw [GOp.run_mul_right _ _ rfl]
  refine Obj.Hom.ext fun x => t.proj_ext fun c => ?_
  rw [Obj.Hom.comp_apply, proj_op, proj_op, proj_op, Rep.op_mul,
    GOp.run_mul_right _ _ rfl]
  rfl

theorem op_commute (a b) : Commute (t.op d a) (t.op d b) := by
  unfold Commute SemiconjBy
  rw [← op_mul, ← op_mul, mul_comm]

variable {d}

/-- Inheritance of pencil exactness by solution objects. -/
theorem pencil (hd : d.Pencils) {a b} (h : a.Pencil b) :
    (t.op d a).Lex (t.op d b) where
  commute := t.op_commute ..
  joint := by
    rw [GOp.joint_iff_pair]
    intro U V W ha hb x y hxy
    refine t.proj_ext fun c =>
      (hd (t.src c) h).joint.pair_injective ha hb (Prod.ext ?_ ?_)
    · exact congrArg (t.proj d V c) (congrArg Prod.fst hxy)
    · exact congrArg (t.proj d W c) (congrArg Prod.snd hxy)
  lift {U V W T} ha hb hl x y e := by
    -- Lift in each column.
    choose z za zb using fun c =>
      (hd (t.src c) h).lift ha hb hl (x := x.val c) (y := y.val c)
        (congrArg (t.proj d T c) e)
    have e₁ : t.onCod (NatMap.op d a U V) (t.eqn d U z) = 0 := by
      have hz : t.onDom (NatMap.op d a U V) z = x.val := funext za
      rw [comm_eqn_apply, hz, solve]
    have e₂ : t.onCod (NatMap.op d b U W) (t.eqn d U z) = 0 := by
      have hz : t.onDom (NatMap.op d b U W) z = y.val := funext zb
      rw [comm_eqn_apply, hz, solve]
    -- This tuple solves because both images solve, by joint injectivity in each row.
    have hs : t.eqn d U z = 0 := by
      refine funext fun r => (hd (t.tgt r) h).joint.pair_injective ha hb ?_
      change _ = GOp.pair _ _ _ _ _ 0
      rw [map_zero]
      exact Prod.ext (congrFun e₁ r) (congrFun e₂ r)
    exact ⟨⟨z, hs⟩, t.proj_ext za, t.proj_ext zb⟩

end DTest
end OAI.NumberTheory.BSD.C05
