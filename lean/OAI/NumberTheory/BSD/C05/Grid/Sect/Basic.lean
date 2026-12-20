module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic

/-!
# Compatible sections in two-color diagrams

`d.sections : FDiag M ι C` extends a point/curve diagram to all faces by
compatible sections, a right Kan extension. At any face and width, take the
limit over restrictions to point/curve faces extending the given face at fixed
width. This includes thickness-shrink arrows.

* `d.sect f W` is the object of sections, with evaluation
  `d.seval p (h : f ≤ p.val) W` to point/curve p. Evaluations are jointly monic.
* This construction represents **all** tuples of compatible morphisms when
  `d.HasSections`. This predicate holds for grids in a full stage
  (proved later, via finite test towers). Otherwise we use zero as fallback.
* `d.vol f W` is its volume. Also `rvol`, `deficit`, `FullAt`.

This file sets up definitions and the basic API.

* `eval_ext`, `eval_joint` (for arrows), `res_eval` as well as `eval_res` and
  `eval_op`. For rewriting you may need `d.eval_op ⟨f, trivial⟩` or
  `d.eval_res (g := ⟨g, trivial⟩)` explicitly.
* `Rels.sections`: relations hold also on sections.
* Given `hd : d.HasSections`:
  * `hd.assemble` (a map into `d.sect` from a compatible family of maps),
    `hd.eval_assemble`.
  * `hd.pcIso` (via evaluation), `hd.eval_bijective_tiny`.
  * `hd.fullAt_tiny` (for grids).
  * `hd.lift` extends a hom from a full diagram on the tiny faces into `d`,
    to a hom on all faces into `d.sections`.
  * `hd.map` takes a hom `d' ⟶ᵣ d` to a hom on sections.
* Also `vol_shift`, `Iso.vol_eq`.
-/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05.Rep

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)] {C : Stage}

variable (d : GDiag M ι C)

@[expose] def Compatible {f : DFace ι} {W : DWidth ι} {X : C.Obj}
    (t : ∀ p : PCFace ι, f ≤ p.val → (X ⟶ₒ d.cell p W)) : Prop :=
  ∀ ⦃p q : PCFace ι⦄ (h : f ≤ p.val) (k : p ≤ q),
    d.res k W ∘ₒ t p h = t q (h.trans k)

/-- A candidate for sections at a fixed face and width. -/
structure SectCone (f : DFace ι) (W : DWidth ι) where
  obj : C.Obj
  leg (p : PCFace ι) (h : f ≤ p.val) : obj ⟶ₒ d.cell p W
  compat : d.Compatible leg
  joint {x y : obj} : (∀ p h, leg p h x = leg p h y) → x = y

/-- Universal property for compatible tuples of **morphisms**. -/
@[expose] def SectCone.IsLimit {d : GDiag M ι C} {f W} (c : d.SectCone f W) : Prop :=
  ∀ ⦃X : C.Obj⦄ (t : ∀ p : PCFace ι, f ≤ p.val → (X ⟶ₒ d.cell p W)), d.Compatible t →
    ∃ a : X ⟶ₒ c.obj, ∀ p h, c.leg p h ∘ₒ a = t p h

/-- Correctness condition for `sections`. -/
@[expose] def HasSections : Prop :=
  ∀ f W, ∃ c : d.SectCone f W, c.IsLimit

private def fallback (f W) : d.SectCone f W where
  obj := C.pi (fun i : Empty => i.elim)
  leg _ _ := 0
  compat _ _ _ _ := by ext; simp
  joint _ := funext (fun i => i.elim)

open Classical in
private def chosenCone (f W) : d.SectCone f W :=
  if hd : d.HasSections then (hd f W).choose else fallback d f W

/-- Compatible sections over a face, at fixed width. -/
def sect (f : DFace ι) (W : DWidth ι) : C.Obj := (chosenCone d f W).obj

/-- Evaluation. -/
def seval (p : PCFace ι) {f} (h : f ≤ p.val) (W : DWidth ι) :
    d.sect f W ⟶ₒ d.cell p W :=
  (chosenCone d f W).leg p h

variable {f g : DFace ι} {W : DWidth ι} {p q : PCFace ι} {X : C.Obj}

theorem res_eval (h : f ≤ p.val) (k : p ≤ q) (W) :
    d.res k W ∘ₒ d.seval p h W = d.seval q (h.trans k) W :=
  (chosenCone d f W).compat h k

theorem res_eval_apply (h : f ≤ p.val) (k : p ≤ q) (W) (x) :
    d.res k W (d.seval p h W x) = d.seval q (h.trans k) W x :=
  DFunLike.congr_fun (d.res_eval h k W) x

theorem eval_ext {x y : d.sect f W} (h : ∀ p k, d.seval p k W x = d.seval p k W y) :
    x = y :=
  (chosenCone d f W).joint h

theorem eval_zero {x : d.sect f W} (h : ∀ p k, d.seval p k W x = 0) : x = 0 :=
  d.eval_ext fun p k => by rw [h, map_zero]

theorem eval_joint {a b : X ⟶ₒ d.sect f W}
    (h : ∀ p k, d.seval p k W ∘ₒ a = d.seval p k W ∘ₒ b) : a = b := by
  ext x
  exact d.eval_ext fun p k => DFunLike.congr_fun (h p k) x

/-- Without the correctness condition, the construction returns zero. -/
theorem subsingleton_sect (hd : ¬ d.HasSections) (f) (W) :
    Subsingleton (d.sect f W) := by
  rw [sect, chosenCone, dite_eq_right hd]
  exact ⟨fun _ _ => funext fun i => i.elim⟩

namespace HasSections

variable {d} (hd : d.HasSections)
variable (t : ∀ p : PCFace ι, f ≤ p.val → (X ⟶ₒ d.cell p W)) (ht : d.Compatible t)

include hd ht

theorem exists_assemble :
    ∃ a : X ⟶ₒ d.sect f W, ∀ p h, d.seval p h W ∘ₒ a = t p h := by
  have hc : (chosenCone d f W).IsLimit := by
    rw [chosenCone, dite_eq_left hd]
    exact (hd f W).choose_spec
  exact hc t ht

/-- Map induced by a compatible tuple. -/
def assemble : X ⟶ₒ d.sect f W :=
  (hd.exists_assemble t ht).choose

theorem eval_assemble (p h) : d.seval p h W ∘ₒ hd.assemble t ht = t p h :=
  (hd.exists_assemble t ht).choose_spec p h

theorem eval_assemble_apply (p h x) :
    d.seval p h W (hd.assemble t ht x) = t p h x :=
  DFunLike.congr_fun (hd.eval_assemble t ht p h) x

end HasSections

/-! ## Section diagram -/

section

variable (a : FLbl M ι) (h : f ≤ g) (U V : DWidth ι)

private theorem exists_action :
    ∃ φ : d.sect f U ⟶ₒ d.sect g V, ∀ p k,
      d.seval p k V ∘ₒ φ = (d.op p a).run U V ∘ₒ d.seval p (h.trans k) U := by
  by_cases hd : d.HasSections
  · apply hd.exists_assemble
    intro p q k l
    rw [← Obj.Hom.assoc, res_op, Obj.Hom.assoc, res_eval]
  · refine ⟨0, fun p k => ?_⟩
    ext x
    rw [(d.subsingleton_sect hd f U).allEq x 0, map_zero, map_zero]

def sectAction : d.sect f U ⟶ₒ d.sect g V :=
  (exists_action d a h U V).choose

private theorem eval_action (p k) :
    d.seval p k V ∘ₒ d.sectAction a h U V =
      (d.op p a).run U V ∘ₒ d.seval p (h.trans k) U :=
  (exists_action d a h U V).choose_spec p k

end

/-- Diagram on all faces of compatible sections. -/
@[expose, implicit_reducible] def sections : FDiag M ι C where
  obj i := d.sect i.face.val i.width
  map {i j} a h := d.sectAction a h.1 i.width j.width
  map_one i := by
    apply d.eval_joint
    intro p k
    rw [eval_action, op_one, GOp.run_one]
    rfl
  map_mul {i j k a b} h g := by
    apply d.eval_joint
    intro p e
    rw [← Obj.Hom.assoc, eval_action, eval_action, Obj.Hom.assoc, eval_action,
      op_mul', GOp.run_mul_right _ _ h.2, Obj.Hom.assoc]

theorem cell_sections (f) (W) : d.sections.cell f W = d.sect f.val W := rfl

theorem eval_map {i j} (a) (h : (FShape M ι (fun _ => True)).Has i a j)
    (p : PCFace ι) (k : j.face.val ≤ p.val) :
    d.seval p k j.width ∘ₒ d.sections.map a h =
      (d.op p a).run i.width j.width ∘ₒ
        d.seval p (le_trans (show i.face.val ≤ j.face.val from h.1) k) i.width :=
  eval_action d (f := i.face.val) (g := j.face.val) a h.1 _ _ p k

section

variable {f g : {_x : DFace ι // True}}

theorem eval_res (h : f ≤ g) (p : PCFace ι) (k : g.val ≤ p.val) (W) :
    d.seval p k W ∘ₒ d.sections.res h W =
      d.seval p (le_trans (show f.val ≤ g.val from h) k) W := by
  rw [res, eval_map (i := ⟨f, W⟩) (j := ⟨g, W⟩), op_one, GOp.run_one]; rfl

theorem eval_res_apply (h : f ≤ g) (p : PCFace ι) (k : g.val ≤ p.val) (W) (x) :
    d.seval p k W (d.sections.res h W x) =
      d.seval p (le_trans (show f.val ≤ g.val from h) k) W x :=
  DFunLike.congr_fun (d.eval_res h p k W) x

theorem eval_op (f : {_x : DFace ι // True}) (a) (p : PCFace ι) (h : f.val ≤ p.val) (U V) :
    d.seval p h V ∘ₒ (d.sections.op f a).run U V =
      (d.op p a).run U V ∘ₒ d.seval p h U := by
  by_cases he : U + a.deg = V
  · rw [d.sections.op_run f a he, eval_map (i := ⟨f, U⟩) (j := ⟨f, V⟩)]
  · rw [(d.sections.op f a).off he, (d.op p a).off he]
    ext; simp

theorem eval_op_apply (f : {_x : DFace ι // True}) (a) (p : PCFace ι) (h : f.val ≤ p.val)
    (U V) (x) :
    d.seval p h V ((d.sections.op f a).run U V x) =
      (d.op p a).run U V (d.seval p h U x) :=
  DFunLike.congr_fun (d.eval_op f a p h U V) x

end

/-- PC evaluation from the extended diagram. -/
@[expose] def pcEval : d.sections.tiny ⟶ᵣ d :=
  Hom.ofCell (fun p W => d.seval p le_rfl W)
    (fun {p q} h W =>
      (d.eval_res (f := ⟨p.val, trivial⟩) (g := ⟨q.val, trivial⟩) h q le_rfl W).trans
        (d.res_eval (p := p) le_rfl h W).symm)
    (fun p a U V => d.eval_op ⟨p.val, trivial⟩ a p le_rfl U V)

theorem pcEval_app (p W) : d.pcEval.app ⟨p, W⟩ = d.seval p le_rfl W := rfl

theorem eval_injective_tiny (p W) : Function.Injective (d.seval p le_rfl W) := by
  intro x y he
  apply d.eval_ext
  intro q k
  rw [← d.res_eval_apply (p := p) le_rfl (show p ≤ q from k),
      ← d.res_eval_apply (p := p) le_rfl (show p ≤ q from k), he]

namespace HasSections

variable {d} (hd : d.HasSections)
include hd

theorem eval_bijective_tiny (p W) : Function.Bijective (d.seval p le_rfl W) := by
  let t (q : PCFace ι) (k : p.val ≤ q.val) := d.res (show p ≤ q from k) W
  have ht : d.Compatible t := fun _ _ k l => (d.res_trans k l W).symm
  refine ⟨d.eval_injective_tiny p W, fun y => ⟨hd.assemble t ht y, ?_⟩⟩
  rw [eval_assemble_apply]
  simp [t]

/-- Canonical identification on points and curves. -/
@[expose] def pcIso : d.sections.tiny ≅ᵣ d :=
  d.pcEval.iso (fun i => hd.eval_bijective_tiny i.face i.width)

theorem pcIso_app_hom (p W) :
    (hd.pcIso.app ⟨p, W⟩).hom = d.seval p le_rfl W := rfl

end HasSections

/-! ## Volume definitions -/

/-- Length of compatible sections. -/
@[expose] def vol (f : DFace ι) (W : DWidth ι) : ℝ := (d.sect f W).vol

/-- Length relative to capacity. Not divided by mass. -/
@[expose] def rvol (f : DFace ι) (W : DWidth ι) : ℝ := d.vol f W / f.cap W

/-- Deficit. -/
@[expose] def deficit (m : ℝ) (f : DFace ι) (W : DWidth ι) : ℝ :=
  m * f.cap W - d.vol f W

/-- Full at a face. -/
@[expose] def FullAt (m : ℝ) (f : DFace ι) : Prop :=
  ∀ W, d.vol f W = m * f.cap W

theorem vol_nonneg (f W) : 0 ≤ d.vol f W := Obj.vol_nonneg _

variable {d} {k : C.Scalars Kalg} {m : ℝ}

theorem HasSections.vol_tiny (hd : d.HasSections) (p : PCFace ι) (W) :
    d.vol p.val W = (d.cell p W).vol :=
  Obj.Hom.vol_eq (hd.eval_bijective_tiny p W)

theorem HasSections.fullAt_tiny (hd : d.HasSections) (hg : d.Grid k m)
    (hf : f.Tiny) : d.FullAt m f :=
  fun W => (hd.vol_tiny ⟨f, hf⟩ W).trans (hg.vol _ _)

theorem fullAt_iff_deficit : d.FullAt m f ↔ ∀ W, d.deficit m f W = 0 :=
  forall_congr' fun _ => eq_comm.trans sub_eq_zero.symm

theorem FullAt.rvol (h : d.FullAt m f) (hp : f.cap W ≠ 0) : d.rvol f W = m := by
  rw [Rep.rvol, h W, mul_div_cancel_right₀ _ hp]

/-! ## Right Kan extension / functoriality -/

namespace HasSections

local notation "⟪" f "⟫" => Subtype.mk (p := fun _ => True) f trivial

section

variable (hd : d.HasSections) {D : FDiag M ι C} (φ : D.tiny ⟶ᵣ d)
variable (f : {_f : DFace ι // True})

private theorem lift_compatible (W) :
    d.Compatible (fun (p : PCFace ι) (h : f.val ≤ p.val) =>
      φ.app ⟨p, W⟩ ∘ₒ D.res (show f ≤ ⟪p.val⟫ from h) W) := by
  intro p q h k
  rw [← Obj.Hom.assoc, ← φ.naturality_res, Obj.Hom.assoc]
  change φ.app ⟨q, W⟩ ∘ₒ D.res (show ⟪p.val⟫ ≤ ⟪q.val⟫ from k) W ∘ₒ _ = _
  rw [← res_trans]

private def liftCell (W) : D.cell f W ⟶ₒ d.sections.cell f W :=
  hd.assemble _ (lift_compatible φ f W)

private theorem eval_liftCell (W) (p : PCFace ι) (h : f.val ≤ p.val) :
    d.seval p h W ∘ₒ liftCell hd φ f W =
      φ.app ⟨p, W⟩ ∘ₒ D.res (show f ≤ ⟪p.val⟫ from h) W :=
  hd.eval_assemble _ (lift_compatible φ f W) _ _

/-- Extend a hom into `d` on tiny faces to a hom into sections on all faces. -/
def lift : D ⟶ᵣ d.sections := by
  refine Hom.ofCell (liftCell hd φ) ?_ ?_
  · intro f g h W
    apply d.eval_joint
    intro p k
    rw [← Obj.Hom.assoc, eval_liftCell hd φ g, Obj.Hom.assoc, ← res_trans]
    symm
    rw [← Obj.Hom.assoc, eval_res (f := f) (g := g), eval_liftCell hd φ f]
  · intro f a U V
    apply d.eval_joint
    intro p k
    rw [← Obj.Hom.assoc, eval_liftCell hd φ f, Obj.Hom.assoc, res_op]
    symm
    rw [← Obj.Hom.assoc, eval_op d f, Obj.Hom.assoc, eval_liftCell hd φ f,
      ← Obj.Hom.assoc, ← φ.naturality_op, Obj.Hom.assoc]
    rfl

theorem eval_lift (W) (p : PCFace ι) (h : f.val ≤ p.val) :
    d.seval p h W ∘ₒ (hd.lift φ).app ⟨f, W⟩ =
      φ.app ⟨p, W⟩ ∘ₒ D.res (show f ≤ ⟪p.val⟫ from h) W :=
  eval_liftCell hd ..

theorem eval_lift_apply (W) (p : PCFace ι) (h : f.val ≤ p.val) (x) :
    d.seval p h W ((hd.lift φ).app ⟨f, W⟩ x) =
      φ.app ⟨p, W⟩ (D.res (show f ≤ ⟪p.val⟫ from h) W x) :=
  DFunLike.congr_fun (hd.eval_lift φ f W p h) x

theorem eval_lift_tiny (p W) :
    d.seval p le_rfl W ∘ₒ (hd.lift φ).app ⟨⟪p.val⟫, W⟩ = φ.app ⟨p, W⟩ := by
  rw [hd.eval_lift φ ⟪p.val⟫, res_refl]; rfl

theorem lift_unique (ψ : D ⟶ᵣ d.sections)
    (he : ∀ p W, d.seval p le_rfl W ∘ₒ ψ.app ⟨⟪p.val⟫, W⟩ = φ.app ⟨p, W⟩) :
    ψ = hd.lift φ := by
  apply Hom.ext
  funext ⟨f, W⟩
  apply d.eval_joint
  intro p k
  rw [hd.eval_lift φ f, ← he, Obj.Hom.assoc, ψ.naturality_res,
    ← Obj.Hom.assoc, d.eval_res (g := ⟪p.val⟫)]

end

variable {d' d'' : GDiag M ι C} (hd : d.HasSections)
variable (hd' : d'.HasSections) (hd'' : d''.HasSections)

/-- Map of sections induced by a diagram hom. -/
def map (φ : d ⟶ᵣ d') : d.sections ⟶ᵣ d'.sections :=
  hd'.lift (φ.comp d.pcEval)

theorem eval_map (φ : d ⟶ᵣ d') (f) (W) (p : PCFace ι) (h : f ≤ p.val) :
    d'.seval p h W ∘ₒ (hd'.map φ).app ⟨⟪f⟫, W⟩ =
      φ.app ⟨p, W⟩ ∘ₒ d.seval p h W := by
  rw [map, hd'.eval_lift _ ⟪f⟫, ← d.eval_res
    (show ⟪f⟫ ≤ ⟪p.val⟫ from h) p le_rfl W]
  rfl

theorem eval_map_apply (φ : d ⟶ᵣ d') (f) (W) (p : PCFace ι) (h : f ≤ p.val) (x) :
    d'.seval p h W ((hd'.map φ).app ⟨⟪f⟫, W⟩ x) =
      φ.app ⟨p, W⟩ (d.seval p h W x) :=
  DFunLike.congr_fun (hd'.eval_map φ f W p h) x

theorem map_id : hd.map d.id = d.sections.id := by
  apply Hom.ext
  funext ⟨⟨f, _⟩, W⟩
  apply d.eval_joint
  intro p k
  rw [hd.eval_map _ f]; rfl

theorem map_comp (ψ : d' ⟶ᵣ d'') (φ : d ⟶ᵣ d') :
    hd''.map (ψ.comp φ) = (hd''.map ψ).comp (hd'.map φ) := by
  apply Hom.ext
  funext ⟨⟨f, _⟩, W⟩
  apply d''.eval_joint
  intro p k
  change _ = _ ∘ₒ ((hd''.map ψ).app ⟨⟪f⟫, W⟩ ∘ₒ _)
  rw [hd''.eval_map _ f, ← Obj.Hom.assoc, hd''.eval_map ψ f, Obj.Hom.assoc,
    hd'.eval_map φ f]; rfl

theorem injective_map {φ : d ⟶ᵣ d'} (h : φ.Injective) :
    (hd'.map φ).Injective := by
  rintro ⟨⟨f, _⟩, W⟩ x y he
  apply d.eval_ext
  intro p k
  apply h ⟨p, W⟩
  rw [← hd'.eval_map_apply φ f, ← hd'.eval_map_apply φ f, he]

include hd in
theorem bijective_map_iso (e : d ≅ᵣ d') : (hd'.map e.hom).Bijective := by
  have hi := hd'.injective_map (φ := e.hom) (fun i => (e.app i).injective)
  rintro ⟨⟨f, _⟩, W⟩
  exact ⟨hi _, fun y => ⟨(hd.map e.symm.hom).app ⟨⟪f⟫, W⟩ y, by
    apply d'.eval_ext
    intro p k
    rw [hd'.eval_map_apply _ f, hd.eval_map_apply _ f]
    exact (e.app _).apply_symm_apply _⟩⟩

/-- Iso on sections. -/
@[expose] def iso (e : d ≅ᵣ d') : d.sections ≅ᵣ d'.sections :=
  (hd'.map e.hom).iso (hd.bijective_map_iso hd' e)

include hd hd' in
theorem vol_iso (e : d ≅ᵣ d') (f W) : d.vol f W = d'.vol f W :=
  ((hd.iso hd' e).app ⟨⟪f⟫, W⟩).vol_eq

end HasSections

/-! ## Limit comparison -/

/-- The chosen cone. -/
@[expose] def sectCone (d : GDiag M ι C) (f W) : d.SectCone f W where
  obj := d.sect f W
  leg p h := d.seval p h W
  compat _ _ h k := d.res_eval h k _
  joint := d.eval_ext

theorem HasSections.isLimit (hd : d.HasSections) (f W) : (d.sectCone f W).IsLimit :=
  fun _ t ht => hd.exists_assemble t ht

namespace SectCone.IsLimit

variable {c c' : d.SectCone f W}

def map (hc' : c'.IsLimit) (c : d.SectCone f W) : c.obj ⟶ₒ c'.obj :=
  (hc' c.leg c.compat).choose

theorem leg_map (hc' : c'.IsLimit) (c : d.SectCone f W) (p h) :
    c'.leg p h ∘ₒ hc'.map c = c.leg p h :=
  (hc' c.leg c.compat).choose_spec p h

theorem leg_map_apply (hc' : c'.IsLimit) (c : d.SectCone f W) (p h x) :
    c'.leg p h (hc'.map c x) = c.leg p h x :=
  DFunLike.congr_fun (hc'.leg_map c p h) x

theorem injective_map (hc' : c'.IsLimit) (c : d.SectCone f W) :
    Function.Injective (hc'.map c) := by
  intro x y h
  exact c.joint fun p k => by rw [← hc'.leg_map_apply c, ← hc'.leg_map_apply c, h]

@[expose] def iso (hc : c.IsLimit) (hc' : c'.IsLimit) : c.obj ≅ₒ c'.obj where
  hom := hc'.map c
  bijective := ⟨hc'.injective_map c, fun y => ⟨hc.map c' y,
    c'.joint fun p k => by rw [leg_map_apply, leg_map_apply]⟩⟩

theorem vol_eq (hc : c.IsLimit) (hd : d.HasSections) :
    d.vol f W = c.obj.vol :=
  ((hd.isLimit f W).iso hc).vol_eq

end SectCone.IsLimit

/-! ### Shifting -/

/-- A cone can be used for a shifted diagram. -/
@[expose] def SectCone.shift (T) (c : d.SectCone f (W + T)) :
    (d.shift T).SectCone f W where
  obj := c.obj
  leg := c.leg
  compat := c.compat
  joint := c.joint

theorem SectCone.IsLimit.shift (T) {c : d.SectCone f (W + T)} (hc : c.IsLimit) :
    (c.shift T).IsLimit :=
  hc

theorem HasSections.shift (hd : d.HasSections) (T) : (d.shift T).HasSections := by
  intro f W
  obtain ⟨c, hc⟩ := hd f (W + T)
  exact ⟨_, hc.shift T⟩

theorem HasSections.vol_shift (hd : d.HasSections) (T f W) :
    (d.shift T).vol f W = d.vol f (W + T) :=
  ((hd.isLimit f (W + T)).shift T).vol_eq (hd.shift T)

theorem hasSections_shift (d : GDiag M ι C) (T) :
    (d.shift T).HasSections ↔ d.HasSections := by
  refine ⟨fun h f U => ?_, fun hd => hd.shift T⟩
  obtain ⟨W, rfl⟩ : ∃ W, U = W + T := ⟨U - T, (sub_add_cancel U T).symm⟩
  obtain ⟨c, hc⟩ := h f W
  exact ⟨⟨_, c.leg, c.compat, c.joint⟩, hc⟩

/-! ### Compatibility and iso -/

variable {d' : GDiag M ι C}

theorem Compatible.comp {t : ∀ p : PCFace ι, f ≤ p.val → (X ⟶ₒ d.cell p W)}
    (ht : d.Compatible t) (φ : d ⟶ᵣ d') :
    d'.Compatible (fun p h => φ.app ⟨p, W⟩ ∘ₒ t p h) := by
  intro p q h k
  rw [← Obj.Hom.assoc, ← φ.naturality_res, Obj.Hom.assoc, ht h k]

theorem HasSections.of_iso (hd : d.HasSections) (e : d ≅ᵣ d') : d'.HasSections := by
  intro f W
  obtain ⟨c, hc⟩ := hd f W
  refine ⟨⟨c.obj, fun p h => (e.app ⟨p, W⟩).hom ∘ₒ c.leg p h,
    c.compat.comp e.hom, fun h => c.joint fun p k =>
      (e.app ⟨p, W⟩).injective (h p k)⟩, ?_⟩
  intro X t ht
  obtain ⟨a, ha⟩ := hc _ (ht.comp e.symm.hom)
  refine ⟨a, fun p k => ?_⟩
  change (e.app ⟨p, W⟩).hom ∘ₒ c.leg p k ∘ₒ a = _
  rw [ha]
  ext
  exact (e.app ⟨p, W⟩).apply_symm_apply _

private theorem vol_fallback (hd : ¬ d.HasSections) (f W) : d.vol f W = 0 := by
  have h : (⊤ : (d.sect f W).Cut) = ⊥ :=
    le_bot_iff.mp fun _ _ => Obj.Cut.mem_bot.mpr ((d.subsingleton_sect hd f W).allEq _ _)
  rw [vol, Obj.vol, h, Obj.Cut.len_bot]

theorem vol_shift (d : GDiag M ι C) (T f W) :
    (d.shift T).vol f W = d.vol f (W + T) := by
  by_cases hd : d.HasSections
  · exact hd.vol_shift T f W
  · rw [vol_fallback hd, vol_fallback ((d.hasSections_shift T).not.mpr hd)]

theorem Iso.vol_eq (e : d ≅ᵣ d') (f W) : d.vol f W = d'.vol f W := by
  by_cases hd : d.HasSections
  · exact hd.vol_iso (hd.of_iso e) e f W
  · rw [vol_fallback hd, vol_fallback (fun hd' => hd (hd'.of_iso e.symm))]

theorem Iso.fullAt (e : d ≅ᵣ d') : d.FullAt m f ↔ d'.FullAt m f :=
  forall_congr' fun W => by rw [e.vol_eq]

/-! ## Diagram relations -/

theorem Rels.sections (h : d.Rels k) : d.sections.Rels k where
  add f _ _ _ he U V := by
    ext x
    apply d.eval_ext
    intro p hp
    rw [Obj.Hom.add_apply, map_add, d.eval_op_apply f, d.eval_op_apply f, d.eval_op_apply f]
    exact DFunLike.congr_fun (h.add p he U V) _
  scalar f r U := by
    ext x
    apply d.eval_ext
    intro p hp
    rw [d.eval_op_apply f, h.scalar]
    exact (k.comm_apply (d.seval p hp U) r x).symm
  zero f w _ ht he U V := by
    ext x
    apply d.eval_ext
    intro p hp
    have hw : w ∈ f.val.support := DFace.mem_support.mpr ht.ne'
    have hp' := DFace.thick_pos (DFace.support_subset hp hw)
    rw [d.eval_op_apply f, h.zero p w hp' ((DFace.thick_le hp hw).trans he)]
    exact (map_zero _).symm

end OAI.NumberTheory.BSD.C05.Rep
