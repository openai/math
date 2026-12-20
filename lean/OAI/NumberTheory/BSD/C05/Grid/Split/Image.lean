module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Criterion
public import OAI.NumberTheory.BSD.C05.Grid.Split.Spec
public import OAI.NumberTheory.BSD.C04.Wall.Lexact
import OAI.NumberTheory.BSD.C04.Wall.Bidiag
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Conditioning by pencil images

Core constructions (sans padding). In a bigrid, take the row
at a fixed width on the right. Condition by the images of an
equal-degree pencil of right labels mapping to this width. Equivalently
take the image of the second arrow of the Koszul row (the boundary).
This gives a subgrid of the row. Allows trivial condition too
(both labels 1).

Taking sections on the left gives the induced condition on
iterated sections. With a splitting iso this is a condition on
total sections satisfying the required saturation.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {M : MarkAlg}
variable {ι κ : Bool → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)]
variable {C : Stage} {k : C.Scalars Kalg}

/-- An equal-degree pencil (or trivial pair) to be used for
conditioning at a width `V`. -/
structure PairTest (M : MarkAlg) {κ : Bool → Type} [∀ j, Finite (κ j)] (V : DWidth κ) where
  a : FLbl M κ
  b : FLbl M κ
  rel : a.Pencil b ∨ (a = 1 ∧ b = 1)
  deg : a.deg = b.deg
  V₁ : DWidth κ
  V₂ : DWidth κ
  ha : V₁ + a.deg = V
  ka : V₂ + a.deg = V₁

variable {V : DWidth κ}

namespace PairTest

def trivial (M : MarkAlg) (V : DWidth κ) : PairTest M V where
  a := 1
  b := 1
  rel := .inr ⟨rfl,rfl⟩
  deg := rfl
  V₁ := V
  V₂ := V
  ha := by simp
  ka := by simp

variable (t : PairTest M V)

theorem hb : t.V₁ + t.b.deg = V := by rw [← t.deg, t.ha]
theorem kb : t.V₂ + t.b.deg = t.V₁ := by rw [← t.deg, t.ka]

variable (d : GDiag M κ C)

theorem lex (h : d.Pencils) :
    (d.sop ⊥ t.a).Lex (d.sop ⊥ t.b) := by
  rcases t.rel with h₁|h₁
  · exact h.sections ⟨⊥, by trivial⟩ h₁
  · rw [h₁.2, d.sop_one]
    exact GOp.lex_one_right _

/-- Condition on sections. -/
def cut : (d.sect ⊥ V).Cut :=
  (d.sop ⊥ t.a).range V ⊔ (d.sop ⊥ t.b).range V

/-- Evaluation of condition. -/
def evalCut (q : PCFace κ) : (d.cell q V).Cut :=
  (d.seval q bot_le V).map (t.cut d)

theorem mem_a (x) : (d.sop ⊥ t.a).run t.V₁ V x ∈ t.cut d :=
  (show (d.sop ⊥ t.a).range V ≤ t.cut d from le_sup_left) (by
    rw [GOp.range_eq _ t.ha]
    exact Obj.Hom.range_mem _ _)

theorem mem_b (x) : (d.sop ⊥ t.b).run t.V₁ V x ∈ t.cut d :=
  (show (d.sop ⊥ t.b).range V ≤ t.cut d from le_sup_right) (by
    rw [GOp.range_eq _ t.hb]
    exact Obj.Hom.range_mem _ _)

end PairTest

/-! ## Condition as a grid -/

namespace BiRep.Ready

variable {B : BiG M ι κ C} (H : B.Ready) (t : PairTest M V)

def pair : H.row t.V₂ ⟶ᵣ (H.row t.V₁).prod (H.row t.V₁) :=
  (H.act t.a _ _).prod (H.act t.b _ _)

def boundary : (H.row t.V₁).prod (H.row t.V₁) ⟶ᵣ H.row V :=
  (H.act t.b _ _).comp (Rep.fst _ _) - (H.act t.a _ _).comp (Rep.snd _ _)

theorem lexact_pair (h : ∀ i, (B.right i).Pencils) :
    (H.pair t).LExact (H.boundary t) :=
  fun i => (t.lex _ (h i)).lexact t.ka t.kb t.hb

/-- Condition on the row grid. -/
def cond : (H.row V).Cut :=
  (H.boundary t).range

theorem cond_app (i) : (H.cond t).app i = t.cut (B.right i) :=
  GOp.range_boundary ((B.right i).sop _ t.a) ((B.right i).sop _ t.b) t.ha t.hb

private theorem prod {d : GDiag M ι C} {m} (hd : d.Grid k m) :
    (d.prod d).Grid k (2 * m) := by
  have h := (Rep.Grid.pi (fun _ : Bool => hd)).of_iso (Rep.piBool _)
  simpa using h

/-- Conditioned mass. -/
theorem grid_cond [C.Strict] [GridMassAPI] (h : ∀ i, (B.right i).Pencils)
    {m n} (h₁ : (H.row t.V₁).Grid k m) (h₂ : (H.row t.V₂).Grid k n) :
    (H.cond t).sub.Grid k (2 * m - n) :=
  Rep.Grid.of_short h₂ (prod h₁) (H.lexact_pair t h).short_toRange

theorem map_cond (i) (q) :
    ((H.eval q V).app i).map ((H.cond t).app i) = t.evalCut (B.right i) q := by
  rw [cond_app]
  rfl

end BiRep.Ready

/-! ## A condition on sections coming from a subgrid -/

namespace Rep.Cut

variable {d : GDiag M ι C} (P : d.Cut) (hq : P.quot.HasSections)

/-- Kernel of the map to sections of the quotient. -/
def sectKer (U) : (d.sect ⊥ U).Cut :=
  ((hq.map P.proj).app ⟨⟨⊥,trivial⟩,U⟩).ker

theorem mem_sectKer {U} {x} :
    x ∈ P.sectKer hq U ↔ ∀ p, d.seval p bot_le U x ∈ P.app ⟨p,U⟩ := by
  rw [sectKer, Obj.Hom.mem_ker]
  constructor
  · intro hx p
    rw [← (P.app ⟨p,U⟩).ker_proj, Obj.Hom.mem_ker, ← P.proj_app,
      ← hq.eval_map_apply, hx, map_zero]
  · intro hx
    apply eval_zero
    intro p hp
    rw [hq.eval_map_apply _ ⊥, P.proj_app, ← Obj.Hom.mem_ker, Obj.Cut.ker_proj]
    exact hx p

theorem len_sectKer (hd : d.HasSections) (hs : P.sub.HasSections) (U) :
    HeckeWeil.AR.len (P.sectKer hq U) = P.sub.vol ⊥ U := by
  have h := hs.lexact_map hd hq P.short.lexact ⟨⟨⊥,trivial⟩,U⟩
  rw [sectKer, ← h.2]
  exact Obj.Hom.len_map_of_injective h.1 ⊤

theorem reflect_sectKer (h : P.quot.Pencils)
    {x y : FLbl M ι} (hp : x.Pencil y)
    {U U' U'' : DWidth ι} (hx : U + x.deg = U') (hy : U + y.deg = U'') {z}
    (tx : (d.sop ⊥ x).run U U' z ∈ P.sectKer hq U')
    (ty : (d.sop ⊥ y).run U U'' z ∈ P.sectKer hq U'') :
    z ∈ P.sectKer hq U := by
  rw [sectKer, Obj.Hom.mem_ker] at tx ty ⊢
  apply (h.sections ⟨⊥,trivial⟩ hp).joint.pair_injective hx hy
  rw [map_zero, GOp.pair_apply,
    ← Hom.naturality_op_apply, ← Hom.naturality_op_apply]
  exact Prod.ext tx ty

end Rep.Cut

namespace BiRep.Ready.Again

section
variable {B : BiG M ι κ C} {H : B.Ready} (J : H.Again)
variable (t : PairTest M V) (hq : (H.cond t).quot.HasSections)

/-- Iterated right action lands in the condition coming from the row subgrid. -/
theorem ranges_actR (U) :
    (J.actR t.a U t.V₁ V).range ⊔ (J.actR t.b U t.V₁ V).range ≤
      (H.cond t).sectKer hq U := by
  refine sup_le ?_ ?_ <;> intro z hz <;> obtain ⟨x,rfl⟩ := Obj.Hom.mem_range.mp hz <;>
    rw [Rep.Cut.mem_sectKer] <;> intro p <;>
    rw [actR, (J V).eval_map_apply _ ⊥, cond_app, act_app]
  · exact t.mem_a _ _
  · exact t.mem_b _ _

end

/-! ## Saturation -/

variable {σ : Bool → Type} [∀ j, Finite (σ j)]
variable {d : GDiag M σ C} {s : DSplit ι κ σ}
variable {R : (d.bi s).Ready} (J : R.Again)

private theorem map_range_split (a : FLbl M κ) (U)
    {V₁} (ha : V₁ + a.deg = V) :
    (J.split U V).map ((d.sop ⊥ (a.lift s.right)).range (s.joinWidth U V)) ≤
      (J.actR a U V₁ V).range := by
  have h : s.joinWidth U V₁ + (d.sop ⊥ (a.lift s.right)).deg = s.joinWidth U V := by
    rw [d.deg_sop, FLbl.deg_lift, ← s.joinWidth_add_right, ha]
  rw [GOp.range_eq _ h, ← Obj.Hom.map_top, ← Obj.Hom.comp_map, split_right,
    Obj.Hom.comp_map]
  exact Obj.Hom.map_le_range _ _

variable (t : PairTest M V) (hq : (R.cond t).quot.HasSections)

/-- Condition pulled back from iterated sections. -/
def saturation (U) : (d.sect ⊥ (s.joinWidth U V)).Cut :=
  (J.split U V).comap ((R.cond t).sectKer hq U)

theorem len_saturation
    (hs : (R.cond t).sub.HasSections) (U) (hb : Function.Bijective (J.split U V)) :
    HeckeWeil.AR.len (J.saturation t hq U) = (R.cond t).sub.vol ⊥ U := by
  rw [saturation, ← Obj.Hom.len_map_of_injective hb.injective,
    Obj.Hom.map_comap_of_surjective hb.surjective, Rep.Cut.len_sectKer _ hq (J V) hs]

theorem saturated (h : (R.cond t).quot.Pencils) :
    d.Saturated s t.a t.b V (J.saturation t hq) where
  ranges U := by
    rw [saturation, ← (J.split U V).gc, Obj.Hom.map_sup]
    exact (sup_le_sup (J.map_range_split _ _ t.ha) (J.map_range_split _ _ t.hb)).trans
      (J.ranges_actR t hq U)
  reflect {x y} hp {U U'} hx hy {z} tx ty := by
    rw [saturation, Obj.Hom.mem_comap] at tx ty ⊢
    rw [← Obj.Hom.comp_apply, split_left, Obj.Hom.comp_apply] at tx ty
    exact Rep.Cut.reflect_sectKer _ _ h hp hx hy tx ty

end BiRep.Ready.Again

namespace Rep.Saturated

variable {σ : Bool → Type} [∀ j, Finite (σ j)]
variable {d : GDiag M σ C} {s : DSplit ι κ σ}

/-- Trivial pair: saturation must have full section volume. -/
theorem len_one {H} (h : d.Saturated s 1 1 V H) (U) :
    HeckeWeil.AR.len (H U) = d.vol ⊥ (s.joinWidth U V) := by
  have ht := h.ranges U
  rw [sup_idem, FLbl.lift_one, Rep.sop_one,
    GOp.range_eq _ (show s.joinWidth U V + _ = _ from add_zero _),
    GOp.run_one, Obj.Hom.range_id] at ht
  rw [top_le_iff.mp ht]
  rfl

end Rep.Saturated

/-! ## Compatibility with isos and functors -/

open Rep

private theorem img_range {X Y Z : C.Obj} {s : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {f : X ⟶ₒ Z}
    (h : g ∘ₒ s = f) (hs : Function.Surjective s) :
    f.range = g.range := by
  rw [← h, ← Obj.Hom.map_top, Obj.Hom.comp_map, Obj.Hom.map_top,
    Obj.Hom.range_eq_top.mpr hs, Obj.Hom.map_top]

namespace PairTest

variable (t : PairTest M V) (d : GDiag M κ C)

private theorem eval_op_range (q) (a : FLbl M κ) (h : t.V₁ + a.deg = V) :
    (d.seval q bot_le V).map ((d.sop ⊥ a).range V) =
      ((d.op q a).run t.V₁ V).map (d.seval q bot_le t.V₁).range := by
  rw [GOp.range_eq _ h, ← Obj.Hom.map_top, ← Obj.Hom.comp_map, eval_sop,
    Obj.Hom.comp_map, Obj.Hom.map_top]

theorem evalCut_eq (q) :
    t.evalCut d q =
      ((d.op q t.a).run t.V₁ V).map (d.seval q bot_le t.V₁).range ⊔
      ((d.op q t.b).run t.V₁ V).map (d.seval q bot_le t.V₁).range := by
  rw [evalCut, cut, Obj.Hom.map_sup, t.eval_op_range d q t.a t.ha,
    t.eval_op_range d q t.b t.hb]

variable {d}

theorem map_evalCut {d' : GDiag M κ C}
    (hd : d.HasSections) (hd' : d'.HasSections) (e : d ≅ᵣ d') (q) :
    (e.app ⟨q,V⟩).hom.map (t.evalCut d q) = t.evalCut d' q := by
  have r : (e.hom.app ⟨q,t.V₁⟩).map (d.seval q bot_le t.V₁).range =
      (d'.seval q bot_le t.V₁).range := by
    rw [← Obj.Hom.map_top, ← Obj.Hom.comp_map, Obj.Hom.map_top]
    exact img_range (hd'.eval_map e.hom ⊥ t.V₁ q bot_le)
      (hd.bijective_map_iso hd' e _).surjective
  have h a : (e.hom.app ⟨q,V⟩).map
      (((d.op q a).run t.V₁ V).map (d.seval q bot_le t.V₁).range) =
      ((d'.op q a).run t.V₁ V).map (d'.seval q bot_le t.V₁).range := by
    rw [← Obj.Hom.comp_map, e.hom.naturality_op, Obj.Hom.comp_map, r]
  rw [← e.hom_app, t.evalCut_eq, t.evalCut_eq, Obj.Hom.map_sup]
  exact congrArg₂ (· ⊔ ·) (h _) (h _)

variable (d)

theorem evalCut_post {C' : Stage} (F : C.AddFun C') [F.RExact]
    (hf : (d.post F).HasSections)
    (h : Function.Surjective ((d.postSect F hf).app ⟨⟨⊥,by trivial⟩, t.V₁⟩)) (q) :
    F.cut (t.evalCut d q) = t.evalCut (d.post F) q := by
  have r : F.cut (d.seval q bot_le t.V₁).range =
      ((d.post F).seval q bot_le t.V₁).range :=
    (F.cut_range _).trans (img_range (d.eval_postSect F hf ⊥ t.V₁ q bot_le) h)
  rw [t.evalCut_eq, t.evalCut_eq, F.cut_sup, F.cut_map, F.cut_map, r,
    op_run_post, op_run_post]

end PairTest

/-! ## Moving the condition into the frozen grid -/

variable {σ : Bool → Type} [∀ j, Finite (σ j)]
variable {p : DFace ι} {q : DFace κ}
variable (d : GDiag M σ C) (s : DSplit ι κ σ)

namespace DIso

theorem tinyR {r : DFace κ} (hp : p.Point) (hr : r.Tiny) :
    (s.joinFace p r).Tiny :=
  s.tiny_joinFace.mpr (.inr ⟨hp, hr⟩)

@[implicit_reducible] def freezeR (hp : p.Point) (U : DWidth ι) :
    Reframe (DFace.Tiny (ι := κ)) (DFace.Tiny (ι := σ)) where
  emb := s.right
  face g := ⟨s.joinFace p g.val, s.tinyR hp g.2⟩
  width := s.joinWidth U
  width_add := s.joinWidth_add_right U
  mono := fun _ _ h => s.joinFace_mono le_rfl h

end DIso

namespace Rep

/-- Counterpart of freeze in the other orientation. -/
@[implicit_reducible] def freezeR (hp : p.Point) (U : DWidth ι) : GDiag M κ C :=
  d.reframe (s.freezeR hp U)

namespace HasSections

variable {d} (hd : d.HasSections)

-- Both comparisons, with the same evaluation map on point pairs.

def rightIso (hp : p.Point) (U) :
    (d.bi s).right ⟨⟨p,hp.tiny⟩,U⟩ ≅ᵣ d.freezeR s hp U :=
  hd.pcIso.pre ((s.freezeR hp U).shape M)

def leftIso (hq : q.Point) (V) :
    (d.bi s).left ⟨⟨q,hq.tiny⟩,V⟩ ≅ᵣ d.freeze s hq V :=
  hd.splitLeftIso s hq V

theorem rightIso_hom (hp : p.Point) (U) (r : PCFace κ) (V) :
    ((hd.rightIso s hp U).app ⟨r,V⟩).hom =
      d.seval ⟨_,s.tinyR hp r.2⟩ le_rfl (s.joinWidth U V) := rfl

theorem leftIso_hom (hq : q.Point) (V) (r : PCFace ι) (U) :
    ((hd.leftIso s hq V).app ⟨r,U⟩).hom =
      d.seval ⟨_,s.joinFace_tiny r.2 hq⟩ le_rfl (s.joinWidth U V) := rfl

end HasSections
end Rep

variable {d s}

namespace BiRep.Ready

variable (R : (d.bi s).Ready) (hd : d.HasSections)
variable (hq : q.Point)

/-- Row mapping into the frozen grid. -/
def spot (V) : R.row V ⟶ᵣ d.freeze s hq V :=
  (hd.leftIso s hq V).hom.comp (R.eval ⟨q,hq.tiny⟩ V)

theorem spot_app (V) (r : PCFace ι) (U) :
    (R.spot hd hq V).app ⟨r,U⟩ =
      d.seval ⟨_,s.joinFace_tiny r.2 hq⟩ le_rfl _ ∘ₒ (R.eval ⟨q,hq.tiny⟩ V).app ⟨r,U⟩ := rfl

theorem spot_injective (h : (R.eval ⟨q,hq.tiny⟩ V).Injective) :
    (R.spot hd hq V).Injective :=
  (hd.leftIso s hq V).injective.comp h

theorem spot_right (V) (hp : p.Point) (U) :
    (R.spot hd hq V).app ⟨⟨p,hp.tiny⟩,U⟩ =
      ((hd.rightIso s hp U).app ⟨⟨q,hq.tiny⟩,V⟩).hom ∘ₒ
        (R.eval ⟨q,hq.tiny⟩ V).app ⟨⟨p,hp.tiny⟩,U⟩ := by
  rw [spot_app, hd.rightIso_hom]

theorem spot_split (J : R.Again) (r : PCFace ι) (U V) :
    (R.spot hd hq V).app ⟨r,U⟩ ∘ₒ (R.row V).seval r bot_le U ∘ₒ J.split U V =
      d.seval ⟨_,s.joinFace_tiny r.2 hq⟩ bot_le (s.joinWidth U V) := by
  rw [spot_app, Obj.Hom.assoc, ← Obj.Hom.assoc ((R.eval _ _).app _),
    ← ieval, J.ieval_split, d.eval_sres]

variable (t : PairTest M V)

/-- Condition in the frozen grid. -/
def stain : (d.freeze s hq V).Cut :=
  (R.spot hd hq V).map (R.cond t)

theorem stain_point (hp : p.Point) (U) :
    (R.stain hd hq t).app ⟨⟨p,hp.tiny⟩,U⟩ =
      t.evalCut (d.freezeR s hp U) ⟨q,hq.tiny⟩ := by
  let he := hd.rightIso s hp U
  rw [stain, Rep.Hom.map_app, R.spot_right hd hq V hp U, Obj.Hom.comp_map, map_cond]
  exact t.map_evalCut (R _) ((R _).of_iso he) he _

private theorem iso_map {Q : Shape} {D E : Rep Q C} {f : D ⟶ᵣ E} (hf : f.Injective)
    (B : D.Cut) : Nonempty (B.sub ≅ᵣ (f.map B).sub) := by
  have h : (f.comp B.incl).range = f.map B := by
    rw [Hom.range, Hom.comp_map, Hom.map_top, Cut.range_incl]
  rw [← h]
  exact ⟨(hf.comp B.incl_injective).isoToRange⟩

theorem iso_stain (h : (R.spot hd hq V).Injective) :
    Nonempty ((R.cond t).sub ≅ᵣ (R.stain hd hq t).sub) :=
  iso_map h _

end BiRep.Ready

end OAI.NumberTheory.BSD.C05
