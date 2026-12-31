module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
public import OAI.NumberTheory.Langlands.DistribFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Generating an envelope from a functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace FSeed

variable {B : Ac.{0}} [Tensor B] {g : Gen} (F : TFun B g.G)
  {X Y : g.G}

/-- Symbols over X: objects of B whose F-image is identified with X. -/
structure Tag (X : g.G) where
  src : B
  iso : IsoA (F src) X

namespace Tag

def atSrc (b : B) : Tag F (F b) := ⟨b,.refl _⟩

def nil : Tag F 0 := ⟨0,F.zeroIso⟩

def unit : Tag F (tUnit _) := ⟨tUnit B,F.unit.symm⟩

variable {F} (x : Tag F X) (y : Tag F Y)

def add : Tag F (bip X Y) := ⟨_,F.bipFrame x.iso y.iso⟩

def mul : Tag F (X ⊗ₒ Y) := ⟨_,F.mulFrame x.iso y.iso⟩

def arrow (f : Mor x.src y.src) : Mor X Y := F.atMor x.iso y.iso f

end Tag

/-- Proto-tensor hypotheses for a functorial system of symbols. -/
structure Data where
  d {X : g.G} : Tag F X → Sb X → EReal
  d_ne_top {X : g.G} (x : Tag F X) (u) : d x u ≠ ⊤
  d_bot {X : g.G} (x : Tag F X) : d x ⊥ = 0
  d_top_ne_bot {X : g.G} (x : Tag F X) : d x ⊤ ≠ ⊥
  d_super {X : g.G} (x : Tag F X) (u v) : d x u + d x v ≤ d x (u ⊔ v) + d x (u ⊓ v)
  d_plus {X Y : g.G} (x : Tag F X) (y : Tag F Y) (u : Sb X) (v : Sb Y) :
    d (x.add y) (u.prod v) = d x u + d y v
  d_iso {X Y : g.G} (x : Tag F X) (y : Tag F Y) (e : IsoA x.src y.src) (u) :
    d y ((x.arrow y e.hom).push u) = d x u
  d_arrow {X Y : g.G} (x : Tag F X) (y : Tag F Y) (f : Mor x.src y.src) :
    d x ⊤ ≤ d (x.add y) (x.arrow y f).graph
  d_rect {X Y : g.G} (x : Tag F X) (y : Tag F Y) (u : Sb X) (v : Sb Y) :
    d x u ≠ ⊥ → d y v ≠ ⊥ →
    d (x.mul y) (u.tensor v) = g.rank u.obj * d y v + d x u * g.rank v.obj
  d_strip {X Y : g.G} (x : Tag F X) (y : Tag F Y) (u u' : Sb X) (v v' : Sb Y) :
    u ≤ u' → v ≤ v' → d x u ≠ ⊥ → d x u' ≠ ⊥ → d y v ≠ ⊥ → d y v' ≠ ⊥ →
    d (x.mul y) (u.tensor v' ⊔ u'.tensor v) + d (x.mul y) (u.tensor v) =
      d (x.mul y) (u.tensor v') + d (x.mul y) (u'.tensor v)

namespace Data

variable {F} (D : Data F)

theorem via {x : Tag F X} {y : Tag F Y} {f : Mor X Y} (e : IsoA x.src y.src)
    (h : F.atMor x.iso y.iso e.hom = f) (u) : D.d y (f.push u) = D.d x u := by
  rw [← h]; exact D.d_iso x y e u

@[instance_reducible]
def addProto : ProtoAdd g.G where
  Sym := Tag F
  nil := .nil _
  plus := Tag.add
  d := D.d
  d_ne_top := D.d_ne_top
  d_bot := D.d_bot
  d_top_ne_bot := D.d_top_ne_bot
  d_super := D.d_super
  d_plus := D.d_plus
  d_swap x y := D.via (bip.swap ..) (F.atMor_swap ..)
  d_assoc x y z := D.via (bip.assoc ..) (F.atMor_assoc ..)
  d_diag x := by simpa [Tag.arrow] using D.d_arrow x x (aid _)

theorem respects {x : Tag F X} {y : Tag F Y} {f : IsoA X Y} (e : IsoA x.src y.src)
    (h : F.atMor x.iso y.iso e.hom = f.hom) : D.addProto.Respects x y f := by
  constructor
  · rw [← h]; exact D.d_arrow x y e.hom
  · rw [← F.atMor_inv_of_hom _ _ e f h]; exact D.d_arrow y x e.inv

@[instance_reducible]
def proto : ProtoTensor g where
  toProtoAdd := D.addProto
  unit := Tag.unit F
  tensor := Tag.mul
  lunit _ := D.respects (tLUnit _) (F.atMor_tLUnit ..)
  runit _ := D.respects (tRUnit _) (F.atMor_tRUnit ..)
  braid _ _ := D.respects (tBraid ..) (F.atMor_tBraid ..)
  assoc _ _ _ := D.respects (tAssoc ..) (F.atMor_tAssoc ..)
  distrib _ _ _ := D.respects ((tRight _).bipIso _ _) (F.atMor_distrib ..)
  d_rect := D.d_rect
  d_strip := D.d_strip

variable {D} (E : Envelope D.proto)

theorem integral (x : Tag F X) (y : Tag F Y) (f : Mor x.src y.src) :
    (E.form x).Integral (E.form y) (F.atMor x.iso y.iso f) := by
  rw [Form.integral_iff_le_d_graph, ← Form.d_top, ← E.form_plus, E.d_eq, E.d_eq]
  exact D.d_arrow x y f

theorem tag (x : Tag F X) :
    (E.form x).reframe x.iso.symm = E.form (Tag.atSrc F x.src) := by
  rw [Form.reframe_eq_iff]
  constructor
  · simpa [Tag.atSrc, AF.atMor] using integral E x (Tag.atSrc F x.src) (aid _)
  · simpa [Tag.atSrc, AF.atMor] using integral E (Tag.atSrc F x.src) x (aid _)

def reform : Reform (R := E.R) F where
  form b := E.form (Tag.atSrc F b)
  integral {X Y} f := by
    simpa [Tag.atSrc] using integral E (Tag.atSrc F X) (Tag.atSrc F Y) f
  unit := by rw [← E.form_unit]; exact tag E (Tag.unit F)
  tensor X Y := by
    rw [← E.form_tensor]
    have h := tag E ((Tag.atSrc F X).mul (Tag.atSrc F Y))
    simpa only [proto, Tag.atSrc, Tag.mul, STFun.mulFrame_refl, IsoA.symm_symm] using h

structure Realization where
  b : TFun B E.R.B
  fiber : TI (b.seq E.R.genT) F
  eq (A) : (b A).form.reframe (fiber.app A) = E.form (Tag.atSrc F A)
private theorem aux {R : Arith} (G : TFun B R.G) (M : Reform G) :
    ∃ (b : TFun B R.B) (i : TI (b.seq R.genT) G),
      ∀ A, (b A).form.reframe (i.app A) = M.form A := by
  induction G, M using Reform.induction with
  | h b => exact ⟨b,.refl _,fun _ => Form.reframe_refl _⟩

theorem exists_realization : Nonempty (Realization E) := by
  obtain ⟨b,i,h⟩ := aux (R := E.R) F (reform E)
  exact ⟨⟨b,i,h⟩⟩

variable {E} (r : Realization E)

theorem Realization.tag_eq (x : Tag F X) :
    (r.b x.src).form.reframe ((r.fiber.app x.src).trans x.iso) = E.form x := by
  rw [Form.reframe_trans, r.eq, ← tag E, ← Form.reframe_trans, IsoA.symm_trans_self,
    Form.reframe_refl]

theorem Realization.d (A) (u : Sb (F A)) :
    (r.b A).d ((r.fiber.app A).hom.pull u) = D.d (Tag.atSrc F A) u := by
  erw [← Bundle.d_form, ← Form.d_reframe_push _ (r.fiber.app A),
    (r.fiber.app A).hom_epic.push_pull, r.eq, E.d_eq]
  rfl

end Data
end FSeed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
