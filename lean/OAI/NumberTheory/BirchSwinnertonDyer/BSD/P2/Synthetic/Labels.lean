module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.Blocks

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic

open _root_.CategoryTheory CategoryTheory SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]

/-- Sharp wire at the indicated factor. -/
structure Ready [Length.Complete C] (W : Wire C) (f : ℝ) : Prop where
  pos : 0 < f
  lengths : W.HasLengths f
  sharp : W.square.IsSharp (f*f)

/-- Subwire. Strictness is automatic. -/
structure Label (W : Wire C) where
  wire : Wire C
  factor : ℝ
  pos : 0 < factor
  lengths : wire.HasLengths factor
  inc : wire.toFunctor ⟶ W.toFunctor
  mono (p) : Mono (inc.app p) := by infer_instance

attribute [instance] Label.mono

variable {W : Wire C} {f : ℝ}

def Ready.top [Length.Complete C] (h : Ready W f) : Label W :=
  { wire := W, factor := f, pos := h.pos, lengths := h.lengths, inc := 𝟙 _ }

namespace Label
omit [MonoidalCategory C] [TensorExact C]
instance : Preorder (Label W) where
  le x y := ∃ a : x.wire.toFunctor ⟶ y.wire.toFunctor, a ≫ y.inc = x.inc
  le_refl _ := ⟨𝟙 _, Category.id_comp _⟩
  le_trans _ _ _ := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a ≫ b, by rw [Category.assoc, hb, ha]⟩

variable {x y : Label W}

def toward (h : x ≤ y) : x.wire.toFunctor ⟶ y.wire.toFunctor :=
  Classical.choose (show Exists _ from h)

@[reassoc (attr := simp)]
lemma toward_inc (h : x ≤ y) (p) : (toward h).app p ≫ y.inc.app p = x.inc.app p :=
  congrArg (fun a => a.app p) (Classical.choose_spec (show Exists _ from h))

end Label

lemma Ready.le_top [Length.Complete C] (h : Ready W f) (x : Label W) : x ≤ h.top :=
  ⟨x.inc, Category.comp_id _⟩

variable {I : Type} [Finite I]

abbrev mix (u : I → Label W) : (I → Pole) ⥤ C :=
  (Sheet.tensorAll (fun i => (u i).wire)).toFunctor

variable {u v : I → Label W}

abbrev mixTo (h : u ≤ v) (p) : (mix u).obj p ⟶ (mix v).obj p :=
  tensorPi.map fun i => (Label.toward (h i)).app (p i)

abbrev mixInc (u : I → Label W) (p) : (mix u).obj p ⟶ (W.rect I).obj p :=
  tensorPi.map fun i => (u i).inc.app (p i)

@[reassoc (attr := simp)] lemma mixTo_inc (h : u ≤ v) (p) :
    mixTo h p ≫ mixInc v p = mixInc u p := by
  simp [mixTo,mixInc]

instance mono_mixInc (u : I → Label W) (p) : Mono (mixInc u p) :=
  inferInstanceAs (Mono (tensorPi.map _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
