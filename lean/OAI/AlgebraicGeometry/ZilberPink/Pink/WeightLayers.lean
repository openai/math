module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientGrade

/-!
# Three plate layers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G : QGrp} {U T S : G.QSub} {j : ℤ} {h : Hodge G}

/-- Radical layers. -/
inductive RadLayer (U : G.QSub) : G.QSub → G.QSub → ℤ → Prop
| mid : RadLayer U G.unipRad U (-1)
| low : RadLayer U U ⊥ (-2)

/-- Three layers of G. -/
inductive Layer (U : G.QSub) : G.QSub → G.QSub → ℤ → Prop
| head : Layer U ⊤ G.unipRad 0
| rad {T S : G.QSub} {j : ℤ} (l : RadLayer U T S j) : Layer U T S j

lemma QSub.normal_top : (⊤ : G.QSub).Normal :=
  Subgroup.le_normalizer

lemma RadLayer.neg (l : RadLayer U T S j) : j < 0 := by cases l <;> decide

lemma RadLayer.drop (l : RadLayer U T S j) (hu : U.Drop) :
    T.Drop ∧ S.Drop ∧ S ≤ T := by
  cases l
  · exact ⟨G.rind_drop,hu,hu.le⟩
  · exact ⟨hu,QSub.drop_bot,bot_le⟩

lemma RadLayer.plate (l : RadLayer U T S j) (hu : U.Drop) :
    Nonempty (LieSubquotient T S) :=
  let d := l.drop hu; plate_exists d.1.normal d.2.1.normal d.2.2

lemma Layer.plate (l : Layer U T S j) (hu : U.Drop) :
    Nonempty (LieSubquotient T S) := by
  cases l with
  | head => exact plate_exists QSub.normal_top G.rind_drop.normal le_top
  | rad r => exact r.plate hu

lemma RadLayer.slab (l : RadLayer U T S j) (v : h.WeightReality U) :
    h.Slab T S j := by
  cases l
  · exact ⟨v.middle.symm,v.bottom.symm⟩
  · refine ⟨v.bottom.symm,?_⟩
    rw [QSub.skin_bot,(h.weights_iff₁ U.le).mp v.weights]
    rfl

lemma Layer.slab (l : Layer U T S j) (v : h.WeightReality U) :
    h.Slab T S j := by
  cases l with
  | head =>
    refine ⟨?_,v.middle.symm⟩
    rw [QSub.skin_top,(h.weights_iff₁ U.le).mp v.weights]
    rfl
  | rad r => exact r.slab v

lemma layer_of_bounds (U : G.QSub) (hl : -2 ≤ j) (hu : j ≤ 0) :
    ∃ T S, Layer U T S j := by
  rcases show j = -2 ∨ j = -1 ∨ j = 0 by omega with e|e|e <;> subst j
  · exact ⟨_,_,.rad .low⟩
  · exact ⟨_,_,.rad .mid⟩
  · exact ⟨_,_,.head⟩

lemma Layer.of_neg (l : Layer U T S j) (hn : j < 0) : RadLayer U T S j := by
  cases l with
  | head => omega
  | rad r => exact r

variable {H : QGrp} {k : Hodge H} {V : H.QSub}

lemma RadLayer.emb (l : RadLayer U T S j) (v : h.WeightReality U) (w : k.WeightReality V)
    (f : G.Hom H) (hf : Function.Injective f) (e : ∀ t, k t = f (h t)) :
    ∃ T' S', RadLayer V T' S' j ∧ T = f.pull T' ∧ S = f.pull S' := by
  have hw : f.pull H.unipRad = G.unipRad := by
    rw [← f.pull_push hf (f.pull H.unipRad), f.push_pull, ← v.strict_W w f e, f.pull_push hf]
  have hu := v.pull_U w f e hf
  cases l
  · exact ⟨_,_,.mid,hw.symm,hu.symm⟩
  · exact ⟨_,_,.low,hu.symm,by rw [← f.push_bot,f.pull_push hf]⟩
