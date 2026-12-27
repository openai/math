module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TransPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FlatCube

/-!
# Coherence via pointed lifts
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory SharedCat

namespace Vec

variable {P P' Q Q' : Type*} [Category* P] [Category* P'] [Category* Q] [Category* Q']
  [HasVectors P] [HasVectors P'] [HasVectors Q] [HasVectors Q']
  {F : P ⥤ Q} {G : P' ⥤ Q'} {i : P ⥤ P'} {j : Q ⥤ Q'}
  [Vec.Push F] [Vec.Push G] [Vec.Push i] [Vec.Push j]

/-- Compatibility at the unit vector in a square of pointed functors. -/
def PointedSq (e : i ⋙ G ≅ F ⋙ j) : Prop :=
  (push G (push i one)).ap (e.hom.app _) = push j (push F one)

set_option backward.isDefEq.respectTransparency false in
lemma PointedSq.push {e : i ⋙ G ≅ F ⋙ j} (h : PointedSq e)
    {x : P} (u : Vec x) :
    (push G (push i u)).ap (e.hom.app _) = push j (push F u) := by
  rw [show u = one.ap u.hom by simp [ap_one]]
  erw [← push_ap, ← push_ap, ← ap_comp, ← Functor.comp_map, e.hom.naturality,
    ap_comp, h, Functor.comp_map, push_ap, push_ap]

end Vec

namespace SharedCat.BiAdd.Compare

section Coherent

variable {A B C D E H : Type*} [Category* A] [Preadditive A]
  [Category* B] [Preadditive B]
  [Category* C] [Preadditive C]
  [Category* D] [Preadditive D]
  [Category* E] [Preadditive E]
  [Category* H] [Preadditive H]
variable {μ : BiAdd A B D}
variable {ν : BiAdd B C E}
variable {ξ : BiAdd D C H}
variable {ζ : BiAdd A E H}
variable {σ : μ.Assoc ν ξ ζ}
variable {A' B' C' D' E' H' : Type*} [Category* A'] [Preadditive A']
  [Category* B'] [Preadditive B']
  [Category* C'] [Preadditive C']
  [Category* D'] [Preadditive D']
  [Category* E'] [Preadditive E']
  [Category* H'] [Preadditive H']
variable {μ' : BiAdd A' B' D'}
variable {ν' : BiAdd B' C' E'}
variable {ξ' : BiAdd D' C' H'}
variable {ζ' : BiAdd A' E' H'}
variable {σ' : μ'.Assoc ν' ξ' ζ'}
variable {i : A ⥤ A' }
variable {j : B ⥤ B' }
variable {k : C ⥤ C' }
variable {m : D ⥤ D' }
variable {n : E ⥤ E' }
variable {o : H ⥤ H' }
variable {eμ : μ.Compare μ' i j m}
variable {eν : ν.Compare ν' j k n}
variable {eξ : ξ.Compare ξ' m k o}
variable {eζ : ζ.Compare ζ' i n o}

variable [HasVectors A] [HasVectors B] [HasVectors C]
variable [HasVectors D] [HasVectors E] [HasVectors H]
variable [HasVectors A'] [HasVectors B'] [HasVectors C']
variable [HasVectors D'] [HasVectors E'] [HasVectors H']
variable [Vec.Push i] [Vec.Push j] [Vec.Push k]
variable [Vec.Push m] [Vec.Push n] [Vec.Push o]
variable [Vec.Prod μ] [Vec.Prod ν] [Vec.Prod ξ]
variable [Vec.Prod ζ] [Vec.Prod μ'] [Vec.Prod ν']
variable [Vec.Prod ξ'] [Vec.Prod ζ']
variable [VectorSpan A] [VectorSpan B] [VectorSpan C]
variable [VectorSpan A'] [VectorSpan B'] [VectorSpan C']
variable [VectorSpan D'] [VectorSpan H']
variable [Vec.SpanPush i] [Vec.SpanPush j] [Vec.SpanPush k]
variable [Vec.SpanProd μ'] [Vec.SpanProd ξ']
variable [VectorSpanned A] [VectorSpanned B] [VectorSpanned C]
variable [VectorSpanned H']

lemma Coherent.of_pointed
    (hμ : eμ.Pointed) (hν : eν.Pointed) (hξ : eξ.Pointed) (hζ : eζ.Pointed)
    (hσ : σ.Pointed) (hσ' : σ'.Pointed) :
    eμ.Coherent eν eξ eζ σ σ' := by
  intro x y z
  apply ((((Vec.span_univ x).push i).prod ((Vec.span_univ y).push j) μ').prod
    ((Vec.span_univ z).push k) ξ').ext (Vec.span_univ _)
  rintro _ ⟨_, ⟨_, ⟨u,-,rfl⟩, _, ⟨v,-,rfl⟩,rfl⟩, _, ⟨w,-,rfl⟩,rfl⟩
  simp only [Vec.ap_comp, Vec.prod_ap, Vec.push_ap, Vec.ap_id,
    hμ.prod, hν.prod, hξ.prod, hζ.prod, hσ.prod, hσ'.prod]

end Coherent

variable {P Q R : Type*} [Category* P] [Preadditive P]
  [Category* Q] [Preadditive Q]
  [Category* R] [Preadditive R]
variable {P' Q' R' : Type*} [Category* P'] [Preadditive P']
  [Category* Q'] [Preadditive Q']
  [Category* R'] [Preadditive R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
variable {sq : μ.Compare ν i j k}

variable {P₂ Q₂ R₂ : Type*} [Category* P₂] [Preadditive P₂]
  [Category* Q₂] [Preadditive Q₂]
  [Category* R₂] [Preadditive R₂]
variable {P₂' Q₂' R₂' : Type*} [Category* P₂'] [Preadditive P₂']
  [Category* Q₂'] [Preadditive Q₂']
  [Category* R₂'] [Preadditive R₂']

variable {μ₂ : BiAdd P₂ Q₂ R₂} {ν₂ : BiAdd P₂' Q₂' R₂'}
variable {i₂ : P₂ ⥤ P₂'} {j₂ : Q₂ ⥤ Q₂'} {k₂ : R₂ ⥤ R₂'}
variable {sq₂ : μ₂.Compare ν₂ i₂ j₂ k₂}

variable {F : P ⥤ P₂}
variable {G : Q ⥤ Q₂}
variable {H : R ⥤ R₂}
variable {F' : P' ⥤ P₂'}
variable {G' : Q' ⥤ Q₂'}
variable {H' : R' ⥤ R₂'}
variable {a : μ.Compare μ₂ F G H}
variable {b : ν.Compare ν₂ F' G' H'}
variable {ei : F ⋙ i₂ ≅ i ⋙ F'}
variable {ej : G ⋙ j₂ ≅ j ⋙ G'}
variable {ek : H ⋙ k₂ ≅ k ⋙ H'}
variable [HasVectors P] [HasVectors Q] [HasVectors R]
variable [HasVectors P'] [HasVectors Q'] [HasVectors R']
variable [HasVectors P₂] [HasVectors Q₂] [HasVectors R₂]
variable [HasVectors P₂'] [HasVectors Q₂'] [HasVectors R₂']
variable [Vec.Push i] [Vec.Push j] [Vec.Push k]
variable [Vec.Push i₂] [Vec.Push j₂] [Vec.Push k₂]
variable [Vec.Push F] [Vec.Push G] [Vec.Push H]
variable [Vec.Push F'] [Vec.Push G'] [Vec.Push H']
variable [Vec.Prod μ] [Vec.Prod ν] [Vec.Prod μ₂]
variable [Vec.Prod ν₂]
variable [VectorSpan P] [VectorSpan Q] [VectorSpan P₂]
variable [VectorSpan Q₂] [VectorSpan P₂'] [VectorSpan Q₂']
variable [VectorSpan R₂']
variable [Vec.SpanPush F] [Vec.SpanPush G] [Vec.SpanPush i₂]
variable [Vec.SpanPush j₂]
variable [Vec.SpanProd ν₂]
variable [VectorSpanned P] [VectorSpanned Q] [VectorSpanned R₂']

set_option backward.isDefEq.respectTransparency false in
lemma Flat.of_pointed (hs : sq.Pointed) (ht : sq₂.Pointed) (ha : a.Pointed) (hb : b.Pointed)
    (hi : Vec.PointedSq ei) (hj : Vec.PointedSq ej) (hk : Vec.PointedSq ek) :
    sq.Flat sq₂ a b ei ej ek := by
  intro x y
  unfold FlatAt
  apply ((((Vec.span_univ x).push F).push i₂).prod
    (((Vec.span_univ y).push G).push j₂) ν₂).ext (Vec.span_univ _)
  rintro _ ⟨_, ⟨_, ⟨u,-,rfl⟩,rfl⟩, _, ⟨_, ⟨v,-,rfl⟩,rfl⟩,rfl⟩
  simp only [Vec.ap_comp, Vec.prod_ap, Vec.push_ap, hs.prod, ht.prod, ha.prod, hb.prod,
    hi.push, hj.push, hk.push]

end SharedCat.BiAdd.Compare
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
