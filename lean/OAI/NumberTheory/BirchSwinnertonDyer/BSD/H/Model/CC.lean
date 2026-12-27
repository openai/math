module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Lab
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Using counting labels in H2 devices. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory Filter

namespace BSD.H.Model
open H2 P2 Count

variable {σ : Scale} {A B C : CountCat σ}

def tag (A : CountCat σ) := Label.of σ A A.bounded

def enc (A : CountCat σ) (n) : A n ≃+ tag A n := H2.Letter.equiv _

lemma rate_tag (A : CountCat σ) : (tag A).rate = A.weight.toReal :=
  congrArg ENNReal.toReal (rate_congr (Eventually.of_forall fun n => Nat.card_congr (enc A n).symm.toEquiv))

/-- A raw map expressed at skeleton level. -/
def asTag (A B : CountCat σ) (f : ∀ n, A n → B n) : Label.Map (tag A) (tag B) :=
  fun n x => enc B n (f n ((enc A n).symm x))

lemma asTag_aa {f : ∀ n, A n → B n} (h : AlmostAdd σ f) : AlmostAdd σ (asTag A B f) := by
  let d (n) (x : A n × A n) := f n (x.1+x.2) - (f n x.1 + f n x.2)
  have h' := cost_reindex_le σ (fun n x => enc B n (d n x)) (fun n =>
    Prod.map (enc A n).symm (enc A n).symm)
  refine le_antisymm ?_ zero_le
  have he := (h'.trans (cost_map_le σ d _)).trans (show cost σ d = 0 from h).le
  simpa only [d, asTag,map_add,map_sub,Prod.map_fst,Prod.map_snd] using! he

open CountCat

def entered (u : A ⟶ B) : (tag A).lab ⟶ (tag B).lab :=
  Lab.byRep _ _ (asTag A B (exists_rep u).choose)

lemma entered_rep {u : A ⟶ B} {f} (h : Rep u f) :
    Lab.Rep (entered u) (asTag A B f) := by
  let g := (exists_rep u).choose
  have hg : Rep u g := (exists_rep u).choose_spec
  apply (Lab.rep_byRep (asTag_aa hg.almostAdd)).congr
  have e : cost σ (g-f) = 0 := (hg.eq_iff h).mp rfl
  have h' := cost_reindex_le σ (fun n x => enc B n ((g-f) n x)) (fun n => (enc A n).symm)
  refine le_antisymm ?_ zero_le
  have he := (h'.trans (cost_map_le σ (g-f) _)).trans e.le
  simpa only [Pi.sub_apply,map_sub] using! he

/-- Send the counting category to H2 labels, preserving quasiadditive representatives. -/
def CC (σ : Scale) : CountCat σ ⥤ Lab σ where
  obj A := (tag A).lab
  map := entered
  map_id A := (entered_rep Rep.id).ext .id fun n x => (enc A n).apply_symm_apply x
  map_comp u v := by
    obtain ⟨f,h⟩ := exists_rep u
    obtain ⟨g,k⟩ := exists_rep v
    refine (entered_rep (h.comp k)).ext ((entered_rep h).comp (entered_rep k)) ?_
    simp [asTag]

lemma CC_rep {u : A ⟶ B} {f} (h : Rep u f) :
    Lab.Rep ((CC σ).map u) (asTag A B f) := entered_rep h

instance CC_additive (σ : Scale) : (CC σ).Additive where
  map_add {A B} u v := by
    obtain ⟨f,h⟩ := exists_rep u
    obtain ⟨g,k⟩ := exists_rep v
    refine (CC_rep (h.add k)).ext ((CC_rep h).add (CC_rep k)) ?_
    exact fun n x => map_add (enc B n) (f n _) (g n _)

def prodEnc (A B : CountCat σ) (n) : (tag A ⊗ tag B) n ≃+ tag (A.prod B) n :=
  ((enc A n).symm.prodCongr (enc B n).symm).trans (enc (A.prod B) n)

def prodTag (A B : CountCat σ) : tag A ⊗ tag B ≅ tag (A.prod B) :=
  Label.iso fun n => (prodEnc A B n).toEquiv

end BSD.H.Model

end OAI.NumberTheory.BirchSwinnertonDyer
