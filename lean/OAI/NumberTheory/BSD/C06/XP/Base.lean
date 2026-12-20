module

public import OAI.NumberTheory.BSD.C06.XP.Via
public import OAI.NumberTheory.BSD.AG.Nary.IsPerm

/-!
# External products on the base line

Also some helpers for splitting arbitrary sums of lines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Line

open VB

variable {X : Space} {L M : Line X}

/-- Comparison when the output line splits as a sum. -/
def partsFrame {ι : Type} [Fintype ι] (L : ι → Line X) (e : M = ∑ i, L i) :
    FramePerm M.vb (prodTensor fun i => (L i).vb) :=
  e.symm ▸ (prodTensorLinePerm L).symm

def addFrame (L M : Line X) :
    FramePerm (L+M).vb (L.vb.tensor M.vb) where
  e := ⟨fun _ => ((),()), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  frame _ _ _ := rfl

def partsFrame₂ (L K : Line X) (e : M = L + K) :
    FramePerm M.vb (L.vb.tensor K.vb) :=
  e.symm ▸ addFrame L K

def basePartsFrame {ι : Type} [Finite ι] {Y : ι → Space}
    (p : ∀ i, AG.Hom X (Y i)) :
    FramePerm (0 : Line X).vb
      (prodTensor fun i => (0 : Line (Y i)).vb.pull (p i)) :=
  letI := Fintype.ofFinite ι
  partsFrame (fun i => (0 : Line (Y i)).pull (p i)) (by simp)

def basePartsFrame₂ {Y Z : Space} (p : AG.Hom X Y) (q : AG.Hom X Z) :
    FramePerm (0 : Line X).vb
      (((0 : Line Y).vb.pull p).tensor ((0 : Line Z).vb.pull q)) :=
  partsFrame₂ ((0 : Line Y).pull p) ((0 : Line Z).pull q) (by simp)

end OAI.NumberTheory.BSD.AG.Line

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG

abbrev _root_.OAI.NumberTheory.BSD.LexChart.baseObj (S : LexChart) : S.Obj := .ofVB (0 : Line S.X).vb

variable {C : Stage} [C.Tensor] {T : LexChart}

namespace XP
variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, LexMod (S i) C} {G G' : LexMod T C}

def base (x : XP p F G) :
    G.base ≅ₒ Obj.tensor fun i => (F i).base :=
  x.via (fun i => (S i).baseObj) T.baseObj (Line.basePartsFrame p).iso

theorem IsMap.base {x : XP p F G} {y : XP p F' G'} {f : ∀ i, (F i).Hom (F' i)} {g}
    (h : x.IsMap y f g) :
    y.base.hom.comp g.base = (Obj.Hom.tensor fun i => (f i).base).comp x.base.hom :=
  h.via ..

/-- To compute via the base VB, the permutation identification is unique. -/
theorem base_eq_via (x : XP p F G)
    (e : T.baseObj.vb ≃ᵥ VB.prodTensor fun i => (S i).baseObj.vb.pull (p i))
    (he : e.IsPerm) :
    x.base = x.via (fun i => (S i).baseObj) T.baseObj e :=
  congrArg _ ((Line.basePartsFrame p).iso_isPerm.unique he (inferInstanceAs (Subsingleton Unit)))

end XP

namespace XP₂
variable {S₁ : LexChart} {S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ F₁' : LexMod S₁ C} {F₂ F₂' : LexMod S₂ C} {G G' : LexMod T C}

def base (x : XP₂ p₁ p₂ F₁ F₂ G) :
    G.base ≅ₒ F₁.base ⊗ₒ F₂.base :=
  x.via S₁.baseObj S₂.baseObj T.baseObj (Line.basePartsFrame₂ p₁ p₂).iso

theorem IsMap.base {x : XP₂ p₁ p₂ F₁ F₂ G} {y : XP₂ p₁ p₂ F₁' F₂' G'} {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g}
    (h : x.IsMap y f₁ f₂ g) :
    y.base.hom.comp g.base = (f₁.base ⊗ₕ f₂.base).comp x.base.hom :=
  h.via ..

/-- To compute via the base VB, the permutation identification is unique. -/
theorem base_eq_via (x : XP₂ p₁ p₂ F₁ F₂ G)
    (e : T.baseObj.vb ≃ᵥ (S₁.baseObj.vb.pull p₁).tensor (S₂.baseObj.vb.pull p₂))
    (he : e.IsPerm) :
    x.base = x.via S₁.baseObj S₂.baseObj T.baseObj e :=
  congrArg _ ((Line.basePartsFrame₂ p₁ p₂).iso_isPerm.unique he (inferInstanceAs (Subsingleton Unit)))

end XP₂

end OAI.NumberTheory.BSD.LexMod
