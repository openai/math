module

public import OAI.NumberTheory.BSD.C12.BLex.XPBasic
public import OAI.NumberTheory.BSD.C06.XP.Existence
import OAI.NumberTheory.BSD.C12.BLex.Cogen
import OAI.NumberTheory.BSD.C03.TFree

/-!
# Bundle-valued external products: propagation and upgrade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AC AG

variable {A : AC} [A.Tensor] {T : LexChart}

theorem Balanced.of_linear
    {S R : LexChart} {K : Type} [CommRing K] [Over K S.X] [Over K R.X]
    {F : BLex S A} {G : BLex R A}
    (k : A.KLin K) (hF : F.IsLinear k) (hG : G.IsLinear k) :
    Balanced K F G :=
  LexMod.Balanced.of_linear k.C hF.over hG.over

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, BLex (S i) A}
variable {G G' : BLex T A}

section upgrade
variable [LexMod.XPUpgradeAPI]
variable {J : ι → Type}

theorem upgrade (p : ∀ i, AG.Hom T.X (S i).X)
    (F : ∀ i, BLex (S i) A) (G : BLex T A)
    (U : ∀ i, J i → (S i).Obj) (cogen : ∀ i, LexMod.Cogen (U i))
    (e : ∀ (a : ∀ i, J i),
      G.on (VB.prodTensor fun i => (U i (a i)).vb.pull (p i)) ≅ᵦ Bundle.tensor fun i => (F i).obj (U i (a i)))
    (nat : ∀ (a b : ∀ i, J i) (f : ∀ i, (U i (a i)).vb ⟶ᵥ (U i (b i)).vb),
      (e b).hom ∘ᵦ G.hom (VB.Hom.prodTensor fun i => (f i).pull (p i)) =
        (Bundle.Hom.tensor fun i => (F i).map (U i (a i)) (U i (b i)) (f i)) ∘ᵦ (e a).hom) :
    ∃ x : XP p F G, ∀ (a : ∀ i, J i), x.iso (fun i => U i (a i)) = e a := by
  obtain ⟨x, hx⟩ := LexMod.XPUpgradeAPI.upgrade p (fun i => (F i).over) G.over
    (fun i => fun W => ((F i).obj W).flat) U cogen
    (fun a => (e a).obj)
    (fun a b f => congrArg Bundle.Hom.obj (nat a b f))
  exact ⟨ofOver F G x, fun a => Bundle.Iso.ext (hx a)⟩

theorem isMap_of_cogen (x : XP p F G) (y : XP p F' G')
    (f : ∀ i, (F i).Hom (F' i)) (g : G.Hom G')
    (U : ∀ i, J i → (S i).Obj) (cogen : ∀ i, LexMod.Cogen (U i))
    (h : ∀ (a : ∀ i, J i),
      (y.iso (fun i => U i (a i))).hom ∘ᵦ g.on _ =
        (Bundle.Hom.tensor fun i => (f i).app (U i (a i))) ∘ᵦ
          (x.iso (fun i => U i (a i))).hom) :
    x.IsMap y f g :=
  x.over.isMap_of_cogen y.over (fun i => (f i).over) g.over U cogen
    fun a => congrArg Bundle.Hom.obj (h a)

theorem ext_of_cogen {x y : XP p F G}
    (U : ∀ i, J i → (S i).Obj) (cogen : ∀ i, LexMod.Cogen (U i))
    (h : ∀ (a : ∀ i, J i), x.iso (fun i => U i (a i)) = y.iso (fun i => U i (a i))) :
    x = y :=
  ext (LexMod.XP.ext_of_cogen U cogen fun a => congrArg Bundle.Iso.obj (h a))

end upgrade

section propagation

variable (x : XP p F G)
include x

theorem acyclic [LexMod.XPAPI]
    {P J : ι → Type}
    {s : ∀ i, Line.Setup (S i).X (P i)}
    {L : ∀ i, J i → Line (S i).X}
    (good : (Line.Setup.combine p s).Good)
    (stable : ∀ i, (s i).Stable (L i))
    (ha : ∀ i, ∀ j, (F i).Acyclic (L i j).vb) (a : ∀ i, J i) :
    G.Acyclic (LexMod.splitVB p (fun i => (L i (a i)).vb)) :=
  x.over.acyclic good stable ha a

variable {K : Type} [CommRing K] [Over K T.X]
variable [∀ i, Over K (S i).X]

variable [LexMod.XPAPI]

theorem exact (h : LexMod.ProductOK K p) (ha : ∀ i, (F i).Exact) : G.Exact :=
  x.over.exact h ha

variable {k : A.KLin K}

theorem isLinear_of (h : LexMod.ProductOK K p) (i : ι)
    (lin : (F i).IsLinear k) :
    G.IsLinear k :=
  x.over.isLinear_of h i lin.over

theorem isLinear [Nonempty ι] (h : LexMod.ProductOK K p)
    (lin : ∀ i, (F i).IsLinear k) :
    G.IsLinear k :=
  x.over.isLinear h (fun i => (lin i).over)

end propagation

theorem free_of_over
    (F : ∀ i, BLex (S i) A) {Y : LexMod T A.C}
    (x : LexMod.XP p (fun i => (F i).over) Y)
    (h : LexMod.SplitCogen p) (V : T.Obj) :
    TF (Y.obj V) := by
  obtain ⟨U, n, f, hf⟩ := h.embed V.vb
  refine Y.free_of_embed (.ofVB _) n ?_ V hf
  exact (Bundle.tensor fun i => (F i).on (U i)).free.iso (x.iso (fun i => .ofVB (U i))).symm

end XP

namespace XP₂

variable {S₁ S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ F₁' : BLex S₁ A} {F₂ F₂' : BLex S₂ A}
variable {G G' : BLex T A}

section upgrade
variable [LexMod.XPUpgradeAPI]
variable {J₁ J₂ : Type}

theorem upgrade (p₁ : AG.Hom T.X S₁.X) (p₂ : AG.Hom T.X S₂.X)
    (F₁ : BLex S₁ A) (F₂ : BLex S₂ A) (G : BLex T A)
    (U₁ : J₁ → S₁.Obj) (U₂ : J₂ → S₂.Obj) (cogen₁ : LexMod.Cogen U₁) (cogen₂ : LexMod.Cogen U₂)
    (e : ∀ (a₁ : J₁) (a₂ : J₂),
      G.on (((U₁ a₁).vb.pull p₁).tensor ((U₂ a₂).vb.pull p₂)) ≅ᵦ F₁.obj (U₁ a₁) ⊗ᵦ F₂.obj (U₂ a₂))
    (nat : ∀ (a₁ b₁ : J₁) (a₂ b₂ : J₂) (f₁ : (U₁ a₁).vb ⟶ᵥ (U₁ b₁).vb) (f₂ : (U₂ a₂).vb ⟶ᵥ (U₂ b₂).vb),
      (e b₁ b₂).hom ∘ᵦ G.hom ((f₁.pull p₁).tensor (f₂.pull p₂)) =
        (F₁.map (U₁ a₁) (U₁ b₁) f₁ ⊗ₕᵦ F₂.map (U₂ a₂) (U₂ b₂) f₂) ∘ᵦ (e a₁ a₂).hom) :
    ∃ x : XP₂ p₁ p₂ F₁ F₂ G, ∀ (a₁ : J₁) (a₂ : J₂), x.iso (U₁ a₁) (U₂ a₂) = e a₁ a₂ := by
  obtain ⟨x, hx⟩ := LexMod.XPUpgradeAPI.upgrade₂ p₁ p₂ F₁.over F₂.over G.over
    (fun W => (F₁.obj W).flat) (fun W => (F₂.obj W).flat) U₁ U₂ cogen₁ cogen₂
    (fun a₁ a₂ => (e a₁ a₂).obj)
    (fun a₁ b₁ a₂ b₂ f₁ f₂ => congrArg Bundle.Hom.obj (nat a₁ b₁ a₂ b₂ f₁ f₂))
  exact ⟨ofOver F₁ F₂ G x, fun a₁ a₂ => Bundle.Iso.ext (hx a₁ a₂)⟩

theorem isMap_of_cogen (x : XP₂ p₁ p₂ F₁ F₂ G) (y : XP₂ p₁ p₂ F₁' F₂' G')
    (f₁ : F₁.Hom F₁') (f₂ : F₂.Hom F₂') (g : G.Hom G')
    (U₁ : J₁ → S₁.Obj) (U₂ : J₂ → S₂.Obj) (cogen₁ : LexMod.Cogen U₁) (cogen₂ : LexMod.Cogen U₂)
    (h : ∀ (a₁ : J₁) (a₂ : J₂),
      (y.iso (U₁ a₁) (U₂ a₂)).hom ∘ᵦ g.on _ =
        (f₁.app (U₁ a₁) ⊗ₕᵦ f₂.app (U₂ a₂)) ∘ᵦ
          (x.iso (U₁ a₁) (U₂ a₂)).hom) :
    x.IsMap y f₁ f₂ g :=
  x.over.isMap_of_cogen₂ y.over f₁.over f₂.over g.over U₁ U₂ cogen₁ cogen₂
    fun a₁ a₂ => congrArg Bundle.Hom.obj (h a₁ a₂)

theorem ext_of_cogen {x y : XP₂ p₁ p₂ F₁ F₂ G}
    (U₁ : J₁ → S₁.Obj) (U₂ : J₂ → S₂.Obj) (cogen₁ : LexMod.Cogen U₁) (cogen₂ : LexMod.Cogen U₂)
    (h : ∀ (a₁ : J₁) (a₂ : J₂), x.iso (U₁ a₁) (U₂ a₂) = y.iso (U₁ a₁) (U₂ a₂)) :
    x = y :=
  ext (LexMod.XP₂.ext_of_cogen U₁ U₂ cogen₁ cogen₂ fun a₁ a₂ => congrArg Bundle.Iso.obj (h a₁ a₂))

end upgrade

section propagation

variable (x : XP₂ p₁ p₂ F₁ F₂ G)
include x

theorem acyclic [LexMod.XPAPI]
    {P₁ P₂ J₁ J₂ : Type}
    {s₁ : Line.Setup S₁.X P₁} {s₂ : Line.Setup S₂.X P₂}
    {L₁ : J₁ → Line S₁.X} {L₂ : J₂ → Line S₂.X}
    (good : (Line.Setup.combine₂ p₁ p₂ s₁ s₂).Good)
    (stable₁ : s₁.Stable L₁) (stable₂ : s₂.Stable L₂)
    (ha₁ : ∀ j, F₁.Acyclic (L₁ j).vb) (ha₂ : ∀ j, F₂.Acyclic (L₂ j).vb) (a₁ : J₁) (a₂ : J₂) :
    G.Acyclic (LexMod.splitVB₂ p₁ p₂ (L₁ a₁).vb (L₂ a₂).vb) :=
  x.over.acyclic good stable₁ stable₂ ha₁ ha₂ a₁ a₂

variable {K : Type} [CommRing K] [Over K T.X]
variable [Over K S₁.X] [Over K S₂.X]

theorem balanced (h₁ : p₁.IsOver K) (h₂ : p₂.IsOver K) : Balanced K F₁ F₂ := x.over.balanced h₁ h₂

variable [LexMod.XPAPI]

theorem exact (h : LexMod.ProductOK₂ K p₁ p₂) (ha₁ : F₁.Exact) (ha₂ : F₂.Exact) : G.Exact :=
  x.over.exact h ha₁ ha₂

variable {k : A.KLin K}

theorem isLinear_left (h : LexMod.ProductOK₂ K p₁ p₂) (hl : F₁.IsLinear k) :
    G.IsLinear k :=
  x.over.isLinear_left h hl.over

theorem isLinear_right (h : LexMod.ProductOK₂ K p₁ p₂) (hl : F₂.IsLinear k) :
    G.IsLinear k :=
  x.over.isLinear_right h hl.over

end propagation

theorem free_of_over
    (F₁ : BLex S₁ A) (F₂ : BLex S₂ A) {Y : LexMod T A.C}
    (x : LexMod.XP₂ p₁ p₂ F₁.over F₂.over Y)
    (h : LexMod.SplitCogen₂ p₁ p₂) (V : T.Obj) :
    TF (Y.obj V) := by
  obtain ⟨U₁, U₂, n, f, hf⟩ := h.embed V.vb
  refine Y.free_of_embed (.ofVB _) n ?_ V hf
  exact (F₁.on U₁ ⊗ᵦ F₂.on U₂).free.iso (x.iso (.ofVB U₁) (.ofVB U₂)).symm

end XP₂

end OAI.NumberTheory.BSD.BLex
