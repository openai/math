module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category

/-!
# Cutting off a wide system

The pointwise wide data, throughout the varying logarithmic cutoff.
Later files add estimates for families, the realization of the cutoff
layers, and the comparison between arithmetic and analytic residues.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Preadditive
open BSD.P4.Wide

namespace BSD.P4

universe v u

structure Tide (V : Type) [Nontrivial V] (C : Type u) [Category.{v} C] [Preadditive C] where
  X : ℝ → Wide V C
  split (q) : (X q).IsSplit
  inc {q r} (h : q ≤ r) : X q ⟶ X r
  fits {q r} (h : q ≤ r) : (inc h).Fits 1
  inc_refl (q) : inc (le_refl q) = 𝟙 (X q)
  inc_inc {q r t} (h : q ≤ r) (k : r ≤ t) : inc h ≫ inc k = inc (h.trans k)

variable {V : Type} [Nontrivial V] {C : Type u} [Category.{v} C] [Preadditive C]

namespace Tide

attribute [simp] inc_refl
attribute [reassoc (attr := simp)] inc_inc

@[ext]
structure Hom (T U : Tide V C) where
  app (q) : T.X q ⟶ U.X q
  comm {q r} (h : q ≤ r) : T.inc h ≫ app r = app q ≫ U.inc h

attribute [reassoc] Hom.comm

instance : Category (Tide V C) where
  Hom := Hom
  id T := ⟨fun _ => 𝟙 _, by simp⟩
  comp f g := ⟨fun q => f.app q ≫ g.app q, by simp [Hom.comm_assoc, Hom.comm]⟩
  id_comp f := by apply Hom.ext; funext q; exact Category.id_comp _
  comp_id f := by apply Hom.ext; funext q; exact Category.comp_id _
  assoc f g h := by apply Hom.ext; funext q; exact Category.assoc _ _ _

variable {T U W : Tide V C}

theorem hom_ext {f g : T ⟶ U} (h : ∀ q, f.app q = g.app q) : f = g :=
  Hom.ext (funext h)

@[simp] theorem id_app (T : Tide V C) (q) : Hom.app (𝟙 T) q = 𝟙 _ := rfl
@[simp] theorem comp_app (f : T ⟶ U) (g : U ⟶ W) (q) :
    (f ≫ g).app q = f.app q ≫ g.app q := rfl

instance : Zero (T ⟶ U) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (T ⟶ U) := ⟨fun f g =>
  ⟨fun q => f.app q + g.app q, by simp [add_comp, comp_add, f.comm, g.comm]⟩⟩
instance : Neg (T ⟶ U) := ⟨fun f =>
  ⟨fun q => -f.app q, by simp [neg_comp, comp_neg, f.comm]⟩⟩

@[simp] theorem zero_app (q) : (0 : T ⟶ U).app q = 0 := rfl
@[simp] theorem add_app (f g : T ⟶ U) (q) : (f + g).app q = f.app q + g.app q := rfl
@[simp] theorem neg_app (f : T ⟶ U) (q) : (-f).app q = -f.app q := rfl

instance : Preadditive (Tide V C) where
  homGroup A B := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_zero _ := hom_ext (by simp)
    zero_add _ := hom_ext (by simp)
    add_assoc _ _ _ := hom_ext (by simp [add_assoc])
    add_comm _ _ := hom_ext (by simp [add_comm])
    neg_add_cancel _ := hom_ext (by simp) }
  add_comp _ _ _ _ _ _ := hom_ext (by simp [add_comp])
  comp_add _ _ _ _ _ _ := hom_ext (by simp [comp_add])

variable (T) {q r t : ℝ} {a b : Pole V}


/-- Cutoff increase at fixed pole. -/
def alpha (h : q ≤ r) (ha : (T.X q).High a) (hb : (T.X r).High a) :
    (T.X q).E a ⟶ (T.X r).E a :=
  (T.inc h).onE ha hb ((T.fits h).refl a)

def alphaBand (h : q ≤ r) (v : V) (k l : ℝ) :
    ((T.X q).band v).B k l ⟶ ((T.X r).band v).B k l :=
  ((T.inc h).localMap v).app ((T.fits h v).refl k) ((T.fits h v).refl l)

def Regular : Prop := ∀ {q r} (h : q ≤ r) (v : V) (k l : ℝ), IsIso (T.alphaBand h v k l)

structure Port (v : V) where
  B : Band C
  beta (q : ℝ) : (T.X q).band v ⟶ B
  fits (q : ℝ) : (beta q).Fits 1
  regular (q k l : ℝ) : IsIso ((beta q).app ((fits q).refl k) ((fits q).refl l))
  comm {q r : ℝ} (h : q ≤ r) : (T.inc h).localMap v ≫ beta r = beta q

attribute [reassoc (attr := simp)] Port.comm

@[simp]
theorem alpha_refl (ha : (T.X q).High a) : T.alpha le_rfl ha ha = 𝟙 _ := by
  rw [alpha, Wide.Hom.congr_onE (T.inc_refl _), Wide.Hom.onE_id_self]

@[reassoc (attr := simp)]
theorem alpha_alpha (h : q ≤ r) (k : r ≤ t) (ha : (T.X q).High a)
    (hb : (T.X r).High a) (hc : (T.X t).High a) :
    T.alpha h ha hb ≫ T.alpha k hb hc = T.alpha (h.trans k) ha hc := by
  simp only [alpha, Wide.Hom.onE_onE]
  rw [Wide.Hom.congr_onE (T.inc_inc h k)]

@[reassoc]
theorem inc_alpha (h : q ≤ r) (ha : (T.X q).High a) (ha' : (T.X r).High a) (hab : a ≤ b) :
    (T.X q).inc ha hab ≫ T.alpha h (ha.mono hab) (ha'.mono hab) =
    T.alpha h ha ha' ≫ (T.X r).inc ha' hab := by simp [alpha]

@[reassoc]
theorem alpha_read (h : q ≤ r) (ha : (T.X q).High a) (ha' : (T.X r).High a)
    (v : V) (l : ℝ) :
    T.alpha h ha ha' ≫ (T.X r).read v l ha' le_rfl =
    (T.X q).read v l ha le_rfl ≫ T.alphaBand h v (-a v) l :=
  ((T.inc h).read_app ha ha' _ v _).symm

@[simp]
theorem alphaBand_refl (q : ℝ) (v : V) (k l : ℝ) :
    T.alphaBand (le_refl q) v k l = 𝟙 _ := by
  have e : (T.inc (le_refl q)).localMap v = 𝟙 _ := by simp
  rw [alphaBand, Band.Hom.congr_app e, Band.Hom.app_id_self]

@[reassoc (attr := simp)]
theorem alphaBand_alphaBand (h : q ≤ r) (hr : r ≤ t) (v : V) (k l : ℝ) :
    T.alphaBand h v k l ≫ T.alphaBand hr v k l = T.alphaBand (h.trans hr) v k l := by
  have e : (T.inc h).localMap v ≫ (T.inc hr).localMap v =
      (T.inc (h.trans hr)).localMap v := by rw [← Wide.Hom.localMap_comp, T.inc_inc]
  rw [alphaBand, alphaBand, Band.Hom.app_app, Band.Hom.congr_app e, alphaBand]

variable {T}

@[reassoc]
theorem Hom.alpha_onE (f : T ⟶ U) (h : q ≤ r) (ha : (T.X q).High a)
    (ha' : (T.X r).High a) (hb : (U.X q).High b) (hb' : (U.X r).High b)
    (hf : (f.app q).Allows a b) (hg : (f.app r).Allows a b) :
    T.alpha h ha ha' ≫ (f.app r).onE ha' hb' hg =
    (f.app q).onE ha hb hf ≫ U.alpha h hb hb' := by
  simp only [alpha, Wide.Hom.onE_onE]
  rw [Wide.Hom.congr_onE (f.comm h)]

namespace Port
variable {v : V} (P : T.Port v)

def betaBand (q k l : ℝ) : ((T.X q).band v).B k l ⟶ P.B.B k l :=
  (P.beta q).app ((P.fits q).refl k) ((P.fits q).refl l)

instance (q k l : ℝ) : IsIso (P.betaBand q k l) := P.regular q k l

@[reassoc (attr := simp)]
theorem alphaBand_betaBand (h : q ≤ r) (k l : ℝ) :
    T.alphaBand h v k l ≫ P.betaBand r k l = P.betaBand q k l := by
  rw [alphaBand, betaBand, Band.Hom.app_app, Band.Hom.congr_app (P.comm h), betaBand]

include P
theorem iso (h : q ≤ r) (k l : ℝ) : IsIso (T.alphaBand h v k l) := by
  rw [← (IsIso.comp_inv_eq _).mpr (P.alphaBand_betaBand h k l).symm]
  infer_instance

end Port
end Tide
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
