module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Gauge
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
import OAI.NumberTheory.Langlands.TriCat.CuffCut

/-!
## Squeezing a cash row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Cache TriCat Filter
open scoped Ac

variable {M : Type} [GeneralizedBooleanAlgebra M]

/-- Resizing quote on a positive sensor. -/
structure Quote (L : Metal) (Ω : M) (σ : ℝ) (r t : Row M L.C.Obj)
    (a : r.src ⟶ t.src) : Prop where
  long : Rich Ω L r
  short : Rich Ω L t
  joint : Joint L t
  pass : r.Pass t a
  price : L.price.Z t.tgt = σ • L.price.Z r.tgt

variable {Y : DG.DGCat.{0}} [DG.Stable Y]

/-- A resizing of the target object with metered rate through observers. -/
def Metered (σ : ℝ) (A B : Y.Obj) : Prop :=
  ∀ (D : TriCat.{0}) (F : Y.triCat ⥤ D) (_ : TriCat.Exact F) (P : Price D),
    P.Icc 0 0 (F.obj A) → P.Z (F.obj B) = σ • P.Z (F.obj A)

def Lit (s : Scanner Y) (Ω : M) (σ : ℝ) (r t : Row M Y.Obj) (a : r.src ⟶ t.src) :=
  ∀ᶠ i in s.high, TriCat.Exact (C := Y.triCat) (D := s.L.C.triCat) (s.read i) ∧
    Quote s.L Ω σ (r.map (s.read i)) (t.map (s.read i)) ((s.read i).map a)

theorem squeeze {s : Scanner Y} (hs : s.Good)
    {Ω : M} {σ : ℝ} {r t : Row M Y.Obj} {a : r.src ⟶ t.src}
    (ha : CuffChain (C := Y.triCat) a)
    (p : r ⟶ r) (pa : p.src ≫ a = 0)
    {Z : Y.Obj} (q : r.tgt ⟶ Z) (hq : Cuff (C := Y.triCat) p.tgt q)
    (h : Lit s Ω σ r t a) (m : Metered σ r.tgt Z)
    {P : Price Y.triCat} (hr : Band P r.tgt) (ht : Band P t.tgt) :
    ∃ θ : Z ≅ t.tgt, ∀ z, r.cash z ≫ q ≫ θ.hom = a ≫ t.cash z := by
  have rf : s.Fat Ω r := h.mono fun _ x => x.2.long
  have tf : s.Fat Ω t := h.mono fun _ x => x.2.short
  obtain ⟨u, rfl, _⟩ := hs.extend a rf tf.warm.2 (h.mono fun _ x => x.2.pass)
  have pt : p.tgt ≫ u.tgt = 0 :=
    congrArg Row.Hom.tgt (hs.row_ext rf tf.warm.2
      (p ≫ u) ⟨0,0,fun _ => by simp⟩ pa)
  obtain ⟨θ,hθ⟩ := hq.desc hr.1 ht.2 pt
  have iso : IsIso θ := by
    apply hs.iso
    filter_upwards [h] with i hi
    obtain ⟨e,c⟩ := hi
    refine gauge hs.metal (Row.mapHom u (s.read i))
      c.long.pure c.short.pure c.joint (ha.map e) ((s.read i).map q) _ ?_
      (hq.chain.map e) ?_
    · exact ((s.read i).map_comp _ _).symm.trans (congrArg (s.read i).map hθ)
    · exact (m _ _ e _ c.long.pure.2).trans c.price.symm
  exact ⟨asIso θ, fun z =>
    (congrArg (r.cash z ≫ ·) hθ).trans (u.comm z)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
