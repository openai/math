module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Polar
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Dual theory from dual existence

An intermediate lemma `DualExistence` will be used in proving `DualTheory`.
Here we establish preliminary consequences, including the isogeny
property of polarizations.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

class DualExistence : Prop where
  exists_dual {k : Type} [Field k] {A : AGp (Sp k)} (h : A.AbVar) :
    ∃ (D : AGp (Sp k)) (P : Bi A D), IsDual A D P
  dim {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D} (h : IsDual A D P) :
    D.dim = A.dim

lemma DualExistence.of_full [DualTheory] : DualExistence where
  exists_dual := DualTheory.exists_dual
  dim := DualTheory.dim

variable {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}

namespace IsDual

variable [RigidTheory]

lemma bi_core (h : IsDual A D P) : IsBi A D P :=
  Bi.Rep.bi h.rep h.left h.right.geo

lemma pair_core (h : IsDual A D P) : DualPair A D P where
  left := h.left
  right := h.right
  bi := h.bi_core
  fiber a d := ⟨h.left.of_cart a,h.right.of_cart d,Bi.Rep.base_field h.rep a d⟩

variable [DualExistence]

lemma isogeny_polar (h : IsDual A D P)
    {L : A.alg.X.Line} (hl : L.IsAmple)
    {f : A ⟶ D} (hf : PolarEquation P (A.alg.X.pic L) f) : Isogeny f :=
  h.left.isogeny_of_finite h.right.toGood f (hf.finite h.bi_core h.left hl)
    (DualExistence.dim h).le

lemma exists_isogeny (h : IsDual A D P) : ∃ f : A ⟶ D, Isogeny f := by
  obtain ⟨L,hl⟩ := h.left.ample_exists
  obtain ⟨f,hf⟩ := Bi.Rep.polar h.rep h.left (A.alg.X.pic L)
  exact ⟨f,h.isogeny_polar hl hf⟩

end IsDual

lemma AbVar.mul_k [RigidTheory] [DualExistence] (h : A.AbVar)
    (n : ℕ) (hn : n ≠ 0) : Isogeny (n • 𝟙 A) := by
  obtain ⟨_,_,d⟩ := DualExistence.exists_dual h
  exact Bi.Rep.mul_field d.rep h d.right.geo n hn

end OAI.NumberTheory.Transcendence.AGp
