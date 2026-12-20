module

public import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.C03.Sat

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open scoped ENNReal

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC}

section
variable (B D : A.Bundle)

structure Rational (f : B.fiber ⟶ₒ D.fiber) : Prop where
  good_graph : (B ×ᵦ D).Good f.graph

structure Paid (f : B.fiber ⟶ₒ D.fiber) (k : ℝ) : Prop where
  le_deg : ↑(B.mass - k) ≤ (B ×ᵦ D).deg f.graph

open Classical in
def pole (f : B.fiber ⟶ₒ D.fiber) : ℝ≥0∞ :=
  if B.Rational D f then ENNReal.ofReal (B.mass - (B ×ᵦ D).price f.graph) else ∞

/-- Cost on an input cut; use for good cuts and rational maps. -/
def poleOn (f : B.fiber ⟶ₒ D.fiber) (X : B.Cut) : ℝ :=
  B.price X - (B ×ᵦ D).price (f.graphOn X)

variable (f : B.fiber ⟶ₒ D.fiber)

lemma rational_iff : B.Rational D f ↔ (B ×ᵦ D).Good f.graph :=
  ⟨Rational.good_graph, Rational.mk⟩

lemma paid_iff_deg (k : ℝ) :
    B.Paid D f k ↔ ↑(B.mass - k) ≤ (B ×ᵦ D).deg f.graph :=
  ⟨Paid.le_deg, Paid.mk⟩

lemma paid_iff_price (k : ℝ) :
    B.Paid D f k ↔ B.Rational D f ∧ B.mass - (B ×ᵦ D).price f.graph ≤ k := by
  rw [paid_iff_deg, coe_le_deg, rational_iff, sub_le_comm]

@[simp] lemma pole_ne_top : B.pole D f ≠ ∞ ↔ B.Rational D f := by
  by_cases h : B.Rational D f <;> simp [pole, h]

@[simp] lemma pole_eq_top : B.pole D f = ∞ ↔ ¬B.Rational D f := by
  rw [← pole_ne_top, not_ne_iff]

lemma pole_le_ofReal {k : ℝ} (hk : 0 ≤ k) :
    B.pole D f ≤ ENNReal.ofReal k ↔ B.Paid D f k := by
  rw [paid_iff_price, pole]
  split
  · rename_i h; rw [ENNReal.ofReal_le_ofReal_iff hk, and_iff_right h]
  · rename_i h; simp [h]

end

variable {B D S : A.Bundle} {f : B.fiber ⟶ₒ D.fiber} {k l : ℝ}

lemma Paid.mono (hf : B.Paid D f k) (h : k ≤ l) : B.Paid D f l :=
  ⟨(WithBot.coe_le_coe.mpr (sub_le_sub le_rfl h)).trans hf.le_deg⟩

lemma Paid.rational (hf : B.Paid D f k) : B.Rational D f :=
  ((B.paid_iff_price ..).mp hf).1

lemma Paid.good_graph (hf : B.Paid D f k) : (B ×ᵦ D).Good f.graph :=
  hf.rational.good_graph

lemma Paid.le_price (hf : B.Paid D f k) : B.mass - k ≤ (B ×ᵦ D).price f.graph :=
  ((B ×ᵦ D).coe_le_deg.mp hf.le_deg).2

lemma Rational.paid_price (hf : B.Rational D f) :
    B.Paid D f (B.mass - (B ×ᵦ D).price f.graph) :=
  (B.paid_iff_price ..).mpr ⟨hf,le_rfl⟩

lemma rational_iff_paid : B.Rational D f ↔ ∃ k, B.Paid D f k :=
  ⟨fun h => ⟨_,h.paid_price⟩, fun ⟨_,h⟩ => h.rational⟩

lemma Rational.pole_eq (hf : B.Rational D f) :
    B.pole D f = ENNReal.ofReal (B.mass - (B ×ᵦ D).price f.graph) :=
  ite_eq_left hf

lemma Rational.pole_ne_top (hf : B.Rational D f) : B.pole D f ≠ ∞ :=
  (B.pole_ne_top ..).mpr hf

/-! ## Spans -/

/-- Any span, left leg generically bijective, gives a pole bound. -/
lemma paid_of_span (i : S ⟶ᵦ B) (j : S ⟶ᵦ D)
    (hi : Bijective i.fiber) (hj : f.comp i.fiber = j.fiber)
    (hk : B.mass - k ≤ S.mass) :
    B.Paid D f k := by
  let m := i.prod j
  have hin : Injective m.obj :=
    m.injective_iff.mp (fun _ _ h => hi.1 (congrArg Prod.fst h))
  have e : m.fiber.range = f.graph := by
    ext ⟨a,b⟩
    rw [Obj.Hom.mem_range, Obj.Hom.mem_graph]
    constructor
    · rintro ⟨x,hx⟩
      change (i.fiber x, j.fiber x) = (a,b) at hx
      cases hx
      exact DFunLike.congr_fun hj x
    · intro h
      obtain ⟨x,rfl⟩ := hi.2 a
      exact ⟨x, Prod.ext rfl ((DFunLike.congr_fun hj x).symm.trans h)⟩
  have h := (B ×ᵦ D).dlen_le_deg m.obj.range
  rw [A.dlen_range hin, m.generic_range, e] at h
  exact ⟨(WithBot.coe_le_coe.mpr hk).trans h⟩

/-- There is an optimal span: that given by the saturated graph. -/
lemma Rational.span (hf : B.Rational D f) :
    ∃ (S : A.Bundle) (i : S ⟶ᵦ B) (j : S ⟶ᵦ D),
      Bijective i.fiber ∧ f.comp i.fiber = j.fiber ∧ S.mass = (B ×ᵦ D).price f.graph := by
  let m := (B ×ᵦ D).incl _ hf.good_graph
  refine ⟨_, (B.fst D).comp m, (B.snd D).comp m, ⟨?_, ?_⟩,
    Obj.Hom.ext (fun x => x.2), rfl⟩
  · intro x y h
    change x.1.1 = y.1.1 at h
    exact Subtype.ext (Prod.ext h ((Obj.Hom.mem_graph.mp x.2).symm.trans
      ((congrArg f h).trans (Obj.Hom.mem_graph.mp y.2))))
  · exact fun x => ⟨⟨(x,f x),rfl⟩, rfl⟩

lemma paid_iff_span :
    B.Paid D f k ↔ ∃ (S : A.Bundle) (i : S ⟶ᵦ B) (j : S ⟶ᵦ D),
      Bijective i.fiber ∧ f.comp i.fiber = j.fiber ∧ B.mass - k ≤ S.mass := by
  constructor
  · intro h
    obtain ⟨S,i,j,hi,hj,hm⟩ := h.rational.span
    exact ⟨S,i,j,hi,hj,h.le_price.trans_eq hm.symm⟩
  · rintro ⟨_,i,j,hi,hj,hk⟩
    exact paid_of_span i j hi hj hk

lemma Paid.nonneg (hf : B.Paid D f k) : 0 ≤ k := by
  obtain ⟨_,i,_,hi,_,hk⟩ := paid_iff_span.mp hf
  linarith only [hk.trans (i.mass_le hi)]

lemma Paid.pole_le (hf : B.Paid D f k) : B.pole D f ≤ ENNReal.ofReal k :=
  (B.pole_le_ofReal D f hf.nonneg).mpr hf

lemma Rational.price_graph_le (hf : B.Rational D f) :
    (B ×ᵦ D).price f.graph ≤ B.mass :=
  sub_nonneg.mp hf.paid_price.nonneg

lemma Rational.pole_toReal (hf : B.Rational D f) :
    (B.pole D f).toReal = B.mass - (B ×ᵦ D).price f.graph := by
  rw [hf.pole_eq, ENNReal.toReal_ofReal hf.paid_price.nonneg]

lemma Rational.paid (hf : B.Rational D f) : B.Paid D f (B.pole D f).toReal := by
  rw [hf.pole_toReal]
  exact hf.paid_price

/-! ## Integrality -/

lemma Integral.paid (hf : B.Integral D f) : B.Paid D f 0 :=
  paid_of_span B.id hf.lift bijective_id rfl (sub_zero _).le

lemma Paid.integral (hf : B.Paid D f 0) : B.Integral D f := by
  obtain ⟨_,i,j,hi,hj,hk⟩ := paid_iff_span.mp hf
  rw [sub_zero] at hk
  let e := i.toIso (i.bijective_obj hi hk)
  have he : j.fiber.comp e.symm.hom.fiber = f := by
    rw [← hj, Obj.Hom.assoc]
    rw [show i.fiber = e.fiber.hom from rfl, Iso.hom_fiber, Iso.symm_fiber,
      Obj.Iso.hom_symm_comp, Obj.Hom.comp_id]
  rw [← he]
  exact j.integral.comp e.symm.hom.integral

lemma Integral.rational (hf : B.Integral D f) : B.Rational D f :=
  hf.paid.rational

section
variable (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber)

lemma deg_graph_le : (B ×ᵦ D).deg f.graph ≤ B.mass :=
  (B ×ᵦ D).deg_le_coe.mpr fun h => Rational.price_graph_le ⟨h⟩

@[simp] lemma paid_zero_iff : B.Paid D f 0 ↔ B.Integral D f :=
  ⟨Paid.integral, Integral.paid⟩

@[simp] lemma pole_eq_zero : B.pole D f = 0 ↔ B.Integral D f := by
  simpa using B.pole_le_ofReal D f (le_refl 0)

lemma integral_iff_le_deg :
    B.Integral D f ↔ ↑B.mass ≤ (B ×ᵦ D).deg f.graph := by
  rw [← paid_zero_iff, paid_iff_deg, sub_zero]

lemma integral_iff_graph :
    B.Integral D f ↔ (B ×ᵦ D).deg f.graph = B.mass := by
  rw [integral_iff_le_deg]
  exact ⟨le_antisymm (B.deg_graph_le ..), Eq.ge⟩

end

lemma Integral.pole_eq_zero (hf : B.Integral D f) : B.pole D f = 0 :=
  (B.pole_eq_zero ..).mpr hf

/-! ## Inverse price -/

variable {e : B.fiber ≅ₒ D.fiber}

lemma Paid.symm (he : B.Paid D e.hom k) :
    D.Paid B e.symm.hom (k + (D.mass - B.mass)) := by
  obtain ⟨_,i,j,hi,hj,hk⟩ := paid_iff_span.mp he
  apply paid_of_span j i
  · rw [← hj]
    exact e.bijective.comp hi
  · rw [← hj, ← Obj.Hom.assoc, e.symm_hom_comp, Obj.Hom.id_comp]
  · linarith only [hk]

lemma Integral.paid_symm (he : B.Integral D e.hom) :
    D.Paid B e.symm.hom (D.mass - B.mass) := by
  simpa only [zero_add] using he.paid.symm

lemma Rational.symm (he : B.Rational D e.hom) : D.Rational B e.symm.hom :=
  he.paid.symm.rational

end OAI.NumberTheory.BSD.AC.Bundle
