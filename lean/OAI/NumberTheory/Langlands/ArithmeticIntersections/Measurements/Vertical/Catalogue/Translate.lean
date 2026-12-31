module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Operators

/-!
# Vertical translation of pages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Catalogue

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

variable (t : ℝ) {A : Osc p L}

namespace Icon

def vert : Icon N L → Icon N L
  | @symbol _ _ x _ _ v => .symbol (higher t x) v
  | .bit x u => .bit (higher t x) u

lemma agrees_vert (r : Icon N L) {z l k} (h : (r.vert t).Agrees (0, z) l k) :
    r.Agrees (0, z-t) l k := by
  cases r <;> rintro rfl <;> exact h (by simp [higher])

lemma shift_stock (r : Icon N L) :
    (fun a => a.shift t) '' (r.stock : Set (Offer s p N L)) = (r.vert t).stock := by
  cases r with
  | symbol => exact shift_slate ..
  | bit => simp [stock, vert, higher]

end Icon

lemma Fits.vert {u v} (h : Fits (s:=s) A u v) :
    Fits (A.shift t) (u+t) v :=
  ⟨h.tame, by simpa using h.here⟩

namespace Demand

def vert : Demand s p N L → Demand s p N L
  | whole x v b => whole (higher t x) v b
  | span x Z b => span (higher t x) Z b

lemma shift_stock (d : Demand s p N L) (f : Frame s) :
    (fun a => a.shift t) '' d.stock f = (d.vert t).stock f := by
  cases d with
  | whole => exact Set.image_singleton
  | span => exact shift_full ..

lemma Legit.vert {d : Demand s p N L} (h : d.Legit A) :
    (d.vert t).Legit (A.shift t) := by
  cases d <;> obtain ⟨u, hu⟩ := h
  · exact ⟨_, hu.vert t⟩
  · exact ⟨u+t, by simpa using hu⟩

end Demand

namespace Page

def vert (P : Page s p N L) : Page s p N L :=
  ⟨P.osc.shift t, P.recs.map (Icon.vert t), P.wants.map (Demand.vert t)⟩

lemma kit_vert (P : Page s p N L) (f : Frame s) :
    (P.vert t).kit f = (P.kit f).shift t :=
  Kit.ext rfl (by
    simp [kit, vert, allStock, Set.image_union, Set.image_iUnion,
      Icon.shift_stock, Demand.shift_stock])

lemma Good.vert {P : Page s p N L} (h : P.Good) : (P.vert t).Good where
  valid :=
    (h.valid.shift t).mono (fun hr r hm =>
      r.agrees_vert t (hr (r.vert t) (List.mem_map_of_mem hm)))
  legit d hd := by
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
    exact (h.legit d hd').vert t

end Page
end Catalogue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
