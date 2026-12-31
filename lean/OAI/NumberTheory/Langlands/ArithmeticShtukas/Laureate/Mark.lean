module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.String

/-!
# Footprints on wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {L : Ac.{0}} [Tensor L] {S : Store.{0}} {W : Stock L S}

variable {a : Recipe V W} {F G : Enh (Db V.C) (Db W.C)}

/-- Footprint from active effect back to the enhancement. -/
structure Mark (a : Recipe V W) (F : Enh (Db V.C) (Db W.C))
    (p : K → Brand (Db W.C).Obj) : Prop where
  fits (X) : Fits (p X) (W.wearing (a.obj X)) (F.ob (V.wearing X))
  across {X Y} (f : V.arr X Y) :
    Across (p X) (p Y) (printWire W (a.map f)) (F.h.map (printWire V f))

lemma mark (d : a.Fit F) : Mark a F (fun X => sig (d.cmp X)) :=
  ⟨fun _ => Brand.fits _, fun f => (across _ _).mpr (d.comm f)⟩

namespace Mark

variable {p q : K → Brand (Db W.C).Obj}

lemma unit (V : Stock K R) : Mark (.id V) (Db V.C).eta (fun _ => 1) :=
  ⟨fun _ => .refl _, fun f => by rw [(Db V.C).eta_h_map]; exact .refl _⟩

lemma trans (h : Mark a F p) {M : Ac.{0}} [Tensor M] {T : Store.{0}} {P : Stock M T}
    {b : Recipe W P} {H r} (k : Mark b H r) :
    Mark (a.seq b) (H.comp F) (fun X => r (a.obj X) * push H (p X)) :=
  ⟨fun _ => (k.fits _).trans ((h.fits _).push _),
    fun f => by rw [H.comp_h_map]; exact (k.across _).trans ((h.across f).push _)⟩


variable [Db.Law]

lemma resonant {b : Recipe V W} (h : Mark a F p) (k : Mark b G q) : Resonant V F G :=
  fun X Y => (W.noNeg_wires _ _).of_iso (h.fits X).iso (k.fits Y).iso

lemma compare [V.Sound] (h : Mark a F p) (k : Mark a G q) :
    ∃ z, Fits z F G ∧ ∀ X, p X * vertex (V.wearing X) z = q X := by
  obtain ⟨z,w,e⟩ := weave (h.resonant k) _
    (fun X => (h.fits X).symm.trans (k.fits X))
    (fun _ _ f => (h.across f).symm.trans (k.across f))
  exact ⟨z,w,fun X => by rw [e,mul_inv_cancel_left]⟩

end Mark

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
