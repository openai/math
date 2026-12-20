module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs

/-!
# Strict restriction of charts

A criterion convenient when one chart is literally pulled back
from another (on degrees on the same carrier), respecting biproducts.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {G : Sheet} {S S' T T' R R' : Shell G}
variable {c : Chart S ℝ} {c' : Chart S' ℝ}
variable {u : S.F → S'.F}

/-- The first chart is a strict pullback of the second along `u`. -/
structure Restriction (c : Chart S ℝ) (c' : Chart S' ℝ) (u : S.F → S'.F) : Prop where
  ok {A} : S'.Ok (u A) ↔ S.Ok A
  eta (A) : S'.η (u A) = S.η A
  plus (A B) : u (S.plus A B) = S'.plus (u A) (u B)
  D (A) : c'.D (u A) = c.D A

namespace Restriction

variable (h : c.Restriction c' u)
include h

theorem reg (A) : c'.Reg (u A) = c.Reg A := by unfold Reg; rw [h.D]

theorem deg (A) : c'.deg (u A) = c.deg A := by unfold Chart.deg; rw [h.D]

theorem d (A) : c'.d (u A) = c.d A := by unfold Chart.d; rw [h.eta, h.deg]

theorem pole (A B f) : c'.pole (u A) (u B) f = c.pole A B f := by
  unfold Chart.pole
  rw [← h.plus, h.d, h.deg]

variable {A B : S.F} {f : G.Arr}

theorem rational : c'.Rational (u A) (u B) f ↔ c.Rational A B f := by
  have on : (f :ₒ S'.η (u A) ⟶ S'.η (u B)) ↔ (f :ₒ S.η A ⟶ S.η B) := by
    rw [h.eta, h.eta]
  have r : c'.Reg (S'.plus (u A) (u B)) f.graph ↔ c.Reg (S.plus A B) f.graph := by
    rw [← h.plus, h.reg]
  constructor
  · exact fun g => ⟨h.ok.mp g.ok_src, h.ok.mp g.ok_tgt, on.mp g.on, r.mp g.reg⟩
  · exact fun g => ⟨h.ok.mpr g.ok_src, h.ok.mpr g.ok_tgt, on.mpr g.on, r.mpr g.reg⟩

theorem integral : c'.Integral (u A) (u B) f ↔ c.Integral A B f :=
  ⟨fun g => ⟨h.rational.mp g.toRational, (h.pole ..).symm.trans g.pole_eq⟩,
   fun g => ⟨h.rational.mpr g.toRational, (h.pole ..).trans g.pole_eq⟩⟩

theorem tight : c'.Tight (u A) (u B) f ↔ c.Tight A B f := by
  constructor
  · intro g
    refine ⟨h.integral.mp g.toIntegral, ?_⟩
    rw [← h.deg, ← h.deg, ← h.d]
    exact g.deg_ker_im
  · intro g
    refine ⟨h.integral.mpr g.toIntegral, ?_⟩
    rw [h.deg, h.deg, h.d]
    exact g.deg_ker_im

theorem isom : c'.Isom (u A) (u B) f ↔ c.Isom A B f :=
  ⟨fun g => ⟨h.tight.mp g.toTight, g.iso⟩,
   fun g => ⟨h.tight.mpr g.toTight, g.iso⟩⟩

theorem matches_iff : c'.Match (u A) (u B) f ↔ c.Match A B f := by
  constructor
  · intro g
    refine ⟨h.ok.mp g.ok_src, h.ok.mp g.ok_tgt, ?_, g.iso, ?_, ?_⟩
    · rw [← h.eta, ← h.eta]; exact g.on
    · intro X
      rw [← h.eta, ← h.reg, ← h.reg]
      exact g.iff
    · intro X
      rw [← h.reg, ← h.deg, ← h.deg]
      exact g.eq
  · intro g
    refine ⟨h.ok.mpr g.ok_src, h.ok.mpr g.ok_tgt, ?_, g.iso, ?_, ?_⟩
    · rw [h.eta, h.eta]; exact g.on
    · intro X
      rw [h.eta, h.reg, h.reg]
      exact g.iff
    · intro X
      rw [h.reg, h.deg, h.deg]
      exact g.eq

theorem closed [G.Length] (hc : c'.Closed) : c.Closed := by
  intro A hA
  rw [← h.D]
  exact hc (h.ok.mpr hA)

theorem law (hc : c'.Law) : c.Law where
  ok := by
    intro A X; rw [← h.reg, ← h.ok]; exact hc.ok
  le := by
    intro A X; rw [← h.reg, ← h.eta]; exact hc.le
  full := by
    intro A; rw [← h.reg, ← h.eta, ← h.ok]; exact hc.full
  law := by
    intro A; rw [← h.D, ← h.ok]; exact hc.law
  reg_box_iff := by
    intro A B X Y
    simp only [← h.ok, ← h.eta, ← h.reg, h.plus]
    exact hc.reg_box_iff
  deg_box := by
    intro A B X Y
    simp only [← h.eta, ← h.reg, ← h.deg, h.plus]
    exact hc.deg_box
  match_swap := by
    intro A B
    simp only [← h.matches_iff, ← h.eta, ← h.ok, h.plus]
    exact hc.match_swap
  match_assoc := by
    intro A B C
    simp only [← h.matches_iff, ← h.eta, ← h.ok, h.plus]
    exact hc.match_assoc
  match_swap23 := by
    intro A B C
    simp only [← h.matches_iff, ← h.eta, ← h.ok, h.plus]
    exact hc.match_swap23
  integral_id := by
    intro A; rw [← h.integral, ← h.eta, ← h.ok]; exact hc.integral_id

variable {b : Chart T ℝ} {b' : Chart T' ℝ} {v : T.F → T'.F}
variable {d : Chart R ℝ} {d' : Chart R' ℝ} {w : R.F → R'.F}

theorem boxed [G.Length] [G.Tensor] [G.Rectangle]
    (k : b.Restriction b' v) (l : d.Restriction d' w)
    {P : S.Box T R} {P' : S'.Box T' R'}
    (e : ∀ a t, w (P.box a t) = P'.box (u a) (v t))
    (hc : c'.Boxed b' d' P') :
    c.Boxed b d P where
  reg_mul := by
    intro A B X Y
    simp only [← h.reg, ← k.reg, ← l.reg, e]
    exact hc.reg_mul
  deg_mul := by
    intro A B X Y
    simp only [← h.reg, ← k.reg, ← h.deg, ← k.deg, ← l.deg, e]
    exact hc.deg_mul
  strips := by
    intro A B X X' Y Y'
    simp only [← h.reg, ← k.reg, ← l.deg, e]
    exact hc.strips
  plusMul := by
    intro A B C
    simp only [← l.matches_iff, ← h.ok, ← k.ok, ← h.eta, ← k.eta, l.plus, e, h.plus]
    exact hc.plusMul
  mulPlus := by
    intro A B C
    simp only [← l.matches_iff, ← h.ok, ← k.ok, ← h.eta, ← k.eta, l.plus, e, k.plus]
    exact hc.mulPlus

end Restriction

end OAI.NumberTheory.BSD.RADCOM.Chart
