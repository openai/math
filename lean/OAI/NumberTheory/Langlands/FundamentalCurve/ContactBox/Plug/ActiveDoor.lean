module

import OAI.NumberTheory.Langlands.PP.CutsBasic

import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Plug
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Showing

/-!
# Restriction through passive slot denominators in active readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open scoped Ac

variable {R : Ac.{0}} [Tensor R]
    {S : WireSys R} {p : WinRead S} {C : S.Sub}
    {d : ℝ}

namespace Plug

/-! ### Specializing a clear denominator -/

variable {X Y Z : R} (q : Plug S.toRankPP Y Z)

def spec (p : WinRead S) : Plug p.toRankPP Y Z := ⟨q.f,p.sp q.den⟩

section
variable (g : p.Good d) (l : p.Lights C) (clear : C.mem q.den)
include g l clear

lemma spec_fits (h : q.Fits) : (q.spec p).Fits := by
  constructor
  · have e := l.sp_sup (C.map q.f C.top) clear
    rw [h.fills,l.sp_map q.f C.top,g.sp_top,g.sp_top] at e
    exact e.symm
  · exact (l.sp_pre q.f clear).symm.trans (by rw [h.ker,g.sp_bot])

omit g in
lemma spec_up {y} (h : C.mem y) : (q.spec p).up (p.sp y) = p.sp (q.up y) := by
  rw [up,up,l.sp_sup (C.map q.f h) clear,l.sp_map q.f h]; rfl

end

/-! ### External active conditions -/

def edge (X : R) : Plug S.toRankPP (X ⊗ₒ Y) (X ⊗ₒ Z) :=
  ⟨X ◁ₐ q.f, S.ten.lcyl X q.den⟩

variable (g : p.Good d) (layer : p.Layered d) (glass : HasGlass p d)
  (hx : 0 < S.mass X) (hz : 0 < S.mass Z)
include g layer glass hx hz

lemma external_pair (x : p.pred X) (z : S.pred Z) :
    let a := p.ten.cyl Z x
    let b := p.sp (S.ten.lcyl X z)
    rk (rev (a ⊔ b)) = rk (rev a) * rk (rev b) := by
  intro a b
  have B : b = p.ten.lcyl X (p.sp z) := (sp_iso g (tBraid ..) _).trans (by rw [g.sp_cyl]; rfl)
  obtain ⟨G⟩ := glass (X ⊗ₒ Z) (by rw [S.mass_tensor]; exact mul_pos hx hz)
  obtain ⟨_,N,T,h,l,r⟩ := G.splits hx hz (.refl _)
  have X' := l x
  have Z' := r (p.sp z)
  simp only [IsoA.refl,p.map_aid,←B] at X' Z'
  obtain ⟨A,hA⟩ : G.showMap (rev a) ∈ Set.range T.left := X'
  obtain ⟨U,hU⟩ : G.showMap (rev b) ∈ Set.range T.right := Z'
  have e : N.Pure U := T.swap.pure_left (show G.seg.Pure (T.right U) from by
    rw [hU]; exact G.pure g layer _)
  rw [← G.density g,← G.density g (rev a),← G.density g (rev b),rev_sup,map_inf,←hA,←hU,
    ← h.sharp.1.rect _ _ e,h.sharp.1.density _ _ e,T.left_density,
    Segment.Sewn.right,T.swap.left_density]

theorem external_up (h : ((q.edge X).spec p).Fits) (hd : 0 < d) (x : p.pred X) :
    let u := (q.edge X).spec p
    u.up (p.ten.cyl Y x) = p.ten.cyl Z x ⊔ u.den := by
  intro u
  refine eq_of_le_of_rk_ge (sup_le_sup (p.ten.cyl_nat q.f x) le_rfl) ?_
  have e : rk (rev (p.ten.cyl Z x ⊔ u.den)) =
      rk (rev (p.ten.cyl Z x)) * rk (rev u.den) :=
    external_pair g layer glass hx hz x _
  have f y : rk (⊤ : p.pred (X ⊗ₒ Z)) - rk (u.up y) =
      rk (⊤ : p.pred (X ⊗ₒ Y)) - rk y := by
    have : u.up ⊤ = ⊤ := h.fills
    simpa only [this,gap,top_inf_eq] using u.gap_up h ⊤ y
  have a := f ⊥
  rw [up,p.map_bot,bot_sup_eq,p.rk_bot,sub_zero] at a
  apply le_of_eq
  rw [rk_rev,rk_rev,rk_rev,a,g.rk_cyl,tint_read_size g hd,S.mass_tensor,
    tint_read_size g hd,S.mass_tensor] at e
  rw [← sub_right_inj (a := rk (⊤ : p.pred (X ⊗ₒ Z))),f,g.rk_cyl,
    tint_read_size g hd,S.mass_tensor,tint_read_size g hd,S.mass_tensor]
  field_simp at e
  linarith

end Plug

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
