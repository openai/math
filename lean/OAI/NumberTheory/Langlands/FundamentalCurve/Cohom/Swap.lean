module

public import OAI.CategoryTheory.Langlands.Arrow.Snake

/-!
# Snake sign in a 3×3 diagram
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open CategoryTheory.Langlands

open scoped Ac
open Arrow

section
variable {C : Ac} [Abel C]
  {x0 x1 x2 y0 y1 y2 z0 z1 : Arrow C}
  {xa : Mor x0 x1} {xb : Mor x1 x2} {ya : Mor y0 y1} {yb : Mor y1 y2} {za : Mor z0 z1}
  {i0 : Mor x0 y0} {i1 : Mor x1 y1} {i2 : Mor x2 y2}
  {p0 : Mor y0 z0} {p1 : Mor y1 z1}

private theorem app {A B D E : Arrow C}
    {a : Mor A B} {b : Mor B D} {c : Mor A E} {d : Mor E D}
    (h : a ≫ₐ b = c ≫ₐ d) (F : AF (Arrow C) C) (x) :
    (F.map b).act (F.map a x) = F.map d (F.map c x) := by
  rw [← Mor.seq_apply, ← F.map_seq,h,F.map_seq,Mor.seq_apply]

theorem swap (hx : ShortExactA xa xb) (hy : ShortExactA ya yb)
    (h0 : ShortExactA i0 p0) (h1 : ShortExactA i1 p1) (h2 : i2.Monic)
    (ax : xa ≫ₐ i1 = i0 ≫ₐ ya) (bx : xb ≫ₐ i2 = i1 ≫ₐ yb)
    (ay : ya ≫ₐ p1 = p0 ≫ₐ za)
    (t w z)
    (tt : (ker.map yb).act w = ker.map i2 t)
    (zz : (ker.map p1).act w = ker.map za z) :
    (δ hx).act t = -(δ h0).act z := by
  obtain ⟨y,x,py,dy,xx⟩ := (δ_eq_iff h0 z _).mp rfl
  obtain ⟨s,hs⟩ := ((short_iff.mp h1).1.exact (Arrow.inc y1 w - src.map ya y)).mp
    (by rw [Mor.map_sub,app ay,py,← ker_map_inc_apply,← ker_map_inc_apply,zz,sub_self])
  apply (δ_eq_iff ..).mpr
  refine ⟨s,-x,?_,?_,by rw [Mor.map_neg,xx]⟩
  · have k : (src.map i2).Monic := Arrow.shape.monic_iff.mp h2 false
    apply k
    rw [app bx,hs,Mor.map_sub,← ker_map_inc_apply,tt,ker_map_inc_apply,
      ((short_iff.mp hy).1.exact _).mpr ⟨y,rfl⟩,sub_zero]
  · apply (short_iff.mp h1).2.monic
    rw [← comm_apply,hs,Mor.map_sub,inc_d_apply,comm_apply,dy,
      app ax,Mor.map_neg,Mor.map_neg,zero_sub]
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
